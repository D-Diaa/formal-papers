/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.DeligneIllusie
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Exterior Powers of Relative Differentials and Liftable Frobenius Covers

This module connects the algebraic simplicial Frobenius cover of `SimplicialFrobCover` to the
geometry of a smooth scheme `X` over a prime field `k` admitting a smooth separated `W₂`-lift
`Xtilde` and carrying an invertible sheaf `L`.

## Main definitions

- `AlgebraicGeometry.omegaExtPower`: the `q`-th exterior power `⋀^q Ω_{X/R}` as an object of
  `X.Modules`.
- `AlgebraicGeometry.omegaExtPowerSectionsEquiv`: on every affine open `U` of a scheme `X` over
  `Spec R`, the `Γ(X, U)`-linear isomorphism
  `⋀[Γ(X, U)]^q Ω[Γ(X, U)⁄R] ≃ₗ[Γ(X, U)] Γ(⋀^q Ω_{X/R}, U)`.
- `AlgebraicGeometry.restrictFrobLift`: canonical restriction of a local Frobenius lift on an
  affine open of a smooth `W₂`-lift `Xtilde` to any smaller affine open.
- `AlgebraicGeometry.LiftedFrobCover`: a finite affine open cover of `Xtilde` whose pullback covers
  `X`, trivializes `L`, admits étale coordinates over `k[X₀, …, X_{n-1}]`, and carries local
  Frobenius lifts, together with `LiftedFrobCover.toSimplicialFrobCover`.

## Main results

- `AlgebraicGeometry.omegaExtPowerSectionsEquiv_natural`: naturality of
  `omegaExtPowerSectionsEquiv` with respect to restriction between affine opens.
- `AlgebraicGeometry.exists_liftedFrobCover`: every smooth compact `X / k` of relative dimension
  `n` with a smooth separated `W₂`-lift `Xtilde` and invertible sheaf `L` admits a
  `LiftedFrobCover`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open scoped ExteriorAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

lemma preimage_le_preimage {X Y : Scheme.{u}} (g : X ⟶ Y) {U V : Y.Opens} (h : U ≤ V) :
    g ⁻¹ᵁ U ≤ g ⁻¹ᵁ V :=
  fun _ hx ↦ h hx

/-! ### Section 1: Exterior Powers of Relative Differentials on Affine Opens -/

section OmegaExtPower

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- The `q`-th exterior power `⋀^q Ω_{X/R}` as an `𝒪_X`-module. -/
@[expose]
def omegaExtPower (q : ℕ) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf q).obj (X.relativeDifferentials R)

/-- The `R`-algebra structure on `Γ(X, U)` induced by `X.baseRingToStructurePresheaf R`. -/
@[expose, instance_reducible]
def openAlgebra (U : X.Opens) : Algebra R Γ(X, U) :=
  ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra

/-- The restriction map `Γ(X, U) →ₐ[R] Γ(X, V)` for `V ≤ U`. -/
@[expose]
def resAlgHom {U V : X.Opens} (hVU : V ≤ U) :
    let _ : Algebra R Γ(X, U) := openAlgebra R X U
    let _ : Algebra R Γ(X, V) := openAlgebra R X V
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  let _ : Algebra R Γ(X, U) := openAlgebra R X U
  let _ : Algebra R Γ(X, V) := openAlgebra R X V
  { toRingHom := (X.presheaf.map (homOfLE hVU).op).hom
    commutes' r :=
      ((X.baseRingToStructurePresheaf R).naturality_apply (homOfLE hVU).op r).symm }

@[simp]
lemma resAlgHom_apply {U V : X.Opens} (hVU : V ≤ U) (a : Γ(X, U)) :
    resAlgHom R X hVU a = X.presheaf.map (homOfLE hVU).op a := by rfl

/-- The canonical sheafified wedge of `q` sections of `Ω_{X/R}` over an open `U`. -/
def sheafWedge (q : ℕ) (U : X.Opens) (s : Fin q → Γ(X.relativeDifferentials R, U)) :
    Γ(omegaExtPower R X q, U) :=
  (SheafOfModules.exteriorPowerIso q (X.relativeDifferentials R)).inv.val.app (op U)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) q).obj
        (X.relativeDifferentials R).val)).app (op U)
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf)
          (X.relativeDifferentials R).val (op U)) s))

lemma sheafWedge_map (q : ℕ) {U V : X.Opens} (i : V ⟶ U)
    (s : Fin q → Γ(X.relativeDifferentials R, U)) :
    (omegaExtPower R X q).presheaf.map i.op (sheafWedge R X q U s) =
      sheafWedge R X q V (fun j ↦ (X.relativeDifferentials R).presheaf.map i.op (s j)) := by
  let Ω := X.relativeDifferentials R
  let P := (PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) q).obj Ω.val
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
  let eInv := (SheafOfModules.exteriorPowerIso q Ω).inv
  have h1 := PresheafOfModules.naturality_apply eInv.val i.op
    (η.app (op U) (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) Ω.val (op U)) s))
  have h2 := PresheafOfModules.naturality_apply η i.op
    (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) Ω.val (op U)) s)
  have h3 := PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk (R := X.presheaf) q Ω.val i.op s
  change (((SheafOfModules.exteriorPower X.sheaf q).obj Ω).val.map i.op)
    (eInv.val.app (op U) (η.app (op U) _)) = _
  exact h1.symm.trans ((congrArg (eInv.val.app (op V)) h2.symm).trans
    (congrArg (fun z ↦ eInv.val.app (op V) (η.app (op V) z)) h3))

lemma relativeDifferentialsSectionsEquiv_natural {U V : X.affineOpens} (hVU : V.1 ≤ U.1) :
    let _ : Algebra R Γ(X, U) := openAlgebra R X U.1
    let _ : Algebra R Γ(X, V) := openAlgebra R X V.1
    ∀ ω : Ω[Γ(X, U)⁄R],
      (X.relativeDifferentials R).presheaf.map (homOfLE hVU).op
          (relativeDifferentialsSectionsEquiv R X U ω) =
        relativeDifferentialsSectionsEquiv R X V (kaehlerAlgMap (resAlgHom R X hVU) ω) := by
  dsimp only
  let _ : Algebra R Γ(X, U) := openAlgebra R X U.1
  let _ : Algebra R Γ(X, V) := openAlgebra R X V.1
  intro ω
  have hω : ω ∈ Submodule.span Γ(X, U) (Set.range (KaehlerDifferential.D R Γ(X, U))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [relativeDifferentialsSectionsEquiv_D, kaehlerAlgMap_D, resAlgHom_apply,
      relativeDifferentialsSectionsEquiv_D]
    exact ((X.universalDerivation R).d_map (homOfLE hVU).op a).symm
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    rw [LinearEquiv.map_smul, Scheme.Modules.map_smul, hx, kaehlerAlgMap_smul, resAlgHom_apply,
      LinearEquiv.map_smul]

/-- Over an affine open `U`, the sections of `⋀^q Ω_{X/R}` are canonically isomorphic to the
`q`-th exterior power `⋀[Γ(X, U)]^q Ω[Γ(X, U)⁄R]`. -/
def omegaExtPowerSectionsEquiv (q : ℕ) (U : X.affineOpens) :
    let _ : Algebra R Γ(X, U) := openAlgebra R X U.1
    (⋀[Γ(X, U)]^q Ω[Γ(X, U)⁄R]) ≃ₗ[Γ(X, U)] Γ(omegaExtPower R X q, U) :=
  let _ : Algebra R Γ(X, U) := openAlgebra R X U.1
  let _ : U.property.fromSpec.IsOver (Spec (.of R)) := isOver_fromSpec R X U
  have _ : IsOpenImmersion U.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec U.property
  let A := Γ(X, U)
  let M : ModuleCat.{u} A := ModuleCat.of A Ω[A⁄R]
  let φ := (relativeDifferentialsSpecIso R A).symm ≪≫
    (relativeDifferentialsRestrictIso R U.property.fromSpec).symm
  let eIso :=
    tilde.isoTop (M.exteriorPower q) ≪≫
      moduleSpecΓFunctor.mapIso
        (tildeExteriorPowerIso q M ≪≫
          (SheafOfModules.exteriorPower (Spec A).sheaf q).mapIso φ ≪≫
          (restrictExteriorPowerIso U.property.fromSpec q).app (X.relativeDifferentials R))
  eIso.toLinearEquiv.trans ((omegaExtPower R X q).fromSpecSectionsEquiv U.property).symm

lemma omegaExtPowerSectionsEquiv_ιMulti (q : ℕ) (U : X.affineOpens) :
    let _ : Algebra R Γ(X, U) := openAlgebra R X U.1
    ∀ m : Fin q → Ω[Γ(X, U)⁄R],
      omegaExtPowerSectionsEquiv R X q U (exteriorPower.ιMulti Γ(X, U) q m) =
        sheafWedge R X q U.1 (fun j ↦ relativeDifferentialsSectionsEquiv R X U (m j)) := by
  dsimp only
  let _ : Algebra R Γ(X, U) := openAlgebra R X U.1
  let _ : U.property.fromSpec.IsOver (Spec (.of R)) := isOver_fromSpec R X U
  have _ : IsOpenImmersion U.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec U.property
  intro m
  let Ω := X.relativeDifferentials R
  let ΛΩ := omegaExtPower R X q
  let f := U.property.fromSpec
  let A := Γ(X, U)
  let M : ModuleCat.{u} A := ModuleCat.of A Ω[A⁄R]
  let φ : tilde M ⟶ Ω.restrict f :=
    (relativeDifferentialsSpecIso R A).inv ≫ (relativeDifferentialsRestrictIso R f).inv
  have him : f ''ᵁ ⊤ = U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.property.opensRange_fromSpec]
  unfold omegaExtPowerSectionsEquiv
  refine (LinearEquiv.trans_apply ..).trans ((LinearEquiv.symm_apply_eq _).mpr ?_)
  have h1 : (tildeExteriorPowerIso q M).hom.val.app (op ⊤)
      (tilde.toOpen (M.exteriorPower q) ⊤ (ModuleCat.exteriorPower.mk m)) =
      (SheafOfModules.exteriorPowerIso q (tilde M)).inv.val.app (op ⊤)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (Spec A).ringCatSheaf.obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := (Spec A).presheaf) q).obj
            (tilde M).val)).app (op ⊤)
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := (Spec A).presheaf) (tilde M).val (op ⊤))
            (fun i ↦ tilde.toOpen M ⊤ (m i)))) :=
    tildeExteriorPowerIso_hom_toOpen_mk q M ⊤ m
  have h2 := SheafOfModules.exteriorPower_map_val_app_mk (R := (Spec A).sheaf) q φ (op ⊤)
    (fun i ↦ tilde.toOpen M ⊤ (m i))
  have h3 := SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (restrictRingCatSheafHom f) q Ω (op ⊤)
    (fun i ↦ φ.val.app (op ⊤) (tilde.toOpen M ⊤ (m i)))
  have hstep :
      (((restrictExteriorPowerIso f q).hom.app Ω).val.app (op ⊤))
        (((SheafOfModules.exteriorPower (Spec A).sheaf q).map φ).val.app (op ⊤)
          ((tildeExteriorPowerIso q M).hom.val.app (op ⊤)
            (tilde.toOpen (M.exteriorPower q) ⊤ (ModuleCat.exteriorPower.mk m)))) =
      sheafWedge R X q (f ''ᵁ ⊤)
        (fun i ↦ φ.val.app (op ⊤) (tilde.toOpen M ⊤ (m i))) := by
    refine (congrArg (((restrictExteriorPowerIso f q).hom.app Ω).val.app (op ⊤))
      ((congrArg (((SheafOfModules.exteriorPower (Spec A).sheaf q).map φ).val.app (op ⊤))
        h1).trans h2)).trans ?_
    let w : ((SheafOfModules.exteriorPower (Spec A).sheaf q).obj (Ω.restrict f)).val.obj (op ⊤) :=
      (SheafOfModules.exteriorPowerIso q (Ω.restrict f)).inv.val.app (op ⊤)
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (Spec A).sheaf).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := (Spec A).presheaf) q).obj
            (Ω.restrict f).val)).app (op ⊤)
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := (Spec A).presheaf) (Ω.restrict f).val
              (op ⊤))
            (fun i ↦ φ.val.app (op ⊤) (tilde.toOpen M ⊤ (m i)))))
    exact (congrArg (fun g : (SheafOfModules.exteriorPower (Spec A).sheaf q).obj (Ω.restrict f) ⟶
        ΛΩ.restrict f ↦ g.val.app (op ⊤) w)
      (restrictExteriorPowerIso_hom_app f q Ω)).trans h3
  have hφ : ∀ i : Fin q,
      φ.val.app (op ⊤) (tilde.toOpen M ⊤ (m i)) =
        Ω.presheaf.map (homOfLE him.le).op (relativeDifferentialsSectionsEquiv R X U (m i)) := by
    have hha : ∀ a : A,
        (f.appIso ⊤).inv (algebraMap A Γ(Spec A, ⊤) a) =
          X.presheaf.map (homOfLE him.le).op a := fun a ↦ by
      have h0 := ConcreteCategory.congr_hom (U.property.presheaf_map_fromSpec_appIso_hom ⊤) a
      simp only [ConcreteCategory.comp_apply] at h0
      exact (congrArg (f.appIso ⊤).inv h0.symm).trans (Iso.hom_inv_id_apply _ _)
    have hall : ∀ ω : Ω[A⁄R],
        φ.val.app (op ⊤) (tilde.toOpen M ⊤ ω) =
          Ω.presheaf.map (homOfLE him.le).op (relativeDifferentialsSectionsEquiv R X U ω) := by
      intro ω
      have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        rw [relativeDifferentialsSectionsEquiv_D]
        refine (congrArg ((relativeDifferentialsRestrictIso R f).inv.val.app (op ⊤))
          (relativeDifferentialsSpecIso_inv_app_toOpen R A ⊤ a)).trans ?_
        refine (relativeDifferentialsRestrictIso_inv_app_d R f ⊤ _).trans ?_
        rw [hha a]
        exact (X.universalDerivation R).d_map (homOfLE him.le).op a
      | zero =>
        simp only [map_zero]
        exact map_zero (φ.val.app (op ⊤)).hom
      | add x y _ _ hx hy =>
        rw [map_add, map_add, map_add, ← hx, ← hy]
        exact map_add (φ.val.app (op ⊤)).hom _ _
      | smul a x _ hx =>
        rw [LinearEquiv.map_smul, Scheme.Modules.map_smul, ← hx, ← hha a]
        let r : (Spec A).ringCatSheaf.obj.obj (op ⊤) := algebraMap A Γ(Spec A, ⊤) a
        let y : (tilde M).val.obj (op ⊤) := (tilde.toOpen M ⊤) x
        have hsm1 : ((tilde.toOpen M ⊤) (a • x) : (tilde M).val.obj (op ⊤)) = r • y :=
          (tilde.toOpen M ⊤).hom.map_smul a x
        exact (congrArg (φ.val.app (op ⊤)).hom hsm1).trans
          ((φ.val.app (op ⊤)).hom.map_smul r y)
    exact fun i ↦ hall (m i)
  have hlhs :
      (((restrictExteriorPowerIso f q).hom.app Ω).val.app (op ⊤))
        (((SheafOfModules.exteriorPower (Spec A).sheaf q).map φ).val.app (op ⊤)
          ((tildeExteriorPowerIso q M).hom.val.app (op ⊤)
            (tilde.toOpen (M.exteriorPower q) ⊤ (ModuleCat.exteriorPower.mk m)))) =
      sheafWedge R X q (f ''ᵁ ⊤)
        (fun i ↦ Ω.presheaf.map (homOfLE him.le).op
          (relativeDifferentialsSectionsEquiv R X U (m i))) :=
    hstep.trans (congrArg (sheafWedge R X q (f ''ᵁ ⊤)) (funext hφ))
  have hrhs : ΛΩ.fromSpecSectionsEquiv U.property
      (sheafWedge R X q U.1 (fun j ↦ relativeDifferentialsSectionsEquiv R X U (m j))) =
      sheafWedge R X q (f ''ᵁ ⊤)
        (fun i ↦ Ω.presheaf.map (homOfLE him.le).op
          (relativeDifferentialsSectionsEquiv R X U (m i))) := by
    refine (Scheme.Modules.fromSpecSectionsEquiv_apply ΛΩ U.property _).trans ?_
    exact sheafWedge_map R X q (homOfLE him.le) _
  exact hlhs.trans hrhs.symm

lemma extPowerMap_ιMulti {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (q : ℕ) (m : Fin q → Ω[A⁄R]) :
    extPowerMap R A f q (exteriorPower.ιMulti A q m) =
      exteriorPower.ιMulti B q (fun i ↦ kaehlerAlgMap f (m i)) := by
  apply Subtype.ext
  rw [extPowerMap_coe, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
  induction q with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil, map_one]
  | succ q ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, extAlgMap_ι_eq_kaehlerAlgMap,
      ih (Matrix.vecTail m), ExteriorAlgebra.ιMulti_succ_apply]
    rfl

lemma omegaExtPowerSectionsEquiv_natural (q : ℕ) {U V : X.affineOpens} (hVU : V.1 ≤ U.1) :
    let _ : Algebra R Γ(X, U) := openAlgebra R X U.1
    let _ : Algebra R Γ(X, V) := openAlgebra R X V.1
    ∀ ω : ⋀[Γ(X, U)]^q Ω[Γ(X, U)⁄R],
      (omegaExtPower R X q).presheaf.map (homOfLE hVU).op
          (omegaExtPowerSectionsEquiv R X q U ω) =
        omegaExtPowerSectionsEquiv R X q V (extPowerMap R Γ(X, U) (resAlgHom R X hVU) q ω) := by
  dsimp only
  let _ : Algebra R Γ(X, U) := openAlgebra R X U.1
  let _ : Algebra R Γ(X, V) := openAlgebra R X V.1
  intro ω
  have hω : ω ∈ Submodule.span Γ(X, U)
      (Set.range (exteriorPower.ιMulti Γ(X, U) q (M := Ω[Γ(X, U)⁄R]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hω using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    rw [omegaExtPowerSectionsEquiv_ιMulti, sheafWedge_map, extPowerMap_ιMulti,
      omegaExtPowerSectionsEquiv_ιMulti]
    refine congrArg (sheafWedge R X q V.1) (funext fun j ↦ ?_)
    exact relativeDifferentialsSectionsEquiv_natural R X hVU (m j)
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    have h1 := (omegaExtPowerSectionsEquiv R X q U).map_smul a x
    have h2 := Scheme.Modules.map_smul (omegaExtPower R X q) (homOfLE hVU) a
      (omegaExtPowerSectionsEquiv R X q U x)
    have h3 := extPowerMap_smul R Γ(X, U) (resAlgHom R X hVU) q a x
    have h4 := (omegaExtPowerSectionsEquiv R X q V).map_smul
      (X.presheaf.map (homOfLE hVU).op a) (extPowerMap R Γ(X, U) (resAlgHom R X hVU) q x)
    refine (congrArg ((omegaExtPower R X q).presheaf.map (homOfLE hVU).op) h1).trans ?_
    refine h2.trans ?_
    refine (congrArg (X.presheaf.map (homOfLE hVU).op a • ·) hx).trans ?_
    refine h4.symm.trans ?_
    refine congrArg (omegaExtPowerSectionsEquiv R X q V) ?_
    exact (congrArg (· • extPowerMap R Γ(X, U) (resAlgHom R X hVU) q x)
      (resAlgHom_apply R X hVU a).symm).trans h3.symm

end OmegaExtPower

/-! ### Section 2: Affine Reductions and Restriction of Local Frobenius Lifts -/

section FrobLiftRestriction

variable (p : ℕ) [hp : Fact p.Prime] {k W₂ : Type u}
  [Field k] [CharP k p] [CommRing W₂] [Algebra W₂ k]
  {Xtilde X : Scheme.{u}} [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
  {g : X ⟶ Xtilde}

/-- On an affine open `U` of `Xtilde`, `g ⁻¹ᵁ U` is affine. -/
lemma isAffineOpen_preimage_lift
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    {U : Xtilde.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (g ⁻¹ᵁ U) := by
  have _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  exact hU.preimage g

/-- Reduction algebra structure `Γ(Xtilde, U) → Γ(X, g ⁻¹ᵁ U)`. -/
@[expose, instance_reducible]
def liftRingAlgebra (g : X ⟶ Xtilde) (U : Xtilde.Opens) :
    Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) :=
  (g.app U).hom.toAlgebra

/-- The `W₂`-algebra structure on `Γ(X, g ⁻¹ᵁ U)` via `W₂ → Γ(Xtilde, U) → Γ(X, g ⁻¹ᵁ U)`. -/
@[expose, instance_reducible]
def openAlgebraW2 (g : X ⟶ Xtilde) (U : Xtilde.Opens) : Algebra W₂ Γ(X, g ⁻¹ᵁ U) :=
  ((g.app U).hom.comp ((Xtilde.baseRingToStructurePresheaf W₂).app (op U)).hom).toAlgebra

lemma isScalarTower_W2_lift (g : X ⟶ Xtilde) (U : Xtilde.Opens) :
    let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
    let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
    let _ : Algebra W₂ Γ(X, g ⁻¹ᵁ U) := openAlgebraW2 g U
    IsScalarTower W₂ Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) :=
  let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
  let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
  let _ : Algebra W₂ Γ(X, g ⁻¹ᵁ U) := openAlgebraW2 g U
  IsScalarTower.of_algebraMap_eq' rfl

lemma isScalarTower_W2_k
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    (U : Xtilde.Opens) :
    let _ : Algebra k Γ(X, g ⁻¹ᵁ U) := openAlgebra k X (g ⁻¹ᵁ U)
    let _ : Algebra W₂ Γ(X, g ⁻¹ᵁ U) := openAlgebraW2 g U
    IsScalarTower W₂ k Γ(X, g ⁻¹ᵁ U) :=
  Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U H.toCommSq

lemma isPushout_open_lift
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    {U : Xtilde.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
    let _ : Algebra k Γ(X, g ⁻¹ᵁ U) := openAlgebra k X (g ⁻¹ᵁ U)
    let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
    let _ : Algebra W₂ Γ(X, g ⁻¹ᵁ U) := openAlgebraW2 g U
    let _ : IsScalarTower W₂ Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := isScalarTower_W2_lift g U
    let _ : IsScalarTower W₂ k Γ(X, g ⁻¹ᵁ U) := isScalarTower_W2_k H U
    Algebra.IsPushout W₂ k Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := by
  dsimp only
  let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
  let _ : Algebra k Γ(X, g ⁻¹ᵁ U) := openAlgebra k X (g ⁻¹ᵁ U)
  let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
  let _ : Algebra W₂ Γ(X, g ⁻¹ᵁ U) := openAlgebraW2 g U
  have _ : IsScalarTower W₂ Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := isScalarTower_W2_lift g U
  have _ : IsScalarTower W₂ k Γ(X, g ⁻¹ᵁ U) := isScalarTower_W2_k H U
  have hp := Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H hU
  exact CommRingCat.isPushout_iff_isPushout.mp hp

lemma smooth_open_of_smooth (R : Type u) [CommRing R] (Y : Scheme.{u}) [Y.Over (Spec (.of R))]
    [Smooth (Y ↘ Spec (.of R))] {U : Y.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra R Γ(Y, U) := openAlgebra R Y U
    Algebra.Smooth R Γ(Y, U) := by
  dsimp only
  let _ : Algebra R Γ(Y, U) := openAlgebra R Y U
  let _ : hU.fromSpec.IsOver (Spec (.of R)) := isOver_fromSpec R Y ⟨U, hU⟩
  have _ : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, U)))) := by
    have hc : Smooth (hU.fromSpec ≫ Y ↘ Spec (.of R)) := inferInstance
    rw [HomIsOver.comp_over (f := hU.fromSpec) (S := Spec (.of R))] at hc
    exact hc
  exact RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hs)

lemma isOpenImmersion_specMap_res {Y : Scheme.{u}} {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) :
    IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE hVU).op)) := by
  have _ : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have _ : IsOpenImmersion hV.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hV
  have hcomp : Spec.map (Y.presheaf.map (homOfLE hVU).op) ≫ hU.fromSpec = hV.fromSpec :=
    hU.map_fromSpec hV (homOfLE hVU).op
  have _ : IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE hVU).op) ≫ hU.fromSpec) := by
    rw [hcomp]; infer_instance
  exact IsOpenImmersion.of_comp (Spec.map (Y.presheaf.map (homOfLE hVU).op)) hU.fromSpec

lemma specMap_frobLift_base (hW : PrimeFieldModP2Lift p k W₂)
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))]
    {U : Xtilde.Opens} (hU : IsAffineOpen U)
    (Fl : let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
      Γ(Xtilde, U) →ₐ[W₂] Γ(Xtilde, U))
    (hFl : let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
      let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
      IsFrobLift p Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) Fl)
    (x : Spec Γ(Xtilde, U)) :
    let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
    (Spec.map (CommRingCat.ofHom Fl.toRingHom)) x = x := by
  dsimp only
  let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
  let _ : Algebra k Γ(X, g ⁻¹ᵁ U) := openAlgebra k X (g ⁻¹ᵁ U)
  let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
  let _ : Algebra W₂ Γ(X, g ⁻¹ᵁ U) := openAlgebraW2 g U
  have _ : IsScalarTower W₂ Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := isScalarTower_W2_lift g U
  have _ : IsScalarTower W₂ k Γ(X, g ⁻¹ᵁ U) := isScalarTower_W2_k H U
  have _ : Algebra.IsPushout W₂ k Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := isPushout_open_lift H hU
  have _ : Algebra.Smooth W₂ Γ(Xtilde, U) := smooth_open_of_smooth W₂ Xtilde hU
  dsimp only at hFl
  obtain ⟨m, hm⟩ := isNilpotent_ker_algebraMap_lift hW Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U)
  apply PrimeSpectrum.ext
  ext a
  have hdiff : Fl a - a ^ p ∈ x.asIdeal := by
    have hker : Fl a - a ^ p ∈ RingHom.ker (algebraMap Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U)) := by
      rw [RingHom.mem_ker, map_sub, map_pow, hFl a, sub_self]
    have hpow : (Fl a - a ^ p) ^ m = 0 := by
      have hmem : (Fl a - a ^ p) ^ m ∈
          (RingHom.ker (algebraMap Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U))) ^ m := Ideal.pow_mem_pow hker m
      rw [hm, Ideal.zero_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    exact x.isPrime.mem_of_pow_mem m (hpow.symm ▸ x.asIdeal.zero_mem)
  change Fl a ∈ x.asIdeal ↔ a ∈ x.asIdeal
  constructor
  · intro ha
    have hap : a ^ p ∈ x.asIdeal := by
      have hsub := x.asIdeal.sub_mem ha hdiff
      simpa only [sub_sub_cancel] using hsub
    exact x.isPrime.mem_of_pow_mem p hap
  · intro ha
    have hap : a ^ p ∈ x.asIdeal := Ideal.pow_mem_of_mem x.asIdeal ha p hp.out.pos
    have hadd := x.asIdeal.add_mem hdiff hap
    simpa only [sub_add_cancel] using hadd

/-- Canonical restriction of a Frobenius lift `Fl` on an affine open `U ⊆ Xtilde` to any smaller
affine open `V ≤ U`. -/
def restrictFrobLift (hW : PrimeFieldModP2Lift p k W₂)
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))]
    {U V : Xtilde.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U)
    (Fl : let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
      Γ(Xtilde, U) →ₐ[W₂] Γ(Xtilde, U))
    (hFl : let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
      let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
      IsFrobLift p Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) Fl) :
    let _ : Algebra W₂ Γ(Xtilde, V) := openAlgebra W₂ Xtilde V
    Γ(Xtilde, V) →ₐ[W₂] Γ(Xtilde, V) :=
  let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
  let _ : Algebra W₂ Γ(Xtilde, V) := openAlgebra W₂ Xtilde V
  let j := Spec.map (Xtilde.presheaf.map (homOfLE hVU).op)
  have _ : IsOpenImmersion j := isOpenImmersion_specMap_res hU hV hVU
  let φ := Spec.map (CommRingCat.ofHom Fl.toRingHom)
  have hrange : Set.range (j ≫ φ) ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    exact (specMap_frobLift_base p hW H hU Fl hFl (j y)).symm
  let fV := IsOpenImmersion.lift j (j ≫ φ) hrange
  let ψ : Γ(Xtilde, V) ⟶ Γ(Xtilde, V) := (Spec.fullyFaithful.preimage fV).unop
  have hψ_spec : Spec.map ψ = fV := Spec.fullyFaithful.map_preimage fV
  have hcomm : Xtilde.presheaf.map (homOfLE hVU).op ≫ ψ =
      CommRingCat.ofHom Fl.toRingHom ≫ Xtilde.presheaf.map (homOfLE hVU).op := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hψ_spec]
    exact IsOpenImmersion.lift_fac j (j ≫ φ) hrange
  { toRingHom := ψ.hom
    commutes' r := by
      have hres := ConcreteCategory.congr_hom hcomm (algebraMap W₂ Γ(Xtilde, U) r)
      have hnat : Xtilde.presheaf.map (homOfLE hVU).op (algebraMap W₂ Γ(Xtilde, U) r) =
          algebraMap W₂ Γ(Xtilde, V) r :=
        ((Xtilde.baseRingToStructurePresheaf W₂).naturality_apply (homOfLE hVU).op r).symm
      have hfl : Fl (algebraMap W₂ Γ(Xtilde, U) r) = algebraMap W₂ Γ(Xtilde, U) r :=
        Fl.commutes r
      change ψ (algebraMap W₂ Γ(Xtilde, V) r) = algebraMap W₂ Γ(Xtilde, V) r
      rw [← hnat]
      exact hres.trans (congrArg (Xtilde.presheaf.map (homOfLE hVU).op) hfl) }

lemma restrictFrobLift_res (hW : PrimeFieldModP2Lift p k W₂)
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))]
    {U V : Xtilde.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U)
    (Fl : let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
      Γ(Xtilde, U) →ₐ[W₂] Γ(Xtilde, U))
    (hFl : let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
      let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
      IsFrobLift p Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) Fl)
    (x : Γ(Xtilde, U)) :
    restrictFrobLift p hW H hU hV hVU Fl hFl (Xtilde.presheaf.map (homOfLE hVU).op x) =
      Xtilde.presheaf.map (homOfLE hVU).op (Fl x) := by
  let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
  let _ : Algebra W₂ Γ(Xtilde, V) := openAlgebra W₂ Xtilde V
  let j := Spec.map (Xtilde.presheaf.map (homOfLE hVU).op)
  have _ : IsOpenImmersion j := isOpenImmersion_specMap_res hU hV hVU
  let φ := Spec.map (CommRingCat.ofHom Fl.toRingHom)
  have hcomm : Xtilde.presheaf.map (homOfLE hVU).op ≫
      CommRingCat.ofHom (restrictFrobLift p hW H hU hV hVU Fl hFl).toRingHom =
      CommRingCat.ofHom Fl.toRingHom ≫ Xtilde.presheaf.map (homOfLE hVU).op := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    change Spec.map (Spec.fullyFaithful.preimage _).unop ≫ j = j ≫ φ
    refine (congrArg (· ≫ j) (Spec.fullyFaithful.map_preimage _)).trans ?_
    exact IsOpenImmersion.lift_fac j (j ≫ φ) _
  exact ConcreteCategory.congr_hom hcomm x

lemma isFrobLift_restrictFrobLift (hW : PrimeFieldModP2Lift p k W₂)
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))]
    {U V : Xtilde.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U)
    (Fl : let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
      Γ(Xtilde, U) →ₐ[W₂] Γ(Xtilde, U))
    (hFl : let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
      let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
      IsFrobLift p Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) Fl) :
    let _ : Algebra W₂ Γ(Xtilde, V) := openAlgebra W₂ Xtilde V
    let _ : Algebra Γ(Xtilde, V) Γ(X, g ⁻¹ᵁ V) := liftRingAlgebra g V
    IsFrobLift p Γ(Xtilde, V) Γ(X, g ⁻¹ᵁ V) (restrictFrobLift p hW H hU hV hVU Fl hFl) := by
  dsimp only
  dsimp only at hFl
  let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
  let _ : Algebra W₂ Γ(Xtilde, V) := openAlgebra W₂ Xtilde V
  let _ : Algebra k Γ(X, g ⁻¹ᵁ U) := openAlgebra k X (g ⁻¹ᵁ U)
  let _ : Algebra k Γ(X, g ⁻¹ᵁ V) := openAlgebra k X (g ⁻¹ᵁ V)
  let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
  let _ : Algebra Γ(Xtilde, V) Γ(X, g ⁻¹ᵁ V) := liftRingAlgebra g V
  have hpU : (p : Γ(X, g ⁻¹ᵁ U)) = 0 := by
    rw [← map_natCast (algebraMap k Γ(X, g ⁻¹ᵁ U)), CharP.cast_eq_zero, map_zero]
  have hpV : (p : Γ(X, g ⁻¹ᵁ V)) = 0 := by
    rw [← map_natCast (algebraMap k Γ(X, g ⁻¹ᵁ V)), CharP.cast_eq_zero, map_zero]
  let frobU := CommRingCat.ofHom (TauCeti.powRingHom Γ(X, g ⁻¹ᵁ U) p hpU)
  let frobV := CommRingCat.ofHom (TauCeti.powRingHom Γ(X, g ⁻¹ᵁ V) p hpV)
  let resX := X.presheaf.map (homOfLE (preimage_le_preimage g hVU)).op
  let resT := Xtilde.presheaf.map (homOfLE hVU).op
  let flU := CommRingCat.ofHom Fl.toRingHom
  let flV := CommRingCat.ofHom (restrictFrobLift p hW H hU hV hVU Fl hFl).toRingHom
  have _ : IsOpenImmersion (Spec.map resT) := isOpenImmersion_specMap_res hU hV hVU
  have h1 : resT ≫ flV = flU ≫ resT := by
    ext x; exact restrictFrobLift_res p hW H hU hV hVU Fl hFl x
  have h2 : flU ≫ g.app U = g.app U ≫ frobU := by
    ext x
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      TauCeti.powRingHom_apply, flU, frobU]
    exact hFl x
  have h3 : frobU ≫ resX = resX ≫ frobV := by
    ext a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      TauCeti.powRingHom_apply, frobU, frobV]
    exact map_pow resX.hom a p
  have h4 : resT ≫ g.app V = g.app U ≫ resX := g.naturality (homOfLE hVU).op
  have hSpec : Spec.map (flV ≫ g.app V) = Spec.map (g.app V ≫ frobV) := by
    rw [← cancel_mono (Spec.map resT), ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    calc
      resT ≫ flV ≫ g.app V = (resT ≫ flV) ≫ g.app V := (Category.assoc _ _ _).symm
      _ = (flU ≫ resT) ≫ g.app V := by rw [h1]
      _ = flU ≫ (resT ≫ g.app V) := Category.assoc _ _ _
      _ = flU ≫ (g.app U ≫ resX) := by rw [h4]
      _ = (flU ≫ g.app U) ≫ resX := (Category.assoc _ _ _).symm
      _ = (g.app U ≫ frobU) ≫ resX := by rw [h2]
      _ = g.app U ≫ (frobU ≫ resX) := Category.assoc _ _ _
      _ = g.app U ≫ (resX ≫ frobV) := by rw [h3]
      _ = (g.app U ≫ resX) ≫ frobV := (Category.assoc _ _ _).symm
      _ = (resT ≫ g.app V) ≫ frobV := by rw [← h4]
      _ = resT ≫ g.app V ≫ frobV := Category.assoc _ _ _
  intro y
  have hy := ConcreteCategory.congr_hom (Spec.map_injective hSpec) y
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    TauCeti.powRingHom_apply, flV, frobV] at hy
  exact hy

lemma restrictFrobLift_natural (hW : PrimeFieldModP2Lift p k W₂)
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))]
    {U V W : Xtilde.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW' : IsAffineOpen W)
    (hVU : V ≤ U) (hWV : W ≤ V)
    (Fl : let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
      Γ(Xtilde, U) →ₐ[W₂] Γ(Xtilde, U))
    (hFl : let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
      let _ : Algebra Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) := liftRingAlgebra g U
      IsFrobLift p Γ(Xtilde, U) Γ(X, g ⁻¹ᵁ U) Fl)
    (x : Γ(Xtilde, V)) :
    Xtilde.presheaf.map (homOfLE hWV).op
        (restrictFrobLift p hW H hU hV hVU Fl hFl x) =
      restrictFrobLift p hW H hU hW' (hWV.trans hVU) Fl hFl
        (Xtilde.presheaf.map (homOfLE hWV).op x) := by
  let _ : Algebra W₂ Γ(Xtilde, U) := openAlgebra W₂ Xtilde U
  let _ : Algebra W₂ Γ(Xtilde, V) := openAlgebra W₂ Xtilde V
  let _ : Algebra W₂ Γ(Xtilde, W) := openAlgebra W₂ Xtilde W
  let resUV := Xtilde.presheaf.map (homOfLE hVU).op
  let resVW := Xtilde.presheaf.map (homOfLE hWV).op
  let resUW := Xtilde.presheaf.map (homOfLE (hWV.trans hVU)).op
  have hcomp : resUV ≫ resVW = resUW := by
    rw [← Functor.map_comp]; rfl
  let flU := CommRingCat.ofHom Fl.toRingHom
  let flV := CommRingCat.ofHom (restrictFrobLift p hW H hU hV hVU Fl hFl).toRingHom
  let flW := CommRingCat.ofHom (restrictFrobLift p hW H hU hW' (hWV.trans hVU) Fl hFl).toRingHom
  have _ : IsOpenImmersion (Spec.map resUV) := isOpenImmersion_specMap_res hU hV hVU
  have hV_res : resUV ≫ flV = flU ≫ resUV := by
    ext a; exact restrictFrobLift_res p hW H hU hV hVU Fl hFl a
  have hW_res : resUW ≫ flW = flU ≫ resUW := by
    ext a; exact restrictFrobLift_res p hW H hU hW' (hWV.trans hVU) Fl hFl a
  have hSpec : Spec.map (flV ≫ resVW) = Spec.map (resVW ≫ flW) := by
    rw [← cancel_mono (Spec.map resUV), ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    calc
      resUV ≫ flV ≫ resVW = (resUV ≫ flV) ≫ resVW := (Category.assoc _ _ _).symm
      _ = (flU ≫ resUV) ≫ resVW := by rw [hV_res]
      _ = flU ≫ (resUV ≫ resVW) := Category.assoc _ _ _
      _ = flU ≫ resUW := by rw [hcomp]
      _ = resUW ≫ flW := hW_res.symm
      _ = (resUV ≫ resVW) ≫ flW := by rw [hcomp]
      _ = resUV ≫ resVW ≫ flW := Category.assoc _ _ _
  exact ConcreteCategory.congr_hom (Spec.map_injective hSpec) x

end FrobLiftRestriction

/-! ### Section 3: Simplex Open-Intersection Inclusion Lemmas -/

section SimplexOpenLemmas

lemma openInter_le_vertex {Y : Scheme.{u}} {M : ℕ} (U : Fin M → Y.Opens) :
    ∀ {r : ℕ} (α : Simplex M r) (j : Fin (r + 1)), openInter U α ≤ U (α.1 j)
  | 0, α, j => by
    have hα : α = Simplex.single (α.1 j) := by
      apply Subtype.ext; funext m
      have hm : m = j := Fin.ext (by omega)
      subst hm; rfl
    rw [hα, openInter_single]; rfl
  | r + 1, α, j => by
    have hex : ∃ k : Fin (r + 2), k ≠ j := by
      by_cases hj : j = 0
      · exact ⟨Fin.succ 0, by rw [hj]; exact Fin.succ_ne_zero 0⟩
      · exact ⟨0, Ne.symm hj⟩
    obtain ⟨k, hkj⟩ := hex
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj.symm
    exact (openInter_le_face U α k).trans (openInter_le_vertex U (α.face k) m)

private lemma strictMono_eq_of_range_eq {r M : ℕ} {f g : Fin r → Fin M}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hall : ∀ (m : ℕ) (hm : m < r), f ⟨m, hm⟩ = g ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let i : Fin r := ⟨m, hm⟩
      have hf_mem : f i ∈ Finset.univ.image g := by
        rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      have hg_mem : g i ∈ Finset.univ.image f := by
        rw [himg]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)
      obtain ⟨j₁, -, hj₁⟩ := Finset.mem_image.mp hf_mem
      obtain ⟨j₂, -, hj₂⟩ := Finset.mem_image.mp hg_mem
      have hle1 : i ≤ j₁ := by
        by_contra hlt
        have hlt' : j₁ < i := not_le.mp hlt
        have heq : f j₁ = g j₁ := ih j₁.1 hlt' j₁.2
        have hltf : f j₁ < f i := hf hlt'
        rw [heq, hj₁] at hltf
        exact lt_irrefl _ hltf
      have hle2 : i ≤ j₂ := by
        by_contra hlt
        have hlt' : j₂ < i := not_le.mp hlt
        have heq : f j₂ = g j₂ := ih j₂.1 hlt' j₂.2
        have hltg : g j₂ < g i := hg hlt'
        rw [← heq, hj₂] at hltg
        exact lt_irrefl _ hltg
      have h1 : g i ≤ f i := by rw [← hj₁]; exact hg.monotone hle1
      have h2 : f i ≤ g i := by rw [← hj₂]; exact hf.monotone hle2
      exact le_antisymm h2 h1
  funext i
  exact hall i.1 i.2

lemma openInter_le_of_sub {Y : Scheme.{u}} {M : ℕ} (U : Fin M → Y.Opens)
    {r₁ r₂ : ℕ} {α : Simplex M r₁} {β : Simplex M r₂} (h : α.Sub β) :
    openInter U β ≤ openInter U α := by
  induction r₂ generalizing r₁ with
  | zero =>
    have hle : r₁ + 1 ≤ 1 := by
      have hsub : Finset.univ.image α.1 ⊆ Finset.univ.image β.1 := by
        intro v hv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨j, hj⟩ := h.exists_eq i
        rw [hj]; exact Finset.mem_image_of_mem β.1 (Finset.mem_univ j)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ α.2.injective,
        Finset.card_image_of_injective _ β.2.injective, Finset.card_fin, Finset.card_fin] at hc
      exact hc
    have hr1 : r₁ = 0 := by omega
    subst hr1
    have hαβ : α = β := by
      apply Subtype.ext; funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      obtain ⟨j, hj⟩ := h.exists_eq 0
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0; exact hj
    rw [hαβ]
  | succ r₂ ih =>
    have hsub : Finset.univ.image α.1 ⊆ Finset.univ.image β.1 := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j, hj⟩ := h.exists_eq i
      rw [hj]; exact Finset.mem_image_of_mem β.1 (Finset.mem_univ j)
    have hcard : r₁ + 1 ≤ r₂ + 2 := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ α.2.injective,
        Finset.card_image_of_injective _ β.2.injective, Finset.card_fin, Finset.card_fin] at hc
      exact hc
    by_cases heq : r₁ = r₂ + 1
    · subst heq
      have himg : Finset.univ.image α.1 = Finset.univ.image β.1 := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [Finset.card_image_of_injective _ α.2.injective,
          Finset.card_image_of_injective _ β.2.injective]
      have hαβ : α = β := Subtype.ext (strictMono_eq_of_range_eq α.2 β.2 himg)
      rw [hαβ]
    · have hlt : (Finset.univ.image α.1).card < (Finset.univ.image β.1).card := by
        rw [Finset.card_image_of_injective _ α.2.injective,
          Finset.card_image_of_injective _ β.2.injective, Finset.card_fin, Finset.card_fin]
        omega
      obtain ⟨v, hvβ, hvα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hvβ
      have hsub_face : α.Sub (β.face k) := fun i ↦ by
        obtain ⟨j, hj⟩ := h.exists_eq i
        have hjk : j ≠ k := by
          intro hEq; subst hEq
          exact hvα (hj ▸ Finset.mem_image_of_mem α.1 (Finset.mem_univ i))
        obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hjk
        exact ⟨m, hj⟩
      exact (openInter_le_face U β k).trans (ih hsub_face)

end SimplexOpenLemmas

/-! ### Section 4: Existence of Liftable Good Covers -/

section LiftedCover

variable (p : ℕ) (k W₂ : Type u) [Field k] [CommRing W₂]
  (Xtilde X : Scheme.{u}) [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
  (g : X ⟶ Xtilde) (n : ℕ) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)

/-- A finite affine open cover of a smooth separated `W₂`-lift `Xtilde` whose pullback covers `X`,
trivializes `L`, admits étale coordinates over `k[X₀, …, X_{n-1}]`, and carries vertex Frobenius
lifts. -/
structure LiftedFrobCover where
  /-- Number of opens in the finite cover. -/
  size : ℕ
  /-- Affine opens of `Xtilde` lifting the cover. -/
  openLift : Fin size → Xtilde.Opens
  /-- Each lifted open is affine. -/
  isAffineLift : ∀ i, IsAffineOpen (openLift i)
  /-- The pulled-back opens cover `X`. -/
  iSup_openCover : (⨆ i, g ⁻¹ᵁ openLift i) = ⊤
  /-- Trivializing open of `L` containing each cover open. -/
  trivOpen : Fin size → X.Opens
  /-- Each cover open lies in its trivializing open. -/
  openCover_le_trivOpen : ∀ i, g ⁻¹ᵁ openLift i ≤ trivOpen i
  /-- Rank-one trivialization of `L` on each `trivOpen i`. -/
  triv : ∀ i, SheafOfModules.free (R := X.ringCatSheaf.over (trivOpen i)) PUnit ≅
    L.obj.over (trivOpen i)
  /-- Étale coordinate map `k[X₀, …, X_{n-1}] → Γ(X, g ⁻¹ᵁ openLift i)`. -/
  etaleCoord : ∀ i, PolyRing k n →+* Γ(X, g ⁻¹ᵁ openLift i)
  /-- Compatibility of `etaleCoord i` with the `k`-algebra structure. -/
  etaleCoord_comp_C : ∀ i,
    (etaleCoord i).comp MvPolynomial.C =
      ((X.baseRingToStructurePresheaf k).app (op (g ⁻¹ᵁ openLift i))).hom
  /-- Each `etaleCoord i` is étale. -/
  etaleCoord_etale : ∀ i, (etaleCoord i).Etale
  /-- Local Frobenius lift on each lifted open `openLift i`. -/
  vertexFrobLift : ∀ i,
    let _ : Algebra W₂ Γ(Xtilde, openLift i) := openAlgebra W₂ Xtilde (openLift i)
    Γ(Xtilde, openLift i) →ₐ[W₂] Γ(Xtilde, openLift i)
  /-- Each `vertexFrobLift i` lifts Frobenius modulo `p`. -/
  isFrobLift_vertex : ∀ i,
    let _ : Algebra W₂ Γ(Xtilde, openLift i) := openAlgebra W₂ Xtilde (openLift i)
    let _ : Algebra Γ(Xtilde, openLift i) Γ(X, g ⁻¹ᵁ openLift i) :=
      liftRingAlgebra g (openLift i)
    IsFrobLift p Γ(Xtilde, openLift i) Γ(X, g ⁻¹ᵁ openLift i) (vertexFrobLift i)

namespace LiftedFrobCover

variable {p k W₂ Xtilde X g n L}

/-- The pulled-back finite affine open cover of `X`. -/
@[expose]
def openCover (C : LiftedFrobCover p k W₂ Xtilde X g n L) : Fin C.size → X.Opens :=
  fun i ↦ g ⁻¹ᵁ C.openLift i

@[simp]
lemma openCover_apply (C : LiftedFrobCover p k W₂ Xtilde X g n L) (i : Fin C.size) :
    C.openCover i = g ⁻¹ᵁ C.openLift i := by rfl

lemma openInter_openCover_eq (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ}
    (α : Simplex C.size r) :
    openInter C.openCover α = g ⁻¹ᵁ openInter C.openLift α :=
  openInter_preimage g C.openLift α

lemma isAffineOpen_finsetInf_lift [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    (C : LiftedFrobCover p k W₂ Xtilde X g n L)
    (s : Finset (Fin C.size)) (hs : s.Nonempty) :
    IsAffineOpen (s.inf C.openLift) := by
  have _ : IsSeparated (terminal.from Xtilde) := by
    rw [← terminal.comp_from (Xtilde ↘ Spec (.of W₂))]
    infer_instance
  have _ : IsAffineHom (pullback.diagonal (terminal.from Xtilde)) := inferInstance
  have heq : s.inf C.openLift = ⨅ i ∈ (s : Set (Fin C.size)), C.openLift i := by
    rw [Finset.inf_eq_iInf]; rfl
  rw [heq]
  exact IsAffineOpen.biInf (s : Set (Fin C.size)) (Finset.finite_toSet s) hs
    (fun i _ ↦ C.isAffineLift i)

lemma isAffineOpen_finsetInf_openCover [Algebra W₂ k]
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    (C : LiftedFrobCover p k W₂ Xtilde X g n L)
    (s : Finset (Fin C.size)) (hs : s.Nonempty) :
    IsAffineOpen (s.inf C.openCover) := by
  have heq : s.inf C.openCover = g ⁻¹ᵁ (s.inf C.openLift) := by
    ext x; simp [openCover]
  rw [heq]
  exact isAffineOpen_preimage_lift H (C.isAffineOpen_finsetInf_lift s hs)

lemma isAffineOpen_openInter_lift [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ} (α : Simplex C.size r) :
    IsAffineOpen (openInter C.openLift α) :=
  isAffineOpen_openInter C.openLift C.isAffineOpen_finsetInf_lift α

lemma isAffineOpen_openInter_cover [Algebra W₂ k]
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ} (α : Simplex C.size r) :
    IsAffineOpen (openInter C.openCover α) :=
  isAffineOpen_openInter C.openCover (C.isAffineOpen_finsetInf_openCover H) α

/-- Étale polynomial algebra structure `PolyRing k n → Γ(X, g ⁻¹ᵁ openInter C.openLift α)` via the
0-th vertex of `α`. -/
@[expose, instance_reducible]
def polyAlgebra (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ}
    (α : Simplex C.size r) :
    Algebra (PolyRing k n) Γ(X, g ⁻¹ᵁ openInter C.openLift α) :=
  let hle : g ⁻¹ᵁ openInter C.openLift α ≤ g ⁻¹ᵁ C.openLift (α.1 0) :=
    preimage_le_preimage g (openInter_le_vertex C.openLift α 0)
  ((X.presheaf.map (homOfLE hle).op).hom.comp (C.etaleCoord (α.1 0))).toAlgebra

lemma isScalarTower_polyAlgebra (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ}
    (α : Simplex C.size r) :
    let _ : Algebra k Γ(X, g ⁻¹ᵁ openInter C.openLift α) :=
      openAlgebra k X (g ⁻¹ᵁ openInter C.openLift α)
    let _ : Algebra (PolyRing k n) Γ(X, g ⁻¹ᵁ openInter C.openLift α) := C.polyAlgebra α
    IsScalarTower k (PolyRing k n) Γ(X, g ⁻¹ᵁ openInter C.openLift α) := by
  dsimp only
  let _ : Algebra k Γ(X, g ⁻¹ᵁ openInter C.openLift α) :=
    openAlgebra k X (g ⁻¹ᵁ openInter C.openLift α)
  let _ : Algebra (PolyRing k n) Γ(X, g ⁻¹ᵁ openInter C.openLift α) := C.polyAlgebra α
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  let hle : g ⁻¹ᵁ openInter C.openLift α ≤ g ⁻¹ᵁ C.openLift (α.1 0) :=
    preimage_le_preimage g (openInter_le_vertex C.openLift α 0)
  have h1 : algebraMap (PolyRing k n) Γ(X, g ⁻¹ᵁ openInter C.openLift α)
      (algebraMap k (PolyRing k n) c) =
      X.presheaf.map (homOfLE hle).op
        ((C.etaleCoord (α.1 0)) (MvPolynomial.C c)) := rfl
  have h2 : (C.etaleCoord (α.1 0)) (MvPolynomial.C c) =
      (X.baseRingToStructurePresheaf k).app (op (g ⁻¹ᵁ C.openLift (α.1 0))) c :=
    RingHom.congr_fun (C.etaleCoord_comp_C (α.1 0)) c
  rw [h1, h2]
  exact (X.baseRingToStructurePresheaf k).naturality_apply (homOfLE hle).op c

lemma etale_polyAlgebra [Algebra W₂ k]
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ} (α : Simplex C.size r) :
    let _ : Algebra (PolyRing k n) Γ(X, g ⁻¹ᵁ openInter C.openLift α) := C.polyAlgebra α
    Algebra.Etale (PolyRing k n) Γ(X, g ⁻¹ᵁ openInter C.openLift α) := by
  dsimp only
  let _ : Algebra (PolyRing k n) Γ(X, g ⁻¹ᵁ openInter C.openLift α) := C.polyAlgebra α
  rw [← RingHom.etale_algebraMap]
  let hle : g ⁻¹ᵁ openInter C.openLift α ≤ g ⁻¹ᵁ C.openLift (α.1 0) :=
    preimage_le_preimage g (openInter_le_vertex C.openLift α 0)
  have hU : IsAffineOpen (g ⁻¹ᵁ C.openLift (α.1 0)) :=
    isAffineOpen_preimage_lift H (C.isAffineLift (α.1 0))
  have hV : IsAffineOpen (g ⁻¹ᵁ openInter C.openLift α) :=
    isAffineOpen_preimage_lift H (C.isAffineOpen_openInter_lift α)
  have _ : IsOpenImmersion (Spec.map (X.presheaf.map (homOfLE hle).op)) :=
    isOpenImmersion_specMap_res hU hV hle
  have het_res : (X.presheaf.map (homOfLE hle).op).hom.Etale :=
    HasRingHomProperty.Spec_iff (P := @Etale) |>.mp inferInstance
  exact RingHom.Etale.stableUnderComposition _ _ (C.etaleCoord_etale (α.1 0)) het_res

/-- Transition function `g(β 0, β 1)|_{U_β}` on `(r + 1)`-simplices satisfying
`e_{β 1}|_{U_β} = trans β • e_{β 0}|_{U_β}`. -/
@[expose]
def transFunc (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ}
    (β : Simplex C.size (r + 1)) : Γ(X, g ⁻¹ᵁ openInter C.openLift β) :=
  let h0 : g ⁻¹ᵁ openInter C.openLift β ≤ C.trivOpen (β.1 0) :=
    (preimage_le_preimage g (openInter_le_vertex C.openLift β 0)).trans
      (C.openCover_le_trivOpen (β.1 0))
  let h1 : g ⁻¹ᵁ openInter C.openLift β ≤ C.trivOpen (β.1 1) :=
    (preimage_le_preimage g (openInter_le_vertex C.openLift β 1)).trans
      (C.openCover_le_trivOpen (β.1 1))
  trivializationCoordinate L.obj (C.triv (β.1 0)) (homOfLE h0)
    (L.obj.presheaf.map (homOfLE h1).op (trivializationGenerator L.obj (C.triv (β.1 1))))

lemma transFunc_smul_gen (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ}
    (β : Simplex C.size (r + 1)) :
    let h0 : g ⁻¹ᵁ openInter C.openLift β ≤ C.trivOpen (β.1 0) :=
      (preimage_le_preimage g (openInter_le_vertex C.openLift β 0)).trans
        (C.openCover_le_trivOpen (β.1 0))
    let h1 : g ⁻¹ᵁ openInter C.openLift β ≤ C.trivOpen (β.1 1) :=
      (preimage_le_preimage g (openInter_le_vertex C.openLift β 1)).trans
        (C.openCover_le_trivOpen (β.1 1))
    L.obj.presheaf.map (homOfLE h1).op (trivializationGenerator L.obj (C.triv (β.1 1))) =
      C.transFunc β •
        L.obj.presheaf.map (homOfLE h0).op (trivializationGenerator L.obj (C.triv (β.1 0))) :=
  eq_trivializationCoordinate_smul_map_trivializationGenerator L.obj (C.triv (β.1 0)) _ _

lemma transFunc_res (C : LiftedFrobCover p k W₂ Xtilde X g n L)
    {r₁ r₂ : ℕ} {β₁ : Simplex C.size (r₁ + 1)} {β₂ : Simplex C.size (r₂ + 1)}
    (h : β₁.Sub β₂) (h0 : β₁.1 0 = β₂.1 0) (h1 : β₁.1 1 = β₂.1 1) :
    X.presheaf.map (homOfLE (preimage_le_preimage g (openInter_le_of_sub C.openLift h))).op
        (C.transFunc β₁) = C.transFunc β₂ := by
  let hle : g ⁻¹ᵁ openInter C.openLift β₂ ≤ g ⁻¹ᵁ openInter C.openLift β₁ :=
    preimage_le_preimage g (openInter_le_of_sub C.openLift h)
  let h10 : g ⁻¹ᵁ openInter C.openLift β₁ ≤ C.trivOpen (β₁.1 0) :=
    (preimage_le_preimage g (openInter_le_vertex C.openLift β₁ 0)).trans
      (C.openCover_le_trivOpen (β₁.1 0))
  let h11 : g ⁻¹ᵁ openInter C.openLift β₁ ≤ C.trivOpen (β₁.1 1) :=
    (preimage_le_preimage g (openInter_le_vertex C.openLift β₁ 1)).trans
      (C.openCover_le_trivOpen (β₁.1 1))
  change X.presheaf.map (homOfLE hle).op
    (trivializationCoordinate L.obj (C.triv (β₁.1 0)) (homOfLE h10)
      (L.obj.presheaf.map (homOfLE h11).op (trivializationGenerator L.obj (C.triv (β₁.1 1))))) = _
  rw [← trivializationCoordinate_map L.obj (C.triv (β₁.1 0)) (homOfLE h10) (homOfLE hle),
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  have hgen : ∀ (i₀ i₁ : Fin C.size) (hi₀ : β₁.1 0 = i₀) (hi₁ : β₁.1 1 = i₁)
      (ha : g ⁻¹ᵁ openInter C.openLift β₂ ≤ C.trivOpen i₀)
      (hb : g ⁻¹ᵁ openInter C.openLift β₂ ≤ C.trivOpen i₁),
      trivializationCoordinate L.obj (C.triv (β₁.1 0)) (homOfLE (hle.trans h10))
        (L.obj.presheaf.map (homOfLE (hle.trans h11)).op
          (trivializationGenerator L.obj (C.triv (β₁.1 1)))) =
      trivializationCoordinate L.obj (C.triv i₀) (homOfLE ha)
        (L.obj.presheaf.map (homOfLE hb).op (trivializationGenerator L.obj (C.triv i₁))) := by
    rintro _ _ rfl rfl _ _
    rfl
  exact hgen (β₂.1 0) (β₂.1 1) h0 h1 _ _

lemma transFunc_cocycle (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ}
    (γ : Simplex C.size (r + 2)) :
    C.transFunc γ *
        X.presheaf.map
          (homOfLE (preimage_le_preimage g
            (openInter_le_of_sub C.openLift (Simplex.Sub.face γ 0)))).op
          (C.transFunc (γ.face 0)) =
      X.presheaf.map
        (homOfLE (preimage_le_preimage g
          (openInter_le_of_sub C.openLift (Simplex.Sub.face γ 1)))).op
        (C.transFunc (γ.face 1)) := by
  let Uγ := g ⁻¹ᵁ openInter C.openLift γ
  let h0 : Uγ ≤ C.trivOpen (γ.1 0) :=
    (preimage_le_preimage g (openInter_le_vertex C.openLift γ 0)).trans
      (C.openCover_le_trivOpen (γ.1 0))
  let h1 : Uγ ≤ C.trivOpen (γ.1 1) :=
    (preimage_le_preimage g (openInter_le_vertex C.openLift γ 1)).trans
      (C.openCover_le_trivOpen (γ.1 1))
  let h2 : Uγ ≤ C.trivOpen (γ.1 2) :=
    (preimage_le_preimage g (openInter_le_vertex C.openLift γ 2)).trans
      (C.openCover_le_trivOpen (γ.1 2))
  let e0 := L.obj.presheaf.map (homOfLE h0).op (trivializationGenerator L.obj (C.triv (γ.1 0)))
  let e1 := L.obj.presheaf.map (homOfLE h1).op (trivializationGenerator L.obj (C.triv (γ.1 1)))
  let e2 := L.obj.presheaf.map (homOfLE h2).op (trivializationGenerator L.obj (C.triv (γ.1 2)))
  have he01 : e1 = C.transFunc γ • e0 := C.transFunc_smul_gen γ
  let hle0 : Uγ ≤ g ⁻¹ᵁ openInter C.openLift (γ.face 0) :=
    preimage_le_preimage g (openInter_le_of_sub C.openLift (Simplex.Sub.face γ 0))
  let hle1 : Uγ ≤ g ⁻¹ᵁ openInter C.openLift (γ.face 1) :=
    preimage_le_preimage g (openInter_le_of_sub C.openLift (Simplex.Sub.face γ 1))
  have he12 : e2 = X.presheaf.map (homOfLE hle0).op (C.transFunc (γ.face 0)) • e1 := by
    have hstep := congrArg (L.obj.presheaf.map (homOfLE hle0).op)
      (C.transFunc_smul_gen (γ.face 0))
    rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp] at hstep
    exact hstep
  have he02 : e2 = X.presheaf.map (homOfLE hle1).op (C.transFunc (γ.face 1)) • e0 := by
    have hstep := congrArg (L.obj.presheaf.map (homOfLE hle1).op)
      (C.transFunc_smul_gen (γ.face 1))
    rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp] at hstep
    exact hstep
  exact (existsUnique_eq_smul_map_trivializationGenerator L.obj (C.triv (γ.1 0))
    (homOfLE h0) e2).unique (by rw [he12, he01, smul_smul, mul_comm]) he02

/-- The `SimplicialFrobCover` associated to a `LiftedFrobCover`, with rings
`Γ(Xtilde, openInter C.openLift α)` and `Γ(X, g ⁻¹ᵁ openInter C.openLift α)`. -/
@[expose]
def toSimplicialFrobCover [Fact p.Prime] [CharP k p] [Algebra W₂ k]
    (hW : PrimeFieldModP2Lift p k W₂)
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))] [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    (C : LiftedFrobCover p k W₂ Xtilde X g n L) :
    SimplicialFrobCover p k W₂ hW C.size n where
  lift α := Γ(Xtilde, openInter C.openLift α)
  ring α := Γ(X, g ⁻¹ᵁ openInter C.openLift α)
  commRingLift _ := inferInstance
  commRing _ := inferInstance
  algebraW2Lift α := openAlgebra W₂ Xtilde (openInter C.openLift α)
  algebraW2 α := openAlgebraW2 g (openInter C.openLift α)
  algebraK α := openAlgebra k X (g ⁻¹ᵁ openInter C.openLift α)
  algebraLiftRing α := liftRingAlgebra g (openInter C.openLift α)
  isScalarTowerW2K α := isScalarTower_W2_k H (openInter C.openLift α)
  isScalarTowerW2Lift α := isScalarTower_W2_lift g (openInter C.openLift α)
  isPushout α := isPushout_open_lift H (C.isAffineOpen_openInter_lift α)
  smoothLift α := smooth_open_of_smooth W₂ Xtilde (C.isAffineOpen_openInter_lift α)
  algebraPoly α := C.polyAlgebra α
  isScalarTowerPoly α := C.isScalarTower_polyAlgebra α
  etalePoly α := C.etale_polyAlgebra H α
  resLift h := resAlgHom W₂ Xtilde (openInter_le_of_sub C.openLift h)
  res h := resAlgHom k X (preimage_le_preimage g (openInter_le_of_sub C.openLift h))
  res_compat h x := by
    change X.presheaf.map _ (g.app _ x) = g.app _ (Xtilde.presheaf.map _ x)
    exact ConcreteCategory.congr_hom (g.naturality _).symm x
  res_refl α x := by
    change X.presheaf.map (𝟙 _) x = x
    rw [CategoryTheory.Functor.map_id]; rfl
  res_comp h₁ h₂ x := by
    change X.presheaf.map _ (X.presheaf.map _ x) = X.presheaf.map _ x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  frobLift α j :=
    restrictFrobLift p hW H (C.isAffineLift (α.1 j)) (C.isAffineOpen_openInter_lift α)
      (openInter_le_vertex C.openLift α j) (C.vertexFrobLift (α.1 j)) (C.isFrobLift_vertex (α.1 j))
  isFrobLift α j :=
    isFrobLift_restrictFrobLift p hW H (C.isAffineLift (α.1 j)) (C.isAffineOpen_openInter_lift α)
      (openInter_le_vertex C.openLift α j) (C.vertexFrobLift (α.1 j)) (C.isFrobLift_vertex (α.1 j))
  frobLift_natural {r₁ r₂ α β} h i j hij x := by
    have hcase : ∀ (v₁ v₂ : Fin C.size) (h12 : v₁ = v₂)
        (hα1 : openInter C.openLift α ≤ C.openLift v₁)
        (hβ2 : openInter C.openLift β ≤ C.openLift v₂),
        Xtilde.presheaf.map (homOfLE (openInter_le_of_sub C.openLift h)).op
          (restrictFrobLift p hW H (C.isAffineLift v₁) (C.isAffineOpen_openInter_lift α)
            hα1 (C.vertexFrobLift v₁) (C.isFrobLift_vertex v₁) x) =
        restrictFrobLift p hW H (C.isAffineLift v₂) (C.isAffineOpen_openInter_lift β)
          hβ2 (C.vertexFrobLift v₂) (C.isFrobLift_vertex v₂)
          (Xtilde.presheaf.map (homOfLE (openInter_le_of_sub C.openLift h)).op x) := by
      rintro v _ rfl hα1 hβ2
      exact restrictFrobLift_natural p hW H (C.isAffineLift v) (C.isAffineOpen_openInter_lift α)
        (C.isAffineOpen_openInter_lift β) hα1 (openInter_le_of_sub C.openLift h)
        (C.vertexFrobLift v) (C.isFrobLift_vertex v) x
    exact hcase (α.1 i) (β.1 j) hij _ _
  trans β := C.transFunc β
  trans_res h h0 h1 := C.transFunc_res h h0 h1
  trans_cocycle γ := C.transFunc_cocycle γ

end LiftedFrobCover

/-- Around every point `x : X`, there is an affine open `Utilde ⊆ Xtilde` whose pullback to `X`
contains `x`, lies inside a trivializing open of `L`, carries étale coordinates over
`k[X₀, …, X_{n-1}]`, and supports a Frobenius lift on `Utilde`. -/
private lemma exists_point_liftedOpen [Fact p.Prime] [CharP k p] [Algebra W₂ k]
    (hW : PrimeFieldModP2Lift p k W₂)
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))]
    [SmoothOfRelativeDimension n (X ↘ Spec (.of k))] (x : X) :
    ∃ (Utilde : Xtilde.Opens) (_ : IsAffineOpen Utilde) (_ : x ∈ g ⁻¹ᵁ Utilde)
      (V_L : X.Opens) (_ : g ⁻¹ᵁ Utilde ≤ V_L)
      (_ : SheafOfModules.free (R := X.ringCatSheaf.over V_L) PUnit ≅ L.obj.over V_L)
      (φ : PolyRing k n →+* Γ(X, g ⁻¹ᵁ Utilde))
      (_ : φ.comp MvPolynomial.C = ((X.baseRingToStructurePresheaf k).app (op (g ⁻¹ᵁ Utilde))).hom)
      (_ : φ.Etale)
      (Fl : let _ : Algebra W₂ Γ(Xtilde, Utilde) := openAlgebra W₂ Xtilde Utilde
        Γ(Xtilde, Utilde) →ₐ[W₂] Γ(Xtilde, Utilde)),
      let _ : Algebra W₂ Γ(Xtilde, Utilde) := openAlgebra W₂ Xtilde Utilde
      let _ : Algebra Γ(Xtilde, Utilde) Γ(X, g ⁻¹ᵁ Utilde) := liftRingAlgebra g Utilde
      IsFrobLift p Γ(Xtilde, Utilde) Γ(X, g ⁻¹ᵁ Utilde) Fl := by
  obtain ⟨V_L, t_L, hxVL⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  obtain ⟨V_et, hxVet, hVet_sm⟩ :=
    TauCeti.AlgebraicGeometry.exists_isStandardSmoothOfRelativeDimension k n x
  obtain ⟨U0t, hxU0t⟩ := Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top Xtilde).symm ▸ Opens.mem_top (g.base x) :
      g.base x ∈ ⨆ U : Xtilde.affineOpens, U.1)
  have hU0 : IsAffineOpen (g ⁻¹ᵁ U0t.1) := isAffineOpen_preimage_lift H U0t.2
  have hxU0 : x ∈ g ⁻¹ᵁ U0t.1 := hxU0t
  let W : X.Opens := V_L ⊓ V_et.1 ⊓ (g ⁻¹ᵁ U0t.1)
  have hxW : x ∈ W := ⟨⟨hxVL, hxVet⟩, hxU0⟩
  obtain ⟨f, hfW, hxf⟩ := hU0.exists_basicOpen_le ⟨x, hxW⟩ hxU0
  -- Surjectivity of `g.app U0t.1` lifts `f` to `fTilde ∈ Γ(Xtilde, U0t.1)`.
  have hsurj : Function.Surjective (g.app U0t.1) := by
    let _ : Algebra W₂ Γ(Xtilde, U0t.1) := openAlgebra W₂ Xtilde U0t.1
    let _ : Algebra k Γ(X, g ⁻¹ᵁ U0t.1) := openAlgebra k X (g ⁻¹ᵁ U0t.1)
    let _ : Algebra Γ(Xtilde, U0t.1) Γ(X, g ⁻¹ᵁ U0t.1) := liftRingAlgebra g U0t.1
    let _ : Algebra W₂ Γ(X, g ⁻¹ᵁ U0t.1) := openAlgebraW2 g U0t.1
    have _ : IsScalarTower W₂ Γ(Xtilde, U0t.1) Γ(X, g ⁻¹ᵁ U0t.1) := isScalarTower_W2_lift g U0t.1
    have _ : IsScalarTower W₂ k Γ(X, g ⁻¹ᵁ U0t.1) := isScalarTower_W2_k H U0t.1
    have _ : Algebra.IsPushout W₂ k Γ(Xtilde, U0t.1) Γ(X, g ⁻¹ᵁ U0t.1) :=
      isPushout_open_lift H U0t.2
    exact surjective_algebraMap_lift hW Γ(Xtilde, U0t.1) Γ(X, g ⁻¹ᵁ U0t.1)
  obtain ⟨fTilde, hfTilde⟩ := hsurj f
  let Utilde : Xtilde.Opens := Xtilde.basicOpen fTilde
  have hUtilde : IsAffineOpen Utilde := U0t.2.basicOpen fTilde
  have hpre : g ⁻¹ᵁ Utilde = X.basicOpen f := by
    rw [Scheme.preimage_basicOpen, hfTilde]
  have hle_VL : g ⁻¹ᵁ Utilde ≤ V_L := by
    rw [hpre]; exact hfW.trans (inf_le_left.trans inf_le_left)
  have hle_Vet : g ⁻¹ᵁ Utilde ≤ V_et.1 := by
    rw [hpre]; exact hfW.trans (inf_le_left.trans inf_le_right)
  have hxUt : x ∈ g ⁻¹ᵁ Utilde := by rwa [hpre]
  -- Extract étale coordinates on `V_et` and restrict to `g ⁻¹ᵁ Utilde`.
  have hex_et : ∃ φ0 : PolyRing k n →+* Γ(X, V_et.1),
      φ0.comp MvPolynomial.C = ((X.baseRingToStructurePresheaf k).app (op V_et.1)).hom ∧
      φ0.Etale := by
    let _ : Algebra k Γ(X, V_et.1) := openAlgebra k X V_et.1
    have _ : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X, V_et.1) :=
      (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mp hVet_sm
    obtain ⟨φ0, hφ0_et⟩ :=
      Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n k Γ(X, V_et.1)
    refine ⟨φ0.toRingHom, RingHom.ext fun c ↦ φ0.commutes c, ?_⟩
    let _ : Algebra (PolyRing k n) Γ(X, V_et.1) := φ0.toRingHom.toAlgebra
    exact (RingHom.etale_algebraMap (R := PolyRing k n) (S := Γ(X, V_et.1))).mpr hφ0_et
  obtain ⟨φ0, hφ0_C, hφ0_et⟩ := hex_et
  have hUt_aff : IsAffineOpen (g ⁻¹ᵁ Utilde) := isAffineOpen_preimage_lift H hUtilde
  have _ : IsOpenImmersion (Spec.map (X.presheaf.map (homOfLE hle_Vet).op)) :=
    isOpenImmersion_specMap_res V_et.2 hUt_aff hle_Vet
  have hres_et : (X.presheaf.map (homOfLE hle_Vet).op).hom.Etale :=
    HasRingHomProperty.Spec_iff (P := @Etale) |>.mp inferInstance
  let φ : PolyRing k n →+* Γ(X, g ⁻¹ᵁ Utilde) :=
    (X.presheaf.map (homOfLE hle_Vet).op).hom.comp φ0
  have hφ_C : φ.comp MvPolynomial.C =
      ((X.baseRingToStructurePresheaf k).app (op (g ⁻¹ᵁ Utilde))).hom := by
    ext c
    have h0 : φ0 (MvPolynomial.C c) =
        ((X.baseRingToStructurePresheaf k).app (op V_et.1)) c := RingHom.congr_fun hφ0_C c
    change X.presheaf.map (homOfLE hle_Vet).op (φ0 (MvPolynomial.C c)) = _
    rw [h0]
    exact ((X.baseRingToStructurePresheaf k).naturality_apply (homOfLE hle_Vet).op c).symm
  have hφ_et : φ.Etale := RingHom.Etale.stableUnderComposition _ _ hφ0_et hres_et
  -- Local Frobenius lift on `Γ(Xtilde, Utilde)`.
  obtain ⟨Fl, hFl⟩ := by
    let _ : Algebra W₂ Γ(Xtilde, Utilde) := openAlgebra W₂ Xtilde Utilde
    let _ : Algebra k Γ(X, g ⁻¹ᵁ Utilde) := openAlgebra k X (g ⁻¹ᵁ Utilde)
    let _ : Algebra Γ(Xtilde, Utilde) Γ(X, g ⁻¹ᵁ Utilde) := liftRingAlgebra g Utilde
    let _ : Algebra W₂ Γ(X, g ⁻¹ᵁ Utilde) := openAlgebraW2 g Utilde
    have _ : IsScalarTower W₂ Γ(Xtilde, Utilde) Γ(X, g ⁻¹ᵁ Utilde) :=
      isScalarTower_W2_lift g Utilde
    have _ : IsScalarTower W₂ k Γ(X, g ⁻¹ᵁ Utilde) := isScalarTower_W2_k H Utilde
    have _ : Algebra.IsPushout W₂ k Γ(Xtilde, Utilde) Γ(X, g ⁻¹ᵁ Utilde) :=
      isPushout_open_lift H hUtilde
    have _ : Algebra.Smooth W₂ Γ(Xtilde, Utilde) := smooth_open_of_smooth W₂ Xtilde hUtilde
    exact exists_frobLift p hW Γ(Xtilde, Utilde) Γ(X, g ⁻¹ᵁ Utilde)
  exact ⟨Utilde, hUtilde, hxUt, V_L, hle_VL, t_L, φ, hφ_C, hφ_et, Fl, hFl⟩

/-- Every compact smooth scheme `X / k` of relative dimension `n` admitting a smooth separated
`W₂`-lift `Xtilde` and carrying an invertible sheaf `L` admits a `LiftedFrobCover`. -/
theorem exists_liftedFrobCover [Fact p.Prime] [CharP k p] [Algebra W₂ k]
    (hW : PrimeFieldModP2Lift p k W₂)
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))]
    [SmoothOfRelativeDimension n (X ↘ Spec (.of k))] [CompactSpace X] :
    Nonempty (LiftedFrobCover p k W₂ Xtilde X g n L) := by
  choose Utilde hUtilde hxUt V_L hle_VL t_L φ hφ_C hφ_et Fl hFl using
    exists_point_liftedOpen p k W₂ Xtilde X g n L hW H
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, ((g ⁻¹ᵁ Utilde x : X.Opens) : Set X) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxUt x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ ((g ⁻¹ᵁ Utilde x : X.Opens) : Set X))
    (fun x ↦ (g ⁻¹ᵁ Utilde x).isOpen) hcov
  let e : s ≃ Fin s.card := s.equivFin
  let idx : Fin s.card → X := fun i ↦ (e.symm i).1
  refine ⟨{
    size := s.card
    openLift := fun i ↦ Utilde (idx i)
    isAffineLift := fun i ↦ hUtilde (idx i)
    iSup_openCover := top_unique fun x _ ↦ Opens.mem_iSup.mpr <| by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      refine ⟨e ⟨y, hy⟩, ?_⟩
      simpa only [idx, Equiv.symm_apply_apply] using show x ∈ g ⁻¹ᵁ Utilde y from hxy
    trivOpen := fun i ↦ V_L (idx i)
    openCover_le_trivOpen := fun i ↦ hle_VL (idx i)
    triv := fun i ↦ t_L (idx i)
    etaleCoord := fun i ↦ φ (idx i)
    etaleCoord_comp_C := fun i ↦ hφ_C (idx i)
    etaleCoord_etale := fun i ↦ hφ_et (idx i)
    vertexFrobLift := fun i ↦ Fl (idx i)
    isFrobLift_vertex := fun i ↦ hFl (idx i)
  }⟩

end LiftedCover

end

end AlgebraicGeometry
