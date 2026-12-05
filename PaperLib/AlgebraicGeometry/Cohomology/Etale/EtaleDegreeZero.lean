/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleColimitDevissage
public import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.SpreadingOutEtale

import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SeparablePoint
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.Henselian.Section

/-!
# Smooth Sections and Universal Degree-Zero Base Change on the Small Étale Site

This module proves unconditional smooth section lifting and universal degree-`0` base change on
the small étale site `Scheme.smallEtaleTopology` with cohomology `Sheaf.H`:

1. `exists_section_of_smooth_strictHenselian`: every smooth scheme over `Spec A` (`A` strictly
   Henselian local) with nonempty closed fiber admits a section `Spec A ⟶ U`.
2. `strictHenselianEtaleSectionsIsoClosedStalk`: for an étale scheme `U = Spec B ⟶ X` with `B`
   strictly Henselian local and closed point `s : Spec κ(B) ⟶ Spec B`, evaluating at the closed
   point induces `F(U) ≅ F_{s ≫ U.hom}` for every abelian small-étale sheaf `F` on `X`.
3. `bijective_smallEtaleCohomologyPullback_strictHenselian_zero` and
   `bijective_smallEtaleCohomologyPullback_closedPoint_zero`: `H^0_ét` pullback along any local
   ring homomorphism of strictly Henselian local rings is bijective for every abelian sheaf.
4. `bijective_smallEtalePullbackH0_of_section_geometricallyConnected`,
   `bijective_affineLinePullback_zero`, `affineLineBaseChange_zero_strictHenselian_bijective`,
   and `smoothCurveBaseChange_zero_strictHenselian_bijective`: universal degree-`0` base change
   over EVERY strictly Henselian local ring `A` (arbitrary dimension) for `𝔸¹_A` and for smooth
   schemes with nonempty closed fiber and connected geometric fibers.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2, Exposé VIII §5 (LNM 270, 1972).
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. II §3 and Ch. VI §2.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open Category (assoc id_comp comp_id)
open scoped AlgebraicGeometry.Scheme Polynomial TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private abbrev crH := @CommRingCat.ofHom.{u}

private abbrev oMk := @MorphismProperty.Over.homMk

private abbrev etMk := @Scheme.Etale.mk.{u}

private abbrev ptEt := @Scheme.pointSmallEtale.{u}

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePullback Ab.{u}

private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePushforward Ab.{u}

private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleAdjunction Ab.{u}

private local instance instHasExtEDZ (X : Scheme.{u}) : HasExt.{u} (EtSh.{u} X) := inferInstance

private lemma ptIso_hom_inv {X : Scheme.{u}} {Φ₁ Φ₂ : X.smallEtaleTopology.Point} (e : Φ₁ ≅ Φ₂)
    (F : EtSh.{u} X) : e.hom.sheafFiber.app F ≫ e.inv.sheafFiber.app F = 𝟙 _ := by
  change (e.hom.sheafFiber ≫ e.inv.sheafFiber).app F = 𝟙 _
  rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.inv_hom_id,
    GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl

private lemma ptIso_inv_hom {X : Scheme.{u}} {Φ₁ Φ₂ : X.smallEtaleTopology.Point} (e : Φ₁ ≅ Φ₂)
    (F : EtSh.{u} X) : e.inv.sheafFiber.app F ≫ e.hom.sheafFiber.app F = 𝟙 _ := by
  change (e.inv.sheafFiber ≫ e.hom.sheafFiber).app F = 𝟙 _
  rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.hom_inv_id,
    GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl

private def ptSheafFiberObjIso {X : Scheme.{u}} {Φ₁ Φ₂ : X.smallEtaleTopology.Point} (e : Φ₁ ≅ Φ₂)
    (F : EtSh.{u} X) : Φ₂.sheafFiber.obj F ≅ Φ₁.sheafFiber.obj F :=
  ⟨e.hom.sheafFiber.app F, e.inv.sheafFiber.app F, ptIso_hom_inv e F, ptIso_inv_hom e F⟩

/-! ### Section 1: Smooth Sections and Strictly Henselian Étale Sections -/

section SmoothAndStrictHenselianSections

/-- **Smooth section lifting over a strictly Henselian local ring**: any smooth scheme over
`Spec A` (with `A` strictly Henselian local) whose closed fiber is nonempty admits a section
`s₀ : Spec A ⟶ U`. -/
theorem exists_section_of_smooth_strictHenselian (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {U : Scheme.{u}} (p : U ⟶ Spec (.of A)) [Smooth p]
    [Nonempty (pullback p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) : Scheme.{u})] :
    ∃ s₀ : Spec (.of A) ⟶ U, s₀ ≫ p = 𝟙 (Spec (.of A)) := by
  let k := IsLocalRing.ResidueField A
  let i₀ : Spec (.of k) ⟶ Spec (.of A) := Spec.map (crH (IsLocalRing.residue A))
  let U_s := pullback p i₀
  let p_s : U_s ⟶ Spec (.of k) := pullback.snd p i₀
  have : Smooth p_s := inferInstance
  obtain ⟨K, _, _, _, _, gK, hgK⟩ := p_s.exists_finite_isSeparable_comp_eq
  let eK : k ≃+* K := RingEquiv.ofBijective _ (IsSepClosed.algebraMap_bijective k K)
  let u₀ : Spec (.of k) ⟶ U := Spec.map (crH eK.symm.toRingHom) ≫ gK ≫ pullback.fst p i₀
  have hu₀ : u₀ ≫ p = i₀ := by
    dsimp only [u₀]
    rw [assoc, assoc, pullback.condition, ← assoc gK, hgK, ← assoc, ← Spec.map_comp]
    have hcomp : crH (algebraMap k K) ≫ crH eK.symm.toRingHom = 𝟙 (CommRingCat.of k) := by
      ext c; exact eK.symm_apply_apply c
    rw [hcomp, Spec.map_id, id_comp]
  obtain ⟨V, hV, hu₀V, n, g, hgEt, hgp⟩ := Smooth.exists_etale_affineSpace (f := p) (u₀ default)
  have hsub : Set.range u₀ ⊆ Set.range V.ι := fun _ ⟨z, hz⟩ ↦ by
    rw [← hz, Subsingleton.elim z default]; exact ⟨⟨u₀ default, hu₀V⟩, rfl⟩
  let v₀ : Spec (.of k) ⟶ V.toScheme := IsOpenImmersion.lift V.ι u₀ hsub
  have hv₀ : v₀ ≫ V.ι = u₀ := IsOpenImmersion.lift_fac V.ι u₀ hsub
  let eAff : 𝔸(ULift.{u} (Fin n); Spec (.of A)) ≅
      Spec (.of (MvPolynomial (ULift.{u} (Fin n)) A)) := AffineSpace.SpecIso _ (CommRingCat.of A)
  let qk : CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) A) ⟶ CommRingCat.of k :=
    (Scheme.Spec.preimage (v₀ ≫ g ≫ eAff.hom)).unop
  have hqk : Spec.map qk = v₀ ≫ g ≫ eAff.hom := Scheme.Spec.map_preimage _
  have hqk_C : (crH (MvPolynomial.C : A →+* MvPolynomial (ULift.{u} (Fin n)) A)) ≫ qk =
      crH (IsLocalRing.residue A) := by
    apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
    rw [op_comp, Scheme.Spec.map_comp]
    change Spec.map qk ≫ Spec.map (crH MvPolynomial.C) = i₀
    rw [hqk, assoc, assoc]
    have hproj : eAff.hom ≫ Spec.map (crH MvPolynomial.C) =
        𝔸(ULift.{u} (Fin n); Spec (.of A)) ↘ Spec (.of A) :=
      (Iso.eq_inv_comp eAff).mp
        (AffineSpace.SpecIso_inv_over (n := ULift.{u} (Fin n)) (CommRingCat.of A)).symm
    rw [hproj, hgp, ← assoc v₀, hv₀, hu₀]
  choose a ha using fun j : ULift.{u} (Fin n) ↦
    Ideal.Quotient.mk_surjective (qk.hom (MvPolynomial.X j))
  let σPoly : MvPolynomial (ULift.{u} (Fin n)) A →ₐ[A] A := MvPolynomial.aeval a
  let σAff : Spec (.of A) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of A)) :=
    Spec.map (crH σPoly.toRingHom) ≫ eAff.inv
  have hσAff_over :
      σAff ≫ (𝔸(ULift.{u} (Fin n); Spec (.of A)) ↘ Spec (.of A)) = 𝟙 (Spec (.of A)) := by
    dsimp only [σAff]; rw [assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    have hcomp : crH (MvPolynomial.C : A →+* MvPolynomial (ULift.{u} (Fin n)) A) ≫
        crH σPoly.toRingHom = 𝟙 (CommRingCat.of A) := by
      ext r; exact MvPolynomial.aeval_C a r
    rw [hcomp, Spec.map_id]
  have hσAff_res : i₀ ≫ σAff = v₀ ≫ g := by
    rw [← cancel_mono eAff.hom, assoc, assoc, eAff.inv_hom_id, comp_id, assoc v₀, ← hqk,
      ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · change IsLocalRing.residue A (σPoly (MvPolynomial.C r)) = qk.hom (MvPolynomial.C r)
      rw [MvPolynomial.aeval_C]; exact (cH hqk_C r).symm
    · change IsLocalRing.residue A (σPoly (MvPolynomial.X j)) = qk.hom (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X]; exact ha j
  let W := pullback g σAff
  have : IsAffine V.toScheme := hV
  have : IsAffine (𝔸(ULift.{u} (Fin n); Spec (.of A))) := IsAffine.of_isIso eAff.hom
  have : IsAffine W := inferInstance
  have : Etale (pullback.snd g σAff) := inferInstance
  let eW := W.isoSpec
  let B := Γ(W, ⊤)
  let φB : CommRingCat.of A ⟶ B := (Scheme.ΓSpecIso (.of A)).inv ≫ (pullback.snd g σAff).appTop
  have hφB_spec : Spec.map φB = eW.inv ≫ pullback.snd g σAff := by
    rw [Iso.eq_inv_comp]; change W.toSpecΓ ≫ Spec.map φB = _
    rw [show Spec.map φB = Spec.map (pullback.snd g σAff).appTop ≫
        Spec.map (Scheme.ΓSpecIso (.of A)).inv from Spec.map_comp _ _, ← assoc,
      ← Scheme.toSpecΓ_naturality _, assoc, ← SpecMap_ΓSpecIso_hom (.of A), ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, comp_id]
  let _ : Algebra A B := φB.hom.toAlgebra
  have : Etale (Spec.map φB) := hφB_spec.symm ▸ inferInstance
  have : Algebra.Etale A B := (RingHom.etale_algebraMap (R := A) (S := B)).mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp this)
  let w₀ : Spec (.of k) ⟶ W := pullback.lift v₀ i₀ hσAff_res.symm
  let ψk : B ⟶ CommRingCat.of k := (Scheme.Spec.preimage (w₀ ≫ eW.hom)).unop
  have hψk : Spec.map ψk = w₀ ≫ eW.hom := Scheme.Spec.map_preimage _
  have hψk_A : φB ≫ ψk = crH (IsLocalRing.residue A) := by
    apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
    rw [op_comp, Scheme.Spec.map_comp]
    change Spec.map ψk ≫ Spec.map φB = i₀
    rw [hψk, hφB_spec, assoc, eW.hom_inv_id_assoc, pullback.lift_snd]
  let ψAlg : B →ₐ[A] A ⧸ IsLocalRing.maximalIdeal A :=
    { ψk.hom with commutes' r := cH hψk_A r }
  obtain ⟨τAlg, _⟩ := (TauCeti.HenselianRing.comp_bijective (S := A)
    (IsLocalRing.maximalIdeal A) (A := B)).2 ψAlg
  let τ : Spec (.of A) ⟶ W := Spec.map (crH τAlg.toRingHom) ≫ eW.inv
  have hτ : τ ≫ pullback.snd g σAff = 𝟙 (Spec (.of A)) := by
    dsimp only [τ]; rw [assoc, ← hφB_spec, ← Spec.map_comp]
    have hcomp : φB ≫ crH τAlg.toRingHom = 𝟙 (CommRingCat.of A) := by
      ext r; exact τAlg.commutes r
    rw [hcomp, Spec.map_id]
  refine ⟨τ ≫ pullback.fst g σAff ≫ V.ι, ?_⟩
  calc (τ ≫ pullback.fst g σAff ≫ V.ι) ≫ p
      = τ ≫ pullback.fst g σAff ≫ (V.ι ≫ p) :=
        (assoc τ (pullback.fst g σAff ≫ V.ι) p).trans
          (cA (τ ≫ ·) (assoc (pullback.fst g σAff) V.ι p))
    _ = τ ≫ (pullback.fst g σAff ≫ g) ≫
          (𝔸(ULift.{u} (Fin n); Spec (.of A)) ↘ Spec (.of A)) :=
        cA (τ ≫ ·) ((cA (pullback.fst g σAff ≫ ·) hgp.symm).trans
          (assoc (pullback.fst g σAff) g _).symm)
    _ = (τ ≫ pullback.snd g σAff) ≫ σAff ≫
          (𝔸(ULift.{u} (Fin n); Spec (.of A)) ↘ Spec (.of A)) :=
        (cA (τ ≫ ·) ((cA (· ≫ _) pullback.condition).trans
          (assoc (pullback.snd g σAff) σAff _))).trans
          (assoc τ (pullback.snd g σAff) _).symm
    _ = 𝟙 (Spec (.of A)) := by rw [hτ, id_comp, hσAff_over]

private lemma bijective_strictHenselianEtaleSectionsToClosedStalk {X : Scheme.{u}} (B : Type u)
    [CommRing B] [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (j : Spec (.of B) ⟶ X) [Etale j] (F : EtSh.{u} X) :
    Function.Bijective
      ((Scheme.pointSmallEtale
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ j)).toPresheafFiber
        (Scheme.Etale.mk j)
        (Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))) rfl) F.obj) := by
  let sB : Spec (.of (IsLocalRing.ResidueField B)) ⟶ Spec (.of B) :=
    Spec.map (crH (IsLocalRing.residue B))
  let Φ := ptEt (sB ≫ j)
  let U : X.Etale := etMk j
  let u₀ : Φ.fiber.obj U := Over.homMk sB rfl
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun germ ↦ ?_⟩
  · obtain ⟨W, g, w, hw, hzero⟩ := (Φ.toPresheafFiber_eq_iff' U u₀ x 0).mp
      (hx.trans (map_zero _).symm)
    have hgEt : Etale (g.left : W.left ⟶ Spec (.of B)) :=
      MorphismProperty.of_postcomp _ (W' := @Etale) g.left j ‹Etale j›
        ((MorphismProperty.Over.w g).symm ▸ W.prop)
    obtain ⟨sec, hsec, _⟩ := exists_section_of_strictHenselian B
      (@Scheme.Etale.mk _ _ (g.left : W.left ⟶ Spec (.of B)) hgEt) w.left
      (cA (fun φ : Over.mk (sB ≫ j) ⟶ Over.mk j ↦ φ.left) hw)
    let secEt : U ⟶ W := oMk sec ((cA (sec ≫ ·) (MorphismProperty.Over.w g).symm).trans <|
      (assoc sec g.left U.hom).symm.trans <| (cA (· ≫ U.hom) hsec).trans (id_comp U.hom)) trivial
    have hsecg : secEt ≫ g = 𝟙 U := MorphismProperty.Over.Hom.ext hsec
    have h1 := cA (F.obj.map secEt.op) (hzero.trans (map_zero _))
    rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp, hsecg, op_id, F.obj.map_id,
      ConcreteCategory.id_apply, map_zero] at h1
    exact h1
  · obtain ⟨W, w, r, rfl⟩ := Φ.toPresheafFiber_jointly_surjective germ
    let P : (Spec (.of B)).Etale := etMk (pullback.snd W.hom j)
    let vP : Spec (.of (IsLocalRing.ResidueField B)) ⟶ pullback W.hom j :=
      pullback.lift w.left sB (Over.w w)
    obtain ⟨sec, hsec, hsec_res⟩ := exists_section_of_strictHenselian B P vP
      (pullback.lift_snd w.left sB (Over.w w))
    let m : U ⟶ W := oMk (sec ≫ pullback.fst W.hom j)
      ((assoc sec (pullback.fst W.hom j) W.hom).trans <|
        (cA (sec ≫ ·) pullback.condition).trans <|
          (assoc sec (pullback.snd W.hom j) j).symm.trans <|
            (cA (· ≫ j) hsec).trans (id_comp j)) trivial
    refine ⟨F.obj.map m.op r, ?_⟩
    have hfm : Φ.fiber.map m u₀ = w := Over.OverMorphism.ext <|
      (assoc sB sec (pullback.fst W.hom j)).symm.trans <|
        (cA (· ≫ pullback.fst W.hom j) hsec_res).trans (pullback.lift_fst _ _ _)
    rw [← hfm, ← cH (Φ.toPresheafFiber_w m u₀ F.obj) r]; rfl

/-- For any étale morphism `j : Spec B ⟶ X` from the spectrum of a strictly Henselian local ring
`B` and any abelian small-étale sheaf `F` on `X`, restriction to the closed point `s_B` induces an
isomorphism `F(Spec B) ≅ F_{s_B ≫ j}`. -/
@[expose] def strictHenselianEtaleSectionsIsoClosedStalk {X : Scheme.{u}} (B : Type u)
    [CommRing B] [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (j : Spec (.of B) ⟶ X) [Etale j]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    F.obj.obj (op (Scheme.Etale.mk j)) ≅
      (Scheme.pointSmallEtale
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ j)).sheafFiber.obj F :=
  @asIso _ _ _ _
    ((Scheme.pointSmallEtale
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ j)).toPresheafFiber
      (Scheme.Etale.mk j)
      (Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))) rfl) F.obj)
    ((ConcreteCategory.isIso_iff_bijective _).mpr
      (by exact bijective_strictHenselianEtaleSectionsToClosedStalk B j F))

/-- The forward map of `strictHenselianEtaleSectionsIsoClosedStalk` is `toPresheafFiber`. -/
@[simp] theorem strictHenselianEtaleSectionsIsoClosedStalk_hom {X : Scheme.{u}} (B : Type u)
    [CommRing B] [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (j : Spec (.of B) ⟶ X) [Etale j] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (strictHenselianEtaleSectionsIsoClosedStalk B j F).hom =
      (Scheme.pointSmallEtale
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ j)).toPresheafFiber
        (Scheme.Etale.mk j) (Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))) rfl)
        F.obj := rfl

/-- Explicit geometric stalk isomorphism `(f^*_ét F)_x ≅ F_{x ≫ f}` on `Scheme.smallEtaleTopology`,
built from `sheafFiberComapIso` and `smallEtaleBaseChangeProj`. -/
@[expose] def smallEtalePullbackStalkObjIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (Scheme.pointSmallEtale x).sheafFiber.obj ((f.smallEtalePullback AddCommGrpCat.{u}).obj F) ≅
      (Scheme.pointSmallEtale (x ≫ f)).sheafFiber.obj F :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have := PaperLib.EtaleCohomology.initiallySmall_comap_smallEtale f x
  let pObj (U : Y.Etale) :
      (f.smallEtaleBaseChange ⋙ (Scheme.pointSmallEtale x).fiber).obj U ≅
        (Scheme.pointSmallEtale (x ≫ f)).fiber.obj U :=
    { hom := TypeCat.ofHom fun t ↦
        Over.homMk (t.left ≫ PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f U)
          ((assoc t.left (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f U) U.hom).trans <|
            (congrArg (t.left ≫ ·)
              (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom f U)).trans <|
              (assoc t.left (f.smallEtaleBaseChange.obj U).hom f).symm.trans
                (congrArg (· ≫ f) (Over.w t)))
      inv := TypeCat.ofHom fun u ↦
        Over.homMk
          (pullback.lift x u.left (Over.w u).symm ≫
            (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f U).inv)
          ((assoc (pullback.lift x u.left (Over.w u).symm)
            (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f U).inv _).trans <|
            (congrArg (_ ≫ ·)
              ((Iso.inv_comp_eq
                (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f U)).mpr
                (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_fst f U).symm)).trans
              (pullback.lift_fst _ _ _))
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun t ↦ by
        apply Over.OverMorphism.ext
        change pullback.lift x (t.left ≫ PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f U) _
          ≫ (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f U).inv = t.left
        apply (cancel_mono
          (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f U).hom).mp
        rw [assoc, Iso.inv_hom_id, comp_id]
        apply pullback.hom_ext
        · exact (pullback.lift_fst _ _ _).trans <| (Over.w t).symm.trans <|
            (congrArg (t.left ≫ ·)
              (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_fst f U).symm).trans
              (assoc _ _ _).symm
        · exact (pullback.lift_snd _ _ _).trans <|
            (congrArg (t.left ≫ ·)
              (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_snd f U).symm).trans
              (assoc _ _ _).symm
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun u ↦ by
        apply Over.OverMorphism.ext
        change (pullback.lift x u.left (Over.w u).symm ≫
            (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f U).inv) ≫
            PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f U = u.left
        exact (assoc _ _ _).trans <|
          (congrArg (_ ≫ ·)
            ((Iso.inv_comp_eq
              (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f U)).mpr
              (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_snd f U).symm)).trans
            (pullback.lift_snd _ _ _) }
  let pIso : f.smallEtaleBaseChange ⋙ (Scheme.pointSmallEtale x).fiber ≅
      (Scheme.pointSmallEtale (x ≫ f)).fiber :=
    NatIso.ofComponents pObj (fun {U V} g ↦ ConcreteCategory.hom_ext _ _ fun t ↦ by
      apply Over.OverMorphism.ext
      exact (assoc t.left (f.smallEtaleBaseChange.map g).left
        (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f V)).trans <|
        (congrArg (t.left ≫ ·)
          (PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj f g)).trans
          (assoc t.left (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f U) g.left).symm)
  let ptIso : Scheme.pointSmallEtale (x ≫ f) ≅
      (Scheme.pointSmallEtale x).comap f.smallEtaleBaseChange
        f.coverPreserving_smallEtaleBaseChange_etale :=
    ⟨⟨pIso.hom⟩, ⟨pIso.inv⟩, GrothendieckTopology.Point.hom_ext pIso.inv_hom_id,
      GrothendieckTopology.Point.hom_ext pIso.hom_inv_id⟩
  (((Scheme.pointSmallEtale x).sheafFiberComapIso f.smallEtaleBaseChange
      f.coverPreserving_smallEtaleBaseChange_etale AddCommGrpCat.{u}).symm.app F) ≪≫
    ⟨ptIso.hom.sheafFiber.app F, ptIso.inv.sheafFiber.app F,
      by change (ptIso.hom.sheafFiber ≫ ptIso.inv.sheafFiber).app F = 𝟙 _
         rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.inv_hom_id,
           GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl,
      by change (ptIso.inv.sheafFiber ≫ ptIso.hom.sheafFiber).app F = 𝟙 _
         rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.hom_inv_id,
           GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl⟩

/-- Evaluating `smallEtalePullbackStalkObjIso` on the germ of a section pulled back along the
adjunction unit `F ⟶ f_* f^* F` computes the germ of that section at `x ≫ f` along the
base-change projection `smallEtaleBaseChangeProj f U`. -/
theorem smallEtalePullbackStalkObjIso_hom_toPresheafFiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (U : Y.Etale) (t : (Scheme.pointSmallEtale x).fiber.obj (f.smallEtaleBaseChange.obj U))
    (s : F.obj.obj (op U)) :
    (smallEtalePullbackStalkObjIso f x F).hom
      ((Scheme.pointSmallEtale x).toPresheafFiber (f.smallEtaleBaseChange.obj U) t
        ((f.smallEtalePullback AddCommGrpCat.{u}).obj F).obj
          (((f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F).hom.app (op U) s)) =
      (Scheme.pointSmallEtale (x ≫ f)).toPresheafFiber U
        (CategoryTheory.Over.homMk
          (t.left ≫ PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f U)
          ((assoc t.left (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f U) U.hom).trans <|
            (congrArg (t.left ≫ ·)
              (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom f U)).trans <|
              (assoc t.left (f.smallEtaleBaseChange.obj U).hom f).symm.trans
                (congrArg (· ≫ f) (CategoryTheory.Over.w t))))
        F.obj s := by
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have := PaperLib.EtaleCohomology.initiallySmall_comap_smallEtale f x
  let Φ := Scheme.pointSmallEtale x
  let Φc := Φ.comap f.smallEtaleBaseChange f.coverPreserving_smallEtaleBaseChange_etale
  let adj₁ := (f.smallEtaleBaseChange.sheafAdjunctionContinuous Ab.{u}
    Y.smallEtaleTopology X.smallEtaleTopology).comp Φ.skyscraperSheafAdjunction
  let adj₂ := Φc.skyscraperSheafAdjunction (A := Ab.{u})
  let e := Φ.sheafFiberComapIso f.smallEtaleBaseChange f.coverPreserving_smallEtaleBaseChange_etale
    Ab.{u}
  have hunit : Φc.toPresheafFiber U t F.obj ≫ e.hom.app F =
      ((f.smallEtaleAdjunction Ab.{u}).unit.app F).hom.app (op U) ≫
        Φ.toPresheafFiber (f.smallEtaleBaseChange.obj U) t ((eB f).obj F).obj := by
    have hconj := unit_conjugateEquiv_symm adj₁ adj₂
      (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous f.smallEtaleBaseChange
        f.coverPreserving_smallEtaleBaseChange_etale Ab.{u}).hom F
    have h1 := cA (fun α : F ⟶ _ ↦ α.hom.app (op U) ≫
      Pi.π (fun _ ↦ Φ.sheafFiber.obj ((eB f).obj F)) t) hconj
    have hL : (adj₂.unit.app F ≫ Φc.skyscraperSheafFunctor.map (e.hom.app F)).hom.app (op U) ≫
        Pi.π (fun _ ↦ Φ.sheafFiber.obj ((eB f).obj F)) t =
        Φc.toPresheafFiber U t F.obj ≫ e.hom.app F := by
      rw [← Adjunction.homEquiv_apply adj₂ F _ (e.hom.app F)]
      exact (cA (fun α : F.obj ⟶ _ ↦ α.app (op U) ≫ Pi.π _ t)
        (Φc.skyscraperSheafAdjunction_homEquiv_apply_hom (A := Ab.{u}) (e.hom.app F))).trans
        (Φc.skyscraperPresheafHomEquiv_app_π (A := Ab.{u}) (e.hom.app F) U t)
    have hR : (adj₁.unit.app F).hom.app (op U) ≫
        Pi.π (fun _ ↦ Φ.sheafFiber.obj ((eB f).obj F)) t =
        ((f.smallEtaleAdjunction Ab.{u}).unit.app F).hom.app (op U) ≫
          Φ.toPresheafFiber (f.smallEtaleBaseChange.obj U) t ((eB f).obj F).obj := by
      rw [f.smallEtaleAdjunction_def Ab.{u}]
      refine (assoc _ _ _).trans <| cA (_ ≫ ·) ?_
      change (Φ.skyscraperSheafAdjunction.unit.app ((eB f).obj F)).hom.app _ ≫ _ = _
      rw [show (Φ.skyscraperSheafAdjunction.unit.app ((eB f).obj F)).hom =
          Φ.skyscraperPresheafHomEquiv (𝟙 (Φ.presheafFiber.obj ((eB f).obj F).obj)) by
          rw [← Adjunction.homEquiv_id Φ.skyscraperSheafAdjunction]
          exact Φ.skyscraperSheafAdjunction_homEquiv_apply_hom (𝟙 _)]
      exact (Φ.skyscraperPresheafHomEquiv_app_π (𝟙 _) _ t).trans (comp_id _)
    exact hL.symm.trans (h1.symm.trans ((comp_id _).symm.trans hR))
  have hadj : e.inv.app F (Φ.toPresheafFiber (f.smallEtaleBaseChange.obj U) t ((eB f).obj F).obj
      (((f.smallEtaleAdjunction Ab.{u}).unit.app F).hom.app (op U) s)) =
      Φc.toPresheafFiber U t F.obj s := by
    have h2 : Φc.toPresheafFiber U t F.obj =
        (((f.smallEtaleAdjunction Ab.{u}).unit.app F).hom.app (op U) ≫
          Φ.toPresheafFiber (f.smallEtaleBaseChange.obj U) t ((eB f).obj F).obj) ≫ e.inv.app F :=
      ((comp_id _).symm.trans
          (cA (Φc.toPresheafFiber U t F.obj ≫ ·) (e.hom_inv_id_app F).symm)).trans
        ((assoc _ _ _).symm.trans (cA (· ≫ e.inv.app F) hunit))
    exact (cH h2 s).symm
  dsimp only [smallEtalePullbackStalkObjIso, Iso.trans_hom]
  exact (ConcreteCategory.comp_apply _ _ _).trans <|
    (cA _ hadj).trans <| cH (Φc.toPresheafFiber_presheafFiberDesc (P := F.obj) _ _ U t) s

end SmoothAndStrictHenselianSections

/-! ### Section 2: Universal Degree-Zero Base Change -/

section UniversalDegreeZeroBaseChange

private def isTerminalBaseChangeMkId {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsTerminal (f.smallEtaleBaseChange.obj (etMk (𝟙 Y))) :=
  IsTerminal.ofUniqueHom
    (fun U ↦ oMk
      (pullback.lift U.hom (U.hom ≫ f) (comp_id _).symm ≫
        (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f (etMk (𝟙 Y))).inv)
      ((assoc _ _ _).trans <| (cA (_ ≫ ·)
        ((Iso.inv_comp_eq
          (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f (etMk (𝟙 Y)))).mpr
          (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_fst f
            (etMk (𝟙 Y))).symm)).trans (pullback.lift_fst _ _ _)) trivial)
    fun U m ↦ PaperLib.EtaleCohomology.smallEtaleBaseChange_hom_ext f <| by
      have hm (g : U ⟶ f.smallEtaleBaseChange.obj (etMk (𝟙 Y))) :
          g.left ≫ PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f (etMk (𝟙 Y)) =
            U.hom ≫ f := by
        rw [← comp_id (g.left ≫ _)]
        exact (assoc g.left _ (etMk (𝟙 Y)).hom).trans <|
          (cA (g.left ≫ ·)
            (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom f _)).trans <|
            (assoc g.left _ f).symm.trans (cA (· ≫ f) (MorphismProperty.Over.w g))
      exact (hm m).trans (hm _).symm

private def unitApp {X Y : Scheme.{u}} (f : X ⟶ Y) (G : EtSh.{u} Y) (U : Y.Etale) :
    G.obj.obj (op U) ⟶ ((eB f).obj G).obj.obj (op (f.smallEtaleBaseChange.obj U)) :=
  ((eA f).unit.app G).hom.app (op U)

private def unitAppTop {X Y : Scheme.{u}} (f : X ⟶ Y) (G : EtSh.{u} Y) :
    G.obj.obj (op (etMk (𝟙 Y))) ⟶
      ((eB f).obj G).obj.obj (op (f.smallEtaleBaseChange.obj (etMk (𝟙 Y)))) :=
  unitApp f G (etMk (𝟙 Y))

private lemma smallEtaleCohomologyPullback_zero_eq_unit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (G : EtSh.{u} Y) (x : G.H 0) :
    Sheaf.H.equiv₀ ((eB f).obj G) (Scheme.Etale.mkIdTerminal X)
        (f.smallEtaleCohomologyPullback G 0 x) =
      ((eB f).obj G).obj.map
          ((Scheme.Etale.mkIdTerminal X).uniqueUpToIso (isTerminalBaseChangeMkId f)).hom.op
          (unitAppTop f G (Sheaf.H.equiv₀ G (Scheme.Etale.mkIdTerminal Y) x)) := by
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have : PreservesFiniteLimits (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology) :=
    f.instPreservesFiniteLimitsSmallEtalePullback AddCommGrpCat.{u}
  let hTY := Scheme.Etale.mkIdTerminal Y
  let hTX := Scheme.Etale.mkIdTerminal X
  let hTbc := isTerminalBaseChangeMkId f
  have h1 := Sheaf.H.equiv₀_pullback_sheafPullback (J := Y.smallEtaleTopology)
    (K := X.smallEtaleTopology) f.smallEtaleBaseChange hTY hTbc G x
  have h1' : Sheaf.H.equiv₀ ((eB f).obj G) hTbc (f.smallEtaleCohomologyPullback G 0 x) =
      unitAppTop f G (Sheaf.H.equiv₀ G hTY x) := by
    have hU : unitAppTop f G =
        ((f.smallEtaleBaseChange.sheafAdjunctionContinuous Ab.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app (op (etMk (𝟙 Y))) := by
      dsimp only [unitAppTop, unitApp, eA]; rw [f.smallEtaleAdjunction_def Ab.{u}]
    rw [hU, f.smallEtaleCohomologyPullback_def G 0, f.smallEtaleConstantSheafComparison_def]
    exact h1
  have h2 (T₁ T₂ : X.Etale) (hT₁ : IsTerminal T₁) (hT₂ : IsTerminal T₂) (m : T₁ ⟶ T₂)
      (y : ((eB f).obj G).H 0) :
      ((eB f).obj G).obj.map m.op (Sheaf.H.equiv₀ ((eB f).obj G) hT₂ y) =
        Sheaf.H.equiv₀ ((eB f).obj G) hT₁ y := by
    obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective y
    simp only [Sheaf.H.equiv₀, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    have hM : (constantSheafAdj X.smallEtaleTopology Ab.{u} hT₂).homAddEquiv _ _ g ≫
        ((eB f).obj G).obj.map m.op =
        (constantSheafAdj X.smallEtaleTopology Ab.{u} hT₁).homAddEquiv _ _ g := by
      let Z₀ := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
      have hnat := (toSheafify X.smallEtaleTopology Z₀ ≫ g.hom).naturality m.op
      change (toSheafify X.smallEtaleTopology Z₀ ≫ g.hom).app (op T₂) ≫
        ((eB f).obj G).obj.map m.op = (toSheafify X.smallEtaleTopology Z₀ ≫ g.hom).app (op T₁)
      have hZ : Z₀.map m.op = 𝟙 _ := rfl
      exact hnat.symm.trans ((cA (· ≫ _) hZ).trans (id_comp _))
    exact cH hM (ULift.up (1 : ℤ))
  exact (h2 _ _ hTX hTbc (hTX.uniqueUpToIso hTbc).hom _).symm.trans (cA _ h1')

/-- For any local ring homomorphism `φ : B →+* C` between strictly Henselian local rings and any
abelian small-étale sheaf `E` on `Spec B`, `H^0_ét` pullback along `Spec φ` is bijective. -/
theorem bijective_smallEtaleCohomologyPullback_strictHenselian_zero {B C : Type u}
    [CommRing B] [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    [CommRing C] [HenselianLocalRing C] [IsSepClosed (IsLocalRing.ResidueField C)]
    (φ : B →+* C) [IsLocalHom φ]
    (E : Sheaf (Spec (.of B)).smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective ((Spec.map (CommRingCat.ofHom φ)).smallEtaleCohomologyPullback E 0) := by
  let f := Spec.map (crH φ)
  let sB : Spec (.of (IsLocalRing.ResidueField B)) ⟶ Spec (.of B) :=
    Spec.map (crH (IsLocalRing.residue B))
  let sC : Spec (.of (IsLocalRing.ResidueField C)) ⟶ Spec (.of C) :=
    Spec.map (crH (IsLocalRing.residue C))
  let rBC : Spec (.of (IsLocalRing.ResidueField C)) ⟶ Spec (.of (IsLocalRing.ResidueField B)) :=
    Spec.map (crH (IsLocalRing.ResidueField.map φ))
  have hrBC : rBC ≫ sB = sC ≫ f := by
    dsimp only [rBC, sB, sC, f]; rw [← Spec.map_comp, ← Spec.map_comp]
    exact cA Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun b ↦
      (IsLocalRing.ResidueField.map_residue φ b).symm
  let g₁ : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (Spec (.of B)) :=
    ⟨IsLocalRing.ResidueField C, sC ≫ f⟩
  let g₂ : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (Spec (.of B)) :=
    ⟨IsLocalRing.ResidueField B, sB⟩
  let eGP : g₁ ⟶ g₂ := TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.homMk rBC hrBC
  let isoGP : ptEt (sC ≫ f) ≅ ptEt sB :=
    @asIso _ _ (ptEt (sC ≫ f)) (ptEt sB)
      ((TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.toPointFunctor _).map eGP)
      (TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.isIso_toPointFunctor_map eGP)
  let eStalk := smallEtalePullbackStalkObjIso f sC E
  let eB0 : AddCommGrpCat.of (E.H 0) ≅ (ptEt sB).sheafFiber.obj E :=
    AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of (E.H 0))
      (Y := E.obj.obj (op (Scheme.Etale.mk (𝟙 (Spec (.of B))))))
      (Sheaf.H.equiv₀ E (Scheme.Etale.mkIdTerminal (Spec (.of B)))) ≪≫
      strictHenselianGlobalSectionsIsoClosedStalk B E
  let eC0 : AddCommGrpCat.of (((eB f).obj E).H 0) ≅ (ptEt sB).sheafFiber.obj E :=
    AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of (((eB f).obj E).H 0))
      (Y := ((eB f).obj E).obj.obj (op (Scheme.Etale.mk (𝟙 (Spec (.of C))))))
      (Sheaf.H.equiv₀ ((eB f).obj E) (Scheme.Etale.mkIdTerminal (Spec (.of C)))) ≪≫
      strictHenselianGlobalSectionsIsoClosedStalk C ((eB f).obj E) ≪≫ eStalk ≪≫
      (ptSheafFiberObjIso isoGP E).symm
  have hsq : AddCommGrpCat.ofHom (f.smallEtaleCohomologyPullback E 0) ≫ eC0.hom = eB0.hom := by
    let TB := etMk (𝟙 (Spec (.of B)))
    let TC := etMk (𝟙 (Spec (.of C)))
    let tB : (ptEt sB).fiber.obj TB := Over.homMk sB (comp_id sB)
    let tC : (ptEt sC).fiber.obj TC := Over.homMk sC (comp_id sC)
    let tBC : (ptEt (sC ≫ f)).fiber.obj TB := Over.homMk (sC ≫ f) (comp_id _)
    let eTbc := (Scheme.Etale.mkIdTerminal (Spec (.of C))).uniqueUpToIso
      (isTerminalBaseChangeMkId f)
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
    let secB := Sheaf.H.equiv₀ E (Scheme.Etale.mkIdTerminal (Spec (.of B))) x
    change isoGP.inv.sheafFiber.app E (eStalk.hom ((ptEt sC).toPresheafFiber TC tC
      ((eB f).obj E).obj
      (Sheaf.H.equiv₀ ((eB f).obj E) (Scheme.Etale.mkIdTerminal (Spec (.of C)))
        (f.smallEtaleCohomologyPullback E 0 x)))) =
      (ptEt sB).toPresheafFiber TB tB E.obj secB
    have hsec := smallEtaleCohomologyPullback_zero_eq_unit f E x
    have h1 : (ptEt sC).toPresheafFiber TC tC ((eB f).obj E).obj
        (((eB f).obj E).obj.map eTbc.hom.op (unitAppTop f E secB)) =
        (ptEt sC).toPresheafFiber (f.smallEtaleBaseChange.obj TB)
          ((ptEt sC).fiber.map eTbc.hom tC) ((eB f).obj E).obj (unitAppTop f E secB) :=
      (ConcreteCategory.comp_apply _ _ _).symm.trans <|
        cH ((ptEt sC).toPresheafFiber_w eTbc.hom tC ((eB f).obj E).obj) (unitAppTop f E secB)
    have h2 : eStalk.hom ((ptEt sC).toPresheafFiber (f.smallEtaleBaseChange.obj TB)
        ((ptEt sC).fiber.map eTbc.hom tC) ((eB f).obj E).obj
          (unitAppTop f E secB)) =
        (ptEt (sC ≫ f)).toPresheafFiber TB tBC E.obj secB := by
      refine (smallEtalePullbackStalkObjIso_hom_toPresheafFiber f sC E TB _ secB).trans ?_
      refine cA (fun v ↦ (ptEt (sC ≫ f)).toPresheafFiber TB v E.obj secB) ?_
      apply Over.OverMorphism.ext
      change (sC ≫ eTbc.hom.left) ≫
        PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f TB = sC ≫ f
      rw [← comp_id ((sC ≫ eTbc.hom.left) ≫ _)]
      exact (assoc (sC ≫ eTbc.hom.left) _ TB.hom).trans <|
        (cA ((sC ≫ eTbc.hom.left) ≫ ·)
          (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom f TB)).trans <|
          (assoc (sC ≫ eTbc.hom.left) _ f).symm.trans <| (cA (· ≫ f) <|
            (assoc sC eTbc.hom.left _).trans <|
              (cA (sC ≫ ·) (MorphismProperty.Over.w eTbc.hom)).trans (comp_id sC))
    have hL : isoGP.inv.sheafFiber.app E (eStalk.hom ((ptEt sC).toPresheafFiber TC tC
        ((eB f).obj E).obj
        (Sheaf.H.equiv₀ ((eB f).obj E) (Scheme.Etale.mkIdTerminal (Spec (.of C)))
          (f.smallEtaleCohomologyPullback E 0 x)))) =
        isoGP.inv.sheafFiber.app E ((ptEt (sC ≫ f)).toPresheafFiber TB tBC E.obj secB) :=
      cA (isoGP.inv.sheafFiber.app E) ((cA eStalk.hom ((cA _ hsec).trans h1)).trans h2)
    refine hL.trans ?_
    apply (ConcreteCategory.bijective_of_isIso (ptSheafFiberObjIso isoGP E).hom).1
    refine (cH (ptIso_inv_hom isoGP E) _).trans ?_
    refine Eq.trans ?_
      (cH ((ptEt sB).toPresheafFiber_presheafFiberDesc (P := E.obj) _ _ TB tB) secB).symm
    refine cA (fun v ↦ (ptEt (sC ≫ f)).toPresheafFiber TB v E.obj secB) ?_
    apply Over.OverMorphism.ext; exact hrBC.symm
  have hIso : IsIso (AddCommGrpCat.ofHom (f.smallEtaleCohomologyPullback E 0)) := by
    have : AddCommGrpCat.ofHom (f.smallEtaleCohomologyPullback E 0) = eB0.hom ≫ eC0.inv := by
      rw [← hsq, assoc, eC0.hom_inv_id, comp_id]
    rw [this]; infer_instance
  exact ConcreteCategory.bijective_of_isIso
    (AddCommGrpCat.ofHom (f.smallEtaleCohomologyPullback E 0))

/-- For every strictly Henselian local ring `A` and every abelian small-étale sheaf `G` on
`Spec A`, pullback along the closed point `Spec κ(A) ⟶ Spec A` is bijective on `H^0_ét`. -/
theorem bijective_smallEtaleCohomologyPullback_closedPoint_zero (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (G : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective
      ((Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))).smallEtaleCohomologyPullback G 0) :=
  have : IsSepClosed (IsLocalRing.ResidueField (IsLocalRing.ResidueField A)) :=
    IsSepClosed.of_ringEquiv
      (RingEquiv.ofBijective (IsLocalRing.residue (IsLocalRing.ResidueField A))
        ⟨(IsLocalRing.residue (IsLocalRing.ResidueField A)).injective,
          Ideal.Quotient.mk_surjective⟩)
  bijective_smallEtaleCohomologyPullback_strictHenselian_zero (IsLocalRing.residue A) G

private lemma H0_eqToIso_apply {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (G : EtSh.{u} Y)
    (x : G.H 0) :
    Sheaf.H.map (eqToIso (congrArg (fun m ↦ (eB m).obj G) h)).hom 0
        (f₁.smallEtaleCohomologyPullback G 0 x) =
      f₂.smallEtaleCohomologyPullback G 0 x := by
  subst h; exact Sheaf.H.map_id_apply _

private lemma pfComp_hom_app_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (L : EtSh.{u} X)
    (U : Z.Etale) :
    ((PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).hom.app L).hom.app (op U) =
      L.obj.map ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f g).inv.app U).op := by
  have : IsIso (((PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).inv.app L).hom.app
      (op U)) :=
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)).map_isIso _
  apply (cancel_mono
    (((PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).inv.app L).hom.app (op U))).mp
  have hL : ((PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).hom.app L).hom.app (op U) ≫
      ((PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).inv.app L).hom.app (op U) =
      𝟙 (L.obj.obj (op ((f ≫ g).smallEtaleBaseChange.obj U))) :=
    cA (fun η : (eF (f ≫ g)).obj L ⟶ _ ↦ η.hom.app (op U))
      ((PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).hom_inv_id_app L)
  refine hL.trans (Eq.symm ?_)
  rw [PaperLib.EtaleCohomology.smallEtalePushforwardComp_inv_app_app]
  change L.obj.map _ ≫ L.obj.map _ = _
  rw [← L.obj.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id, L.obj.map_id]

private lemma pfId_hom_app_app {X : Scheme.{u}} (G : EtSh.{u} X) (U : X.Etale) :
    ((PaperLib.EtaleCohomology.smallEtalePushforwardId X).hom.app G).hom.app (op U) =
      G.obj.map ((PaperLib.EtaleCohomology.smallEtaleBaseChangeId X).inv.app U).op := by
  have : IsIso (((PaperLib.EtaleCohomology.smallEtalePushforwardId X).inv.app G).hom.app
      (op U)) :=
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)).map_isIso _
  apply (cancel_mono
    (((PaperLib.EtaleCohomology.smallEtalePushforwardId X).inv.app G).hom.app (op U))).mp
  have hL : ((PaperLib.EtaleCohomology.smallEtalePushforwardId X).hom.app G).hom.app (op U) ≫
      ((PaperLib.EtaleCohomology.smallEtalePushforwardId X).inv.app G).hom.app (op U) =
      𝟙 (G.obj.obj (op ((Scheme.Hom.smallEtaleBaseChange (𝟙 X)).obj U))) :=
    cA (fun η : (eF (𝟙 X)).obj G ⟶ _ ↦ η.hom.app (op U))
      ((PaperLib.EtaleCohomology.smallEtalePushforwardId X).hom_inv_id_app G)
  refine hL.trans (Eq.symm ?_)
  rw [PaperLib.EtaleCohomology.smallEtalePushforwardId_inv_app_app]
  change G.obj.map _ ≫ G.obj.map _ = _
  rw [← G.obj.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id, G.obj.map_id]

private lemma smallEtaleCohomologyPullback_comp_zero {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (G : EtSh.{u} Z) :
    ∃ e : (eB f).obj ((eB g).obj G) ≅ (eB (f ≫ g)).obj G,
      ∀ x : G.H 0, Sheaf.H.map e.hom 0
        (f.smallEtaleCohomologyPullback ((eB g).obj G) 0 (g.smallEtaleCohomologyPullback G 0 x)) =
        (f ≫ g).smallEtaleCohomologyPullback G 0 x := by
  let adj1 := ((eA g).comp (eA f)).ofNatIsoRight
    (PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).symm
  let eFG : (eB (f ≫ g)) ≅ eB g ⋙ eB f := (eA (f ≫ g)).leftAdjointUniq adj1
  refine ⟨(eFG.app G).symm, fun x ↦ ?_⟩
  let hTX := Scheme.Etale.mkIdTerminal X
  let hTY := Scheme.Etale.mkIdTerminal Y
  let hTZ := Scheme.Etale.mkIdTerminal Z
  apply (Sheaf.H.equiv₀ ((eB (f ≫ g)).obj G) hTX).injective
  rw [← Sheaf.H.equiv₀_naturality hTX, smallEtaleCohomologyPullback_zero_eq_unit f,
    smallEtaleCohomologyPullback_zero_eq_unit g, smallEtaleCohomologyPullback_zero_eq_unit (f ≫ g)]
  let sZ := Sheaf.H.equiv₀ G hTZ x
  let e1 := hTX.uniqueUpToIso (isTerminalBaseChangeMkId f)
  let e2 := hTY.uniqueUpToIso (isTerminalBaseChangeMkId g)
  have hnat1 : ((eB f).obj ((eB g).obj G)).obj.map e1.hom.op ≫
      (eFG.inv.app G).hom.app (op (etMk (𝟙 X))) =
      (eFG.inv.app G).hom.app (op (f.smallEtaleBaseChange.obj (etMk (𝟙 Y)))) ≫
      ((eB (f ≫ g)).obj G).obj.map e1.hom.op :=
    (eFG.inv.app G).hom.naturality e1.hom.op
  have hunit2 : ((eB g).obj G).obj.map e2.hom.op ≫ unitAppTop f ((eB g).obj G) =
      unitApp f ((eB g).obj G) (g.smallEtaleBaseChange.obj (etMk (𝟙 Z))) ≫
      ((eB f).obj ((eB g).obj G)).obj.map (f.smallEtaleBaseChange.map e2.hom).op :=
    ((eA f).unit.app ((eB g).obj G)).hom.naturality e2.hom.op
  have hnat2 : ((eB f).obj ((eB g).obj G)).obj.map (f.smallEtaleBaseChange.map e2.hom).op ≫
      (eFG.inv.app G).hom.app (op (f.smallEtaleBaseChange.obj (etMk (𝟙 Y)))) =
      (eFG.inv.app G).hom.app (op (f.smallEtaleBaseChange.obj
        (g.smallEtaleBaseChange.obj (etMk (𝟙 Z))))) ≫
      ((eB (f ≫ g)).obj G).obj.map (f.smallEtaleBaseChange.map e2.hom).op :=
    (eFG.inv.app G).hom.naturality (f.smallEtaleBaseChange.map e2.hom).op
  have hcompU : unitAppTop g G ≫
      unitApp f ((eB g).obj G) (g.smallEtaleBaseChange.obj (etMk (𝟙 Z))) ≫
      (eFG.inv.app G).hom.app (op (f.smallEtaleBaseChange.obj (g.smallEtaleBaseChange.obj
        (etMk (𝟙 Z))))) =
      unitAppTop (f ≫ g) G ≫
        ((eB (f ≫ g)).obj G).obj.map
          ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f g).inv.app (etMk (𝟙 Z))).op := by
    have hadj : ((eA g).comp (eA f)).unit.app G ≫ (eF f ⋙ eF g).map (eFG.inv.app G) =
        (eA (f ≫ g)).unit.app G ≫
          (PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).hom.app
            ((eB (f ≫ g)).obj G) := by
      let u1 : G ⟶ (eF f ⋙ eF g).obj ((eB g ⋙ eB f).obj G) := ((eA g).comp (eA f)).unit.app G
      have h1 : (u1 ≫ (PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).inv.app _) ≫
          (eF (f ≫ g)).map (eFG.inv.app G) = (eA (f ≫ g)).unit.app G :=
        Adjunction.unit_leftAdjointUniq_hom_app adj1 (eA (f ≫ g)) G
      have h2 : (u1 ≫ (eF f ⋙ eF g).map (eFG.inv.app G)) ≫
          (PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).inv.app ((eB (f ≫ g)).obj G) =
          (eA (f ≫ g)).unit.app G :=
        (assoc u1 _ _).trans <|
          (cA (u1 ≫ ·) ((PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).inv.naturality
            (eFG.inv.app G))).trans <| (assoc u1 _ _).symm.trans h1
      exact (comp_id _).symm.trans <|
        (cA (_ ≫ ·) ((PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).inv_hom_id_app
          ((eB (f ≫ g)).obj G)).symm).trans <|
          (assoc _ _ _).symm.trans (cA (· ≫ _) h2)
    have happ : unitAppTop g G ≫
        unitApp f ((eB g).obj G) (g.smallEtaleBaseChange.obj (etMk (𝟙 Z))) ≫
        (eFG.inv.app G).hom.app (op (f.smallEtaleBaseChange.obj
          (g.smallEtaleBaseChange.obj (etMk (𝟙 Z))))) =
        unitAppTop (f ≫ g) G ≫
          ((PaperLib.EtaleCohomology.smallEtalePushforwardComp f g).hom.app
            ((eB (f ≫ g)).obj G)).hom.app (op (etMk (𝟙 Z))) :=
      (assoc _ _ _).symm.trans <|
        (cA (fun α : G ⟶ (eF f ⋙ eF g).obj ((eB (f ≫ g)).obj G) ↦
          α.hom.app (op (etMk (𝟙 Z)))) hadj)
    exact happ.trans (cA (unitAppTop (f ≫ g) G ≫ ·)
      (pfComp_hom_app_app f g ((eB (f ≫ g)).obj G) (etMk (𝟙 Z))))
  have htot : unitAppTop g G ≫ ((eB g).obj G).obj.map e2.hom.op ≫ unitAppTop f ((eB g).obj G) ≫
      ((eB f).obj ((eB g).obj G)).obj.map e1.hom.op ≫
      (eFG.inv.app G).hom.app (op (etMk (𝟙 X))) =
      unitAppTop (f ≫ g) G ≫
        ((eB (f ≫ g)).obj G).obj.map
          (hTX.uniqueUpToIso (isTerminalBaseChangeMkId (f ≫ g))).hom.op := by
    let m1 := ((eB (f ≫ g)).obj G).obj.map e1.hom.op
    let tail1 := (eFG.inv.app G).hom.app (op (f.smallEtaleBaseChange.obj (etMk (𝟙 Y)))) ≫ m1
    let tail2 := ((eB (f ≫ g)).obj G).obj.map (f.smallEtaleBaseChange.map e2.hom).op ≫ m1
    calc unitAppTop g G ≫ ((eB g).obj G).obj.map e2.hom.op ≫ unitAppTop f ((eB g).obj G) ≫
          ((eB f).obj ((eB g).obj G)).obj.map e1.hom.op ≫
          (eFG.inv.app G).hom.app (op (etMk (𝟙 X)))
        = unitAppTop g G ≫ ((eB g).obj G).obj.map e2.hom.op ≫ unitAppTop f ((eB g).obj G) ≫
            tail1 := cA (unitAppTop g G ≫ ·) (cA (((eB g).obj G).obj.map e2.hom.op ≫ ·)
              (cA (unitAppTop f ((eB g).obj G) ≫ ·) hnat1))
      _ = unitAppTop g G ≫ unitApp f ((eB g).obj G) (g.smallEtaleBaseChange.obj (etMk (𝟙 Z))) ≫
            ((eB f).obj ((eB g).obj G)).obj.map (f.smallEtaleBaseChange.map e2.hom).op ≫ tail1 :=
          cA (unitAppTop g G ≫ ·) ((assoc _ _ tail1).symm.trans <|
            (cA (· ≫ tail1) hunit2).trans (assoc _ _ tail1))
      _ = unitAppTop g G ≫ unitApp f ((eB g).obj G) (g.smallEtaleBaseChange.obj (etMk (𝟙 Z))) ≫
            (eFG.inv.app G).hom.app (op (f.smallEtaleBaseChange.obj
              (g.smallEtaleBaseChange.obj (etMk (𝟙 Z))))) ≫ tail2 :=
          cA (unitAppTop g G ≫ ·) (cA (unitApp f ((eB g).obj G) _ ≫ ·) <|
            (assoc _ _ m1).symm.trans <| (cA (· ≫ m1) hnat2).trans (assoc _ _ m1))
      _ = unitAppTop (f ≫ g) G ≫ ((eB (f ≫ g)).obj G).obj.map
            ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f g).inv.app (etMk (𝟙 Z))).op ≫
            tail2 :=
          (cA (unitAppTop g G ≫ ·) (assoc _ _ tail2).symm).trans <|
            (assoc (unitAppTop g G) _ tail2).symm.trans <|
              (cA (· ≫ tail2) hcompU).trans (assoc (unitAppTop (f ≫ g) G) _ tail2)
      _ = unitAppTop (f ≫ g) G ≫ ((eB (f ≫ g)).obj G).obj.map
            (hTX.uniqueUpToIso (isTerminalBaseChangeMkId (f ≫ g))).hom.op := by
          refine cA (unitAppTop (f ≫ g) G ≫ ·) ?_
          dsimp only [tail2, m1]
          rw [← ((eB (f ≫ g)).obj G).obj.map_comp, ← ((eB (f ≫ g)).obj G).obj.map_comp,
            ← op_comp, ← op_comp]
          exact cA (fun m ↦ ((eB (f ≫ g)).obj G).obj.map m.op)
            ((isTerminalBaseChangeMkId (f ≫ g)).hom_ext _ _)
  exact cH htot sZ

private lemma smallEtaleCohomologyPullback_id_zero {X : Scheme.{u}} (G : EtSh.{u} X) :
    ∃ e : (eB (𝟙 X)).obj G ≅ G,
      ∀ x : G.H 0, Sheaf.H.map e.hom 0
        (Scheme.Hom.smallEtaleCohomologyPullback (𝟙 X) G 0 x) = x := by
  let adj2 := Adjunction.id.ofNatIsoRight (PaperLib.EtaleCohomology.smallEtalePushforwardId X).symm
  let eId : eB (𝟙 X) ≅ 𝟭 (EtSh.{u} X) := (eA (𝟙 X)).leftAdjointUniq adj2
  refine ⟨eId.app G, fun x ↦ ?_⟩
  let hTX := Scheme.Etale.mkIdTerminal X
  apply (Sheaf.H.equiv₀ G hTX).injective
  rw [← Sheaf.H.equiv₀_naturality hTX, smallEtaleCohomologyPullback_zero_eq_unit (𝟙 X)]
  let e1 := hTX.uniqueUpToIso (isTerminalBaseChangeMkId (𝟙 X))
  have hnat : ((eB (𝟙 X)).obj G).obj.map e1.hom.op ≫ (eId.hom.app G).hom.app (op (etMk (𝟙 X))) =
      (eId.hom.app G).hom.app (op ((Scheme.Hom.smallEtaleBaseChange (𝟙 X)).obj (etMk (𝟙 X)))) ≫
        G.obj.map e1.hom.op :=
    (eId.hom.app G).hom.naturality e1.hom.op
  have htri : (eA (𝟙 X)).unit.app G ≫ (eF (𝟙 X)).map (eId.hom.app G) ≫
      (PaperLib.EtaleCohomology.smallEtalePushforwardId X).hom.app G = 𝟙 G := by
    have h : (eA (𝟙 X)).unit.app G ≫ (eF (𝟙 X)).map (eId.hom.app G) =
        (PaperLib.EtaleCohomology.smallEtalePushforwardId X).inv.app G :=
      (Adjunction.unit_leftAdjointUniq_hom_app (eA (𝟙 X)) adj2 G).trans (id_comp _)
    exact (assoc _ _ _).symm.trans <|
      (cA (· ≫ (PaperLib.EtaleCohomology.smallEtalePushforwardId X).hom.app G) h).trans
        ((PaperLib.EtaleCohomology.smallEtalePushforwardId X).inv_hom_id_app G)
  have hid : ((PaperLib.EtaleCohomology.smallEtalePushforwardId X).hom.app G).hom.app
      (op (etMk (𝟙 X))) = G.obj.map e1.hom.op :=
    (pfId_hom_app_app G (etMk (𝟙 X))).trans <|
      cA (fun m : etMk (𝟙 X) ⟶ (Scheme.Hom.smallEtaleBaseChange (𝟙 X)).obj (etMk (𝟙 X)) ↦
        G.obj.map m.op) ((isTerminalBaseChangeMkId (𝟙 X)).hom_ext _ _)
  have htot : unitAppTop (𝟙 X) G ≫ ((eB (𝟙 X)).obj G).obj.map e1.hom.op ≫
      (eId.hom.app G).hom.app (op (etMk (𝟙 X))) = 𝟙 _ :=
    (cA (unitAppTop (𝟙 X) G ≫ ·) (hnat.trans (cA (_ ≫ ·) hid.symm))).trans <|
      cA (fun α : G ⟶ G ↦ α.hom.app (op (etMk (𝟙 X)))) htri
  exact cH htot (Sheaf.H.equiv₀ G hTX x)

private lemma smallEtaleH0_eq_zero_of_stalks_eq_zero {X : Scheme.{u}} (H : EtSh.{u} X)
    (δ : H.H 0) (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (u : Spec (.of Ω) ⟶ X),
      (ptEt u).toPresheafFiber (etMk (𝟙 X)) (Over.homMk u (comp_id u)) H.obj
        (Sheaf.H.equiv₀ H (Scheme.Etale.mkIdTerminal X) δ) = 0) : δ = 0 := by
  let hT := Scheme.Etale.mkIdTerminal X
  let T := etMk (𝟙 X)
  let s := Sheaf.H.equiv₀ H hT δ
  suffices hs : s = 0 by exact (Sheaf.H.equiv₀ H hT).injective (hs.trans (map_zero _).symm)
  have hloc (x : X) : ∃ (W : X.Etale) (g : W ⟶ T),
      x ∈ Set.range g.left ∧ H.obj.map g.op s = 0 := by
    let Ω := AlgebraicClosure (X.residueField x)
    let u : Spec (.of Ω) ⟶ X :=
      Spec.map (crH (algebraMap (X.residueField x) Ω)) ≫ X.fromSpecResidueField x
    have hu : u default = x := by
      change X.fromSpecResidueField x _ = x
      exact (Scheme.fromSpecResidueField_apply x _).trans rfl
    have hst := h Ω u
    obtain ⟨W, g, w, hw, hzero⟩ := ((ptEt u).toPresheafFiber_eq_iff' T
      (Over.homMk u (comp_id u)) s 0).mp (hst.trans (map_zero _).symm)
    refine ⟨W, g, ⟨w.left (default : Spec (.of Ω)), ?_⟩, hzero.trans (map_zero _)⟩
    exact (cA (fun φ : Over.mk u ⟶ _ ↦ φ.left (default : Spec (.of Ω))) hw).trans hu
  choose W g hmem hzero using hloc
  have hcov : ⋃ x : X, Set.range (g x).left = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨x, hmem x⟩
  have hsh : Presieve.IsSheafFor (H.obj ⋙ forget Ab.{u}) (Presieve.ofArrows W g) :=
    (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff (Presieve.ofArrows W g) H.obj).mpr fun E ↦
      (Presieve.isSheafFor_iff_generate _).2 (H.property E.unop _
        ((Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr hcov))
  obtain ⟨_, -, huniq⟩ := (Presieve.isSheafFor_arrows_iff (H.obj ⋙ forget Ab.{u}) g).mp hsh
    (fun _ ↦ (0 : H.obj.obj (op (W _)))) fun _ _ _ _ _ _ ↦ by
      change H.obj.map _ 0 = H.obj.map _ 0; rw [map_zero, map_zero]
  exact (huniq s hzero).trans (huniq 0 fun x ↦ by change H.obj.map _ 0 = 0; exact map_zero _).symm

/-- **Universal degree-`0` base change along a morphism with a section and connected geometric
fibers**: if `p : U ⟶ S` has a section `s₀ : S ⟶ U` (`s₀ ≫ p = 𝟙 S`) and every geometric fiber
`pullback p xbar` (`[Field Ω] [IsSepClosed Ω]`) is connected, then `p^* : H^0_ét(S, G) →+
H^0_ét(U, p^* G)` is bijective for EVERY abelian small-étale sheaf `G` on `S`. -/
theorem bijective_smallEtalePullbackH0_of_section_geometricallyConnected {U S : Scheme.{u}}
    (p : U ⟶ S) (s₀ : S ⟶ U) (hs₀ : s₀ ≫ p = 𝟙 S)
    (hconn : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ S),
      ConnectedSpace (pullback p xbar : Scheme.{u}))
    (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective (p.smallEtaleCohomologyPullback G 0) := by
  obtain ⟨eComp, heComp⟩ := smallEtaleCohomologyPullback_comp_zero s₀ p G
  obtain ⟨eId, heId⟩ := smallEtaleCohomologyPullback_id_zero G
  let eEq : (eB (s₀ ≫ p)).obj G ≅ (eB (𝟙 S)).obj G :=
    eqToIso (congrArg (fun k : S ⟶ S ↦ (eB k).obj G) hs₀)
  let r : ((eB p).obj G).H 0 →+ G.H 0 :=
    (Sheaf.H.map (eComp.hom ≫ eEq.hom ≫ eId.hom) 0).comp
      (s₀.smallEtaleCohomologyPullback ((eB p).obj G) 0)
  have hrp : ∀ x : G.H 0, r (p.smallEtaleCohomologyPullback G 0 x) = x := fun x ↦ by
    dsimp only [r, AddMonoidHom.comp_apply]
    rw [Sheaf.H.map_comp_apply, Sheaf.H.map_comp_apply, heComp x, H0_eqToIso_apply hs₀ G x,
      heId x]
  refine ⟨fun x₁ x₂ h ↦ by rw [← hrp x₁, ← hrp x₂, h], fun τ ↦ ?_⟩
  refine ⟨r τ, ?_⟩
  let δ : ((eB p).obj G).H 0 := τ - p.smallEtaleCohomologyPullback G 0 (r τ)
  suffices hδ : δ = 0 from (sub_eq_zero.mp hδ).symm
  have hs₀δ : s₀.smallEtaleCohomologyPullback ((eB p).obj G) 0 δ = 0 := by
    have hrδ : r δ = 0 := by dsimp only [δ]; rw [map_sub, hrp, sub_self]
    exact (((Sheaf.functorH S.smallEtaleTopology 0).mapIso
      (eComp ≪≫ eEq ≪≫ eId)).addCommGroupIsoToAddEquiv).injective (hrδ.trans (map_zero _).symm)
  refine smallEtaleH0_eq_zero_of_stalks_eq_zero ((eB p).obj G) δ fun Ω _ _ ubar ↦ ?_
  let xbar : Spec (.of Ω) ⟶ S := ubar ≫ p
  let Ux := pullback p xbar
  let qU : Ux ⟶ U := pullback.fst p xbar
  let qΩ : Ux ⟶ Spec (.of Ω) := pullback.snd p xbar
  have : ConnectedSpace Ux := hconn Ω xbar
  let utilde : Spec (.of Ω) ⟶ Ux := pullback.lift ubar (𝟙 (Spec (.of Ω))) (id_comp xbar).symm
  let stilde : Spec (.of Ω) ⟶ Ux :=
    pullback.lift (xbar ≫ s₀) (𝟙 (Spec (.of Ω))) (by rw [assoc, hs₀, comp_id, id_comp])
  obtain ⟨e1, _⟩ := smallEtaleCohomologyPullback_comp_zero qU p G
  obtain ⟨e2, _⟩ := smallEtaleCohomologyPullback_comp_zero qΩ xbar G
  let e12 : (eB (qU ≫ p)).obj G ≅ (eB (qΩ ≫ xbar)).obj G :=
    eqToIso (congrArg (fun k : Ux ⟶ S ↦ (eB k).obj G) pullback.condition)
  let M := ((eB xbar).obj G).obj.obj (op (etMk (𝟙 (Spec (.of Ω)))))
  let eLC : (eB qU).obj ((eB p).obj G) ≅ Ux.smallEtaleLocallyConstantAb M :=
    e1 ≪≫ e12 ≪≫ e2.symm ≪≫
      (eB qΩ).mapIso (smallEtaleSheafIsoLocallyConstantOfIsSepClosed Ω ((eB xbar).obj G)) ≪≫
      smallEtalePullbackLocallyConstantIso qΩ M
  let δUx : ((eB qU).obj ((eB p).obj G)).H 0 := qU.smallEtaleCohomologyPullback ((eB p).obj G) 0 δ
  let cδ : LocallyConstant Ux M :=
    Sheaf.H.equiv₀ (Ux.smallEtaleLocallyConstantAb M) (Scheme.Etale.mkIdTerminal Ux)
      (Sheaf.H.map eLC.hom 0 δUx)
  have hStalkZero (pt : Spec (.of Ω) ⟶ Ux)
      (hpt : (ptEt (pt ≫ qU)).toPresheafFiber (etMk (𝟙 U)) (Over.homMk (pt ≫ qU) (comp_id _))
        ((eB p).obj G).obj (Sheaf.H.equiv₀ ((eB p).obj G) (Scheme.Etale.mkIdTerminal U) δ) = 0) :
      cδ (pt default) = 0 := by
    let eTU := Scheme.Etale.mkIdTerminal U
    let eTUx := Scheme.Etale.mkIdTerminal Ux
    let eTbc := eTUx.uniqueUpToIso (isTerminalBaseChangeMkId qU)
    let stIso := smallEtalePullbackStalkObjIso qU pt ((eB p).obj G)
    let tPt : (ptEt pt).fiber.obj (etMk (𝟙 Ux)) := Over.homMk pt (comp_id pt)
    have h0 : (ptEt pt).toPresheafFiber (etMk (𝟙 Ux)) tPt
        ((eB qU).obj ((eB p).obj G)).obj (Sheaf.H.equiv₀ _ eTUx δUx) = 0 := by
      apply (ConcreteCategory.bijective_of_isIso stIso.hom).1
      refine Eq.trans ?_ (map_zero stIso.hom.hom).symm
      have hsec : Sheaf.H.equiv₀ ((eB qU).obj ((eB p).obj G)) eTUx δUx =
          ((eB qU).obj ((eB p).obj G)).obj.map eTbc.hom.op
            (unitAppTop qU ((eB p).obj G) (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ)) :=
        smallEtaleCohomologyPullback_zero_eq_unit qU ((eB p).obj G) δ
      have hw := cH ((ptEt pt).toPresheafFiber_w eTbc.hom tPt ((eB qU).obj ((eB p).obj G)).obj)
        (unitAppTop qU ((eB p).obj G) (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ))
      refine (cA stIso.hom ((cA _ hsec).trans hw)).trans ?_
      refine (smallEtalePullbackStalkObjIso_hom_toPresheafFiber qU pt ((eB p).obj G)
        (etMk (𝟙 U)) _ _).trans ?_
      refine (congrArg (fun v ↦ (ptEt (pt ≫ qU)).toPresheafFiber (etMk (𝟙 U)) v
        ((eB p).obj G).obj (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ)) ?_).trans hpt
      apply Over.OverMorphism.ext
      change (pt ≫ eTbc.hom.left) ≫
        PaperLib.EtaleCohomology.smallEtaleBaseChangeProj qU (etMk (𝟙 U)) = pt ≫ qU
      rw [← comp_id ((pt ≫ eTbc.hom.left) ≫ _)]
      exact (assoc (pt ≫ eTbc.hom.left) _ (etMk (𝟙 U)).hom).trans <|
        (cA ((pt ≫ eTbc.hom.left) ≫ ·)
          (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom qU (etMk (𝟙 U)))).trans <|
          (assoc (pt ≫ eTbc.hom.left) _ qU).symm.trans <| (cA (· ≫ qU) <|
            (assoc pt eTbc.hom.left _).trans <|
              (cA (pt ≫ ·) (MorphismProperty.Over.w eTbc.hom)).trans (comp_id pt))
    have hLC0 : (ptEt pt).toPresheafFiber (etMk (𝟙 Ux)) tPt
        (Ux.smallEtaleLocallyConstantAb M).obj cδ = 0 := by
      have hnat := cH ((ptEt pt).toPresheafFiber_naturality eLC.hom.hom
        (etMk (𝟙 Ux)) tPt) (Sheaf.H.equiv₀ _ eTUx δUx)
      have hcEq : eLC.hom.hom.app (op (etMk (𝟙 Ux))) (Sheaf.H.equiv₀ _ eTUx δUx) = cδ :=
        Sheaf.H.equiv₀_naturality eTUx eLC.hom δUx
      have hnat' : (ptEt pt).toPresheafFiber (etMk (𝟙 Ux)) tPt
            (Ux.smallEtaleLocallyConstantAb M).obj
            (eLC.hom.hom.app (op (etMk (𝟙 Ux))) (Sheaf.H.equiv₀ _ eTUx δUx)) =
          (ptEt pt).presheafFiber.map eLC.hom.hom
            ((ptEt pt).toPresheafFiber (etMk (𝟙 Ux)) tPt ((eB qU).obj ((eB p).obj G)).obj
              (Sheaf.H.equiv₀ _ eTUx δUx)) :=
        (ConcreteCategory.comp_apply _ _ _).symm.trans
          (hnat.symm.trans (ConcreteCategory.comp_apply _ _ _))
      rw [← hcEq, hnat', h0, map_zero]
    obtain ⟨W, gW, w, hw, hzero⟩ := ((ptEt pt).toPresheafFiber_eq_iff' (etMk (𝟙 Ux)) tPt
      (P := (Ux.smallEtaleLocallyConstantAb M).obj) cδ 0).mp
      (hLC0.trans (map_zero ((ptEt pt).toPresheafFiber (etMk (𝟙 Ux)) tPt
        (Ux.smallEtaleLocallyConstantAb M).obj).hom).symm)
    have hptEq : gW.left (w.left (default : Spec (.of Ω))) = pt default :=
      cA (fun φ : Over.mk pt ⟶ _ ↦ φ.left (default : Spec (.of Ω))) hw
    have hval : cδ (gW.left (w.left (default : Spec (.of Ω)))) = 0 :=
      cA (fun f : LocallyConstant W.left M ↦ f (w.left (default : Spec (.of Ω))))
        (hzero.trans (map_zero _))
    rwa [hptEq] at hval
  have hst_congr {a b : Spec (.of Ω) ⟶ U} (h : a = b)
      (ha : (ptEt a).toPresheafFiber (etMk (𝟙 U)) (Over.homMk a (comp_id _))
        ((eB p).obj G).obj (Sheaf.H.equiv₀ ((eB p).obj G) (Scheme.Etale.mkIdTerminal U) δ) = 0) :
      (ptEt b).toPresheafFiber (etMk (𝟙 U)) (Over.homMk b (comp_id _))
        ((eB p).obj G).obj (Sheaf.H.equiv₀ ((eB p).obj G) (Scheme.Etale.mkIdTerminal U) δ) = 0 := by
    subst h; exact ha
  have hstilde_zero : cδ (stilde default) = 0 := by
    refine hStalkZero stilde (hst_congr (pullback.lift_fst _ _ _).symm ?_)
    let eTU := Scheme.Etale.mkIdTerminal U
    let eTS := Scheme.Etale.mkIdTerminal S
    let eTbc := eTS.uniqueUpToIso (isTerminalBaseChangeMkId s₀)
    let stIso := smallEtalePullbackStalkObjIso s₀ xbar ((eB p).obj G)
    let tX : (ptEt xbar).fiber.obj (etMk (𝟙 S)) := Over.homMk xbar (comp_id _)
    have h0 : (ptEt xbar).toPresheafFiber (etMk (𝟙 S)) tX
        ((eB s₀).obj ((eB p).obj G)).obj
          (Sheaf.H.equiv₀ _ eTS (s₀.smallEtaleCohomologyPullback ((eB p).obj G) 0 δ)) = 0 := by
      rw [hs₀δ, map_zero, map_zero]
    have hsec : Sheaf.H.equiv₀ ((eB s₀).obj ((eB p).obj G)) eTS
        (s₀.smallEtaleCohomologyPullback ((eB p).obj G) 0 δ) =
        ((eB s₀).obj ((eB p).obj G)).obj.map eTbc.hom.op
          (unitAppTop s₀ ((eB p).obj G) (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ)) :=
      smallEtaleCohomologyPullback_zero_eq_unit s₀ ((eB p).obj G) δ
    have hw := cH ((ptEt xbar).toPresheafFiber_w eTbc.hom tX ((eB s₀).obj ((eB p).obj G)).obj)
      (unitAppTop s₀ ((eB p).obj G) (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ))
    have h1 : (ptEt (xbar ≫ s₀)).toPresheafFiber (etMk (𝟙 U))
        (Over.homMk (((ptEt xbar).fiber.map eTbc.hom tX).left ≫
          PaperLib.EtaleCohomology.smallEtaleBaseChangeProj s₀ (etMk (𝟙 U))) _)
        ((eB p).obj G).obj (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ) = 0 :=
      (smallEtalePullbackStalkObjIso_hom_toPresheafFiber s₀ xbar ((eB p).obj G)
        (etMk (𝟙 U)) _ _).symm.trans <|
        (cA stIso.hom (hw.symm.trans ((cA _ hsec.symm).trans h0))).trans (map_zero stIso.hom.hom)
    refine (congrArg (fun v ↦ (ptEt (xbar ≫ s₀)).toPresheafFiber (etMk (𝟙 U)) v
      ((eB p).obj G).obj (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ)) ?_).trans h1
    apply Over.OverMorphism.ext
    change xbar ≫ s₀ = (xbar ≫ eTbc.hom.left) ≫
      PaperLib.EtaleCohomology.smallEtaleBaseChangeProj s₀ (etMk (𝟙 U))
    symm; rw [← comp_id ((xbar ≫ eTbc.hom.left) ≫ _)]
    exact (assoc (xbar ≫ eTbc.hom.left) _ (etMk (𝟙 U)).hom).trans <|
      (cA ((xbar ≫ eTbc.hom.left) ≫ ·)
        (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom s₀ (etMk (𝟙 U)))).trans <|
        (assoc (xbar ≫ eTbc.hom.left) _ s₀).symm.trans <| (cA (· ≫ s₀) <|
          (assoc xbar eTbc.hom.left _).trans <|
            (cA (xbar ≫ ·) (MorphismProperty.Over.w eTbc.hom)).trans (comp_id xbar))
  have hc_zero : cδ = 0 := LocallyConstant.ext fun y ↦
    (congrFun (cδ.isLocallyConstant.eq_const y) (stilde default)).symm.trans hstilde_zero
  have hδUx_zero : δUx = 0 := by
    have h1 : Sheaf.H.map eLC.hom 0 δUx = 0 :=
      (Sheaf.H.equiv₀ (Ux.smallEtaleLocallyConstantAb M)
        (Scheme.Etale.mkIdTerminal Ux)).injective (hc_zero.trans (map_zero _).symm)
    rw [← Sheaf.H.map_id_apply δUx, ← eLC.hom_inv_id, Sheaf.H.map_comp_apply, h1, map_zero]
  refine hst_congr (pullback.lift_fst (f := p) (g := xbar) ubar (𝟙 (Spec (.of Ω)))
    (id_comp xbar).symm) ?_
  let eTU := Scheme.Etale.mkIdTerminal U
  let eTUx := Scheme.Etale.mkIdTerminal Ux
  let eTbc := eTUx.uniqueUpToIso (isTerminalBaseChangeMkId qU)
  let stIso := smallEtalePullbackStalkObjIso qU utilde ((eB p).obj G)
  let tUt : (ptEt utilde).fiber.obj (etMk (𝟙 Ux)) := Over.homMk utilde (comp_id _)
  have h0 : (ptEt utilde).toPresheafFiber (etMk (𝟙 Ux)) tUt
      ((eB qU).obj ((eB p).obj G)).obj (Sheaf.H.equiv₀ _ eTUx δUx) = 0 := by
    rw [hδUx_zero, map_zero, map_zero]
  have hsec : Sheaf.H.equiv₀ ((eB qU).obj ((eB p).obj G)) eTUx δUx =
      ((eB qU).obj ((eB p).obj G)).obj.map eTbc.hom.op
        (unitAppTop qU ((eB p).obj G) (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ)) :=
    smallEtaleCohomologyPullback_zero_eq_unit qU ((eB p).obj G) δ
  have hw := cH ((ptEt utilde).toPresheafFiber_w eTbc.hom tUt ((eB qU).obj ((eB p).obj G)).obj)
    (unitAppTop qU ((eB p).obj G) (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ))
  have h1 : (ptEt (utilde ≫ qU)).toPresheafFiber (etMk (𝟙 U))
      (Over.homMk (((ptEt utilde).fiber.map eTbc.hom tUt).left ≫
        PaperLib.EtaleCohomology.smallEtaleBaseChangeProj qU (etMk (𝟙 U))) _)
      ((eB p).obj G).obj (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ) = 0 :=
    (smallEtalePullbackStalkObjIso_hom_toPresheafFiber qU utilde ((eB p).obj G)
      (etMk (𝟙 U)) _ _).symm.trans <|
      (cA stIso.hom (hw.symm.trans ((cA _ hsec.symm).trans h0))).trans (map_zero stIso.hom.hom)
  refine (congrArg (fun v ↦ (ptEt (utilde ≫ qU)).toPresheafFiber (etMk (𝟙 U)) v
    ((eB p).obj G).obj (Sheaf.H.equiv₀ ((eB p).obj G) eTU δ)) ?_).trans h1
  apply Over.OverMorphism.ext
  change utilde ≫ qU = (utilde ≫ eTbc.hom.left) ≫
    PaperLib.EtaleCohomology.smallEtaleBaseChangeProj qU (etMk (𝟙 U))
  symm; rw [← comp_id ((utilde ≫ eTbc.hom.left) ≫ _)]
  exact (assoc (utilde ≫ eTbc.hom.left) _ (etMk (𝟙 U)).hom).trans <|
    (cA ((utilde ≫ eTbc.hom.left) ≫ ·)
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom qU (etMk (𝟙 U)))).trans <|
      (assoc (utilde ≫ eTbc.hom.left) _ qU).symm.trans <| (cA (· ≫ qU) <|
        (assoc utilde eTbc.hom.left _).trans <|
          (cA (utilde ≫ ·) (MorphismProperty.Over.w eTbc.hom)).trans (comp_id utilde))

private def polyTensorRingEquiv (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    R[X] ⊗[R] S ≃+* S[X] := by
  let f : R[X] ⊗[R] S →ₐ[R] S[X] :=
    Algebra.TensorProduct.lift (Polynomial.mapAlgHom (Algebra.ofId R S))
      ((Polynomial.CAlgHom (R := S)).restrictScalars R) (fun _ _ ↦ Commute.all _ _)
  let g : S[X] →+* (R[X] ⊗[R] S) :=
    Polynomial.eval₂RingHom
      (Algebra.TensorProduct.includeRight (R := R) (A := R[X]) (B := S)).toRingHom
      (Polynomial.X ⊗ₜ[R] (1 : S))
  refine RingEquiv.ofRingHom f.toRingHom g ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro c; change f (Polynomial.eval₂ _ _ (Polynomial.C c)) = Polynomial.C c
      rw [Polynomial.eval₂_C]
      change f ((1 : R[X]) ⊗ₜ[R] c) = Polynomial.C c
      dsimp only [f]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
    · change f (Polynomial.eval₂ _ _ Polynomial.X) = Polynomial.X
      rw [Polynomial.eval₂_X]
      dsimp only [f]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact Polynomial.map_X _
  · apply RingHom.ext; intro z
    refine TensorProduct.inductionOn z (fun p a ↦ ?_) (fun u v hu hv ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at hu hv ⊢; rw [hu, hv])
    have hp : ∀ q : R[X], g (Polynomial.map (algebraMap R S) q) = q ⊗ₜ[R] (1 : S) := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [Polynomial.map_add, map_add, TensorProduct.add_tmul, h₁, h₂]
      | monomial m c =>
        rw [Polynomial.map_monomial]
        change Polynomial.eval₂ _ _ (Polynomial.monomial m (algebraMap R S c)) = _
        rw [Polynomial.eval₂_monomial]
        change ((1 : R[X]) ⊗ₜ[R] algebraMap R S c) * (Polynomial.X ⊗ₜ[R] (1 : S)) ^ m =
          Polynomial.monomial m c ⊗ₜ[R] (1 : S)
        rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def,
          Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
    change g (f (p ⊗ₜ[R] a)) = p ⊗ₜ[R] a
    dsimp only [f]; rw [Algebra.TensorProduct.lift_tmul]
    change g (Polynomial.map (algebraMap R S) p * Polynomial.C a) = p ⊗ₜ[R] a
    rw [map_mul, hp p]
    change (p ⊗ₜ[R] (1 : S)) * Polynomial.eval₂ _ _ (Polynomial.C a) = p ⊗ₜ[R] a
    rw [Polynomial.eval₂_C]
    change (p ⊗ₜ[R] (1 : S)) * ((1 : R[X]) ⊗ₜ[R] a) = p ⊗ₜ[R] a
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- **Universal degree-`0` homotopy invariance for `𝔸¹_R = Spec R[X]`**: over ANY commutative ring
`R` and ANY abelian small-étale sheaf `G` on `Spec R`, pullback along `Spec R[X] ⟶ Spec R` is
bijective on `H^0_ét`. -/
theorem bijective_affineLinePullback_zero (R : Type u) [CommRing R]
    (G : Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective
      ((Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))).smallEtaleCohomologyPullback
        G 0) := by
  let π : Spec (.of R[X]) ⟶ Spec (.of R) := Spec.map (crH Polynomial.C)
  let s₀ : Spec (.of R) ⟶ Spec (.of R[X]) := Spec.map (crH (Polynomial.evalRingHom 0))
  have hs₀ : s₀ ≫ π = 𝟙 (Spec (.of R)) := by
    dsimp only [s₀, π]; rw [← Spec.map_comp]
    have hcomp : crH (Polynomial.C : R →+* R[X]) ≫ crH (Polynomial.evalRingHom 0) = 𝟙 _ := by
      ext r; exact Polynomial.eval_C
    rw [hcomp, Spec.map_id]
  refine bijective_smallEtalePullbackH0_of_section_geometricallyConnected π s₀ hs₀
    (fun K _ _ xbar ↦ ?_) G
  let φ : CommRingCat.of R ⟶ CommRingCat.of K := (Scheme.Spec.preimage xbar).unop
  have hφ : Spec.map φ = xbar := Scheme.Spec.map_preimage xbar
  let _ : Algebra R K := φ.hom.toAlgebra
  let ePoly : R[X] ⊗[R] K ≃+* K[X] := polyTensorRingEquiv R K
  let isoPb : pullback π xbar ≅ Spec (.of K[X]) :=
    pullback.congrHom rfl hφ.symm ≪≫
    pullbackSpecIso R R[X] K ≪≫
    Scheme.Spec.mapIso ePoly.symm.toCommRingCatIso.op
  have : IrreducibleSpace (Spec (.of K[X])) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum K[X]))
  exact isoPb.inv.homeomorph.connectedSpace_iff.mp inferInstance

private lemma bijective_baseChange_zero_of_square {X Y X' Y' : Scheme.{u}}
    {iX : X' ⟶ X} {πX : X ⟶ Y} {πX' : X' ⟶ Y'} {iY : Y' ⟶ Y} (hsq : iX ≫ πX = πX' ≫ iY)
    (G : EtSh.{u} Y) (hL : Function.Bijective (πX.smallEtaleCohomologyPullback G 0))
    (hR : Function.Bijective ((πX'.smallEtaleCohomologyPullback ((eB iY).obj G) 0) ∘
      (iY.smallEtaleCohomologyPullback G 0))) :
    Function.Bijective (iX.smallEtaleCohomologyPullback ((eB πX).obj G) 0) := by
  obtain ⟨eL, heL⟩ := smallEtaleCohomologyPullback_comp_zero iX πX G
  obtain ⟨eR, heR⟩ := smallEtaleCohomologyPullback_comp_zero πX' iY G
  let eEq : (eB (iX ≫ πX)).obj G ≅ (eB (πX' ≫ iY)).obj G :=
    eqToIso (congrArg (fun m ↦ (eB m).obj G) hsq)
  have hcomp : Function.Bijective
      ((Sheaf.H.map (eL.hom ≫ eEq.hom ≫ eR.inv) 0) ∘
        (iX.smallEtaleCohomologyPullback ((eB πX).obj G) 0) ∘
        (πX.smallEtaleCohomologyPullback G 0)) := by
    have heq : (Sheaf.H.map (eL.hom ≫ eEq.hom ≫ eR.inv) 0) ∘
        (iX.smallEtaleCohomologyPullback ((eB πX).obj G) 0) ∘
        (πX.smallEtaleCohomologyPullback G 0) =
        (πX'.smallEtaleCohomologyPullback ((eB iY).obj G) 0) ∘
        (iY.smallEtaleCohomologyPullback G 0) := by
      funext x; simp only [Function.comp_apply, Sheaf.H.map_comp_apply, heL x]
      rw [H0_eqToIso_apply hsq G x, ← heR x, ← Sheaf.H.map_comp_apply, eR.hom_inv_id,
        Sheaf.H.map_id_apply]
    rw [heq]; exact hR
  have hIso := ((Sheaf.functorH X'.smallEtaleTopology 0).mapIso
    (eL ≪≫ eEq ≪≫ eR.symm)).addCommGroupIsoToAddEquiv.bijective
  refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨a₁, rfl⟩ := hL.2 x₁; obtain ⟨a₂, rfl⟩ := hL.2 x₂
    exact congrArg _ (hcomp.1 (by simp only [Function.comp_apply, h]))
  · obtain ⟨a, ha⟩ := hcomp.2 (Sheaf.H.map (eL.hom ≫ eEq.hom ≫ eR.inv) 0 y)
    exact ⟨πX.smallEtaleCohomologyPullback G 0 a, hIso.1 ha⟩

/-- **Universal degree-`0` base change for `𝔸¹_A` over EVERY strictly Henselian local ring `A`**:
for any strictly Henselian local ring `A` and any abelian small-étale sheaf `G` on `Spec A`,
closed-fiber pullback `Spec κ(A)[X] ⟶ Spec A[X]` is bijective on `H^0_ét` for `π^* G`. -/
theorem affineLineBaseChange_zero_strictHenselian_bijective (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (G : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective
      ((Spec.map (CommRingCat.ofHom
        (Polynomial.mapRingHom (IsLocalRing.residue A)))).smallEtaleCohomologyPullback
        (((Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X]))).smallEtalePullback
          AddCommGrpCat.{u}).obj G) 0) := by
  let k := IsLocalRing.ResidueField A
  have hsq : Spec.map (crH (Polynomial.mapRingHom (IsLocalRing.residue A))) ≫
      Spec.map (crH (Polynomial.C : A →+* A[X])) =
      Spec.map (crH (Polynomial.C : k →+* k[X])) ≫ Spec.map (crH (IsLocalRing.residue A)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    exact Polynomial.map_C (IsLocalRing.residue A)
  exact bijective_baseChange_zero_of_square hsq G (bijective_affineLinePullback_zero A G)
    ((bijective_affineLinePullback_zero k _).comp
      (bijective_smallEtaleCohomologyPullback_closedPoint_zero A G))

/-- **Universal degree-`0` base change for smooth curves (and smooth schemes with connected
geometric fibers) over EVERY strictly Henselian local ring `A`**: if `p : U ⟶ Spec A` is smooth
with nonempty closed fiber and connected geometric fibers, then closed-fiber pullback `U_s ⟶ U` is
bijective on `H^0_ét` for `p^* G` for EVERY abelian sheaf `G` on `Spec A`. -/
theorem smoothCurveBaseChange_zero_strictHenselian_bijective (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {U : Scheme.{u}}
    (p : U ⟶ Spec (.of A)) [Smooth p]
    [Nonempty (pullback p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) : Scheme.{u})]
    (hconn : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ Spec (.of A)),
      ConnectedSpace (pullback p xbar : Scheme.{u}))
    (G : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective
      ((pullback.fst p (Spec.map (CommRingCat.ofHom
        (IsLocalRing.residue A)))).smallEtaleCohomologyPullback
        ((p.smallEtalePullback AddCommGrpCat.{u}).obj G) 0) := by
  let k := IsLocalRing.ResidueField A
  let i₀ : Spec (.of k) ⟶ Spec (.of A) := Spec.map (crH (IsLocalRing.residue A))
  let U_s := pullback p i₀
  let j_s : U_s ⟶ U := pullback.fst p i₀
  let p_s : U_s ⟶ Spec (.of k) := pullback.snd p i₀
  obtain ⟨s₀, hs₀⟩ := exists_section_of_smooth_strictHenselian A p
  let s_k : Spec (.of k) ⟶ U_s := pullback.lift (i₀ ≫ s₀) (𝟙 (Spec (.of k)))
    (by rw [assoc, hs₀, comp_id, id_comp])
  have hs_k : s_k ≫ p_s = 𝟙 (Spec (.of k)) := pullback.lift_snd _ _ _
  have hconn_k : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ Spec (.of k)),
      ConnectedSpace (pullback p_s xbar : Scheme.{u}) := fun Ω _ _ xbar ↦ by
    have hpb : IsPullback (pullback.fst p_s xbar ≫ j_s) (pullback.snd p_s xbar) p (xbar ≫ i₀) :=
      (IsPullback.of_hasPullback p_s xbar).paste_horiz (IsPullback.of_hasPullback p i₀)
    have : ConnectedSpace (pullback p (xbar ≫ i₀) : Scheme.{u}) := hconn Ω (xbar ≫ i₀)
    exact hpb.isoPullback.inv.homeomorph.connectedSpace_iff.mp inferInstance
  exact bijective_baseChange_zero_of_square (pullback.condition (f := p) (g := i₀)) G
    (bijective_smallEtalePullbackH0_of_section_geometricallyConnected p s₀ hs₀ hconn G)
    ((bijective_smallEtalePullbackH0_of_section_geometricallyConnected p_s s_k hs_k hconn_k _).comp
      (bijective_smallEtaleCohomologyPullback_closedPoint_zero A G))

end UniversalDegreeZeroBaseChange

end PaperLib.AlgebraicGeometry.Cohomology.Etale
