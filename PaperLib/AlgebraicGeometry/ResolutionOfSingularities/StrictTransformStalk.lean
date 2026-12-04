/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularBlowupDim
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform

import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Filtration
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Strict-Transform Stalk Computation on Affine Blowup Charts

This module computes the stalk ideal of the strict transform `I.blowupMap ι` of a closed
immersion `ι : X ⟶ W` along an ambient blowup `I.blowupToBase : I.blowup ⟶ W`, identifying it on
every affine blowup chart `B = (I.stalkIdeal w).affineBlowup a (Localization.Away a)` with the
localization of the saturated ideal `((ι.ker.stalkIdeal w) · A_a) ∩ B`, and proves the elementary
prime-exceptional divisor criterion showing that the strict transform of a locally principal
hypersurface along a regular center remains locally principal.

## Main results

* `AlgebraicGeometry.blowupStalkChartAffineEquiv`: stalk ring equivalence identifying
  `I.blowup.presheaf.stalk w'` with `Localization.AtPrime q.asIdeal` on an affine blowup chart.
* `AlgebraicGeometry.stalkIdeal_strictTransform_affineBlowup_eq`: under
  `blowupStalkChartAffineEquiv`, `(I.blowupMap ι).ker.stalkIdeal w'` equals the localization at
  `q` of `((ι.ker.stalkIdeal w) · A_a) ∩ B`.
* `AlgebraicGeometry.isPrincipal_and_ne_bot_saturated_affineBlowup`: pure commutative-algebra
  criterion showing that when the exceptional chart generator `a` is a unit or prime in `B`, any
  prime localization of `((f) · A_a) ∩ B` is principal and nonzero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry reesAlgebra

namespace AlgebraicGeometry

universe u

/-- Noetherianity of a blowup of a Noetherian scheme. -/
theorem isNoetherian_blowup {W : Scheme.{u}} [IsNoetherian W] (I : W.IdealSheafData) :
    IsNoetherian I.blowup := by
  have _ : IsLocallyNoetherian I.blowup := LocallyOfFiniteType.isLocallyNoetherian I.blowupToBase
  have _ : CompactSpace I.blowup := QuasiCompact.compactSpace_of_compactSpace I.blowupToBase
  exact {}

/-- Canonical stalk isomorphism identifying `I.blowup.presheaf.stalk w'` with
`Localization.AtPrime q.asIdeal` for `w' = (affineBlowupι ha ≫ blowupStalkChart I w) q`. -/
noncomputable def blowupStalkChartAffineEquiv {W : Scheme.{u}} (I : W.IdealSheafData) (w : W)
    {a : W.presheaf.stalk w} (ha : a ∈ I.stalkIdeal w)
    (q : PrimeSpectrum ((I.stalkIdeal w).affineBlowup a (Localization.Away a))) :
    I.blowup.presheaf.stalk
      ((affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w) q) ≃+*
      Localization.AtPrime q.asIdeal := by
  let ψ := affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w
  let q' : Spec (.of ((I.stalkIdeal w).affineBlowup a (Localization.Away a))) := q
  have hIsoψ : IsIso (ψ.stalkMap q') := by
    dsimp only [ψ]
    rw [Scheme.Hom.stalkMap_comp]
    have h1 : IsIso ((blowupStalkChart I w).stalkMap (affineBlowupι (Localization.Away a) ha q')) :=
      isIso_stalkMap_blowupStalkChart I w (affineBlowupι (Localization.Away a) ha q')
    have h2 : IsIso ((affineBlowupι (Localization.Away a) ha).stalkMap q') := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  exact (@asIso _ _ _ _ _ hIsoψ ≪≫ Spec.stalkIso (.of _) q).commRingCatIsoToRingEquiv

/-- Underlying ring homomorphism of `blowupStalkChartAffineEquiv`. -/
private theorem blowupStalkChartAffineEquiv_toRingHom {W : Scheme.{u}} (I : W.IdealSheafData)
    (w : W) {a : W.presheaf.stalk w} (ha : a ∈ I.stalkIdeal w)
    (q : PrimeSpectrum ((I.stalkIdeal w).affineBlowup a (Localization.Away a))) :
    let ψ := affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w
    let q' : Spec (.of ((I.stalkIdeal w).affineBlowup a (Localization.Away a))) := q
    (blowupStalkChartAffineEquiv I w ha q).toRingHom =
      (Spec.stalkIso (.of _) q).hom.hom.comp (ψ.stalkMap q').hom :=
  rfl

/-- On an integral closed subscheme `ι : X ⟶ W`, the stalk ideal `ι.ker.stalkIdeal w` is prime
for every `w ∈ Set.range ι`. -/
theorem isPrime_stalkIdeal_of_mem_range {W X : Scheme.{u}} [IsIntegral X] (ι : X ⟶ W)
    [IsClosedImmersion ι] {w : W} (hw : w ∈ Set.range ι) : (ι.ker.stalkIdeal w).IsPrime := by
  obtain ⟨z, rfl⟩ := hw
  have _ : IsDomain (X.presheaf.stalk z) := inferInstance
  let e := stalkQuotEquiv ι z
  have _ : IsDomain (W.presheaf.stalk (ι z) ⧸ ι.ker.stalkIdeal (ι z)) :=
    Function.Injective.isDomain e.toRingHom e.injective
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

/-- On an affine scheme `X`, evaluating `ofIdealTop J` on `⟨⊤, isAffineOpen_top X⟩` yields `J`. -/
theorem ofIdealTop_ideal_top {X : Scheme.{u}} [IsAffine X] (J : Ideal Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top X⟩ = J := by
  simp [Scheme.IdealSheafData.ofIdealTop_ideal]

/-- Transporting `blowupToBase` along an equality of ideal sheaves. -/
private theorem eqToIso_blowup_hom_blowupToBase {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.blowup h)).hom ≫ J.blowupToBase = I.blowupToBase := by
  subst h; simp

/-- Transporting strict-transform kernels along an equality of ideal sheaves. -/
private theorem comap_ker_eqToIso_blowup {X Y : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J)
    (f : Y ⟶ X) :
    (J.blowupMap f).ker.comap (eqToIso (congrArg Scheme.IdealSheafData.blowup h)).hom =
      (I.blowupMap f).ker := by
  subst h; simp

/-- Support of `ofIdealTop (I_A.map (ΓSpecIso (.of A)).inv.hom)` on `Spec A` equals
`PrimeSpectrum.zeroLocus I_A`. -/
private theorem support_ofIdealTop_Spec {A : Type u} [CommRing A] (I_A : Ideal A) :
    ((Scheme.IdealSheafData.ofIdealTop (I_A.map (Scheme.ΓSpecIso (.of A)).inv.hom)).support :
      Set (Spec (.of A))) = PrimeSpectrum.zeroLocus (I_A : Set A) := by
  ext x
  have _ : x.asIdeal.IsPrime := x.2
  have hsurj : Function.Surjective (Scheme.ΓSpecIso (.of A)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2
  change x ∈ (Scheme.IdealSheafData.ofIdealTop
    (I_A.map (Scheme.ΓSpecIso (.of A)).inv.hom)).support ↔ x ∈ PrimeSpectrum.zeroLocus (I_A : Set A)
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩) trivial,
    Scheme.mem_zeroLocus_iff, ofIdealTop_ideal_top]
  constructor
  · intro h r hr
    by_contra hrp
    have hu : IsUnit (algebraMap A (Localization.AtPrime x.asIdeal) r) :=
      IsLocalization.map_units _ ⟨r, show r ∈ x.asIdeal.primeCompl from hrp⟩
    have hu' : IsUnit ((Spec (.of A)).presheaf.germ ⊤ x trivial
        ((Scheme.ΓSpecIso (.of A)).inv r)) := by
      have h2 := congrArg (fun m : CommRingCat.of A ⟶ _ ↦ m r)
        (Spec.algebraMap_stalkIso_inv (R := .of A) (x := x))
      dsimp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h2
      rw [← h2]; exact hu.map (Spec.stalkIso (.of A) x).inv.hom
    exact h _ (Ideal.mem_map_of_mem _ hr)
      ((Scheme.mem_basicOpen (Spec (.of A)) ((Scheme.ΓSpecIso (.of A)).inv r) x trivial).mpr hu')
  · intro h s hs hbasic
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hs
    have hu' :=
      (Scheme.mem_basicOpen (Spec (.of A)) ((Scheme.ΓSpecIso (.of A)).inv r) x trivial).mp hbasic
    have h2 := congrArg (fun m : Γ(Spec (.of A), ⊤) ⟶ _ ↦ m ((Scheme.ΓSpecIso (.of A)).inv r))
      (Spec.germ_stalkMapIso_hom (R := .of A) (x := x))
    dsimp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h2
    have h3 : (Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv r) = r :=
      congrArg (fun m : CommRingCat.of A ⟶ CommRingCat.of A ↦ m r)
        (Scheme.ΓSpecIso (.of A)).inv_hom_id
    rw [h3] at h2
    have hu : IsUnit (algebraMap A (Localization.AtPrime x.asIdeal) r) := by
      rw [← h2]; exact hu'.map (Spec.stalkIso (.of A) x).hom.hom
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime x.asIdeal)
      x.asIdeal r).mp hu (h hr)

/-- On any scheme `T` mapping to `Spec B` whose image in `Spec A` misses the support of `I_A`,
the global section `rB (algebraMap A B a)` is a unit in `Γ(T, ⊤)`. -/
private theorem isUnit_global_a_of_misses_support {A : Type u} [CommRing A] (I_A : Ideal A)
    {a : A} (ha : a ∈ I_A) {T : Scheme.{u}}
    (sfst : T ⟶ Spec (.of (I_A.affineBlowup a (Localization.Away a))))
    (hmiss : ∀ z : T, (sfst ≫ Spec.map (CommRingCat.ofHom
        (algebraMap A (I_A.affineBlowup a (Localization.Away a))))) z ∉
      ((Scheme.IdealSheafData.ofIdealTop (I_A.map (Scheme.ΓSpecIso (.of A)).inv.hom)).support :
        Set (Spec (.of A)))) :
    let B := I_A.affineBlowup a (Localization.Away a)
    IsUnit ((sfst.appTop.hom.comp (Scheme.ΓSpecIso (.of B)).inv.hom) (algebraMap A B a)) := by
  intro B
  let I_sheaf := Scheme.IdealSheafData.ofIdealTop (I_A.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let rB : B →+* Γ(T, ⊤) := sfst.appTop.hom.comp (Scheme.ΓSpecIso (.of B)).inv.hom
  have htop : T.basicOpen (rB (algebraMap A B a)) = ⊤ := by
    ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_contra hnot
    have hnot_u : ¬ IsUnit (T.presheaf.germ ⊤ z trivial (rB (algebraMap A B a))) :=
      fun hu ↦ hnot ((Scheme.mem_basicOpen _ _ z trivial).mpr hu)
    have hmem_aB : algebraMap A B a ∈ (sfst z).asIdeal := by
      by_contra ha_not
      have hnat : (sfst.stalkMap z) ((Spec (.of B)).presheaf.germ ⊤ (sfst z) trivial
          ((Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a))) =
          T.presheaf.germ ⊤ z trivial (rB (algebraMap A B a)) := by
        have h2 := congrArg (fun m : Γ(Spec (.of B), ⊤) ⟶ _ ↦
          m ((Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a))) (sfst.germ_stalkMap ⊤ z trivial)
        exact h2
      have huB : IsUnit ((Spec (.of B)).presheaf.germ ⊤ (sfst z) trivial
          ((Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a))) := by
        have h2 := congrArg (fun m : CommRingCat.of B ⟶ _ ↦ m (algebraMap A B a))
          (Spec.algebraMap_stalkIso_inv (R := .of B) (x := sfst z))
        dsimp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h2
        rw [← h2]
        have _ : (sfst z).asIdeal.IsPrime := (sfst z).2
        exact (IsLocalization.map_units _
          ⟨algebraMap A B a, show algebraMap A B a ∈ (sfst z).asIdeal.primeCompl from ha_not⟩
          ).map (Spec.stalkIso _ _).inv.hom
      exact hnot_u (hnat ▸ huB.map _)
    have hcomap_eq : I_sheaf.comap (Spec.map (CommRingCat.ofHom (algebraMap A B))) =
        Scheme.IdealSheafData.ofIdealTop
          (Ideal.span {(Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a)}) := by
      rw [← affineBlowupι_toSpecZero (I := I_A) (S := Localization.Away a) ha]
      exact comap_affineBlowupι_eq_ofIdealTop (I := I_A) (S := Localization.Away a) ha
    have hsupp_aB : sfst z ∈
        ((I_sheaf.comap (Spec.map (CommRingCat.ofHom (algebraMap A B)))).support :
          Set (Spec (.of B))) := by
      change sfst z ∈ (I_sheaf.comap (Spec.map (CommRingCat.ofHom (algebraMap A B)))).support
      rw [hcomap_eq, Scheme.IdealSheafData.mem_support_iff_of_mem
        (U := ⟨⊤, isAffineOpen_top _⟩) trivial, ofIdealTop_ideal_top, Scheme.mem_zeroLocus_iff]
      intro t ht hc
      change t ∈ Ideal.span {(Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a)} at ht
      rw [Ideal.mem_span_singleton] at ht
      obtain ⟨c, rfl⟩ := ht
      have hu1 := (Scheme.mem_basicOpen _ _ (sfst z) trivial).mp hc
      have hu2 : IsUnit ((Spec (.of B)).presheaf.germ ⊤ (sfst z) trivial
          ((Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a))) := by
        rw [map_mul] at hu1; exact isUnit_of_mul_isUnit_left hu1
      have h2 := congrArg (fun m : Γ(Spec (.of B), ⊤) ⟶ _ ↦
          m ((Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a)))
        (Spec.germ_stalkMapIso_hom (R := .of B) (x := sfst z))
      dsimp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h2
      have h3 : (Scheme.ΓSpecIso (.of B)).hom
          ((Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a)) = algebraMap A B a :=
        congrArg (fun m : CommRingCat.of B ⟶ CommRingCat.of B ↦ m (algebraMap A B a))
          (Scheme.ΓSpecIso (.of B)).inv_hom_id
      rw [h3] at h2
      have _ : (sfst z).asIdeal.IsPrime := (sfst z).2
      have hu3 : IsUnit (algebraMap B (Localization.AtPrime (sfst z).asIdeal)
          (algebraMap A B a)) := by
        rw [← h2]; exact hu2.map (Spec.stalkIso (.of B) (sfst z)).hom.hom
      exact (IsLocalization.AtPrime.isUnit_to_map_iff _ (sfst z).asIdeal _).mp hu3 hmem_aB
    rw [Scheme.IdealSheafData.support_comap] at hsupp_aB
    exact hmiss z hsupp_aB
  have hu_res := T.toRingedSpace.isUnit_res_basicOpen (rB (algebraMap A B a))
  have heq_hom : homOfLE (T.basicOpen_le (rB (algebraMap A B a))) = eqToHom htop := rfl
  have hIso_res : IsIso (T.presheaf.map
      (homOfLE (T.basicOpen_le (rB (algebraMap A B a)))).op) := by
    rw [heq_hom]; infer_instance
  have hu_inv := hu_res.map ((@asIso _ _ _ _ _ hIso_res).inv).hom
  have hback : ((@asIso _ _ _ _ _ hIso_res).inv).hom
      (T.presheaf.map (homOfLE (T.basicOpen_le (rB (algebraMap A B a)))).op
        (rB (algebraMap A B a))) = rB (algebraMap A B a) :=
    congrArg (fun m : Γ(T, ⊤) ⟶ Γ(T, ⊤) ↦ m (rB (algebraMap A B a)))
      (@asIso _ _ _ _ _ hIso_res).hom_inv_id
  exact hback ▸ hu_inv

/-- **Affine strict-transform kernel ideal**: on `Spec A` with ideal `I_A : Ideal A`, closed
subscheme `q : Spec (A ⧸ K_A) ⟶ Spec A`, and chart `a ∈ I_A`, `B = I_A.affineBlowup a`, the
pullback of the strict-transform kernel `(I_sheaf.blowupMap q).ker` to `Spec B` is the saturated
ideal `(K_A · A_a) ∩ B`. -/
private theorem comap_ker_blowupMap_Spec_affineBlowup {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I_A K_A : Ideal A) {a : A} (ha : a ∈ I_A) :
    let I_sheaf := Scheme.IdealSheafData.ofIdealTop (I_A.map (Scheme.ΓSpecIso (.of A)).inv.hom)
    let q : Spec (.of (A ⧸ K_A)) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K_A))
    let B := I_A.affineBlowup a (Localization.Away a)
    (I_sheaf.blowupMap q).ker.comap
        (affineBlowupι (Localization.Away a) ha ≫
          I_sheaf.blowupLift (Proj.toSpecCoeff (grade I_A))
            (by rw [toSpecCoeff_reesAlgebra]
                exact isEffectiveCartier_comap_toSpecZero_reesAlgebra I_A)) =
      Scheme.IdealSheafData.ofIdealTop
        (((K_A.map (algebraMap A (Localization.Away a))).comap
          (algebraMap B (Localization.Away a))).map (Scheme.ΓSpecIso (.of B)).inv.hom) := by
  intro I_sheaf q B
  let e_hom : Proj (grade I_A) ⟶ I_sheaf.blowup :=
    I_sheaf.blowupLift (Proj.toSpecCoeff (grade I_A))
      (by rw [toSpecCoeff_reesAlgebra]; exact isEffectiveCartier_comap_toSpecZero_reesAlgebra I_A)
  have he_toBase : e_hom ≫ I_sheaf.blowupToBase = Proj.toSpecCoeff (grade I_A) :=
    I_sheaf.blowupLift_blowupToBase _ _
  have _ : IsIso e_hom := by
    let inv_hom : I_sheaf.blowup ⟶ Proj (grade I_A) :=
      projReesAlgebraLift I_A I_sheaf.blowupToBase I_sheaf.isEffectiveCartier_comap_blowupToBase
    refine ⟨inv_hom, ?_, ?_⟩
    · have h1 : (e_hom ≫ inv_hom) ≫ Proj.toSpecZero (grade I_A) ≫
          Spec.map (gradeZeroEquiv I_A).toCommRingCatIso.hom =
          Proj.toSpecZero (grade I_A) ≫ Spec.map (gradeZeroEquiv I_A).toCommRingCatIso.hom := by
        rw [Category.assoc, projReesAlgebraLift_toSpecZero, ← toSpecCoeff_reesAlgebra, he_toBase,
          toSpecCoeff_reesAlgebra]
      refine projReesAlgebra_hom_ext (by rw [h1, Category.id_comp]) ?_
      rw [h1]
      exact isEffectiveCartier_comap_toSpecZero_reesAlgebra I_A
    · refine I_sheaf.blowup_hom_ext (by
          rw [Category.assoc, he_toBase, toSpecCoeff_reesAlgebra, projReesAlgebraLift_toSpecZero,
            Category.id_comp]) ?_
      rw [Category.assoc, he_toBase, toSpecCoeff_reesAlgebra, projReesAlgebraLift_toSpecZero]
      exact I_sheaf.isEffectiveCartier_comap_blowupToBase
  let h_open : Spec (.of B) ⟶ I_sheaf.blowup :=
    affineBlowupι (Localization.Away a) ha ≫ e_hom
  have _ : IsOpenImmersion h_open := inferInstance
  have hh_toBase : h_open ≫ I_sheaf.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    dsimp only [h_open]
    rw [Category.assoc, he_toBase, toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
  rw [I_sheaf.ker_blowupMap q]
  let W_open : (pullback q I_sheaf.blowupToBase).Opens :=
    (pullback.fst q I_sheaf.blowupToBase ≫ q) ⁻¹ᵁ I_sheaf.support.compl
  let f_open : W_open.toScheme ⟶ I_sheaf.blowup :=
    W_open.ι ≫ pullback.snd q I_sheaf.blowupToBase
  have _ : IsNoetherian (Spec (.of A)) := inferInstance
  have _ : IsNoetherian I_sheaf.blowup := isNoetherian_blowup I_sheaf
  have _ : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsClosedImmersion (pullback.snd q I_sheaf.blowupToBase) := inferInstance
  have _ : IsNoetherian (pullback q I_sheaf.blowupToBase) := by
    have _ : IsLocallyNoetherian (pullback q I_sheaf.blowupToBase) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd q I_sheaf.blowupToBase)
    have _ : CompactSpace ↥(pullback q I_sheaf.blowupToBase) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.snd q I_sheaf.blowupToBase)
    exact {}
  have _ : NoetherianSpace W_open.toScheme :=
    W_open.ι.isOpenEmbedding.isInducing.noetherianSpace
  have _ : QuasiCompact f_open := ⟨fun U _ _ ↦ NoetherianSpace.isCompact _⟩
  let Aa := Localization.Away a
  let Q_Aa := Aa ⧸ K_A.map (algebraMap A Aa)
  let φ_B : B →+* Q_Aa :=
    (Ideal.Quotient.mk (K_A.map (algebraMap A Aa))).comp (algebraMap B Aa)
  let f' : Spec (.of Q_Aa) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom φ_B)
  have hker_f' : f'.ker = Scheme.IdealSheafData.ofIdealTop
      (((K_A.map (algebraMap A Aa)).comap (algebraMap B Aa)).map
        (Scheme.ΓSpecIso (.of B)).inv.hom) := by
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom]
    congr 1; congr 1; ext b
    rw [RingHom.mem_ker, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [← hker_f']
  let ψ_X : (A ⧸ K_A) →+* Q_Aa :=
    Ideal.Quotient.lift K_A ((Ideal.Quotient.mk _).comp (algebraMap A Aa)) fun r hr ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  have hcomm_ring : ψ_X.comp (Ideal.Quotient.mk K_A) = φ_B.comp (algebraMap A B) := by
    ext r
    change Ideal.Quotient.mk _ (algebraMap A Aa r) =
      Ideal.Quotient.mk _ (algebraMap B Aa (algebraMap A B r))
    rw [← IsScalarTower.algebraMap_apply A B Aa]
  have hsq_base : Spec.map (CommRingCat.ofHom ψ_X) ≫ q =
      (f' ≫ h_open) ≫ I_sheaf.blowupToBase := by
    rw [Category.assoc, hh_toBase, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hcomm_ring)
  let g_pb : Spec (.of Q_Aa) ⟶ pullback q I_sheaf.blowupToBase :=
    pullback.lift (Spec.map (CommRingCat.ofHom ψ_X)) (f' ≫ h_open) hsq_base
  have hsupp_I : (I_sheaf.support : Set (Spec (.of A))) = PrimeSpectrum.zeroLocus (I_A : Set A) :=
    support_ofIdealTop_Spec I_A
  have hg_pb_mem : Set.range g_pb ⊆ Set.range W_open.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    change (pullback.fst q I_sheaf.blowupToBase ≫ q) (g_pb p) ∉
      (I_sheaf.support : Set (Spec (.of A)))
    have h1 : g_pb ≫ pullback.fst q I_sheaf.blowupToBase ≫ q =
        Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp (algebraMap A Aa))) := by
      rw [pullback.lift_fst_assoc]; dsimp only [q]; rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
    have hpt := congrArg (fun m : Spec (.of Q_Aa) ⟶ Spec (.of A) ↦ m p) h1
    rw [show (pullback.fst q I_sheaf.blowupToBase ≫ q) (g_pb p) =
      (g_pb ≫ pullback.fst q I_sheaf.blowupToBase ≫ q) p from rfl, hpt, hsupp_I]
    intro hle
    have ha_mem_p : a ∈ (Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk _).comp (algebraMap A Aa))) p).asIdeal := hle ha
    have ha_unit : IsUnit (((Ideal.Quotient.mk (K_A.map (algebraMap A Aa))).comp
        (algebraMap A Aa)) a) :=
      (IsLocalization.Away.algebraMap_isUnit (S := Aa) a).map
        (Ideal.Quotient.mk (K_A.map (algebraMap A Aa)))
    exact p.2.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal ha_mem_p ha_unit)
  let g_W : Spec (.of Q_Aa) ⟶ W_open.toScheme :=
    IsOpenImmersion.lift W_open.ι g_pb hg_pb_mem
  have hg_W_fac : g_W ≫ W_open.ι = g_pb := IsOpenImmersion.lift_fac W_open.ι g_pb hg_pb_mem
  have hcomm_pb : f' ≫ h_open = g_W ≫ f_open := by
    change f' ≫ h_open = g_W ≫ W_open.ι ≫ pullback.snd q I_sheaf.blowupToBase
    rw [← Category.assoc g_W, hg_W_fac, pullback.lift_snd]
  have hPB : IsPullback f' g_W h_open f_open := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk f' g_W hcomm_pb)
      fun s ↦ ?_)
    have hcond : s.fst ≫ h_open = s.snd ≫ f_open := s.condition
    have htoB : s.fst ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) =
        (s.snd ≫ W_open.ι ≫ pullback.fst q I_sheaf.blowupToBase) ≫ q := by
      rw [← hh_toBase, ← Category.assoc, hcond, Category.assoc]
      dsimp only [f_open]; rw [Category.assoc, ← pullback.condition]
      simp only [Category.assoc]
    let rB : B →+* Γ(s.pt, ⊤) := s.fst.appTop.hom.comp (Scheme.ΓSpecIso (.of B)).inv.hom
    let rK : (A ⧸ K_A) →+* Γ(s.pt, ⊤) :=
      (s.snd ≫ W_open.ι ≫ pullback.fst q I_sheaf.blowupToBase).appTop.hom.comp
        (Scheme.ΓSpecIso (.of (A ⧸ K_A))).inv.hom
    have hagree : rB.comp (algebraMap A B) = rK.comp (Ideal.Quotient.mk K_A) := by
      have h1 := congrArg (fun m : s.pt ⟶ Spec (.of A) ↦
        (Scheme.ΓSpecIso (.of A)).inv ≫ m.appTop) htoB
      ext r
      have h2 := congrArg (fun m : CommRingCat.of A ⟶ Γ(s.pt, ⊤) ↦ m r) h1
      dsimp only [Scheme.Hom.comp_appTop, q] at h2
      rw [← Category.assoc ((Scheme.ΓSpecIso (.of A)).inv), ← Scheme.ΓSpecIso_inv_naturality,
        ← Category.assoc ((Scheme.ΓSpecIso (.of A)).inv), ← Scheme.ΓSpecIso_inv_naturality] at h2
      exact h2
    have ha_unit_s : IsUnit (rB (algebraMap A B a)) := by
      refine isUnit_global_a_of_misses_support I_A ha s.fst fun z ↦ ?_
      have hzW : (pullback.fst q I_sheaf.blowupToBase ≫ q) (W_open.ι (s.snd z)) ∉
          (I_sheaf.support : Set (Spec (.of A))) := (s.snd z).2
      have hpt_z : (pullback.fst q I_sheaf.blowupToBase ≫ q) (W_open.ι (s.snd z)) =
          (s.fst ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) z := by
        have := congrArg (fun m : s.pt ⟶ Spec (.of A) ↦ m z) htoB.symm
        simpa [Category.assoc] using this
      exact hpt_z ▸ hzW
    let rAa : Aa →+* Γ(s.pt, ⊤) :=
      IsLocalization.Away.lift (g := rB.comp (algebraMap A B)) (x := a)
        (show IsUnit ((rB.comp (algebraMap A B)) a) from ha_unit_s)
    have hrAa_A : ∀ r : A, rAa (algebraMap A Aa r) = rB (algebraMap A B r) := fun r ↦
      IsLocalization.lift_eq (M := Submonoid.powers a) _ r
    have hrAa_B : rAa.comp (algebraMap B Aa) = rB := by
      have _ := isLocalization_powers_algebraMap_affineBlowup I_A a
      ext b
      obtain ⟨k, y, -, hby⟩ := (Ideal.mem_affineBlowup_iff ha).mp b.2
      have hmul : rB (algebraMap A B a) ^ k * rAa (algebraMap B Aa b) =
          rB (algebraMap A B a) ^ k * rB b := by
        have h2 := congrArg rAa
          (hby : algebraMap A Aa a ^ k * algebraMap B Aa b = algebraMap A Aa y)
        rw [map_mul, map_pow, hrAa_A a, hrAa_A y] at h2
        change rB (algebraMap A B a) ^ k * rAa ↑b = _
        rw [h2, ← map_pow, ← map_mul]; congr 1; apply Subtype.ext; exact hby.symm
      exact (ha_unit_s.pow k).mul_left_cancel hmul
    have hrAa_ker : K_A.map (algebraMap A Aa) ≤ RingHom.ker rAa := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, hrAa_A r]
      have h2 := RingHom.congr_fun hagree r
      simp only [RingHom.comp_apply] at h2
      rw [h2, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
    let rQ : Q_Aa →+* Γ(s.pt, ⊤) := Ideal.Quotient.lift _ rAa hrAa_ker
    let l : s.pt ⟶ Spec (.of Q_Aa) :=
      ΓSpec.adjunction.homEquiv s.pt (op (.of Q_Aa)) (CommRingCat.ofHom rQ).op
    have hl_appTop : (Scheme.ΓSpecIso (.of Q_Aa)).inv ≫ l.appTop = CommRingCat.ofHom rQ :=
      ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom rQ)
    have hlf' : l ≫ f' = s.fst := by
      apply ext_to_Spec
      change (Scheme.ΓSpecIso (.of B)).inv ≫ (l ≫ f').appTop =
        (Scheme.ΓSpecIso (.of B)).inv ≫ s.fst.appTop
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc, hl_appTop]
      exact CommRingCat.hom_ext hrAa_B
    refine ⟨l, hlf', ?_, ?_⟩
    · dsimp only [PullbackCone.mk_snd]
      rw [← cancel_mono W_open.ι, Category.assoc, hg_W_fac]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst]
        apply ext_to_Spec
        change (Scheme.ΓSpecIso (.of (A ⧸ K_A))).inv ≫
            (l ≫ Spec.map (CommRingCat.ofHom ψ_X)).appTop =
          (Scheme.ΓSpecIso (.of (A ⧸ K_A))).inv ≫
            (s.snd ≫ W_open.ι ≫ pullback.fst q I_sheaf.blowupToBase).appTop
        rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
          Category.assoc, hl_appTop]
        apply CommRingCat.hom_ext; ext r
        change rQ (ψ_X (Ideal.Quotient.mk K_A r)) = rK (Ideal.Quotient.mk K_A r)
        have h3 := RingHom.congr_fun hagree r
        simp only [RingHom.comp_apply] at h3
        rw [← h3]; exact hrAa_A r
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hlf', hcond]
        dsimp only [f_open]; rw [Category.assoc]
    · intro m hm1 _
      apply ext_to_Spec
      change (Scheme.ΓSpecIso (.of Q_Aa)).inv ≫ m.appTop =
        (Scheme.ΓSpecIso (.of Q_Aa)).inv ≫ l.appTop
      rw [hl_appTop]
      let rM : Q_Aa →+* Γ(s.pt, ⊤) := m.appTop.hom.comp (Scheme.ΓSpecIso (.of Q_Aa)).inv.hom
      have hmB : rM.comp φ_B = rQ.comp φ_B := by
        have h1 := congrArg (fun k : s.pt ⟶ Spec (.of B) ↦
          (Scheme.ΓSpecIso (.of B)).inv ≫ k.appTop) (hm1.trans hlf'.symm)
        ext b
        have h2 := congrArg (fun k : CommRingCat.of B ⟶ Γ(s.pt, ⊤) ↦ k b) h1
        dsimp only [PullbackCone.mk_fst, Scheme.Hom.comp_appTop, f'] at h2
        rw [← Category.assoc ((Scheme.ΓSpecIso (.of B)).inv), ← Scheme.ΓSpecIso_inv_naturality,
          ← Category.assoc ((Scheme.ΓSpecIso (.of B)).inv), ← Scheme.ΓSpecIso_inv_naturality,
          Category.assoc (CommRingCat.ofHom φ_B), Category.assoc (CommRingCat.ofHom φ_B),
          hl_appTop] at h2
        exact h2
      apply CommRingCat.hom_ext
      change rM = rQ
      ext x
      have _ := isLocalization_powers_algebraMap_affineBlowup I_A a
      obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (.powers (algebraMap A B a)) x
      have hx' : x * algebraMap B Aa (algebraMap A B a) ^ n = algebraMap B Aa b := by
        simpa only [map_pow] using hx
      have hmul_x : Ideal.Quotient.mk _ x * φ_B (algebraMap A B a) ^ n = φ_B b := by
        dsimp only [φ_B]; rw [RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul, hx']
      have hu_m : IsUnit (rM (φ_B (algebraMap A B a)) ^ n) := by
        have hu1 : IsUnit (φ_B (algebraMap A B a)) := by
          dsimp only [φ_B]; rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A B Aa]
          exact (IsLocalization.Away.algebraMap_isUnit (S := Aa) a).map _
        exact (hu1.map rM).pow n
      apply hu_m.mul_right_cancel
      have hleft : rM (Ideal.Quotient.mk _ x) * rM (φ_B (algebraMap A B a)) ^ n = rM (φ_B b) := by
        rw [← map_pow, ← map_mul, hmul_x]
      have hright : rQ (Ideal.Quotient.mk _ x) * rM (φ_B (algebraMap A B a)) ^ n = rQ (φ_B b) := by
        have hpow := RingHom.congr_fun hmB (algebraMap A B a)
        simp only [RingHom.comp_apply] at hpow
        rw [hpow, ← map_pow, ← map_mul, hmul_x]
      simp only [RingHom.comp_apply]
      rw [hleft, hright]; exact RingHom.congr_fun hmB b
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion h_open hPB).symm

/-- Flat base change of strict-transform kernels: along any flat morphism `g : Y ⟶ W` and closed
immersion `ι : X ⟶ W`, the pullback of `(I.blowupMap ι).ker` along `I.blowupMap g` equals
`((I.comap g).blowupMap (pullback.fst g ι)).ker`. -/
private theorem comap_ker_blowupMap_of_flat {W X Y : Scheme.{u}} (I : W.IdealSheafData)
    (ι : X ⟶ W) [IsClosedImmersion ι] (g : Y ⟶ W) [Flat g] :
    (I.blowupMap ι).ker.comap (I.blowupMap g) =
      ((I.comap g).blowupMap (pullback.fst g ι)).ker := by
  let I_A := I.comap g
  let ι_A := pullback.fst g ι
  let g_X := pullback.snd g ι
  have _ : Flat g_X := inferInstance
  have hcomap_eq : I_A.comap ι_A = (I.comap ι).comap g_X := by
    dsimp only [I_A, ι_A, g_X]
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, pullback.condition]
  let e_bl : (I_A.comap ι_A).blowup ≅ ((I.comap ι).comap g_X).blowup :=
    eqToIso (congrArg Scheme.IdealSheafData.blowup hcomap_eq)
  have he_bl_base : e_bl.hom ≫ ((I.comap ι).comap g_X).blowupToBase =
      (I_A.comap ι_A).blowupToBase := eqToIso_blowup_hom_blowupToBase hcomap_eq
  have h1 := (I.comap ι).isPullback_blowupMap_of_flat g_X
  have h1' : IsPullback (I_A.comap ι_A).blowupToBase (e_bl.hom ≫ (I.comap ι).blowupMap g_X)
      g_X (I.comap ι).blowupToBase :=
    h1.of_iso e_bl.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [← he_bl_base]) (by simp) (by simp) (by simp)
  have houter := h1'.paste_horiz (IsPullback.of_hasPullback g ι)
  have hbot := I.isPullback_blowupMap_of_flat g
  have hcomm : I_A.blowupMap ι_A ≫ I.blowupMap g =
      (e_bl.hom ≫ (I.comap ι).blowupMap g_X) ≫ I.blowupMap ι := by
    have hbase : (I_A.blowupMap ι_A ≫ I.blowupMap g) ≫ I.blowupToBase =
        (I_A.comap ι_A).blowupToBase ≫ ι_A ≫ g := by
      rw [Category.assoc, I.blowupMap_blowupToBase, ← Category.assoc,
        I_A.blowupMap_blowupToBase, Category.assoc]
    refine I.blowup_hom_ext ?_ ?_
    · calc (I_A.blowupMap ι_A ≫ I.blowupMap g) ≫ I.blowupToBase
          = (I_A.comap ι_A).blowupToBase ≫ ι_A ≫ g := hbase
        _ = (I_A.comap ι_A).blowupToBase ≫ g_X ≫ ι := by rw [pullback.condition]
        _ = (e_bl.hom ≫ ((I.comap ι).comap g_X).blowupToBase) ≫ g_X ≫ ι := by rw [he_bl_base]
        _ = e_bl.hom ≫ (((I.comap ι).comap g_X).blowupToBase ≫ g_X) ≫ ι := by
              simp only [Category.assoc]
        _ = e_bl.hom ≫ ((I.comap ι).blowupMap g_X ≫ (I.comap ι).blowupToBase) ≫ ι := by
              rw [(I.comap ι).blowupMap_blowupToBase]
        _ = ((e_bl.hom ≫ (I.comap ι).blowupMap g_X) ≫ I.blowupMap ι) ≫ I.blowupToBase := by
              simp only [Category.assoc, I.blowupMap_blowupToBase]
    · rw [hbase, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
      exact (I_A.comap ι_A).isEffectiveCartier_comap_blowupToBase
  have houter' : IsPullback (I_A.blowupMap ι_A ≫ I_A.blowupToBase)
      (e_bl.hom ≫ (I.comap ι).blowupMap g_X) g (I.blowupMap ι ≫ I.blowupToBase) := by
    simpa only [I_A.blowupMap_blowupToBase, I.blowupMap_blowupToBase] using houter
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (I.blowupMap ι)
    (IsPullback.of_right houter' hcomm hbot)).symm

/-- Two closed immersions into `Y` with the same kernel ideal sheaf induce the same strict
transform kernel in `I.blowup`. -/
private theorem ker_blowupMap_eq_of_ker_eq {Y Z₁ Z₂ : Scheme.{u}} (I_A : Y.IdealSheafData)
    (ι₁ : Z₁ ⟶ Y) [IsClosedImmersion ι₁] (ι₂ : Z₂ ⟶ Y) [IsClosedImmersion ι₂]
    (hker : ι₂.ker = ι₁.ker) :
    (I_A.blowupMap ι₁).ker = (I_A.blowupMap ι₂).ker := by
  have _ : IsIso (IsClosedImmersion.lift ι₂ ι₁ hker.le) :=
    IsClosedImmersion.isIso_lift ι₂ ι₁ hker
  let e : Z₁ ≅ Z₂ := asIso (IsClosedImmersion.lift ι₂ ι₁ hker.le)
  have he : e.hom ≫ ι₂ = ι₁ := IsClosedImmersion.lift_fac ι₂ ι₁ hker.le
  have hcomap_fwd : (I_A.comap ι₂).comap e.hom = I_A.comap ι₁ := by
    rw [← Scheme.IdealSheafData.comap_comp, he]
  have hcomap_bwd : (I_A.comap ι₁).comap e.inv = I_A.comap ι₂ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← he, Iso.inv_hom_id_assoc]
  let e_fwd : (I_A.comap ι₁).blowup ⟶ (I_A.comap ι₂).blowup :=
    (eqToIso (congrArg Scheme.IdealSheafData.blowup hcomap_fwd.symm)).hom ≫
      (I_A.comap ι₂).blowupMap e.hom
  let e_bwd : (I_A.comap ι₂).blowup ⟶ (I_A.comap ι₁).blowup :=
    (eqToIso (congrArg Scheme.IdealSheafData.blowup hcomap_bwd.symm)).hom ≫
      (I_A.comap ι₁).blowupMap e.inv
  have hfwd_base : e_fwd ≫ (I_A.comap ι₂).blowupToBase =
      (I_A.comap ι₁).blowupToBase ≫ e.hom := by
    dsimp only [e_fwd]
    rw [Category.assoc, (I_A.comap ι₂).blowupMap_blowupToBase,
      ← Category.assoc, eqToIso_blowup_hom_blowupToBase hcomap_fwd.symm]
  have hbwd_base : e_bwd ≫ (I_A.comap ι₁).blowupToBase =
      (I_A.comap ι₂).blowupToBase ≫ e.inv := by
    dsimp only [e_bwd]
    rw [Category.assoc, (I_A.comap ι₁).blowupMap_blowupToBase,
      ← Category.assoc, eqToIso_blowup_hom_blowupToBase hcomap_bwd.symm]
  have _ : IsIso e_fwd := by
    refine ⟨e_bwd, ?_, ?_⟩
    · have h1 : (e_fwd ≫ e_bwd) ≫ (I_A.comap ι₁).blowupToBase =
          (I_A.comap ι₁).blowupToBase := by
        rw [Category.assoc, hbwd_base, ← Category.assoc, hfwd_base,
          Category.assoc, e.hom_inv_id, Category.comp_id]
      exact (I_A.comap ι₁).blowup_hom_ext (by rw [h1, Category.id_comp])
        (by rw [h1]; exact (I_A.comap ι₁).isEffectiveCartier_comap_blowupToBase)
    · have h1 : (e_bwd ≫ e_fwd) ≫ (I_A.comap ι₂).blowupToBase =
          (I_A.comap ι₂).blowupToBase := by
        rw [Category.assoc, hfwd_base, ← Category.assoc, hbwd_base,
          Category.assoc, e.inv_hom_id, Category.comp_id]
      exact (I_A.comap ι₂).blowup_hom_ext (by rw [h1, Category.id_comp])
        (by rw [h1]; exact (I_A.comap ι₂).isEffectiveCartier_comap_blowupToBase)
  have he_map : e_fwd ≫ I_A.blowupMap ι₂ = I_A.blowupMap ι₁ := by
    have h1 : (e_fwd ≫ I_A.blowupMap ι₂) ≫ I_A.blowupToBase =
        (I_A.comap ι₁).blowupToBase ≫ ι₁ := by
      rw [Category.assoc, I_A.blowupMap_blowupToBase, ← Category.assoc, hfwd_base,
        Category.assoc, he]
    refine I_A.blowup_hom_ext (by rw [h1, I_A.blowupMap_blowupToBase]) ?_
    rw [h1, Scheme.IdealSheafData.comap_comp]
    exact (I_A.comap ι₁).isEffectiveCartier_comap_blowupToBase
  rw [← he_map, Scheme.Hom.ker_comp_of_isIso]

/-- Abstract flat-base-change strict-transform kernel on an affine blowup chart of `Spec (.of A)`.
Abstracting `A : Type u` avoids unfolding `W.presheaf.stalk w` during elaboration. -/
private theorem comap_ker_blowupMap_of_flat_Spec {W X : Scheme.{u}}
    (ι : X ⟶ W) [IsClosedImmersion ι] (I : W.IdealSheafData)
    {A : Type u} [CommRing A] (hNoethA : IsNoetherianRing A) (g : Spec (.of A) ⟶ W)
    (hFlat : Flat g) (I_A K_A : Ideal A) {a : A} (ha : a ∈ I_A)
    (hI : I.comap g = Scheme.IdealSheafData.ofIdealTop (I_A.map (Scheme.ΓSpecIso (.of A)).inv.hom))
    (hK : ι.ker.comap g =
      Scheme.IdealSheafData.ofIdealTop (K_A.map (Scheme.ΓSpecIso (.of A)).inv.hom))
    (chart : Proj (grade I_A) ⟶ I.blowup)
    (hchart : chart ≫ I.blowupToBase = Proj.toSpecCoeff (grade I_A) ≫ g) :
    let B := I_A.affineBlowup a (Localization.Away a)
    (I.blowupMap ι).ker.comap (affineBlowupι (Localization.Away a) ha ≫ chart) =
      Scheme.IdealSheafData.ofIdealTop
        (((K_A.map (algebraMap A (Localization.Away a))).comap
          (algebraMap B (Localization.Away a))).map (Scheme.ΓSpecIso (.of B)).inv.hom) := by
  intro B
  let _ := hNoethA
  let _ := hFlat
  let I_g : (Spec (.of A)).IdealSheafData := I.comap g
  let ι_A : pullback g ι ⟶ Spec (.of A) := pullback.fst g ι
  have _ : IsClosedImmersion ι_A := inferInstance
  have hker_ιA : ι_A.ker = Scheme.IdealSheafData.ofIdealTop
      (K_A.map (Scheme.ΓSpecIso (.of A)).inv.hom) := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback ι (IsPullback.of_hasPullback g ι), hK]
  have hker_g : (I.blowupMap ι).ker.comap (I.blowupMap g) = (I_g.blowupMap ι_A).ker :=
    comap_ker_blowupMap_of_flat I ι g
  let qA : Spec (.of (A ⧸ K_A)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K_A))
  have _ : IsClosedImmersion qA :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hker_qA : qA.ker = ι_A.ker := by
    dsimp only [qA]
    rw [hker_ιA, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
  have hker_eq_qA : (I_g.blowupMap ι_A).ker = (I_g.blowupMap qA).ker :=
    ker_blowupMap_eq_of_ker_eq I_g ι_A qA hker_qA
  let I_sheaf := Scheme.IdealSheafData.ofIdealTop (I_A.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let e_lift : Proj (grade I_A) ⟶ I_sheaf.blowup :=
    I_sheaf.blowupLift (Proj.toSpecCoeff (grade I_A))
      (by rw [toSpecCoeff_reesAlgebra]; exact isEffectiveCartier_comap_toSpecZero_reesAlgebra I_A)
  let e_I : I_sheaf.blowup ≅ I_g.blowup :=
    eqToIso (congrArg Scheme.IdealSheafData.blowup hI.symm)
  have hchart_eq : chart = (e_lift ≫ e_I.hom) ≫ I.blowupMap g := by
    have hbase : ((e_lift ≫ e_I.hom) ≫ I.blowupMap g) ≫ I.blowupToBase =
        Proj.toSpecCoeff (grade I_A) ≫ g := by
      rw [Category.assoc, I.blowupMap_blowupToBase, ← Category.assoc, Category.assoc e_lift,
        eqToIso_blowup_hom_blowupToBase hI.symm, I_sheaf.blowupLift_blowupToBase]
    refine I.blowup_hom_ext (by rw [hchart, hbase]) ?_
    rw [hchart, Scheme.IdealSheafData.comap_comp]
    change (I_g.comap (Proj.toSpecCoeff (grade I_A))).IsEffectiveCartier
    dsimp only [I_g]
    rw [hI, toSpecCoeff_reesAlgebra]
    exact isEffectiveCartier_comap_toSpecZero_reesAlgebra I_A
  have hker_I : (I_g.blowupMap qA).ker.comap e_I.hom = (I_sheaf.blowupMap qA).ker :=
    comap_ker_eqToIso_blowup hI.symm qA
  rw [hchart_eq, ← Category.assoc, Scheme.IdealSheafData.comap_comp, hker_g, hker_eq_qA,
    ← Category.assoc, Scheme.IdealSheafData.comap_comp, hker_I]
  exact comap_ker_blowupMap_Spec_affineBlowup I_A K_A ha

/-- Abstract helper computing the stalk ideal pullback along a morphism `Spec (.of B) ⟶ W`. -/
private theorem stalkIdeal_comap_map_stalkIso {W : Scheme.{u}} {B : Type u} [CommRing B]
    (M : W.IdealSheafData) (ψ : Spec (.of B) ⟶ W) (J : Ideal B)
    (hcomap : M.comap ψ =
      Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (.of B)).inv.hom))
    (q : PrimeSpectrum B) :
    (M.stalkIdeal (ψ q)).map ((Spec.stalkIso (.of B) q).hom.hom.comp (ψ.stalkMap q).hom) =
      J.map (algebraMap B (Localization.AtPrime q.asIdeal)) := by
  let q' : Spec (.of B) := q
  have hst := congrArg (fun N : (Spec (.of B)).IdealSheafData ↦
      (N.stalkIdeal q').map (Spec.stalkIso (.of B) q).hom.hom) hcomap
  rw [Scheme.IdealSheafData.stalkIdeal_comap, Ideal.map_map] at hst
  exact hst.trans (map_stalkIso_stalkIdeal_ofIdealTop (.of B) J q)

/-- **Global-to-local strict-transform stalk ideal**: under `blowupStalkChartAffineEquiv I w ha q`,
the stalk ideal `(I.blowupMap ι).ker.stalkIdeal w'` equals the localization at `q` of the
saturated ideal `((ι.ker.stalkIdeal w) · A_a) ∩ B`. -/
theorem stalkIdeal_strictTransform_affineBlowup_eq {W X : Scheme.{u}} [IsNoetherian W]
    (ι : X ⟶ W) [IsClosedImmersion ι] (I : W.IdealSheafData) (w : W)
    {a : W.presheaf.stalk w} (ha : a ∈ I.stalkIdeal w)
    (q : PrimeSpectrum ((I.stalkIdeal w).affineBlowup a (Localization.Away a))) :
    let A := W.presheaf.stalk w
    let B := (I.stalkIdeal w).affineBlowup a (Localization.Away a)
    let ψ := affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w
    ((I.blowupMap ι).ker.stalkIdeal (ψ q)).map (blowupStalkChartAffineEquiv I w ha q).toRingHom =
      (((ι.ker.stalkIdeal w).map (algebraMap A (Localization.Away a))).comap
        (algebraMap B (Localization.Away a))).map
          (algebraMap B (Localization.AtPrime q.asIdeal)) := by
  intro A B ψ
  have hcomap_ψ := comap_ker_blowupMap_of_flat_Spec (A := ↑A) ι I
    (inferInstance : IsNoetherianRing (W.presheaf.stalk w))
    (W.fromSpecStalk w) (flat_fromSpecStalk W w)
    (I.stalkIdeal w) (ι.ker.stalkIdeal w) ha
    (comap_fromSpecStalk_eq_ofIdealTop I w)
    (comap_fromSpecStalk_eq_ofIdealTop ι.ker w)
    (blowupStalkChart I w)
    (blowupStalkChart_comp_blowupToBase I w)
  rw [blowupStalkChartAffineEquiv_toRingHom]
  exact stalkIdeal_comap_map_stalkIso (I.blowupMap ι).ker ψ
    (((ι.ker.stalkIdeal w).map (algebraMap A (Localization.Away a))).comap
      (algebraMap B (Localization.Away a))) hcomap_ψ q

/-- Elementary prime-exceptional divisor lemma: in a Noetherian local domain `T`, if `J_T` is a
prime ideal containing `f_T ≠ 0`, `a_T ∉ J_T` is either a unit or prime, and every `h ∈ J_T`
satisfies `a_T ^ n * h ∈ (f_T)` for some `n : ℕ`, then `J_T` is principal and nonzero. -/
private theorem isPrincipal_and_ne_bot_of_unit_or_prime_exceptional {T : Type u} [CommRing T]
    [IsDomain T] [IsNoetherianRing T] [IsLocalRing T] {J_T : Ideal T} (hJT_prime : J_T.IsPrime)
    {a_T f_T : T} (hfT_mem : f_T ∈ J_T) (hfT_ne : f_T ≠ 0) (haT_nmem : a_T ∉ J_T)
    (hup : IsUnit a_T ∨ Prime a_T)
    (hdiv : ∀ h ∈ J_T, ∃ (n : ℕ) (c : T), a_T ^ n * h = f_T * c) :
    (∃ gT : T, J_T = Ideal.span {gT}) ∧ J_T ≠ ⊥ := by
  have hne_bot : J_T ≠ ⊥ := fun h0 ↦ hfT_ne (by simpa [h0] using hfT_mem)
  refine ⟨?_, hne_bot⟩
  rcases hup with hu | hp
  · refine ⟨f_T, le_antisymm ?_ (Ideal.span_singleton_le_iff_mem J_T |>.mpr hfT_mem)⟩
    intro h hh
    obtain ⟨n, c, hmul⟩ := hdiv h hh
    obtain ⟨u, hu_eq⟩ := hu.pow n
    rw [Ideal.mem_span_singleton]
    refine ⟨↑u⁻¹ * c, ?_⟩
    calc h = ↑u⁻¹ * (↑u * h) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * (f_T * c) := by rw [hu_eq, hmul]
      _ = f_T * (↑u⁻¹ * c) := by ring
  · have hne_top : Ideal.span {a_T} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]; exact hp.not_isUnit
    have hinf : (⨅ n : ℕ, Ideal.span {a_T} ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {a_T}) hne_top
    have hex_ndvd : ∃ n : ℕ, ¬ a_T ^ n ∣ f_T := by
      by_contra hall; push Not at hall
      have hmem_inf : f_T ∈ ⨅ n : ℕ, Ideal.span {a_T} ^ n := by
        rw [Ideal.mem_iInf]
        intro n; rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact hall n
      rw [hinf] at hmem_inf
      exact hfT_ne hmem_inf
    classical
    let n₀ : ℕ := Nat.find hex_ndvd
    have hn₀_pos : 0 < n₀ := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
      · exfalso
        exact Nat.find_spec hex_ndvd
          (by change a_T ^ n₀ ∣ f_T; rw [h0, pow_zero]; exact one_dvd f_T)
      · exact hpos
    let m : ℕ := n₀ - 1
    have hm_dvd : a_T ^ m ∣ f_T := by
      by_contra hndvd
      exact Nat.find_min hex_ndvd (show m < n₀ by omega) hndvd
    have hm1_ndvd : ¬ a_T ^ (m + 1) ∣ f_T := by
      rw [show m + 1 = n₀ by omega]; exact Nat.find_spec hex_ndvd
    obtain ⟨gT, hgT_eq⟩ := hm_dvd
    have ha_ndvd_gT : ¬ a_T ∣ gT := fun ⟨d, hd⟩ ↦
      hm1_ndvd ⟨d, by rw [hgT_eq, hd, pow_succ]; ring⟩
    have hgT_mem : gT ∈ J_T := by
      have hf' : a_T ^ m * gT ∈ J_T := hgT_eq ▸ hfT_mem
      rcases hJT_prime.mem_or_mem hf' with ham | hg
      · exact absurd (hJT_prime.mem_of_pow_mem m ham) haT_nmem
      · exact hg
    refine ⟨gT, le_antisymm ?_ (Ideal.span_singleton_le_iff_mem J_T |>.mpr hgT_mem)⟩
    intro h hh
    obtain ⟨n, c, hmul⟩ := hdiv h hh
    have hpow_dvd : ∀ k : ℕ, ∀ d : T, a_T ^ k ∣ d * gT → a_T ^ k ∣ d := by
      intro k
      induction k with
      | zero => intro d _; rw [pow_zero]; exact one_dvd d
      | succ k ih =>
        intro d hkd
        have ha_dvd_dg : a_T ∣ d * gT := dvd_trans (dvd_pow_self a_T (Nat.succ_ne_zero k)) hkd
        have ha_dvd_d : a_T ∣ d := (hp.dvd_or_dvd ha_dvd_dg).resolve_right ha_ndvd_gT
        obtain ⟨d', rfl⟩ := ha_dvd_d
        have hk_dvd : a_T ^ k ∣ d' * gT := by
          obtain ⟨q, hq⟩ := hkd
          refine ⟨q, mul_left_cancel₀ hp.ne_zero ?_⟩
          calc a_T * (d' * gT) = a_T * d' * gT := by ring
            _ = a_T ^ (k + 1) * q := hq
            _ = a_T * (a_T ^ k * q) := by rw [pow_succ]; ring
        obtain ⟨r, rfl⟩ := ih d' hk_dvd
        exact ⟨r, by rw [pow_succ]; ring⟩
    have hdvd_cm : a_T ^ n ∣ a_T ^ m * c :=
      hpow_dvd n (a_T ^ m * c) ⟨h, by
        calc a_T ^ m * c * gT = a_T ^ m * gT * c := by ring
          _ = f_T * c := by rw [← hgT_eq]
          _ = a_T ^ n * h := hmul.symm⟩
    obtain ⟨q, hq⟩ := hdvd_cm
    rw [Ideal.mem_span_singleton]
    refine ⟨q, mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) ?_⟩
    calc a_T ^ n * h = f_T * c := hmul
      _ = (a_T ^ m * c) * gT := by rw [hgT_eq]; ring
      _ = a_T ^ n * (gT * q) := by rw [hq]; ring

/-- Pure commutative-algebra lemma: in a regular local ring `A` with nonzero prime principal ideal
`(f)` and affine blowup chart `B = I₀.affineBlowup a` where `algebraMap A B a` is either a unit
or prime in `B`, at any prime `Q` of `B` whose localization `T = B_Q` is a Noetherian local domain
with `J_T = (((f) A_a) ∩ B) T` prime, `J_T` is principal and nonzero. -/
theorem isPrincipal_and_ne_bot_saturated_affineBlowup {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (I₀ : Ideal A) {f a : A} (hf0 : f ≠ 0)
    (hf_prime_id : (Ideal.span {f}).IsPrime)
    (ha_up : IsUnit (algebraMap A (I₀.affineBlowup a (Localization.Away a)) a) ∨
      Prime (algebraMap A (I₀.affineBlowup a (Localization.Away a)) a))
    (Q : Ideal (I₀.affineBlowup a (Localization.Away a))) [Q.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime Q)]
    (hJT_prime : ((((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
      (algebraMap (I₀.affineBlowup a (Localization.Away a)) (Localization.Away a))).map
        (algebraMap (I₀.affineBlowup a (Localization.Away a)) (Localization.AtPrime Q))).IsPrime) :
    let B := I₀.affineBlowup a (Localization.Away a)
    let T := Localization.AtPrime Q
    let J_T : Ideal T := (((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
      (algebraMap B (Localization.Away a))).map (algebraMap B T)
    (∃ gT : T, J_T = Ideal.span {gT}) ∧ J_T ≠ ⊥ := by
  intro B T J_T
  have hJT_ne_top : J_T ≠ ⊤ := hJT_prime.ne_top
  have ha0 : a ≠ 0 := by
    intro ha0
    have hunit : IsUnit (algebraMap A (Localization.Away a) 0) :=
      ha0 ▸ IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    rw [map_zero, isUnit_zero_iff] at hunit
    have _ : Subsingleton (Localization.Away a) := subsingleton_of_zero_eq_one hunit
    have htop : (Ideal.span {f}).map (algebraMap A (Localization.Away a)) = ⊤ :=
      Subsingleton.elim _ _
    exact hJT_ne_top (by dsimp only [J_T]; rw [htop, Ideal.comap_top, Ideal.map_top])
  have ha_nmem : a ∉ Ideal.span {f} := by
    intro ha_f
    have hunit : IsUnit (algebraMap A (Localization.Away a) a) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    have htop : (Ideal.span {f}).map (algebraMap A (Localization.Away a)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha_f) hunit
    exact hJT_ne_top (by dsimp only [J_T]; rw [htop, Ideal.comap_top, Ideal.map_top])
  have hnzA : Submonoid.powers a ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n ha0)
  have _ : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) hnzA
  have _ : IsDomain B := inferInstance
  let f_T : T := algebraMap B T (algebraMap A B f)
  let a_T : T := algebraMap B T (algebraMap A B a)
  have hfT_mem : f_T ∈ J_T := by
    refine Ideal.mem_map_of_mem _ ?_
    rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply A B (Localization.Away a)]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self f)
  have hfT_ne : f_T ≠ 0 := by
    intro h0
    have hfB0 : algebraMap A B f = 0 :=
      IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)
    have hfA0 : algebraMap A (Localization.Away a) f = 0 := by
      rw [IsScalarTower.algebraMap_apply A B (Localization.Away a), hfB0, map_zero]
    exact hf0 (IsLocalization.injective (Localization.Away a) hnzA (hfA0.trans (map_zero _).symm))
  have haT_nmem : a_T ∉ J_T := by
    intro haT
    have hB_under : ((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
        (algebraMap B (Localization.Away a)) ≤ Q := by
      intro b hb
      by_contra hbq
      have hu : IsUnit (algebraMap B T b) :=
        IsLocalization.map_units T ⟨b, show b ∈ Q.primeCompl from hbq⟩
      exact hJT_ne_top (Ideal.eq_top_of_isUnit_mem J_T (Ideal.mem_map_of_mem _ hb) hu)
    have hdisjA : Disjoint (Submonoid.powers a : Set A) (Ideal.span {f} : Set A) := by
      rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ hm
      exact ha_nmem (hf_prime_id.mem_of_pow_mem n hm)
    have hP_loc : ((Ideal.span {f}).map (algebraMap A (Localization.Away a))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (.powers a) _ _ hf_prime_id hdisjA
    have hJB_prime : (((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
        (algebraMap B (Localization.Away a))).IsPrime := hP_loc.comap _
    have hdisjB : Disjoint (Q.primeCompl : Set B)
        ((((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
          (algebraMap B (Localization.Away a))) : Set B) :=
      Set.disjoint_left.mpr fun b hb hbJ ↦ hb (hB_under hbJ)
    have hunderB := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl T hJB_prime hdisjB
    have haB_in : algebraMap A B a ∈
        ((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
          (algebraMap B (Localization.Away a)) := by
      rw [← hunderB, Ideal.mem_comap]; exact haT
    have hunit : IsUnit (algebraMap A (Localization.Away a) a) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply A B (Localization.Away a)] at haB_in
    exact hP_loc.ne_top (Ideal.eq_top_of_isUnit_mem _ haB_in hunit)
  have haT_up : IsUnit a_T ∨ Prime a_T := by
    rcases ha_up with hu | hp
    · exact Or.inl (hu.map (algebraMap B T))
    · by_cases haQ : algebraMap A B a ∈ Q
      · refine Or.inr ?_
        have hsp_prime : (Ideal.span {algebraMap A B a}).IsPrime :=
          (Ideal.span_singleton_prime hp.ne_zero).mpr hp
        have hdisj : Disjoint (Q.primeCompl : Set B) (Ideal.span {algebraMap A B a} : Set B) :=
          Set.disjoint_left.mpr fun b hb hmem ↦
            hb ((Ideal.span_singleton_le_iff_mem Q).mpr haQ hmem)
        have hmap_prime : (Ideal.span {a_T}).IsPrime := by
          have h1 := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl T _ hsp_prime hdisj
          rwa [Ideal.map_span, Set.image_singleton] at h1
        have haT_ne : a_T ≠ 0 := fun h0 ↦
          hp.ne_zero (IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors
            (h0.trans (map_zero _).symm))
        exact (Ideal.span_singleton_prime haT_ne).mp hmap_prime
      · exact Or.inl (IsLocalization.map_units T
          ⟨algebraMap A B a, show algebraMap A B a ∈ Q.primeCompl from haQ⟩)
  have hdiv : ∀ h ∈ J_T, ∃ (n : ℕ) (c : T), a_T ^ n * h = f_T * c := by
    intro h hh
    obtain ⟨⟨⟨b, hb⟩, s⟩, hs⟩ :=
      (IsLocalization.mem_map_algebraMap_iff Q.primeCompl T).mp hh
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hb
    obtain ⟨c_loc, hc_loc⟩ := hb
    have _ := isLocalization_powers_algebraMap_affineBlowup I₀ a
    obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hc⟩ :=
      IsLocalization.surj (Submonoid.powers (algebraMap A B a)) c_loc
    have hmul : algebraMap A B a ^ n * b = algebraMap A B f * c := Subtype.val_injective <| by
      change algebraMap B (Localization.Away a) (algebraMap A B a ^ n * b) =
        algebraMap B (Localization.Away a) (algebraMap A B f * c)
      rw [map_mul, map_mul, hc_loc, ← IsScalarTower.algebraMap_apply A B (Localization.Away a)]
      calc algebraMap B (Localization.Away a) (algebraMap A B a ^ n) *
            (algebraMap A (Localization.Away a) f * c_loc)
          = algebraMap A (Localization.Away a) f *
              (c_loc * algebraMap B (Localization.Away a) (algebraMap A B a ^ n)) := by ring
        _ = algebraMap A (Localization.Away a) f *
              algebraMap B (Localization.Away a) c := by rw [hc]
    have hmulT := congrArg (algebraMap B T) hmul
    simp only [map_mul, map_pow] at hmulT
    obtain ⟨u, hu_eq⟩ := IsLocalization.map_units T s
    refine ⟨n, ↑u⁻¹ * algebraMap B T c, ?_⟩
    have hs' : h * algebraMap B T s = algebraMap B T b := hs
    have hhs : h = ↑u⁻¹ * algebraMap B T b := by
      calc h = ↑u⁻¹ * (↑u * h) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑u⁻¹ * (h * algebraMap B T s) := by rw [hu_eq]; ring
        _ = ↑u⁻¹ * algebraMap B T b := by rw [hs']
    rw [hhs]
    calc a_T ^ n * (↑u⁻¹ * algebraMap B T b)
        = ↑u⁻¹ * (a_T ^ n * algebraMap B T b) := by ring
      _ = ↑u⁻¹ * (f_T * algebraMap B T c) := by rw [hmulT]
      _ = f_T * (↑u⁻¹ * algebraMap B T c) := by ring
  exact isPrincipal_and_ne_bot_of_unit_or_prime_exceptional hJT_prime hfT_mem hfT_ne haT_nmem
    haT_up hdiv

end AlgebraicGeometry
