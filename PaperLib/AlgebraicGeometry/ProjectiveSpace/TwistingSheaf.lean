/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ProjClosedChart
import PaperLib.AlgebraicGeometry.Moduli.ProjectiveCharts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Global Sections of $\mathcal{O}_{\mathbb{P}^r_A}(1)$ and Closed Subscheme Covers

Over an arbitrary commutative ring $A$, this module establishes general projective-space and
closed-subscheme global-section properties:

1. **Pullback of global sections along scheme isomorphisms**
   (`bijective_pullbackSectionsLE_of_iso`, `injective_pullbackSectionsLE_of_iso_comp`): pulling
   back global sections of any $\mathcal{O}_{Y'}$-module along a scheme isomorphism
   $\alpha : Y \cong Y'$ is bijective.
2. **Coordinate basis of $\Gamma(\mathbb{P}^r_A, \mathcal{O}(1))$**
   (`existsUnique_coords_projectiveSpaceTwistingOne`): for $r \ge 1$, every global section of
   $\mathcal{O}_{\mathbb{P}^r_A}(1)$ is a unique $A$-linear combination of the homogeneous
   coordinate sections $Z_0, \dots, Z_r$.
3. **Finite standard-chart covers and linear section vanishing**
   (`iSup_basicOpen_of_iso_projClosedImmersion`,
   `pullbackSectionsLE_linearComb_eq_zero_iff_of_cover`): transport of finite standard-chart
   covers $\bigsqcup_{a \in S} D_+(Z_a) = \top$ to $\mathrm{Proj}(A[Z]/J)$ and characterization
   of vanishing of a linear form $\sum_j c_j Z_j$ on $\mathrm{Proj}(A[Z]/J)$ via membership of
   its dehomogenizations in $J|_{Z_a = 1}$ for all $a \in S$.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial Module
open scoped _root_.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.BrillNoetherModuli
open PaperLib.AlgebraicGeometry.Moduli (injective_pullbackSectionsLE_of_iso)

universe u

private lemma pullbackId_hom_app_top_pullbackSectionsLE {Y : Scheme.{u}} (M : Y.Modules)
    (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackId Y).hom.app M).app ⊤
      (Scheme.Hom.pullbackSectionsLE (𝟙 Y) M ⊤ ⊤ (Scheme.Hom.preimage_top (𝟙 Y)).ge s) = s := by
  have hid' : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y)).unit.app M ≫
      (Scheme.Modules.pushforward (𝟙 Y)).map ((Scheme.Modules.pullbackId Y).hom.app M) =
      (Scheme.Modules.pushforwardId Y).inv.app M := by
    have hc := Scheme.Modules.conjugateEquiv_pullbackId_hom Y
    have hu := CategoryTheory.unit_conjugateEquiv (Adjunction.id (C := Y.Modules))
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y))
      (Scheme.Modules.pullbackId Y).hom M
    rw [hc] at hu
    exact hu.symm
  have happ := congrArg (fun φ : M ⟶ (Scheme.Modules.pushforward (𝟙 Y)).obj M => φ.app ⊤ s) hid'
  have h1 : (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y)).unit.app M ≫
      (Scheme.Modules.pushforward (𝟙 Y)).map
        ((Scheme.Modules.pullbackId Y).hom.app M)).app ⊤) s =
      ((Scheme.Modules.pullbackId Y).hom.app M).app ⊤
        (Scheme.Hom.pullbackSectionsLE (𝟙 Y) M ⊤ ⊤ (Scheme.Hom.preimage_top (𝟙 Y)).ge s) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app, ← Scheme.Hom.pullbackSections_apply,
      ← Scheme.Hom.pullbackSectionsLE_self]
    rfl
  exact h1.symm.trans happ

/-- Pulling back global sections of an `𝒪_{Y'}`-module along a scheme isomorphism `α : Y ≅ Y'`
is bijective. -/
lemma bijective_pullbackSectionsLE_of_iso {Y Y' : Scheme.{u}} (α : Y ≅ Y')
    (M : Y'.Modules) :
    Function.Bijective (α.hom.pullbackSectionsLE M ⊤ ⊤ α.hom.preimage_top.ge) := by
  refine ⟨injective_pullbackSectionsLE_of_iso α M, fun u => ?_⟩
  let N := (Scheme.Modules.pullback α.hom).obj M
  let φ : (Scheme.Modules.pullback α.inv).obj N ≅ M :=
    (Scheme.Modules.pullbackComp α.inv α.hom).app M ≪≫
      (Scheme.Modules.pullbackCongr α.inv_hom_id).app M ≪≫
      (Scheme.Modules.pullbackId Y').app M
  let s : Γ(M, ⊤) := φ.hom.app ⊤ (α.inv.pullbackSectionsLE N ⊤ ⊤ α.inv.preimage_top.ge u)
  refine ⟨s, ?_⟩
  apply injective_pullbackSectionsLE_of_iso α.symm N
  apply (ConcreteCategory.bijective_of_isIso (φ.hom.app ⊤)).1
  have h1 : φ.hom.app ⊤ (α.inv.pullbackSectionsLE N ⊤ ⊤ α.inv.preimage_top.ge
      (α.hom.pullbackSectionsLE M ⊤ ⊤ α.hom.preimage_top.ge s)) = s := by
    change ((Scheme.Modules.pullbackId Y').hom.app M).app ⊤
      (((Scheme.Modules.pullbackCongr α.inv_hom_id).hom.app M).app ⊤
        (((Scheme.Modules.pullbackComp α.inv α.hom).hom.app M).app ⊤
          (α.inv.pullbackSectionsLE N ⊤ ⊤ α.inv.preimage_top.ge
            (α.hom.pullbackSectionsLE M ⊤ ⊤ α.hom.preimage_top.ge s)))) = s
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom,
      Scheme.Hom.pullbackSectionsLE_congr (α.inv ≫ α.hom) M ⊤ ⊤ _ α.inv_hom_id]
    exact pullbackId_hom_app_top_pullbackSectionsLE M s
  exact h1

/-- If `e : X' ≅ X` intertwines `j : X' ⟶ Y` with `i : X ⟶ Y` (`e.hom ≫ i = j`) and
`i.pullbackSectionsLE` is injective on global sections of `M`, then `j.pullbackSectionsLE` is also
injective. -/
lemma injective_pullbackSectionsLE_of_iso_comp {Y X X' : Scheme.{u}}
    (e : X' ≅ X) (i : X ⟶ Y) (j : X' ⟶ Y) (he : e.hom ≫ i = j)
    (M : Y.Modules)
    (hi : Function.Injective (i.pullbackSectionsLE M ⊤ ⊤ le_rfl)) :
    Function.Injective (j.pullbackSectionsLE M ⊤ ⊤ le_rfl) := by
  intro s₁ s₂ hs
  apply hi
  apply injective_pullbackSectionsLE_of_iso e
  have h1 := i.pullbackSectionsLE_comp_hom M ⊤ e.hom ⊤ le_rfl le_rfl s₁
  have h2 := i.pullbackSectionsLE_comp_hom M ⊤ e.hom ⊤ le_rfl le_rfl s₂
  have hc1 := Scheme.Hom.pullbackSectionsLE_congr (e.hom ≫ i) M ⊤ ⊤ le_rfl he s₁
  have hc2 := Scheme.Hom.pullbackSectionsLE_congr (e.hom ≫ i) M ⊤ ⊤ le_rfl he s₂
  have hcomp_eq : (e.hom ≫ i).pullbackSectionsLE M ⊤ ⊤ le_rfl s₁ =
      (e.hom ≫ i).pullbackSectionsLE M ⊤ ⊤ le_rfl s₂ :=
    (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackCongr he).hom.app M).app ⊤)).1
      (hc1.trans (hs.trans hc2.symm))
  exact (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullbackComp e.hom i).hom.app M).app ⊤)).1
    (h1.trans (hcomp_eq.trans h2.symm))

private lemma pullbackSectionsLE_base_smul {A : Type u} [CommRing A]
    {X Y : Scheme.{u}} [X.Over (Spec (.of A))] [Scheme.Over Y (Spec (.of A))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of A))] (M : Y.Modules) (a : A) (s : Γ(M, ⊤)) :
    let _ : Module A Γ(M, ⊤) := Scheme.Modules.globalSectionsBaseModule A Y M
    let _ : Module A Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule A X _
    f.pullbackSectionsLE M ⊤ ⊤ le_rfl (a • s) =
      a • f.pullbackSectionsLE M ⊤ ⊤ le_rfl s := by
  intro _ _
  rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections,
    LinearMap.map_smulₛₗ]
  congr 1
  have h := Scheme.Modules.app_baseRingToStructurePresheaf A f ⊤ a
  rw [Scheme.baseRingToStructurePresheaf_app_top, Scheme.baseRingToStructurePresheaf_app] at h
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  change (f.appLE ⊤ ⊤ f.preimage_top.ge) (Scheme.Modules.baseRingToGlobalSections A Y a) = _
  rw [Scheme.Hom.appLE]
  change X.presheaf.map _ (f.app ⊤ (Scheme.Modules.baseRingToGlobalSections A Y a)) = _
  rw [h]
  change X.presheaf.map _ (X.presheaf.map _ (Scheme.Modules.baseRingToGlobalSections A X a)) = _
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rw [show (f ⁻¹ᵁ ⊤).leTop.op ≫ (homOfLE f.preimage_top.ge : (⊤ : X.Opens) ⟶ f ⁻¹ᵁ ⊤).op =
      𝟙 (op ⊤) from rfl, X.presheaf.map_id]
  rfl

private lemma pullbackSectionsLE_sum_smul_family {A : Type u} [CommRing A] {r : ℕ}
    {X Y : Scheme.{u}} [X.Over (Spec (.of A))] [Scheme.Over Y (Spec (.of A))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of A))]
    (Sf₀ : GeneratingSectionFamily A r Y) (c : Fin (r + 1) → A) :
    let _ : Module A Γ(Sf₀.lineBundle.obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule A Y Sf₀.lineBundle.obj
    let _ : Module A Γ((Sf₀.pullback f).lineBundle.obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule A X (Sf₀.pullback f).lineBundle.obj
    f.pullbackSectionsLE Sf₀.lineBundle.obj ⊤ ⊤ le_rfl
        (∑ j : Fin (r + 1), c j • Sf₀.sections j) =
      ∑ j : Fin (r + 1), c j • (Sf₀.pullback f).sections j := by
  intro _ _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (pullbackSectionsLE_base_smul f Sf₀.lineBundle.obj (c j) (Sf₀.sections j)).trans
    (congrArg (c j • ·) (GeneratingSectionFamily.pullback_sections_apply f Sf₀ j).symm)

/-- Over any commutative ring `A` with `r ≥ 1`, every global section of `𝒪_{ℙʳ_A}(1)` is a unique
`A`-linear combination of `projectiveSpaceCoordSection A r j` (`j : Fin (r + 1)`). -/
theorem existsUnique_coords_projectiveSpaceTwistingOne {A : Type u} [CommRing A]
    {r : ℕ} [NeZero r] (s : Γ((projectiveSpaceTwistingOne A r).obj, ⊤)) :
    ∃! c : Fin (r + 1) → A,
      let _ : Module A Γ((projectiveSpaceTwistingOne A r).obj, ⊤) :=
        Scheme.Modules.globalSectionsBaseModule A (projectiveSpace A r) _
      s = ∑ j : Fin (r + 1), c j • projectiveSpaceCoordSection A r j := by
  let _ : Module A Γ((projectiveSpaceTwistingOne A r).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule A (projectiveSpace A r) _
  let b := Pi.basisFun A (Fin (r + 1))
  let e_sym := projSymmetricAlgebraIsoProjectiveSpace b
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin (r + 1) → A)
  have _ : Nontrivial (Fin (r + 1)) :=
    ⟨⟨0, ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne r))⟩, Fin.ne_of_val_ne (by simp)⟩⟩
  let e1 : 𝒜 1 ≃ₗ[A] Γ(Proj.twistingSheaf 𝒜 1, ⊤) :=
    TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop 1 b
  let eι : (Fin (r + 1) → A) ≃ₗ[A] 𝒜 1 :=
    (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv A (Fin (r + 1) → A)).symm
  let eSymTop : (Fin (r + 1) → A) ≃ₗ[A] Γ((symTwistingOne A (Fin (r + 1) → A)).obj, ⊤) :=
    eι.trans e1
  let pb : Γ((symTwistingOne A (Fin (r + 1) → A)).obj, ⊤) →ₗ[A]
      Γ((projectiveSpaceTwistingOne A r).obj, ⊤) :=
    { toFun := fun t => e_sym.inv.pullbackSectionsLE (symTwistingOne A _).obj ⊤ ⊤ le_rfl t
      map_add' := fun t₁ t₂ => map_add _ t₁ t₂
      map_smul' := fun a t => by
        rw [RingHom.id_apply]
        exact pullbackSectionsLE_base_smul e_sym.inv (symTwistingOne A _).obj a t }
  have hpb_bij : Function.Bijective pb :=
    bijective_pullbackSectionsLE_of_iso e_sym.symm (symTwistingOne A _).obj
  let eAll : (Fin (r + 1) → A) ≃ₗ[A] Γ((projectiveSpaceTwistingOne A r).obj, ⊤) :=
    eSymTop.trans (LinearEquiv.ofBijective pb hpb_bij)
  have heAll_single : ∀ j : Fin (r + 1),
      eAll (Pi.single j 1) = projectiveSpaceCoordSection A r j := fun j => by
    rw [projectiveSpaceCoordSection_def, GeneratingLinearPair.pullback_linearMap_apply]
    change e_sym.inv.pullbackSectionsLE (symTwistingOne A _).obj ⊤ ⊤ le_rfl
      (e1 (eι (Pi.single j 1))) = _
    congr 1
    rw [TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop_apply]
    change Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ (eι (Pi.single j 1)) =
      symUniversalLinearMap A (Fin (r + 1) → A) (Pi.single j 1)
    rw [symUniversalLinearMap_apply]
    congr 1
    exact Subtype.ext (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply _ _ _)
  refine ⟨eAll.symm s, ?_, fun c hc => ?_⟩
  · dsimp only
    have hsum : eAll.symm s = ∑ j : Fin (r + 1), (eAll.symm s j) • Pi.single j (1 : A) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← eAll.apply_symm_apply s, hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, heAll_single]
  · dsimp only at hc
    apply eAll.injective
    rw [eAll.apply_symm_apply]
    have hsum : c = ∑ j : Fin (r + 1), c j • Pi.single j (1 : A) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine (Finset.sum_congr rfl fun j _ => by rw [map_smul, heAll_single]).trans hc.symm

/-- Dehomogenizing a linear combination `∑ j, c j * X j` on chart `a` evaluates under
`projectiveSpaceChartHom` to the `sectionRatio` of `∑ j, c j • s j` over `s a`. -/
private lemma sectionRatio_linearComb_eq_projectiveSpaceChartHom
    {A : Type u} [CommRing A] {r : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of A))]
    (L : InvertibleSheaf X) (s : Fin (r + 1) → Γ(L.obj, ⊤))
    (a : Fin (r + 1)) (c : Fin (r + 1) → A) :
    let _ : Module A Γ(L.obj, ⊤) := Scheme.Modules.globalSectionsBaseModule A X L.obj
    L.sectionRatio (s a) (∑ j : Fin (r + 1), c j • s j) le_rfl =
      InvertibleSheaf.projectiveSpaceChartHom A L s a
        (TauCeti.dehomogenize a (∑ j : Fin (r + 1), MvPolynomial.C (c j) * MvPolynomial.X j)) := by
  intro _
  have hsum_ratio : ∀ (S : Finset (Fin (r + 1))),
      L.sectionRatio (s a) (∑ j ∈ S, c j • s j) le_rfl =
        ∑ j ∈ S, (X.baseRingToStructurePresheaf A).app (op (L.obj.nonvanishingLocus (s a))) (c j) *
          L.sectionRatio (s a) (s j) le_rfl := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact (L.eq_sectionRatio_of_smul_eq (s a) 0 le_rfl (by simp)).symm
    | cons j S hj ih =>
      rw [Finset.sum_cons, Finset.sum_cons, L.sectionRatio_add, L.sectionRatio_base_smul, ih]
  rw [hsum_ratio, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    InvertibleSheaf.projectiveSpaceChartHom_C]
  congr 1
  rw [TauCeti.dehomogenize_X]
  by_cases hja : j = a
  · subst hja
    rw [Fin.insertNth_apply_same, map_one, L.sectionRatio_self]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hja
    rw [Fin.insertNth_apply_succAbove, InvertibleSheaf.projectiveSpaceChartHom_X]

/-- Transport of a finite standard-chart cover `⨆ a ∈ S, X_{s_a} = ⊤` along an isomorphism
`e : Proj (A[Z]/J) ≅ X` commuting with `i : X ⟶ ℙʳ_A` and `projClosedImmersion J`. -/
theorem iSup_basicOpen_of_iso_projClosedImmersion
    {A : Type u} [CommRing A] {r : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of A))]
    (i : X ⟶ projectiveSpace A r) [i.IsOver (Spec (.of A))]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    (e : Proj J.quotientGrading ≅ X) (he : e.hom ≫ i = projClosedImmersion J)
    (S : Finset (Fin (r + 1)))
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily A r).pullback i
      ⨆ a ∈ S, Sf.lineBundle.obj.nonvanishingLocus (Sf.sections a) = ⊤) :
    ⨆ a ∈ S, Proj.basicOpen J.quotientGrading
      (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X a)) = ⊤ := by
  let Sf := (projectiveSpaceUniversalFamily A r).pullback i
  have hpre_i : ∀ a : Fin (r + 1),
      i ⁻¹ᵁ projectiveSpaceBasicOpen A r a =
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections a) := fun a => by
    have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := A)
      Sf.sections Sf.isGeneratingSectionFamily a
    rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := A) (n := r) i] at h
  have hpre_J : ∀ a : Fin (r + 1),
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X a)) =
        e.hom ⁻¹ᵁ (Sf.lineBundle.obj.nonvanishingLocus (Sf.sections a)) := fun a => by
    rw [← hpre_i a, ← Scheme.Hom.comp_preimage, he, projClosedImmersion_preimage_basicOpen J a]
  simp_rw [hpre_J, ← Scheme.Hom.preimage_iSup]
  rw [hcov, Scheme.Hom.preimage_top]

private lemma presheaf_map_eqToHom_comp {X : Scheme.{u}} {U₁ U₂ U₃ : X.Opens}
    (h₁ : U₁ = U₂) (h₂ : U₂ = U₃) (x : Γ(X, U₁)) :
    X.presheaf.map (eqToHom h₂.symm).op (X.presheaf.map (eqToHom h₁.symm).op x) =
      X.presheaf.map (eqToHom (h₁.trans h₂).symm).op x := by
  subst h₁; subst h₂; simp

/-- On `Proj (A[Z]/J)` covered by a finite collection `S` of standard charts
`⨆ a ∈ S, D₊(Z_a) = ⊤`, pulling back `∑ j, c j • Z_j` vanishes iff its dehomogenizations on
every chart `a ∈ S` lie in `J|_{Z_a = 1}`. -/
theorem pullbackSectionsLE_linearComb_eq_zero_iff_of_cover
    {A : Type u} [CommRing A] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    (S : Finset (Fin (r + 1)))
    (hcov :
      ⨆ a ∈ S, Proj.basicOpen J.quotientGrading
        (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X a)) = ⊤)
    (c : Fin (r + 1) → A) :
    let _ : Module A Γ((projectiveSpaceTwistingOne A r).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule A (projectiveSpace A r) _
    (projClosedImmersion J).pullbackSectionsLE (projectiveSpaceTwistingOne A r).obj ⊤ ⊤ le_rfl
        (∑ j : Fin (r + 1), c j • projectiveSpaceCoordSection A r j) = 0 ↔
      ∀ a ∈ S,
        TauCeti.dehomogenize a (∑ j : Fin (r + 1), MvPolynomial.C (c j) * MvPolynomial.X j) ∈
          J.toIdeal.map (TauCeti.dehomogenize a) := by
  intro _
  let X : Scheme.{u} := Proj J.quotientGrading
  let i : X ⟶ projectiveSpace A r := projClosedImmersion J
  let Sf := (projectiveSpaceUniversalFamily A r).pullback i
  let L := Sf.lineBundle
  let _ : Module A Γ(L.obj, ⊤) := Scheme.Modules.globalSectionsBaseModule A X L.obj
  have hpre : ∀ a : Fin (r + 1),
      L.obj.nonvanishingLocus (Sf.sections a) =
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X a)) := by
    intro a
    have h1 := L.toProjectiveSpace_preimage_basicOpen (R := A)
      Sf.sections Sf.isGeneratingSectionFamily a
    rw [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := A) (n := r) i,
      projClosedImmersion_preimage_basicOpen J a] at h1
    exact h1.symm
  have hpb_eq := pullbackSectionsLE_sum_smul_family i (projectiveSpaceUniversalFamily A r) c
  let t : Γ(L.obj, ⊤) := ∑ j : Fin (r + 1), c j • Sf.sections j
  have hker_eq : ∀ a : Fin (r + 1),
      RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom A L Sf.sections a) =
        J.toIdeal.map (TauCeti.dehomogenize a) := fun a => by
    ext p
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    have hpre_i : i ⁻¹ᵁ projectiveSpaceBasicOpen A r a =
        L.obj.nonvanishingLocus (Sf.sections a) := by
      have h1 := L.toProjectiveSpace_preimage_basicOpen (R := A)
        Sf.sections Sf.isGeneratingSectionFamily a
      rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := A) (n := r) i] at h1
    have hchart := projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv_ring i a p
    have happ := projClosedImmersion_app_projSpaceChartRingEquiv J a p
    have hEq_res : X.presheaf.map (eqToHom (hpre a).symm).op
        (InvertibleSheaf.projectiveSpaceChartHom A L Sf.sections a p) =
      projChartRingEquiv J a (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize a)) p) :=
      (congrArg (X.presheaf.map (eqToHom (hpre a).symm).op) hchart).trans
        ((presheaf_map_eqToHom_comp hpre_i (hpre a) _).trans happ)
    constructor
    · intro hp0
      rw [hp0, map_zero] at hEq_res
      exact (projChartRingEquiv J a).injective (hEq_res.symm.trans (map_zero _).symm)
    · intro hp0
      rw [hp0, map_zero] at hEq_res
      have hinj := (ConcreteCategory.bijective_of_isIso
        (X.presheaf.map (eqToHom (hpre a).symm).op)).1
      exact hinj (hEq_res.trans (map_zero _).symm)
  have hres_iff : ∀ a : Fin (r + 1),
      L.obj.presheaf.map (L.obj.nonvanishingLocus (Sf.sections a)).leTop.op t = 0 ↔
        TauCeti.dehomogenize a (∑ j : Fin (r + 1), MvPolynomial.C (c j) * MvPolynomial.X j) ∈
          J.toIdeal.map (TauCeti.dehomogenize a) := fun a => by
    rw [← hker_eq a, RingHom.mem_ker, ← sectionRatio_linearComb_eq_projectiveSpaceChartHom L
      Sf.sections a c]
    constructor
    · intro ht0
      exact (L.eq_sectionRatio_of_smul_eq (Sf.sections a) t le_rfl
        (by rw [zero_smul, ht0])).symm
    · intro hr0
      rw [← L.sectionRatio_smul (Sf.sections a) t le_rfl, hr0, zero_smul]
  change i.pullbackSectionsLE (projectiveSpaceUniversalFamily A r).lineBundle.obj ⊤ ⊤ le_rfl
      (∑ j : Fin (r + 1), c j • (projectiveSpaceUniversalFamily A r).sections j) = 0 ↔ _
  rw [hpb_eq]
  change t = 0 ↔ _
  constructor
  · intro ht0 a _
    rw [← hres_iff a, ht0, map_zero]
  · intro ha
    refine TopCat.Presheaf.IsSheaf.section_ext L.obj.isSheaf fun x _ => ?_
    have hx : x ∈ ⨆ a ∈ S,
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X a)) := by
      rw [hcov]; trivial
    simp only [Opens.mem_iSup] at hx
    obtain ⟨a, haS, hxa⟩ := hx
    refine ⟨L.obj.nonvanishingLocus (Sf.sections a), le_top, ?_, ?_⟩
    · rw [hpre a]; exact hxa
    · exact ((hres_iff a).mpr (ha a haS)).trans (map_zero _).symm

end PaperLib.AlgebraicGeometry.ProjectiveSpace
