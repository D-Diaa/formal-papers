/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.ClosedAdjunction
public import PaperLib.AlgebraicGeometry.TangentPositivity.LocalRegularImmersion
import PaperLib.AlgebraicGeometry.TangentPositivity.AffineSharp
import PaperLib.AlgebraicGeometry.TangentPositivity.KoszulExt
import PaperLib.AlgebraicGeometry.TangentPositivity.FundamentalLocal
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.Topology.Sheaves.Exact

/-!
# Koszul–Adjunction Comparison for Smooth Closed Immersions

Let `i : X ⟶ P` be a closed immersion over a field `k` between smooth `k`-schemes of relative
dimensions `d` and `r + d`, let `ωP = ⋀^{r+d} Ω_{P/k}` and `ωX = ⋀^d Ω_{X/k}`, and let
`0 ⟶ ωP ⟶ J⁰ ⟶ J¹ ⟶ ⋯` be an injective resolution of `ωP` in `P.Modules`. Setting
`K = i^♭ J`, this file proves the two global sheaf-level inputs to Grothendieck–Serre duality
for closed immersions (`AlgebraicGeometry.extShiftLinearEquivOfClosedImmersion`):

1. `AlgebraicGeometry.KoszulAdjunction.koszulAdjunction_exactAt`:
   `K.ExactAt q` for all `q ≠ r`.
2. `AlgebraicGeometry.KoszulAdjunction.koszulAdjunctionIso`:
   a canonical isomorphism `ωX ≅ K.homology r` in `X.Modules`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace Abelian
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry.KoszulAdjunction

universe u

/-! ### Section 1: Vanishing of `i^♭ J` outside degree `r` -/

section Vanishing

variable (k : Type u) [Field k] {X P : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over P (Spec (.of k))]
  (i : X ⟶ P) [i.IsOver (Spec (.of k))] [IsClosedImmersion i]

/-- `exteriorPowerMod P m (P.relativeDifferentials k)` is quasi-coherent on `P`. -/
private lemma isQuasicoherent_exteriorPower_relativeDifferentials (m : ℕ) :
    (exteriorPowerMod P m (P.relativeDifferentials k)).IsQuasicoherent := by
  let ωP := exteriorPowerMod P m (P.relativeDifferentials k)
  refine (Scheme.Modules.isQuasicoherent_iff_forall_affineOpens ωP).mpr fun U ↦ ?_
  have hU : IsAffineOpen U.1 := U.2
  let _ : Algebra k Γ(P, U.1) := ((P.baseRingToStructurePresheaf k).app (op U.1)).hom.toAlgebra
  let _ : hU.fromSpec.IsOver (Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.isOver_fromSpec k P ⟨U.1, hU⟩
  let ΩA : ModuleCat Γ(P, U.1) := ModuleCat.of Γ(P, U.1) (KaehlerDifferential k Γ(P, U.1))
  let eDiff : tilde ΩA ≅ (P.relativeDifferentials k).restrict hU.fromSpec :=
    (relativeDifferentialsSpecIso k Γ(P, U.1)).symm ≪≫
      (relativeDifferentialsRestrictIso k hU.fromSpec).symm
  let eAff : tilde (ΩA.exteriorPower m) ≅ ωP.restrict hU.fromSpec :=
    tildeExteriorPowerIso m ΩA ≪≫
      (SheafOfModules.exteriorPower (Spec Γ(P, U.1)).sheaf m).mapIso eDiff ≪≫
      (restrictExteriorPowerIso hU.fromSpec m).app (P.relativeDifferentials k)
  have hqFrom : (ωP.restrict hU.fromSpec).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(P, U.1)).ringCatSheaf).prop_of_iso eAff inferInstance
  have hcomp : hU.isoSpec.hom ≫ hU.fromSpec = U.1.ι := by
    rw [← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
  let eRest : ωP.restrict U.1.ι ≅ (ωP.restrict hU.fromSpec).restrict hU.isoSpec.hom :=
    (Scheme.Modules.restrictFunctorCongr hcomp.symm).app ωP ≪≫
      (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app ωP
  exact (SheafOfModules.isQuasicoherent U.1.toScheme.ringCatSheaf).prop_of_iso eRest.symm
    (Scheme.Modules.isQuasicoherent_restrictFunctor hU.isoSpec.hom (ωP.restrict hU.fromSpec))

/-- The preimages `i ⁻¹ᵁ W` of good affine opens form a basis of the topology of `X`. -/
private lemma isBasis_goodOpens (r d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension (r + d) (P ↘ Spec (.of k))] :
    Opens.IsBasis
      (Set.range (fun W : {W : P.Opens // IsGoodOpen k i r d W} ↦ i ⁻¹ᵁ W.1)) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {U} {x} hxU ↦ ?_
  obtain ⟨W, hixW, hgood⟩ := exists_isGoodOpen_mem (r := r) (d := d) k i x
  have hW : IsAffineOpen W := hgood.1
  have hpre : IsAffineOpen (i ⁻¹ᵁ W) := hW.preimage i
  have hxpre : x ∈ i ⁻¹ᵁ W := hixW
  obtain ⟨b, hbU, hxb⟩ := hpre.exists_basicOpen_le ⟨x, hxU⟩ hxpre
  obtain ⟨g, hg⟩ := i.app_surjective W hW b
  have hEq : i ⁻¹ᵁ P.basicOpen g = X.basicOpen b := by
    rw [i.preimage_basicOpen g, hg]
  refine ⟨i ⁻¹ᵁ P.basicOpen g, ⟨⟨P.basicOpen g, isGoodOpen_basicOpen k i hgood g⟩, rfl⟩,
    ?_, ?_⟩
  · change x ∈ i ⁻¹ᵁ P.basicOpen g
    rw [hEq]
    exact hxb
  · rw [hEq]
    exact hbU

/-- **Vanishing of `i^♭ J` outside degree `r`**: for a closed immersion `i : X ⟶ P` between
smooth `k`-schemes of relative dimensions `d` and `r + d` and an injective resolution `(J, ι)` of
`ωP = ⋀^{r+d} Ω_{P/k}`, the complex `i^♭ J` is exact in every degree `q ≠ r`. -/
theorem koszulAdjunction_exactAt (r d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension (r + d) (P ↘ Spec (.of k))]
    (J : CochainComplex P.Modules ℕ)
    (ι : exteriorPowerMod P (r + d) (P.relativeDifferentials k) ⟶ J.X 0)
    [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact)
    (hJ : ∀ j, J.ExactAt (j + 1)) (hJInj : ∀ j, Injective (J.X j))
    (q : ℕ) (hq : q ≠ r) :
    (((upperSharp i).mapHomologicalComplex _).obj J).ExactAt q := by
  let ωP := exteriorPowerMod P (r + d) (P.relativeDifferentials k)
  have _ : ωP.IsQuasicoherent := isQuasicoherent_exteriorPower_relativeDifferentials k (r + d)
  let K := ((upperSharp i).mapHomologicalComplex _).obj J
  have hB := isBasis_goodOpens k i r d
  rw [HomologicalComplex.exactAt_iff' K (q - 1) q (q + 1) (by cases q <;> simp) (by simp)]
  refine (Scheme.Modules.toSheaf X).reflects_exact_of_faithful _
    (TopCat.Sheaf.exact_of_isBasis hB ?_)
  intro V hV
  obtain ⟨⟨W, hgood⟩, rfl⟩ := hV
  obtain ⟨hW, ⟨f, hfreg, hfker⟩, ⟨bA⟩, -⟩ := hgood
  let A := Γ(P, W)
  let B := Γ(X, i ⁻¹ᵁ W)
  let _ : Algebra k A := ((P.baseRingToStructurePresheaf k).app (op W)).hom.toAlgebra
  let _ : Algebra A B := (i.app W).hom.toAlgebra
  have hsurj : Function.Surjective (algebraMap A B) := i.app_surjective W hW
  have _ : Subsingleton
      (Abelian.Ext.{u} (ModuleCat.of A B) ((Scheme.Modules.sectionsFunctor W).obj ωP) q) := by
    rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
    · let eω : ⋀[A]^(r + d) (KaehlerDifferential k A) ≃ₗ[A]
          ((Scheme.Modules.sectionsFunctor W).obj ωP) :=
        exteriorPowerDifferentialsSectionsEquiv k P hW (r + d)
      let eFree : A ≃ₗ[A] ((Scheme.Modules.sectionsFunctor W).obj ωP) :=
        bA.exteriorPowerTopEquiv.symm.trans eω
      have hregM : RingTheory.Sequence.IsWeaklyRegular
          ((Scheme.Modules.sectionsFunctor W).obj ωP) (List.ofFn f) :=
        (eFree.isWeaklyRegular_congr _).mp hfreg
      have hann : ∀ a ∈ List.ofFn f, a ∈ Module.annihilator A (ModuleCat.of A B) := by
        intro a ha
        rw [List.mem_ofFn] at ha
        obtain ⟨j, rfl⟩ := ha
        rw [Module.mem_annihilator]
        intro b
        have hf0 : algebraMap A B (f j) = 0 := by
          rw [← RingHom.mem_ker, hfker]
          exact Ideal.subset_span ⟨j, rfl⟩
        change algebraMap A B (f j) * b = 0
        rw [hf0, zero_mul]
      exact KoszulExt.subsingleton_ext_of_isWeaklyRegular_lt (ModuleCat.of A B)
        ((Scheme.Modules.sectionsFunctor W).obj ωP) (List.ofFn f) hregM hann
        (by simpa using hlt)
    · exact KoszulExt.subsingleton_ext_of_isWeaklyRegular_gt (B := B) f hfreg hsurj hfker
        ((Scheme.Modules.sectionsFunctor W).obj ωP) hgt
  have _ : Subsingleton ((((evalAb X (i ⁻¹ᵁ W)).mapHomologicalComplex _).obj K).homology q) :=
    (extAffEquiv i J ι hι hι' hJ hJInj hW q).symm.toEquiv.subsingleton
  have hExW : (((evalAb X (i ⁻¹ᵁ W)).mapHomologicalComplex _).obj K).ExactAt q :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ q).mpr
      ((Limits.IsZero.iff_id_eq_zero _).mpr (by ext x; exact Subsingleton.elim _ _))
  rw [HomologicalComplex.exactAt_iff' _ (q - 1) q (q + 1) (by cases q <;> simp) (by simp),
    ShortComplex.ab_exact_iff] at hExW
  exact hExW

end Vanishing

/-! ### Section 2: Local fundamental isomorphism, flat base change, and gluing -/

section Gluing

variable (k : Type u) [Field k] {X P : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over P (Spec (.of k))]
  (i : X ⟶ P) [i.IsOver (Spec (.of k))] [IsClosedImmersion i]

/-- Local fundamental isomorphism `Γ(ωX, i ⁻¹ᵁ W) ≃ₗ[Γ(X, i ⁻¹ᵁ W)] Γ(K.homology r, i ⁻¹ᵁ W)` on
a good affine open `W` of `P`. -/
private def localAdjEquiv (r d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension (r + d) (P ↘ Spec (.of k))]
    (J : CochainComplex P.Modules ℕ)
    (ι : exteriorPowerMod P (r + d) (P.relativeDifferentials k) ⟶ J.X 0)
    [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact)
    (hJ : ∀ j, J.ExactAt (j + 1)) (hJInj : ∀ j, Injective (J.X j))
    {W : P.Opens} (hgood : IsGoodOpen k i r d W) :
    Γ(exteriorPowerMod X d (X.relativeDifferentials k), i ⁻¹ᵁ W) ≃ₗ[Γ(X, i ⁻¹ᵁ W)]
      Γ((((upperSharp i).mapHomologicalComplex _).obj J).homology r, i ⁻¹ᵁ W) := by
  let ωP := exteriorPowerMod P (r + d) (P.relativeDifferentials k)
  let ωX := exteriorPowerMod X d (X.relativeDifferentials k)
  let K := ((upperSharp i).mapHomologicalComplex _).obj J
  have _ : ωP.IsQuasicoherent := isQuasicoherent_exteriorPower_relativeDifferentials k (r + d)
  have hKInj : ∀ q, Injective (K.X q) := fun q ↦
    (upperSharp i).injective_obj_of_injective (hJInj q)
  have hKEx : ∀ q, q ≠ r → K.ExactAt q :=
    fun q hq ↦ koszulAdjunction_exactAt k i r d J ι hι hι' hJ hJInj q hq
  have hW : IsAffineOpen W := hgood.1
  let A := Γ(P, W)
  let B := Γ(X, i ⁻¹ᵁ W)
  let _ : Algebra k A := ((P.baseRingToStructurePresheaf k).app (op W)).hom.toAlgebra
  let _ : Algebra k B := ((X.baseRingToStructurePresheaf k).app (op (i ⁻¹ᵁ W))).hom.toAlgebra
  let _ : Algebra A B := (i.app W).hom.toAlgebra
  let _ : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c ↦
    (Scheme.Modules.app_baseRingToStructurePresheaf k i W c).symm
  have _ : Algebra.FormallySmooth k B := by
    have _ : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth d _
    have hsm : ((X ↘ Spec (.of k)).appLE ⊤ (i ⁻¹ᵁ W) (by simp)).hom.Smooth :=
      HasRingHomProperty.appLE @Smooth (X ↘ Spec (.of k)) inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨i ⁻¹ᵁ W, hW.preimage i⟩ (by simp)
    have hsm' : ((X.baseRingToStructurePresheaf k).app (op (i ⁻¹ᵁ W))).hom.Smooth := by
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
      exact RingHom.Smooth.propertyIsLocal.respectsIso.2 _
        (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hsm
    exact hsm'.toAlgebra.formallySmooth
  have hsurj : Function.Surjective (algebraMap A B) := i.app_surjective W hW
  let f : Fin r → A := Classical.choose hgood.2.1
  have hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f) ∧
      RingHom.ker (algebraMap A B) = Ideal.span (Set.range f) :=
    Classical.choose_spec hgood.2.1
  let bA : Module.Basis (Fin (r + d)) A (KaehlerDifferential k A) := Classical.choice hgood.2.2.1
  let bB : Module.Basis (Fin d) B (KaehlerDifferential k B) := Classical.choice hgood.2.2.2
  let e1 : Γ(ωX, i ⁻¹ᵁ W) ≃ₗ[B] ⋀[B]^d (KaehlerDifferential k B) :=
    (exteriorPowerDifferentialsSectionsEquiv k X (hW.preimage i) d).symm
  let e2 : (⋀[B]^d (KaehlerDifferential k B)) ≃ₗ[A]
      Abelian.Ext.{u} (ModuleCat.of A B)
        (ModuleCat.of A (⋀[A]^(r + d) (KaehlerDifferential k A))) r :=
    KoszulExt.fundamentalLocalEquiv (k := k) f hf.1 hsurj hf.2 bA bB
  let eωP : ModuleCat.of A (⋀[A]^(r + d) (KaehlerDifferential k A)) ≅
      (Scheme.Modules.sectionsFunctor W).obj ωP :=
    (exteriorPowerDifferentialsSectionsEquiv k P hW (r + d)).toModuleIso
  let e3 : Abelian.Ext.{u} (ModuleCat.of A B)
        (ModuleCat.of A (⋀[A]^(r + d) (KaehlerDifferential k A))) r ≃ₗ[A]
      Abelian.Ext.{u} (ModuleCat.of A B) ((Scheme.Modules.sectionsFunctor W).obj ωP) r :=
    LinearEquiv.ofLinearMap
      (Ext.postcompOfLinear (Ext.mk₀ eωP.hom) A (ModuleCat.of A B) (add_zero r))
      (Ext.postcompOfLinear (Ext.mk₀ eωP.inv) A (ModuleCat.of A B) (add_zero r))
      (LinearMap.ext fun y ↦ by
        change (y.comp (Ext.mk₀ eωP.inv) (add_zero r)).comp (Ext.mk₀ eωP.hom) (add_zero r) = y
        rw [Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r), Ext.mk₀_comp_mk₀,
          Iso.inv_hom_id, Ext.comp_mk₀_id])
      (LinearMap.ext fun y ↦ by
        change (y.comp (Ext.mk₀ eωP.hom) (add_zero r)).comp (Ext.mk₀ eωP.inv) (add_zero r) = y
        rw [Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r), Ext.mk₀_comp_mk₀,
          Iso.hom_inv_id, Ext.comp_mk₀_id])
  let e4 : Abelian.Ext.{u} (ModuleCat.of A B) ((Scheme.Modules.sectionsFunctor W).obj ωP) r ≃+
      (((evalAb X (i ⁻¹ᵁ W)).mapHomologicalComplex _).obj K).homology r :=
    extAffEquiv i J ι hι hι' hJ hJInj hW r
  let e5 : (((evalAb X (i ⁻¹ᵁ W)).mapHomologicalComplex _).obj K).homology r ≃+
      Γ(K.homology r, i ⁻¹ᵁ W) :=
    (sectionsHomologyIso K r hKInj hKEx (i ⁻¹ᵁ W)).symm.addCommGroupIsoToAddEquiv
  let eAdd : Γ(ωX, i ⁻¹ᵁ W) ≃+ Γ(K.homology r, i ⁻¹ᵁ W) :=
    (((e1.toAddEquiv.trans e2.toAddEquiv).trans e3.toAddEquiv).trans e4).trans e5
  refine { eAdd with map_smul' := fun b s ↦ ?_ }
  dsimp only [RingHom.id_apply]
  obtain ⟨a, rfl⟩ := hsurj b
  have h1 : e1 (algebraMap A B a • s) = a • e1 s := by
    rw [map_smul, algebraMap_smul]
  have h23 : e3 (e2 (a • e1 s)) = a • e3 (e2 (e1 s)) := by
    rw [map_smul, map_smul]
  have h4 : e4 (a • e3 (e2 (e1 s))) =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (evalAbSmul X (i ⁻¹ᵁ W) (i.app W a)) _).app K) r
        (e4 (e3 (e2 (e1 s)))) :=
    extAffEquiv_smul i J ι hι hι' hJ hJInj hW r a (e3 (e2 (e1 s)))
  have h5 : e5 (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (evalAbSmul X (i ⁻¹ᵁ W) (i.app W a)) _).app K) r
        (e4 (e3 (e2 (e1 s))))) =
      i.app W a • e5 (e4 (e3 (e2 (e1 s)))) := by
    apply e5.symm.injective
    rw [e5.symm_apply_apply]
    let y : (evalAb X (i ⁻¹ᵁ W)).obj (K.homology r) := e5 (e4 (e3 (e2 (e1 s))))
    have hnat := ConcreteCategory.congr_hom
      (sectionsHomologyIso_naturality K r hKInj hKEx (evalAbSmul X (i ⁻¹ᵁ W) (i.app W a))) y
    have he5 : (sectionsHomologyIso K r hKInj hKEx (i ⁻¹ᵁ W)).hom y =
        e4 (e3 (e2 (e1 s))) := e5.symm_apply_apply _
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, he5] at hnat
    exact hnat
  change e5 (e4 (e3 (e2 (e1 (algebraMap A B a • s))))) =
    algebraMap A B a • e5 (e4 (e3 (e2 (e1 s))))
  rw [h1, h23, h4, h5]
  rfl

/-- Restriction maps on a sheaf of modules preserve addition without unfolding the module. -/
private lemma presheaf_map_add {Y : Scheme.{u}} (M : Y.Modules) {U V : Y.Opens} (h : V ≤ U)
    (u v : Γ(M, U)) :
    M.presheaf.map (homOfLE h).op (u + v) =
      M.presheaf.map (homOfLE h).op u + M.presheaf.map (homOfLE h).op v :=
  map_add (M.presheaf.map (homOfLE h).op).hom u v

/-- Pure-algebraic base change of a wedge of lifted Kähler differentials along a commuting square
of `k`-algebras. -/
private lemma exteriorPower_mapBaseChange_ιMulti_D
    {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra k A'] [Algebra k B'] [Algebra A' B'] [IsScalarTower k A' B']
    [Algebra A A'] [IsScalarTower k A A'] [Algebra B B'] [IsScalarTower k B B']
    (hcomm : ∀ x : A, algebraMap B B' (algebraMap A B x) = algebraMap A' B' (algebraMap A A' x))
    (d : ℕ) (a : Fin d → A) :
    exteriorPower.map d (KaehlerDifferential.mapBaseChange k B B')
        ((TauCeti.exteriorPower.equivBaseChange B' d).symm
          ((1 : B') ⊗ₜ[B] exteriorPower.ιMulti B d
            (fun j ↦ KaehlerDifferential.map k k A B (KaehlerDifferential.D k A (a j))))) =
      exteriorPower.ιMulti B' d
        (fun j ↦ KaehlerDifferential.map k k A' B'
          (KaehlerDifferential.map k k A A' (KaehlerDifferential.D k A (a j)))) := by
  rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti (R := B) (A := B'), one_smul,
    exteriorPower.map_apply_ιMulti]
  refine congrArg (exteriorPower.ιMulti B' d) (funext fun j ↦ ?_)
  simp only [Function.comp_apply, KaehlerDifferential.map_D, KaehlerDifferential.mapBaseChange_tmul,
    one_smul]
  exact congrArg (KaehlerDifferential.D k B') (hcomm (a j))

/-- Every affine open of a smooth `k`-scheme has formally smooth ring of sections over `k`. -/
private lemma formallySmooth_of_isAffineOpen {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of k))]
    (m : ℕ) [SmoothOfRelativeDimension m (Y ↘ Spec (.of k))] (U : Y.Opens) (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(Y, U) := ((Y.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
    Algebra.FormallySmooth k Γ(Y, U) := by
  have _ : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth m _
  have hs1 : ((Y ↘ Spec (.of k)).appLE ⊤ U (by simp)).hom.Smooth :=
    HasRingHomProperty.appLE @Smooth (Y ↘ Spec (.of k)) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hs2 : ((Y.baseRingToStructurePresheaf k).app (op U)).hom.Smooth := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact RingHom.Smooth.propertyIsLocal.respectsIso.2 _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hs1
  exact hs2.toAlgebra.formallySmooth

/-- Localization of the ideal of a closed immersion to a basic open `P.basicOpen g`. -/
private lemma ker_app_basicOpen_eq_span {W : P.Opens} (hW : IsAffineOpen W) (g : Γ(P, W))
    {r : ℕ} (f : Fin r → Γ(P, W))
    (hfker : RingHom.ker (i.app W).hom = Ideal.span (Set.range f)) :
    let ρRing : Γ(P, W) →+* Γ(P, P.basicOpen g) :=
      (P.presheaf.map (homOfLE (P.basicOpen_le g)).op).hom
    RingHom.ker (i.app (P.basicOpen g)).hom = Ideal.span (Set.range (ρRing ∘ f)) := by
  let W' := P.basicOpen g
  let hle : i ⁻¹ᵁ W' ≤ i ⁻¹ᵁ W := (Opens.map i.base).monotone (P.basicOpen_le g)
  let A := Γ(P, W)
  let B := Γ(X, i ⁻¹ᵁ W)
  let A' := Γ(P, W')
  let B' := Γ(X, i ⁻¹ᵁ W')
  let ρRing : A →+* A' := (P.presheaf.map (homOfLE (P.basicOpen_le g)).op).hom
  let σRing : B →+* B' := (X.presheaf.map (homOfLE hle).op).hom
  let _ : Algebra A A' := ρRing.toAlgebra
  let _ : Algebra B B' := σRing.toAlgebra
  have _ : IsLocalization.Away g A' := hW.isLocalization_basicOpen g
  have hcomm : ∀ x : A, σRing ((i.app W).hom x) = (i.app W').hom (ρRing x) := fun x ↦
    (ConcreteCategory.congr_hom (i.naturality (homOfLE (P.basicOpen_le g)).op) x).symm
  have h1 : RingHom.ker (i.app W').hom = (RingHom.ker (i.app W).hom).map ρRing := by
    have hpreEq : i ⁻¹ᵁ W' = X.basicOpen (i.app W g) := i.preimage_basicOpen g
    have _ : IsLocalization.Away (i.app W g) B' :=
      (hW.preimage i).isLocalization_of_eq_basicOpen (i.app W g)
        ((Opens.map i.base).map (homOfLE (P.basicOpen_le g))) hpreEq
    refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      change (i.app W').hom (ρRing x) = 0
      rw [← hcomm x, show (i.app W).hom x = 0 from hx, map_zero])
    intro z hz
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (.powers g) z
    have hx0 : (i.app W').hom (ρRing x) = 0 := by
      have hmul : (i.app W').hom (algebraMap A A' s.1 * IsLocalization.mk' A' x s) = 0 := by
        rw [map_mul, hz, mul_zero]
      rwa [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left] at hmul
    rw [← hcomm x] at hx0
    obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (.powers (i.app W g)) B' _).mp hx0
    have hgm : g ^ m * x ∈ RingHom.ker (i.app W).hom := by
      change (i.app W).hom (g ^ m * x) = 0
      rw [map_mul, map_pow]; exact hm
    let gms : Submonoid.powers g := ⟨g ^ m * s.1, Submonoid.mul_mem _ ⟨m, rfl⟩ s.2⟩
    obtain ⟨v, hv⟩ := IsLocalization.map_units A' gms
    have hzeq : IsLocalization.mk' A' x s = (v⁻¹ : A'ˣ) * ρRing (g ^ m * x) := by
      have hmul : (v : A') * IsLocalization.mk' A' x s = ρRing (g ^ m * x) := by
        rw [hv]
        change algebraMap A A' (g ^ m * s.1) * IsLocalization.mk' A' x s =
          algebraMap A A' (g ^ m * x)
        rw [map_mul, mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
          IsLocalization.mk'_mul_cancel_left, map_mul]
      calc IsLocalization.mk' A' x s
          = (v⁻¹ : A'ˣ) * ((v : A') * IsLocalization.mk' A' x s) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (v⁻¹ : A'ˣ) * ρRing (g ^ m * x) := by rw [hmul]
    rw [hzeq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem ρRing hgm)
  rw [h1, hfker, Ideal.map_span, ← Set.range_comp]

/-- Commutative square identifying the restriction of `⋀^m Ω_{P/k}` to `P.basicOpen g` with the
base-change map on Kähler exterior powers. -/
private lemma exteriorPowerDifferentials_res_sq {W : P.Opens} (hW : IsAffineOpen W)
    (g : Γ(P, W)) (m : ℕ) :
    let W' := P.basicOpen g
    let hW' : IsAffineOpen W' := hW.basicOpen g
    let A := Γ(P, W)
    let A' := Γ(P, W')
    let _ : Algebra k A := ((P.baseRingToStructurePresheaf k).app (op W)).hom.toAlgebra
    let _ : Algebra k A' := ((P.baseRingToStructurePresheaf k).app (op W')).hom.toAlgebra
    let ρRing : A →+* A' := (P.presheaf.map (homOfLE (P.basicOpen_le g)).op).hom
    let _ : Algebra A A' := ρRing.toAlgebra
    let _ : IsScalarTower k A A' := isScalarTower_baseRing_res k P (P.basicOpen_le g)
    let ωP := exteriorPowerMod P m (P.relativeDifferentials k)
    let eωP : ModuleCat.of A (⋀[A]^m (KaehlerDifferential k A)) ≅
        (Scheme.Modules.sectionsFunctor W).obj ωP :=
      (exteriorPowerDifferentialsSectionsEquiv k P hW m).toModuleIso
    let eωP' : ModuleCat.of A' (⋀[A']^m (KaehlerDifferential k A')) ≅
        (Scheme.Modules.sectionsFunctor W').obj ωP :=
      (exteriorPowerDifferentialsSectionsEquiv k P hW' m).toModuleIso
    eωP.hom ≫ ωP.val.map (homOfLE (P.basicOpen_le g)).op =
      ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars.{u, u, u} ρRing).obj
          (ModuleCat.of A' (⋀[A']^m (KaehlerDifferential k A'))))
        { toFun := fun x ↦ exteriorPower.map m (KaehlerDifferential.mapBaseChange k A A')
            ((TauCeti.exteriorPower.equivBaseChange A' m).symm ((1 : A') ⊗ₜ[A] x))
          map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add, map_add]; rfl
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply]
            have htm : (1 : A') ⊗ₜ[A] (c • x) = ρRing c • ((1 : A') ⊗ₜ[A] x) := by
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
                ← TensorProduct.smul_tmul']
              rfl
            rw [htm, map_smul, map_smul]
            rfl } ≫
        (ModuleCat.restrictScalars.{u, u, u} ρRing).map eωP'.hom := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact exteriorPowerDifferentialsSectionsEquiv_res k P (hW.basicOpen g) hW (P.basicOpen_le g) m x

/-- Abstract base-change compatibility for post-composition of `Ext` classes with a commutative
square of module morphisms. -/
private lemma ext_baseChange_comp_eq {A A' : Type u} [CommRing A] [CommRing A']
    (ρ : A →+* A')
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} ρ)]
    [(ModuleCat.extendScalars.{u, u, u} ρ).Additive]
    {r : ℕ}
    {B0 M0 M1 : ModuleCat.{u} A} {B0' M0' M1' : ModuleCat.{u} A'}
    {eB₁ eB₂ : (ModuleCat.extendScalars.{u, u, u} ρ).obj B0 ⟶ B0'} (heB : eB₁ = eB₂)
    (eM : M0 ⟶ M1) (eM' : M0' ⟶ M1')
    {fBase₁ fBase₂ : M0 ⟶ (ModuleCat.restrictScalars.{u, u, u} ρ).obj M0'}
    (hfBase : fBase₁ = fBase₂)
    (resM : M1 ⟶ (ModuleCat.restrictScalars.{u, u, u} ρ).obj M1')
    (hsq : eM ≫ resM = fBase₁ ≫ (ModuleCat.restrictScalars.{u, u, u} ρ).map eM')
    (α : Abelian.Ext.{u} B0 M0 r) (α' : Abelian.Ext.{u} B0' M0' r)
    (hbc : α.comp (Ext.mk₀ fBase₂) (add_zero r) =
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ).extEquiv
        ((Ext.mk₀ eB₂).comp α' (zero_add r))) :
    (α.comp (Ext.mk₀ eM) (add_zero r)).comp (Ext.mk₀ resM) (add_zero r) =
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ).extEquiv
        ((Ext.mk₀ eB₁).comp (α'.comp (Ext.mk₀ eM') (add_zero r)) (zero_add r)) := by
  subst heB hfBase
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ
  rw [Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r), Ext.mk₀_comp_mk₀, hsq,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r), hbc,
    ← adj.extEquiv_naturality_right₀, Ext.comp_assoc _ _ _ (zero_add r) (add_zero r) (zero_add r)]

/-- Generator case of `localAdjEquiv_res_of_eq_basicOpen` on a wedge of lifted Kähler
differentials `D(a₁) ∧ ⋯ ∧ D(a_d)`. -/
private lemma localAdjEquiv_res_of_eq_basicOpen_gen (r d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension (r + d) (P ↘ Spec (.of k))]
    (J : CochainComplex P.Modules ℕ)
    (ι : exteriorPowerMod P (r + d) (P.relativeDifferentials k) ⟶ J.X 0)
    [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact)
    (hJ : ∀ j, J.ExactAt (j + 1)) (hJInj : ∀ j, Injective (J.X j))
    {W : P.Opens} (hgood : IsGoodOpen k i r d W) (g : Γ(P, W))
    (hgood' : IsGoodOpen k i r d (P.basicOpen g)) (a : Fin d → Γ(P, W)) :
    let hle : i ⁻¹ᵁ P.basicOpen g ≤ i ⁻¹ᵁ W := (Opens.map i.base).monotone (P.basicOpen_le g)
    let _ : Algebra k Γ(P, W) := ((P.baseRingToStructurePresheaf k).app (op W)).hom.toAlgebra
    let _ : Algebra k Γ(X, i ⁻¹ᵁ W) :=
      ((X.baseRingToStructurePresheaf k).app (op (i ⁻¹ᵁ W))).hom.toAlgebra
    let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
    let _ : IsScalarTower k Γ(P, W) Γ(X, i ⁻¹ᵁ W) := IsScalarTower.of_algebraMap_eq fun c ↦
      (Scheme.Modules.app_baseRingToStructurePresheaf k i W c).symm
    let eX := exteriorPowerDifferentialsSectionsEquiv k X (hgood.1.preimage i) d
    let η := eX (exteriorPower.ιMulti Γ(X, i ⁻¹ᵁ W) d
      (fun j ↦ KaehlerDifferential.map k k Γ(P, W) Γ(X, i ⁻¹ᵁ W)
        (KaehlerDifferential.D k Γ(P, W) (a j))))
    ((((upperSharp i).mapHomologicalComplex _).obj J).homology r).presheaf.map (homOfLE hle).op
        (localAdjEquiv k i r d J ι hι hι' hJ hJInj hgood η) =
      localAdjEquiv k i r d J ι hι hι' hJ hJInj hgood'
        ((exteriorPowerMod X d (X.relativeDifferentials k)).presheaf.map (homOfLE hle).op η) := by
  let ωP := exteriorPowerMod P (r + d) (P.relativeDifferentials k)
  let ωX := exteriorPowerMod X d (X.relativeDifferentials k)
  let K := ((upperSharp i).mapHomologicalComplex _).obj J
  have _ : ωP.IsQuasicoherent := isQuasicoherent_exteriorPower_relativeDifferentials k (r + d)
  have hKInj : ∀ q, Injective (K.X q) := fun q ↦
    (upperSharp i).injective_obj_of_injective (hJInj q)
  have hKEx : ∀ q, q ≠ r → K.ExactAt q :=
    fun q hq ↦ koszulAdjunction_exactAt k i r d J ι hι hι' hJ hJInj q hq
  have hW : IsAffineOpen W := hgood.1
  let W' := P.basicOpen g
  have hW' : IsAffineOpen W' := hW.basicOpen g
  let hle : i ⁻¹ᵁ W' ≤ i ⁻¹ᵁ W := (Opens.map i.base).monotone (P.basicOpen_le g)
  let A := Γ(P, W)
  let B := Γ(X, i ⁻¹ᵁ W)
  let A' := Γ(P, W')
  let B' := Γ(X, i ⁻¹ᵁ W')
  let _ : Algebra k A := ((P.baseRingToStructurePresheaf k).app (op W)).hom.toAlgebra
  let _ : Algebra k B := ((X.baseRingToStructurePresheaf k).app (op (i ⁻¹ᵁ W))).hom.toAlgebra
  let _ : Algebra A B := (i.app W).hom.toAlgebra
  let _ : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c ↦
    (Scheme.Modules.app_baseRingToStructurePresheaf k i W c).symm
  let _ : Algebra k A' := ((P.baseRingToStructurePresheaf k).app (op W')).hom.toAlgebra
  let _ : Algebra k B' := ((X.baseRingToStructurePresheaf k).app (op (i ⁻¹ᵁ W'))).hom.toAlgebra
  let _ : Algebra A' B' := (i.app W').hom.toAlgebra
  let _ : IsScalarTower k A' B' := IsScalarTower.of_algebraMap_eq fun c ↦
    (Scheme.Modules.app_baseRingToStructurePresheaf k i W' c).symm
  let ρRing : A →+* A' := (P.presheaf.map (homOfLE (P.basicOpen_le g)).op).hom
  let σRing : B →+* B' := (X.presheaf.map (homOfLE hle).op).hom
  let _ : Algebra A A' := ρRing.toAlgebra
  let _ : IsScalarTower k A A' := isScalarTower_baseRing_res k P (P.basicOpen_le g)
  let _ : Algebra B B' := σRing.toAlgebra
  let _ : IsScalarTower k B B' := isScalarTower_baseRing_res k X hle
  let ρ : A →ₐ[k] A' := IsScalarTower.toAlgHom k A A'
  let σ : B →ₐ[k] B' := IsScalarTower.toAlgHom k B B'
  have _ : IsLocalization.Away g A' := hW.isLocalization_basicOpen g
  have hflat : ρ.toRingHom.Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat A' (Submonoid.powers g))
  have hcomm : ∀ x : A, σ (algebraMap A B x) = algebraMap A' B' (ρ x) := fun x ↦
    (ConcreteCategory.congr_hom (i.naturality (homOfLE (P.basicOpen_le g)).op) x).symm
  have _ : Algebra.FormallySmooth k B :=
    formallySmooth_of_isAffineOpen k d (i ⁻¹ᵁ W) (hW.preimage i)
  have _ : Algebra.FormallySmooth k B' :=
    formallySmooth_of_isAffineOpen k d (i ⁻¹ᵁ W') (hW'.preimage i)
  have hsurj : Function.Surjective (algebraMap A B) := i.app_surjective W hW
  have hsurj' : Function.Surjective (algebraMap A' B') := i.app_surjective W' hW'
  let f : Fin r → A := Classical.choose hgood.2.1
  have hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f) ∧
      RingHom.ker (algebraMap A B) = Ideal.span (Set.range f) :=
    Classical.choose_spec hgood.2.1
  let f' : Fin r → A' := Classical.choose hgood'.2.1
  have hf' : RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn f') ∧
      RingHom.ker (algebraMap A' B') = Ideal.span (Set.range f') :=
    Classical.choose_spec hgood'.2.1
  let bA : Module.Basis (Fin (r + d)) A (KaehlerDifferential k A) := Classical.choice hgood.2.2.1
  let bB : Module.Basis (Fin d) B (KaehlerDifferential k B) := Classical.choice hgood.2.2.2
  let bA' : Module.Basis (Fin (r + d)) A' (KaehlerDifferential k A') :=
    Classical.choice hgood'.2.2.1
  let bB' : Module.Basis (Fin d) B' (KaehlerDifferential k B') := Classical.choice hgood'.2.2.2
  have hfreg_rho : RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn (ρ ∘ f)) := by
    have h1 := hf.1.of_isLocalization A' (.powers g)
    rwa [List.map_ofFn] at h1
  have hfker_rho : RingHom.ker (algebraMap A' B') = Ideal.span (Set.range (ρ ∘ f)) :=
    ker_app_basicOpen_eq_span i hW g f hf.2
  let eX := exteriorPowerDifferentialsSectionsEquiv k X (hW.preimage i) d
  let eX' := exteriorPowerDifferentialsSectionsEquiv k X (hW'.preimage i) d
  let zA : Fin d → KaehlerDifferential k A := fun j ↦ KaehlerDifferential.D k A (a j)
  let η : Γ(ωX, i ⁻¹ᵁ W) := eX (exteriorPower.ιMulti B d
    (fun j ↦ KaehlerDifferential.map k k A B (zA j)))
  let y : (evalAb X (i ⁻¹ᵁ W)).obj (K.homology r) :=
    localAdjEquiv k i r d J ι hι hι' hJ hJInj hgood η
  apply (ConcreteCategory.bijective_of_isIso
    (sectionsHomologyIso K r hKInj hKEx (i ⁻¹ᵁ W')).hom).1
  have hnatS := ConcreteCategory.congr_hom
    (sectionsHomologyIso_naturality K r hKInj hKEx (evalAbRes X hle)) y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatS
  change (sectionsHomologyIso K r hKInj hKEx (i ⁻¹ᵁ W')).hom
      ((evalAbRes X hle).app (K.homology r) y) = _
  rw [← hnatS]
  let eωP : ModuleCat.of A (⋀[A]^(r + d) (KaehlerDifferential k A)) ≅
      (Scheme.Modules.sectionsFunctor W).obj ωP :=
    (exteriorPowerDifferentialsSectionsEquiv k P hW (r + d)).toModuleIso
  let eωP' : ModuleCat.of A' (⋀[A']^(r + d) (KaehlerDifferential k A')) ≅
      (Scheme.Modules.sectionsFunctor W').obj ωP :=
    (exteriorPowerDifferentialsSectionsEquiv k P hW' (r + d)).toModuleIso
  have hL_eval : (sectionsHomologyIso K r hKInj hKEx (i ⁻¹ᵁ W)).hom y =
      extAffEquiv i J ι hι hι' hJ hJInj hW r
        ((KoszulExt.fundamentalLocalEquiv (k := k) f hf.1 hsurj hf.2 bA bB
          (exteriorPower.ιMulti B d (fun j ↦ KaehlerDifferential.map k k A B (zA j)))).comp
          (Ext.mk₀ eωP.hom) (add_zero r)) := by
    dsimp only [y, η, localAdjEquiv]
    change (sectionsHomologyIso K r hKInj hKEx (i ⁻¹ᵁ W)).hom
      ((sectionsHomologyIso K r hKInj hKEx (i ⁻¹ᵁ W)).inv _) = _
    rw [Iso.inv_hom_id_apply]
    refine congrArg (extAffEquiv i J ι hι hι' hJ hJInj hW r) ?_
    change (_ : Abelian.Ext.{u} (ModuleCat.of A B) _ r).comp (Ext.mk₀ eωP.hom) (add_zero r) = _
    refine congrArg (fun x : Abelian.Ext.{u} (ModuleCat.of A B) _ r ↦
      x.comp (Ext.mk₀ eωP.hom) (add_zero r)) ?_
    change KoszulExt.fundamentalLocalEquiv (k := k) f hf.1 hsurj hf.2 bA bB
      (eX.symm (eX _)) = _
    rw [eX.symm_apply_apply]
  have hresX : ωX.presheaf.map (homOfLE hle).op η =
      eX' (exteriorPower.ιMulti B' d
        (fun j ↦ KaehlerDifferential.map k k A' B' (KaehlerDifferential.map k k A A' (zA j)))) :=
    (exteriorPowerDifferentialsSectionsEquiv_res k X (hW'.preimage i) (hW.preimage i) hle d
      _).trans (congrArg eX' (exteriorPower_mapBaseChange_ιMulti_D k hcomm d a))
  have hR_eval : (sectionsHomologyIso K r hKInj hKEx (i ⁻¹ᵁ W')).hom
      (localAdjEquiv k i r d J ι hι hι' hJ hJInj hgood' (ωX.presheaf.map (homOfLE hle).op η)) =
      extAffEquiv i J ι hι hι' hJ hJInj hW' r
        ((KoszulExt.fundamentalLocalEquiv (k := k) (ρ ∘ f) hfreg_rho hsurj' hfker_rho bA' bB'
          (exteriorPower.ιMulti B' d (fun j ↦ KaehlerDifferential.map k k A' B'
            (KaehlerDifferential.map k k A A' (zA j))))).comp
          (Ext.mk₀ eωP'.hom) (add_zero r)) := by
    rw [hresX]
    dsimp only [localAdjEquiv]
    change (sectionsHomologyIso K r hKInj hKEx (i ⁻¹ᵁ W')).hom
      ((sectionsHomologyIso K r hKInj hKEx (i ⁻¹ᵁ W')).inv _) = _
    rw [Iso.inv_hom_id_apply]
    refine congrArg (extAffEquiv i J ι hι hι' hJ hJInj hW' r) ?_
    change (_ : Abelian.Ext.{u} (ModuleCat.of A' B') _ r).comp (Ext.mk₀ eωP'.hom) (add_zero r) = _
    refine congrArg (fun x : Abelian.Ext.{u} (ModuleCat.of A' B') _ r ↦
      x.comp (Ext.mk₀ eωP'.hom) (add_zero r)) ?_
    change KoszulExt.fundamentalLocalEquiv (k := k) f' hf'.1 hsurj' hf'.2 bA' bB'
      (eX'.symm (eX' _)) = _
    rw [eX'.symm_apply_apply]
    have hind := KoszulExt.fundamentalLocalEquiv_eq_of_eq (k := k) f' (ρ ∘ f) hf'.1 hfreg_rho
      hsurj' hf'.2 hfker_rho bA' bA' bB' bB'
    exact LinearEquiv.congr_fun hind _
  rw [hL_eval, hR_eval]
  refine extAffEquiv_res_basicOpen i J ι hι hι' hJ hJInj hW g r _ _ ?_
  have hbc := KoszulExt.fundamentalLocalEquiv_baseChange (k := k) ρ σ hflat hcomm f hf.1
    hfreg_rho hsurj hsurj' hf.2 hfker_rho bA bB bA' bB' zA
  have h_resP_sq := exteriorPowerDifferentials_res_sq k hW g (r + d)
  have _ : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} ρRing) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  have _ : (ModuleCat.extendScalars.{u, u, u} ρRing).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact ext_baseChange_comp_eq ρRing
    (congrArg ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρRing).homEquiv _ _).symm
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
    eωP.hom eωP'.hom (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl) _ h_resP_sq _ _ hbc


/-- Abstract span-induction criterion for compatibility of linear equivalences on sections
with sheaf restriction maps, avoiding unfolding of concrete module sheaves. -/
private lemma res_linearEquiv_eq_of_span {Y : Scheme.{u}} {M N : Y.Modules}
    {U V : Y.Opens} (h : V ≤ U) {E : Type u} [AddCommGroup E] [Module Γ(Y, U) E]
    (e : E ≃ₗ[Γ(Y, U)] Γ(M, U)) (φU : Γ(M, U) ≃ₗ[Γ(Y, U)] Γ(N, U))
    (φV : Γ(M, V) ≃ₗ[Γ(Y, V)] Γ(N, V)) (S : Set E) (hS : Submodule.span Γ(Y, U) S = ⊤)
    (hgen : ∀ z ∈ S, N.presheaf.map (homOfLE h).op (φU (e z)) =
      φV (M.presheaf.map (homOfLE h).op (e z)))
    (η : Γ(M, U)) :
    N.presheaf.map (homOfLE h).op (φU η) = φV (M.presheaf.map (homOfLE h).op η) := by
  obtain ⟨ω, rfl⟩ : ∃ ω, e ω = η := ⟨e.symm η, e.apply_symm_apply η⟩
  have hω : ω ∈ Submodule.span Γ(Y, U) S := by rw [hS]; trivial
  refine Submodule.span_induction (p := fun z _ ↦
      N.presheaf.map (homOfLE h).op (φU (e z)) = φV (M.presheaf.map (homOfLE h).op (e z)))
    hgen (by simp only [map_zero]) ?_ ?_ hω
  · intro x y _ _ hx hy
    rw [e.map_add, φU.map_add, presheaf_map_add N h, presheaf_map_add M h, φV.map_add, hx, hy]
  · intro b x _ hx
    rw [e.map_smul, φU.map_smul, N.map_smul (homOfLE h), M.map_smul (homOfLE h), φV.map_smul, hx]

/-- Compatibility of `localAdjEquiv` with restriction to any basic open `W' = P.basicOpen g`
of a good affine open `W`. -/
private lemma localAdjEquiv_res_of_eq_basicOpen (r d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension (r + d) (P ↘ Spec (.of k))]
    (J : CochainComplex P.Modules ℕ)
    (ι : exteriorPowerMod P (r + d) (P.relativeDifferentials k) ⟶ J.X 0)
    [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact)
    (hJ : ∀ j, J.ExactAt (j + 1)) (hJInj : ∀ j, Injective (J.X j))
    {W W' : P.Opens} (hgood : IsGoodOpen k i r d W) (hgood' : IsGoodOpen k i r d W')
    (g : Γ(P, W)) (hEq : W' = P.basicOpen g)
    (η : Γ(exteriorPowerMod X d (X.relativeDifferentials k), i ⁻¹ᵁ W)) :
    let hle : i ⁻¹ᵁ W' ≤ i ⁻¹ᵁ W := (Opens.map i.base).monotone (hEq.le.trans (P.basicOpen_le g))
    ((((upperSharp i).mapHomologicalComplex _).obj J).homology r).presheaf.map (homOfLE hle).op
        (localAdjEquiv k i r d J ι hι hι' hJ hJInj hgood η) =
      localAdjEquiv k i r d J ι hι hι' hJ hJInj hgood'
        ((exteriorPowerMod X d (X.relativeDifferentials k)).presheaf.map (homOfLE hle).op η) := by
  subst hEq
  let hle : i ⁻¹ᵁ P.basicOpen g ≤ i ⁻¹ᵁ W := (Opens.map i.base).monotone (P.basicOpen_le g)
  let A := Γ(P, W)
  let B := Γ(X, i ⁻¹ᵁ W)
  let _ : Algebra k A := ((P.baseRingToStructurePresheaf k).app (op W)).hom.toAlgebra
  let _ : Algebra k B := ((X.baseRingToStructurePresheaf k).app (op (i ⁻¹ᵁ W))).hom.toAlgebra
  let _ : Algebra A B := (i.app W).hom.toAlgebra
  let _ : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c ↦
    (Scheme.Modules.app_baseRingToStructurePresheaf k i W c).symm
  have hsurj : Function.Surjective (algebraMap A B) := i.app_surjective W hgood.1
  let eX := exteriorPowerDifferentialsSectionsEquiv k X (hgood.1.preimage i) d
  refine res_linearEquiv_eq_of_span hle eX
    (localAdjEquiv k i r d J ι hι hι' hJ hJInj hgood)
    (localAdjEquiv k i r d J ι hι hι' hJ hJInj hgood')
    (exteriorPower.ιMulti B d ''
      {w : Fin d → KaehlerDifferential k B |
        Set.range w ⊆ Set.range (KaehlerDifferential.D k B)})
    (exteriorPower.ιMulti_span_of_span B d (KaehlerDifferential k B)
      (KaehlerDifferential.span_range_derivation k B)) ?_ η
  rintro _ ⟨w, hw, rfl⟩
  choose b hb using fun j : Fin d ↦ hw ⟨j, rfl⟩
  choose a ha using fun j : Fin d ↦ hsurj (b j)
  have hwEq : w = fun j ↦ KaehlerDifferential.map k k A B (KaehlerDifferential.D k A (a j)) :=
    funext fun j ↦ by
      rw [← hb j, ← ha j]
      simp
  rw [hwEq]
  exact localAdjEquiv_res_of_eq_basicOpen_gen k i r d J ι hι hι' hJ hJInj hgood g hgood' a

/-- **Canonical Koszul–Adjunction isomorphism** `ωX ≅ (i^♭ J).homology r`: for a closed
immersion `i : X ⟶ P` between smooth `k`-schemes of relative dimensions `d` and `r + d` and an
injective resolution `(J, ι)` of `ωP = ⋀^{r+d} Ω_{P/k}`, the unique nonvanishing homology sheaf
of `i^♭ J` in degree `r` is canonically isomorphic to `ωX = ⋀^d Ω_{X/k}`. -/
def koszulAdjunctionIso (r d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension (r + d) (P ↘ Spec (.of k))]
    (J : CochainComplex P.Modules ℕ)
    (ι : exteriorPowerMod P (r + d) (P.relativeDifferentials k) ⟶ J.X 0)
    [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact)
    (hJ : ∀ j, J.ExactAt (j + 1)) (hJInj : ∀ j, Injective (J.X j)) :
    exteriorPowerMod X d (X.relativeDifferentials k) ≅
      (((upperSharp i).mapHomologicalComplex _).obj J).homology r := by
  let ωX := exteriorPowerMod X d (X.relativeDifferentials k)
  let H := (((upperSharp i).mapHomologicalComplex _).obj J).homology r
  let ιG := {W : P.Opens // IsGoodOpen k i r d W}
  let B : ιG → X.Opens := fun W ↦ i ⁻¹ᵁ W.1
  have hB : Opens.IsBasis (Set.range B) := isBasis_goodOpens k i r d
  let αBasis : (inducedFunctor B).op ⋙ ωX.presheaf ⟶ (inducedFunctor B).op ⋙ H.presheaf :=
    { app := fun W ↦ AddCommGrpCat.ofHom
        (localAdjEquiv k i r d J ι hι hι' hJ hJInj W.unop.2).toAddMonoidHom
      naturality := fun {W₂ W₁} f ↦ by
        apply AddCommGrpCat.hom_ext
        refine AddMonoidHom.ext fun η ↦ ?_
        have hpre : i ⁻¹ᵁ W₁.unop.1 ≤ i ⁻¹ᵁ W₂.unop.1 := ((inducedFunctor B).map f.unop).le
        symm
        change H.presheaf.map (homOfLE hpre).op
            (localAdjEquiv k i r d J ι hι hι' hJ hJInj W₂.unop.2 η) =
          localAdjEquiv k i r d J ι hι hι' hJ hJInj W₁.unop.2
            (ωX.presheaf.map (homOfLE hpre).op η)
        apply TopCat.Presheaf.IsSheaf.section_ext H.isSheaf
        intro x hx1
        have hx2 : x ∈ i ⁻¹ᵁ W₂.unop.1 := hpre hx1
        obtain ⟨g₁, g₂, hgEq, hixg⟩ :=
          exists_basicOpen_le_affine_inter W₁.unop.2.1 W₂.unop.2.1 (i x) ⟨hx1, hx2⟩
        let W₃ := P.basicOpen g₁
        have hgood₃ : IsGoodOpen k i r d W₃ := isGoodOpen_basicOpen k i W₁.unop.2 g₁
        have h31 : i ⁻¹ᵁ W₃ ≤ i ⁻¹ᵁ W₁.unop.1 :=
          (Opens.map i.base).monotone (P.basicOpen_le g₁)
        have h32 : i ⁻¹ᵁ W₃ ≤ i ⁻¹ᵁ W₂.unop.1 :=
          (Opens.map i.base).monotone (hgEq.le.trans (P.basicOpen_le g₂))
        refine ⟨i ⁻¹ᵁ W₃, h31, hixg, ?_⟩
        have hL : H.presheaf.map (homOfLE h31).op
            (H.presheaf.map (homOfLE hpre).op
              (localAdjEquiv k i r d J ι hι hι' hJ hJInj W₂.unop.2 η)) =
            localAdjEquiv k i r d J ι hι hι' hJ hJInj hgood₃
              (ωX.presheaf.map (homOfLE h32).op η) := by
          have hcompH : H.presheaf.map (homOfLE h31).op
              (H.presheaf.map (homOfLE hpre).op
                (localAdjEquiv k i r d J ι hι hι' hJ hJInj W₂.unop.2 η)) =
              H.presheaf.map (homOfLE h32).op
                (localAdjEquiv k i r d J ι hι hι' hJ hJInj W₂.unop.2 η) := by
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
            rfl
          exact hcompH.trans
            (localAdjEquiv_res_of_eq_basicOpen k i r d J ι hι hι' hJ hJInj
              W₂.unop.2 hgood₃ g₂ hgEq η)
        have hR : H.presheaf.map (homOfLE h31).op
            (localAdjEquiv k i r d J ι hι hι' hJ hJInj W₁.unop.2
              (ωX.presheaf.map (homOfLE hpre).op η)) =
            localAdjEquiv k i r d J ι hι hι' hJ hJInj hgood₃
              (ωX.presheaf.map (homOfLE h32).op η) := by
          have h1 := localAdjEquiv_res_of_eq_basicOpen k i r d J ι hι hι' hJ hJInj
            W₁.unop.2 hgood₃ g₁ rfl (ωX.presheaf.map (homOfLE hpre).op η)
          refine h1.trans (congrArg _ ?_)
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl
        exact hL.trans hR.symm }
  let HSh : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨H.presheaf, H.isSheaf⟩
  let φAb : ωX.presheaf ⟶ H.presheaf :=
    TopCat.Sheaf.restrictHomEquivHom ωX.presheaf HSh hB αBasis
  have hφBasis (W : ιG) : φAb.app (op (B W)) =
      AddCommGrpCat.ofHom (localAdjEquiv k i r d J ι hι hι' hJ hJInj W.2).toAddMonoidHom :=
    TopCat.Sheaf.extend_hom_app ωX.presheaf HSh hB αBasis W
  let φMod : ωX ⟶ H :=
    ⟨PresheafOfModules.homMk φAb (fun U r_sec m ↦ by
      apply TopCat.Presheaf.IsSheaf.section_ext H.isSheaf
      intro x hxU
      obtain ⟨_, ⟨_, ⟨W, rfl⟩, rfl⟩, hxW, hWU⟩ := hB.exists_subset_of_mem_open hxU U.unop.2
      have hWU' : B W ≤ U.unop := hWU
      refine ⟨B W, hWU', hxW, ?_⟩
      let r' : Γ(X, U.unop) := r_sec
      let m' : Γ(ωX, U.unop) := m
      change H.presheaf.map (homOfLE hWU').op (φAb.app (op U.unop) (r' • m')) =
        H.presheaf.map (homOfLE hWU').op (r' • φAb.app (op U.unop) m')
      have hnat (z : Γ(ωX, U.unop)) :
          H.presheaf.map (homOfLE hWU').op (φAb.app (op U.unop) z) =
            φAb.app (op (B W)) (ωX.presheaf.map (homOfLE hWU').op z) :=
        (ConcreteCategory.congr_hom (φAb.naturality (homOfLE hWU').op) z).symm
      rw [hnat, ωX.map_smul (homOfLE hWU') r' m', H.map_smul (homOfLE hWU') r' _, hnat, hφBasis W]
      exact (localAdjEquiv k i r d J ι hι hι' hJ hJInj W.2).map_smul _ _)⟩
  have _ : IsIso φMod := Scheme.Modules.Hom.isIso_of_isBasis φMod hB fun W ↦ by
    have hbij : Function.Bijective (φMod.app (B W)) := by
      change Function.Bijective (φAb.app (op (B W)))
      rw [hφBasis W]
      exact (localAdjEquiv k i r d J ι hι hι' hJ hJInj W.2).bijective
    exact (ConcreteCategory.isIso_iff_bijective (φMod.app (B W))).mpr hbij
  exact asIso φMod

end Gluing

end AlgebraicGeometry.KoszulAdjunction

end
