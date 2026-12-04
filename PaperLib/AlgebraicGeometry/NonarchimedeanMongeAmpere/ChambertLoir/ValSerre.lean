module

public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveFiniteness
public import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValVanishing

import PaperLib.AlgebraicGeometry.Modules.Nakayama.Fiber
import PaperLib.AlgebraicGeometry.Modules.Nakayama.LocallyFree
import PaperLib.AlgebraicGeometry.Modules.Nakayama.Vanishing
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Serre Vanishing over Valuation Domains and Diagonal Positivity of `valSnapperSheaf`

Proves under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`):
1. `serre_vanishing_projSpace_valuation`, `serre_vanishing_of_isVeryAmple_valuation`:
   Serre vanishing for coherent sheaves on `ℙ^n_R` and on projective flat `R`-schemes
   over an arbitrary valuation domain `R`.
2. `exists_isVeryAmple_of_isProjectiveOver`, `exists_tensor_npow_isVeryAmple`:
   existence of very ample sheaves on projective `R`-schemes and global-generation /
   very-ampleness of high twists `L ⊗ ℋ^{⊗ m}` on projective flat `R`-schemes over `R`.
3. `valSnapperSheaf_nonneg_of_isVeryAmple`, `valSnapperSheaf_nonneg_of_isGloballyGenerated`:
   nonnegativity of diagonal `valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ)` for every coherent
   base-torsion sheaf `𝒬` on an integral projective flat `Spec K°`-model `𝒳` of generic-fiber
   dimension `d`, whenever `ℋ` is very ample over `K°` or globally generated on `𝒳`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing
open scoped BigOperators ZeroObject

namespace AlgebraicGeometry.ValSerre

section ProjSerreVanishing

private lemma iSup_projChart_basicOpen_eq_top (R : Type u) [CommRing R] (n : ℕ) :
    ⨆ j : Fin (n + 1), Proj.basicOpen (projGrading R n) (projCoord (R := R) n j) = ⊤ := by
  simpa only [← projChart_def] using iSup_projChart_eq_top (R := R) n

private lemma mk_twistingSheaf_nat (R : Type u) [CommRing R] (n m : ℕ) :
    LineBundleClass.mk
        (⟨Proj.twistingSheaf (projGrading R n) (m : ℤ),
          TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) (m : ℤ)⟩ :
          InvertibleSheaf (projSpace R n)) =
      (LineBundleClass.mk
        (⟨Proj.twistingSheaf (projGrading R n) (1 : ℤ),
          TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) 1⟩ :
          InvertibleSheaf (projSpace R n))) ^ m := by
  rw [← zpow_natCast]
  exact Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun j : ULift.{u} (Fin (n + 1)) ↦ projCoord (R := R) n j.down)
    (fun j ↦ projCoord_mem (R := R) n j.down)
    (Equiv.ulift.iSup_comp.trans (iSup_projChart_basicOpen_eq_top R n)) (m : ℤ)

private lemma isCoherent_twistingSheaf_projSpace_val (R : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] {n : ℕ} (m : ℤ) :
    Scheme.Modules.IsCoherent (M := (Proj.twistingSheaf (projGrading R n) m :
      (projSpace R n).Modules)) := by
  have _ : (projSpace R n).IsOkaCoherent := isOkaCoherent_projSpace R n
  let M : (projSpace R n).Modules := Proj.twistingSheaf (projGrading R n) m
  have _ : TauCeti.SheafOfModules.IsInvertible (R := (projSpace R n).ringCatSheaf) M :=
    TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) m
  have _ : M.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M)
  exact inferInstance

private noncomputable def additiveMapBiprod {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive] (A B : C) : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc, Category.comp_id, biprod.inl_desc_assoc, biprod.lift_fst]
        rw [← F.map_comp, biprod.inl_fst, F.map_id, biprod.inl_fst]
      · simp only [Category.assoc, Category.comp_id, biprod.inl_desc_assoc, biprod.lift_snd]
        rw [← F.map_comp, biprod.inl_snd, F.map_zero, biprod.inl_snd]
    · apply biprod.hom_ext
      · simp only [Category.assoc, Category.comp_id, biprod.inr_desc_assoc, biprod.lift_fst]
        rw [← F.map_comp, biprod.inr_fst, F.map_zero, biprod.inr_fst]
      · simp only [Category.assoc, Category.comp_id, biprod.inr_desc_assoc, biprod.lift_snd]
        rw [← F.map_comp, biprod.inr_snd, F.map_id, biprod.inr_snd]

private noncomputable def finPowerSheafTensorRightIso {X : Scheme.{u}}
    (A : X.Modules) (L : InvertibleSheaf X) :
    ∀ r : ℕ, finPowerSheaf A r ⊗ L.obj ≅ finPowerSheaf (A ⊗ L.obj) r
  | 0 =>
    let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    (tensorRight L.obj).mapIso (eqToIso (finPowerSheaf_zero A)) ≪≫
      ((tensorRight L.obj).map_isZero (isZero_zero X.Modules)).isoZero ≪≫
      (isZero_zero X.Modules).isoZero.symm ≪≫
      (eqToIso (finPowerSheaf_zero (A ⊗ L.obj))).symm
  | r + 1 =>
    let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    (tensorRight L.obj).mapIso (eqToIso (finPowerSheaf_succ A r)) ≪≫
      additiveMapBiprod (tensorRight L.obj) A (finPowerSheaf A r) ≪≫
      biprod.mapIso (Iso.refl (A ⊗ L.obj)) (finPowerSheafTensorRightIso A L r) ≪≫
      (eqToIso (finPowerSheaf_succ (A ⊗ L.obj) r)).symm

private noncomputable def finPowerSheafMapIso {X : Scheme.{u}}
    {F₁ F₂ : X.Modules} (e : F₁ ≅ F₂) :
    ∀ r : ℕ, finPowerSheaf F₁ r ≅ finPowerSheaf F₂ r
  | 0 => eqToIso (finPowerSheaf_zero F₁) ≪≫ (eqToIso (finPowerSheaf_zero F₂)).symm
  | r + 1 =>
    eqToIso (finPowerSheaf_succ F₁ r) ≪≫
      biprod.mapIso e (finPowerSheafMapIso e r) ≪≫
      (eqToIso (finPowerSheaf_succ F₂ r)).symm

private lemma subsingleton_cohomology_finPowerSheaf {X : Scheme.{u}} (F : X.Modules) (q : ℕ)
    (hF : Subsingleton (Scheme.Modules.Cohomology F q)) :
    ∀ r : ℕ, Subsingleton (Scheme.Modules.Cohomology (finPowerSheaf F r) q)
  | 0 => by
    rw [finPowerSheaf_zero]
    exact AddCommGrpCat.subsingleton_of_isZero
      ((Scheme.Modules.cohomologyFunctor X q).map_isZero (isZero_zero X.Modules))
  | r + 1 => by
    rw [finPowerSheaf_succ]
    have hprev := subsingleton_cohomology_finPowerSheaf F q hF r
    exact @ProperFiniteness.subsingleton_cohomology_X₂ _ _
      (biprod_shortExact F (finPowerSheaf F r)) q hF hprev

/-- **Serre vanishing on `ℙ^n_R` over a valuation domain**: for any valuation domain `R` and
coherent sheaf `F` on `ℙ^n_R`, there exists `d₀ : ℕ` such that
`H^q(ℙ^n_R, F ⊗ 𝒪(d)) = 0` for all `d ≥ d₀` and `q > 0`. -/
theorem serre_vanishing_projSpace_valuation (R : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] {n : ℕ} (F : (projSpace R n).Modules) [F.IsCoherent] :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ, 0 < q →
      Subsingleton (Scheme.Modules.Cohomology
        (F ⊗ Proj.twistingSheaf (projGrading R n) (d : ℤ)) q) := by
  have _ : (projSpace R n).IsOkaCoherent := isOkaCoherent_projSpace R n
  have hdesc : ∀ k : ℕ, ∀ (F : (projSpace R n).Modules) [F.IsCoherent],
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ, 0 < q → n + 1 ≤ q + k →
        Subsingleton (Scheme.Modules.Cohomology
          (F ⊗ Proj.twistingSheaf (projGrading R n) (d : ℤ)) q) := by
    intro k
    induction k with
    | zero =>
      intro F _
      refine ⟨0, fun d _ q _ hq ↦ ?_⟩
      exact (Pi.basisFun R (Fin (n + 1))).subsingleton_cohomology_proj_of_card_le
        (F ⊗ Proj.twistingSheaf (projGrading R n) (d : ℤ)) q (by simpa using hq)
    | succ k ih =>
      intro F _
      obtain ⟨m, r, π, hEpi⟩ :=
        exists_epi_finPowerSheaf_twistingSheaf_neg (R := R) n F
      let A := finPowerSheaf (Proj.twistingSheaf (projGrading R n) (-(m : ℤ))) r
      have _ : (Proj.twistingSheaf (projGrading R n) (-(m : ℤ))).IsCoherent :=
        isCoherent_twistingSheaf_projSpace_val R (-(m : ℤ))
      have _ : A.IsCoherent := isCoherent_finPowerSheaf _ r
      let S : ShortComplex (projSpace R n).Modules :=
        ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel π)
          mono_f := inferInstance
          epi_g := hEpi }
      have _ : (kernel π).IsCoherent := Scheme.Modules.instIsCoherentKernel π
      obtain ⟨d₁, hd₁⟩ := ih (kernel π)
      refine ⟨max d₁ m, fun d hd q hqpos hqbound ↦ ?_⟩
      let Od : InvertibleSheaf (projSpace R n) :=
        ⟨Proj.twistingSheaf (projGrading R n) (d : ℤ),
          TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) (d : ℤ)⟩
      have hSd : (S.map (tensorRight Od.obj)).ShortExact :=
        ProperFiniteness.shortExact_map_tensorRight_invertible Od hS
      have hK_van : Subsingleton (Scheme.Modules.Cohomology ((kernel π) ⊗ Od.obj) (q + 1)) :=
        hd₁ d ((le_max_left d₁ m).trans hd) (q + 1) (Nat.succ_pos q) (by omega)
      let Om : InvertibleSheaf (projSpace R n) :=
        ⟨Proj.twistingSheaf (projGrading R n) (-(m : ℤ)),
          TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) (-(m : ℤ))⟩
      have hO_iso :
          Proj.twistingSheaf (projGrading R n) (-(m : ℤ)) ⊗ Od.obj ≅
          Proj.twistingSheaf (projGrading R n) (-(m : ℤ) + (d : ℤ)) :=
        (InvertibleSheaf.tensorProductObjIso Om Od).symm ≪≫
          Scheme.Modules.isoOfSheafIso (projSpace R n)
            (eqToIso (InvertibleSheaf.tensorProduct_obj Om Od) ≪≫
              Proj.twistingSheaf.tensorProductIso
                (projCoord (R := R) n) (projCoord_mem (R := R) n)
                (iSup_projChart_basicOpen_eq_top R n) (-(m : ℤ)) (d : ℤ))
      have hO_van :
          Subsingleton (Scheme.Modules.Cohomology
            (Proj.twistingSheaf (projGrading R n) (-(m : ℤ)) ⊗ Od.obj) q) := by
        rw [ProperFiniteness.subsingleton_cohomology_iff_of_iso hO_iso q]
        have hm_le : m ≤ d := (le_max_right d₁ m).trans hd
        have hlt : -(Fintype.card (Fin (n + 1)) : ℤ) < -(m : ℤ) + (d : ℤ) := by
          simp only [Fintype.card_fin]
          omega
        exact (Pi.basisFun R (Fin (n + 1))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          hlt hqpos
      have hA_van : Subsingleton (Scheme.Modules.Cohomology (A ⊗ Od.obj) q) := by
        rw [ProperFiniteness.subsingleton_cohomology_iff_of_iso
          (finPowerSheafTensorRightIso _ Od r) q]
        exact @subsingleton_cohomology_finPowerSheaf _ _ q hO_van r
      exact @ProperFiniteness.subsingleton_cohomology_X₃ _ _ hSd q hA_van hK_van
  obtain ⟨d₀, hd₀⟩ := hdesc n F
  exact ⟨d₀, fun d hd q hq ↦ hd₀ d hd q hq (by omega)⟩

private lemma isCoherent_pushforward_closedImmersion_projSpace {R : Type u} [CommRing R]
    [IsDomain R] [ValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [X.IsProjectiveOver R] [Flat (X ↘ Spec (.of R))] (n : ℕ)
    (i : X ⟶ projSpace R n) [IsClosedImmersion i]
    [i.IsOver (Spec (.of R))] (M : X.Modules) [M.IsCoherent] :
    ((Scheme.Modules.pushforward i).obj M).IsCoherent := by
  have _ : X.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : M.IsQuasicoherent := inferInstance
  have _ : IsFinite i := inferInstance
  have _ : ((Scheme.Modules.pushforward i).obj M).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward M i
  refine Scheme.Modules.isCoherent_of_isCoherent_sections _ fun U hU ↦ ?_
  let P := projSpace R n
  let V : X.Opens := i ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage i
  have _ : Module.IsCoherent Γ(X, V) Γ(M, V) := M.isCoherent_sections_of_isAffineOpen V hV
  have _ : IsProper (P ↘ Spec (.of R)) := inferInstance
  have _ : IsProper (X ↘ Spec (.of R)) := inferInstance
  let φP : CommRingCat.of R ⟶ Γ(P, U) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (P ↘ Spec (.of R)).appLE ⊤ U (by simp)
  let φX : CommRingCat.of R ⟶ Γ(X, V) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ V (by simp)
  have hspec_eq : ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of R))] (W : Y.Opens) (hW : IsAffineOpen W),
      Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ W (by simp)) =
      ((hW.fromSpec ≫ (Y ↘ Spec (.of R))) ≫ (Spec (.of R)).isoSpec.hom) ≫
        Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
    intro Y _ W hW
    have h1 : Spec.map ((Y ↘ Spec (.of R)).appLE ⊤ W (by simp)) ≫
        (isAffineOpen_top (Spec (.of R))).fromSpec = hW.fromSpec ≫ (Y ↘ Spec (.of R)) :=
      IsAffineOpen.SpecMap_appLE_fromSpec (Y ↘ Spec (.of R))
        (isAffineOpen_top (Spec (.of R))) hW (by simp)
    have h2 : Spec.map ((Y ↘ Spec (.of R)).appLE ⊤ W (by simp)) =
        (hW.fromSpec ≫ (Y ↘ Spec (.of R))) ≫ (Spec (.of R)).isoSpec.hom := by
      rw [← h1, IsAffineOpen.fromSpec_top, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Spec.map_comp, ← h2]
  have hP_ft : φP.hom.FiniteType := by
    have hSpec : LocallyOfFiniteType (Spec.map φP) := by
      rw [hspec_eq U hU]
      have _ : LocallyOfFiniteType (P ↘ Spec (.of R)) := inferInstance
      have _ : LocallyOfFiniteType hU.fromSpec := inferInstance
      infer_instance
    rwa [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})]
  have hX_ft : φX.hom.FiniteType := by
    have hSpec : LocallyOfFiniteType (Spec.map φX) := by
      rw [hspec_eq V hV]
      have _ : LocallyOfFiniteType (X ↘ Spec (.of R)) := inferInstance
      have _ : LocallyOfFiniteType hV.fromSpec := inferInstance
      infer_instance
    rwa [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})]
  have hX_fl : φX.hom.Flat := by
    have hSpec : Flat (Spec.map φX) := by
      rw [hspec_eq V hV]
      have _ : Flat (hV.fromSpec ≫ (X ↘ Spec (.of R))) :=
        MorphismProperty.comp_mem @Flat hV.fromSpec (X ↘ Spec (.of R)) inferInstance ‹_›
      exact MorphismProperty.comp_mem @Flat _ _
        (MorphismProperty.comp_mem @Flat _ _ ‹_› inferInstance) inferInstance
    rwa [← HasRingHomProperty.Spec_iff (P := @Flat.{u})]
  have hX_fp : φX.hom.FinitePresentation := by
    let _ : Algebra R Γ(X, V) := φX.hom.toAlgebra
    have _ : Algebra.FiniteType R Γ(X, V) := hX_ft
    have _ : Module.Flat R Γ(X, V) := RingHom.flat_algebraMap_iff.mp hX_fl
    exact ValuationRing.finitePresentation_of_finiteType_of_flat (R := R) (B := Γ(X, V))
  have hcomp : φP ≫ i.app U = φX := by
    dsimp only [φP, φX]
    rw [Category.assoc]
    congr 1
    have h1 : (P ↘ Spec (.of R)).appLE ⊤ U (by simp) ≫ i.app U =
        (i ≫ (P ↘ Spec (.of R))).appLE ⊤ V (by simp) := by
      rw [i.app_eq_appLE]
      exact Scheme.Hom.appLE_comp_appLE i (P ↘ Spec (.of R)) ⊤ U V
        (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) le_rfl
    rw [h1, CategoryTheory.comp_over i (Spec (.of R))]
  have hi_fp : (i.app U).hom.FinitePresentation := by
    have hcomp' : (i.app U).hom.comp φP.hom = φX.hom := by
      rw [← CommRingCat.hom_comp, hcomp]
    exact RingHom.FinitePresentation.of_comp_finiteType φP.hom (hcomp'.symm ▸ hX_fp) hP_ft
  let _ : Algebra Γ(P, U) Γ(X, V) := (i.app U).hom.toAlgebra
  have hsurj : Function.Surjective (algebraMap Γ(P, U) Γ(X, V)) := i.app_surjective U hU
  have hker_fg : (RingHom.ker (Algebra.ofId Γ(P, U) Γ(X, V)).toRingHom).FG := by
    have _ : Algebra.FinitePresentation Γ(P, U) Γ(X, V) := hi_fp
    exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId Γ(P, U) Γ(X, V)) hsurj
  let eAlg : (Γ(P, U) ⧸ RingHom.ker (Algebra.ofId Γ(P, U) Γ(X, V)).toRingHom) ≃ₐ[Γ(P, U)]
      Γ(X, V) := Ideal.quotientKerAlgEquivOfSurjective hsurj
  have _ : Module.FinitePresentation Γ(P, U)
      (Γ(P, U) ⧸ RingHom.ker (Algebra.ofId Γ(P, U) Γ(X, V)).toRingHom) :=
    Module.FinitePresentation.quotient hker_fg
  have _ : Module.FinitePresentation Γ(P, U) Γ(X, V) :=
    Module.FinitePresentation.of_equiv eAlg.toLinearEquiv
  let _ : Module Γ(P, U) Γ(M, V) := Module.compHom Γ(M, V) (algebraMap Γ(P, U) Γ(X, V))
  have _ : IsScalarTower Γ(P, U) Γ(X, V) Γ(M, V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : Module.IsCoherent Γ(P, U) Γ(M, V) :=
    (Module.isCoherent_iff_of_surjective hsurj).mp inferInstance
  let eSec : Γ(M, V) ≃ₗ[Γ(P, U)] Γ((Scheme.Modules.pushforward i).obj M, U) :=
    { AddEquiv.refl _ with
      map_smul' := fun r x ↦ rfl }
  exact Module.IsCoherent.of_equiv eSec

private lemma exists_projSpace_embedding_of_isVeryAmple {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    {H : InvertibleSheaf X} (hH : H.IsVeryAmple R) :
    ∃ (n : ℕ) (i : X ⟶ projSpace R n) (_ : IsClosedImmersion i)
      (_ : i.IsOver (Spec (.of R))),
      LineBundleClass.mk H = LineBundleClass.pullback i (LineBundleClass.mk
        ⟨Proj.twistingSheaf (projGrading R n) (1 : ℤ),
          TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) 1⟩) := by
  obtain ⟨n, i₀, _, _, ⟨e₀⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion R).mp hH
  let eSym := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  have _ : IsClosedImmersion eSym.inv := inferInstance
  let i : X ⟶ projSpace R n := i₀ ≫ eSym.inv
  have _ : IsClosedImmersion i := inferInstance
  have he_over : eSym.inv ≫ (projSpace R n ↘ Spec (.of R)) =
      (projectiveSpace R n ↘ Spec (.of R)) := by
    have hhom : eSym.hom ≫ (projectiveSpace R n ↘ Spec (.of R)) =
        (projSpace R n ↘ Spec (.of R)) := CategoryTheory.comp_over eSym.hom (Spec (.of R))
    rw [← hhom, ← Category.assoc, eSym.inv_hom_id, Category.id_comp]
  have hi_over : i.IsOver (Spec (.of R)) := by
    refine ⟨?_⟩
    change (i₀ ≫ eSym.inv) ≫ (projSpace R n ↘ Spec (.of R)) = _
    rw [Category.assoc, he_over, CategoryTheory.comp_over i₀ (Spec (.of R))]
  let O1_proj : InvertibleSheaf (projSpace R n) :=
    ⟨Proj.twistingSheaf (projGrading R n) (1 : ℤ),
      TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) 1⟩
  have hH_mk :
      LineBundleClass.mk H = LineBundleClass.pullback i (LineBundleClass.mk O1_proj) := by
    have he0 : LineBundleClass.mk H =
        LineBundleClass.pullback i₀ (LineBundleClass.mk (projectiveSpaceTwistingOne R n)) := by
      rw [LineBundleClass.pullback_mk]
      exact LineBundleClass.mk_eq_mk_iff.mpr ⟨e₀⟩
    have he1 : LineBundleClass.mk (projectiveSpaceTwistingOne R n) =
        LineBundleClass.pullback eSym.inv (LineBundleClass.mk O1_proj) := by
      rw [projectiveSpaceTwistingOne_def, LineBundleClass.pullback_mk]
      rfl
    rw [he0, he1]
    simp only [i, LineBundleClass.pullback_comp]
  exact ⟨n, i, inferInstance, hi_over, hH_mk⟩

/-- **Serre vanishing for any very ample sheaf over a valuation domain**: if `X` is projective flat
over a valuation domain `R`, `M` is coherent on `X`, and `ℋ` is very ample over `R`, then
`H^q(X, M ⊗ ℋ^{⊗ m}) = 0` for all `m ≫ 0` and all `q > 0`. -/
theorem serre_vanishing_of_isVeryAmple_valuation (R : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    [Flat (X ↘ Spec (.of R))] (M : X.Modules) [M.IsCoherent] (ℋ : InvertibleSheaf X)
    (hℋ : ℋ.IsVeryAmple R) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Scheme.Modules.Cohomology (M ⊗ (ℋ.npow m).obj) q) := by
  obtain ⟨n, i, _, _, hH_mk⟩ := exists_projSpace_embedding_of_isVeryAmple hℋ
  let F := (Scheme.Modules.pushforward i).obj M
  have _ : F.IsCoherent := isCoherent_pushforward_closedImmersion_projSpace n i M
  obtain ⟨m₀, hm₀⟩ := serre_vanishing_projSpace_valuation R F
  refine ⟨m₀, fun m hm q hq ↦ ?_⟩
  let Om_proj : InvertibleSheaf (projSpace R n) :=
    ⟨Proj.twistingSheaf (projGrading R n) (m : ℤ),
      TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) (m : ℤ)⟩
  have hHm_mk :
      LineBundleClass.mk (ℋ.npow m) =
        LineBundleClass.mk ((InvertibleSheaf.pullback i).obj Om_proj) := by
    rw [InvertibleSheaf.mk_npow, hH_mk, ← LineBundleClass.pullbackHom_apply, ← map_pow,
      LineBundleClass.pullbackHom_apply, ← mk_twistingSheaf_nat R n m,
      LineBundleClass.pullback_mk]
  obtain ⟨eHm⟩ := LineBundleClass.mk_eq_mk_iff.mp hHm_mk
  have eF :
      M ⊗ (Scheme.Modules.pullback i).obj Om_proj.obj ≅ M ⊗ (ℋ.npow m).obj :=
    (tensorLeft M).mapIso (eqToIso (InvertibleSheaf.pullback_obj_obj i Om_proj)).symm ≪≫
      (tensorLeft M).mapIso eHm.symm
  have hproj :
      F ⊗ Om_proj.obj ≅
        (Scheme.Modules.pushforward i).obj (M ⊗ (Scheme.Modules.pullback i).obj Om_proj.obj) :=
    ProperFiniteness.pushforwardTensorInvertibleIso i M Om_proj
  have hvan : Subsingleton (Scheme.Modules.Cohomology (F ⊗ Om_proj.obj) q) :=
    hm₀ m hm q hq
  have hvan2 : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pushforward i).obj (M ⊗ (Scheme.Modules.pullback i).obj Om_proj.obj)) q) :=
    (ProperFiniteness.subsingleton_cohomology_iff_of_iso hproj q).mp hvan
  have hcmp := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso i
    (M ⊗ (Scheme.Modules.pullback i).obj Om_proj.obj) q
  have hvan3 : Subsingleton (Scheme.Modules.Cohomology
      (M ⊗ (Scheme.Modules.pullback i).obj Om_proj.obj) q) :=
    @Equiv.subsingleton _ _ hcmp.symm.addCommGroupIsoToAddEquiv.toEquiv hvan2
  exact (ProperFiniteness.subsingleton_cohomology_iff_of_iso eF q).mp hvan3

end ProjSerreVanishing

section VeryAmpleExistenceAndTwists

/-- Every projective `R`-scheme admits a very ample invertible sheaf over `R`. -/
theorem exists_isVeryAmple_of_isProjectiveOver (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ H : InvertibleSheaf X, H.IsVeryAmple R := by
  obtain ⟨n, i₀, _, _⟩ := exists_closedImmersion_projSpace (R := R) (X := X)
  let eP := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  let i : X ⟶ projectiveSpace R n := i₀ ≫ eP.hom
  have _ : IsClosedImmersion i := inferInstance
  have _ : i.IsOver (Spec (.of R)) := inferInstance
  let H : InvertibleSheaf X :=
    (InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)
  exact ⟨H, (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion R).mpr
    ⟨n, i, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩⟩

private noncomputable def myFinPower {X : Scheme.{u}} (F : X.Modules) : ℕ → X.Modules
  | 0 => 0
  | r + 1 => F ⊞ myFinPower F r

private noncomputable def finPowerIsoMyFinPower {X : Scheme.{u}} (F : X.Modules) :
    ∀ r : ℕ, finPowerSheaf F r ≅ myFinPower F r
  | 0 => eqToIso (finPowerSheaf_zero F)
  | r + 1 => eqToIso (finPowerSheaf_succ F r) ≪≫
      biprod.mapIso (Iso.refl F) (finPowerIsoMyFinPower F r)

private noncomputable def myFinPowerUnitSec {X : Scheme.{u}} (G : InvertibleSheaf X) :
    (r : ℕ) → (myFinPower (𝟙_ X.Modules) r ⟶ G.obj) → Fin r → Γ(G.obj, ⊤)
  | 0, _ => Fin.elim0
  | r + 1, π =>
    Fin.cons ((biprod.inl ≫ π).app ⊤ (1 : Γ(X, ⊤)))
      (myFinPowerUnitSec G r (biprod.inr ≫ π))

private lemma range_stalkMap_le_span_myFinPowerUnitSec {X : Scheme.{u}} (x : X)
    (G : InvertibleSheaf X) :
    ∀ (r : ℕ) (π : myFinPower (𝟙_ X.Modules) r ⟶ G.obj)
      (a : (myFinPower (𝟙_ X.Modules) r).presheaf.stalk x),
      Scheme.Modules.stalkMap π x a ∈
        Submodule.span (X.presheaf.stalk x)
          (Set.range fun j : Fin r ↦
            G.obj.presheaf.germ ⊤ x (Opens.mem_top x) (myFinPowerUnitSec G r π j))
  | 0, π, a => by
    have hsub : Subsingleton ((0 : X.Modules).presheaf.stalk x) :=
      AddCommGrpCat.subsingleton_of_isZero
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map_isZero
          ((Scheme.Modules.toPresheaf X).map_isZero (isZero_zero X.Modules)))
    have ha0 : a = 0 := @Subsingleton.elim _ hsub a 0
    rw [ha0, map_zero]
    exact Submodule.zero_mem _
  | r + 1, π, a => by
    let F := myFinPower (𝟙_ X.Modules) r
    let S := (𝟙_ X.Modules) ⊞ F
    let πS : S ⟶ G.obj := π
    let a' : S.presheaf.stalk x := a
    have ha_eq :
        a' =
          Scheme.Modules.stalkMap (biprod.inl : 𝟙_ X.Modules ⟶ S) x
            (Scheme.Modules.stalkMap (biprod.fst : S ⟶ 𝟙_ X.Modules) x a') +
          Scheme.Modules.stalkMap (biprod.inr : F ⟶ S) x
            (Scheme.Modules.stalkMap (biprod.snd : S ⟶ F) x a') := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← Scheme.Modules.stalkMap_comp, ← Scheme.Modules.stalkMap_comp,
        ← LinearMap.add_apply, ← Scheme.Modules.stalkMap_add,
        biprod.total, Scheme.Modules.stalkMap_id, LinearMap.id_apply]
    have hpi_a :
        Scheme.Modules.stalkMap πS x a' =
          Scheme.Modules.stalkMap (biprod.inl ≫ πS) x
            (Scheme.Modules.stalkMap (biprod.fst : S ⟶ 𝟙_ X.Modules) x a') +
          Scheme.Modules.stalkMap (biprod.inr ≫ πS) x
            (Scheme.Modules.stalkMap (biprod.snd : S ⟶ F) x a') := by
      have h1 := congrArg (Scheme.Modules.stalkMap πS x) ha_eq
      have hL :
          Scheme.Modules.stalkMap πS x
            (Scheme.Modules.stalkMap (biprod.inl : 𝟙_ X.Modules ⟶ S) x
              (Scheme.Modules.stalkMap (biprod.fst : S ⟶ 𝟙_ X.Modules) x a')) =
            Scheme.Modules.stalkMap (biprod.inl ≫ πS) x
              (Scheme.Modules.stalkMap (biprod.fst : S ⟶ 𝟙_ X.Modules) x a') := by
        rw [← LinearMap.comp_apply, ← Scheme.Modules.stalkMap_comp]
      have hR :
          Scheme.Modules.stalkMap πS x
            (Scheme.Modules.stalkMap (biprod.inr : F ⟶ S) x
              (Scheme.Modules.stalkMap (biprod.snd : S ⟶ F) x a')) =
            Scheme.Modules.stalkMap (biprod.inr ≫ πS) x
              (Scheme.Modules.stalkMap (biprod.snd : S ⟶ F) x a') := by
        rw [← LinearMap.comp_apply, ← Scheme.Modules.stalkMap_comp]
      rw [map_add, hL, hR] at h1
      exact h1
    change Scheme.Modules.stalkMap πS x a' ∈ _
    rw [hpi_a]
    refine Submodule.add_mem _ ?_ ?_
    · let b0 := Scheme.Modules.stalkMap (biprod.fst : S ⟶ 𝟙_ X.Modules) x a'
      obtain ⟨U, hxU, f, hf_eq⟩ := (𝟙_ X.Modules).presheaf.exists_germ_eq b0
      let oneTop : Γ(𝟙_ X.Modules, ⊤) := (1 : Γ(X, ⊤))
      let fR : Γ(X, U) := f
      have hf : (𝟙_ X.Modules).presheaf.germ U x hxU f =
          (X.presheaf.germ U x hxU fR) •
            (𝟙_ X.Modules).presheaf.germ ⊤ x (Opens.mem_top x) oneTop := by
        have hres := TopCat.Presheaf.germ_res_apply (𝟙_ X.Modules).presheaf
          (homOfLE (le_top : U ≤ ⊤)) x hxU oneTop
        rw [← hres]
        let oneU : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
        have h1 : (𝟙_ X.Modules).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op oneTop = oneU :=
          map_one (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
        have hf1 : f = fR • oneU := (mul_one fR).symm
        rw [h1, hf1, (𝟙_ X.Modules).germ_smul x U hxU fR oneU]
      change Scheme.Modules.stalkMap (biprod.inl ≫ πS) x b0 ∈ _
      rw [← hf_eq, hf, map_smul,
        Scheme.Modules.stalkMap_germ (biprod.inl ≫ πS) ⊤ x (Opens.mem_top x) oneTop]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · have hr := range_stalkMap_le_span_myFinPowerUnitSec x G r (biprod.inr ≫ πS)
        (Scheme.Modules.stalkMap (biprod.snd : S ⟶ F) x a')
      refine Submodule.span_mono ?_ hr
      rintro z ⟨j, rfl⟩
      exact ⟨j.succ, by simp [myFinPowerUnitSec, πS]⟩

private lemma stalk_unit_linearEquiv {X : Scheme.{u}} (x : X) :
    Nonempty
      ((𝟙_ X.Modules).presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Opens.mem_top x) (⊤ : X.Opens).isOpen
  let η : U := ⟨x, hxU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf η
  let _ := (𝟙_ X.Modules).moduleSectionStalk η
  have _ := (𝟙_ X.Modules).isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have _ := (𝟙_ X.Modules).isLocalizedModule_germₗ η hU
  exact ⟨IsLocalizedModule.mapEquiv (hU.primeIdealOf η).asIdeal.primeCompl
    ((𝟙_ X.Modules).germₗ η) (Algebra.linearMap Γ(X, U) (X.presheaf.stalk x))
    (X.presheaf.stalk x) (LinearEquiv.refl Γ(X, U) Γ(X, U))⟩

private lemma isGloballyGenerated_of_epi_finPowerSheaf_unit {X : Scheme.{u}}
    (r : ℕ) (G : InvertibleSheaf X)
    (π : finPowerSheaf (𝟙_ X.Modules) r ⟶ G.obj) (hπ : Epi π) :
    G.IsGloballyGenerated := by
  let π' : myFinPower (𝟙_ X.Modules) r ⟶ G.obj :=
    (finPowerIsoMyFinPower (𝟙_ X.Modules) r).inv ≫ π
  have hπ' : Epi π' := inferInstance
  rw [InvertibleSheaf.isGloballyGenerated_iff]
  intro x
  let sec := myFinPowerUnitSec G r π'
  let R_x := ↥(X.presheaf.stalk x)
  obtain ⟨e1⟩ := stalk_invertible_linearEquiv G x
  obtain ⟨e2⟩ := stalk_unit_linearEquiv x
  let eLin : G.obj.presheaf.stalk x ≃ₗ[R_x] R_x := e1.trans e2
  have hsurj : Function.Surjective (Scheme.Modules.stalkMap π' x) :=
    (Scheme.Modules.epi_iff_forall_surjective_stalkMap π').mp hπ' x
  have hmem : eLin.symm (1 : R_x) ∈ Submodule.span R_x
      (Set.range fun j : Fin r ↦ G.obj.presheaf.germ ⊤ x (Opens.mem_top x) (sec j)) := by
    obtain ⟨a, ha⟩ := hsurj (eLin.symm (1 : R_x))
    rw [← ha]
    exact range_stalkMap_le_span_myFinPowerUnitSec x G r π' a
  have hmem1 : (1 : R_x) ∈ Submodule.span R_x
      (Set.range fun j : Fin r ↦ eLin (G.obj.presheaf.germ ⊤ x (Opens.mem_top x) (sec j))) := by
    have him := Submodule.mem_map_of_mem
      (f := (eLin : G.obj.presheaf.stalk x →ₗ[R_x] R_x)) hmem
    rw [LinearMap.map_span, ← Set.range_comp] at him
    change eLin (eLin.symm (1 : R_x)) ∈ _ at him
    rw [LinearEquiv.apply_symm_apply] at him
    exact him
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem1
  obtain ⟨c, hc⟩ := hmem1
  have hsum_unit :
      IsUnit (∑ j : Fin r,
        c j • eLin (G.obj.presheaf.germ ⊤ x (Opens.mem_top x) (sec j))) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hc
    rw [hc]
    exact isUnit_one
  by_cases hsub : Subsingleton R_x
  · refine ⟨0, ?_⟩
    rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (U := ⊤) (x := x) (Opens.mem_top x),
      Submodule.eq_top_iff']
    intro z
    have h10 : (1 : R_x) = 0 := Subsingleton.elim 1 0
    have hz0 : z = 0 := by rw [← one_smul R_x z, h10, zero_smul]
    rw [hz0]
    exact Submodule.zero_mem _
  · have hex_unit : ∃ j : Fin r,
        IsUnit (c j • eLin (G.obj.presheaf.germ ⊤ x (Opens.mem_top x) (sec j))) := by
      by_contra hnone
      push Not at hnone
      have hmem_max :
          (∑ j : Fin r, c j • eLin (G.obj.presheaf.germ ⊤ x (Opens.mem_top x) (sec j))) ∈
            IsLocalRing.maximalIdeal R_x :=
        Ideal.sum_mem _ fun j _ ↦
          Iff.mpr (IsLocalRing.mem_maximalIdeal _) (mem_nonunits_iff.mpr (hnone j))
      exact (IsLocalRing.notMem_maximalIdeal.mpr hsum_unit) hmem_max
    obtain ⟨j, hj⟩ := hex_unit
    refine ⟨sec j, ?_⟩
    rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (U := ⊤) (x := x) (Opens.mem_top x)]
    let g := eLin (G.obj.presheaf.germ ⊤ x (Opens.mem_top x) (sec j))
    have hj_prod : IsUnit (c j * g) := by
      simpa [smul_eq_mul, g] using hj
    obtain ⟨u, hu⟩ := hj_prod
    have hj_unit : IsUnit g := by
      have h1 : g * (c j * ↑u⁻¹) = 1 :=
        calc
          g * (c j * ↑u⁻¹) = (c j * g) * ↑u⁻¹ := by rw [← mul_assoc, mul_comm _ (c j)]
          _ = (u : R_x) * ↑u⁻¹ := by rw [← hu]
          _ = 1 := u.mul_inv
      have h2 : (c j * ↑u⁻¹) * g = 1 := by rw [mul_comm]; exact h1
      exact ⟨⟨g, c j * ↑u⁻¹, h1, h2⟩, rfl⟩
    obtain ⟨v, hv⟩ := hj_unit
    rw [Submodule.eq_top_iff']
    intro z
    have hz_eq : z =
        (eLin z * ↑v⁻¹) • G.obj.presheaf.germ ⊤ x (Opens.mem_top x) (sec j) := by
      apply eLin.injective
      rw [map_smul, smul_eq_mul]
      change eLin z = (eLin z * ↑v⁻¹) * g
      rw [← hv]
      simp [mul_assoc]
    rw [hz_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private lemma faithful_pushforward_of_isClosedImmersion {X P : Scheme.{u}} (i : X ⟶ P)
    [IsClosedImmersion i] : (Scheme.Modules.pushforward i).Faithful where
  map_injective {M N} f g hfg := by
    ext U s
    obtain ⟨W, hW_open, hW_eq⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
    let V : P.Opens := ⟨W, hW_open⟩
    have hiV : i ⁻¹ᵁ V = U := TopologicalSpace.Opens.ext hW_eq
    have happ := congrArg (fun φ ↦ φ.app V) hfg
    have hnatf := f.mapPresheaf.naturality_apply (eqToHom hiV.symm).op
      ((M.presheaf.map (eqToHom hiV).op) s)
    have hnatg := g.mapPresheaf.naturality_apply (eqToHom hiV.symm).op
      ((M.presheaf.map (eqToHom hiV).op) s)
    have happ_s :
        f.app (i ⁻¹ᵁ V) (M.presheaf.map (eqToHom hiV).op s) =
          g.app (i ⁻¹ᵁ V) (M.presheaf.map (eqToHom hiV).op s) :=
      congrArg (fun ψ ↦ ψ (M.presheaf.map (eqToHom hiV).op s)) happ
    have hcancel :
        N.presheaf.map (eqToHom hiV.symm).op
            (f.app (i ⁻¹ᵁ V) (M.presheaf.map (eqToHom hiV).op s)) =
          N.presheaf.map (eqToHom hiV.symm).op
            (g.app (i ⁻¹ᵁ V) (M.presheaf.map (eqToHom hiV).op s)) :=
      congrArg _ happ_s
    change N.presheaf.map (eqToHom hiV.symm).op
        (f.mapPresheaf.app (op (i ⁻¹ᵁ V)) (M.presheaf.map (eqToHom hiV).op s)) =
      N.presheaf.map (eqToHom hiV.symm).op
        (g.mapPresheaf.app (op (i ⁻¹ᵁ V)) (M.presheaf.map (eqToHom hiV).op s)) at hcancel
    rw [← hnatf, ← hnatg] at hcancel
    simpa [← Functor.map_comp_apply, ← op_comp] using hcancel

private lemma epi_pullback_map_of_epi {X P : Scheme.{u}} (i : X ⟶ P) {A B : P.Modules}
    (π : A ⟶ B) (hπ : Epi π) : Epi ((Scheme.Modules.pullback i).map π) := by
  refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  refine (adj.homEquiv B Z).injective ?_
  rw [← cancel_epi π]
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, hg]

private noncomputable def pullback_finPowerSheaf_unit_iso {X P : Scheme.{u}} (i : X ⟶ P) :
    ∀ r : ℕ,
      (Scheme.Modules.pullback i).obj (finPowerSheaf (𝟙_ P.Modules) r) ≅
        finPowerSheaf (𝟙_ X.Modules) r
  | 0 =>
    (Scheme.Modules.pullback i).mapIso (eqToIso (finPowerSheaf_zero (𝟙_ P.Modules))) ≪≫
      ((Scheme.Modules.pullback i).map_isZero (isZero_zero P.Modules)).isoZero ≪≫
      (isZero_zero X.Modules).isoZero.symm ≪≫
      (eqToIso (finPowerSheaf_zero (𝟙_ X.Modules))).symm
  | r + 1 =>
    (Scheme.Modules.pullback i).mapIso (eqToIso (finPowerSheaf_succ (𝟙_ P.Modules) r)) ≪≫
      additiveMapBiprod (Scheme.Modules.pullback i)
        (𝟙_ P.Modules) (finPowerSheaf (𝟙_ P.Modules) r) ≪≫
      biprod.mapIso (Scheme.Modules.pullbackObjUnitIso i)
        (pullback_finPowerSheaf_unit_iso i r) ≪≫
      (eqToIso (finPowerSheaf_succ (𝟙_ X.Modules) r)).symm

/-- On a projective flat `Spec R`-scheme over a valuation domain `R`, for invertible sheaves
`L, ℋ` with `ℋ` very ample over `R`, `L ⊗ ℋ^{⊗ m}` is globally generated for some
`m : ℕ`. -/
theorem exists_isGloballyGenerated_tensorProduct_npow (R : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    [Flat (X ↘ Spec (.of R))] (L ℋ : InvertibleSheaf X) (hℋ : ℋ.IsVeryAmple R) :
    ∃ m : ℕ, (L.tensorProduct (ℋ.npow m)).IsGloballyGenerated := by
  have _ : X.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  obtain ⟨n, i, _, _, hH_mk⟩ := exists_projSpace_embedding_of_isVeryAmple hℋ
  have _ : L.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := L.obj)
  have _ : L.obj.IsCoherent := inferInstance
  let F := (Scheme.Modules.pushforward i).obj L.obj
  have _ : F.IsCoherent := isCoherent_pushforward_closedImmersion_projSpace n i L.obj
  obtain ⟨m, r, π, hπ⟩ := exists_epi_finPowerSheaf_twistingSheaf_neg (R := R) n F
  let Om_neg : InvertibleSheaf (projSpace R n) :=
    ⟨Proj.twistingSheaf (projGrading R n) (-(m : ℤ)),
      TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) (-(m : ℤ))⟩
  let Om : InvertibleSheaf (projSpace R n) :=
    ⟨Proj.twistingSheaf (projGrading R n) (m : ℤ),
      TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) (m : ℤ)⟩
  have hS : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π)
      mono_f := inferInstance
      epi_g := hπ }
  have hπ_tw : Epi (π ▷ Om.obj) :=
    (ProperFiniteness.shortExact_map_tensorRight_invertible Om hS).epi_g
  have hOm_triv_mk :
      LineBundleClass.mk (Om_neg.tensorProduct Om) =
        LineBundleClass.mk (InvertibleSheaf.trivial (projSpace R n)) := by
    rw [LineBundleClass.mk_tensorProduct]
    have e0 :
        LineBundleClass.mk Om_neg =
          (LineBundleClass.mk
            (⟨Proj.twistingSheaf (projGrading R n) (1 : ℤ),
              TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) 1⟩ :
              InvertibleSheaf (projSpace R n))) ^ (-(m : ℤ)) :=
      Proj.lineBundleClass_twistingSheaf_eq_zpow
        (fun j : ULift.{u} (Fin (n + 1)) ↦ projCoord (R := R) n j.down)
        (fun j ↦ projCoord_mem (R := R) n j.down)
        (Equiv.ulift.iSup_comp.trans (iSup_projChart_basicOpen_eq_top R n)) (-(m : ℤ))
    have e1 :
        LineBundleClass.mk Om =
          (LineBundleClass.mk
            (⟨Proj.twistingSheaf (projGrading R n) (1 : ℤ),
              TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) 1⟩ :
              InvertibleSheaf (projSpace R n))) ^ (m : ℤ) :=
      Proj.lineBundleClass_twistingSheaf_eq_zpow
        (fun j : ULift.{u} (Fin (n + 1)) ↦ projCoord (R := R) n j.down)
        (fun j ↦ projCoord_mem (R := R) n j.down)
        (Equiv.ulift.iSup_comp.trans (iSup_projChart_basicOpen_eq_top R n)) (m : ℤ)
    rw [e0, e1, ← zpow_add, neg_add_cancel, zpow_zero, LineBundleClass.mk_trivial]
  obtain ⟨eOm_triv⟩ := LineBundleClass.mk_eq_mk_iff.mp hOm_triv_mk
  have eOm_unit : Om_neg.obj ⊗ Om.obj ≅ 𝟙_ (projSpace R n).Modules :=
    (InvertibleSheaf.tensorProductObjIso Om_neg Om).symm ≪≫ eOm_triv ≪≫
      InvertibleSheaf.trivialObjIsoUnit (projSpace R n)
  let π₁ : finPowerSheaf (𝟙_ (projSpace R n).Modules) r ⟶ F ⊗ Om.obj :=
    (finPowerSheafMapIso eOm_unit.symm r).hom ≫
      (finPowerSheafTensorRightIso Om_neg.obj Om r).inv ≫ (π ▷ Om.obj)
  have hπ₁ : Epi π₁ := inferInstance
  have hπ₂ : Epi ((Scheme.Modules.pullback i).map π₁) :=
    epi_pullback_map_of_epi i π₁ hπ₁
  have _ : (Scheme.Modules.pushforward i).Faithful :=
    faithful_pushforward_of_isClosedImmersion i
  have hcounit : Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app L.obj) :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).counit_epi_of_R_faithful L.obj
  let Om_pb : InvertibleSheaf X := (InvertibleSheaf.pullback i).obj Om
  have hS_counit :
      (ShortComplex.mk
        (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app L.obj))
        ((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app L.obj)
        (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
      mono_f := inferInstance
      epi_g := hcounit }
  have _ :
      Epi (((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app L.obj) ▷ Om_pb.obj) :=
    (ProperFiniteness.shortExact_map_tensorRight_invertible Om_pb hS_counit).epi_g
  have hHm_mk : LineBundleClass.mk Om_pb = LineBundleClass.mk (ℋ.npow m) := by
    dsimp only [Om_pb]
    rw [← LineBundleClass.pullback_mk, mk_twistingSheaf_nat R n m,
      ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
      ← hH_mk, InvertibleSheaf.mk_npow]
  obtain ⟨eHm⟩ := LineBundleClass.mk_eq_mk_iff.mp hHm_mk
  let eTarget :
      (Scheme.Modules.pullback i).obj (F ⊗ Om.obj) ⟶ (L.tensorProduct (ℋ.npow m)).obj :=
    Functor.OplaxMonoidal.δ (Scheme.Modules.pullback i) F Om.obj ≫
      (((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app L.obj) ▷ Om_pb.obj) ≫
      (L.obj ◁ eHm.hom) ≫
      (InvertibleSheaf.tensorProductObjIso L (ℋ.npow m)).inv
  have hEpi1 : Epi (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback i) F Om.obj) :=
    inferInstance
  have hEpi2 :
      Epi (((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app L.obj) ▷ Om_pb.obj) :=
    inferInstance
  have hEpi3 : Epi (L.obj ◁ eHm.hom) := inferInstance
  have hEpi4 : Epi (InvertibleSheaf.tensorProductObjIso L (ℋ.npow m)).inv := inferInstance
  let compEpi :
      ∀ {A B C : X.Modules} {f : A ⟶ B} {g : B ⟶ C}, Epi f → Epi g → Epi (f ≫ g) :=
    fun {_ _ _ f g} _ _ ↦ epi_comp f g
  have hEpi34 : Epi ((L.obj ◁ eHm.hom) ≫
      (InvertibleSheaf.tensorProductObjIso L (ℋ.npow m)).inv) :=
    compEpi hEpi3 hEpi4
  have hEpi234 : Epi ((((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app L.obj) ▷
      Om_pb.obj) ≫
      (L.obj ◁ eHm.hom) ≫ (InvertibleSheaf.tensorProductObjIso L (ℋ.npow m)).inv) :=
    compEpi hEpi2 hEpi34
  have _ : Epi eTarget := by
    dsimp only [eTarget]
    exact compEpi hEpi1 hEpi234
  let π_final : finPowerSheaf (𝟙_ X.Modules) r ⟶ (L.tensorProduct (ℋ.npow m)).obj :=
    (pullback_finPowerSheaf_unit_iso i r).inv ≫ (Scheme.Modules.pullback i).map π₁ ≫ eTarget
  have hπ_final : Epi π_final := by dsimp only [π_final]; exact inferInstance
  exact ⟨m, isGloballyGenerated_of_epi_finPowerSheaf_unit r (L.tensorProduct (ℋ.npow m))
    π_final hπ_final⟩

/-- On a projective flat `Spec R`-scheme over a valuation domain `R`, for invertible sheaves
`L, ℋ` with `ℋ` very ample over `R`, `L ⊗ ℋ^{⊗ m}` is very ample over `R` for some
`m ≥ 1`. -/
theorem exists_tensor_npow_isVeryAmple (R : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    [Flat (X ↘ Spec (.of R))] (L ℋ : InvertibleSheaf X) (hℋ : ℋ.IsVeryAmple R) :
    ∃ m : ℕ, 0 < m ∧ (L.tensorProduct (ℋ.npow m)).IsVeryAmple R := by
  obtain ⟨m, hm_gg⟩ := exists_isGloballyGenerated_tensorProduct_npow R L ℋ hℋ
  have _ : CompactSpace X :=
    QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have hva : (ℋ.tensorProduct (L.tensorProduct (ℋ.npow m))).IsVeryAmple R :=
    hℋ.tensorProduct_of_isGloballyGenerated hm_gg
  have hmk :
      LineBundleClass.mk (ℋ.tensorProduct (L.tensorProduct (ℋ.npow m))) =
        LineBundleClass.mk (L.tensorProduct (ℋ.npow (m + 1))) := by
    simp only [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, pow_succ]
    ac_rfl
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  exact (InvertibleSheaf.isVeryAmple_iff_of_iso e).mp hva

end VeryAmpleExistenceAndTwists

section DiagonalNonnegativity

private noncomputable def fwdDiff (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => f n
  | k + 1, n => fwdDiff f k (n + 1) - fwdDiff f k n

private lemma fwdDiff_zero (f : ℕ → ℝ) (n : ℕ) : fwdDiff f 0 n = f n := rfl

private lemma fwdDiff_succ (f : ℕ → ℝ) (k n : ℕ) :
    fwdDiff f (k + 1) n = fwdDiff f k (n + 1) - fwdDiff f k n := rfl

private lemma fwdDiff_succ_eq_fwdDiff_diff (f : ℕ → ℝ) :
    ∀ k n : ℕ, fwdDiff f (k + 1) n = fwdDiff (fun m ↦ f (m + 1) - f m) k n
  | 0, _ => rfl
  | k + 1, n => by
    rw [fwdDiff_succ, fwdDiff_succ_eq_fwdDiff_diff f k (n + 1),
      fwdDiff_succ_eq_fwdDiff_diff f k n, ← fwdDiff_succ]

private lemma fwdDiff_eventually_le_neg_of_pos_neg :
    ∀ (k : ℕ), 0 < k → ∀ (f : ℕ → ℝ) (C : ℝ),
      (∀ n : ℕ, fwdDiff f k n = C) → C < 0 →
      ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ≤ B
  | 0, hk, _, _, _, _, _ => (Nat.not_lt_zero 0 hk).elim
  | 1, _, f, C, hconst, hC, B => by
    have hf : ∀ m : ℕ, f m = f 0 + (m : ℝ) * C := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : f (m + 1) - f m = C := hconst m
        push_cast
        linarith
    obtain ⟨M, hM⟩ := exists_nat_gt ((f 0 - B) / (-C))
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [hf n]
    have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hnegC : 0 < -C := neg_pos.mpr hC
    have hmul : (f 0 - B) < (n : ℝ) * (-C) := by
      calc f 0 - B = ((f 0 - B) / (-C)) * (-C) := (div_mul_cancel₀ _ hnegC.ne').symm
        _ < (M : ℝ) * (-C) := mul_lt_mul_of_pos_right hM hnegC
        _ ≤ (n : ℝ) * (-C) := mul_le_mul_of_nonneg_right hMn hnegC.le
    linarith
  | k + 2, _, f, C, hconst, hC, B => by
    let g : ℕ → ℝ := fun m ↦ f (m + 1) - f m
    have hg_const : ∀ n : ℕ, fwdDiff g (k + 1) n = C := fun n ↦ by
      rw [← fwdDiff_succ_eq_fwdDiff_diff f (k + 1) n]
      exact hconst n
    obtain ⟨N₀, hN₀⟩ :=
      fwdDiff_eventually_le_neg_of_pos_neg (k + 1) (Nat.succ_pos k) g C hg_const hC (-1)
    obtain ⟨M, hM⟩ := exists_nat_ge (max 0 (f N₀ - B))
    refine ⟨N₀ + M, fun n hn ↦ ?_⟩
    have hle : ∀ t : ℕ, f (N₀ + t) ≤ f N₀ - (t : ℝ) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hgt : g (N₀ + t) ≤ -1 := hN₀ (N₀ + t) (Nat.le_add_right N₀ t)
        have hfstep : f (N₀ + (t + 1)) - f (N₀ + t) ≤ -1 := by
          simpa [g, Nat.add_assoc] using hgt
        push_cast
        linarith
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N₀ M) hn)
    have hMt : M ≤ t := by omega
    have h1 : f N₀ - B ≤ (M : ℝ) := (le_max_right _ _).trans hM
    have h2 : (M : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hMt
    linarith [hle t]

private lemma nonneg_of_fwdDiff_const_of_eventually_nonneg (k : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hconst : ∀ n : ℕ, fwdDiff f k n = C)
    (hev : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ f n) :
    0 ≤ C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨N, hN⟩ := hev
    rw [← hconst N]
    exact hN N le_rfl
  · by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := hev
    obtain ⟨N₀, hN₀⟩ := fwdDiff_eventually_le_neg_of_pos_neg k hk f C hconst hlt (-1)
    have hpos := hN (max N N₀) (le_max_left _ _)
    have hneg := hN₀ (max N N₀) (le_max_right _ _)
    linarith

private lemma valChi_nonneg_of_higher_vanishing (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [CompactSpace 𝒳] (𝒢 : 𝒳.Modules)
    (hcoh : ∀ q : ℕ, Module.IsCoherent (NormedField.valuationSubring K)
      (Scheme.Modules.Cohomology 𝒢 q))
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    (hvan : ∀ q : ℕ, 0 < q → Subsingleton (Scheme.Modules.Cohomology 𝒢 q)) :
    0 ≤ valChi K 𝒳 𝒢 hcoh ht := by
  rw [valChi_def]
  refine Finset.sum_nonneg fun q _ ↦ ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [pow_zero, one_mul]
    exact ValLength.valLength_nonneg K _ _ _
  · have _ : Subsingleton (Scheme.Modules.Cohomology 𝒢 q) := hvan q hq
    rw [ValLength.valLength_subsingleton, mul_zero]

private lemma valSnapperSheaf_npow_eq_fwdDiff (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (ℋ : InvertibleSheaf 𝒳) :
    ∀ k m : ℕ,
      let R := NormedField.valuationSubring K
      have _ : ((ℋ.npow (m + k)).obj ⊗ 𝒬).IsCoherent :=
        isCoherent_tensor_invertible_proj (R := R) (ℋ.npow (m + k)) 𝒬
      have _ : CompactSpace 𝒳 :=
        QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
      have _ : IsSeparated (terminal.from 𝒳) :=
        isSeparated_terminal_of_isProjectiveOver (R := R)
      valSnapperSheaf K 𝒳 k ((ℋ.npow (m + k)).obj ⊗ 𝒬)
          (isBaseTorsion_tensor_invertible (ℋ.npow (m + k)) ht) (fun _ ↦ ℋ) =
        fwdDiff (fun n ↦
          have _ : ((ℋ.npow n).obj ⊗ 𝒬).IsCoherent :=
            isCoherent_tensor_invertible_proj (R := R) (ℋ.npow n) 𝒬
          valChi K 𝒳 ((ℋ.npow n).obj ⊗ 𝒬)
            (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat _ q)
            (isBaseTorsion_tensor_invertible (ℋ.npow n) ht)) k m
  | 0, m => by
    dsimp only
    rw [valSnapperSheaf_zero, fwdDiff_zero]
    simp only [Nat.add_zero]
  | k + 1, m => by
    dsimp only
    let R := NormedField.valuationSubring K
    have _ : ((ℋ.npow (m + (k + 1))).obj ⊗ 𝒬).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) (ℋ.npow (m + (k + 1))) 𝒬
    have _ : ((ℋ.dual.obj ⊗ ((ℋ.npow (m + (k + 1))).obj ⊗ 𝒬))).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) ℋ.dual _
    rw [valSnapperSheaf_succ, fwdDiff_succ]
    have hmk : m + (k + 1) = m + 1 + k := by omega
    have hmk' : m + k + 1 = m + (k + 1) := by omega
    have h1 := valSnapperSheaf_npow_eq_fwdDiff K 𝒳 𝒬 ht ℋ k (m + 1)
    have h0 := valSnapperSheaf_npow_eq_fwdDiff K 𝒳 𝒬 ht ℋ k m
    have _ : ((ℋ.npow (m + 1 + k)).obj ⊗ 𝒬).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) (ℋ.npow (m + 1 + k)) 𝒬
    have _ : ((ℋ.npow (m + k)).obj ⊗ 𝒬).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) (ℋ.npow (m + k)) 𝒬
    have hL_iso :
        (ℋ.npow (m + (k + 1))).obj ⊗ 𝒬 ≅ (ℋ.npow (m + 1 + k)).obj ⊗ 𝒬 :=
      eqToIso (by rw [hmk])
    have hL :
        valSnapperSheaf K 𝒳 k ((ℋ.npow (m + (k + 1))).obj ⊗ 𝒬)
            (isBaseTorsion_tensor_invertible (ℋ.npow (m + (k + 1))) ht)
            ((fun _ ↦ ℋ) ∘ Fin.succ) =
          valSnapperSheaf K 𝒳 k ((ℋ.npow (m + 1 + k)).obj ⊗ 𝒬)
            (isBaseTorsion_tensor_invertible (ℋ.npow (m + 1 + k)) ht) (fun _ ↦ ℋ) :=
      valSnapperSheaf_congr_iso K 𝒳 k hL_iso _ _ _
    have hmk_c :
        LineBundleClass.mk (ℋ.dual.tensorProduct (ℋ.npow (m + (k + 1)))) =
          LineBundleClass.mk (ℋ.npow (m + k)) := by
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, InvertibleSheaf.mk_npow,
        InvertibleSheaf.mk_npow, ← hmk', pow_succ']
      simp only [← mul_assoc, inv_mul_cancel, one_mul]
    obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_c
    have hmk_iso :
        ℋ.dual.obj ⊗ ((ℋ.npow (m + (k + 1))).obj ⊗ 𝒬) ≅
          (ℋ.npow (m + k)).obj ⊗ 𝒬 :=
      (α_ _ _ _).symm ≪≫
        whiskerRightIso ((InvertibleSheaf.tensorProductObjIso ℋ.dual _).symm ≪≫ eL) 𝒬
    let ht_mk := isBaseTorsion_tensor_invertible (ℋ.npow (m + (k + 1))) ht
    have hR :
        valSnapperSheaf K 𝒳 k (ℋ.dual.obj ⊗ ((ℋ.npow (m + (k + 1))).obj ⊗ 𝒬))
            (isBaseTorsion_tensor_invertible ℋ.dual ht_mk) ((fun _ ↦ ℋ) ∘ Fin.succ) =
          valSnapperSheaf K 𝒳 k ((ℋ.npow (m + k)).obj ⊗ 𝒬)
            (isBaseTorsion_tensor_invertible (ℋ.npow (m + k)) ht) (fun _ ↦ ℋ) :=
      valSnapperSheaf_congr_iso K 𝒳 k hmk_iso (isBaseTorsion_tensor_invertible ℋ.dual ht_mk)
        (isBaseTorsion_tensor_invertible (ℋ.npow (m + k)) ht) _
    rw [hL, hR, h1, h0]

/-- **Diagonal very-ample nonnegativity of `valSnapperSheaf`**: if `𝒳` is a projective flat
`Spec K°`-model of special-fiber dimension `≤ d`
(`topologicalKrullDim (specialFiber K° 𝒳) < d + 1`), `𝒬` is a coherent base-torsion sheaf on
`𝒳`, and `ℋ` is very ample over `K°`, then
`0 ≤ valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ)`. -/
theorem valSnapperSheaf_nonneg_of_isVeryAmple (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (d : ℕ) (hdim : topologicalKrullDim (specialFiber (NormedField.valuationSubring K) 𝒳) <
      ((d + 1 : ℕ) : WithBot ℕ∞))
    (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (ℋ : InvertibleSheaf 𝒳) (hℋ : ℋ.IsVeryAmple (NormedField.valuationSubring K)) :
    0 ≤ valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ) := by
  let R := NormedField.valuationSubring K
  have _ : CompactSpace 𝒳 :=
    QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) :=
    isSeparated_terminal_of_isProjectiveOver (R := R)
  have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  let f : ℕ → ℝ := fun n ↦
    have _ : ((ℋ.npow n).obj ⊗ 𝒬).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) (ℋ.npow n) 𝒬
    valChi K 𝒳 ((ℋ.npow n).obj ⊗ 𝒬)
      (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat _ q)
      (isBaseTorsion_tensor_invertible (ℋ.npow n) ht)
  have hdim_sub : ∀ (M : 𝒳.Modules) [M.IsCoherent],
      topologicalKrullDim (specialFiberSupport R M : Set (specialFiber R 𝒳)) <
        ((d + 1 : ℕ) : WithBot ℕ∞) := fun M _ ↦ by
    have hle : topologicalKrullDim (specialFiberSupport R M : Set (specialFiber R 𝒳)) ≤
        topologicalKrullDim (specialFiber R 𝒳) :=
      (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
    exact lt_of_le_of_lt hle hdim
  have hvan_d1 : ∀ m : ℕ, fwdDiff f (d + 1) m = 0 := fun m ↦ by
    have _ : ((ℋ.npow (m + (d + 1))).obj ⊗ 𝒬).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) (ℋ.npow (m + (d + 1))) 𝒬
    rw [← valSnapperSheaf_npow_eq_fwdDiff K 𝒳 𝒬 ht ℋ (d + 1) m]
    exact valSnapperSheaf_eq_zero_of_dim_lt K 𝒳 (d + 1) ((ℋ.npow (m + (d + 1))).obj ⊗ 𝒬)
      (isBaseTorsion_tensor_invertible (ℋ.npow (m + (d + 1))) ht) (fun _ ↦ ℋ) (hdim_sub _)
  have hconst_d : ∀ m : ℕ, fwdDiff f d m = fwdDiff f d 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      have h0 : fwdDiff f d (m + 1) - fwdDiff f d m = 0 := hvan_d1 m
      linarith
  have hdiag_eq : fwdDiff f d 0 = valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ) := by
    have step : ∀ t : ℕ,
        have _ : ((ℋ.npow t).obj ⊗ 𝒬).IsCoherent :=
          isCoherent_tensor_invertible_proj (R := R) (ℋ.npow t) 𝒬
        valSnapperSheaf K 𝒳 d ((ℋ.npow t).obj ⊗ 𝒬)
          (isBaseTorsion_tensor_invertible (ℋ.npow t) ht) (fun _ ↦ ℋ) =
        valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ) := by
      intro t
      induction t with
      | zero =>
        have _ : ((ℋ.npow 0).obj ⊗ 𝒬).IsCoherent :=
          isCoherent_tensor_invertible_proj (R := R) (ℋ.npow 0) 𝒬
        refine valSnapperSheaf_congr_iso K 𝒳 d ?_ _ _ _
        exact whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit 𝒳) 𝒬 ≪≫ λ_ 𝒬
      | succ t ih =>
        have _ : ((ℋ.npow t).obj ⊗ 𝒬).IsCoherent :=
          isCoherent_tensor_invertible_proj (R := R) (ℋ.npow t) 𝒬
        have _ : ((ℋ.npow (t + 1)).obj ⊗ 𝒬).IsCoherent :=
          isCoherent_tensor_invertible_proj (R := R) (ℋ.npow (t + 1)) 𝒬
        have _ : (ℋ.dual.obj ⊗ ((ℋ.npow (t + 1)).obj ⊗ 𝒬)).IsCoherent :=
          isCoherent_tensor_invertible_proj (R := R) ℋ.dual _
        let ht0 := isBaseTorsion_tensor_invertible (ℋ.npow t) ht
        let ht1 := isBaseTorsion_tensor_invertible (ℋ.npow (t + 1)) ht
        have hsucc :
            valSnapperSheaf K 𝒳 (d + 1)
              ((ℋ.npow (t + 1)).obj ⊗ 𝒬) ht1 (fun _ ↦ ℋ) = 0 :=
          valSnapperSheaf_eq_zero_of_dim_lt K 𝒳 (d + 1) ((ℋ.npow (t + 1)).obj ⊗ 𝒬)
            ht1 (fun _ ↦ ℋ) (hdim_sub _)
        rw [valSnapperSheaf_succ, sub_eq_zero] at hsucc
        have hmk_c :
            LineBundleClass.mk (ℋ.dual.tensorProduct (ℋ.npow (t + 1))) =
              LineBundleClass.mk (ℋ.npow t) := by
          rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, InvertibleSheaf.mk_npow,
            InvertibleSheaf.mk_npow, pow_succ']
          simp only [← mul_assoc, inv_mul_cancel, one_mul]
        obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_c
        have ht_iso :
            ℋ.dual.obj ⊗ ((ℋ.npow (t + 1)).obj ⊗ 𝒬) ≅ (ℋ.npow t).obj ⊗ 𝒬 :=
          (α_ _ _ _).symm ≪≫
            whiskerRightIso ((InvertibleSheaf.tensorProductObjIso ℋ.dual _).symm ≪≫ eL) 𝒬
        have hR :
            valSnapperSheaf K 𝒳 d (ℋ.dual.obj ⊗ ((ℋ.npow (t + 1)).obj ⊗ 𝒬))
              (isBaseTorsion_tensor_invertible ((fun _ ↦ ℋ) 0).dual ht1)
              ((fun _ ↦ ℋ) ∘ Fin.succ) =
            valSnapperSheaf K 𝒳 d ((ℋ.npow t).obj ⊗ 𝒬) ht0 (fun _ ↦ ℋ) :=
          valSnapperSheaf_congr_iso K 𝒳 d ht_iso _ ht0 _
        have hL :
            valSnapperSheaf K 𝒳 d ((ℋ.npow (t + 1)).obj ⊗ 𝒬) ht1
              ((fun _ ↦ ℋ) ∘ Fin.succ) =
            valSnapperSheaf K 𝒳 d ((ℋ.npow (t + 1)).obj ⊗ 𝒬) ht1 (fun _ ↦ ℋ) := rfl
        linarith [hsucc, hR, hL, ih]
    have h0 := valSnapperSheaf_npow_eq_fwdDiff K 𝒳 𝒬 ht ℋ d 0
    rw [zero_add] at h0
    rw [← h0, step d]
  have hev : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ f n := by
    obtain ⟨m₀, hm₀⟩ := serre_vanishing_of_isVeryAmple_valuation R 𝒬 ℋ hℋ
    refine ⟨m₀, fun n hn ↦ ?_⟩
    have _ : ((ℋ.npow n).obj ⊗ 𝒬).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) (ℋ.npow n) 𝒬
    refine valChi_nonneg_of_higher_vanishing K 𝒳 ((ℋ.npow n).obj ⊗ 𝒬) _ _ fun q hq ↦ ?_
    have eComm : (ℋ.npow n).obj ⊗ 𝒬 ≅ 𝒬 ⊗ (ℋ.npow n).obj := β_ _ _
    rw [ProperFiniteness.subsingleton_cohomology_iff_of_iso eComm q]
    exact hm₀ n hn q hq
  rw [← hdiag_eq]
  exact nonneg_of_fwdDiff_const_of_eventually_nonneg d f (fwdDiff f d 0) hconst_d hev

private lemma isVeryAmple_tensorProduct_npow_of_isGloballyGenerated (R : Type u) [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [CompactSpace X]
    {ℋ M : InvertibleSheaf X} (hℋ : ℋ.IsVeryAmple R) (hM : M.IsGloballyGenerated) :
    ∀ n : ℕ, (ℋ.tensorProduct (M.npow n)).IsVeryAmple R
  | 0 => by
    have hmk :
        LineBundleClass.mk (ℋ.tensorProduct (M.npow 0)) = LineBundleClass.mk ℋ := by
      simp [LineBundleClass.mk_tensorProduct]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    exact (InvertibleSheaf.isVeryAmple_iff_of_iso e).mpr hℋ
  | n + 1 => by
    have ihn := isVeryAmple_tensorProduct_npow_of_isGloballyGenerated R hℋ hM n
    have hva := ihn.tensorProduct_of_isGloballyGenerated hM
    have hmk :
        LineBundleClass.mk ((ℋ.tensorProduct (M.npow n)).tensorProduct M) =
          LineBundleClass.mk (ℋ.tensorProduct (M.npow (n + 1))) := by
      simp only [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, pow_succ, mul_assoc]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    exact (InvertibleSheaf.isVeryAmple_iff_of_iso e).mp hva

private lemma valSnapperSheaf_tensorProduct_npow_expand_aux (K : Type u) [NormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {n : ℕ} (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (hdim : topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) 𝒬 :
      Set (specialFiber (NormedField.valuationSubring K) 𝒳)) ≤ (n : WithBot ℕ∞))
    (A B : InvertibleSheaf 𝒳) (N : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ n) (f₀ : Fin n → InvertibleSheaf 𝒳),
      valSnapperSheaf K 𝒳 n 𝒬 ht
          (fun i : Fin n ↦ if (i : ℕ) < k then A.tensorProduct (B.npow N) else f₀ i) =
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ (i : ℕ) < k).powerset,
          (N : ℝ) ^ S.card *
            valSnapperSheaf K 𝒳 n 𝒬 ht
              (fun i : Fin n ↦ if (i : ℕ) < k then (if i ∈ S then B else A) else f₀ i)
  | 0, _, f₀ => by
    have hfilt :
        ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ (i : ℕ) < 0) = ∅ := by
      ext i; simp
    rw [hfilt, Finset.powerset_empty, Finset.sum_singleton]
    simp
  | k + 1, hk, f₀ => by
    let idx : Fin n := ⟨k, hk⟩
    let prev : Fin n → InvertibleSheaf 𝒳 :=
      fun i ↦ if (i : ℕ) < k then A.tensorProduct (B.npow N) else f₀ i
    have hk_le : k ≤ n := Nat.le_of_lt hk
    have hupd_eq :
        Function.update prev idx (A.tensorProduct (B.npow N)) =
          fun i : Fin n ↦ if (i : ℕ) < k + 1 then A.tensorProduct (B.npow N) else f₀ i := by
      funext i
      by_cases hi : i = idx
      · subst hi
        simp [idx]
      · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
        rw [Function.update_of_ne hi]
        have hiff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
        simp [prev, hiff]
    rw [← hupd_eq, valSnapperSheaf_update_tensorProduct K 𝒳 𝒬 ht hdim prev idx A (B.npow N),
      valSnapperSheaf_update_npow K 𝒳 𝒬 ht hdim prev idx B N]
    have hupdA :
        valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update prev idx A) =
          valSnapperSheaf K 𝒳 n 𝒬 ht
            (fun i : Fin n ↦ if (i : ℕ) < k then A.tensorProduct (B.npow N) else
              Function.update f₀ idx A i) := by
      refine valSnapperSheaf_congr_Ls K 𝒳 n 𝒬 ht fun i ↦ eqToIso ?_
      by_cases hi : i = idx
      · subst hi
        simp [idx]
      · dsimp only [prev]
        rw [Function.update_of_ne hi, Function.update_of_ne hi]
    have hupdB :
        valSnapperSheaf K 𝒳 n 𝒬 ht (Function.update prev idx B) =
          valSnapperSheaf K 𝒳 n 𝒬 ht
            (fun i : Fin n ↦ if (i : ℕ) < k then A.tensorProduct (B.npow N) else
              Function.update f₀ idx B i) := by
      refine valSnapperSheaf_congr_Ls K 𝒳 n 𝒬 ht fun i ↦ eqToIso ?_
      by_cases hi : i = idx
      · subst hi
        simp [idx]
      · dsimp only [prev]
        rw [Function.update_of_ne hi, Function.update_of_ne hi]
    rw [hupdA, hupdB,
      valSnapperSheaf_tensorProduct_npow_expand_aux K 𝒳 𝒬 ht hdim A B N k hk_le
        (Function.update f₀ idx A),
      valSnapperSheaf_tensorProduct_npow_expand_aux K 𝒳 𝒬 ht hdim A B N k hk_le
        (Function.update f₀ idx B)]
    let P₀ : Finset (Fin n) :=
      (Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ (i : ℕ) < k
    let P₁ : Finset (Fin n) :=
      (Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ (i : ℕ) < k + 1
    have hP₁ : P₁ = insert idx P₀ := by
      ext i
      simp only [P₁, P₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        by_cases heq : (i : ℕ) = k
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (by omega)
      · rintro (rfl | hi)
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt hi
    have hidx_not : idx ∉ P₀ := by
      simp [P₀, idx]
    change (∑ S ∈ P₀.powerset, _) + (N : ℝ) * (∑ S ∈ P₀.powerset, _) =
      ∑ S ∈ P₁.powerset, _
    rw [hP₁, Finset.powerset_insert P₀ idx, Finset.sum_union]
    · rw [Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSidx : idx ∉ S := fun hmem ↦ hidx_not (Finset.mem_powerset.mp hS hmem)
        congr 1
        refine valSnapperSheaf_congr_Ls K 𝒳 n 𝒬 ht fun i ↦ eqToIso ?_
        by_cases hi : i = idx
        · subst hi
          simp [idx, hSidx]
        · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          have hiff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
          simp [hiff, Function.update_of_ne hi]
      · refine Finset.sum_bij (fun S _ ↦ insert idx S)
          (fun S hS ↦ Finset.mem_image_of_mem _ hS)
          (fun S₁ hS₁ S₂ hS₂ hEq ↦ by
            have h1 : idx ∉ S₁ := fun h ↦ hidx_not (Finset.mem_powerset.mp hS₁ h)
            have h2 : idx ∉ S₂ := fun h ↦ hidx_not (Finset.mem_powerset.mp hS₂ h)
            have := congrArg (Finset.erase · idx) hEq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)
          (fun T hT ↦ by
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
            exact ⟨S, hS, rfl⟩)
          fun S hS ↦ ?_
        have hSidx : idx ∉ S := fun hmem ↦ hidx_not (Finset.mem_powerset.mp hS hmem)
        rw [Finset.card_insert_of_notMem hSidx, pow_succ', mul_assoc]
        congr 1
        congr 1
        refine valSnapperSheaf_congr_Ls K 𝒳 n 𝒬 ht fun i ↦ eqToIso ?_
        by_cases hi : i = idx
        · subst hi
          simp [idx]
        · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          have hiff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
          simp [hiff, hi]
    · rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hT₂
      exact hidx_not (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self idx S))

/-- **Diagonal globally generated nonnegativity of `valSnapperSheaf`**: if `𝒳` is a projective
flat `Spec K°`-model of special-fiber dimension `≤ d`, `𝒬` is a coherent base-torsion sheaf on
`𝒳`, and `M` is globally generated on `𝒳`, then
`0 ≤ valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ M)`. -/
theorem valSnapperSheaf_nonneg_of_isGloballyGenerated (K : Type u) [NormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (d : ℕ) (hdim : topologicalKrullDim (specialFiber (NormedField.valuationSubring K) 𝒳) <
      ((d + 1 : ℕ) : WithBot ℕ∞))
    (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (M : InvertibleSheaf 𝒳) (hM : M.IsGloballyGenerated) :
    0 ≤ valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ M) := by
  classical
  let R := NormedField.valuationSubring K
  have _ : CompactSpace 𝒳 :=
    QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have hdim_sub : topologicalKrullDim (specialFiberSupport R 𝒬 : Set (specialFiber R 𝒳)) ≤
      (d : WithBot ℕ∞) := by
    have hle : topologicalKrullDim (specialFiberSupport R 𝒬 : Set (specialFiber R 𝒳)) ≤
        topologicalKrullDim (specialFiber R 𝒳) :=
      (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
    have hlt := lt_of_le_of_lt hle hdim
    cases hx : topologicalKrullDim (specialFiberSupport R 𝒬 : Set (specialFiber R 𝒳)) with
    | bot => simp
    | coe x =>
      rw [hx] at hlt
      cases x with
      | top =>
        exfalso
        exact not_lt_of_ge (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (d + 1))).le hlt
      | coe m =>
        change ((m : ℕ∞) : WithBot ℕ∞) < (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) at hlt
        rw [WithBot.coe_lt_coe, Nat.cast_lt] at hlt
        change ((m : ℕ∞) : WithBot ℕ∞) ≤ ((d : ℕ∞) : WithBot ℕ∞)
        rw [WithBot.coe_le_coe, Nat.cast_le]
        omega
  obtain ⟨ℋ, hℋ⟩ := exists_isVeryAmple_of_isProjectiveOver R (X := 𝒳)
  let c : Finset (Fin d) → ℝ := fun S ↦
    valSnapperSheaf K 𝒳 d 𝒬 ht (fun i ↦ if i ∈ S then M else ℋ)
  have hpoly : ∀ N : ℕ,
      valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ.tensorProduct (M.npow N)) =
        ∑ S : Finset (Fin d), (N : ℝ) ^ S.card * c S := fun N ↦ by
    have h0 := valSnapperSheaf_tensorProduct_npow_expand_aux K 𝒳 𝒬 ht hdim_sub
      ℋ M N d le_rfl (fun _ ↦ ℋ)
    have hL :
        (fun i : Fin d ↦ if (i : ℕ) < d then ℋ.tensorProduct (M.npow N) else ℋ) =
          fun _ ↦ ℋ.tensorProduct (M.npow N) :=
      funext fun i ↦ by simp [i.isLt]
    have hfilt :
        ((Finset.univ : Finset (Fin d)).filter fun i : Fin d ↦ (i : ℕ) < d) = Finset.univ := by
      ext i; simp
    rw [hL, hfilt, Finset.powerset_univ] at h0
    refine h0.trans (Finset.sum_congr rfl fun S _ ↦ ?_)
    congr 1
    exact valSnapperSheaf_congr_Ls K 𝒳 d 𝒬 ht fun i ↦ eqToIso (by simp [i.isLt])
  have hnonneg : ∀ N : ℕ, 1 ≤ N →
      0 ≤ valSnapperSheaf K 𝒳 d 𝒬 ht
        (fun _ ↦ ℋ.tensorProduct (M.npow N)) / (N : ℝ) ^ d := by
    intro N _
    refine div_nonneg (valSnapperSheaf_nonneg_of_isVeryAmple K 𝒳 d hdim 𝒬 ht _ ?_)
      (pow_nonneg (Nat.cast_nonneg N) d)
    exact isVeryAmple_tensorProduct_npow_of_isGloballyGenerated R hℋ hM N
  let target : ℝ := c Finset.univ
  let tailSet : Finset (Finset (Fin d)) :=
    (Finset.univ : Finset (Finset (Fin d))).erase Finset.univ
  have hsplit : ∀ N : ℕ, 1 ≤ N →
      valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ.tensorProduct (M.npow N)) / (N : ℝ) ^ d =
        target + ∑ S ∈ tailSet, c S * ((N : ℝ) ^ S.card / (N : ℝ) ^ d) := by
    intro N hN
    rw [hpoly N]
    have hsum :
        ∑ S : Finset (Fin d), (N : ℝ) ^ S.card * c S =
          (N : ℝ) ^ d * target + ∑ S ∈ tailSet, (N : ℝ) ^ S.card * c S := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ)]
      simp [target, tailSet]
    rw [hsum, add_div, Finset.sum_div]
    have hNpos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hN) d
    rw [mul_div_cancel_left₀ _ hNpos.ne']
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  have hlim :
      Tendsto (fun N : ℕ ↦
        valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ.tensorProduct (M.npow N)) / (N : ℝ) ^ d)
        atTop (nhds target) := by
    have hterm : ∀ S ∈ tailSet,
        Tendsto (fun N : ℕ ↦ c S * ((N : ℝ) ^ S.card / (N : ℝ) ^ d)) atTop (nhds 0) := by
      intro S hS
      have hcard_lt : S.card < d := by
        have hne : S ≠ Finset.univ := Finset.ne_of_mem_erase hS
        have hsub : S ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hne⟩
        simpa using Finset.card_lt_card hsub
      have hr : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ S.card / (N : ℝ) ^ d) atTop (nhds 0) := by
        have heq : ∀ N : ℕ, 1 ≤ N →
            (N : ℝ) ^ S.card / (N : ℝ) ^ d = ((N : ℝ) ^ (d - S.card))⁻¹ := fun N hN ↦ by
          have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
          have hmul : (N : ℝ) ^ S.card * (N : ℝ) ^ (d - S.card) = (N : ℝ) ^ d := by
            rw [← pow_add, Nat.add_sub_of_le hcard_lt.le]
          rw [← hmul, div_mul_eq_div_div, div_self (pow_ne_zero _ hNne), one_div]
        refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (heq N hN).symm⟩) ?_
        exact (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hcard_lt)).comp
          tendsto_natCast_atTop_atTop |>.inv_tendsto_atTop
      simpa using tendsto_const_nhds.mul hr
    have hsum_zero :
        Tendsto (fun N : ℕ ↦ ∑ S ∈ tailSet, c S * ((N : ℝ) ^ S.card / (N : ℝ) ^ d))
          atTop (nhds 0) := by
      have hind : ∀ T : Finset (Finset (Fin d)),
          (∀ S ∈ T, Tendsto (fun N : ℕ ↦ c S * ((N : ℝ) ^ S.card / (N : ℝ) ^ d))
            atTop (nhds 0)) →
          Tendsto (fun N : ℕ ↦ ∑ S ∈ T, c S * ((N : ℝ) ^ S.card / (N : ℝ) ^ d))
            atTop (nhds 0) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert S s hSs ih =>
          intro hT
          simp_rw [Finset.sum_insert hSs]
          simpa using (hT S (Finset.mem_insert_self S s)).add
            (ih fun U hU ↦ hT U (Finset.mem_insert_of_mem hU))
      exact hind tailSet hterm
    have htail :
        Tendsto (fun N : ℕ ↦
          target + ∑ S ∈ tailSet, c S * ((N : ℝ) ^ S.card / (N : ℝ) ^ d))
          atTop (nhds target) := by
      simpa using tendsto_const_nhds.add hsum_zero
    exact htail.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hsplit N hN).symm⟩)
  have htarget_nonneg : 0 ≤ target :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_atTop.mpr ⟨1, hnonneg⟩)
  have hM_eq : c Finset.univ = valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ M) :=
    valSnapperSheaf_congr_Ls K 𝒳 d 𝒬 ht fun i ↦ eqToIso (by simp)
  simpa only [target, hM_eq] using htarget_nonneg

end DiagonalNonnegativity

end AlgebraicGeometry.ValSerre
