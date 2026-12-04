module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ProperModel
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupOpenImmersion
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelExistence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.NagataDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProperCoherence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Localization
import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Birational.AlgHom
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Projective Curve Models and Closed-Point Interpolation

Constructs a dominating projective integral proper flat model `𝒴' ⟶ 𝒳` of a regular proper
integral curve `X` over `K`, proves ampleness of the pullback of `𝒪(1)` on `𝒴'`, and proves
closed-point avoidance/interpolation (`exists_forall_ge_section_separated_on_closed_finsets`) for
twists by any ample line bundle on any scheme without Noetherian or infinite-residue-field
assumptions.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section ProjectiveCurveModel

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private lemma isDominant_of_openImm {X Y : Scheme.{u}} [IrreducibleSpace Y]
    [Nonempty X] (f : X ⟶ Y) [IsOpenImmersion f] : IsDominant f :=
  ⟨f.isOpenEmbedding.isOpen_range.dense ⟨f (Classical.arbitrary X), ⟨_, rfl⟩⟩⟩

private lemma isDominant_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsDominant (f ≫ g)] : IsDominant g := by
  refine ⟨denseRange_iff_closure_range.mpr (Set.eq_univ_iff_forall.mpr fun z ↦ ?_)⟩
  exact closure_mono (Set.range_comp_subset_range f g)
    ((IsDominant.denseRange (f := f ≫ g)).closure_range ▸ Set.mem_univ z)

private noncomputable def liftViaFunctionField (R : Type u) [CommRing R]
    {X 𝒳 𝒴' : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over 𝒳 (Spec (.of R))]
    [Scheme.Over 𝒴' (Spec (.of R))] [IsIntegral X] [IsIntegral 𝒳] [IsIntegral 𝒴']
    [IsProper (𝒳 ↘ Spec (.of R))] [IsProper (𝒴' ↘ Spec (.of R))]
    (hval : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (j : X ⟶ 𝒳) [Scheme.Hom.IsOver j (Spec (.of R))] [IsDominant j]
    (g : 𝒴' ⟶ 𝒳) [Scheme.Hom.IsOver g (Spec (.of R))] [IsDominant g] [IsIso g.functionFieldMap] :
    { j' : X ⟶ 𝒴' // j'.IsOver (Spec (.of R)) ∧ IsDominant j' ∧ j' ≫ g = j } :=
  let hbij_g : Function.Bijective (g.functionFieldAlgHom R) :=
    let hb := ConcreteCategory.bijective_of_isIso g.functionFieldMap
    ⟨fun a b hab ↦ hb.1 (by simpa [Scheme.Hom.functionFieldAlgHom_apply] using hab),
     fun y ↦ ⟨(hb.2 y).choose,
       (Scheme.Hom.functionFieldAlgHom_apply R g _).trans (hb.2 y).choose_spec⟩⟩
  let e_g : 𝒳.functionField ≃ₐ[R] 𝒴'.functionField :=
    AlgEquiv.ofBijective (g.functionFieldAlgHom R) hbij_g
  let ψ : 𝒴'.functionField →ₐ[R] X.functionField :=
    (j.functionFieldAlgHom R).comp e_g.symm.toAlgHom
  let j' : X ⟶ 𝒴' := Scheme.homOfFunctionFieldAlgHom hval ψ
  ⟨j', inferInstance, inferInstance, by
    refine Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of R)) ?_
    rw [Scheme.Hom.functionFieldMap_comp]
    ext x
    change j'.functionFieldMap (g.functionFieldMap x) = j.functionFieldMap x
    have hj'x : j'.functionFieldMap (g.functionFieldMap x) = ψ (g.functionFieldMap x) := by
      change (Scheme.homOfFunctionFieldAlgHom hval ψ).functionFieldMap (g.functionFieldMap x) = _
      rw [Scheme.functionFieldMap_homOfFunctionFieldAlgHom]; rfl
    have hgx : g.functionFieldMap x = e_g x :=
      (Scheme.Hom.functionFieldAlgHom_apply R g x).symm
    have hinv : e_g.symm (e_g x) = x := e_g.symm_apply_apply x
    rw [hj'x, hgx]
    change (j.functionFieldAlgHom R) (e_g.symm (e_g x)) = _
    rw [hinv]
    exact Scheme.Hom.functionFieldAlgHom_apply R j x⟩

private theorem exists_projective_dominating_model_of_curve_aux {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [Scheme.Over X (Spec (.of (NormedField.valuationSubring K)))]
    (hXover : (X ↘ Spec (.of (NormedField.valuationSubring K))) =
      (X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
    [IsIntegral X] [IsRegular X] [X.IsProperVarietyOver K]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1) :
    ∃ (𝒴' : Scheme.{u}) (_ : 𝒴'.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒴') (j' : X ⟶ 𝒴') (_ : IsProperFlatModelOver K X 𝒴' j')
      (g : 𝒴' ⟶ 𝒳),
      IsProper g ∧
      g ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒴' ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      j' ≫ g = j ∧
      𝒴'.IsProjectiveOver (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  have _ : X.IsCurveOver K :=
    (Scheme.isProperVarietyOver_and_varietyDim_eq_one_iff_isCurveOver_of_isIntegral K).mp
      ⟨inferInstance, hdim⟩
  have hval : ∀ x : X, ValuationRing (X.presheaf.stalk x) :=
    Scheme.IsCurveOver.valuationRing_stalk K X
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  obtain ⟨𝒴', hOv𝒴', hInt𝒴', hProj𝒴', g, hg_prop, hg_over,
      U₀, hU₀_ne, hg_iso⟩ :=
    exists_projective_birational_of_isProper_isIntegral (X := 𝒳) R
  have _ : Nonempty U₀ := ⟨⟨hU₀_ne.some, hU₀_ne.some_mem⟩⟩
  have _ : Nonempty (g ⁻¹ᵁ U₀) :=
    ⟨inv (g ∣_ U₀).base ⟨hU₀_ne.some, hU₀_ne.some_mem⟩⟩
  have _ : IsIntegral (g ⁻¹ᵁ U₀).toScheme :=
    isIntegral_of_isOpenImmersion (g ⁻¹ᵁ U₀).ι
  have _ : IsDominant U₀.ι := isDominant_of_openImm U₀.ι
  have _ : IsDominant (g ∣_ U₀) := inferInstance
  have hcomp_rest : (g ∣_ U₀) ≫ U₀.ι = (g ⁻¹ᵁ U₀).ι ≫ g :=
    morphismRestrict_ι g U₀
  have hdom_g : IsDominant g := by
    have _ : IsDominant ((g ⁻¹ᵁ U₀).ι ≫ g) := by
      rw [← hcomp_rest]; infer_instance
    exact isDominant_of_comp (g ⁻¹ᵁ U₀).ι g
  have hff_g_comp : U₀.ι.functionFieldMap ≫ (g ∣_ U₀).functionFieldMap =
      g.functionFieldMap ≫ (g ⁻¹ᵁ U₀).ι.functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp,
      Scheme.Hom.eq_functionFieldMap_iff, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
      hcomp_rest]
  have _ : IsIso U₀.ι.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion U₀.ι
  have _ : IsIso (g ⁻¹ᵁ U₀).ι.functionFieldMap :=
    isIso_functionFieldMap_of_isOpenImmersion (g ⁻¹ᵁ U₀).ι
  have _ : IsIso (g ∣_ U₀).functionFieldMap := isIso_functionFieldMap_of_isIso (g ∣_ U₀)
  have _ : IsIso (g.functionFieldMap ≫ (g ⁻¹ᵁ U₀).ι.functionFieldMap) := by
    rw [← hff_g_comp]; infer_instance
  have _ : IsIso g.functionFieldMap :=
    IsIso.of_isIso_comp_right g.functionFieldMap (g ⁻¹ᵁ U₀).ι.functionFieldMap
  have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModel h𝒳
  have _ : IsDominant j := isDominant_of_openImm j
  have _ : j.IsOver (Spec (.of R)) := ⟨by
    rw [h𝒳.isPullback.w, hXover]⟩
  obtain ⟨j', hj'_over, _, hj'g⟩ := liftViaFunctionField R hval j g
  have hsq : j' ≫ (𝒴' ↘ Spec (.of R)) =
      (X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K := by
    rw [hj'_over.1, hXover]
  let YK := pullback (𝒴' ↘ Spec (.of R)) (NormedField.specValuationSubringMap K)
  let p₁ : YK ⟶ 𝒴' := pullback.fst _ _
  let p₂ : YK ⟶ Spec (.of K) := pullback.snd _ _
  have _ : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValuationSubringMap K
  have _ : IsOpenImmersion p₁ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback _ _).flip inferInstance
  let σ : X ⟶ YK := pullback.lift j' (X ↘ Spec (.of K)) hsq
  have hσp₁ : σ ≫ p₁ = j' := pullback.lift_fst _ _ _
  have hσp₂ : σ ≫ p₂ = X ↘ Spec (.of K) := pullback.lift_snd _ _ _
  have _ : Nonempty YK :=
    ⟨σ (Nonempty.some (inferInstance : Nonempty X))⟩
  have _ : IsIntegral YK := isIntegral_of_isOpenImmersion p₁
  let g_K : YK ⟶ X :=
    h𝒳.isPullback.lift (p₁ ≫ g) p₂ (by rw [Category.assoc, hg_over.1, pullback.condition])
  have hg_K_j : g_K ≫ j = p₁ ≫ g := h𝒳.isPullback.lift_fst _ _ _
  have hg_K_over : g_K ≫ (X ↘ Spec (.of K)) = p₂ := h𝒳.isPullback.lift_snd _ _ _
  have hσg_K : σ ≫ g_K = 𝟙 X := by
    refine h𝒳.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hg_K_j, ← Category.assoc, hσp₁, hj'g, Category.id_comp]
    · rw [Category.assoc, hg_K_over, hσp₂, Category.id_comp]
  have _ : IsProper p₂ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
      inferInstance
  have _ : IsSeparated (g_K ≫ (X ↘ Spec (.of K))) := by rw [hg_K_over]; infer_instance
  have _ : IsSeparated g_K := IsSeparated.of_comp g_K (X ↘ Spec (.of K))
  have _ : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id hσg_K
  let V : YK.Opens := p₁ ⁻¹ᵁ (g ⁻¹ᵁ U₀)
  have hV_ne : (V : Set YK).Nonempty := by
    refine ⟨σ (genericPoint X), ?_⟩
    change p₁ (σ (genericPoint X)) ∈ g ⁻¹ᵁ U₀
    have h1 : p₁ (σ (genericPoint X)) = j' (genericPoint X) := by
      change (σ ≫ p₁) (genericPoint X) = _; rw [hσp₁]
    rw [h1]
    change g (j' (genericPoint X)) ∈ U₀
    have h2 : g (j' (genericPoint X)) = j (genericPoint X) := by
      change (j' ≫ g) (genericPoint X) = _; rw [hj'g]
    rw [h2]
    obtain ⟨x, hxU⟩ :=
      (IsDominant.denseRange (f := j)).exists_mem_open U₀.isOpen hU₀_ne
    exact (genericPoint_specializes x).mem_open (j ⁻¹ᵁ U₀).isOpen hxU
  have hV_sub : (V : Set YK) ⊆ Set.range σ := by
    intro y hy
    refine ⟨g_K y, ?_⟩
    apply p₁.injective
    have hy1 : p₁ (σ (g_K y)) ∈ g ⁻¹ᵁ U₀ := by
      change g (p₁ (σ (g_K y))) ∈ U₀
      have h1 : g (p₁ (σ (g_K y))) = j (g_K y) := by
        have hcomp : g_K ≫ σ ≫ p₁ ≫ g = g_K ≫ j := by
          rw [← Category.assoc σ p₁ g, hσp₁, hj'g]
        exact congrArg (fun f : YK ⟶ 𝒳 ↦ f y) hcomp
      have h3 : j (g_K y) = g (p₁ y) := by
        change (g_K ≫ j) y = (p₁ ≫ g) y; rw [hg_K_j]
      rw [h1, h3]
      exact hy
    have hgeq : g (p₁ (σ (g_K y))) = g (p₁ y) := by
      have hcomp : g_K ≫ σ ≫ p₁ ≫ g = p₁ ≫ g := by
        rw [← Category.assoc σ p₁ g, hσp₁, hj'g, hg_K_j]
      exact congrArg (fun f : YK ⟶ 𝒳 ↦ f y) hcomp
    have hpt_eq : ∀ z : (g ⁻¹ᵁ U₀).toScheme, ((g ∣_ U₀) z).1 = g z.1 := fun z ↦
      congrArg (fun f : (g ⁻¹ᵁ U₀).toScheme ⟶ 𝒳 ↦ f z) (morphismRestrict_ι g U₀)
    have hinj : Function.Injective (g ∣_ U₀).base :=
      (ConcreteCategory.bijective_of_isIso (g ∣_ U₀).base).1
    let z₁ : (g ⁻¹ᵁ U₀).toScheme := ⟨p₁ (σ (g_K y)), hy1⟩
    let z₂ : (g ⁻¹ᵁ U₀).toScheme := ⟨p₁ y, hy⟩
    have hpt : z₁ = z₂ := hinj (Subtype.ext (by
      rw [hpt_eq z₁, hpt_eq z₂]
      exact hgeq))
    exact congrArg Subtype.val hpt
  have _ : IsIso σ := by
    have hdense : DenseRange σ := (V.isOpen.dense hV_ne).mono hV_sub
    have _ : Surjective σ := ⟨fun y ↦ by
      have hmem : y ∈ closure (Set.range σ) := hdense.closure_range ▸ Set.mem_univ y
      rwa [σ.isClosedEmbedding.isClosed_range.closure_eq] at hmem⟩
    exact isIso_of_isClosedImmersion_of_surjective σ
  have hj'_pb : IsPullback j' (X ↘ Spec (.of K)) (𝒴' ↘ Spec (.of R))
      (NormedField.specValuationSubringMap K) := by
    rw [← hσp₁, ← hσp₂]
    exact (IsPullback.of_hasPullback (𝒴' ↘ Spec (.of R))
      (NormedField.specValuationSubringMap K)).of_iso
      (asIso σ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [p₁]) (by simp [p₂]) (by simp) (by simp)
  have hflat : Flat (𝒴' ↘ Spec (.of R)) :=
    flat_of_isIntegral_over_valuationSubring K j' hj'_pb.w
  exact ⟨𝒴', hOv𝒴', hInt𝒴', j',
    (isProperFlatModelOver_iff K X 𝒴' j').mpr ⟨inferInstance, hflat, hj'_pb⟩,
    g, hg_prop, hg_over.1, hj'g, hProj𝒴'⟩

/-- Every integral proper flat model `(𝒳, j)` of a regular proper integral curve `X` over `K` is
dominated by a projective integral proper flat model `(𝒴', j')` over `Spec K°`. -/
theorem exists_projective_dominating_model_of_curve {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsRegular X] [X.IsProperVarietyOver K]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1) :
    ∃ (𝒴' : Scheme.{u}) (_ : 𝒴'.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒴') (j' : X ⟶ 𝒴') (_ : IsProperFlatModelOver K X 𝒴' j')
      (g : 𝒴' ⟶ 𝒳),
      IsProper g ∧
      g ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒴' ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      j' ≫ g = j ∧
      𝒴'.IsProjectiveOver (NormedField.valuationSubring K) :=
  @exists_projective_dominating_model_of_curve_aux K _ _ X 𝒳 _
    ⟨(X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K⟩ rfl _ _ _ _ _ j h𝒳 hdim

end ProjectiveCurveModel

section AmpleInterpolation

/-- Every projective scheme `Y` over a commutative ring `R` carries an ample invertible sheaf. -/
theorem exists_ample_on_projectiveModel {R : Type u} [CommRing R] {Y : Scheme.{u}}
    [Y.Over (Spec (.of R))] [Y.IsProjectiveOver R] :
    ∃ A : InvertibleSheaf Y, A.IsAmple := by
  obtain ⟨M, _, _, _, f, hfClosed, _⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := R) (X := Y)
  let L₀ : InvertibleSheaf (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1, inferInstance⟩
  have hL₀ : (LineBundleClass.mk L₀).IsAmple :=
    TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R M one_pos
  have hpb : (LineBundleClass.pullback f (LineBundleClass.mk L₀)).IsAmple :=
    hL₀.pullback_of_isClosedImmersion f
  rw [LineBundleClass.pullback_mk] at hpb
  exact ⟨(InvertibleSheaf.pullback f).obj L₀, InvertibleSheaf.isAmple_iff.mpr hpb⟩

/-- On an invertible sheaf `M`, if `y` lies in `nonvanishingLocus (f a)` for a unique `a ∈ S` and
lies outside `nonvanishingLocus (f b)` for all `b ∈ S` with `b ≠ a`, then `y` lies in
`nonvanishingLocus (∑ b ∈ S, f b)`. -/
theorem mem_nonvanishingLocus_sum_of_mem_of_notMem {Y : Scheme.{u}} (M : InvertibleSheaf Y)
    {ι : Type*} (S : Finset ι) (f : ι → Γ(M.obj, ⊤)) {y : Y} {a : ι}
    (haS : a ∈ S) (ha : y ∈ M.obj.nonvanishingLocus (f a))
    (hother : ∀ b ∈ S, b ≠ a → y ∉ M.obj.nonvanishingLocus (f b)) :
    y ∈ M.obj.nonvanishingLocus (∑ b ∈ S, f b) := by
  classical
  obtain ⟨U, t, hyU⟩ := Scheme.Modules.exists_mem_trivialization M.obj y
  let e : Γ(M.obj, U) := Scheme.Modules.trivializationGenerator M.obj t
  have he_nv : U ≤ M.obj.nonvanishingLocus e :=
    (Scheme.Modules.nonvanishingLocus_trivializationGenerator t).ge
  have hrep :
      ∀ b : ι, ∃ r : Γ(Y, U), r • e = M.obj.presheaf.map (homOfLE le_top).op (f b) :=
    fun b ↦ Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he_nv
      (M.obj.presheaf.map (homOfLE le_top).op (f b))
  choose r hr using hrep
  have hsum_eq : (∑ b ∈ S, r b) • e =
      M.obj.presheaf.map (homOfLE le_top).op (∑ b ∈ S, f b) := by
    rw [Finset.sum_smul, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ hr b
  have ha_u : IsUnit (Y.presheaf.germ U y hyU (r a)) := by
    have hy_res : y ∈ M.obj.nonvanishingLocus (r a • e) := by
      rw [hr a, Scheme.Modules.nonvanishingLocus_map]
      exact ⟨hyU, ha⟩
    rw [Scheme.Modules.nonvanishingLocus_smul] at hy_res
    exact (Y.mem_basicOpen (r a) y hyU).mp hy_res.1
  have hother_m : ∀ b ∈ S, b ≠ a →
      Y.presheaf.germ U y hyU (r b) ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := by
    intro b hb hba
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    apply hother b hb hba
    have hy_basic : y ∈ Y.basicOpen (r b) := (Y.mem_basicOpen (r b) y hyU).mpr hu
    have hy_res : y ∈ M.obj.nonvanishingLocus (r b • e) := by
      rw [Scheme.Modules.nonvanishingLocus_smul]
      exact ⟨hy_basic, he_nv hyU⟩
    rw [hr b, Scheme.Modules.nonvanishingLocus_map] at hy_res
    exact hy_res.2
  have hother_sum : (∑ b ∈ S.erase a, Y.presheaf.germ U y hyU (r b)) ∈
      IsLocalRing.maximalIdeal (Y.presheaf.stalk y) :=
    Ideal.sum_mem _ fun b hb ↦
      hother_m b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  have hsum_u : IsUnit (Y.presheaf.germ U y hyU (∑ b ∈ S, r b)) := by
    rw [map_sum, ← Finset.add_sum_erase S _ haS]
    by_contra hnu
    have hadd_m : _ ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have ha_m := Ideal.sub_mem _ hadd_m hother_sum
    rw [add_sub_cancel_right] at ha_m
    exact (IsLocalRing.mem_maximalIdeal _).mp ha_m ha_u
  have hy_basic_sum : y ∈ Y.basicOpen (∑ b ∈ S, r b) := (Y.mem_basicOpen _ y hyU).mpr hsum_u
  have hy_res_sum : y ∈ M.obj.nonvanishingLocus ((∑ b ∈ S, r b) • e) := by
    rw [Scheme.Modules.nonvanishingLocus_smul]
    exact ⟨hy_basic_sum, he_nv hyU⟩
  rw [hsum_eq, Scheme.Modules.nonvanishingLocus_map] at hy_res_sum
  exact hy_res_sum.2

/-- On an invertible sheaf `M`, if `y` lies outside `nonvanishingLocus (f b)` for every `b ∈ S`,
then `y` lies outside `nonvanishingLocus (∑ b ∈ S, f b)`. -/
theorem notMem_nonvanishingLocus_sum {Y : Scheme.{u}} (M : InvertibleSheaf Y)
    {ι : Type*} (S : Finset ι) (f : ι → Γ(M.obj, ⊤)) {y : Y}
    (hother : ∀ b ∈ S, y ∉ M.obj.nonvanishingLocus (f b)) :
    y ∉ M.obj.nonvanishingLocus (∑ b ∈ S, f b) := by
  obtain ⟨U, t, hyU⟩ := Scheme.Modules.exists_mem_trivialization M.obj y
  let e : Γ(M.obj, U) := Scheme.Modules.trivializationGenerator M.obj t
  have he_nv : U ≤ M.obj.nonvanishingLocus e :=
    (Scheme.Modules.nonvanishingLocus_trivializationGenerator t).ge
  have hrep :
      ∀ b : ι, ∃ r : Γ(Y, U), r • e = M.obj.presheaf.map (homOfLE le_top).op (f b) :=
    fun b ↦ Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he_nv
      (M.obj.presheaf.map (homOfLE le_top).op (f b))
  choose r hr using hrep
  have hsum_eq : (∑ b ∈ S, r b) • e =
      M.obj.presheaf.map (homOfLE le_top).op (∑ b ∈ S, f b) := by
    rw [Finset.sum_smul, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ hr b
  have hother_m : ∀ b ∈ S,
      Y.presheaf.germ U y hyU (r b) ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := by
    intro b hb
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    apply hother b hb
    have hy_basic : y ∈ Y.basicOpen (r b) := (Y.mem_basicOpen (r b) y hyU).mpr hu
    have hy_res : y ∈ M.obj.nonvanishingLocus (r b • e) := by
      rw [Scheme.Modules.nonvanishingLocus_smul]
      exact ⟨hy_basic, he_nv hyU⟩
    rw [hr b, Scheme.Modules.nonvanishingLocus_map] at hy_res
    exact hy_res.2
  have hsum_m : Y.presheaf.germ U y hyU (∑ b ∈ S, r b) ∈
      IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := by
    rw [map_sum]
    exact Ideal.sum_mem _ fun b hb ↦ hother_m b hb
  intro hnv
  have hy_res : y ∈ M.obj.nonvanishingLocus ((∑ b ∈ S, r b) • e) := by
    rw [hsum_eq, Scheme.Modules.nonvanishingLocus_map]
    exact ⟨hyU, hnv⟩
  rw [Scheme.Modules.nonvanishingLocus_smul] at hy_res
  exact (IsLocalRing.mem_maximalIdeal _).mp hsum_m ((Y.mem_basicOpen _ y hyU).mp hy_res.1)

/-- **Closed-point Lagrange interpolation for ample line bundles**: given an ample invertible
sheaf `A` on `Y`, an invertible sheaf `F`, and two disjoint finite sets `W₀, W₁ : Finset Y` of
closed points of `Y`, there exists `M₀ ≥ 1` such that for all `m ≥ M₀`, `A^{⊗ m} ⊗ F`
admits a global section nonvanishing at `W₀` and vanishing at `W₁`. -/
theorem exists_forall_ge_section_separated_on_closed_finsets {Y : Scheme.{u}}
    (A F : InvertibleSheaf Y) (hA : (LineBundleClass.mk A).IsAmple)
    (W₀ W₁ : Finset Y) (hdisj : Disjoint W₀ W₁)
    (hclosed : ∀ w : Y, w ∈ W₀ ∨ w ∈ W₁ → IsClosed ({w} : Set Y)) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m ≥ M₀,
      ∃ s : Γ((InvertibleSheaf.tensorPowLeft A F m).obj, ⊤),
        (∀ w ∈ W₀, w ∈ (InvertibleSheaf.tensorPowLeft A F m).obj.nonvanishingLocus s) ∧
        (∀ w ∈ W₁, w ∉ (InvertibleSheaf.tensorPowLeft A F m).obj.nonvanishingLocus s) := by
  classical
  obtain ⟨NF, hNF, hgen⟩ := hA.exists_forall_ge_isGloballyGenerated F
  by_cases hW₀ : W₀ = ∅
  · subst hW₀
    exact ⟨NF, hNF, fun m _ ↦ ⟨0, fun _ hw ↦ by simp at hw, fun w _ hw ↦ by
      rw [Scheme.Modules.nonvanishingLocus_zero] at hw; exact hw⟩⟩
  have hpt : ∀ w : W₀, ∃ (n : ℕ) (_ : 0 < n) (L : InvertibleSheaf Y)
      (_ : LineBundleClass.mk L = LineBundleClass.mk A ^ n) (h : Γ(L.obj, ⊤)),
      w.1 ∈ L.obj.nonvanishingLocus h ∧
      ∀ v ∈ W₀ ∪ W₁, v ≠ w.1 → v ∉ L.obj.nonvanishingLocus h := by
    intro w
    let Z : Set Y := ⋃ v ∈ (W₀ ∪ W₁).erase w.1, ({v} : Set Y)
    have hZ_closed : IsClosed Z :=
      isClosed_biUnion_finset fun v hv ↦
        hclosed v (Finset.mem_union.mp (Finset.mem_of_mem_erase hv))
    let U : Y.Opens := ⟨Zᶜ, hZ_closed.isOpen_compl⟩
    have hwU : w.1 ∈ U := by
      change w.1 ∉ Z
      simp only [Z, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, not_exists, not_and]
      intro v hv hvw
      subst hvw
      exact Finset.ne_of_mem_erase hv rfl
    obtain ⟨n, hn, L, hL, h, hwnv, hle, _⟩ := hA.exists_mem_nonvanishingLocus_le hwU
    refine ⟨n, hn, L, hL, h, hwnv, fun v hv hvw hvnv ↦ ?_⟩
    have hvU : v ∈ Zᶜ := hle hvnv
    apply hvU
    exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_erase.mpr ⟨hvw, hv⟩, Set.mem_singleton v⟩
  choose nw hnw_pos Lw hLw hw hwnv hw_other using hpt
  let N₂ : ℕ := ∏ w : W₀, nw w
  have hN₂_pos : 0 < N₂ := Finset.prod_pos fun w _ ↦ hnw_pos w
  have hH : ∀ w : W₀, ∃ H : Γ((InvertibleSheaf.npow A N₂).obj, ⊤),
      w.1 ∈ (InvertibleSheaf.npow A N₂).obj.nonvanishingLocus H ∧
      ∀ v ∈ W₀ ∪ W₁, v ≠ w.1 →
        v ∉ (InvertibleSheaf.npow A N₂).obj.nonvanishingLocus H := by
    intro w
    let q : ℕ := N₂ / nw w
    have hdvd : nw w ∣ N₂ := Finset.dvd_prod_of_mem nw (Finset.mem_univ w)
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hN₂_pos hdvd) (hnw_pos w)
    have hmul_eq : nw w * q = N₂ := Nat.mul_div_cancel' hdvd
    let PowL := InvertibleSheaf.npow (Lw w) q
    let hPow : Γ(PowL.obj, ⊤) := InvertibleSheaf.npowSection (Lw w) q ⊤ (hw w)
    have hPow_nv : PowL.obj.nonvanishingLocus hPow = (Lw w).obj.nonvanishingLocus (hw w) :=
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos (Lw w) hq_pos ⊤ (hw w)
    have hmk : LineBundleClass.mk PowL = LineBundleClass.mk (InvertibleSheaf.npow A N₂) := by
      rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, hLw w, ← pow_mul, hmul_eq]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    refine ⟨e.hom.app ⊤ hPow, ?_, ?_⟩
    · rw [Scheme.Modules.nonvanishingLocus_hom_app, hPow_nv]
      exact hwnv w
    · intro v hv hvw hvnv
      rw [Scheme.Modules.nonvanishingLocus_hom_app, hPow_nv] at hvnv
      exact hw_other w v hv hvw hvnv
  choose Hw hHwnv hHw_other using hH
  refine ⟨N₂ + NF, by omega, fun m hm ↦ ?_⟩
  let N₁ : ℕ := m - N₂
  have hN₁ : NF ≤ N₁ := by omega
  have hm_eq : N₂ + N₁ = m := Nat.add_sub_of_le (by omega)
  let F₁ := InvertibleSheaf.tensorPowLeft A F N₁
  have hF₁_gen : F₁.IsGloballyGenerated :=
    (hgen N₁ hN₁ F₁ (InvertibleSheaf.mk_tensorPowLeft A F N₁)).1
  have hs_pt : ∀ w : W₀, ∃ sw : Γ(F₁.obj, ⊤), w.1 ∈ F₁.obj.nonvanishingLocus sw := by
    intro w
    rw [InvertibleSheaf.isGloballyGenerated_iff] at hF₁_gen
    exact hF₁_gen w.1
  choose sw hsw using hs_pt
  let E := InvertibleSheaf.tensorPowLeft A F m
  have hmk_prod : LineBundleClass.mk
      (InvertibleSheaf.tensorProduct (InvertibleSheaf.npow A N₂) F₁) =
      LineBundleClass.mk E := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_tensorPowLeft, InvertibleSheaf.mk_tensorPowLeft,
      ← mul_assoc, ← pow_add, hm_eq]
  obtain ⟨eProd⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_prod
  let tw (w : W₀) : Γ(E.obj, ⊤) :=
    eProd.hom.app ⊤
      (InvertibleSheaf.tmulSection (InvertibleSheaf.npow A N₂) F₁ ⊤ (Hw w) (sw w))
  have htw_nv : ∀ w : W₀, w.1 ∈ E.obj.nonvanishingLocus (tw w) := by
    intro w
    dsimp only [tw]
    rw [Scheme.Modules.nonvanishingLocus_hom_app, InvertibleSheaf.nonvanishingLocus_tmulSection]
    exact ⟨hHwnv w, hsw w⟩
  have htw_other : ∀ w : W₀, ∀ v ∈ W₀ ∪ W₁, v ≠ w.1 →
      v ∉ E.obj.nonvanishingLocus (tw w) := by
    intro w v hv hvw hvnv
    dsimp only [tw] at hvnv
    rw [Scheme.Modules.nonvanishingLocus_hom_app,
      InvertibleSheaf.nonvanishingLocus_tmulSection] at hvnv
    exact hHw_other w v hv hvw hvnv.1
  refine ⟨∑ w : W₀, tw w, fun w hwW₀ ↦ ?_, fun v hvW₁ ↦ ?_⟩
  · refine mem_nonvanishingLocus_sum_of_mem_of_notMem E Finset.univ tw
      (Finset.mem_univ ⟨w, hwW₀⟩) (htw_nv ⟨w, hwW₀⟩) fun b _ hbw ↦ ?_
    exact htw_other b w (Finset.mem_union_left W₁ hwW₀) (fun h ↦ hbw (Subtype.ext h.symm))
  · refine notMem_nonvanishingLocus_sum E Finset.univ tw fun b _ ↦ ?_
    have hne : v ≠ b.1 := fun h ↦ Finset.disjoint_left.mp hdisj b.2 (h ▸ hvW₁)
    exact htw_other b v (Finset.mem_union_right W₀ hvW₁) hne

end AmpleInterpolation

end AlgebraicGeometry
