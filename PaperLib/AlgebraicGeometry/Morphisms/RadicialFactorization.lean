module

public import PaperLib.AlgebraicGeometry.Morphisms.SeparableNormalization

/-!
# Global Radicial–Separable Factorization and Uniqueness Over Normal Schemes

This module establishes the global properties, universal uniqueness, and normal rigidity of the
global separable normalization `f.separableNormalization` constructed in
`PaperLib.AlgebraicGeometry.Morphisms.SeparableNormalization`:

1. **Global properties and radicial–separable factorization**: proves integrality, dominance, and
   surjectivity of `f.fromSeparableNormalization`, integrality of `f.separableNormalization`,
   universal homeomorphism and separability for integral dominant morphisms, normality inheritance
   (`TauCeti.AlgebraicGeometry.IsNormalScheme`), and the global `IsFrobCover`–separable
   factorization for finite dominant morphisms over locally Noetherian bases
   (`exists_isFrobCover_isSeparableMorphism_factorization`).
2. **Universal property and uniqueness over normal schemes**: proves the factorization identities
   `toSeparableNormalization_separableNormalizationDesc` and
   `separableNormalizationDesc_fromSeparableNormalization`, uniqueness over $Y$
   (`separableNormalizationDesc_unique`, `existsUnique_separableNormalizationDesc`), and scheme
   isomorphism over normal intermediate schemes (`isIso_separableNormalizationDesc`,
   `separableNormalizationIso`).
3. **Nontrivial characteristic-$2$ witness**: verifies on $\mathrm{Spec}(\mathbb{F}_2[T])$ that the
   Frobenius endomorphism $T \mapsto T^2$ has nontrivial normal separable normalization with
   non-isomorphism `IsFrobCover` first factor and isomorphism second factor
   (`frobenius_polynomial_zmod_two_separableNormalization`).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.instIsIntegralHomFromSeparableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.instIsIntegralSeparableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.isUniversalHomeomorphism_toSeparableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.isSeparableMorphism_fromSeparableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.isNormalScheme_separableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.isFrobCover_toSeparableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.isFinite_fromSeparableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.exists_isFrobCover_isSeparableMorphism_factorization`
* `AlgebraicGeometry.Scheme.Hom.toSeparableNormalization_separableNormalizationDesc`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalizationDesc_fromSeparableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalization_hom_ext`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalizationDesc_unique`,
  `AlgebraicGeometry.Scheme.Hom.existsUnique_separableNormalizationDesc`,
  `AlgebraicGeometry.Scheme.Hom.isIso_separableNormalizationDesc`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalizationIso`
* `AlgebraicGeometry.Scheme.Hom.frobenius_polynomial_zmod_two_separableNormalization`
-/

@[expose] public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

section Helpers

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]

private noncomputable abbrev sepSubring (U : Y.Opens) : Subring Γ(X, f ⁻¹ᵁ U) :=
  @Subalgebra.toSubring _ _ _ _ (f.appAlgebra U) (f.separableNormalizationSubalgebra U)

private lemma isEmpty_spec_sepSubring_of_not_nonempty {U : Y.Opens}
    (hUn : ¬ Nonempty U) : IsEmpty (Spec (.of (sepSubring f U))) :=
  have := f.subsingleton_separableNormalizationSubalgebra_of_not_nonempty hUn
  PrimeSpectrum.isEmpty_iff_subsingleton.mpr inferInstance

private lemma isIso_specMap_sepSubring_subtype_of_not_nonempty {U : Y.Opens}
    (hUn : ¬ Nonempty U) : IsIso (Spec.map (CommRingCat.ofHom (sepSubring f U).subtype)) := by
  have : Subsingleton Γ(Y, U) :=
    CommRingCat.subsingleton_of_isTerminal
      (Y.sheaf.isTerminalOfEqEmpty (eq_bot_iff.mpr fun x hx ↦ hUn ⟨⟨x, hx⟩⟩))
  have : Subsingleton Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.codomain_trivial
  have : IsEmpty (Spec (.of Γ(X, f ⁻¹ᵁ U))) := PrimeSpectrum.isEmpty_iff_subsingleton.mpr ‹_›
  have := isEmpty_spec_sepSubring_of_not_nonempty f hUn
  exact isIso_of_isEmpty _

end Helpers

section GlobalProperties

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]

section QcqsProperties

variable [QuasiCompact f] [QuasiSeparated f]

private lemma prop_fromSeparableNormalization_of_forall_affineOpens
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (hP : ∀ U : Y.affineOpens,
      P (Spec.map (f.separableNormalizationDiagramMap.app (.op U.1)))) :
    P f.fromSeparableNormalization := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _ (iSup_affineOpens_eq_top Y)]
  intro U
  have hU : IsAffineOpen U.1 := U.2
  let U' : Y.AffineZariskiSite := ⟨U.1, hU⟩
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let e := IsOpenImmersion.isoOfRangeEq (f.fromSeparableNormalization ⁻¹ᵁ U.1).ι
    (f.separableNormalizationChart U')
    (by simpa using congrArg SetLike.coe (f.fromSeparableNormalization_preimage U'))
  have heq : (e.inv ≫ f.fromSeparableNormalization ∣_ U.1) ≫ hU.isoSpec.hom =
      Spec.map (CommRingCat.ofHom
        (let _ := f.appAlgebra U'.toOpens
        algebraMap Γ(Y, U'.toOpens) (f.separableNormalizationSubalgebra U'.toOpens))) := by
    apply (cancel_mono hU.fromSpec).mp
    rw [Category.assoc, hU.isoSpec_hom_fromSpec, Category.assoc,
      morphismRestrict_ι, IsOpenImmersion.isoOfRangeEq_inv_fac_assoc]
    exact f.ι_fromSeparableNormalization U'
  rw [← MorphismProperty.cancel_left_of_respectsIso P e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso P _ hU.isoSpec.hom, heq]
  exact hP U

/-- The structure morphism `f.fromSeparableNormalization` is an integral morphism of schemes. -/
instance instIsIntegralHomFromSeparableNormalization :
    IsIntegralHom f.fromSeparableNormalization := by
  have : IsZariskiLocalAtTarget @IsIntegralHom.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ IsIntegralHom.hasAffineProperty
  refine prop_fromSeparableNormalization_of_forall_affineOpens f @IsIntegralHom fun U ↦ ?_
  refine IsIntegralHom.SpecMap_iff.mpr fun x ↦ ?_
  obtain ⟨p, hp_monic, hp_eval⟩ := x.2.1
  exact ⟨p, hp_monic, Subtype.ext ((Polynomial.hom_eval₂ p
    (f.separableNormalizationDiagramMap.app (.op U.1)).hom (sepSubring f U.1).subtype x).trans
      hp_eval)⟩

/-- `f.toSeparableNormalization` is quasi-compact. -/
instance instQuasiCompactToSeparableNormalization : QuasiCompact f.toSeparableNormalization := by
  apply MorphismProperty.of_postcomp (W := @QuasiCompact) (W' := @QuasiSeparated)
    f.toSeparableNormalization f.fromSeparableNormalization
  · infer_instance
  · rw [f.toSeparableNormalization_fromSeparableNormalization]; infer_instance

/-- `f.toSeparableNormalization` is quasi-separated. -/
instance instQuasiSeparatedToSeparableNormalization :
    QuasiSeparated f.toSeparableNormalization := by
  suffices QuasiSeparated (f.toSeparableNormalization ≫ f.fromSeparableNormalization) from
    .of_comp f.toSeparableNormalization f.fromSeparableNormalization
  rw [f.toSeparableNormalization_fromSeparableNormalization]; infer_instance

/-- `f.separableNormalization` is a reduced scheme. -/
instance instIsReducedSeparableNormalization : IsReduced f.separableNormalization := by
  have (i : f.separableNormalizationOpenCover.I₀) :
      IsReduced (f.separableNormalizationOpenCover.X i) := by
    let i' : Y.AffineZariskiSite := i
    have : _root_.IsReduced (sepSubring f i'.toOpens) :=
      isReduced_of_injective (sepSubring f i'.toOpens).subtype Subtype.val_injective
    exact (affine_isReduced_iff (.of (sepSubring f i'.toOpens))).mpr this
  exact .of_openCover _ f.separableNormalizationOpenCover

private lemma toSeparableNormalization_genericPoint_mem_of_nonempty
    {W : Set f.separableNormalization} (hWo : IsOpen W) (hWn : W.Nonempty) :
    f.toSeparableNormalization (genericPoint X) ∈ W := by
  obtain ⟨z, hzW⟩ := hWn
  obtain ⟨V, p, rfl⟩ := f.separableNormalizationOpenCover.exists_eq z
  let V' : Y.AffineZariskiSite := V
  have hfV : f.separableNormalizationOpenCover.f V = f.separableNormalizationChart V' := rfl
  rw [hfV] at hzW
  have hp_prime : (p : PrimeSpectrum (sepSubring f V'.toOpens)).asIdeal.IsPrime := p.isPrime
  have : Nontrivial (sepSubring f V'.toOpens) :=
    ⟨⟨0, 1, fun h01 ↦ hp_prime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ (h01 ▸ p.asIdeal.zero_mem) isUnit_one)⟩⟩
  have hVn : Nonempty V'.toOpens := by
    by_contra hVe
    have := f.subsingleton_separableNormalizationSubalgebra_of_not_nonempty hVe
    exact false_of_nontrivial_of_subsingleton (sepSubring f V'.toOpens)
  have hηY : genericPoint Y ∈ V'.toOpens :=
    ((genericPoint_spec Y).mem_open_set_iff V'.toOpens.isOpen).mpr (by simpa using hVn)
  let W₀ : X.Opens := f ⁻¹ᵁ V'.toOpens
  have hηX : genericPoint X ∈ W₀ := f.genericPoint_mem_preimage hηY
  have : IsDomain Γ(X, W₀) := IsIntegral.component_integral W₀
  have : IsDomain (sepSubring f V'.toOpens) := Subring.instIsDomainSubtypeMem _
  let q₀ : Spec (X.presheaf.stalk (genericPoint X)) :=
    IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X))
  have htoSpec_η : W₀.toSpecΓ ⟨genericPoint X, hηX⟩ = (⊥ : PrimeSpectrum Γ(X, W₀)) := by
    have hpt : W₀.fromSpecStalkOfMem (genericPoint X) hηX q₀ = ⟨genericPoint X, hηX⟩ := by
      apply Subtype.ext
      change (W₀.fromSpecStalkOfMem (genericPoint X) hηX ≫ W₀.ι) q₀ = genericPoint X
      rw [Scheme.Opens.fromSpecStalkOfMem_ι]; exact Scheme.fromSpecStalk_closedPoint
    rw [← hpt, ← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_toSpecΓ]
    have hq₀ : (q₀ : PrimeSpectrum X.functionField).asIdeal = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun x hx ↦ by_contra fun hx0 ↦
        (q₀ : PrimeSpectrum X.functionField).isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_ne_zero.mpr hx0))
    apply PrimeSpectrum.ext; ext s
    change X.presheaf.germ W₀ (genericPoint X) hηX s ∈
      (q₀ : PrimeSpectrum (X.presheaf.stalk (genericPoint X))).asIdeal ↔ s = 0
    rw [hq₀, Ideal.mem_bot]
    exact map_eq_zero_iff _ (germ_injective_of_isIntegral X (genericPoint X) hηX)
  have hsub_bot : Spec.map (CommRingCat.ofHom (sepSubring f V'.toOpens).subtype)
      (⊥ : PrimeSpectrum Γ(X, W₀)) = (⊥ : PrimeSpectrum (sepSubring f V'.toOpens)) := by
    apply PrimeSpectrum.ext; ext x
    change x.1 ∈ (⊥ : Ideal Γ(X, W₀)) ↔ x ∈ (⊥ : Ideal (sepSubring f V'.toOpens))
    rw [Ideal.mem_bot, Ideal.mem_bot, Subtype.ext_iff]; rfl
  have hbot_mem : (⊥ : PrimeSpectrum (sepSubring f V'.toOpens)) ∈
      (f.separableNormalizationChart V') ⁻¹' W := by
    have hopen : IsOpen ((f.separableNormalizationChart V') ⁻¹' W) :=
      hWo.preimage (f.separableNormalizationChart V').continuous
    have hgen := genericPoint_spec (Spec (.of (sepSubring f V'.toOpens)))
    rw [genericPoint_eq_bot_of_affine] at hgen
    exact (hgen.mem_open_set_iff hopen).mpr ⟨p, trivial, hzW⟩
  have heval : f.toSeparableNormalization (genericPoint X) = f.separableNormalizationChart V'
      (Spec.map (CommRingCat.ofHom (sepSubring f V'.toOpens).subtype)
        (W₀.toSpecΓ ⟨genericPoint X, hηX⟩)) :=
    congr($(f.ι_toSeparableNormalization V') ⟨genericPoint X, hηX⟩)
  rw [heval, htoSpec_η, hsub_bot]
  exact hbot_mem

/-- `f.toSeparableNormalization` is a dominant morphism of schemes. -/
instance instIsDominantToSeparableNormalization : IsDominant f.toSeparableNormalization := by
  refine ⟨denseRange_iff_closure_range.mpr (Set.eq_univ_of_forall fun z ↦ ?_)⟩
  rw [mem_closure_iff]
  exact fun W hWo hzW ↦ ⟨f.toSeparableNormalization (genericPoint X),
    toSeparableNormalization_genericPoint_mem_of_nonempty f hWo ⟨z, hzW⟩, ⟨genericPoint X, rfl⟩⟩

/-- The global separable normalization `f.separableNormalization` is an integral scheme. -/
instance instIsIntegralSeparableNormalization : IsIntegral f.separableNormalization :=
  have := f.toSeparableNormalization.irreducibleSpace_of_isDominant
  isIntegral_of_irreducibleSpace_of_isReduced f.separableNormalization

/-- `f.fromSeparableNormalization` is a dominant morphism of schemes. -/
instance instIsDominantFromSeparableNormalization : IsDominant f.fromSeparableNormalization := by
  have : IsDominant (f.toSeparableNormalization ≫ f.fromSeparableNormalization) := by
    rw [f.toSeparableNormalization_fromSeparableNormalization]; infer_instance
  exact IsDominant.of_comp f.toSeparableNormalization f.fromSeparableNormalization

/-- `f.fromSeparableNormalization` is surjective. -/
instance instSurjectiveFromSeparableNormalization : Surjective f.fromSeparableNormalization :=
  surjective_of_isDominant_of_isClosed_range f.fromSeparableNormalization
    f.fromSeparableNormalization.isClosedMap.isClosed_range

end QcqsProperties

/-- When $f$ is an affine morphism, `f.toSeparableNormalization` is affine. -/
instance instIsAffineHomToSeparableNormalization [IsAffineHom f] :
    IsAffineHom f.toSeparableNormalization := by
  apply MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated)
    f.toSeparableNormalization f.fromSeparableNormalization
  · infer_instance
  · rw [f.toSeparableNormalization_fromSeparableNormalization]; infer_instance

private lemma prop_toSeparableNormalization_of_forall_affineOpens [IsAffineHom f]
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (hP : ∀ U : Y.AffineZariskiSite,
      P (Spec.map (CommRingCat.ofHom (sepSubring f U.toOpens).subtype))) :
    P f.toSeparableNormalization := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := P)
    f.separableNormalizationOpenCover).mpr fun U ↦ ?_
  let U' : Y.AffineZariskiSite := U
  change P (pullback.snd f.toSeparableNormalization (f.separableNormalizationChart U'))
  have hrange : Set.range (pullback.fst f.toSeparableNormalization
      (f.separableNormalizationChart U')) = Set.range (f ⁻¹ᵁ U'.toOpens).ι := by
    rw [Pullback.range_fst, Opens.range_ι, ← Hom.coe_opensRange,
      ← f.fromSeparableNormalization_preimage U', ← Scheme.Hom.coe_preimage,
      ← Scheme.Hom.comp_preimage, f.toSeparableNormalization_fromSeparableNormalization]
  let e := IsOpenImmersion.isoOfRangeEq
    (pullback.fst f.toSeparableNormalization (f.separableNormalizationChart U'))
    (f ⁻¹ᵁ U'.toOpens).ι hrange
  have hpre : IsAffineOpen (f ⁻¹ᵁ U'.toOpens) := U'.2.preimage f
  rw [← MorphismProperty.cancel_left_of_respectsIso P (e ≪≫ hpre.isoSpec).inv]
  have hmap_eq : (e ≪≫ hpre.isoSpec).inv ≫
      pullback.snd f.toSeparableNormalization (f.separableNormalizationChart U') =
      Spec.map (CommRingCat.ofHom (sepSubring f U'.toOpens).subtype) := by
    rw [← cancel_mono (f.separableNormalizationChart U'), Category.assoc,
      ← pullback.condition, ← Category.assoc]
    have he_fst : e.inv ≫
        pullback.fst f.toSeparableNormalization (f.separableNormalizationChart U') =
        (f ⁻¹ᵁ U'.toOpens).ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    simp only [Iso.trans_inv, Category.assoc, he_fst]
    rw [f.ι_toSeparableNormalization U', ← Category.assoc, ← Category.assoc,
      show hpre.isoSpec.inv ≫ (f ⁻¹ᵁ U'.toOpens).toSpecΓ = 𝟙 _ by
        rw [Iso.inv_comp_eq]; exact hpre.isoSpec_hom.symm,
      Category.id_comp]
  rw [hmap_eq]; exact hP U'

private noncomputable def sepSubringEquiv (U : Y.Opens) [Nonempty U] :
    let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.appAlgebra U
    let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
    let _ : Algebra Γ(Y, U) X.functionField := f.sectionFunctionFieldAlgebra U
    have := f.isScalarTower_section_functionField U
    have := f.isScalarTower_section_preimage_functionField U
    sepSubring f U ≃+*
      separableInterSubalgebra Γ(Y, U) Y.functionField X.functionField Γ(X, f ⁻¹ᵁ U) :=
  let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.appAlgebra U
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  let _ : Algebra Γ(Y, U) X.functionField := f.sectionFunctionFieldAlgebra U
  have := f.isScalarTower_section_functionField U
  have := f.isScalarTower_section_preimage_functionField U
  RingEquiv.subringCongr (congrArg Subalgebra.toSubring
    (f.separableNormalizationSubalgebra_eq_separableInterSubalgebra U))

/-- For any integral dominant morphism $f : X \to Y$ between integral schemes,
`f.toSeparableNormalization` is a universal homeomorphism. -/
instance isUniversalHomeomorphism_toSeparableNormalization [IsIntegralHom f] :
    IsUniversalHomeomorphism f.toSeparableNormalization :=
  prop_toSeparableNormalization_of_forall_affineOpens f @IsUniversalHomeomorphism fun U ↦ by
    by_cases hUn : Nonempty U.toOpens
    · have hpre : IsAffineOpen (f ⁻¹ᵁ U.toOpens) := U.2.preimage f
      let _ : Algebra Γ(Y, U.toOpens) Γ(X, f ⁻¹ᵁ U.toOpens) := f.appAlgebra U.toOpens
      let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
      let _ : Algebra Γ(Y, U.toOpens) X.functionField := f.sectionFunctionFieldAlgebra U.toOpens
      have := f.isScalarTower_section_functionField U.toOpens
      have := f.isScalarTower_section_preimage_functionField U.toOpens
      have : IsDomain Γ(X, f ⁻¹ᵁ U.toOpens) := IsIntegral.component_integral (f ⁻¹ᵁ U.toOpens)
      have := functionField_isFractionRing_of_isAffineOpen X (f ⁻¹ᵁ U.toOpens) hpre
      have : Algebra.IsIntegral Γ(Y, U.toOpens) Γ(X, f ⁻¹ᵁ U.toOpens) :=
        algebraMap_isIntegral_iff.mp (f.isIntegral_app U.toOpens U.2)
      let eSub := sepSubringEquiv f U.toOpens
      have hsub_comp : (sepSubring f U.toOpens).subtype =
          (separableInterSubalgebra Γ(Y, U.toOpens) Y.functionField X.functionField
            Γ(X, f ⁻¹ᵁ U.toOpens)).val.toRingHom.comp eSub.toRingHom := rfl
      rw [hsub_comp, CommRingCat.ofHom_comp, Spec.map_comp]
      have : IsIso (Spec.map (CommRingCat.ofHom eSub.toRingHom)) :=
        inferInstanceAs (IsIso (Scheme.Spec.mapIso eSub.toCommRingCatIso.op).hom)
      have := isUniversalHomeomorphism_specMap_separableInterSubalgebra_val
        Γ(Y, U.toOpens) Y.functionField X.functionField Γ(X, f ⁻¹ᵁ U.toOpens)
      exact MorphismProperty.comp_mem @IsUniversalHomeomorphism _ _ inferInstance inferInstance
    · have := isIso_specMap_sepSubring_subtype_of_not_nonempty f hUn; infer_instance

/-- For any integral dominant morphism $f : X \to Y$ between integral schemes,
`f.fromSeparableNormalization` is a separable morphism (`IsSeparableMorphism`). -/
theorem isSeparableMorphism_fromSeparableNormalization [IsIntegralHom f] :
    f.fromSeparableNormalization.IsSeparableMorphism := by
  obtain ⟨_, ⟨U : Y.Opens, hU, rfl⟩, hηU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint Y)) isOpen_univ
  let U' : Y.AffineZariskiSite := ⟨U, hU⟩
  have : Nonempty U := ⟨⟨genericPoint Y, hηU⟩⟩
  have hpre : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  let A := Γ(Y, U); let B := Γ(X, f ⁻¹ᵁ U); let K := Y.functionField; let L := X.functionField
  let _ : Algebra A B := f.appAlgebra U
  let _ : Algebra K L := f.functionFieldAlgebra
  let _ : Algebra A L := f.sectionFunctionFieldAlgebra U
  have := f.isScalarTower_section_functionField U
  have := f.isScalarTower_section_preimage_functionField U
  have : IsDomain A := IsIntegral.component_integral U
  have : IsDomain B := IsIntegral.component_integral (f ⁻¹ᵁ U)
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  have := functionField_isFractionRing_of_isAffineOpen X (f ⁻¹ᵁ U) hpre
  have : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp (f.isIntegral_app U hU)
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr <| by
    change Function.Injective (f.app U); rw [f.app_eq_appLE]
    exact f.appLE_injective_of_isDominant U (f ⁻¹ᵁ U) le_rfl
  let eSub := (sepSubringEquiv f U).symm
  let isoSub : Spec (.of (sepSubring f U)) ≅ Spec (.of (separableInterSubalgebra A K L B)) :=
    Scheme.Spec.mapIso eSub.toCommRingCatIso.op
  have : IsDomain (sepSubring f U) := Subring.instIsDomainSubtypeMem _
  have : IsDomain (separableInterSubalgebra A K L B) := eSub.toMulEquiv.isDomain _
  let ιZ := f.separableNormalizationChart U'
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : IsOpenImmersion (isoSub.inv ≫ ιZ) :=
    MorphismProperty.comp_mem @IsOpenImmersion _ _ inferInstance inferInstance
  have hcomp_iso : (isoSub.inv ≫ ιZ) ≫ f.fromSeparableNormalization =
      Spec.map (CommRingCat.ofHom (algebraMap A (separableInterSubalgebra A K L B))) ≫
        hU.fromSpec := by
    dsimp only [isoSub, ιZ]
    rw [Category.assoc, f.ι_fromSeparableNormalization U']
    have hmap_eSub : isoSub.inv = Spec.map eSub.toCommRingCatIso.inv := rfl
    rw [hmap_eSub, ← Category.assoc, ← Spec.map_comp]; congr 2
  have hsep_rhs : (Spec.map (CommRingCat.ofHom
      (algebraMap A (separableInterSubalgebra A K L B))) ≫ hU.fromSpec).IsSeparableMorphism :=
    (isSeparableMorphism_specMap_separableInterSubalgebra A K L B).comp
      (.of_isIso_functionFieldMap hU.fromSpec)
  exact (isSeparableMorphism_comp_left_iff_of_isIso_functionFieldMap
    (isoSub.inv ≫ ιZ) f.fromSeparableNormalization).mp
    ((isSeparableMorphism_congr hcomp_iso).mpr hsep_rhs)

/-- When $f : X \to Y$ is integral and dominant between integral schemes and $X$ is a normal scheme
(`TauCeti.AlgebraicGeometry.IsNormalScheme`), `f.separableNormalization` is a normal scheme. -/
instance isNormalScheme_separableNormalization [IsIntegralHom f] [IsNormalScheme X] :
    IsNormalScheme f.separableNormalization := by
  rw [isNormalScheme_iff_openCover f.separableNormalizationOpenCover]
  intro U; let U' : Y.AffineZariskiSite := U
  change IsNormalScheme (Spec (.of (sepSubring f U'.toOpens)))
  by_cases hUn : Nonempty U'.toOpens
  · have hpre : IsAffineOpen (f ⁻¹ᵁ U'.toOpens) := U'.2.preimage f
    let _ : Algebra Γ(Y, U'.toOpens) Γ(X, f ⁻¹ᵁ U'.toOpens) := f.appAlgebra U'.toOpens
    let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
    let _ : Algebra Γ(Y, U'.toOpens) X.functionField := f.sectionFunctionFieldAlgebra U'.toOpens
    have := f.isScalarTower_section_functionField U'.toOpens
    have := f.isScalarTower_section_preimage_functionField U'.toOpens
    have : IsDomain Γ(X, f ⁻¹ᵁ U'.toOpens) := IsIntegral.component_integral (f ⁻¹ᵁ U'.toOpens)
    have := functionField_isFractionRing_of_isAffineOpen X (f ⁻¹ᵁ U'.toOpens) hpre
    have : IsIntegrallyClosed Γ(X, f ⁻¹ᵁ U'.toOpens) :=
      IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hpre
    have : IsIntegrallyClosedIn Γ(X, f ⁻¹ᵁ U'.toOpens) X.functionField :=
      (isIntegrallyClosed_iff_isIntegrallyClosedIn X.functionField).mp ‹_›
    have := isIntegrallyClosed_separableInterSubalgebra Γ(Y, U'.toOpens) Y.functionField
      X.functionField Γ(X, f ⁻¹ᵁ U'.toOpens)
    have : IsDomain (sepSubring f U'.toOpens) := Subring.instIsDomainSubtypeMem _
    have : IsIntegrallyClosed (sepSubring f U'.toOpens) :=
      .of_equiv (sepSubringEquiv f U'.toOpens).symm
    exact isNormalScheme_Spec (.of (sepSubring f U'.toOpens))
  · have := isEmpty_spec_sepSubring_of_not_nonempty f hUn
    exact isNormalScheme_iff_forall_stalk.mpr isEmptyElim

/-- For any finite dominant morphism $f : X \to Y$ between integral schemes,
`f.toSeparableNormalization : X ⟶ f.separableNormalization` is a Frobenius cover (`IsFrobCover`). -/
instance isFrobCover_toSeparableNormalization [IsFinite f] :
    IsFrobCover f.toSeparableNormalization :=
  prop_toSeparableNormalization_of_forall_affineOpens f @IsFrobCover fun U ↦ by
    by_cases hUn : Nonempty U.toOpens
    · have hpre : IsAffineOpen (f ⁻¹ᵁ U.toOpens) := U.2.preimage f
      let _ : Algebra Γ(Y, U.toOpens) Γ(X, f ⁻¹ᵁ U.toOpens) := f.appAlgebra U.toOpens
      let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
      let _ : Algebra Γ(Y, U.toOpens) X.functionField := f.sectionFunctionFieldAlgebra U.toOpens
      have := f.isScalarTower_section_functionField U.toOpens
      have := f.isScalarTower_section_preimage_functionField U.toOpens
      have : IsDomain Γ(X, f ⁻¹ᵁ U.toOpens) := IsIntegral.component_integral (f ⁻¹ᵁ U.toOpens)
      have := functionField_isFractionRing_of_isAffineOpen X (f ⁻¹ᵁ U.toOpens) hpre
      have : Module.Finite Γ(Y, U.toOpens) Γ(X, f ⁻¹ᵁ U.toOpens) :=
        RingHom.finite_algebraMap.mp (f.finite_app U.toOpens U.2)
      let eSub := sepSubringEquiv f U.toOpens
      have hsub_comp : (sepSubring f U.toOpens).subtype =
          (separableInterSubalgebra Γ(Y, U.toOpens) Y.functionField X.functionField
            Γ(X, f ⁻¹ᵁ U.toOpens)).val.toRingHom.comp eSub.toRingHom := rfl
      rw [hsub_comp, CommRingCat.ofHom_comp, Spec.map_comp]
      have : IsIso (Spec.map (CommRingCat.ofHom eSub.toRingHom)) :=
        inferInstanceAs (IsIso (Scheme.Spec.mapIso eSub.toCommRingCatIso.op).hom)
      have := isFrobCover_specMap_separableInterSubalgebra_val
        Γ(Y, U.toOpens) Y.functionField X.functionField Γ(X, f ⁻¹ᵁ U.toOpens)
      infer_instance
    · have := isIso_specMap_sepSubring_subtype_of_not_nonempty f hUn; infer_instance

/-- Over a locally Noetherian target $Y$, if $f : X \to Y$ is finite and dominant between integral
schemes, then `f.fromSeparableNormalization` is finite. -/
instance isFinite_fromSeparableNormalization [IsFinite f] [IsLocallyNoetherian Y] :
    IsFinite f.fromSeparableNormalization := by
  rw [IsFinite.iff_isIntegralHom_and_locallyOfFiniteType]
  refine ⟨inferInstance, ?_⟩
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget _ _
      instHasRingHomPropertyLocallyOfFiniteTypeFiniteType
  refine prop_fromSeparableNormalization_of_forall_affineOpens f @LocallyOfFiniteType fun U ↦ ?_
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  refine RingHom.Finite.to_finiteType ?_
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let _ : Algebra Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := f.appAlgebra U.1
  let _ : Algebra Γ(Y, U.1) (f.separableNormalizationDiagram.obj (.op U.1)) :=
    (f.separableNormalizationDiagramMap.app (.op U.1)).hom.toAlgebra
  have : Module.Finite Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) :=
    RingHom.finite_algebraMap.mp (f.finite_app U.1 U.2)
  have : _root_.IsNoetherian Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) :=
    isNoetherian_of_isNoetherianRing_of_finite Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1)
  let lin : (f.separableNormalizationDiagram.obj (.op U.1)) →ₗ[Γ(Y, U.1)] Γ(X, f ⁻¹ᵁ U.1) :=
    { toFun := (sepSubring f U.1).subtype, map_add' := map_add _, map_smul' := fun _ _ ↦ rfl }
  have : _root_.IsNoetherian Γ(Y, U.1) (f.separableNormalizationDiagram.obj (.op U.1)) :=
    isNoetherian_of_ker_bot lin (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
  exact RingHom.finite_algebraMap.mpr (Module.IsNoetherian.finite Γ(Y, U.1) _)

/-- **Global Radicial–Separable Factorization**: every finite dominant morphism $f : X \to Y$
between integral schemes with $Y$ locally Noetherian factors through an integral scheme $Z$
(`f.separableNormalization`) into an `IsFrobCover` followed by a finite surjective dominant
separable morphism. -/
theorem exists_isFrobCover_isSeparableMorphism_factorization [IsFinite f] [IsLocallyNoetherian Y] :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (p : X ⟶ Z) (q : Z ⟶ Y) (_ : IsDominant q),
      p ≫ q = f ∧ IsFrobCover p ∧ IsFinite q ∧ Surjective q ∧ q.IsSeparableMorphism :=
  ⟨f.separableNormalization, inferInstance, f.toSeparableNormalization,
    f.fromSeparableNormalization, inferInstance,
    f.toSeparableNormalization_fromSeparableNormalization, inferInstance, inferInstance,
    inferInstance, f.isSeparableMorphism_fromSeparableNormalization⟩

end GlobalProperties

section UniversalPropertyAndNormalUniqueness

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]
  [QuasiCompact f] [QuasiSeparated f]

/-- Composing `f.toSeparableNormalization` with the universal descent morphism
`f.separableNormalizationDesc p q hpq hq` recovers `p`. -/
@[reassoc (attr := simp)]
theorem toSeparableNormalization_separableNormalizationDesc [IsIntegral Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [IsIntegralHom q] [IsDominant q] (hpq : f = p ≫ q)
    (hq : q.IsSeparableMorphism) :
    f.toSeparableNormalization ≫ f.separableNormalizationDesc p q hpq hq = p := by
  refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover (fun U : Y.affineOpens ↦ f ⁻¹ᵁ U.1)
    (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y))) _ _ fun U ↦ ?_
  let U' : Y.AffineZariskiSite := ⟨U.1, U.2⟩
  refine (f.ι_toSeparableNormalization_assoc U' _).trans ?_
  rw [f.ι_separableNormalizationDesc p q hpq hq U', ← Spec.map_comp_assoc]
  have hcomp : CommRingCat.ofHom
      ((p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) (by simp [hpq])).hom.codRestrict
        (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U'.toOpens)
          (f.separableNormalizationSubalgebra U'.toOpens))
        (f.appLE_mem_separableNormalizationSubalgebra p q hpq hq U'.2)) ≫
      CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U'.toOpens)
        (f.separableNormalizationSubalgebra U'.toOpens)).subtype =
      p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) (by simp [hpq]) := by ext c; rfl
  rw [hcomp]
  change (f ⁻¹ᵁ U'.toOpens).toSpecΓ ≫
    Spec.map (p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) (by simp [hpq])) ≫
    (U'.2.preimage q).fromSpec = (f ⁻¹ᵁ U'.toOpens).ι ≫ p
  simp

/-- Composing the universal descent morphism `f.separableNormalizationDesc p q hpq hq` with `q`
recovers `f.fromSeparableNormalization`. -/
@[reassoc (attr := simp)]
theorem separableNormalizationDesc_fromSeparableNormalization [IsIntegral Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [IsIntegralHom q] [IsDominant q] (hpq : f = p ≫ q)
    (hq : q.IsSeparableMorphism) :
    f.separableNormalizationDesc p q hpq hq ≫ q = f.fromSeparableNormalization := by
  refine f.separableNormalizationOpenCover.hom_ext _ _ fun U ↦ ?_
  let U' : Y.AffineZariskiSite := U
  change f.separableNormalizationChart U' ≫ (f.separableNormalizationDesc p q hpq hq ≫ q) =
    f.separableNormalizationChart U' ≫ f.fromSeparableNormalization
  rw [← Category.assoc, f.ι_separableNormalizationDesc p q hpq hq U', Category.assoc,
    f.ι_fromSeparableNormalization U',
    ← IsAffineOpen.SpecMap_appLE_fromSpec q U'.2 (U'.2.preimage q) le_rfl, ← Spec.map_comp_assoc]
  congr 2; apply CommRingCat.hom_ext; ext a
  change (q.appLE U'.toOpens (q ⁻¹ᵁ U'.toOpens) le_rfl ≫
    p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) (by simp [hpq])) a = f.app U'.toOpens a
  rw [Hom.appLE_comp_appLE, f.app_eq_appLE]; simp_rw [hpq]

/-- The universal descent morphism `f.separableNormalizationDesc p q hpq hq` is integral. -/
instance instIsIntegralHomSeparableNormalizationDesc [IsIntegral Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [IsIntegralHom q] [IsDominant q] (hpq : f = p ≫ q)
    (hq : q.IsSeparableMorphism) :
    IsIntegralHom (f.separableNormalizationDesc p q hpq hq) := by
  have : IsIntegralHom (f.separableNormalizationDesc p q hpq hq ≫ q) := by
    rw [f.separableNormalizationDesc_fromSeparableNormalization]; infer_instance
  exact .of_comp _ q

/-- Two morphisms from `f.separableNormalization` into a scheme $T$ equipped with a separated
morphism $g : T \to Y$ that agree after postcomposition with $g$ coincide as soon as they agree
after precomposition with `f.toSeparableNormalization`. -/
theorem separableNormalization_hom_ext {T : Scheme.{u}}
    (g₁ g₂ : f.separableNormalization ⟶ T) (g : T ⟶ Y) [IsSeparated g]
    (h₁ : f.toSeparableNormalization ≫ g₁ = f.toSeparableNormalization ≫ g₂)
    (h₂ : g₁ ≫ g = g₂ ≫ g) : g₁ = g₂ :=
  ext_of_isDominant_of_isSeparated g h₂ f.toSeparableNormalization h₁

/-- Uniqueness of the universal factorization descent morphism `f.separableNormalizationDesc`. -/
theorem separableNormalizationDesc_unique [IsIntegral Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [IsIntegralHom q] [IsDominant q] (hpq : f = p ≫ q)
    (hq : q.IsSeparableMorphism) {d : f.separableNormalization ⟶ Z}
    (hd₁ : f.toSeparableNormalization ≫ d = p)
    (hd₂ : d ≫ q = f.fromSeparableNormalization) :
    d = f.separableNormalizationDesc p q hpq hq :=
  f.separableNormalization_hom_ext d (f.separableNormalizationDesc p q hpq hq) q
    (hd₁.trans (f.toSeparableNormalization_separableNormalizationDesc p q hpq hq).symm)
    (hd₂.trans (f.separableNormalizationDesc_fromSeparableNormalization p q hpq hq).symm)

/-- Existence and uniqueness of the $Y$-morphism `f.separableNormalization ⟶ Z` compatible with
$p : X \to Z$ for any factorization $f = p \gg q$ through an integral scheme $Z$ with $p$ dominant
and $q$ integral, dominant, and separable. -/
theorem existsUnique_separableNormalizationDesc [IsIntegral Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [IsIntegralHom q] [IsDominant q] (hpq : f = p ≫ q)
    (hq : q.IsSeparableMorphism) :
    ∃! d : f.separableNormalization ⟶ Z,
      f.toSeparableNormalization ≫ d = p ∧ d ≫ q = f.fromSeparableNormalization :=
  ⟨f.separableNormalizationDesc p q hpq hq,
    ⟨f.toSeparableNormalization_separableNormalizationDesc p q hpq hq,
      f.separableNormalizationDesc_fromSeparableNormalization p q hpq hq⟩,
    fun _ ⟨hd₁, hd₂⟩ ↦ f.separableNormalizationDesc_unique p q hpq hq hd₁ hd₂⟩

/-- **Uniqueness Over Normal Schemes**: if $f = p \gg q$ is any factorization through a normal
integral scheme $Z$ (`TauCeti.AlgebraicGeometry.IsNormalScheme Z`) where $p : X \to Z$ is dominant
and universally injective and $q : Z \to Y$ is integral, dominant, and separable, then
`f.separableNormalizationDesc p q hpq hq` is an isomorphism of schemes. -/
theorem isIso_separableNormalizationDesc [IsIntegral Z] [IsNormalScheme Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [UniversallyInjective p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    IsIso (f.separableNormalizationDesc p q hpq hq) := by
  let d := f.separableNormalizationDesc p q hpq hq
  let 𝒰Z := Z.openCoverOfIsOpenCover (fun U : Y.affineOpens ↦ q ⁻¹ᵁ U.1)
    (TopologicalSpace.IsOpenCover.comap (iSup_affineOpens_eq_top Y) q.base.hom)
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) 𝒰Z).mpr fun U ↦ ?_
  let U₀ : Y.affineOpens := U
  let U' : Y.AffineZariskiSite := ⟨U₀.1, U₀.2⟩
  change MorphismProperty.isomorphisms Scheme (pullback.snd d (q ⁻¹ᵁ U₀.1).ι)
  have hZ_aff : IsAffineOpen (q ⁻¹ᵁ U₀.1) := U₀.2.preimage q
  have : IsOpenImmersion hZ_aff.fromSpec := hZ_aff.isOpenImmersion_fromSpec
  have hrange : Set.range (pullback.fst d (q ⁻¹ᵁ U₀.1).ι) =
      Set.range (f.separableNormalizationChart U') := by
    rw [Pullback.range_fst, Opens.range_ι, ← Scheme.Hom.coe_preimage,
      ← Scheme.Hom.comp_preimage,
      f.separableNormalizationDesc_fromSeparableNormalization p q hpq hq,
      f.fromSeparableNormalization_preimage U', Hom.coe_opensRange]
  let e := IsOpenImmersion.isoOfRangeEq (pullback.fst d (q ⁻¹ᵁ U₀.1).ι)
    (f.separableNormalizationChart U') hrange
  rw [← MorphismProperty.cancel_left_of_respectsIso (.isomorphisms _) e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso (.isomorphisms _) _ hZ_aff.isoSpec.hom]
  let ψ : Γ(Z, q ⁻¹ᵁ U'.toOpens) →+* sepSubring f U'.toOpens :=
    (p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) (by simp [hpq])).hom.codRestrict
      (sepSubring f U'.toOpens) (f.appLE_mem_separableNormalizationSubalgebra p q hpq hq U'.2)
  have hmap_eq : (e.inv ≫ pullback.snd d (q ⁻¹ᵁ U₀.1).ι) ≫ hZ_aff.isoSpec.hom =
      Spec.map (CommRingCat.ofHom ψ) := by
    rw [← cancel_mono hZ_aff.fromSpec, Category.assoc, Category.assoc, hZ_aff.isoSpec_hom_fromSpec,
      ← pullback.condition, ← Category.assoc,
      show e.inv ≫ pullback.fst d (q ⁻¹ᵁ U₀.1).ι = f.separableNormalizationChart U' from
        IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _]
    exact f.ι_separableNormalizationDesc p q hpq hq U'
  rw [hmap_eq]
  change IsIso (Spec.map (CommRingCat.ofHom ψ))
  suffices hbij : Function.Bijective ψ by
    have : IsIso (CommRingCat.ofHom ψ) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    infer_instance
  by_cases hUn : Nonempty U'.toOpens
  · let A := Γ(Y, U'.toOpens); let C := Γ(Z, q ⁻¹ᵁ U'.toOpens); let B := Γ(X, f ⁻¹ᵁ U'.toOpens)
    let K := Y.functionField; let M := Z.functionField; let L := X.functionField
    let _ : Algebra A C := q.appAlgebra U'.toOpens
    let _ : Algebra C B :=
      (p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) (by simp [hpq])).hom.toAlgebra
    let _ : Algebra A B := f.appAlgebra U'.toOpens
    have : IsScalarTower A C B := .of_algebraMap_eq fun a ↦ by
      change f.app U'.toOpens a =
        (q.app U'.toOpens ≫ p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) _) a
      rw [q.app_eq_appLE, Hom.appLE_comp_appLE, f.app_eq_appLE]; simp_rw [hpq]
    have : Algebra.IsIntegral A C := algebraMap_isIntegral_iff.mp (q.isIntegral_app U'.toOpens U'.2)
    let _ : Algebra K M := q.functionFieldAlgebra
    let _ : Algebra M L := p.functionFieldAlgebra
    let _ : Algebra K L := f.functionFieldAlgebra
    let _ : Algebra A L := f.sectionFunctionFieldAlgebra U'.toOpens
    let _ : Algebra C L := p.sectionFunctionFieldAlgebra (q ⁻¹ᵁ U'.toOpens)
    have : IsScalarTower K M L := .of_algebraMap_eq fun y ↦ by
      change f.functionFieldMap y = p.functionFieldMap (q.functionFieldMap y)
      rw [functionFieldMap_congr hpq, functionFieldMap_comp]; rfl
    have := p.isScalarTower_section_functionField (q ⁻¹ᵁ U'.toOpens)
    have : IsScalarTower C B L := .of_algebraMap_eq fun c ↦
      (congr($(p.germToFunctionField_functionFieldMap (q ⁻¹ᵁ U'.toOpens)) c)).trans
        (X.presheaf.germ_res_apply (homOfLE (by simp [hpq])) (genericPoint X) _
          (p.app (q ⁻¹ᵁ U'.toOpens) c)).symm
    have := f.isScalarTower_section_functionField U'.toOpens
    have := f.isScalarTower_section_preimage_functionField U'.toOpens
    have : IsDomain C := IsIntegral.component_integral (q ⁻¹ᵁ U'.toOpens)
    have := functionField_isFractionRing_of_isAffineOpen Z (q ⁻¹ᵁ U'.toOpens) hZ_aff
    have : IsIntegrallyClosed C := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hZ_aff
    have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr
      (X.germToFunctionField_injective (f ⁻¹ᵁ U'.toOpens))
    have : Algebra.IsSeparable K M := hq
    have : IsPurelyInseparable M L := p.isPurelyInseparable_functionField_of_universallyInjective
    let eSub := (sepSubringEquiv f U'.toOpens).symm
    have hψ_eq : ψ = eSub.toRingHom.comp (separableInterRestrict A K L C M B).toRingHom := rfl
    rw [hψ_eq]
    exact eSub.bijective.comp (bijective_separableInterRestrict_of_isIntegrallyClosed A K L C M B)
  · have : Subsingleton Γ(Y, U'.toOpens) :=
      CommRingCat.subsingleton_of_isTerminal
        (Y.sheaf.isTerminalOfEqEmpty (eq_bot_iff.mpr fun x hx ↦ hUn ⟨⟨x, hx⟩⟩))
    have : Subsingleton Γ(Z, q ⁻¹ᵁ U'.toOpens) := (q.app U'.toOpens).hom.codomain_trivial
    have := f.subsingleton_separableNormalizationSubalgebra_of_not_nonempty hUn
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Canonical scheme isomorphism `f.separableNormalization ≅ Z` over $Y$ for any factorization
$f = p \gg q$ through a normal integral scheme $Z$ with $p$ dominant and universally injective and
$q$ integral, dominant, and separable. -/
noncomputable def separableNormalizationIso [IsIntegral Z] [IsNormalScheme Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [UniversallyInjective p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    f.separableNormalization ≅ Z :=
  have := f.isIso_separableNormalizationDesc p q hpq hq
  asIso (f.separableNormalizationDesc p q hpq hq)

/-- The forward morphism of `f.separableNormalizationIso p q hpq hq` is
`f.separableNormalizationDesc p q hpq hq`. -/
@[simp]
theorem separableNormalizationIso_hom [IsIntegral Z] [IsNormalScheme Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [UniversallyInjective p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    (f.separableNormalizationIso p q hpq hq).hom = f.separableNormalizationDesc p q hpq hq := rfl

/-- Composing `f.separableNormalizationDesc p q hpq hq` with the inverse of
`f.separableNormalizationIso p q hpq hq` is the identity on `f.separableNormalization`. -/
@[reassoc (attr := simp)]
theorem separableNormalizationDesc_separableNormalizationIso_inv [IsIntegral Z] [IsNormalScheme Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [UniversallyInjective p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    f.separableNormalizationDesc p q hpq hq ≫ (f.separableNormalizationIso p q hpq hq).inv =
      𝟙 f.separableNormalization :=
  (f.separableNormalizationIso p q hpq hq).hom_inv_id

/-- Composing the inverse of `f.separableNormalizationIso p q hpq hq` with
`f.separableNormalizationDesc p q hpq hq` is the identity on `Z`. -/
@[reassoc (attr := simp)]
theorem separableNormalizationIso_inv_separableNormalizationDesc [IsIntegral Z] [IsNormalScheme Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [UniversallyInjective p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    (f.separableNormalizationIso p q hpq hq).inv ≫ f.separableNormalizationDesc p q hpq hq =
      𝟙 Z :=
  (f.separableNormalizationIso p q hpq hq).inv_hom_id

/-- Composing the inverse of `f.separableNormalizationIso p q hpq hq` with
`f.fromSeparableNormalization` recovers `q`. -/
@[reassoc (attr := simp)]
theorem separableNormalizationIso_inv_fromSeparableNormalization [IsIntegral Z] [IsNormalScheme Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [UniversallyInjective p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    (f.separableNormalizationIso p q hpq hq).inv ≫ f.fromSeparableNormalization = q := by
  rw [Iso.inv_comp_eq, separableNormalizationIso_hom,
    separableNormalizationDesc_fromSeparableNormalization]

/-- Composing `p` with the inverse of `f.separableNormalizationIso p q hpq hq` recovers
`f.toSeparableNormalization`. -/
@[reassoc (attr := simp)]
theorem comp_separableNormalizationIso_inv [IsIntegral Z] [IsNormalScheme Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [UniversallyInjective p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    p ≫ (f.separableNormalizationIso p q hpq hq).inv = f.toSeparableNormalization := by
  rw [Iso.comp_inv_eq, separableNormalizationIso_hom,
    toSeparableNormalization_separableNormalizationDesc]

end UniversalPropertyAndNormalUniqueness

section PolynomialWitness

open scoped Polynomial

/-- Nontrivial non-vacuity witness on $\mathrm{Spec}(\mathbb{F}_2[T])$: for the Frobenius morphism
$T \mapsto T^2$, the global separable normalization is a nontrivial normal integral scheme for
which `fromSeparableNormalization` is an isomorphism while `toSeparableNormalization` is a
non-isomorphism Frobenius cover. -/
theorem frobenius_polynomial_zmod_two_separableNormalization :
    let f : Spec (.of (ZMod 2)[X]) ⟶ Spec (.of (ZMod 2)[X]) :=
      Spec.map (CommRingCat.ofHom (_root_.frobenius (ZMod 2)[X] 2))
    Nontrivial (Spec (.of (ZMod 2)[X])) ∧
      Nontrivial f.separableNormalization ∧
      IsNormalScheme f.separableNormalization ∧
      IsFrobCover f.toSeparableNormalization ∧
      ¬ IsIso f.toSeparableNormalization ∧
      IsIso f.fromSeparableNormalization := by
  let R := (ZMod 2)[X]
  let S : Scheme.{0} := Spec (.of R)
  let f : S ⟶ S := Spec.map (CommRingCat.ofHom (_root_.frobenius R 2))
  have hf_ring : _root_.frobenius R 2 = _root_.iterateFrobenius R 2 1 :=
    RingHom.ext fun p ↦ by simp [_root_.frobenius_def]
  have hf_iter : f = Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius R 2 1)) := by
    dsimp only [f]; rw [hf_ring]
  have : IsFrobCover f := by
    rw [hf_iter]; exact instIsFrobCoverSpecMapIterateFrobeniusPolynomial (ZMod 2) 2 1
  have : IsNormalScheme S := isNormalScheme_Spec (.of R)
  have hiso_desc : IsIso (f.separableNormalizationDesc f (𝟙 S) (Category.comp_id f).symm
      (isSeparableMorphism_id S)) :=
    f.isIso_separableNormalizationDesc f (𝟙 S) (Category.comp_id f).symm (isSeparableMorphism_id S)
  have hfrom_eq : f.fromSeparableNormalization =
      f.separableNormalizationDesc f (𝟙 S) (Category.comp_id f).symm
        (isSeparableMorphism_id S) := by
    simpa using (f.separableNormalizationDesc_fromSeparableNormalization f (𝟙 S)
      (Category.comp_id f).symm (isSeparableMorphism_id S)).symm
  have hiso_from : IsIso f.fromSeparableNormalization := hfrom_eq ▸ hiso_desc
  have : Nontrivial S := instNontrivialSpecPolynomialZModTwo
  have hnt_sep : Nontrivial f.separableNormalization :=
    (Scheme.homeoOfIso (asIso f.fromSeparableNormalization)).surjective.nontrivial
  have hnot_iso_to : ¬ IsIso f.toSeparableNormalization := fun _ ↦ by
    have hcomp : IsIso (f.toSeparableNormalization ≫ f.fromSeparableNormalization) := inferInstance
    rw [f.toSeparableNormalization_fromSeparableNormalization] at hcomp
    exact not_isSeparableMorphism_specMap_frobenius_polynomial_zmod_two
      (@IsSeparableMorphism.of_isIso _ _ _ _ f hcomp)
  exact ⟨inferInstance, hnt_sep, inferInstance, inferInstance, hnot_iso_to, hiso_from⟩

end PolynomialWitness

end AlgebraicGeometry.Scheme.Hom
