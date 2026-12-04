module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FinitePushforward
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

import PaperLib.AlgebraicGeometry.AlgebraicCycle.NormOrder
import PaperLib.AlgebraicGeometry.ChowGroup.OrderOfVanishing
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Norm.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.Nagata
import TauCeti.RingTheory.OrderOfVanishing
import TauCeti.RingTheory.UniversallyJapanese
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Proper Pushforward of Principal Divisors (Fulton Proposition 1.4)

Proper local finiteness, dominant dimension bounds, and both cases of Fulton's Proposition 1.4 for
the proper pushforward `f_*(div r)` of a principal divisor on an integral scheme locally of finite
type over a field `k` (Fulton, *Intersection Theory*, §1.4, Proposition 1.4; Stacks Project,
Tag `02R3`).

## Main declarations

- `AlgebraicGeometry.Scheme.Hom.locallyFinite_image_of_isProper`
- `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_le_of_isDominant`
- `AlgebraicGeometry.Scheme.Hom.finiteDimensional_functionField_of_dim_eq`
- `AlgebraicGeometry.Scheme.Hom.map_height_div_eq_zero_of_isProper_of_dim_lt`
- `AlgebraicGeometry.Scheme.Hom.map_height_div_eq_div_functionFieldNorm_of_isProper`
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

universe u

/-! ### 1. Proper local finiteness and dimension bounds -/

namespace AlgebraicGeometry.Scheme.Hom

/-- The image of a locally finite family of subsets under a proper morphism of schemes is locally
finite, since proper morphisms are closed maps with quasi-compact fibers. -/
theorem locallyFinite_image_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {ι : Type*} {S : ι → Set X} (hS : LocallyFinite S) :
    LocallyFinite fun j ↦ f '' S j :=
  hS.image_of_isClosedMap f.isClosedMap fun y ↦ f.isCompact_preimage_singleton y

private lemma trdeg_residueField_lt_aleph0 (k : Type u) [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] (x : X) :
    Algebra.trdeg k (X.residueField x) < Cardinal.aleph0 := by
  obtain ⟨R, g, _, y, φ, hφ, rfl, hR⟩ := (X ↘ Spec (.of k)).exists_isOpenImmersion_finiteType x
  let _ := φ.hom.toAlgebra; have : Algebra.FiniteType k R := hR; have := y.isPrime
  have : Algebra.EssFiniteType (R ⧸ y.asIdeal) y.asIdeal.ResidueField :=
    .of_isLocalization y.asIdeal.ResidueField (nonZeroDivisors (R ⧸ y.asIdeal))
  have : Algebra.EssFiniteType k y.asIdeal.ResidueField :=
    Algebra.EssFiniteType.comp k (R ⧸ y.asIdeal) y.asIdeal.ResidueField
  rw [(g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y).trdeg_eq]
  exact trdeg_lt_aleph0 k y.asIdeal.ResidueField

private lemma height_apply_le_height (k : Type u) [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X) :
    Order.height (f x) ≤ Order.height x := by
  let _ : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  rw [height_eq_toNat_trdeg_residueField k, height_eq_toNat_trdeg_residueField k]
  have hle : Algebra.trdeg k (Y.residueField (f x)) ≤ Algebra.trdeg k (X.residueField x) := by
    rw [← trdeg_add_eq k (Y.residueField (f x)) (A := X.residueField x)]; exact le_self_add
  exact_mod_cast Cardinal.toNat_le_toNat hle (trdeg_residueField_lt_aleph0 k x)

section DominantDimension

variable (k : Type u) [Field k] {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
  [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
  [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]

/-- For any dominant morphism `f : W ⟶ V` of integral schemes locally of finite type over `Spec k`,
`topologicalKrullDim V ≤ topologicalKrullDim W`. -/
theorem topologicalKrullDim_le_of_isDominant (f : W ⟶ V) [f.IsOver (Spec (.of k))]
    [IsDominant f] : topologicalKrullDim V ≤ topologicalKrullDim W := by
  let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower k V.functionField W.functionField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.functionFieldMap_algebraMap k c).symm
  rw [topologicalKrullDim_eq_toNat_trdeg_functionField k,
    topologicalKrullDim_eq_toNat_trdeg_functionField k]
  have hle : Algebra.trdeg k V.functionField ≤ Algebra.trdeg k W.functionField := by
    rw [← trdeg_add_eq k V.functionField (A := W.functionField)]; exact le_self_add
  exact_mod_cast Cardinal.toNat_le_toNat hle (trdeg_lt_aleph0 k W.functionField)

/-- A dominant morphism `f : W ⟶ V` between integral schemes of equal dimension locally of finite
type over `Spec k` induces a finite extension of function fields `K(W) / K(V)`. -/
theorem finiteDimensional_functionField_of_dim_eq (f : W ⟶ V) [f.IsOver (Spec (.of k))]
    [IsDominant f] (hdim : topologicalKrullDim V = topologicalKrullDim W) :
    let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
    FiniteDimensional V.functionField W.functionField := by
  let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower k V.functionField W.functionField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.functionFieldMap_algebraMap k c).symm
  have : Algebra.EssFiniteType V.functionField W.functionField :=
    Algebra.EssFiniteType.of_comp k V.functionField W.functionField
  rw [topologicalKrullDim_eq_toNat_trdeg_functionField k,
    topologicalKrullDim_eq_toNat_trdeg_functionField k] at hdim
  have htoNat : (Algebra.trdeg k V.functionField).toNat =
      (Algebra.trdeg k W.functionField).toNat := by exact_mod_cast hdim
  have htrdeg : Algebra.trdeg k V.functionField = Algebra.trdeg k W.functionField := by
    rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k V.functionField),
      ← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k W.functionField), htoNat]
  have hadd := trdeg_add_eq k V.functionField (A := W.functionField); rw [← htrdeg] at hadd
  have hzero : Algebra.trdeg V.functionField W.functionField = 0 :=
    nonpos_iff_eq_zero.mp <| (Cardinal.add_le_add_iff_of_lt_aleph0
      (trdeg_lt_aleph0 k V.functionField)).mp <| by rw [zero_add, add_comm, hadd]
  have : Algebra.IsAlgebraic V.functionField W.functionField := trdeg_eq_zero_iff.mp hzero
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end DominantDimension

/-! ### 2. Fulton Proposition 1.4, Case 1: Dropping Dimension -/

private lemma isIso_stalkMap_SpecMap_of_isLocalization {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (q : PrimeSpectrum S) :
    IsIso ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap q) := by
  have : q.asIdeal.IsPrime := q.isPrime
  have : (q.comap (algebraMap R S)).asIdeal.IsPrime := (q.comap (algebraMap R S)).isPrime
  have : IsLocalization (q.comap (algebraMap R S)).asIdeal.primeCompl
      (Localization.AtPrime q.asIdeal) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ q.asIdeal
  let e : Localization.AtPrime (q.comap (algebraMap R S)).asIdeal ≃ₐ[R]
      Localization.AtPrime q.asIdeal :=
    IsLocalization.algEquiv (q.comap (algebraMap R S)).asIdeal.primeCompl _ _
  have hloc_eq : Localization.localRingHom (q.comap (algebraMap R S)).asIdeal q.asIdeal
      (algebraMap R S) rfl = e.toRingHom := by
    apply IsLocalization.ringHom_ext (q.comap (algebraMap R S)).asIdeal.primeCompl; ext r
    change Localization.localRingHom (Ideal.comap (algebraMap R S) q.asIdeal) q.asIdeal
      (algebraMap R S) rfl (algebraMap R _ r) = e (algebraMap R _ r)
    rw [Localization.localRingHom_to_map, AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply R S (Localization.AtPrime q.asIdeal)]
  have : IsIso (CommRingCat.ofHom (Localization.localRingHom
      (q.comap (algebraMap R S)).asIdeal q.asIdeal (algebraMap R S) rfl)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (hloc_eq ▸ e.bijective)
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms CommRingCat)
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R S)) q)).mpr ‹_›

private lemma isIso_residue_genericPoint (V : Scheme.{u}) [IsIntegral V] :
    IsIso (V.residue (genericPoint V)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨RingHom.injective ((V.residue (genericPoint V)).hom :
      (V.functionField : Type u) →+* (V.residueField (genericPoint V) : Type u)),
      V.residue_surjective (genericPoint V)⟩

private lemma genericFiber_stalkIso {W V : Scheme.{u}} [IsIntegral V]
    (f : W ⟶ V) (c : f.fiber (genericPoint V)) :
    IsIso ((f.fiberι (genericPoint V)).stalkMap c) := by
  let ηV := genericPoint V; let C := f.fiber ηV; let ιC : C ⟶ W := f.fiberι ηV
  let K : CommRingCat.{u} := V.residueField ηV; let x : W := ιC c
  have hfx : f x = ηV :=
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp (f.range_fiberι ηV ▸ ⟨c, rfl⟩))
  obtain ⟨_, ⟨UV, hUV, rfl⟩, hηUV, -⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ηV) isOpen_univ
  obtain ⟨_, ⟨UW, hUW, rfl⟩, hxUW, hUW_le⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open
      (show f x ∈ UV from hfx.symm ▸ hηUV) (f ⁻¹ᵁ UV).isOpen
  have : Nonempty UV := ⟨⟨ηV, hηUV⟩⟩; have : Nonempty UW := ⟨⟨x, hxUW⟩⟩
  let A : CommRingCat.{u} := Γ(V, UV); let R : CommRingCat.{u} := Γ(W, UW)
  let _ : Algebra A R := (f.appLE UV UW hUW_le).hom.toAlgebra
  let φV : A ⟶ K := V.presheaf.germ UV ηV hηUV ≫ V.residue ηV
  let _ : Algebra A K := φV.hom.toAlgebra
  have : IsIso (V.residue ηV) := isIso_residue_genericPoint V
  have hloc_K : IsLocalization (nonZeroDivisors A) K := by
    have := functionField_isFractionRing_of_isAffineOpen V UV hUV
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors A)
      (AlgEquiv.ofRingEquiv (f := (asIso (V.residue ηV)).commRingCatIsoToRingEquiv) fun _ ↦ rfl)
  let B : Type u := R ⊗[A] K
  have hloc_B : IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors A)) B :=
    IsLocalization.tensor (S := R) (A := K) (nonZeroDivisors A)
  have hfromV : V.fromSpecResidueField ηV = Spec.map φV ≫ hUV.fromSpec := by
    rw [Scheme.fromSpecResidueField, ← hUV.fromSpecStalk_eq_fromSpecStalk hηUV]
    dsimp only [IsAffineOpen.fromSpecStalk]; rw [← Spec.map_comp_assoc]
  have hfromW : hUW.fromSpec ≫ f = Spec.map (f.appLE UV UW hUW_le) ≫ hUV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f hUV hUW hUW_le).symm
  let incL : Spec (.of B) ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let incR : Spec (.of B) ⟶ Spec K :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := R)).toRingHom)
  have hpb_aff : IsPullback incL incR (Spec.map (f.appLE UV UW hUW_le)) (Spec.map φV) := by
    change IsPullback incL incR (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A K)))
    refine IsPullback.of_iso (IsPullback.of_hasPullback _ _)
      (pullbackSpecIso A R K) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp; rfl)
    · rw [Iso.refl_hom, Category.comp_id]; exact (pullbackSpecIso_hom_fst' A R K).symm
    · rw [Iso.refl_hom, Category.comp_id]; exact (pullbackSpecIso_hom_snd A R K).symm
  have : IsOpenImmersion hUV.fromSpec := hUV.isOpenImmersion_fromSpec
  have hsq_outer : IsPullback incL incR (hUW.fromSpec ≫ f) (V.fromSpecResidueField ηV) :=
    ⟨⟨by rw [hfromW, hfromV, ← Category.assoc, ← Category.assoc, hpb_aff.w]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦ hpb_aff.lift s.fst s.snd <| (cancel_mono hUV.fromSpec).mp
          (by simpa [Category.assoc, hfromW, hfromV] using s.condition))
        (fun _ ↦ hpb_aff.lift_fst _ _ _) (fun _ ↦ hpb_aff.lift_snd _ _ _)
        (fun _ _ h₁ h₂ ↦ hpb_aff.hom_ext (h₁.trans (hpb_aff.lift_fst _ _ _).symm)
          (h₂.trans (hpb_aff.lift_snd _ _ _).symm))⟩⟩
  let α : Spec (.of B) ⟶ C :=
    pullback.lift (incL ≫ hUW.fromSpec) incR (by simpa [Category.assoc] using hsq_outer.w)
  have hα_ιC : α ≫ ιC = incL ≫ hUW.fromSpec := pullback.lift_fst _ _ _
  have hα_snd : α ≫ f.fiberToSpecResidueField ηV = incR := pullback.lift_snd _ _ _
  have hsq_top : IsPullback incL α hUW.fromSpec ιC :=
    IsPullback.of_bot (hα_snd.symm ▸ hsq_outer) hα_ιC.symm
      (IsPullback.of_hasPullback f (V.fromSpecResidueField ηV))
  have : IsOpenImmersion α := MorphismProperty.of_isPullback hsq_top hUW.isOpenImmersion_fromSpec
  obtain ⟨w, hw⟩ := hUW.range_fromSpec.ge hxUW
  obtain ⟨b₀, -, hb2⟩ := Scheme.Pullback.exists_preimage_pullback w c hw
  set b := hsq_top.isoPullback.inv b₀
  have hb : α b = c := (congrArg (fun g : _ ⟶ C ↦ g b₀) hsq_top.isoPullback_inv_snd).trans hb2
  have h1 : IsIso (incL.stalkMap b) :=
    isIso_stalkMap_SpecMap_of_isLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors A)) b
  have hst_comp : IsIso ((α ≫ ιC).stalkMap b) := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ hα_ιC b, Scheme.Hom.stalkMap_comp]
    have : IsOpenImmersion hUW.fromSpec := hUW.isOpenImmersion_fromSpec
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _)
      (@IsIso.comp_isIso _ _ _ _ _ _ _ (inferInstance : IsIso (hUW.fromSpec.stalkMap (incL b))) h1)
  rw [Scheme.Hom.stalkMap_comp] at hst_comp
  have : IsIso (ιC.stalkMap (α b) ≫ α.stalkMap b) := hst_comp
  exact hb ▸ IsIso.of_isIso_comp_right (ιC.stalkMap (α b)) (α.stalkMap b)

private lemma coheight_eq_of_isIso_stalkMap {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X)
    [IsIso (g.stalkMap x)] : Order.coheight x = Order.coheight (g x) := by
  have h1 : (Order.coheight x : WithBot ℕ∞) = (Order.coheight (g x) : WithBot ℕ∞) := by
    rw [← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
    exact (RingEquiv.ringKrullDim (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv).symm
  exact_mod_cast h1

section DroppingDim

variable (k : Type u) [Field k] {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
  [IsLocallyNoetherian W] [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
  [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]

private lemma map_height_div_genericPoint_eq_zero_of_isProper_of_dim_succ (f : W ⟶ V)
    [f.IsOver (Spec (.of k))] [IsProper f] [Surjective f]
    (hsucc : (Algebra.trdeg k V.functionField).toNat + 1 =
      (Algebra.trdeg k W.functionField).toNat) (r : W.functionFieldˣ) :
    AlgebraicCycle.map f height height
      (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) (genericPoint V) = 0 := by
  classical
  let ηV := genericPoint V; let K : Type u := (V.residueField ηV : Type u)
  let C := f.fiber ηV; let ιC : C ⟶ W := f.fiberι ηV
  let π : C ⟶ Spec (.of K) := f.fiberToSpecResidueField ηV
  have hst_iso : ∀ c : C, IsIso (ιC.stalkMap c) := genericFiber_stalkIso f
  let ηC : C := (f.fiberHomeo ηV).symm ⟨genericPoint W, f.genericPoint_eq_of_surjective⟩
  have hηC_ιC : ιC ηC = genericPoint W := f.fiberι_fiberHomeo_symm ηV _
  have hηC_spec : ∀ c : C, ηC ⤳ c := fun c ↦
    ιC.isEmbedding.specializes_iff.mp (hηC_ιC.symm ▸ genericPoint_specializes (ιC c))
  have hC_irred : IrreducibleSpace C :=
    { isPreirreducible_univ :=
        ((Set.eq_univ_iff_forall.mpr fun c ↦ specializes_iff_mem_closure.mp (hηC_spec c)) ▸
          isIrreducible_singleton.closure).isPreirreducible
      toNonempty := ⟨ηC⟩ }
  have : ∀ c : C, _root_.IsReduced (C.presheaf.stalk c) := fun c ↦ by
    have : IsIso (ιC.stalkMap c) := hst_iso c
    let e := (asIso (ιC.stalkMap c)).commRingCatIsoToRingEquiv.symm
    exact ⟨fun s ⟨n, hn⟩ ↦ e.injective <| by
      rw [map_zero]; exact _root_.IsReduced.eq_zero (e s) ⟨n, by rw [← map_pow, hn, map_zero]⟩⟩
  have hC_int : IsIntegral C :=
    (isIntegral_iff_irreducibleSpace_and_isReduced C).mpr ⟨hC_irred, isReduced_of_isReduced_stalk C⟩
  have hιC_gen : ιC (genericPoint C) = genericPoint W := by
    rw [((hηC_spec (genericPoint C)).antisymm (genericPoint_specializes ηC)).eq.symm, hηC_ιC]
  have hιC_dom : IsDominant ιC := isDominant_iff_genericPoint_eq.mpr hιC_gen
  have hιC_ff_iso : IsIso ιC.functionFieldMap := by
    have hff_eq : ιC.functionFieldMap =
        (W.presheaf.stalkCongr (.of_eq hιC_gen.symm)).hom ≫ ιC.stalkMap (genericPoint C) := by
      symm; refine (Scheme.Hom.eq_functionFieldMap_iff ιC _).mpr ?_
      have hsp : Spec.map (W.presheaf.stalkCongr (.of_eq hιC_gen.symm)).hom ≫
          W.fromSpecStalk (genericPoint W) = W.fromSpecStalk (ιC (genericPoint C)) := by
        rw [TopCat.Presheaf.stalkCongr_hom]
        exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hιC_gen)
      rw [Spec.map_comp_assoc, hsp, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have : IsIso (ιC.stalkMap (genericPoint C)) := hst_iso (genericPoint C)
    rw [hff_eq]; infer_instance
  let _ : C.Over (Spec (.of K)) := ⟨π⟩
  have hπ_prop : IsProper (C ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.snd f (V.fromSpecResidueField ηV)))
  have hres_iso : IsIso (V.residue ηV) := isIso_residue_genericPoint V
  let eV : (V.functionField : Type u) ≃+* K := (asIso (V.residue ηV)).commRingCatIsoToRingEquiv
  let eW : (W.functionField : Type u) ≃+* (C.functionField : Type u) :=
    (asIso ιC.functionFieldMap).commRingCatIsoToRingEquiv
  have hcomm_ff : ∀ a : V.functionField,
      eW (f.functionFieldMap a) = algebraMap K C.functionField (eV a) := by
    let ψ : V.functionField ⟶ CommRingCat.of K := V.residue ηV
    let φK : CommRingCat.of K ⟶ C.functionField := CommRingCat.ofHom (algebraMap K C.functionField)
    have hcat : f.functionFieldMap ≫ ιC.functionFieldMap = ψ ≫ φK := by
      apply Spec.map_injective; apply (cancel_mono (V.fromSpecStalk ηV)).mp
      rw [Spec.map_comp_assoc, Spec.map_comp_assoc,
        Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
        Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc]
      change C.fromSpecStalk (genericPoint C) ≫ ιC ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap K C.functionField)) ≫ V.fromSpecResidueField ηV
      rw [← Scheme.fromSpecStalk_genericPoint_comp_over (k := K), Category.assoc]
      exact congrArg (C.fromSpecStalk (genericPoint C) ≫ ·) (f.fiber_fac ηV)
    intro a; exact congr($hcat a)
  have hC_dim : topologicalKrullDim C = 1 := by
    let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
    have : IsScalarTower k V.functionField W.functionField :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (f.functionFieldMap_algebraMap k c).symm
    let _ : Algebra K W.functionField := (f.functionFieldMap.hom.comp eV.symm.toRingHom).toAlgebra
    let eWK : W.functionField ≃ₐ[K] C.functionField := AlgEquiv.ofRingEquiv (f := eW) fun x ↦ by
      change eW (f.functionFieldMap (eV.symm x)) = algebraMap K C.functionField x
      rw [hcomm_ff, RingEquiv.apply_symm_apply]
    have htr_KW :
        Algebra.trdeg K W.functionField = Algebra.trdeg V.functionField W.functionField := by
      let _ : Algebra V.functionField K := eV.toRingHom.toAlgebra
      have : IsScalarTower V.functionField K W.functionField := .of_algebraMap_eq fun x ↦ by
        change f.functionFieldMap x = f.functionFieldMap (eV.symm (eV x))
        rw [RingEquiv.symm_apply_apply]
      have : Module.Finite V.functionField K := RingHom.Finite.of_surjective _ eV.surjective
      have : Algebra.IsAlgebraic V.functionField K :=
        Algebra.IsAlgebraic.of_finite V.functionField K
      exact TauCeti.trdeg_eq_of_isAlgebraic_base
    have htr_VW : Algebra.trdeg V.functionField W.functionField = 1 := by
      have hadd := trdeg_add_eq k V.functionField (A := W.functionField)
      have hltV := trdeg_lt_aleph0 k V.functionField; have hltW := trdeg_lt_aleph0 k W.functionField
      have hltN : ((Algebra.trdeg k V.functionField).toNat : Cardinal) < Cardinal.aleph0 := by
        rw [Cardinal.cast_toNat_of_lt_aleph0 hltV]; exact hltV
      rw [← Cardinal.cast_toNat_of_lt_aleph0 hltV, ← Cardinal.cast_toNat_of_lt_aleph0 hltW,
        ← hsucc, Nat.cast_add, Nat.cast_one] at hadd
      exact le_antisymm
        ((Cardinal.add_le_add_iff_of_lt_aleph0 hltN).mp (by rw [add_comm, hadd, add_comm]))
        ((Cardinal.add_le_add_iff_of_lt_aleph0 hltN).mp (by rw [add_comm 1, ← hadd, add_comm]))
    rw [topologicalKrullDim_eq_toNat_trdeg_functionField K, ← eWK.trdeg_eq, htr_KW, htr_VW]; simp
  have hC_curve : C.IsCurveOver K := ⟨hC_dim⟩
  have hC_noeth : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  let r' : C.functionFieldˣ := Units.map ιC.functionFieldMap.hom.toMonoidHom r
  have hord_eq (c : C) : C.ord (r' : C.functionField) c = W.ord (r : W.functionField) (ιC c) := by
    have : IsIso (ιC.stalkMap c) := hst_iso c; have hcoht := coheight_eq_of_isIso_stalkMap ιC c
    by_cases hc1 : Order.coheight c = 1
    · have hw1 : Order.coheight (ιC c) = 1 := hcoht.symm.trans hc1
      have : Ring.KrullDimLE 1 (C.presheaf.stalk c) := krullDimLE_of_coheight_le hc1.le
      have : Ring.KrullDimLE 1 (W.presheaf.stalk (ιC c)) := krullDimLE_of_coheight_le hw1.le
      rw [C.ord_eq_ordHom_of_coheight_eq_one hc1, W.ord_eq_ordHom_of_coheight_eq_one hw1]; congr 2
      have hst_comm : (algebraMap (C.presheaf.stalk c) C.functionField).comp
          (asIso (ιC.stalkMap c)).commRingCatIsoToRingEquiv.toRingHom =
          ιC.functionFieldMap.hom.comp (algebraMap (W.presheaf.stalk (ιC c)) W.functionField) := by
        have hcat : ιC.stalkMap c ≫ C.presheaf.stalkSpecializes (genericPoint_specializes c) =
            W.presheaf.stalkSpecializes (genericPoint_specializes (ιC c)) ≫
              ιC.functionFieldMap := by
          apply Spec.map_injective; apply (cancel_mono (W.fromSpecStalk (ιC c))).mp
          rw [Spec.map_comp_assoc, Spec.map_comp_assoc,
            Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk,
            Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
            ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk]
        ext s; exact congr($hcat s)
      exact TauCeti.Ring.ordFrac_map_of_ringEquiv (asIso (ιC.stalkMap c)).commRingCatIsoToRingEquiv
        ιC.functionFieldMap.hom (fun s ↦ (congr($hst_comm s)).symm) (r : W.functionField)
    · rw [C.ord_eq_zero_of_coheight_neq_one hc1, W.ord_eq_zero_of_coheight_neq_one (hcoht ▸ hc1)]
  have hdeg_eq (c : C) : π.residueDegree c = f.residueDegree (ιC c) := by
    have : IsIso (ιC.stalkMap c) := hst_iso c
    have hιC_deg : ιC.residueDegree c = 1 := (Scheme.Hom.residueDegree_eq_one_iff ιC c).mpr
      (ConcreteCategory.bijective_of_isIso (ιC.residueFieldMap c))
    have hV_deg : (V.fromSpecResidueField ηV).residueDegree (π c) = 1 :=
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (V.fromSpecResidueField ηV) (π c)
    have hcomp := congrArg (fun g : C ⟶ V ↦ g.residueDegree c) (f.fiber_fac ηV)
    rw [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_comp, hιC_deg, hV_deg,
      mul_one, one_mul] at hcomp; exact hcomp.symm
  have hdeg0 := AlgebraicGeometry.Chow.cyclesDegree_div_eq_zero_of_isCurveOver K C r'
  dsimp only at hdeg0; rw [cyclesDegree_apply] at hdeg0
  rw [AlgebraicCycle.map_height_apply k, ← hdeg0]
  let hbij : C ≃ f ⁻¹' {ηV} := (f.fiberHomeo ηV).toEquiv
  rw [← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv hbij]
  refine finsum_congr fun c ↦ ?_
  have hbij_val : (hbij c : W) = ιC c := by
    rw [← f.fiberι_fiberHomeo_symm ηV (hbij c)]
    exact congrArg ιC ((f.fiberHomeo ηV).symm_apply_apply c)
  rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
    AlgebraicGeometry.Chow.principalCycle_apply, nsmul_eq_mul, mul_comm, hord_eq c, hbij_val]
  change (f.residueDegree (ιC c) : ℤ) * W.ord (r : W.functionField) (ιC c) =
    (π.residueDegree c : ℤ) * W.ord (r : W.functionField) (ιC c); rw [hdeg_eq c]

/-- **Fulton Proposition 1.4 (dropping dimension).** If `f : W ⟶ V` is a proper surjective morphism
of integral schemes locally of finite type over `Spec k` with `topologicalKrullDim V <
topologicalKrullDim W`, then `f_*(div r) = 0` for every nonzero rational function `r ∈ K(W)ˣ`. -/
theorem map_height_div_eq_zero_of_isProper_of_dim_lt (f : W ⟶ V) [f.IsOver (Spec (.of k))]
    [IsProper f] [Surjective f] (hdim : topologicalKrullDim V < topologicalKrullDim W)
    (r : W.functionFieldˣ) :
    AlgebraicCycle.map f height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) = 0 := by
  set dV := (Algebra.trdeg k V.functionField).toNat
  set dW := (Algebra.trdeg k W.functionField).toNat
  have hdimV : topologicalKrullDim V = dV := topologicalKrullDim_eq_toNat_trdeg_functionField k
  have hdimW : topologicalKrullDim W = dW := topologicalKrullDim_eq_toNat_trdeg_functionField k
  have hd_lt : dV < dW := by rw [hdimV, hdimW] at hdim; exact_mod_cast hdim
  ext y
  change AlgebraicCycle.map f height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) y = 0
  by_cases hcase : dV + 1 = dW ∧ y = genericPoint V
  · rw [hcase.2]; exact map_height_div_genericPoint_eq_zero_of_isProper_of_dim_succ k f hcase.1 r
  · rw [AlgebraicCycle.map_height_apply k]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    by_cases hx1 : Order.coheight x = 1
    · by_cases hdeg : f.residueDegree x = 0
      · simp [hdeg]
      · exfalso
        have hht_eq := height_apply_eq_height_of_residueDegree_ne_zero k f hdeg
        have hW_eq := coheight_add_height_eq_topologicalKrullDim k x
        have hV_eq := coheight_add_height_eq_topologicalKrullDim k y
        rw [hx1, ← hht_eq, hx, hdimW] at hW_eq; rw [hdimV] at hV_eq
        set hy := (Algebra.trdeg k (V.residueField y)).toNat
        rw [height_eq_toNat_trdeg_residueField k y] at hW_eq hV_eq
        have hW_nat : 1 + hy = dW := by exact_mod_cast hW_eq
        have hcy_ne : Order.coheight y ≠ ⊤ := fun htop ↦ by
          rw [htop] at hV_eq
          exact ENat.natCast_ne_top dV (WithBot.coe_injective (by simpa using hV_eq.symm))
        obtain ⟨cy, hcy⟩ := ENat.ne_top_iff_exists.mp hcy_ne; rw [← hcy] at hV_eq
        have hV_nat : cy + hy = dV := by exact_mod_cast hV_eq
        have hcy0 : cy = 0 := by omega
        exact hcase ⟨by omega, TauCeti.AlgebraicGeometry.Scheme.isMax_iff_eq_genericPoint.mp
          (Order.coheight_eq_zero.mp (by rw [← hcy, hcy0]; rfl))⟩
    · rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
        W.ord_eq_zero_of_coheight_neq_one hx1, zero_mul]

end DroppingDim

/-! ### 3. Fulton Proposition 1.4, Case 2: Equal-Dimension Norm Formula -/

private lemma stalk_isNagata_of_locallyOfFiniteType (k : Type u) [Field k] {V : Scheme.{u}}
    [Scheme.Over V (Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))] (y : V) :
    TauCeti.Ring.IsNagata (V.presheaf.stalk y) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  let _ : Algebra k Γ(V, U) :=
    (((V ↘ Spec (.of k)).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
  have : Algebra.FiniteType k Γ(V, U) := (V ↘ Spec (.of k)).finiteType_ΓSpecIso_inv_comp_appLE hU
  have : TauCeti.Ring.IsUniversallyJapanese k := TauCeti.Ring.IsUniversallyJapanese.of_field k
  have : TauCeti.Ring.IsNagata Γ(V, U) :=
    TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType k Γ(V, U)
  let _ := V.presheaf.algebra_section_stalk ⟨y, hyU⟩; have := hU.isLocalization_stalk ⟨y, hyU⟩
  exact TauCeti.Ring.IsNagata.of_isLocalization (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl _

private lemma coheight_eq_one_of_apply_eq_of_dim_eq (k : Type u) [Field k] {W V : Scheme.{u}}
    [IsIntegral W] [IsIntegral V] [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (f : W ⟶ V) [f.IsOver (Spec (.of k))] [Surjective f]
    (hdim : topologicalKrullDim V = topologicalKrullDim W) {x : W} {y : V} (hx : f x = y)
    (hy : Order.coheight y = 1) : Order.coheight x = 1 := by
  have hW := coheight_add_height_eq_topologicalKrullDim k x
  have hV := coheight_add_height_eq_topologicalKrullDim k y
  have hle := hx ▸ height_apply_le_height k f x
  set d := (Algebra.trdeg k V.functionField).toNat
  have hdimV : topologicalKrullDim V = d := topologicalKrullDim_eq_toNat_trdeg_functionField k
  rw [← hdim, hdimV] at hW; rw [hdimV, hy] at hV
  set hx_n := (Algebra.trdeg k (W.residueField x)).toNat
  set hy_n := (Algebra.trdeg k (V.residueField y)).toNat
  rw [height_eq_toNat_trdeg_residueField k x] at hW hle
  rw [height_eq_toNat_trdeg_residueField k y] at hV hle
  have hle_n : hy_n ≤ hx_n := by exact_mod_cast hle
  have hcx_ne : Order.coheight x ≠ ⊤ := fun htop ↦ by
    rw [htop] at hW
    exact ENat.natCast_ne_top d (WithBot.coe_injective (by simpa using hW.symm))
  obtain ⟨cx, hcx⟩ := ENat.ne_top_iff_exists.mp hcx_ne; rw [← hcx] at hW
  have hW_n : cx + hx_n = d := by exact_mod_cast hW
  have hV_n : 1 + hy_n = d := by exact_mod_cast hV
  have hcx_ne0 : cx ≠ 0 := fun h0 ↦ by
    have hx_gen : x = genericPoint W :=
      TauCeti.AlgebraicGeometry.Scheme.isMax_iff_eq_genericPoint.mp
        (Order.coheight_eq_zero.mp (by rw [← hcx, h0]; rfl))
    have hy0 : Order.coheight y = 0 := Order.coheight_eq_zero.mpr <|
      (hx.symm.trans (hx_gen ▸ f.genericPoint_eq_of_surjective)) ▸
        TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
    rw [hy0] at hy; exact zero_ne_one hy
  rw [← hcx, show cx = 1 by omega]; rfl

private lemma stalk_specializes_stalkMap_eq {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    (f : W ⟶ V) [IsDominant f] {y : V} {x : W} (hx : f x = y) :
    ((V.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ f.stalkMap x) ≫
      W.presheaf.stalkSpecializes (genericPoint_specializes x) =
      V.presheaf.stalkSpecializes (genericPoint_specializes y) ≫ f.functionFieldMap := by
  apply Spec.map_injective; apply (cancel_mono (V.fromSpecStalk y)).mp
  have hsp : Spec.map (V.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ V.fromSpecStalk y =
      V.fromSpecStalk (f x) := by
    rw [TopCat.Presheaf.stalkCongr_hom]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hx)
  rw [Spec.map_comp_assoc, Spec.map_comp_assoc, Spec.map_comp_assoc, hsp,
    Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk]

private lemma dvr_localizationAtPrime_of_dim_one {A B : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    [IsIntegrallyClosed B]
    (hdimA : ringKrullDim A = 1) (hAB_inj : Function.Injective (algebraMap A B))
    (m : Ideal B) [m.IsMaximal] : IsDiscreteValuationRing (Localization.AtPrime m) := by
  have h1 := Algebra.ringKrullDim_localizationAtPrime_eq_one hdimA hAB_inj m
  have : IsNoetherianRing (Localization.AtPrime m) := h1.1
  have : IsIntegrallyClosed (Localization.AtPrime m) :=
    isIntegrallyClosed_of_isLocalization _ m.primeCompl m.primeCompl_le_nonZeroDivisors
  exact IsDiscreteValuationRing.of_ringKrullDim_eq_one h1.2.2

private lemma lift_closedPoint_eq_of_stalkEquiv {W V : Scheme.{u}} [IsIntegral W]
    (f : W ⟶ V) {y : V} {x : W} (hx : f x = y) {B : Type u} [CommRing B] [IsDomain B]
    [Algebra (V.presheaf.stalk y) B] [Algebra B W.functionField] [IsFractionRing B W.functionField]
    (m : Ideal B) [m.IsPrime] (e : Localization.AtPrime m ≃+* W.presheaf.stalk x)
    (he_ff : ∀ b : B, algebraMap (W.presheaf.stalk x) W.functionField
      (e (algebraMap B (Localization.AtPrime m) b)) = algebraMap B W.functionField b)
    (he_A : ∀ a : V.presheaf.stalk y, e (algebraMap (V.presheaf.stalk y) (Localization.AtPrime m) a)
      = ((V.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ f.stalkMap x) a)
    (l : Spec (.of (Localization.AtPrime m)) ⟶ W)
    (hl_uniq : ∀ l' : Spec (.of (Localization.AtPrime m)) ⟶ W,
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime m) W.functionField)) ≫ l' =
        W.fromSpecStalk (genericPoint W) ∧
       l' ≫ f = Spec.map (CommRingCat.ofHom
        (algebraMap (V.presheaf.stalk y) (Localization.AtPrime m))) ≫ V.fromSpecStalk y) →
      l' = l) :
    l (IsLocalRing.closedPoint (Localization.AtPrime m)) = x := by
  have hff : (algebraMap (W.presheaf.stalk x) W.functionField).comp e.toRingHom =
      algebraMap (Localization.AtPrime m) W.functionField := by
    apply IsLocalization.ringHom_ext m.primeCompl; ext b
    change algebraMap (W.presheaf.stalk x) W.functionField (e (algebraMap B _ b)) = _
    rw [he_ff b]; exact IsScalarTower.algebraMap_apply B (Localization.AtPrime m) W.functionField b
  have hA : e.symm.toRingHom.comp
      ((V.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ f.stalkMap x).hom =
      algebraMap (V.presheaf.stalk y) (Localization.AtPrime m) := by
    ext a; apply e.injective
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]; exact (he_A a).symm
  let l' : Spec (.of (Localization.AtPrime m)) ⟶ W :=
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ W.fromSpecStalk x
  have hl'_left : Spec.map (CommRingCat.ofHom
        (algebraMap (Localization.AtPrime m) W.functionField)) ≫ l' =
      W.fromSpecStalk (genericPoint W) := by
    rw [← Category.assoc, ← Spec.map_comp,
      ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)]
    congr 2; ext s
    change algebraMap (Localization.AtPrime m) W.functionField (e.symm s) =
      algebraMap (W.presheaf.stalk x) W.functionField s
    rw [← hff, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
  have hl'_right : l' ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap (V.presheaf.stalk y) (Localization.AtPrime m))) ≫
        V.fromSpecStalk y := by
    have hsp : Spec.map (V.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ V.fromSpecStalk y =
        V.fromSpecStalk (f x) := by
      rw [TopCat.Presheaf.stalkCongr_hom]
      exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hx)
    dsimp only [l']; rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← hsp,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]; congr 2; ext a; exact congr($hA a)
  rw [← hl_uniq l' ⟨hl'_left, hl'_right⟩]
  have : IsLocalHom e.symm.toRingHom := ⟨fun s hs ↦ by
    simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply] using hs.map e.toRingHom⟩
  change W.fromSpecStalk x (Spec.map (CommRingCat.ofHom e.symm.toRingHom)
    (IsLocalRing.closedPoint (Localization.AtPrime m))) = x
  rw [Spec_closedPoint, W.fromSpecStalk_closedPoint]

private lemma comap_maximalIdeal_eq_of_lift {W : Scheme.{u}} [IsIntegral W] {B : Type u}
    [CommRing B] [IsDomain B] [Algebra B W.functionField] [IsFractionRing B W.functionField]
    (m : Ideal B) [m.IsMaximal] (l : Spec (.of (Localization.AtPrime m)) ⟶ W)
    (hl_left : Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime m) W.functionField)) ≫
      l = W.fromSpecStalk (genericPoint W))
    (g : B →+* W.presheaf.stalk (l (IsLocalRing.closedPoint (Localization.AtPrime m))))
    (hg_ff : ∀ b : B, algebraMap (W.presheaf.stalk _) W.functionField (g b) =
      algebraMap B W.functionField b) :
    (IsLocalRing.maximalIdeal
      (W.presheaf.stalk (l (IsLocalRing.closedPoint (Localization.AtPrime m))))).comap g = m := by
  have : IsFractionRing (Localization.AtPrime m) W.functionField :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl _ _
  let p := IsLocalRing.closedPoint (Localization.AtPrime m)
  let φ : W.presheaf.stalk (l p) →+* Localization.AtPrime m := (Scheme.stalkClosedPointTo l).hom
  have hφ_loc : IsLocalHom φ := Scheme.isLocalHom_stalkClosedPointTo l
  have hφ_ff : (algebraMap (Localization.AtPrime m) W.functionField).comp φ =
      algebraMap (W.presheaf.stalk (l p)) W.functionField := by
    have hcat : Scheme.stalkClosedPointTo l ≫
        CommRingCat.ofHom (algebraMap (Localization.AtPrime m) W.functionField) =
        W.presheaf.stalkSpecializes (genericPoint_specializes (l p)) := by
      apply Spec.map_injective; apply (cancel_mono (W.fromSpecStalk (l p))).mp
      rw [Spec.map_comp_assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hl_left,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes (l p))]
    ext s; exact congr($hcat s)
  have hφ_B : φ.comp g = algebraMap B (Localization.AtPrime m) := by
    ext b; apply IsFractionRing.injective (Localization.AtPrime m) W.functionField
    change ((algebraMap (Localization.AtPrime m) W.functionField).comp φ) (g b) = _
    rw [hφ_ff, hg_ff]
    exact IsScalarTower.algebraMap_apply B (Localization.AtPrime m) W.functionField b
  have hcom_φ : (IsLocalRing.maximalIdeal (Localization.AtPrime m)).comap φ =
      IsLocalRing.maximalIdeal (W.presheaf.stalk (l p)) := by
    ext s; rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff]
    exact not_congr ⟨fun h ↦ hφ_loc.map_nonunit s h, fun h ↦ h.map φ⟩
  rw [← hcom_φ, Ideal.comap_comap, hφ_B]; exact Localization.AtPrime.under_maximalIdeal

section NormalCase

variable (k : Type u) [Field k] {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
  [IsLocallyNoetherian W] [IsLocallyNoetherian V]
  [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
  [hW_ft : LocallyOfFiniteType (W ↘ Spec (.of k))]
  [hV_ft : LocallyOfFiniteType (V ↘ Spec (.of k))]

omit [IsLocallyNoetherian W] [IsLocallyNoetherian V] in
private lemma valuative_unique_lift_of_isProper (f : W ⟶ V) [IsProper f] [Surjective f] {y : V}
    [Algebra V.functionField W.functionField]
    (hK : algebraMap V.functionField W.functionField = f.functionFieldMap.hom)
    [Algebra (V.presheaf.stalk y) W.functionField]
    [IsScalarTower (V.presheaf.stalk y) V.functionField W.functionField]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra (V.presheaf.stalk y) B]
    [Algebra B W.functionField] [IsFractionRing B W.functionField]
    [IsScalarTower (V.presheaf.stalk y) B W.functionField]
    (m : Ideal B) [m.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime m)] :
    ∃! l : Spec (.of (Localization.AtPrime m)) ⟶ W,
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime m) W.functionField)) ≫ l =
        W.fromSpecStalk (genericPoint W) ∧
      l ≫ f = Spec.map (CommRingCat.ofHom
        (algebraMap (V.presheaf.stalk y) (Localization.AtPrime m))) ≫ V.fromSpecStalk y := by
  have hval : ValuativeCriterion f := by
    have hp : (@IsProper : MorphismProperty Scheme) f := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hp; exact hp.1.1.1
  have : IsFractionRing (Localization.AtPrime m) W.functionField :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl _ _
  have hw : W.fromSpecStalk (genericPoint W) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime m) W.functionField)) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap (V.presheaf.stalk y) (Localization.AtPrime m))) ≫
          V.fromSpecStalk y) := by
    rw [← Spec.map_comp_assoc, ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
      ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y),
      ← Spec.map_comp_assoc]; congr 2; ext a
    change f.functionFieldMap.hom (algebraMap (V.presheaf.stalk y) V.functionField a) =
      algebraMap (Localization.AtPrime m) W.functionField
        (algebraMap (V.presheaf.stalk y) (Localization.AtPrime m) a)
    rw [IsScalarTower.algebraMap_apply (V.presheaf.stalk y) B (Localization.AtPrime m),
      ← IsScalarTower.algebraMap_apply B (Localization.AtPrime m) W.functionField,
      ← IsScalarTower.algebraMap_apply (V.presheaf.stalk y) B W.functionField,
      IsScalarTower.algebraMap_apply (V.presheaf.stalk y) V.functionField W.functionField, hK]
  obtain ⟨hs⟩ := hval
    { R := Localization.AtPrime m, K := W.functionField, i₁ := W.fromSpecStalk (genericPoint W)
      i₂ := Spec.map (CommRingCat.ofHom
        (algebraMap (V.presheaf.stalk y) (Localization.AtPrime m))) ≫ V.fromSpecStalk y
      commSq := ⟨hw⟩ }
  exact ⟨hs.default.l, ⟨hs.default.fac_left, hs.default.fac_right⟩,
    fun l' ⟨hl₁, hl₂⟩ ↦ congrArg CommSq.LiftStruct.l (hs.uniq ⟨l', hl₁, hl₂⟩)⟩

section NormalFiber

variable (f : W ⟶ V) [hf_over : f.IsOver (Spec (.of k))] [Surjective f]
  (hdim : topologicalKrullDim V = topologicalKrullDim W) {y : V} (hy : Order.coheight y = 1)
  [Algebra V.functionField W.functionField]
  (hK : algebraMap V.functionField W.functionField = f.functionFieldMap.hom)
  [Algebra (V.presheaf.stalk y) W.functionField]
  [IsScalarTower (V.presheaf.stalk y) V.functionField W.functionField]
  (hdimA : ringKrullDim (V.presheaf.stalk y) = 1)
  [Module.Finite (V.presheaf.stalk y) (integralClosure (V.presheaf.stalk y) W.functionField)]
  [IsFractionRing (integralClosure (V.presheaf.stalk y) W.functionField) W.functionField]
  [IsIntegrallyClosed (integralClosure (V.presheaf.stalk y) W.functionField)]
  [Ring.KrullDimLE 1 (integralClosure (V.presheaf.stalk y) W.functionField)]
  (hAB_inj : Function.Injective
    (algebraMap (V.presheaf.stalk y) (integralClosure (V.presheaf.stalk y) W.functionField)))

include k hW_ft hV_ft hf_over hdim hy hK hdimA hAB_inj

private lemma exists_stalkEquiv_of_isNormal [IsNormalScheme W] (x : f ⁻¹' {y}) :
    let B := integralClosure (V.presheaf.stalk y) W.functionField
    ∃ (g : B →+* W.presheaf.stalk x.1)
      (hm : ((IsLocalRing.maximalIdeal (W.presheaf.stalk x.1)).comap g).IsMaximal),
      (∀ b : B, algebraMap (W.presheaf.stalk x.1) W.functionField (g b) = b.1) ∧
      (∀ a : V.presheaf.stalk y, g (algebraMap (V.presheaf.stalk y) B a) =
        ((V.presheaf.stalkCongr (.of_eq (show f x.1 = y from x.2).symm)).hom ≫
          f.stalkMap x.1) a) ∧
      have : ((IsLocalRing.maximalIdeal (W.presheaf.stalk x.1)).comap g).IsPrime := hm.isPrime
      ∃ e : Localization.AtPrime
          ((IsLocalRing.maximalIdeal (W.presheaf.stalk x.1)).comap g) ≃+* W.presheaf.stalk x.1,
        (∀ b : B, e (algebraMap B _ b) = g b) ∧
        (∀ b : B, algebraMap (W.presheaf.stalk x.1) W.functionField
          (e (algebraMap B _ b)) = b.1) := by
  intro B; let A : Type u := V.presheaf.stalk y
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hdimA.le
  have hDVR_x : IsDiscreteValuationRing (W.presheaf.stalk x.1) :=
    IsNormalScheme.isDiscreteValuationRing_stalk x.1
      (coheight_eq_one_of_apply_eq_of_dim_eq k f hdim x.2 hy)
  let ψ : V.presheaf.stalk y ⟶ W.presheaf.stalk x.1 :=
    (V.presheaf.stalkCongr (.of_eq (show f x.1 = y from x.2).symm)).hom ≫ f.stalkMap x.1
  have hstalk_ff : (algebraMap (W.presheaf.stalk x.1) W.functionField).comp ψ.hom =
      algebraMap A W.functionField := by
    have hcat := stalk_specializes_stalkMap_eq f x.2; ext a
    calc algebraMap (W.presheaf.stalk x.1) W.functionField (ψ a)
        = f.functionFieldMap.hom (algebraMap A V.functionField a) := congr($hcat a)
      _ = algebraMap A W.functionField a := by
          rw [IsScalarTower.algebraMap_apply A V.functionField W.functionField, hK]
  let _ : Algebra A (W.presheaf.stalk x.1) := ψ.hom.toAlgebra
  have : IsScalarTower A (W.presheaf.stalk x.1) W.functionField :=
    .of_algebraMap_eq fun a ↦ (congr($hstalk_ff a)).symm
  have hmem : ∀ b : B, ∃ s : W.presheaf.stalk x.1,
      algebraMap (W.presheaf.stalk x.1) W.functionField s = b.1 := fun b ↦
    IsIntegrallyClosed.isIntegral_iff.mp (b.2.tower_top (A := W.presheaf.stalk x.1))
  have hinj := IsFractionRing.injective (W.presheaf.stalk x.1) W.functionField
  let g : B →+* W.presheaf.stalk x.1 :=
    { toFun b := (hmem b).choose
      map_one' := hinj (by rw [(hmem 1).choose_spec, map_one]; rfl)
      map_mul' b₁ b₂ := hinj (by
        rw [map_mul, (hmem _).choose_spec, (hmem b₁).choose_spec, (hmem b₂).choose_spec]; rfl)
      map_zero' := hinj (by rw [(hmem 0).choose_spec, map_zero]; rfl)
      map_add' b₁ b₂ := hinj (by
        rw [map_add, (hmem _).choose_spec, (hmem b₁).choose_spec, (hmem b₂).choose_spec]; rfl) }
  have hg_ff (b : B) : algebraMap (W.presheaf.stalk x.1) W.functionField (g b) = b.1 :=
    (hmem b).choose_spec
  have hg_A (a : A) : g (algebraMap A B a) = ψ a :=
    hinj (by rw [hg_ff]; exact (congr($hstalk_ff a)).symm)
  let m : Ideal B := (IsLocalRing.maximalIdeal (W.presheaf.stalk x.1)).comap g
  have hm_prime : m.IsPrime := Ideal.IsPrime.comap g
  have hψ_loc : IsLocalHom ψ.hom :=
    have : IsLocalHom
        (V.presheaf.stalkCongr (.of_eq (show f x.1 = y from x.2).symm)).hom.hom :=
      isLocalHom_of_isIso _
    RingHom.isLocalHom_comp (f.stalkMap x.1).hom _
  have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ by
    have hcom : m.comap (algebraMap A B) = IsLocalRing.maximalIdeal A := by
      ext a; change g (algebraMap A B a) ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk x.1) ↔ _
      rw [hg_A a, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, mem_nonunits_iff]
      exact not_congr ⟨fun h ↦ hψ_loc.map_nonunit a h, fun h ↦ h.map _⟩
    rw [hbot, Ideal.comap_bot_of_injective _ hAB_inj] at hcom
    exact Ring.ringKrullDim_eq_one_iff_not_isField.mp hdimA
      (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hcom.symm)
  have hm_max : m.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot m hm_ne_bot
  have : IsDiscreteValuationRing (Localization.AtPrime m) :=
    dvr_localizationAtPrime_of_dim_one hdimA hAB_inj m
  let Φ : Localization.AtPrime m →+* W.presheaf.stalk x.1 :=
    IsLocalization.lift (M := m.primeCompl) (g := g) fun s ↦ IsLocalRing.notMem_maximalIdeal.mp s.2
  have hΦ_alg (b : B) : Φ (algebraMap B _ b) = g b := IsLocalization.lift_eq _ b
  have hΦ_ff : (algebraMap (W.presheaf.stalk x.1) W.functionField).comp Φ =
      algebraMap (Localization.AtPrime m) W.functionField := by
    apply IsLocalization.ringHom_ext m.primeCompl; ext b
    change algebraMap (W.presheaf.stalk x.1) W.functionField (Φ (algebraMap B _ b)) = _
    rw [hΦ_alg, hg_ff]
    exact IsScalarTower.algebraMap_apply B (Localization.AtPrime m) W.functionField b
  have hΦ_loc : IsLocalHom Φ := ⟨fun z hz ↦ by
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl z
    have hbm : g b = Φ (IsLocalization.mk' _ b s) * g s.1 := by
      rw [← hΦ_alg b, ← hΦ_alg s.1, ← map_mul, IsLocalization.mk'_spec]
    have hb_mem : b ∈ m.primeCompl := fun hmem ↦ (IsLocalRing.notMem_maximalIdeal.mpr
      (hbm ▸ hz.mul (IsLocalRing.notMem_maximalIdeal.mp s.2))) hmem
    rw [IsLocalization.mk'_eq_mul_mk'_one b s]
    exact (IsLocalization.map_units _ ⟨b, hb_mem⟩).mul
      (isUnit_iff_exists_inv.mpr ⟨algebraMap B _ s.1, by rw [IsLocalization.mk'_spec, map_one]⟩)⟩
  have hbij_comp := bijective_rangeRestrict_comp_of_valuationRing
    (R := Localization.AtPrime m) (K := W.functionField) Φ
    (algebraMap (W.presheaf.stalk x.1) W.functionField) hΦ_ff
  have hbij : Function.Bijective Φ :=
    ⟨Function.Injective.of_comp
      (f := (algebraMap (W.presheaf.stalk x.1) W.functionField).rangeRestrict) hbij_comp.1,
      fun s ↦ let ⟨z, hz⟩ := hbij_comp.2 ⟨algebraMap _ W.functionField s, s, rfl⟩
        ⟨z, hinj (congrArg Subtype.val hz)⟩⟩
  exact ⟨g, hm_max, hg_ff, hg_A, RingEquiv.ofBijective Φ hbij, hΦ_alg, fun b ↦ by
    change algebraMap (W.presheaf.stalk x.1) W.functionField (Φ (algebraMap B _ b)) = b.1
    rw [hΦ_alg, hg_ff]⟩

private lemma fiber_equiv_maxSpec_of_isNormal_of_isProper [IsNormalScheme W] [IsProper f] :
    let B := integralClosure (V.presheaf.stalk y) W.functionField
    ∃ eFib : f ⁻¹' {y} ≃ {m : Ideal B | m.IsMaximal},
      ∀ x : f ⁻¹' {y},
        have : (eFib x).1.IsPrime := (eFib x).2.isPrime
        ∃ e : Localization.AtPrime (eFib x).1 ≃+* W.presheaf.stalk x.1,
          (∀ a : V.presheaf.stalk y, e (algebraMap (V.presheaf.stalk y) _ a) =
            ((V.presheaf.stalkCongr (.of_eq (show f x.1 = y from x.2).symm)).hom ≫
              f.stalkMap x.1) a) ∧
          (∀ b : B, algebraMap (W.presheaf.stalk x.1) W.functionField
            (e (algebraMap B _ b)) = b.1) := by
  intro B; let A : Type u := V.presheaf.stalk y
  have hdata := fun x : f ⁻¹' {y} ↦
    exists_stalkEquiv_of_isNormal k f hdim hy hK hdimA hAB_inj x
  choose toStalk hmax htoStalk_ff htoStalk_A eStalk heStalk_B heStalk_ff using hdata
  let toMaxSpec (x : f ⁻¹' {y}) : {m : Ideal B | m.IsMaximal} := ⟨_, hmax x⟩
  have hval_lift (m : {m : Ideal B | m.IsMaximal}) :
      have : m.1.IsPrime := m.2.isPrime
      ∃! l : Spec (.of (Localization.AtPrime m.1)) ⟶ W,
        Spec.map (CommRingCat.ofHom
            (algebraMap (Localization.AtPrime m.1) W.functionField)) ≫ l =
          W.fromSpecStalk (genericPoint W) ∧
        l ≫ f = Spec.map (CommRingCat.ofHom
            (algebraMap A (Localization.AtPrime m.1))) ≫ V.fromSpecStalk y := by
    have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
    have : IsDiscreteValuationRing (Localization.AtPrime m.1) :=
      dvr_localizationAtPrime_of_dim_one hdimA hAB_inj m.1
    exact valuative_unique_lift_of_isProper f (y := y) hK m.1
  let liftOf (m : {m : Ideal B | m.IsMaximal}) :
      have : m.1.IsPrime := m.2.isPrime
      Spec (.of (Localization.AtPrime m.1)) ⟶ W := (hval_lift m).choose
  have hlift_spec (m : {m : Ideal B | m.IsMaximal}) := (hval_lift m).choose_spec
  let fromMaxSpec (m : {m : Ideal B | m.IsMaximal}) : f ⁻¹' {y} :=
    have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
    have := Algebra.instIsLocalHomLocalizationAtPrimeOfIsMaximal (A := A) m.1
    ⟨(liftOf m) (IsLocalRing.closedPoint (Localization.AtPrime m.1)), by
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      have h1 : f ((liftOf m) (IsLocalRing.closedPoint _)) =
          (liftOf m ≫ f) (IsLocalRing.closedPoint _) := rfl
      rw [h1, (hlift_spec m).1.2]
      change V.fromSpecStalk y (Spec.map (CommRingCat.ofHom
        (algebraMap A (Localization.AtPrime m.1))) (IsLocalRing.closedPoint _)) = y
      rw [Spec_closedPoint, V.fromSpecStalk_closedPoint]⟩
  have hbij_fib : Function.Bijective toMaxSpec :=
    Function.bijective_iff_has_inverse.mpr ⟨fromMaxSpec,
      fun x ↦ Subtype.ext <| by
        have : (toMaxSpec x).1.IsPrime := (toMaxSpec x).2.isPrime
        exact lift_closedPoint_eq_of_stalkEquiv f x.2 (toMaxSpec x).1 (eStalk x) (heStalk_ff x)
          (fun a ↦ by
            change (eStalk x) (algebraMap A (Localization.AtPrime (toMaxSpec x).1) a) = _
            rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime (toMaxSpec x).1),
              heStalk_B x, htoStalk_A x a])
          (liftOf (toMaxSpec x)) (hlift_spec (toMaxSpec x)).2,
      fun m ↦ Subtype.ext <| by
        have : m.1.IsMaximal := m.2
        exact comap_maximalIdeal_eq_of_lift m.1 (liftOf m) (hlift_spec m).1.1
          (toStalk (fromMaxSpec m)) (htoStalk_ff (fromMaxSpec m))⟩
  refine ⟨Equiv.ofBijective toMaxSpec hbij_fib, fun x ↦ ⟨eStalk x, fun a ↦ ?_, heStalk_ff x⟩⟩
  change (eStalk x) (algebraMap A (Localization.AtPrime (toMaxSpec x).1) a) = _
  rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime (toMaxSpec x).1), heStalk_B x,
    htoStalk_A x a]

end NormalFiber

omit [IsIntegral W] [IsIntegral V] [IsLocallyNoetherian W] [IsLocallyNoetherian V] in
private lemma residueDegree_eq_finrank_of_stalkEquiv
    (f : W ⟶ V) {y : V} {x : W} (hx : f x = y)
    {B : Type u} [CommRing B] [Algebra (V.presheaf.stalk y) B] (m : Ideal B) [m.IsMaximal]
    [IsLocalHom (algebraMap (V.presheaf.stalk y) (Localization.AtPrime m))]
    (e : Localization.AtPrime m ≃+* W.presheaf.stalk x)
    (he_A : ∀ a : V.presheaf.stalk y, e (algebraMap (V.presheaf.stalk y) _ a) =
      ((V.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ f.stalkMap x) a) :
    f.residueDegree x =
      Module.finrank (IsLocalRing.ResidueField (V.presheaf.stalk y)) m.ResidueField := by
  let A : Type u := V.presheaf.stalk y
  let eA : (V.presheaf.stalk (f x) : Type u) ≃+* A :=
    (V.presheaf.stalkCongr (.of_eq hx)).commRingCatIsoToRingEquiv
  have hcomm : (algebraMap A (Localization.AtPrime m)).comp eA.toRingHom =
      e.symm.toRingHom.comp (f.stalkMap x).hom := by
    ext s; apply e.injective
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]; rw [he_A (eA s)]
    change (f.stalkMap x)
      (((V.presheaf.stalkCongr (.of_eq hx)).hom ≫ (V.presheaf.stalkCongr (.of_eq hx)).inv) s) = _
    rw [Iso.hom_inv_id]; rfl
  let _ : Algebra (V.residueField (f x)) (W.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  rw [Scheme.Hom.residueDegree]
  refine Algebra.finrank_eq_of_equiv_equiv
    (IsLocalRing.ResidueField.mapEquiv eA) (IsLocalRing.ResidueField.mapEquiv e.symm)
    (RingHom.ext fun κv ↦ ?_)
  obtain ⟨sv, rfl⟩ := IsLocalRing.residue_surjective κv
  change IsLocalRing.ResidueField.map (algebraMap A (Localization.AtPrime m))
      (IsLocalRing.ResidueField.mapEquiv eA (IsLocalRing.residue _ sv)) =
    IsLocalRing.ResidueField.mapEquiv e.symm
      (IsLocalRing.ResidueField.map (f.stalkMap x).hom (IsLocalRing.residue _ sv))
  rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.mapEquiv_apply,
    IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.map_residue]
  exact congrArg (IsLocalRing.residue _) (congr($hcomm sv))

private lemma map_height_div_apply_of_fiber_equiv (f : W ⟶ V) [f.IsOver (Spec (.of k))]
    [Surjective f] (hdim : topologicalKrullDim V = topologicalKrullDim W) {y : V}
    (hy : Order.coheight y = 1)
    [Algebra V.functionField W.functionField] [FiniteDimensional V.functionField W.functionField]
    (hK : (algebraMap V.functionField W.functionField : V.functionField →+* W.functionField) =
      f.functionFieldMap.hom)
    [Algebra (V.presheaf.stalk y) W.functionField]
    [IsScalarTower (V.presheaf.stalk y) V.functionField W.functionField]
    {B : Type u} [CommRing B] [IsDomain B]
    [Algebra (V.presheaf.stalk y) B] [Module.Finite (V.presheaf.stalk y) B]
    [Algebra B W.functionField] [IsFractionRing B W.functionField]
    [IsScalarTower (V.presheaf.stalk y) B W.functionField]
    [Ring.KrullDimLE 1 (V.presheaf.stalk y)]
    (hdimA : ringKrullDim (V.presheaf.stalk y) = 1)
    (hAB_inj : Function.Injective (algebraMap (V.presheaf.stalk y) B))
    (eFib : f ⁻¹' {y} ≃ {m : Ideal B | m.IsMaximal})
    (hstalkEquiv : ∀ x : f ⁻¹' {y},
      have : (eFib x).1.IsPrime := (eFib x).2.isPrime
      ∃ e : Localization.AtPrime (eFib x).1 ≃+* W.presheaf.stalk x.1,
        (∀ a : V.presheaf.stalk y, e (algebraMap (V.presheaf.stalk y) _ a) =
          ((V.presheaf.stalkCongr (.of_eq (show f x.1 = y from x.2).symm)).hom ≫
            f.stalkMap x.1) a) ∧
        (∀ b : B, algebraMap (W.presheaf.stalk x.1) W.functionField
          (e (algebraMap B _ b)) = algebraMap B W.functionField b))
    (r : W.functionFieldˣ) :
    (∑ᶠ x ∈ f ⁻¹' {y},
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div r x * (f.residueDegree x : ℤ)) =
    V.ord (f.functionFieldNorm r : V.functionField) y := by
  classical
  have hnorm : (f.functionFieldNorm r : V.functionField) =
      Algebra.norm V.functionField (r : W.functionField) := by
    rw [coe_functionFieldNorm]
    have hAlg : f.functionFieldMap.hom.toAlgebra = ‹Algebra V.functionField W.functionField› :=
      Algebra.algebra_ext _ _ fun c ↦ by
        change f.functionFieldMap.hom c = algebraMap V.functionField W.functionField c
        rw [hK]
    exact congrArg (fun I : Algebra V.functionField W.functionField ↦
      @Algebra.norm V.functionField W.functionField _ _ I (r : W.functionField)) hAlg
  rw [V.ord_eq_ordHom_of_coheight_eq_one hy, hnorm]
  change _ = Ring.ordFracAdd (V.presheaf.stalk y)
    (Algebra.norm V.functionField (r : W.functionField))
  rw [Algebra.ordFracAdd_norm_eq_finsum_of_ringKrullDim_eq_one
    V.functionField W.functionField hdimA hAB_inj r,
    ← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv eFib]
  refine finsum_congr fun x ↦ ?_
  have hx1 := coheight_eq_one_of_apply_eq_of_dim_eq k f hdim x.2 hy
  have hm_max : (eFib x).1.IsMaximal := (eFib x).2
  have hm_prime := hm_max.isPrime
  have h1 := Algebra.ringKrullDim_localizationAtPrime_eq_one hdimA hAB_inj (eFib x).1
  have := h1.1; have := h1.2.1; have := krullDimLE_of_coheight_le hx1.le
  obtain ⟨e, he_A, he_B⟩ := hstalkEquiv x
  have he_ff : (algebraMap (W.presheaf.stalk x.1) W.functionField).comp e.toRingHom =
      algebraMap (Localization.AtPrime (eFib x).1) W.functionField := by
    apply IsLocalization.ringHom_ext (eFib x).1.primeCompl; ext b
    change algebraMap (W.presheaf.stalk x.1) W.functionField (e (algebraMap B _ b)) = _
    rw [he_B b]
    exact IsScalarTower.algebraMap_apply B (Localization.AtPrime (eFib x).1) W.functionField b
  have hord_x : W.ord (r : W.functionField) x.1 =
      Ring.ordFracAdd (Localization.AtPrime (eFib x).1) (r : W.functionField) := by
    rw [W.ord_eq_ordHom_of_coheight_eq_one hx1, Ring.ordFracAdd_def]; congr 2
    exact TauCeti.Ring.ordFrac_map_of_ringEquiv e (RingHom.id W.functionField)
      (fun s ↦ (congr($he_ff s)).symm) (r : W.functionField)
  have := Algebra.instIsLocalHomLocalizationAtPrimeOfIsMaximal (A := V.presheaf.stalk y) (eFib x).1
  have hdeg_x := residueDegree_eq_finrank_of_stalkEquiv f x.2 (eFib x).1 e he_A
  rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, hord_x, hdeg_x, mul_comm]

private lemma map_height_div_eq_div_functionFieldNorm_of_isProper_of_isNormal [IsNormalScheme W]
    (f : W ⟶ V) [f.IsOver (Spec (.of k))] [IsProper f] [Surjective f]
    (hdim : topologicalKrullDim V = topologicalKrullDim W) (r : W.functionFieldˣ) :
    AlgebraicCycle.map f height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div (f.functionFieldNorm r) := by
  classical
  ext y; rw [AlgebraicCycle.map_height_apply k, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
  by_cases hy : Order.coheight y = 1
  · let A : Type u := V.presheaf.stalk y
    have := stalk_isNagata_of_locallyOfFiniteType k y
    have hdimA : ringKrullDim A = 1 := by rw [ringKrullDim_stalk_eq_coheight, hy]; rfl
    have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hdimA.le
    let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
    have := finiteDimensional_functionField_of_dim_eq k f hdim
    let _ : Algebra A W.functionField :=
      (f.functionFieldMap.hom.comp (algebraMap A V.functionField)).toAlgebra
    have : IsScalarTower A V.functionField W.functionField := .of_algebraMap_eq fun _ ↦ rfl
    let B : Type u := integralClosure A W.functionField
    have := TauCeti.Ring.IsJapanese.finite_integralClosure (R := A) V.functionField W.functionField
    have := Algebra.IsIntegral.of_finite A B
    have := integralClosure.isFractionRing_of_finite_extension (A := A)
      V.functionField W.functionField
    have := IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn B W.functionField
    have hAB_inj : Function.Injective (algebraMap A B) :=
      Function.Injective.of_comp (f := algebraMap B W.functionField) <| by
        rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq A B W.functionField,
          IsScalarTower.algebraMap_eq A V.functionField W.functionField, RingHom.coe_comp]
        exact f.functionFieldMap.hom.injective.comp (IsFractionRing.injective A V.functionField)
    have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr
      ((TauCeti.ringKrullDim_le_of_isIntegral (R := A) (S := B)).trans hdimA.le)
    obtain ⟨eFib, hstalkEquiv⟩ :=
      fiber_equiv_maxSpec_of_isNormal_of_isProper k f hdim hy rfl hdimA hAB_inj
    exact map_height_div_apply_of_fiber_equiv k f hdim hy rfl hdimA hAB_inj eFib hstalkEquiv r
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hy]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    by_cases hx1 : Order.coheight x = 1
    · by_cases hdeg : f.residueDegree x = 0
      · simp [hdeg]
      · exfalso; apply hy
        have hht := hx ▸ height_apply_eq_height_of_residueDegree_ne_zero k f hdeg
        have hW := coheight_add_height_eq_topologicalKrullDim k x
        have hV := coheight_add_height_eq_topologicalKrullDim k y
        rw [hx1, ← hht, ← hdim, ← hV] at hW
        have hht_ne : Order.height y ≠ ⊤ := by
          rw [height_eq_toNat_trdeg_residueField k]; exact ENat.natCast_ne_top _
        exact WithTop.add_right_cancel hht_ne (by exact_mod_cast hW.symm)
    · rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
        W.ord_eq_zero_of_coheight_neq_one hx1, zero_mul]

/-- **Fulton Proposition 1.4 (equal-dimension norm formula).** If `f : W ⟶ V` is a proper
surjective morphism of integral schemes of equal dimension locally of finite type over `Spec k`,
then `f_*(div r) = div(N_f(r))` for every nonzero rational function `r ∈ K(W)ˣ`. -/
theorem map_height_div_eq_div_functionFieldNorm_of_isProper (f : W ⟶ V) [f.IsOver (Spec (.of k))]
    [IsProper f] [Surjective f] (hdim : topologicalKrullDim V = topologicalKrullDim W)
    (r : W.functionFieldˣ) :
    AlgebraicCycle.map f height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div (f.functionFieldNorm r) := by
  set ι : Spec W.functionField ⟶ W := W.fromSpecStalk (genericPoint W)
  set Wn : Scheme.{u} := ι.normalization; set ν : Wn ⟶ W := ι.fromNormalization
  have hfin : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_iff.mpr fun U hU _ ↦ by
      let _ : Algebra k Γ(W, U) :=
        (((W ↘ Spec (.of k)).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
      have : Algebra.FiniteType k Γ(W, U) :=
        (W ↘ Spec (.of k)).finiteType_ΓSpecIso_inv_comp_appLE hU
      have := TauCeti.Ring.IsUniversallyJapanese.of_field k
      have := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType k Γ(W, U); infer_instance
  have : IsLocallyNoetherian Wn := LocallyOfFiniteType.isLocallyNoetherian ν
  let _ : Wn.Over (Spec (.of k)) := ⟨ν ≫ (W ↘ Spec (.of k))⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Wn ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (ν ≫ (W ↘ Spec (.of k))))
  have hsurj : Surjective ν := ⟨fun w ↦
    (genericPoint_specializes w).mem_closed ν.isClosedMap.isClosed_range
      ⟨ι.toNormalization (genericPoint (Spec W.functionField)), by
        rw [← Scheme.Hom.comp_apply, ι.toNormalization_fromNormalization,
          ι.genericPoint_eq_of_isDominant]⟩⟩
  have hι_iso : IsIso ι.functionFieldMap := by
    let p0 : Spec W.functionField := IsLocalRing.closedPoint (W.functionField : Type u)
    have hη_eq : genericPoint (Spec W.functionField) = p0 := Subsingleton.elim _ _
    have hsp : ∀ {x y : Spec W.functionField} (h : x = y),
        IsIso ((Spec W.functionField).presheaf.stalkSpecializes (specializes_of_eq h)) := by
      rintro x _ rfl; simp only [TopCat.Presheaf.stalkSpecializes_refl]; infer_instance
    have := hsp hη_eq
    have h1 : Spec.map ι.functionFieldMap = Spec.map ((stalkClosedPointIso W.functionField).inv ≫
        (Spec W.functionField).presheaf.stalkSpecializes (specializes_of_eq hη_eq)) := by
      rw [Spec.map_comp, Spec_stalkClosedPointIso]
      change _ = _ ≫ (Spec W.functionField).fromSpecStalk p0
      rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hη_eq)]
      exact (cancel_mono ι).mp (Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk ι)
    rw [Spec.map_inj] at h1; rw [h1]; exact inferInstance
  have hν_bij : Function.Bijective ν.functionFieldMap.hom := by
    have hcomp_cat : ν.functionFieldMap ≫ ι.toNormalization.functionFieldMap = ι.functionFieldMap :=
      (Scheme.Hom.eq_functionFieldMap_iff ι _).mpr <| by
        rw [Spec.map_comp_assoc, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
          Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc,
          ι.toNormalization_fromNormalization]
    refine ⟨ν.functionFieldMap.hom.injective, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso ι.functionFieldMap).2
      (ι.toNormalization.functionFieldMap.hom y)
    exact ⟨x, ι.toNormalization.functionFieldMap.hom.injective (by
      have hcomp := congrArg CommRingCat.Hom.hom hcomp_cat
      rw [CommRingCat.hom_comp] at hcomp; rw [← RingHom.comp_apply, hcomp, hx])⟩
  have hdim_Wn : topologicalKrullDim V = topologicalKrullDim Wn := by
    let eK : W.functionField ≃ₐ[k] Wn.functionField :=
      AlgEquiv.ofBijective (ν.functionFieldAlgHom k)
        ((funext (ν.functionFieldAlgHom_apply k) : _ = _).symm ▸ hν_bij)
    rw [hdim, topologicalKrullDim_eq_toNat_trdeg_functionField k, eK.trdeg_eq,
      ← topologicalKrullDim_eq_toNat_trdeg_functionField k]
  let rn : Wn.functionFieldˣ := Units.map ν.functionFieldMap.hom.toMonoidHom r
  have hnorm_ν : ν.functionFieldNorm rn = r := by
    let _ : Algebra W.functionField Wn.functionField := ν.functionFieldMap.hom.toAlgebra
    have hrank : Module.finrank W.functionField Wn.functionField = 1 := by
      rw [← (AlgEquiv.ofBijective (Algebra.ofId _ _) hν_bij).toLinearEquiv.finrank_eq,
        Module.finrank_self]
    ext; rw [Scheme.Hom.coe_functionFieldNorm, Units.coe_map]
    change Algebra.norm W.functionField (algebraMap W.functionField Wn.functionField _) = _
    rw [Algebra.norm_algebraMap, hrank, pow_one]
  have hnorm_comp : (ν ≫ f).functionFieldNorm rn = f.functionFieldNorm r := by
    let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
    let _ : Algebra V.functionField Wn.functionField := (ν ≫ f).functionFieldMap.hom.toAlgebra
    let eV : W.functionField ≃ₐ[V.functionField] Wn.functionField :=
      AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective ν.functionFieldMap.hom hν_bij) fun v ↦ by
        change ν.functionFieldMap (f.functionFieldMap v) = (ν ≫ f).functionFieldMap v
        rw [Scheme.Hom.functionFieldMap_comp]; rfl
    ext; rw [coe_functionFieldNorm, coe_functionFieldNorm]
    exact Algebra.norm_eq_of_algEquiv eV (r : W.functionField)
  rw [← congrArg TauCeti.AlgebraicGeometry.AlgebraicCycle.div hnorm_ν,
    ← map_height_div_eq_div_functionFieldNorm k ν rn, ← AlgebraicCycle.map_height_comp k ν f,
    map_height_div_eq_div_functionFieldNorm_of_isProper_of_isNormal k (ν ≫ f) hdim_Wn rn,
    hnorm_comp]

end NormalCase

end AlgebraicGeometry.Scheme.Hom

