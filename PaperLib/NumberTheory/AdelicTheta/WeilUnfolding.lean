/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
public import TauCeti.MeasureTheory.Measure.Haar.Unique
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Weil unfolding on the norm-one idele group

Let `K` be a number field. The norm-one idele group `IdeleNormOne K = ker(‖·‖) ≤ GL₁(𝔸_K)` is a
closed, locally compact, Hausdorff subgroup of the idele group, containing the principal ideles
`Kˣ` as a discrete subgroup, and the quotient `IdeleNormOne K ⧸ Kˣ` is topologically isomorphic to
the compact norm-one idele class group `C_K¹ = IdeleClassGroup.normOne K`.

To relate Haar integration on `IdeleNormOne K` and on `C_K¹` without introducing branch cuts for
roots of unity, we build a measurable, relatively compact set `torsionFundSet K ⊆ IdeleNormOne K`
which meets every `Kˣ`-orbit in exactly `w_K = NumberField.Units.torsionOrder K` points. Given any
Haar measure `μ₁` on `C_K¹`, this produces a compatible Haar measure `weilHaarMeasure K μ₁` on
`IdeleNormOne K` satisfying the Weil quotient-integral unfolding formula for both `ℝ≥0∞`-valued
and Bochner-integrable `ℂ`-valued functions.

## Main definitions

* `NumberField.AdelicTheta.Global.IdeleNormOne`: the norm-one idele group
  `(ideleNorm (K := K)).ker`.
* `NumberField.AdelicTheta.Global.principalToNormOne`: the diagonal embedding
  `Kˣ →* IdeleNormOne K`.
* `NumberField.AdelicTheta.Global.normOneProj`: the continuous quotient homomorphism
  `IdeleNormOne K →ₜ* IdeleClassGroup.normOne K`.
* `NumberField.AdelicTheta.Global.ideleNormOneQuotientEquiv`: the topological group isomorphism
  `IdeleNormOne K ⧸ (principalToNormOne K).range ≃ₜ* IdeleClassGroup.normOne K`.
* `NumberField.AdelicTheta.Global.torsionFundSet`: a measurable relatively compact set meeting
  every `Kˣ`-orbit in `IdeleNormOne K` with constant multiplicity `w_K`.
* `NumberField.AdelicTheta.Global.orbitSum`: the sum over the `Kˣ`-orbit of a representative in
  `IdeleNormOne K`.
* `NumberField.AdelicTheta.Global.foldedMeasure`: the folded quotient pushforward measure on
  `IdeleClassGroup.normOne K` associated to a measure on `IdeleNormOne K`.
* `NumberField.AdelicTheta.Global.weilHaarMeasure`: the Haar measure on `IdeleNormOne K`
  compatible with a given Haar measure on `IdeleClassGroup.normOne K`.

## Main results

* `NumberField.AdelicTheta.Global.tsum_indicator_torsionFundSet`: every `Kˣ`-orbit meets
  `torsionFundSet K` in exactly `torsionOrder K` points.
* `NumberField.AdelicTheta.Global.foldedMeasure_weilHaarMeasure`: the folded measure of
  `weilHaarMeasure K μ₁` coincides with `μ₁`.
* `NumberField.AdelicTheta.Global.eq_weilHaarMeasure_of_foldedMeasure_eq`: uniqueness of
  `weilHaarMeasure K μ₁` among Haar measures with folded measure `μ₁`.
* `NumberField.AdelicTheta.Global.existsUnique_haar_foldedMeasure_eq`: existence and uniqueness of
  a Haar measure on `IdeleNormOne K` with folded measure `μ₁`.
* `NumberField.AdelicTheta.Global.lintegral_weilUnfolding`: the `ℝ≥0∞`-valued Weil unfolding
  formula.
* `NumberField.AdelicTheta.Global.weilHaarMeasure_torsionFundSet`: the volume of
  `torsionFundSet K` is `w_K · μ₁(C_K¹)`.
* `NumberField.AdelicTheta.Global.integral_weilUnfolding`: the Bochner `ℂ`-valued Weil unfolding
  formula.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.Units TauCeti.GlobalNumberFields Topology
open scoped ENNReal NNReal Pointwise

namespace NumberField.AdelicTheta.Global

variable (K : Type*) [Field K] [NumberField K]

/-! ### Norm-one idele group and principal norm-one subgroup -/

/-- The norm-one idele group `GL₁(𝔸_K)¹`, defined as the kernel of the idele norm. -/
abbrev IdeleNormOne : Subgroup (IdeleGroup (𝓞 K) K) :=
  (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker

/-- The norm-one idele group is closed in the idele group. -/
theorem isClosed_ideleNormOne :
    IsClosed (IdeleNormOne K : Set (IdeleGroup (𝓞 K) K)) :=
  isClosed_singleton.preimage (TauCeti.GlobalNumberFields.continuous_ideleNorm (K := K))

/-- The norm-one idele group is locally compact, as a closed subgroup of the locally compact
idele group. -/
scoped instance instLocallyCompactSpaceIdeleNormOne : LocallyCompactSpace (IdeleNormOne K) :=
  (isClosed_ideleNormOne K).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The diagonal embedding of `Kˣ` into the norm-one idele group `GL₁(𝔸_K)¹`. -/
def principalToNormOne : Kˣ →* IdeleNormOne K where
  toFun x := ⟨IdeleGroup.unitEmbedding (𝓞 K) K x,
    TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)

/-- Coercing `principalToNormOne K x` to the idele group recovers `IdeleGroup.unitEmbedding`. -/
@[simp]
theorem coe_principalToNormOne (x : Kˣ) :
    ((principalToNormOne K x : IdeleNormOne K) : IdeleGroup (𝓞 K) K) =
      IdeleGroup.unitEmbedding (𝓞 K) K x := by
  simp [principalToNormOne]

/-- The diagonal embedding `Kˣ → GL₁(𝔸_K)¹` is injective. -/
theorem principalToNormOne_injective : Function.Injective (principalToNormOne K) := by
  intro x y hxy
  have hval : (IdeleGroup.unitEmbedding (𝓞 K) K x : AdeleRing (𝓞 K) K) =
      (IdeleGroup.unitEmbedding (𝓞 K) K y : AdeleRing (𝓞 K) K) :=
    congrArg (fun z : IdeleNormOne K ↦ (z.1 : AdeleRing (𝓞 K) K)) hxy
  rw [IdeleGroup.val_unitEmbedding_apply, IdeleGroup.val_unitEmbedding_apply] at hval
  exact Units.ext ((AdeleRing.algebraMap_injective (𝓞 K) K) hval)

/-- The image of `Kˣ` in `GL₁(𝔸_K)¹` is discrete. -/
scoped instance instDiscreteTopologyRangePrincipalToNormOne :
    DiscreteTopology (principalToNormOne K).range := by
  let f : (principalToNormOne K).range → AdeleRing.principalSubgroup (𝓞 K) K :=
    fun z ↦ ⟨(z.1.1 : AdeleRing (𝓞 K) K),
      (IdeleGroup.mem_principalSubgroup_iff (𝓞 K) K z.1.1).mp <| by
        rcases z.2 with ⟨x, hx⟩
        exact ⟨x, congrArg Subtype.val hx⟩⟩
  have hf_cont : Continuous f :=
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hf_inj : Function.Injective f := fun _ _ hab ↦
    Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val hab)))
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- The canonical projection `GL₁(𝔸_K)¹ →ₜ* C_K¹`. -/
def normOneProj : IdeleNormOne K →ₜ* IdeleClassGroup.normOne K where
  toFun z := ⟨(z.1 : IdeleClassGroup (𝓞 K) K),
    IdeleClassGroup.mk_mem_normOne_iff.mpr z.2⟩
  map_one' := Subtype.ext (QuotientGroup.mk_one _)
  map_mul' x y := Subtype.ext (QuotientGroup.mk_mul _ x.1 y.1)
  continuous_toFun := (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _

/-- Coercing `normOneProj K z` to the full idele class group recovers the class of `z.1`. -/
@[simp]
theorem coe_normOneProj (z : IdeleNormOne K) :
    ((normOneProj K z : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) =
      (z.1 : IdeleClassGroup (𝓞 K) K) := by
  simp [normOneProj]

/-- The projection `GL₁(𝔸_K)¹ → C_K¹` is surjective. -/
theorem normOneProj_surjective : Function.Surjective (normOneProj K) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨⟨x, IdeleClassGroup.mk_mem_normOne_iff.mp hc⟩, rfl⟩

/-- The kernel of `GL₁(𝔸_K)¹ → C_K¹` is the principal norm-one subgroup `Kˣ`. -/
theorem ker_normOneProj :
    (normOneProj K : IdeleNormOne K →* IdeleClassGroup.normOne K).ker =
      (principalToNormOne K).range := by
  ext z
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, Subtype.ext_iff, OneMemClass.coe_one]
  change ((normOneProj K z : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) = 1 ↔ _
  rw [coe_normOneProj, QuotientGroup.eq_one_iff]
  simp only [IdeleGroup.principalSubgroup, MonoidHom.mem_range, Subtype.ext_iff,
    coe_principalToNormOne]

/-- The projection `GL₁(𝔸_K)¹ → C_K¹` is an open quotient map. -/
theorem isOpenQuotientMap_normOneProj : IsOpenQuotientMap (normOneProj K) := by
  refine ⟨normOneProj_surjective K, (normOneProj K).continuous, fun U hU ↦ ?_⟩
  rw [isOpen_induced_iff] at hU ⊢
  obtain ⟨V, hV, rfl⟩ := hU
  refine ⟨QuotientGroup.mk '' V, QuotientGroup.isOpenMap_coe V hV, ?_⟩
  ext ⟨c, hc⟩
  simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨x, hxV, rfl⟩
    exact ⟨x, IdeleClassGroup.mk_mem_normOne_iff.mp hc, hxV, Subtype.ext rfl⟩
  · rintro ⟨x, _, hxV, hxc⟩
    exact ⟨x, hxV, congrArg Subtype.val hxc⟩

/-- The topological group isomorphism `GL₁(𝔸_K)¹ / Kˣ ≃ₜ* C_K¹`. -/
def ideleNormOneQuotientEquiv :
    IdeleNormOne K ⧸ (principalToNormOne K).range ≃ₜ* IdeleClassGroup.normOne K :=
  (Subgroup.quotientContinuousMulEquivOfEq (ker_normOneProj K).symm).trans
    (ContinuousMulEquiv.quotientKerEquivOfSurjective
      (normOneProj K : IdeleNormOne K →* IdeleClassGroup.normOne K)
      ((isOpenQuotientMap_normOneProj K).isOpenMap.isStrictMap (normOneProj K).continuous)
      (normOneProj_surjective K))

/-- `ideleNormOneQuotientEquiv K` sends the quotient class of `z` to `normOneProj K z`. -/
@[simp]
theorem ideleNormOneQuotientEquiv_mk (z : IdeleNormOne K) :
    ideleNormOneQuotientEquiv K (z : IdeleNormOne K ⧸ (principalToNormOne K).range) =
      normOneProj K z := by
  simp [ideleNormOneQuotientEquiv]

/-- The inverse of `ideleNormOneQuotientEquiv K` sends `normOneProj K z` to the quotient class of
`z`. -/
@[simp]
theorem ideleNormOneQuotientEquiv_symm_apply (z : IdeleNormOne K) :
    (ideleNormOneQuotientEquiv K).symm (normOneProj K z) =
      (z : IdeleNormOne K ⧸ (principalToNormOne K).range) := by
  rw [← ideleNormOneQuotientEquiv_mk K z, (ideleNormOneQuotientEquiv K).symm_apply_apply]

/-! ### Torsion-multiplicity Borel fundamental set -/

/-- Multiplying an idele by a global unit acts on its infinite component by the mixed-space unit
action. -/
private lemma ringEquiv_mixedSpace_mul_unitEmbedding (z : IdeleGroup (𝓞 K) K) (u : (𝓞 K)ˣ) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u) * z :
        AdeleRing (𝓞 K) K).1) =
      u • InfiniteAdeleRing.ringEquiv_mixedSpace K (z : AdeleRing (𝓞 K) K).1 := by
  rw [unitSMul_smul, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, ← map_mul,
    IdeleGroup.val_unitEmbedding_apply, AdeleRing.fst_mul]
  refine congrArg _ (congrArg (· * _) (funext fun w ↦ ?_))
  rw [AdeleRing.algebraMap_fst_apply, InfiniteAdeleRing.algebraMap_apply, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- A principal finite idele is everywhere integral if and only if it comes from a global unit. -/
private lemma mem_integralUnits_iff_exists_ringOfIntegers_unit {x : Kˣ} :
    FiniteAdeleRing.unitEmbedding (𝓞 K) K x ∈ FiniteAdeleRing.integralUnits (𝓞 K) K ↔
      ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K) u = x := by
  have hcomap : FiniteAdeleRing.unitEmbedding (𝓞 K) K x ∈ FiniteAdeleRing.integralUnits (𝓞 K) K ↔
      x ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K := by
    rw [← FiniteAdeleRing.sIntegralUnits_empty, ← Subgroup.mem_comap,
      FiniteAdeleRing.comap_unitEmbedding_sIntegralUnits]
  rw [hcomap, Set.mem_unit_empty_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, Units.ext (by simpa using hu)⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu ▸ rfl⟩⟩

/-- The base piece `H₀ ⊆ GL₁(𝔸_K)¹` of ideles whose finite part is an everywhere-integral unit
and whose infinite part lies in the mixed-space fundamental cone. -/
private def baseConeSet : Set (IdeleNormOne K) :=
  {z : IdeleNormOne K |
    IdeleGroup.toFiniteIdele (𝓞 K) K z.1 ∈ FiniteAdeleRing.integralUnits (𝓞 K) K ∧
    InfiniteAdeleRing.ringEquiv_mixedSpace K (z.1 : AdeleRing (𝓞 K) K).1 ∈
      NumberField.mixedEmbedding.fundamentalCone K}

/-- Chosen norm-one idele representatives for the ideal class group of `K`. -/
private def classRep (c : ClassGroup (𝓞 K)) : IdeleNormOne K :=
  ⟨(ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq (K := K) c).choose,
    (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq (K := K) c).choose_spec.1⟩

private lemma toClassGroup_classRep (c : ClassGroup (𝓞 K)) :
    FiniteAdeleRing.toClassGroup (𝓞 K) K
      (IdeleGroup.toFiniteIdele (𝓞 K) K (classRep K c).1) = c :=
  (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq (K := K) c).choose_spec.2

/-- A Borel fundamental set `𝓕' ⊆ GL₁(𝔸_K)¹` meeting every `Kˣ`-orbit with constant multiplicity
equal to the number `w_K` of roots of unity in `K`. -/
def torsionFundSet : Set (IdeleNormOne K) :=
  ⋃ c : ClassGroup (𝓞 K), (fun z : IdeleNormOne K ↦ classRep K c * z) '' baseConeSet K

private lemma continuous_toFiniteIdele : Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K) := by
  have h1 : Continuous (fun z : IdeleGroup (𝓞 K) K ↦
      (IdeleGroup.toFiniteIdele (𝓞 K) K z : FiniteAdeleRing (𝓞 K) K)) :=
    (continuous_snd.comp Units.continuous_val).congr fun z ↦
      (IdeleGroup.coe_toFiniteIdele (𝓞 K) K z).symm
  have h2 : Continuous (fun z : IdeleGroup (𝓞 K) K ↦
      (((IdeleGroup.toFiniteIdele (𝓞 K) K z)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) :
        FiniteAdeleRing (𝓞 K) K)) :=
    (continuous_snd.comp Units.continuous_coe_inv).congr fun z ↦ by
      simp [← map_inv]
  exact Units.continuous_iff.mpr ⟨h1, h2⟩

private lemma measurableSet_baseConeSet
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)] :
    MeasurableSet (baseConeSet K) := by
  have hfin : MeasurableSet {z : IdeleNormOne K |
      IdeleGroup.toFiniteIdele (𝓞 K) K z.1 ∈ FiniteAdeleRing.integralUnits (𝓞 K) K} :=
    ((TauCeti.isOpen_integralUnits (𝓞 K) K).preimage
      ((continuous_toFiniteIdele K).comp continuous_subtype_val)).measurableSet
  have hinf : MeasurableSet {z : IdeleNormOne K |
      InfiniteAdeleRing.ringEquiv_mixedSpace K (z.1 : AdeleRing (𝓞 K) K).1 ∈
        NumberField.mixedEmbedding.fundamentalCone K} :=
    (NumberField.mixedEmbedding.measurableSet_fundamentalCone K).preimage
      ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
        (continuous_fst.comp (Units.continuous_val.comp continuous_subtype_val))).measurable
  exact hfin.inter hinf

/-- The torsion fundamental set `torsionFundSet K` is Borel measurable. -/
theorem measurableSet_torsionFundSet
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)] :
    MeasurableSet (torsionFundSet K) := by
  refine MeasurableSet.iUnion fun c ↦ ?_
  have himg : (fun z : IdeleNormOne K ↦ classRep K c * z) '' baseConeSet K =
      (fun z : IdeleNormOne K ↦ (classRep K c)⁻¹ * z) ⁻¹' baseConeSet K := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ by simpa [← hwz] using hw,
      fun hz ↦ ⟨(classRep K c)⁻¹ * z, hz, mul_inv_cancel_left _ _⟩⟩
  rw [himg]
  exact (measurableSet_baseConeSet K).preimage (continuous_const.mul continuous_id).measurable

/-- The base piece `baseConeSet K` is contained in a compact subset of `GL₁(𝔸_K)¹`. -/
private lemma exists_isCompact_superset_baseConeSet :
    ∃ W : Set (IdeleNormOne K), IsCompact W ∧ baseConeSet K ⊆ W := by
  classical
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let F : Set (mixedSpace K) :=
    closure (fundamentalCone.normLeOne K) ∩ {x | mixedEmbedding.norm x = 1}
  have hF : IsCompact F := (fundamentalCone.isBounded_normLeOne K).isCompact_closure.inter_right
    (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)
  have hFunit (x : mixedSpace K) (hx : x ∈ F) : IsUnit x :=
    TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mpr (hx.2 ▸ one_ne_zero)
  let G : Set (mixedSpace K) := Ring.inverse '' F
  have hG : IsCompact G := hF.image_of_continuousOn fun x hx ↦
    (NormedRing.inverse_continuousAt (hFunit x hx).unit).continuousWithinAt
  let O : Set (FiniteAdeleRing (𝓞 K) K) := FiniteAdeleRing.integralAdeles (𝓞 K) K
  have hO : IsCompact O := FiniteAdeleRing.isCompact_integralAdeles
  let C : Set (AdeleRing (𝓞 K) K) := (e.symm '' F) ×ˢ O
  let D : Set (AdeleRing (𝓞 K) K) := (e.symm '' G) ×ˢ O
  have hC : IsCompact C :=
    (hF.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K)).prod hO
  have hD : IsCompact D :=
    (hG.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K)).prod hO
  let W₀ : Set (IdeleGroup (𝓞 K) K) :=
    {z | (z : AdeleRing (𝓞 K) K) ∈ C ∧ ((z⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) ∈ D}
  have hW₀ : IsCompact W₀ :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hC.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hD))
  refine ⟨Subtype.val ⁻¹' W₀,
    (isClosed_ideleNormOne K).isClosedEmbedding_subtypeVal.isCompact_preimage hW₀, ?_⟩
  intro z ⟨hzf, hzc⟩
  have hnorm : mixedEmbedding.norm (e (z.1 : AdeleRing (𝓞 K) K).1) = 1 := by
    rw [mixedEmbedding_norm_eq_ideleNorm (K := K) hzf, z.2, Units.val_one, NNReal.coe_one]
  have hF' : e (z.1 : AdeleRing (𝓞 K) K).1 ∈ F :=
    ⟨subset_closure ⟨hzc, hnorm.le⟩, hnorm⟩
  have hint := FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers.mp hzf
  refine ⟨⟨⟨e (z.1 : AdeleRing (𝓞 K) K).1, hF', e.symm_apply_apply _⟩,
      FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ by simpa using (hint v).1⟩,
    ⟨⟨Ring.inverse (e (z.1 : AdeleRing (𝓞 K) K).1), ⟨_, hF', rfl⟩, ?_⟩,
      FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ by simpa [← map_inv] using (hint v).2⟩⟩
  rw [e.symm_apply_eq]
  exact Ring.inverse_unit (Units.map ((e : InfiniteAdeleRing K →* mixedSpace K).comp
    (MonoidHom.fst _ (FiniteAdeleRing (𝓞 K) K))) z.1)

/-- The torsion fundamental set `torsionFundSet K` is relatively compact in `GL₁(𝔸_K)¹`. -/
theorem exists_isCompact_superset_torsionFundSet :
    ∃ W : Set (IdeleNormOne K), IsCompact W ∧ torsionFundSet K ⊆ W := by
  obtain ⟨W₀, hW₀, hsub⟩ := exists_isCompact_superset_baseConeSet K
  refine ⟨⋃ c : ClassGroup (𝓞 K), (fun z : IdeleNormOne K ↦ classRep K c * z) '' W₀,
    isCompact_iUnion fun c ↦ hW₀.image (continuous_const.mul continuous_id), ?_⟩
  exact Set.iUnion_mono fun c ↦ Set.image_mono hsub

/-- Every element of `GL₁(𝔸_K)¹` has a principal multiple lying in `torsionFundSet K`. -/
private lemma exists_principal_mul_mem_torsionFundSet (y : IdeleNormOne K) :
    ∃ x : Kˣ, principalToNormOne K x * y ∈ torsionFundSet K := by
  set c := FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K y.1)
  have hker : IdeleGroup.toFiniteIdele (𝓞 K) K (y.1 * (classRep K c).1⁻¹) ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K ⊔
        (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range := by
    rw [← FiniteAdeleRing.ker_toClassGroup, MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv,
      toClassGroup_classRep, mul_inv_cancel]
  obtain ⟨f, hf, _, ⟨a, rfl⟩, hfa⟩ := Subgroup.mem_sup.mp hker
  set z : IdeleNormOne K := (classRep K c)⁻¹ * (principalToNormOne K a⁻¹ * y)
  have hzf :
      IdeleGroup.toFiniteIdele (𝓞 K) K z.1 ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
    have hz1 : z.1 = (y.1 * (classRep K c).1⁻¹) * (IdeleGroup.unitEmbedding (𝓞 K) K a)⁻¹ := by
      have : z.1 = (classRep K c).1⁻¹ * ((IdeleGroup.unitEmbedding (𝓞 K) K a)⁻¹ * y.1) := by
        simp [z, map_inv]
      rw [this]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    have hval : IdeleGroup.toFiniteIdele (𝓞 K) K z.1 = f := by
      rw [hz1, map_mul, map_inv, IdeleGroup.toFiniteIdele_unitEmbedding, ← hfa,
        mul_inv_cancel_right]
    rwa [hval]
  have hnorm : mixedEmbedding.norm
      (InfiniteAdeleRing.ringEquiv_mixedSpace K (z.1 : AdeleRing (𝓞 K) K).1) = 1 := by
    rw [mixedEmbedding_norm_eq_ideleNorm (K := K) hzf, z.2, Units.val_one, NNReal.coe_one]
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (hnorm ▸ one_ne_zero)
  refine ⟨Units.map (algebraMap (𝓞 K) K) u * a⁻¹, Set.mem_iUnion.mpr ⟨c, ?_⟩⟩
  refine ⟨principalToNormOne K (Units.map (algebraMap (𝓞 K) K) u) * z, ⟨?_, ?_⟩, ?_⟩
  · rw [Subgroup.coe_mul, coe_principalToNormOne, map_mul, IdeleGroup.toFiniteIdele_unitEmbedding]
    exact mul_mem (FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u) hzf
  · simpa only [Subgroup.coe_mul, coe_principalToNormOne, Units.val_mul,
      ringEquiv_mixedSpace_mul_unitEmbedding] using hu
  · simp only [z, map_mul]
    rw [mul_left_comm (classRep K c), mul_inv_cancel_left, mul_assoc]

/-- Two elements of `torsionFundSet K` in the same `Kˣ`-orbit lie in the same ideal-class piece
and differ by a root of unity in `torsion K`. -/
private lemma principal_mul_mem_torsionFundSet_iff {z : IdeleNormOne K}
    (hz : z ∈ torsionFundSet K) (x : Kˣ) :
    principalToNormOne K x * z ∈ torsionFundSet K ↔
      ∃ ζ : torsion K, Units.map (algebraMap (𝓞 K) K) ζ.1 = x := by
  obtain ⟨c₁, ⟨w₁, hw₁, rfl⟩⟩ := Set.mem_iUnion.mp hz
  constructor
  · intro hxz
    obtain ⟨c₂, ⟨w₂, hw₂, hEq⟩⟩ := Set.mem_iUnion.mp hxz
    dsimp only at hEq
    have hc : c₁ = c₂ := by
      have hclass (c : ClassGroup (𝓞 K)) {w : IdeleNormOne K} (hw : w ∈ baseConeSet K) :
          FiniteAdeleRing.toClassGroup (𝓞 K) K
            (IdeleGroup.toFiniteIdele (𝓞 K) K (classRep K c * w).1) = c := by
        rw [Subgroup.coe_mul, map_mul, map_mul, toClassGroup_classRep]
        have hw0 : FiniteAdeleRing.toClassGroup (𝓞 K) K
            (IdeleGroup.toFiniteIdele (𝓞 K) K w.1) = 1 := by
          rw [← MonoidHom.mem_ker, FiniteAdeleRing.ker_toClassGroup]
          exact Subgroup.mem_sup_left hw.1
        rw [hw0, mul_one]
      have hx0 : FiniteAdeleRing.toClassGroup (𝓞 K) K
          (IdeleGroup.toFiniteIdele (𝓞 K) K (principalToNormOne K x).1) = 1 := by
        rw [← MonoidHom.mem_ker, FiniteAdeleRing.ker_toClassGroup, coe_principalToNormOne,
          IdeleGroup.toFiniteIdele_unitEmbedding]
        exact Subgroup.mem_sup_right ⟨x, rfl⟩
      have hcg := congrArg (fun t : IdeleNormOne K ↦
        FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K t.1)) hEq
      rw [hclass c₂ hw₂, Subgroup.coe_mul, map_mul, map_mul, hx0, one_mul, hclass c₁ hw₁] at hcg
      exact hcg.symm
    subst hc
    have hw_eq : principalToNormOne K x * w₁ = w₂ := by
      apply mul_left_cancel (a := classRep K c₁)
      rw [hEq, mul_left_comm]
    have hxfin : FiniteAdeleRing.unitEmbedding (𝓞 K) K x ∈
        FiniteAdeleRing.integralUnits (𝓞 K) K := by
      have hmul : IdeleGroup.toFiniteIdele (𝓞 K) K (principalToNormOne K x * w₁).1 ∈
          FiniteAdeleRing.integralUnits (𝓞 K) K := hw_eq ▸ hw₂.1
      rw [Subgroup.coe_mul, coe_principalToNormOne, map_mul,
        IdeleGroup.toFiniteIdele_unitEmbedding] at hmul
      simpa using mul_mem hmul (inv_mem hw₁.1)
    obtain ⟨u, rfl⟩ := (mem_integralUnits_iff_exists_ringOfIntegers_unit K).mp hxfin
    have hu_cone : u • InfiniteAdeleRing.ringEquiv_mixedSpace K (w₁.1 : AdeleRing (𝓞 K) K).1 ∈
        NumberField.mixedEmbedding.fundamentalCone K := by
      rw [← ringEquiv_mixedSpace_mul_unitEmbedding]
      have : (IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u) * w₁.1 :
          IdeleGroup (𝓞 K) K) = w₂.1 := by
        simpa [coe_principalToNormOne] using congrArg Subtype.val hw_eq
      rw [← Units.val_mul, this]
      exact hw₂.2
    exact ⟨⟨u, (fundamentalCone.unit_smul_mem_iff_mem_torsion hw₁.2 u).mp hu_cone⟩, rfl⟩
  · rintro ⟨⟨ζ, hζ⟩, rfl⟩
    refine Set.mem_iUnion.mpr ⟨c₁, principalToNormOne K (Units.map (algebraMap (𝓞 K) K) ζ) * w₁,
      ⟨?_, ?_⟩, ?_⟩
    · rw [Subgroup.coe_mul, coe_principalToNormOne, map_mul,
        IdeleGroup.toFiniteIdele_unitEmbedding]
      exact mul_mem (FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits ζ) hw₁.1
    · rw [Subgroup.coe_mul, coe_principalToNormOne, Units.val_mul,
        ringEquiv_mixedSpace_mul_unitEmbedding]
      exact fundamentalCone.torsion_smul_mem_of_mem hw₁.2 hζ
    · dsimp only
      rw [mul_left_comm]

/-- For every `y : IdeleNormOne K`, the set of principal multipliers sending `y` into
`torsionFundSet K` is in bijection with `torsion K`. -/
private def orbitHitsEquivTorsion (y : IdeleNormOne K) :
    {x : Kˣ | principalToNormOne K x * y ∈ torsionFundSet K} ≃ torsion K :=
  let x₀ : Kˣ := (exists_principal_mul_mem_torsionFundSet K y).choose
  let hx₀ : principalToNormOne K x₀ * y ∈ torsionFundSet K :=
    (exists_principal_mul_mem_torsionFundSet K y).choose_spec
  let toK : torsion K → Kˣ := fun ζ ↦ Units.map (algebraMap (𝓞 K) K) ζ.1 * x₀
  have htoK_inj : Function.Injective toK := by
    intro a b hab
    have h1 : Units.map (algebraMap (𝓞 K) K) a.1 = Units.map (algebraMap (𝓞 K) K) b.1 :=
      mul_right_cancel (b := x₀) hab
    have h2 : (algebraMap (𝓞 K) K) (a.1 : 𝓞 K) = (algebraMap (𝓞 K) K) (b.1 : 𝓞 K) :=
      congrArg Units.val h1
    exact Subtype.ext (Units.ext (IsFractionRing.injective (𝓞 K) K h2))
  have hmem (x : Kˣ) :
      principalToNormOne K x * y ∈ torsionFundSet K ↔ ∃ ζ : torsion K, toK ζ = x := by
    have heq : principalToNormOne K x * y =
        principalToNormOne K (x * x₀⁻¹) * (principalToNormOne K x₀ * y) := by
      simp [map_mul, map_inv, mul_assoc]
    rw [heq, principal_mul_mem_torsionFundSet_iff K hx₀]
    exact ⟨fun ⟨ζ, hζ⟩ ↦ ⟨ζ, by simp [toK, hζ]⟩, fun ⟨ζ, hζ⟩ ↦ ⟨ζ, by simp [← hζ, toK]⟩⟩
  (Equiv.ofBijective (fun ζ : torsion K ↦ ⟨toK ζ, (hmem (toK ζ)).mpr ⟨ζ, rfl⟩⟩)
    ⟨fun _ _ h ↦ htoK_inj (congrArg Subtype.val h),
      fun ⟨x, hx⟩ ↦ by obtain ⟨ζ, rfl⟩ := (hmem x).mp hx; exact ⟨ζ, rfl⟩⟩).symm

/-- For every `y : IdeleNormOne K`, the set
`{x : Kˣ | principalToNormOne K x * y ∈ torsionFundSet K}` is finite. -/
theorem finite_orbitHits_torsionFundSet (y : IdeleNormOne K) :
    {x : Kˣ | principalToNormOne K x * y ∈ torsionFundSet K}.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (torsion K) (orbitHitsEquivTorsion K y).symm)

/-- For every `y : IdeleNormOne K`, the cardinality of
`{x : Kˣ | principalToNormOne K x * y ∈ torsionFundSet K}` equals `torsionOrder K`. -/
theorem natCard_orbitHits_torsionFundSet (y : IdeleNormOne K) :
    Nat.card {x : Kˣ | principalToNormOne K x * y ∈ torsionFundSet K} =
      NumberField.Units.torsionOrder K :=
  Nat.card_congr (orbitHitsEquivTorsion K y)

private lemma card_toFinset_orbitHits (y : IdeleNormOne K) :
    (finite_orbitHits_torsionFundSet K y).toFinset.card =
      NumberField.Units.torsionOrder K := by
  have hS := finite_orbitHits_torsionFundSet K y
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← natCard_orbitHits_torsionFundSet K y]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ hS.mem_toFinset)

/-- The `ℝ≥0∞`-valued sum of the indicator of `torsionFundSet K` over any `Kˣ`-orbit equals
`torsionOrder K`. -/
theorem tsum_indicator_torsionFundSet (y : IdeleNormOne K) :
    ∑' x : Kˣ,
        (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞) (principalToNormOne K x * y) =
      (NumberField.Units.torsionOrder K : ℝ≥0∞) := by
  have hS := finite_orbitHits_torsionFundSet K y
  rw [tsum_eq_sum (s := hS.toFinset)]
  · calc
      ∑ x ∈ hS.toFinset,
          (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞) (principalToNormOne K x * y)
        = ∑ _x ∈ hS.toFinset, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun x hx ↦ by
            have hx' : principalToNormOne K x * y ∈ torsionFundSet K := hS.mem_toFinset.mp hx
            exact Set.indicator_of_mem hx' _
      _ = (NumberField.Units.torsionOrder K : ℝ≥0∞) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_toFinset_orbitHits K y]
  · intro x hx
    have hx' : principalToNormOne K x * y ∉ torsionFundSet K :=
      fun h ↦ hx (hS.mem_toFinset.mpr h)
    exact Set.indicator_of_notMem hx' _

/-- The `ℂ`-valued sum of the indicator of `torsionFundSet K` over any `Kˣ`-orbit equals
`torsionOrder K`. -/
theorem tsum_indicator_torsionFundSet_complex (y : IdeleNormOne K) :
    ∑' x : Kˣ,
        (torsionFundSet K).indicator (fun _ ↦ (1 : ℂ)) (principalToNormOne K x * y) =
      (NumberField.Units.torsionOrder K : ℂ) := by
  have hS := finite_orbitHits_torsionFundSet K y
  rw [tsum_eq_sum (s := hS.toFinset)]
  · calc
      ∑ x ∈ hS.toFinset,
          (torsionFundSet K).indicator (fun _ ↦ (1 : ℂ)) (principalToNormOne K x * y)
        = ∑ _x ∈ hS.toFinset, (1 : ℂ) := Finset.sum_congr rfl fun x hx ↦ by
            have hx' : principalToNormOne K x * y ∈ torsionFundSet K := hS.mem_toFinset.mp hx
            exact Set.indicator_of_mem hx' _
      _ = (NumberField.Units.torsionOrder K : ℂ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_toFinset_orbitHits K y]
  · intro x hx
    have hx' : principalToNormOne K x * y ∉ torsionFundSet K :=
      fun h ↦ hx (hS.mem_toFinset.mpr h)
    exact Set.indicator_of_notMem hx' _

/-- A number field `K` is countable, hence so is its unit group `Kˣ`. -/
private lemma countable_units : Countable Kˣ := by
  have : Countable K := Countable.of_moduleFinite (R := ℚ)
  exact Function.Injective.countable (f := Units.val) fun _ _ h ↦ Units.ext h

/-- For any Haar measure `ν` on `GL₁(𝔸_K)¹`, the torsion fundamental set has finite measure. -/
theorem haar_torsionFundSet_lt_top
    [MeasurableSpace (IdeleNormOne K)]
    (ν : Measure (IdeleNormOne K)) [ν.IsHaarMeasure] :
    ν (torsionFundSet K) < ⊤ := by
  obtain ⟨W, hW, hsub⟩ := exists_isCompact_superset_torsionFundSet K
  exact (measure_mono hsub).trans_lt hW.measure_lt_top

/-- For any Haar measure `ν` on `GL₁(𝔸_K)¹`, the torsion fundamental set has positive measure. -/
theorem haar_torsionFundSet_pos
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    (ν : Measure (IdeleNormOne K)) [ν.IsHaarMeasure] :
    0 < ν (torsionFundSet K) := by
  have : Countable Kˣ := countable_units K
  by_contra h
  have hzero : ν (torsionFundSet K) = 0 := le_antisymm (not_lt.mp h) (by positivity)
  have hcov : (Set.univ : Set (IdeleNormOne K)) ⊆
      ⋃ x : Kˣ,
        (fun z : IdeleNormOne K ↦ principalToNormOne K x * z) '' torsionFundSet K := by
    intro y _
    obtain ⟨x, hx⟩ := exists_principal_mul_mem_torsionFundSet K y
    exact Set.mem_iUnion.mpr ⟨x⁻¹, principalToNormOne K x * y, hx, by simp [map_inv]⟩
  have huniv : ν Set.univ = 0 := by
    refine measure_mono_null hcov (measure_iUnion_null fun x ↦ ?_)
    have himg : (fun z : IdeleNormOne K ↦ principalToNormOne K x * z) '' torsionFundSet K =
        (fun z : IdeleNormOne K ↦ (principalToNormOne K x)⁻¹ * z) ⁻¹' torsionFundSet K := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ by simpa [← hwz] using hw,
        fun hz ↦ ⟨(principalToNormOne K x)⁻¹ * z, hz, mul_inv_cancel_left _ _⟩⟩
    rw [himg, measure_preimage_mul]
    exact hzero
  exact (Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty (μ := ν)) huniv

/-! ### Orbit sums and Weil unfolding -/

variable {K}

/-- The sum of a function `F : GL₁(𝔸_K)¹ → α` over the `Kˣ`-orbit representing an element
`h : C_K¹`. -/
def orbitSum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (F : IdeleNormOne K → α) (h : IdeleClassGroup.normOne K) : α :=
  ∑' x : Kˣ, F (principalToNormOne K x * (normOneProj_surjective K h).choose)

/-- Definitional expansion of `orbitSum`. -/
theorem orbitSum_def {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (F : IdeleNormOne K → α) (h : IdeleClassGroup.normOne K) :
    orbitSum F h =
      ∑' x : Kˣ, F (principalToNormOne K x * (normOneProj_surjective K h).choose) := by
  rw [orbitSum]

/-- Evaluating `orbitSum F` at `normOneProj K z` recovers the `Kˣ`-orbit sum based at `z`. -/
theorem orbitSum_normOneProj {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (F : IdeleNormOne K → α) (z : IdeleNormOne K) :
    orbitSum F (normOneProj K z) = ∑' x : Kˣ, F (principalToNormOne K x * z) := by
  rw [orbitSum_def]
  set w := (normOneProj_surjective K (normOneProj K z)).choose
  have hw : normOneProj K w = normOneProj K z :=
    (normOneProj_surjective K (normOneProj K z)).choose_spec
  have hker :
      w * z⁻¹ ∈ (normOneProj K : IdeleNormOne K →* IdeleClassGroup.normOne K).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    change normOneProj K w * (normOneProj K z)⁻¹ = 1
    rw [hw, mul_inv_cancel]
  rw [ker_normOneProj] at hker
  obtain ⟨a, ha⟩ := hker
  have hwz : w = principalToNormOne K a * z := by
    rw [ha, inv_mul_cancel_right]
  rw [hwz]
  let e : Kˣ ≃ Kˣ := Equiv.mulRight a
  calc
    ∑' x : Kˣ, F (principalToNormOne K x * (principalToNormOne K a * z))
      = ∑' x : Kˣ, F (principalToNormOne K (e x) * z) :=
          tsum_congr fun x ↦ by simp [e, map_mul, mul_assoc]
    _ = ∑' x : Kˣ, F (principalToNormOne K x * z) :=
          Equiv.tsum_eq e (fun x : Kˣ ↦ F (principalToNormOne K x * z))

/-- Because `normOneProj K` is a local homeomorphism onto the compact space `C_K¹`, any function
`G : C_K¹ → β` whose composition with `normOneProj K` is measurable is itself measurable. -/
private lemma measurable_of_comp_normOneProj
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    {β : Type*} [MeasurableSpace β]
    {G : IdeleClassGroup.normOne K → β}
    (hG : Measurable (G ∘ normOneProj K)) : Measurable G := by
  have hdisc : IsDiscrete ((principalToNormOne K).range : Set (IdeleNormOne K)) :=
    isDiscrete_iff_discreteTopology.mpr (instDiscreteTopologyRangePrincipalToNormOne K)
  obtain ⟨U₀, hU₀, -, hU₀_disj⟩ := hdisc.exists_nhds_eq_one_of_image_mulLeft_inter_nonempty
  obtain ⟨U, hUU₀, hUopen, h1U⟩ := mem_nhds_iff.mp hU₀
  have hUinj : Set.InjOn (normOneProj K) U := by
    intro a ha b hb hab
    have hker : a * b⁻¹ ∈ (principalToNormOne K).range := by
      rw [← ker_normOneProj, MonoidHom.mem_ker, map_mul, map_inv]
      change normOneProj K a * (normOneProj K b)⁻¹ = 1
      rw [hab, mul_inv_cancel]
    have hne : (((a * b⁻¹) * ·) '' U₀ ∩ U₀).Nonempty :=
      ⟨a, ⟨b, hUU₀ hb, by simp [mul_assoc]⟩, hUU₀ ha⟩
    exact mul_inv_eq_one.mp (hU₀_disj (a * b⁻¹) hker hne)
  have hcov : (Set.univ : Set (IdeleClassGroup.normOne K)) ⊆
      ⋃ z : IdeleNormOne K, (normOneProj K) '' ((z * ·) '' U) := by
    intro h _
    obtain ⟨z, rfl⟩ := normOneProj_surjective K h
    exact Set.mem_iUnion.mpr ⟨z, z, ⟨1, h1U, mul_one z⟩, rfl⟩
  have hopen (z : IdeleNormOne K) : IsOpen ((normOneProj K) '' ((z * ·) '' U)) :=
    (isOpenQuotientMap_normOneProj K).isOpenMap _ ((isOpenMap_mul_left z) U hUopen)
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun z : IdeleNormOne K ↦ (normOneProj K) '' ((z * ·) '' U)) hopen hcov
  intro E hE
  have hdecomp : G ⁻¹' E = ⋃ z ∈ S, (G ⁻¹' E) ∩ ((normOneProj K) '' ((z * ·) '' U)) := by
    ext h
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hh ↦ ?_, fun ⟨_, _, hh, _⟩ ↦ hh⟩
    obtain ⟨z, hzS, hzh⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ h))
    exact ⟨z, hzS, hh, hzh⟩
  rw [hdecomp]
  refine Finset.measurableSet_biUnion S fun z _ ↦ ?_
  let V : Set (IdeleNormOne K) := (z * ·) '' U
  let W : Set (IdeleClassGroup.normOne K) := (normOneProj K) '' V
  have hVopen : IsOpen V := (isOpenMap_mul_left z) U hUopen
  have hWopen : IsOpen W := hopen z
  have hVinj : Set.InjOn (normOneProj K) V := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have hab' : normOneProj K a = normOneProj K b := by
      apply mul_left_cancel (a := normOneProj K z)
      simpa only [← map_mul] using hab
    exact congrArg (z * ·) (hUinj ha hb hab')
  let invF : W → V := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
  have hcont_inv : Continuous invF := by
    rw [continuous_def]
    intro A hA
    rw [isOpen_induced_iff] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    have hopenImg : IsOpen ((normOneProj K) '' (B ∩ V)) :=
      (isOpenQuotientMap_normOneProj K).isOpenMap _ (hB.inter hVopen)
    have hpre :
        invF ⁻¹' (Subtype.val ⁻¹' B) = Subtype.val ⁻¹' ((normOneProj K) '' (B ∩ V)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, invF]
      exact ⟨fun hy ↦ ⟨y.2.choose, ⟨hy, y.2.choose_spec.1⟩, y.2.choose_spec.2⟩,
        fun ⟨x, ⟨hxB, hxV⟩, hxy⟩ ↦
          (hVinj hxV y.2.choose_spec.1 (hxy.trans y.2.choose_spec.2.symm)) ▸ hxB⟩
    rw [hpre]
    exact hopenImg.preimage continuous_subtype_val
  let s : W → IdeleNormOne K := fun y ↦ (invF y).1
  have hs_cont : Continuous s := continuous_subtype_val.comp hcont_inv
  have hproj_s (y : W) : normOneProj K (s y) = y.1 := y.2.choose_spec.2
  have hmeas_sub : MeasurableSet (Subtype.val ⁻¹' (G ⁻¹' E) : Set W) := by
    have hpre : (Subtype.val ⁻¹' (G ⁻¹' E) : Set W) = s ⁻¹' ((G ∘ normOneProj K) ⁻¹' E) := by
      ext y; simp only [Set.mem_preimage, Function.comp_apply, hproj_s]
    rw [hpre]
    exact (hG hE).preimage hs_cont.measurable
  change MeasurableSet (G ⁻¹' E ∩ W)
  rw [Set.inter_comm, ← Subtype.image_preimage_coe W (G ⁻¹' E)]
  exact (MeasurableEmbedding.subtype_coe hWopen.measurableSet).measurableSet_image.mpr hmeas_sub

variable (K) in
/-- For any measurable `F : GL₁(𝔸_K)¹ → ℝ≥0∞`, `orbitSum F` is Borel measurable on `C_K¹`. -/
theorem measurable_orbitSum_ennreal
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    {F : IdeleNormOne K → ℝ≥0∞} (hF : Measurable F) :
    Measurable (orbitSum F) := by
  have : Countable Kˣ := countable_units K
  refine measurable_of_comp_normOneProj ?_
  have hcomp : orbitSum F ∘ normOneProj K =
      fun z ↦ ∑' x : Kˣ, F (principalToNormOne K x * z) :=
    funext fun z ↦ orbitSum_normOneProj F z
  rw [hcomp]
  exact Measurable.tsum fun x ↦ hF.comp (continuous_const.mul continuous_id).measurable

variable (K) in
/-- For any measurable `F : GL₁(𝔸_K)¹ → ℂ`, `orbitSum F` is Borel measurable on `C_K¹`. -/
theorem measurable_orbitSum_complex
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    {F : IdeleNormOne K → ℂ} (hF : Measurable F) :
    Measurable (orbitSum F) := by
  have : Countable Kˣ := countable_units K
  refine measurable_of_comp_normOneProj ?_
  have hcomp : orbitSum F ∘ normOneProj K =
      fun z ↦ ∑' x : Kˣ, F (principalToNormOne K x * z) :=
    funext fun z ↦ orbitSum_normOneProj F z
  rw [hcomp]
  exact Measurable.tsum fun x ↦ hF.comp (continuous_const.mul continuous_id).measurable

variable (K) in
/-- Given a measure `ν` on `GL₁(𝔸_K)¹`, define the folded measure on `C_K¹` as
`w_K⁻¹ • (ν.restrict (torsionFundSet K)).map (normOneProj K)`. -/
def foldedMeasure
    [MeasurableSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)]
    (ν : Measure (IdeleNormOne K)) : Measure (IdeleClassGroup.normOne K) :=
  ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞)⁻¹ •
    (ν.restrict (torsionFundSet K)).map (normOneProj K)

variable (K) in
/-- Definitional expansion of `foldedMeasure`. -/
theorem foldedMeasure_def
    [MeasurableSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)]
    (ν : Measure (IdeleNormOne K)) :
    foldedMeasure K ν =
      ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞)⁻¹ •
        (ν.restrict (torsionFundSet K)).map (normOneProj K) := by
  rw [foldedMeasure]

/-- The `ℝ≥0∞`-valued unfolding identity for any left-invariant measure `ν` on `GL₁(𝔸_K)¹` and its
folded measure on `C_K¹`. -/
private lemma lintegral_foldedMeasure_orbitSum
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (ν : Measure (IdeleNormOne K)) [ν.IsMulLeftInvariant]
    {F : IdeleNormOne K → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h : IdeleClassGroup.normOne K, orbitSum F h ∂(foldedMeasure K ν) =
      ∫⁻ z : IdeleNormOne K, F z ∂ν := by
  have : Countable Kˣ := countable_units K
  have hπ : Measurable (normOneProj K) := (normOneProj K).continuous.measurable
  have hF' : MeasurableSet (torsionFundSet K) := measurableSet_torsionFundSet K
  have hw0 : ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast NumberField.Units.torsionOrder_ne_zero K
  have hwtop : ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [foldedMeasure, lintegral_smul_measure, lintegral_map (measurable_orbitSum_ennreal K hF) hπ]
  simp_rw [orbitSum_normOneProj]
  have htsum1 :
      ∫⁻ z in torsionFundSet K, ∑' x : Kˣ, F (principalToNormOne K x * z) ∂ν =
      ∑' x : Kˣ, ∫⁻ z in torsionFundSet K, F (principalToNormOne K x * z) ∂ν :=
    lintegral_tsum fun x ↦
      (hF.comp (continuous_const.mul continuous_id).measurable).aemeasurable
  rw [htsum1]
  have hshift (x : Kˣ) :
      ∫⁻ z in torsionFundSet K, F (principalToNormOne K x * z) ∂ν =
      ∫⁻ y, (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞)
          ((principalToNormOne K x)⁻¹ * y) * F y ∂ν := by
    rw [← lintegral_indicator hF', ← lintegral_mul_left_eq_self
      (fun z ↦ (torsionFundSet K).indicator (fun z ↦ F (principalToNormOne K x * z)) z)
      (principalToNormOne K x)⁻¹]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : (principalToNormOne K x)⁻¹ * y ∈ torsionFundSet K
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  simp_rw [hshift]
  have htsum2 :
      ∑' x : Kˣ, ∫⁻ y, (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞)
          ((principalToNormOne K x)⁻¹ * y) * F y ∂ν =
      ∫⁻ y, ∑' x : Kˣ, (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞)
          ((principalToNormOne K x)⁻¹ * y) * F y ∂ν :=
    (lintegral_tsum fun x ↦
      (((measurable_const.indicator hF').comp
        (continuous_const.mul continuous_id).measurable).mul hF).aemeasurable).symm
  rw [htsum2]
  have hinner (y : IdeleNormOne K) :
      ∑' x : Kˣ, (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞)
          ((principalToNormOne K x)⁻¹ * y) * F y =
        ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) * F y := by
    rw [ENNReal.tsum_mul_right]
    have hinv : ∑' x : Kˣ, (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞)
          ((principalToNormOne K x)⁻¹ * y) =
        ∑' x : Kˣ, (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞)
          (principalToNormOne K x * y) := by
      refine (Equiv.tsum_eq (Equiv.inv Kˣ) _).symm.trans (tsum_congr fun x ↦ ?_)
      simp [map_inv]
    rw [hinv, tsum_indicator_torsionFundSet]
    rfl
  simp_rw [hinner]
  rw [lintegral_const_mul _ hF, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hw0 hwtop,
    one_mul]

/-- The folded measure of a left-invariant measure on `GL₁(𝔸_K)¹` is left-invariant on `C_K¹`. -/
private lemma isMulLeftInvariant_foldedMeasure
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (ν : Measure (IdeleNormOne K)) [ν.IsMulLeftInvariant] :
    (foldedMeasure K ν).IsMulLeftInvariant where
  map_mul_left_eq_self h₀ := by
    obtain ⟨z₀, rfl⟩ := normOneProj_surjective K h₀
    ext s hs
    have hπ : Measurable (normOneProj K) := (normOneProj K).continuous.measurable
    have hF' : MeasurableSet (torsionFundSet K) := measurableSet_torsionFundSet K
    have hw0 : ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast NumberField.Units.torsionOrder_ne_zero K
    have hwtop : ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    rw [Measure.map_apply (measurable_const_mul (normOneProj K z₀)) hs]
    let g : IdeleClassGroup.normOne K → ℝ≥0∞ := s.indicator 1
    have hg : Measurable g := measurable_const.indicator hs
    have hLHS : foldedMeasure K ν ((normOneProj K z₀ * ·) ⁻¹' s) =
        ∫⁻ h, g (normOneProj K z₀ * h) ∂(foldedMeasure K ν) := by
      rw [← lintegral_indicator_one ((measurable_const_mul (normOneProj K z₀)) hs)]
      refine lintegral_congr fun h ↦ ?_
      by_cases hh : normOneProj K z₀ * h ∈ s
      · dsimp only [g]
        rw [Set.indicator_of_mem (Set.mem_preimage.mpr hh), Set.indicator_of_mem hh]
        rfl
      · dsimp only [g]
        rw [Set.indicator_of_notMem (show h ∉ (normOneProj K z₀ * ·) ⁻¹' s from hh),
          Set.indicator_of_notMem hh]
    have hRHS : foldedMeasure K ν s = ∫⁻ h, g h ∂(foldedMeasure K ν) := by
      rw [lintegral_indicator_one hs]
    rw [hLHS, hRHS]
    let F : IdeleNormOne K → ℝ≥0∞ := fun y ↦
      (torsionFundSet K).indicator 1 y * g (normOneProj K (z₀ * y))
    have hF_meas : Measurable F :=
      (measurable_const.indicator hF').mul (hg.comp (hπ.comp (measurable_const_mul z₀)))
    have horbit (h : IdeleClassGroup.normOne K) :
        orbitSum F h =
          ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) * g (normOneProj K z₀ * h) := by
      obtain ⟨z, rfl⟩ := normOneProj_surjective K h
      rw [orbitSum_normOneProj]
      have hterm (x : Kˣ) :
          F (principalToNormOne K x * z) =
            (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞)
                (principalToNormOne K x * z) *
              g (normOneProj K z₀ * normOneProj K z) := by
        simp only [F]
        congr 2
        have hpx : normOneProj K (principalToNormOne K x) = 1 := by
          change (normOneProj K : IdeleNormOne K →* IdeleClassGroup.normOne K)
            (principalToNormOne K x) = 1
          rw [← MonoidHom.mem_ker, ker_normOneProj]
          exact ⟨x, rfl⟩
        rw [map_mul, map_mul, hpx, one_mul]
      simp_rw [hterm, ENNReal.tsum_mul_right, tsum_indicator_torsionFundSet]
      rfl
    have h1 :
        ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ h, g (normOneProj K z₀ * h) ∂(foldedMeasure K ν) =
          ∫⁻ y, F y ∂ν := by
      have hg_shift : Measurable (fun h ↦ g (normOneProj K z₀ * h)) :=
        hg.comp (measurable_const_mul (normOneProj K z₀))
      rw [← lintegral_const_mul _ hg_shift]
      simpa only [horbit] using lintegral_foldedMeasure_orbitSum ν hF_meas
    have h2 :
        ∫⁻ y, F y ∂ν =
          ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ h, g h ∂(foldedMeasure K ν) := by
      have hshift : ∫⁻ y, F y ∂ν =
          ∫⁻ y, (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞) (z₀⁻¹ * y) *
            g (normOneProj K y) ∂ν := by
        rw [← lintegral_mul_left_eq_self F z₀⁻¹]
        refine lintegral_congr fun y ↦ ?_
        simp [F]
      rw [hshift]
      let F₂ : IdeleNormOne K → ℝ≥0∞ := fun y ↦
        (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞) (z₀⁻¹ * y) *
          g (normOneProj K y)
      have hF₂_meas : Measurable F₂ :=
        ((measurable_const.indicator hF').comp (measurable_const_mul z₀⁻¹)).mul (hg.comp hπ)
      rw [← lintegral_foldedMeasure_orbitSum ν hF₂_meas, ← lintegral_const_mul _ hg]
      refine lintegral_congr fun h ↦ ?_
      obtain ⟨z, rfl⟩ := normOneProj_surjective K h
      rw [orbitSum_normOneProj]
      have hterm (x : Kˣ) :
          F₂ (principalToNormOne K x * z) =
            (torsionFundSet K).indicator (1 : IdeleNormOne K → ℝ≥0∞)
                (principalToNormOne K x * (z₀⁻¹ * z)) *
              g (normOneProj K z) := by
        simp only [F₂]
        have hpx : normOneProj K (principalToNormOne K x) = 1 := by
          change (normOneProj K : IdeleNormOne K →* IdeleClassGroup.normOne K)
            (principalToNormOne K x) = 1
          rw [← MonoidHom.mem_ker, ker_normOneProj]
          exact ⟨x, rfl⟩
        rw [mul_left_comm z₀⁻¹, map_mul, hpx, one_mul]
      simp_rw [hterm, ENNReal.tsum_mul_right, tsum_indicator_torsionFundSet]
      rfl
    exact (ENNReal.mul_right_inj hw0 hwtop).mp (h1.trans h2)

variable (K) in
/-- The reference Haar measure `Measure.haar` on `GL₁(𝔸_K)¹`. -/
private abbrev refHaar
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)] :
    Measure (IdeleNormOne K) :=
  Measure.haar

private lemma foldedMeasure_univ
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (ν : Measure (IdeleNormOne K)) :
    foldedMeasure K ν Set.univ =
      ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞)⁻¹ * ν (torsionFundSet K) := by
  have hπ : Measurable (normOneProj K) := (normOneProj K).continuous.measurable
  rw [foldedMeasure, _root_.smul_apply, smul_eq_mul, Measure.map_apply hπ MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

variable (K) in
/-- The positive finite scaling constant matching `foldedMeasure (refHaar K)` to `μ₁`. -/
private def weilScaleFactor
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) : ℝ≥0 :=
  (μ₁ Set.univ / foldedMeasure K (refHaar K) Set.univ).toNNReal

private lemma foldedMeasure_refHaar_univ_ne_zero
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] :
    foldedMeasure K (refHaar K) Set.univ ≠ 0 := by
  rw [foldedMeasure_univ]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
    (haar_torsionFundSet_pos K (refHaar K)).ne'

private lemma foldedMeasure_refHaar_univ_ne_top
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] :
    foldedMeasure K (refHaar K) Set.univ ≠ ⊤ := by
  rw [foldedMeasure_univ]
  refine ENNReal.mul_ne_top ?_ (haar_torsionFundSet_lt_top K (refHaar K)).ne
  rw [ENNReal.inv_ne_top]
  exact_mod_cast NumberField.Units.torsionOrder_ne_zero K

private lemma weilScaleFactor_ne_zero
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure] :
    weilScaleFactor K μ₁ ≠ 0 := by
  have hμ0 : μ₁ Set.univ ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty (μ := μ₁)
  have hμtop : μ₁ Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hdiv0 : μ₁ Set.univ / foldedMeasure K (refHaar K) Set.univ ≠ 0 := by
    rw [ENNReal.div_eq_inv_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (foldedMeasure_refHaar_univ_ne_top (K := K))) hμ0
  have hdivtop : μ₁ Set.univ / foldedMeasure K (refHaar K) Set.univ ≠ ⊤ :=
    ENNReal.div_ne_top hμtop (foldedMeasure_refHaar_univ_ne_zero (K := K))
  exact (ENNReal.toNNReal_ne_zero).mpr ⟨hdiv0, hdivtop⟩

variable (K) in
/-- The unique Haar measure on `GL₁(𝔸_K)¹` compatible with a given Haar measure `μ₁` on `C_K¹`
under the Weil quotient-integral unfolding formula. -/
def weilHaarMeasure
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) : Measure (IdeleNormOne K) :=
  (weilScaleFactor K μ₁ : ℝ≥0∞) • refHaar K

variable (K) in
/-- `weilHaarMeasure K μ₁` is a Haar measure on `GL₁(𝔸_K)¹`. -/
instance instIsHaarMeasureWeilHaarMeasure
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure] :
    (weilHaarMeasure K μ₁).IsHaarMeasure := by
  have hc0 : (weilScaleFactor K μ₁ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast weilScaleFactor_ne_zero μ₁
  exact Measure.IsHaarMeasure.smul (refHaar K) hc0 ENNReal.coe_ne_top

variable (K) in
/-- The folded measure of `weilHaarMeasure K μ₁` coincides with `μ₁`. -/
theorem foldedMeasure_weilHaarMeasure
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure] :
    foldedMeasure K (weilHaarMeasure K μ₁) = μ₁ := by
  have : (foldedMeasure K (weilHaarMeasure K μ₁)).IsMulLeftInvariant :=
    isMulLeftInvariant_foldedMeasure (weilHaarMeasure K μ₁)
  have : IsFiniteMeasure μ₁ := ⟨isCompact_univ.measure_lt_top⟩
  refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ μ₁ ?_
  have hμtop : μ₁ Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hdivtop : μ₁ Set.univ / foldedMeasure K (refHaar K) Set.univ ≠ ⊤ :=
    ENNReal.div_ne_top hμtop (foldedMeasure_refHaar_univ_ne_zero (K := K))
  have hcoe : (weilScaleFactor K μ₁ : ℝ≥0∞) =
      μ₁ Set.univ / foldedMeasure K (refHaar K) Set.univ :=
    ENNReal.coe_toNNReal hdivtop
  rw [foldedMeasure_univ, weilHaarMeasure, _root_.smul_apply, smul_eq_mul, mul_left_comm,
    ← foldedMeasure_univ, hcoe, ENNReal.div_mul_cancel
      (foldedMeasure_refHaar_univ_ne_zero (K := K))
      (foldedMeasure_refHaar_univ_ne_top (K := K))]

variable (K) in
/-- **Volume of the torsion fundamental set**:
`weilHaarMeasure K μ₁ (torsionFundSet K) = w_K · μ₁(C_K¹)`. -/
theorem weilHaarMeasure_torsionFundSet
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure] :
    weilHaarMeasure K μ₁ (torsionFundSet K) =
      (NumberField.Units.torsionOrder K : ℝ≥0∞) * μ₁ Set.univ := by
  have h := congrArg (fun m : Measure (IdeleClassGroup.normOne K) ↦ m Set.univ)
    (foldedMeasure_weilHaarMeasure K μ₁)
  rw [foldedMeasure_univ] at h
  have hw0 : ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast NumberField.Units.torsionOrder_ne_zero K
  have hwtop : ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  calc
    weilHaarMeasure K μ₁ (torsionFundSet K)
      = ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) *
          (((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞)⁻¹ *
            weilHaarMeasure K μ₁ (torsionFundSet K)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hw0 hwtop, one_mul]
    _ = ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) * μ₁ Set.univ := by rw [h]
    _ = (NumberField.Units.torsionOrder K : ℝ≥0∞) * μ₁ Set.univ := rfl

variable (K) in
private lemma secondCountableTopology_ideleNormOne :
    SecondCountableTopology (IdeleNormOne K) := by
  have : SecondCountableTopology (InfiniteAdeleRing K) :=
    (InfiniteAdeleRing.homeomorphMixedSpace K).secondCountableTopology
  have : Countable (𝓞 K) := Countable.of_moduleFinite (R := ℤ)
  have hfg (v : HeightOneSpectrum (𝓞 K)) :
      ∃ S : Finset (𝓞 K), Ideal.span (S : Set (𝓞 K)) = v.asIdeal :=
    IsNoetherian.noetherian v.asIdeal
  choose S hS using hfg
  have : Countable (HeightOneSpectrum (𝓞 K)) :=
    Function.Injective.countable (f := S) fun v w hvw ↦ HeightOneSpectrum.ext <| by
      rw [← hS v, ← hS w, hvw]
  have : ∀ v : HeightOneSpectrum (𝓞 K), SecondCountableTopology (v.adicCompletion K) := fun _ ↦
    TauCeti.instSecondCountableTopologyOfIsNonarchimedeanLocalField
  have : ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      SecondCountableTopology
        (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (T : Set _) : Set (FiniteAdeleRing (𝓞 K) K)) :=
    fun T ↦ (FiniteAdeleRing.isEmbedding_coe_sIntegralAdeles
      (R := 𝓞 K) (K := K) T.finite_toSet).secondCountableTopology
  have : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) :=
    TopologicalSpace.secondCountableTopology_of_countable_cover
      (U := fun T : Finset (HeightOneSpectrum (𝓞 K)) ↦
        (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (T : Set _) : Set (FiniteAdeleRing (𝓞 K) K)))
      (fun T ↦ FiniteAdeleRing.isOpen_sIntegralAdeles (𝓞 K) K (T : Set _))
      (Set.eq_univ_of_forall fun a ↦
        let ⟨T, hT⟩ := FiniteAdeleRing.exists_finset_mem_sIntegralAdeles a
        Set.mem_iUnion.mpr ⟨T, hT⟩)
  have : SecondCountableTopology (AdeleRing (𝓞 K) K) :=
    inferInstanceAs <| SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)
  have : SecondCountableTopology (AdeleRing (𝓞 K) K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (IdeleGroup (𝓞 K) K) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

variable (K) in
/-- **Uniqueness of `weilHaarMeasure`**: any Haar measure `ν` on `GL₁(𝔸_K)¹` whose folded measure
on `C_K¹` equals `μ₁` coincides with `weilHaarMeasure K μ₁`. -/
theorem eq_weilHaarMeasure_of_foldedMeasure_eq
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    {μ₁ : Measure (IdeleClassGroup.normOne K)} [μ₁.IsHaarMeasure]
    (ν : Measure (IdeleNormOne K)) [ν.IsHaarMeasure]
    (h : foldedMeasure K ν = μ₁) :
    ν = weilHaarMeasure K μ₁ := by
  have : SecondCountableTopology (IdeleNormOne K) := secondCountableTopology_ideleNormOne K
  set c := Measure.haarScalarFactor ν (weilHaarMeasure K μ₁)
  have hsmul : ν = (c : ℝ≥0∞) • weilHaarMeasure K μ₁ :=
    Measure.isMulLeftInvariant_eq_smul ν (weilHaarMeasure K μ₁)
  have huniv : foldedMeasure K ν Set.univ =
      foldedMeasure K (weilHaarMeasure K μ₁) Set.univ := by
    rw [h, foldedMeasure_weilHaarMeasure K]
  rw [foldedMeasure_univ, foldedMeasure_univ, hsmul, _root_.smul_apply, smul_eq_mul,
    mul_left_comm] at huniv
  have hw0 : ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top
  have hwtop : ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact_mod_cast NumberField.Units.torsionOrder_ne_zero K
  have hvol0 : weilHaarMeasure K μ₁ (torsionFundSet K) ≠ 0 :=
    (haar_torsionFundSet_pos K (weilHaarMeasure K μ₁)).ne'
  have hvoltop : weilHaarMeasure K μ₁ (torsionFundSet K) ≠ ⊤ :=
    (haar_torsionFundSet_lt_top K (weilHaarMeasure K μ₁)).ne
  have hc1 : (c : ℝ≥0∞) * (((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞)⁻¹ *
      weilHaarMeasure K μ₁ (torsionFundSet K)) =
      1 * (((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞)⁻¹ *
        weilHaarMeasure K μ₁ (torsionFundSet K)) := by
    rw [one_mul]
    exact huniv
  have hc_eq : (c : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj (mul_ne_zero hw0 hvol0) (ENNReal.mul_ne_top hwtop hvoltop)).mp hc1
  rw [hsmul, hc_eq, one_smul]

variable (K) in
/-- **Existence and uniqueness of the compatible Haar measure**: for any Haar measure `μ₁` on
`C_K¹`, there exists a unique measure `ν` on `GL₁(𝔸_K)¹` which is a Haar measure and satisfies
`foldedMeasure K ν = μ₁`. -/
theorem existsUnique_haar_foldedMeasure_eq
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure] :
    ∃! ν : Measure (IdeleNormOne K), ν.IsHaarMeasure ∧ foldedMeasure K ν = μ₁ := by
  refine ⟨weilHaarMeasure K μ₁, ⟨inferInstance, foldedMeasure_weilHaarMeasure K μ₁⟩, ?_⟩
  rintro ν ⟨hHaar, hfold⟩
  exact eq_weilHaarMeasure_of_foldedMeasure_eq K ν hfold

variable (K) in
/-- **Weil unfolding formula (`ℝ≥0∞` version)**: for every measurable `F : GL₁(𝔸_K)¹ → ℝ≥0∞`,
`∫⁻ z, F z ∂(weilHaarMeasure K μ₁) = ∫⁻ h, orbitSum F h ∂μ₁`. -/
theorem lintegral_weilUnfolding
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    {F : IdeleNormOne K → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : IdeleNormOne K, F z ∂(weilHaarMeasure K μ₁) =
      ∫⁻ h : IdeleClassGroup.normOne K, orbitSum F h ∂μ₁ := by
  conv_rhs => rw [← foldedMeasure_weilHaarMeasure K μ₁]
  exact (lintegral_foldedMeasure_orbitSum (weilHaarMeasure K μ₁) hF).symm

variable (K) in
/-- **Weil unfolding formula (`ℝ≥0∞` version, with an explicit quotient function `G`)**:
if `G : C_K¹ → ℝ≥0∞` satisfies `G (normOneProj K z) = ∑' x : Kˣ, F (principalToNormOne K x * z)`
for all `z`, then `∫⁻ z, F z ∂(weilHaarMeasure K μ₁) = ∫⁻ h, G h ∂μ₁`. -/
theorem lintegral_weilUnfolding_of_eq
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    {F : IdeleNormOne K → ℝ≥0∞} (hF : Measurable F)
    {G : IdeleClassGroup.normOne K → ℝ≥0∞}
    (hG : ∀ z : IdeleNormOne K, G (normOneProj K z) = ∑' x : Kˣ, F (principalToNormOne K x * z)) :
    ∫⁻ z : IdeleNormOne K, F z ∂(weilHaarMeasure K μ₁) =
      ∫⁻ h : IdeleClassGroup.normOne K, G h ∂μ₁ := by
  rw [lintegral_weilUnfolding K μ₁ hF]
  refine lintegral_congr fun h ↦ ?_
  obtain ⟨z, rfl⟩ := normOneProj_surjective K h
  rw [orbitSum_normOneProj, hG]

/-! ### Bochner (`ℂ`-valued) Weil unfolding -/

variable (K) in
/-- A measurable `F : GL₁(𝔸_K)¹ → ℂ` is integrable with respect to `weilHaarMeasure K μ₁` whenever
the `ℝ≥0∞`-integral of `orbitSum (‖F ·‖ₑ)` over `C_K¹` is finite. -/
theorem integrable_of_lintegral_orbitSum_enorm_lt_top
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    {F : IdeleNormOne K → ℂ} (hF : Measurable F)
    (hfin : ∫⁻ h : IdeleClassGroup.normOne K, orbitSum (fun z ↦ ‖F z‖ₑ) h ∂μ₁ < ⊤) :
    Integrable F (weilHaarMeasure K μ₁) := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_weilUnfolding K μ₁ hF.eNorm]
  exact hfin

variable (K) in
/-- **Integrability of the orbit sum**: if `F : GL₁(𝔸_K)¹ → ℂ` is measurable and integrable for
`weilHaarMeasure K μ₁`, then `orbitSum F` is integrable for `μ₁`. -/
theorem integrable_orbitSum
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    {F : IdeleNormOne K → ℂ} (hF : Measurable F)
    (hInt : Integrable F (weilHaarMeasure K μ₁)) :
    Integrable (orbitSum F) μ₁ := by
  refine ⟨(measurable_orbitSum_complex K hF).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ h : IdeleClassGroup.normOne K, ‖orbitSum F h‖ₑ ∂μ₁ ≤
      ∫⁻ h : IdeleClassGroup.normOne K, orbitSum (fun z ↦ ‖F z‖ₑ) h ∂μ₁ :=
    lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
  refine hle.trans_lt ?_
  rw [← lintegral_weilUnfolding K μ₁ hF.eNorm]
  exact hInt.2

variable (K) in
/-- **Weil unfolding formula (Bochner `ℂ` version)**: for every measurable `F : GL₁(𝔸_K)¹ → ℂ`
integrable with respect to `weilHaarMeasure K μ₁`,
`∫ z, F z ∂(weilHaarMeasure K μ₁) = ∫ h, orbitSum F h ∂μ₁`. -/
theorem integral_weilUnfolding
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    {F : IdeleNormOne K → ℂ} (hF : Measurable F)
    (hInt : Integrable F (weilHaarMeasure K μ₁)) :
    ∫ z : IdeleNormOne K, F z ∂(weilHaarMeasure K μ₁) =
      ∫ h : IdeleClassGroup.normOne K, orbitSum F h ∂μ₁ := by
  have : Countable Kˣ := countable_units K
  set ν := weilHaarMeasure K μ₁
  have hπ : Measurable (normOneProj K) := (normOneProj K).continuous.measurable
  have hF' : MeasurableSet (torsionFundSet K) := measurableSet_torsionFundSet K
  have hw0 : (NumberField.Units.torsionOrder K : ℝ) ≠ 0 := by
    exact_mod_cast NumberField.Units.torsionOrder_ne_zero K
  have hw0_enn : ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast NumberField.Units.torsionOrder_ne_zero K
  have hwtop_enn : ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  -- Step 1: rewrite `∫ h, orbitSum F h ∂μ₁` as `w_K⁻¹ • ∫ z in 𝓕', ∑' x, F(x * z) ∂ν`.
  have hstep1 : ∫ h : IdeleClassGroup.normOne K, orbitSum F h ∂μ₁ =
      ((NumberField.Units.torsionOrder K : ℝ)⁻¹) •
        ∫ z in torsionFundSet K, ∑' x : Kˣ, F (principalToNormOne K x * z) ∂ν := by
    conv_lhs => rw [← foldedMeasure_weilHaarMeasure K μ₁]
    rw [foldedMeasure, integral_smul_measure]
    have hsmul : (((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞)⁻¹).toReal =
        (NumberField.Units.torsionOrder K : ℝ)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.coe_toReal, NNReal.coe_natCast]
    rw [hsmul, integral_map hπ.aemeasurable
      (measurable_orbitSum_complex K hF).aestronglyMeasurable]
    congr 1
    exact setIntegral_congr_fun hF' fun z _ ↦ orbitSum_normOneProj F z
  -- Step 2: compute the `L¹` bound for exchanging `∫` and `∑'`.
  have hL1_bound :
      ∑' x : Kˣ, ∫⁻ z in torsionFundSet K, ‖F (principalToNormOne K x * z)‖ₑ ∂ν =
        ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) * ∫⁻ z, ‖F z‖ₑ ∂ν := by
    have h1 := lintegral_foldedMeasure_orbitSum ν hF.eNorm
    rw [foldedMeasure, lintegral_smul_measure,
      lintegral_map (measurable_orbitSum_ennreal K hF.eNorm) hπ] at h1
    simp_rw [orbitSum_normOneProj] at h1
    have htsum :
        ∫⁻ z in torsionFundSet K, ∑' x : Kˣ, ‖F (principalToNormOne K x * z)‖ₑ ∂ν =
          ∑' x : Kˣ, ∫⁻ z in torsionFundSet K, ‖F (principalToNormOne K x * z)‖ₑ ∂ν :=
      lintegral_tsum fun x ↦
        (hF.eNorm.comp (continuous_const.mul continuous_id).measurable).aemeasurable
    rw [htsum, smul_eq_mul] at h1
    calc
      ∑' x : Kˣ, ∫⁻ z in torsionFundSet K, ‖F (principalToNormOne K x * z)‖ₑ ∂ν
        = ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) *
            (((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞)⁻¹ *
              ∑' x : Kˣ, ∫⁻ z in torsionFundSet K, ‖F (principalToNormOne K x * z)‖ₑ ∂ν) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hw0_enn hwtop_enn, one_mul]
      _ = ((NumberField.Units.torsionOrder K : ℝ≥0) : ℝ≥0∞) * ∫⁻ z, ‖F z‖ₑ ∂ν := by rw [h1]
  have hL1_ne_top :
      ∑' x : Kˣ, ∫⁻ z in torsionFundSet K, ‖F (principalToNormOne K x * z)‖ₑ ∂ν ≠ ⊤ := by
    rw [hL1_bound]
    exact ENNReal.mul_ne_top hwtop_enn hInt.2.ne
  -- Step 3: exchange `∫` and `∑'` on `torsionFundSet K`.
  have hstep2 :
      ∫ z in torsionFundSet K, ∑' x : Kˣ, F (principalToNormOne K x * z) ∂ν =
        ∑' x : Kˣ, ∫ z in torsionFundSet K, F (principalToNormOne K x * z) ∂ν :=
    integral_tsum
      (fun x ↦ (hF.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable)
      hL1_ne_top
  -- Step 4: translate each term by `(principalToNormOne K x)⁻¹` using left-invariance of `ν`.
  have hshift (x : Kˣ) :
      ∫ z in torsionFundSet K, F (principalToNormOne K x * z) ∂ν =
        ∫ y, (torsionFundSet K).indicator (fun _ ↦ (1 : ℂ))
          ((principalToNormOne K x)⁻¹ * y) * F y ∂ν := by
    rw [← integral_indicator hF', ← integral_mul_left_eq_self
      (fun z ↦ (torsionFundSet K).indicator (fun z ↦ F (principalToNormOne K x * z)) z)
      (principalToNormOne K x)⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : (principalToNormOne K x)⁻¹ * y ∈ torsionFundSet K
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  -- Step 5: exchange `∑'` and `∫` back on `GL₁(𝔸_K)¹`.
  have hL1_shift_ne_top :
      ∑' x : Kˣ, ∫⁻ y,
          ‖(torsionFundSet K).indicator (fun _ ↦ (1 : ℂ))
            ((principalToNormOne K x)⁻¹ * y) * F y‖ₑ ∂ν ≠ ⊤ := by
    have hEq (x : Kˣ) :
        ∫⁻ y, ‖(torsionFundSet K).indicator (fun _ ↦ (1 : ℂ))
            ((principalToNormOne K x)⁻¹ * y) * F y‖ₑ ∂ν =
          ∫⁻ z in torsionFundSet K, ‖F (principalToNormOne K x * z)‖ₑ ∂ν := by
      rw [← lintegral_indicator hF', ← lintegral_mul_left_eq_self
        (fun z ↦ (torsionFundSet K).indicator (fun z ↦ ‖F (principalToNormOne K x * z)‖ₑ) z)
        (principalToNormOne K x)⁻¹]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : (principalToNormOne K x)⁻¹ * y ∈ torsionFundSet K
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    simp_rw [hEq]
    exact hL1_ne_top
  have hstep3 :
      ∑' x : Kˣ, ∫ y, (torsionFundSet K).indicator (fun _ ↦ (1 : ℂ))
          ((principalToNormOne K x)⁻¹ * y) * F y ∂ν =
        ∫ y, ∑' x : Kˣ, (torsionFundSet K).indicator (fun _ ↦ (1 : ℂ))
          ((principalToNormOne K x)⁻¹ * y) * F y ∂ν :=
    (integral_tsum
      (fun x ↦ (((measurable_const.indicator hF').comp
        (continuous_const.mul continuous_id).measurable).mul hF).aestronglyMeasurable)
      hL1_shift_ne_top).symm
  -- Step 6: evaluate the inner `tsum` via `tsum_indicator_torsionFundSet_complex`.
  have hinner (y : IdeleNormOne K) :
      ∑' x : Kˣ, (torsionFundSet K).indicator (fun _ ↦ (1 : ℂ))
          ((principalToNormOne K x)⁻¹ * y) * F y =
        (NumberField.Units.torsionOrder K : ℝ) • F y := by
    rw [tsum_mul_right]
    have hinv :
        ∑' x : Kˣ, (torsionFundSet K).indicator (fun _ ↦ (1 : ℂ))
            ((principalToNormOne K x)⁻¹ * y) =
          ∑' x : Kˣ, (torsionFundSet K).indicator (fun _ ↦ (1 : ℂ))
            (principalToNormOne K x * y) := by
      refine (Equiv.tsum_eq (Equiv.inv Kˣ) _).symm.trans (tsum_congr fun x ↦ ?_)
      simp [map_inv]
    rw [hinv, tsum_indicator_torsionFundSet_complex, Complex.real_smul, Complex.ofReal_natCast]
  rw [hstep1, hstep2]
  simp_rw [hshift]
  rw [hstep3]
  simp_rw [hinner]
  rw [integral_smul, inv_smul_smul₀ hw0]

variable (K) in
/-- **Weil unfolding formula (Bochner `ℂ` version, with an explicit quotient function `G`)**:
if `G : C_K¹ → ℂ` satisfies `G (normOneProj K z) = ∑' x : Kˣ, F (principalToNormOne K x * z)`
for all `z`, then `G` is `μ₁`-integrable and
`∫ z, F z ∂(weilHaarMeasure K μ₁) = ∫ h, G h ∂μ₁`. -/
theorem integral_weilUnfolding_of_eq
    [MeasurableSpace (IdeleNormOne K)] [BorelSpace (IdeleNormOne K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    {F : IdeleNormOne K → ℂ} (hF : Measurable F)
    (hInt : Integrable F (weilHaarMeasure K μ₁))
    {G : IdeleClassGroup.normOne K → ℂ}
    (hG : ∀ z : IdeleNormOne K, G (normOneProj K z) = ∑' x : Kˣ, F (principalToNormOne K x * z)) :
    Integrable G μ₁ ∧
      ∫ z : IdeleNormOne K, F z ∂(weilHaarMeasure K μ₁) =
        ∫ h : IdeleClassGroup.normOne K, G h ∂μ₁ := by
  have hEq : G = orbitSum F := by
    funext h
    obtain ⟨z, rfl⟩ := normOneProj_surjective K h
    rw [orbitSum_normOneProj, hG]
  rw [hEq]
  exact ⟨integrable_orbitSum K μ₁ hF hInt, integral_weilUnfolding K μ₁ hF hInt⟩

end NumberField.AdelicTheta.Global
