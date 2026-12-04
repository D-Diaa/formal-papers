/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.LocalRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# The `S`-local idele class group, Haar measures, and unitary characters

For a number field `K` and a finite set `S` of finite places of `K`, the `S`-units `𝒪_{K, S}ˣ`
embed diagonally as a discrete closed subgroup of `𝔸_{K, S}ˣ` (`sUnitSubgroup`) and of
`(𝔸_{K, S}ˣ)¹` (`sUnitNormOneSubgroup`). The quotients are the `S`-local idele class group
`J_{K, S} = 𝔸_{K, S}ˣ / 𝒪_{K, S}ˣ` (`SLocalIdeleClassGroup`) and its compact, Hausdorff,
second-countable norm-one subgroup `J_{K, S}¹ = (𝔸_{K, S}ˣ)¹ / 𝒪_{K, S}ˣ`
(`SLocalNormOneClassGroup`), equipped with normalized Haar probability measure `μ_{K, S, 1}`
(`sLocalNormOneHaar`).

Descending the `S`-local idele norm and its canonical real section produces a topological group
splitting `J_{K, S} ≃ₜ* J_{K, S}¹ × ℝ>0` (`sLocalClassNormOneProdEquiv`). Pushing forward Lebesgue
measure on `ℝ` via `exp : ℝ ≃ₜ ℝ>0` defines the multiplicative Haar measure `dt / t`
(`posRealHaar`), and pushing forward `μ_{K, S, 1} × (dt / t)` along the splitting defines the
multiplicative Haar measure `μ_{K, S}` (`sLocalClassMeasure`), together with exact Fubini
disintegration and integrability formulas on `J_{K, S}` and on `{|g| ≥ T}` and `{|g| < T}`.
Every continuous complex character of a compact group—and in particular of `J_{K, S}¹`—is unitary.

## Main definitions

* `NumberField.AdelicTheta.Sec243.sUnitSubgroup`,
  `NumberField.AdelicTheta.Sec243.sUnitNormOneSubgroup`
* `NumberField.AdelicTheta.Sec243.SLocalIdeleClassGroup`,
  `NumberField.AdelicTheta.Sec243.SLocalNormOneClassGroup`
* `NumberField.AdelicTheta.Sec243.sLocalIdeleClassNorm`,
  `NumberField.AdelicTheta.Sec243.sLocalClassNormSection`,
  `NumberField.AdelicTheta.Sec243.sLocalNormOneInclusion`,
  `NumberField.AdelicTheta.Sec243.sLocalClassNormOneProdEquiv`
* `NumberField.AdelicTheta.Sec243.posRealExpHomeomorph`,
  `NumberField.AdelicTheta.Sec243.posRealOfPos`,
  `NumberField.AdelicTheta.Sec243.posRealHaar`
* `NumberField.AdelicTheta.Sec243.sLocalNormOneHaar`,
  `NumberField.AdelicTheta.Sec243.sLocalClassMeasure`

## Main results

* `NumberField.AdelicTheta.Sec243.discreteTopology_sUnitSubgroup`,
  `NumberField.AdelicTheta.Sec243.isClosed_sUnitSubgroup`,
  `NumberField.AdelicTheta.Sec243.isClosed_sUnitNormOneSubgroup`
* `NumberField.AdelicTheta.Sec243.instT2SpaceSLocalNormOneClassGroup`,
  `NumberField.AdelicTheta.Sec243.instCompactSpaceSLocalNormOneClassGroup`,
  `NumberField.AdelicTheta.Sec243.instSecondCountableTopologySLocalNormOneClassGroup`
* `NumberField.AdelicTheta.Sec243.integral_posRealHaar`,
  `NumberField.AdelicTheta.Sec243.setIntegral_posRealHaar_ge`,
  `NumberField.AdelicTheta.Sec243.setIntegral_posRealHaar_lt`,
  `NumberField.AdelicTheta.Sec243.integral_sLocalClassMeasure`,
  `NumberField.AdelicTheta.Sec243.setIntegral_sLocalClassMeasure_norm_ge`,
  `NumberField.AdelicTheta.Sec243.setIntegral_sLocalClassMeasure_norm_lt`
* `NumberField.AdelicTheta.Sec243.norm_continuousMonoidHom_eq_one_of_compact`,
  `NumberField.AdelicTheta.Sec243.norm_sLocalNormOneChar_eq_one`
* `NumberField.AdelicTheta.Sec243.rat_empty_classGroup_nonvacuity`

## Source correspondence

Reusable `S`-local idele class group, Haar measure, and unitary character infrastructure for
adelic theta integrals over a finite set of places `S`.
-/

public section
noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace Set Topology
open scoped NNReal ENNReal

namespace NumberField.AdelicTheta.Sec243

section SUnitSubgroups

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

variable (K S) in
/-- The diagonal subgroup of `S`-units inside the `S`-local idele group `𝔸_{K, S}ˣ`. -/
def sUnitSubgroup : Subgroup (SLocalIdeleGroup K S) := (sUnitEmbedding K S).range

variable (K S) in
/-- The diagonal subgroup of `S`-units inside the norm-one `S`-local idele group
`(𝔸_{K, S}ˣ)¹`. -/
def sUnitNormOneSubgroup : Subgroup (sLocalIdeleNormOne K S) := (sUnitNormOneEmbedding K S).range

@[simp]
theorem mem_sUnitSubgroup_iff {g : SLocalIdeleGroup K S} :
    g ∈ sUnitSubgroup K S ↔
      ∃ u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K, sUnitEmbedding K S u = g := by rfl

@[simp]
theorem mem_sUnitNormOneSubgroup_iff {g : sLocalIdeleNormOne K S} :
    g ∈ sUnitNormOneSubgroup K S ↔
      ∃ u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K, sUnitNormOneEmbedding K S u = g := by rfl

/-- A norm-one `S`-local idele lies in `sUnitSubgroup K S` iff it lies in
`sUnitNormOneSubgroup K S`. -/
theorem coe_mem_sUnitSubgroup_iff {g : sLocalIdeleNormOne K S} :
    (g : SLocalIdeleGroup K S) ∈ sUnitSubgroup K S ↔ g ∈ sUnitNormOneSubgroup K S := by
  simp only [mem_sUnitSubgroup_iff, mem_sUnitNormOneSubgroup_iff, Subtype.ext_iff,
    coe_sUnitNormOneEmbedding]

private lemma eq_one_of_sUnit_nhds {u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hinf : ∀ w : InfinitePlace K,
      ‖(sUnitEmbedding K S u : SLocalAdeleRing K S).1 w - 1‖ < 1)
    (hfin : ∀ v : S,
      Valued.v ((sUnitEmbedding K S u : SLocalAdeleRing K S).2 v - 1) ≤ 1) :
    u = 1 := by
  let x : K := ((u : Kˣ) : K) - 1
  have hval : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ 1 := fun v ↦ by
    by_cases hv : v ∈ S
    · have hv' := hfin ⟨v, hv⟩
      rw [sUnitEmbedding_snd_apply, ← map_one (algebraMap K (v.adicCompletion K)), ← map_sub,
        HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply] at hv'
      simpa only [x, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using hv'
    · have hsub : v.valuation K (((u : Kˣ) : K) + (-1)) ≤
          max (v.valuation K ((u : Kˣ) : K)) (v.valuation K (-1)) :=
        (v.valuation K).map_add _ _
      rw [← sub_eq_add_neg, u.2 v hv, Valuation.map_neg, map_one, max_self] at hsub
      exact hsub
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  have hlt (w : InfinitePlace K) : w (algebraMap (𝓞 K) K a) < 1 := by
    have hw := hinf w
    rw [sUnitEmbedding_fst_apply, ← map_one (algebraMap K w.Completion), ← map_sub] at hw
    simpa only [ha, x, InfinitePlace.Completion.norm_algebraMap] using hw
  have ha0 : a = 0 := by
    by_contra hne
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact (hlt w).not_ge <| InfinitePlace.one_le_of_lt_one (by simpa using hne) fun z _ ↦ hlt z
  have hx0 : ((u : Kˣ) : K) - 1 = 0 := by simpa only [x, ha0, map_zero] using ha.symm
  exact Subtype.ext (Units.ext (sub_eq_zero.mp hx0))

variable (K S) in
/-- The diagonal `S`-unit subgroup is discrete inside the `S`-local idele group `𝔸_{K, S}ˣ`. -/
instance discreteTopology_sUnitSubgroup : DiscreteTopology (sUnitSubgroup K S) := by
  let U : Set (SLocalIdeleGroup K S) :=
    (⋂ w : InfinitePlace K, {g : SLocalIdeleGroup K S | ‖(g : SLocalAdeleRing K S).1 w - 1‖ < 1}) ∩
    (⋂ v : S, {g : SLocalIdeleGroup K S | Valued.v ((g : SLocalAdeleRing K S).2 v - 1) ≤ 1})
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · refine isOpen_iInter_of_finite fun w ↦ isOpen_lt ?_ continuous_const
      exact continuous_norm.comp <|
        (((continuous_apply w).comp continuous_fst).comp Units.continuous_val).sub continuous_const
    · refine isOpen_iInter_of_finite fun v ↦ ?_
      have hopen : IsOpen {x : v.1.adicCompletion K | Valued.v x ≤ 1} :=
        v.1.isOpen_setOf_valued_le (K := K) one_ne_zero
      have hcont : Continuous fun g : SLocalIdeleGroup K S ↦
          (g : SLocalAdeleRing K S).2 v - 1 :=
        (((continuous_apply v).comp continuous_snd).comp Units.continuous_val).sub continuous_const
      exact hopen.preimage hcont
  rw [discreteTopology_iff_isOpen_singleton_one]
  convert hU.preimage continuous_subtype_val
  ext ⟨g, hg⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq, U]
  constructor
  · intro h1
    obtain rfl : g = 1 := congrArg Subtype.val h1
    exact ⟨fun w ↦ by change ‖(1 : w.Completion) - 1‖ < 1; simp,
      fun v ↦ by change Valued.v ((1 : v.1.adicCompletion K) - 1) ≤ 1; simp⟩
  · rintro ⟨hinf, hfin⟩
    obtain ⟨u, rfl⟩ := hg
    exact Subtype.ext (by simp [eq_one_of_sUnit_nhds hinf hfin])

variable (K S) in
/-- The diagonal `S`-unit subgroup is closed inside the `S`-local idele group `𝔸_{K, S}ˣ`. -/
theorem isClosed_sUnitSubgroup : IsClosed (sUnitSubgroup K S : Set (SLocalIdeleGroup K S)) :=
  Subgroup.isClosed_of_discreteTopology

variable (K S) in
/-- The diagonal `S`-unit subgroup is closed inside the norm-one `S`-local idele group
`(𝔸_{K, S}ˣ)¹`. -/
theorem isClosed_sUnitNormOneSubgroup :
    IsClosed (sUnitNormOneSubgroup K S : Set (sLocalIdeleNormOne K S)) := by
  have hpre : (sUnitNormOneSubgroup K S : Set (sLocalIdeleNormOne K S)) =
      Subtype.val ⁻¹' (sUnitSubgroup K S : Set (SLocalIdeleGroup K S)) :=
    Set.ext fun g ↦ (coe_mem_sUnitSubgroup_iff (g := g)).symm
  rw [hpre]
  exact (isClosed_sUnitSubgroup K S).preimage continuous_subtype_val

end SUnitSubgroups

/-! ### The `S`-local idele class groups `J_{K, S}` and `J_{K, S}¹` -/

/-- The `S`-local idele class group `J_{K, S} = 𝔸_{K, S}ˣ / 𝒪_{K, S}ˣ` of a number field `K`. -/
abbrev SLocalIdeleClassGroup (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  SLocalIdeleGroup K S ⧸ sUnitSubgroup K S

/-- The norm-one `S`-local idele class group `J_{K, S}¹ = (𝔸_{K, S}ˣ)¹ / 𝒪_{K, S}ˣ` of a number
field `K`. -/
abbrev SLocalNormOneClassGroup (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  sLocalIdeleNormOne K S ⧸ sUnitNormOneSubgroup K S

section ClassGroupTopology

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- The `S`-local idele class group is Hausdorff and regular. -/
instance instT3SpaceSLocalIdeleClassGroup : T3Space (SLocalIdeleClassGroup K S) := by
  let _ : IsClosed (sUnitSubgroup K S : Set (SLocalIdeleGroup K S)) := isClosed_sUnitSubgroup K S
  infer_instance

/-- The norm-one `S`-local idele class group is Hausdorff. -/
instance instT2SpaceSLocalNormOneClassGroup : T2Space (SLocalNormOneClassGroup K S) := by
  let _ : IsClosed (sUnitNormOneSubgroup K S : Set (sLocalIdeleNormOne K S)) :=
    isClosed_sUnitNormOneSubgroup K S
  infer_instance

/-- The norm-one `S`-local idele class group is compact, covered by the image of the compact
`S`-unit fundamental cover of `(𝔸_{K, S}ˣ)¹`. -/
instance instCompactSpaceSLocalNormOneClassGroup : CompactSpace (SLocalNormOneClassGroup K S) := by
  obtain ⟨E, hEcompact, _, _, hEcover⟩ := exists_isCompact_sLocalIdeleNormOne_sUnit_cover K S
  refine ⟨?_⟩
  have himg : (QuotientGroup.mk '' E : Set (SLocalNormOneClassGroup K S)) = Set.univ := by
    refine Set.eq_univ_of_forall fun c ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨u, huE⟩ := hEcover g
    refine ⟨sUnitNormOneEmbedding K S u * g, huE, ?_⟩
    have hu1 : QuotientGroup.mk' (sUnitNormOneSubgroup K S) (sUnitNormOneEmbedding K S u) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩
    change QuotientGroup.mk' (sUnitNormOneSubgroup K S) (sUnitNormOneEmbedding K S u * g) =
      QuotientGroup.mk' (sUnitNormOneSubgroup K S) g
    rw [map_mul, hu1, one_mul]
  rw [← himg]
  exact hEcompact.image QuotientGroup.continuous_mk

/-- The norm-one `S`-local idele class group is second countable. -/
instance instSecondCountableTopologySLocalNormOneClassGroup :
    SecondCountableTopology (SLocalNormOneClassGroup K S) := by
  let _ : SecondCountableTopology (sLocalIdeleNormOne K S) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology

/-- Borel measurable structure on the `S`-local idele class group `J_{K, S}`. -/
instance instMeasurableSpaceSLocalIdeleClassGroup :
    MeasurableSpace (SLocalIdeleClassGroup K S) := borel _

/-- The measurable structure on `J_{K, S}` is its Borel `σ`-algebra. -/
instance instBorelSpaceSLocalIdeleClassGroup : BorelSpace (SLocalIdeleClassGroup K S) := ⟨rfl⟩

/-- Borel measurable structure on the compact norm-one `S`-local idele class group `J_{K, S}¹`. -/
instance instMeasurableSpaceSLocalNormOneClassGroup :
    MeasurableSpace (SLocalNormOneClassGroup K S) := borel _

/-- The measurable structure on `J_{K, S}¹` is its Borel `σ`-algebra. -/
instance instBorelSpaceSLocalNormOneClassGroup : BorelSpace (SLocalNormOneClassGroup K S) := ⟨rfl⟩

variable (K S) in
/-- The normalized Haar probability measure `μ_{K, S, 1}` on the compact norm-one `S`-local
idele class group `J_{K, S}¹`. -/
def sLocalNormOneHaar : Measure (SLocalNormOneClassGroup K S) :=
  TauCeti.haarProb (SLocalNormOneClassGroup K S)

/-- `sLocalNormOneHaar K S` is a probability measure on `J_{K, S}¹`. -/
instance isProbabilityMeasure_sLocalNormOneHaar :
    IsProbabilityMeasure (sLocalNormOneHaar K S) := by rw [sLocalNormOneHaar]; infer_instance

/-- `sLocalNormOneHaar K S` is a Haar measure on `J_{K, S}¹`. -/
instance isHaarMeasure_sLocalNormOneHaar :
    (sLocalNormOneHaar K S).IsHaarMeasure := by rw [sLocalNormOneHaar]; infer_instance

/-- `sLocalNormOneHaar K S` is right-translation invariant on `J_{K, S}¹`. -/
instance isMulRightInvariant_sLocalNormOneHaar :
    (sLocalNormOneHaar K S).IsMulRightInvariant := by rw [sLocalNormOneHaar]; infer_instance

/-- `sLocalNormOneHaar K S` is inversion invariant on `J_{K, S}¹`. -/
instance isInvInvariant_sLocalNormOneHaar :
    (sLocalNormOneHaar K S).IsInvInvariant := by rw [sLocalNormOneHaar]; infer_instance

variable (S) in
/-- Total mass of the normalized Haar probability measure `sLocalNormOneHaar K S` is `1`. -/
theorem sLocalNormOneHaar_univ : sLocalNormOneHaar K S Set.univ = 1 :=
  measure_univ

end ClassGroupTopology

/-! ### Norm, canonical section, and topological splitting `J_{K, S} ≃ₜ* J_{K, S}¹ × ℝ>0` -/

section ClassGroupSplitting

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

variable (K S) in
/-- The `S`-local idele class norm `|·|_{K, S} : J_{K, S} →* ℝ>0`, descended from
`sLocalIdeleNorm K S` via the product formula for `S`-units. -/
def sLocalIdeleClassNorm : SLocalIdeleClassGroup K S →* ℝ≥0ˣ :=
  QuotientGroup.lift (sUnitSubgroup K S) (sLocalIdeleNorm K S) fun _ ⟨u, hu⟩ ↦
    hu ▸ sLocalIdeleNorm_sUnitEmbedding S u

@[simp]
theorem sLocalIdeleClassNorm_mk (g : SLocalIdeleGroup K S) :
    sLocalIdeleClassNorm K S (QuotientGroup.mk g) = sLocalIdeleNorm K S g := by rfl

variable (K S) in
/-- The `S`-local idele class norm is continuous. -/
@[continuity, fun_prop]
theorem continuous_sLocalIdeleClassNorm : Continuous (sLocalIdeleClassNorm K S) :=
  continuous_quot_lift _ (continuous_sLocalIdeleNorm K S)

/-- The `S`-local idele class norm is strictly positive as a real number. -/
theorem sLocalIdeleClassNorm_pos (c : SLocalIdeleClassGroup K S) :
    0 < ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (sLocalIdeleClassNorm K S c).ne_zero.bot_lt

variable (K S) in
/-- The canonical continuous `1`-parameter section `ℝ>0 →ₜ* J_{K, S}`, descending
`sLocalNormSection K S` to the `S`-local idele class group. -/
def sLocalClassNormSection : ℝ≥0ˣ →ₜ* SLocalIdeleClassGroup K S where
  toMonoidHom := (QuotientGroup.mk' (sUnitSubgroup K S)).comp (sLocalNormSection K S).toMonoidHom
  continuous_toFun := QuotientGroup.continuous_mk.comp (sLocalNormSection K S).continuous

/-- The canonical class-group section maps `t` to the class of `sLocalNormSection K S t`. -/
theorem sLocalClassNormSection_apply (t : ℝ≥0ˣ) :
    sLocalClassNormSection K S t = QuotientGroup.mk (sLocalNormSection K S t) := by rfl

variable (K S) in
/-- The canonical section is right inverse to the `S`-local idele class norm. -/
@[simp]
theorem sLocalIdeleClassNorm_sLocalClassNormSection (t : ℝ≥0ˣ) :
    sLocalIdeleClassNorm K S (sLocalClassNormSection K S t) = t := by
  rw [sLocalClassNormSection_apply, sLocalIdeleClassNorm_mk, sLocalIdeleNorm_sLocalNormSection]

variable (K S) in
/-- The `S`-local idele class norm is surjective onto `ℝ>0`. -/
theorem sLocalIdeleClassNorm_surjective : Function.Surjective (sLocalIdeleClassNorm K S) :=
  Function.RightInverse.surjective (sLocalIdeleClassNorm_sLocalClassNormSection K S)

variable (K S) in
/-- The canonical continuous homomorphism `J_{K, S}¹ →ₜ* J_{K, S}` induced by the inclusion
`(𝔸_{K, S}ˣ)¹ ↪ 𝔸_{K, S}ˣ`. -/
def sLocalNormOneInclusion : SLocalNormOneClassGroup K S →ₜ* SLocalIdeleClassGroup K S where
  toMonoidHom :=
    QuotientGroup.lift (sUnitNormOneSubgroup K S)
      ((QuotientGroup.mk' (sUnitSubgroup K S)).comp (sLocalIdeleNormOne K S).subtype)
      fun _ ⟨u, hu⟩ ↦ hu ▸
        (QuotientGroup.eq_one_iff _).mpr ⟨u, (coe_sUnitNormOneEmbedding S u).symm⟩
  continuous_toFun :=
    continuous_quot_lift _ (QuotientGroup.continuous_mk.comp continuous_subtype_val)

@[simp]
theorem sLocalNormOneInclusion_mk (g : sLocalIdeleNormOne K S) :
    sLocalNormOneInclusion K S (QuotientGroup.mk g) =
      QuotientGroup.mk (g : SLocalIdeleGroup K S) := by rfl

@[simp]
theorem sLocalIdeleClassNorm_sLocalNormOneInclusion (c : SLocalNormOneClassGroup K S) :
    sLocalIdeleClassNorm K S (sLocalNormOneInclusion K S c) = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [sLocalNormOneInclusion_mk, sLocalIdeleClassNorm_mk, mem_sLocalIdeleNormOne_iff.mp g.2]

variable (K S) in
/-- The canonical inclusion `J_{K, S}¹ →ₜ* J_{K, S}` is injective. -/
theorem sLocalNormOneInclusion_injective : Function.Injective (sLocalNormOneInclusion K S) := by
  intro c₁ c₂ h
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective c₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective c₂
  rw [sLocalNormOneInclusion_mk, sLocalNormOneInclusion_mk, QuotientGroup.eq] at h
  exact QuotientGroup.eq.mpr (coe_mem_sUnitSubgroup_iff.mp h)

variable (K S) in
private def sLocalClassSplitHom :
    SLocalIdeleClassGroup K S →* SLocalNormOneClassGroup K S × ℝ≥0ˣ :=
  QuotientGroup.lift (sUnitSubgroup K S)
    (((QuotientGroup.mk' (sUnitNormOneSubgroup K S)).prodMap (MonoidHom.id ℝ≥0ˣ)).comp
      (sLocalNormOneProdEquiv K S).toMonoidHom)
    fun _ ⟨u, hu⟩ ↦ hu ▸ Prod.ext
      (by
        change QuotientGroup.mk (sLocalNormOneProdEquiv K S (sUnitEmbedding K S u)).1 = 1
        refine (QuotientGroup.eq_one_iff _).mpr ⟨u, Subtype.ext ?_⟩
        rw [coe_sUnitNormOneEmbedding, coe_sLocalNormOneProdEquiv_fst,
          sLocalIdeleNorm_sUnitEmbedding, map_one, inv_one, mul_one])
      (by
        change (sLocalNormOneProdEquiv K S (sUnitEmbedding K S u)).2 = 1
        rw [sLocalNormOneProdEquiv_snd, sLocalIdeleNorm_sUnitEmbedding])

variable (K S) in
/-- The canonical topological group splitting `J_{K, S} ≃ₜ* J_{K, S}¹ × ℝ>0`, sending an `S`-local
idele class `c` to its norm-one part and its `S`-local idele class norm. -/
def sLocalClassNormOneProdEquiv :
    SLocalIdeleClassGroup K S ≃ₜ* SLocalNormOneClassGroup K S × ℝ≥0ˣ where
  toFun := sLocalClassSplitHom K S
  invFun p := sLocalNormOneInclusion K S p.1 * sLocalClassNormSection K S p.2
  left_inv c := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    change sLocalNormOneInclusion K S (QuotientGroup.mk (sLocalNormOneProdEquiv K S g).1) *
        sLocalClassNormSection K S (sLocalNormOneProdEquiv K S g).2 = QuotientGroup.mk g
    rw [sLocalNormOneInclusion_mk, sLocalClassNormSection_apply, sLocalNormOneProdEquiv_snd]
    change QuotientGroup.mk' (sUnitSubgroup K S) ((sLocalNormOneProdEquiv K S g).1 :
        SLocalIdeleGroup K S) *
      QuotientGroup.mk' (sUnitSubgroup K S) (sLocalNormSection K S (sLocalIdeleNorm K S g)) = _
    rw [← map_mul, coe_sLocalNormOneProdEquiv_fst, inv_mul_cancel_right]; rfl
  right_inv p := by
    rcases p with ⟨c₁, t⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective c₁
    dsimp only
    have hmul : sLocalNormOneInclusion K S (QuotientGroup.mk g₁) * sLocalClassNormSection K S t =
        QuotientGroup.mk ((sLocalNormOneProdEquiv K S).symm (g₁, t)) := by
      rw [sLocalNormOneInclusion_mk, sLocalClassNormSection_apply,
        sLocalNormOneProdEquiv_symm_apply]; rfl
    rw [hmul]
    change (QuotientGroup.mk ((sLocalNormOneProdEquiv K S)
        ((sLocalNormOneProdEquiv K S).symm (g₁, t))).1,
      ((sLocalNormOneProdEquiv K S) ((sLocalNormOneProdEquiv K S).symm (g₁, t))).2) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
  map_mul' := (sLocalClassSplitHom K S).map_mul
  continuous_toFun :=
    continuous_quot_lift _ <|
      (QuotientGroup.continuous_mk.prodMap continuous_id).comp
        (sLocalNormOneProdEquiv K S).continuous
  continuous_invFun :=
    ((sLocalNormOneInclusion K S).continuous.comp continuous_fst).mul
      ((sLocalClassNormSection K S).continuous.comp continuous_snd)

@[simp]
theorem sLocalClassNormOneProdEquiv_mk (g : SLocalIdeleGroup K S) :
    sLocalClassNormOneProdEquiv K S (QuotientGroup.mk g) =
      (QuotientGroup.mk (sLocalNormOneProdEquiv K S g).1, sLocalIdeleNorm K S g) := by
  change (QuotientGroup.mk (sLocalNormOneProdEquiv K S g).1, (sLocalNormOneProdEquiv K S g).2) = _
  rw [sLocalNormOneProdEquiv_snd]

@[simp]
theorem sLocalClassNormOneProdEquiv_snd (c : SLocalIdeleClassGroup K S) :
    (sLocalClassNormOneProdEquiv K S c).2 = sLocalIdeleClassNorm K S c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [sLocalClassNormOneProdEquiv_mk, sLocalIdeleClassNorm_mk]

@[simp]
theorem sLocalClassNormOneProdEquiv_symm_apply (p : SLocalNormOneClassGroup K S × ℝ≥0ˣ) :
    (sLocalClassNormOneProdEquiv K S).symm p =
      sLocalNormOneInclusion K S p.1 * sLocalClassNormSection K S p.2 := by rfl

@[simp]
theorem sLocalNormOneInclusion_fst_sLocalClassNormOneProdEquiv (c : SLocalIdeleClassGroup K S) :
    sLocalNormOneInclusion K S (sLocalClassNormOneProdEquiv K S c).1 =
      c * (sLocalClassNormSection K S (sLocalIdeleClassNorm K S c))⁻¹ := by
  have h := (sLocalClassNormOneProdEquiv K S).symm_apply_apply c
  rw [sLocalClassNormOneProdEquiv_symm_apply, sLocalClassNormOneProdEquiv_snd] at h
  exact eq_mul_inv_of_mul_eq h

@[simp]
theorem sLocalClassNormOneProdEquiv_sLocalNormOneInclusion (c : SLocalNormOneClassGroup K S) :
    sLocalClassNormOneProdEquiv K S (sLocalNormOneInclusion K S c) = (c, 1) := by
  apply (sLocalClassNormOneProdEquiv K S).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply, sLocalClassNormOneProdEquiv_symm_apply, map_one, mul_one]

@[simp]
theorem sLocalClassNormOneProdEquiv_sLocalClassNormSection (t : ℝ≥0ˣ) :
    sLocalClassNormOneProdEquiv K S (sLocalClassNormSection K S t) = (1, t) := by
  apply (sLocalClassNormOneProdEquiv K S).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply, sLocalClassNormOneProdEquiv_symm_apply, map_one, one_mul]

/-- The `S`-local idele class norm recovers the second coordinate of the splitting inverse. -/
theorem sLocalIdeleClassNorm_sLocalClassNormOneProdEquiv_symm
    (p : SLocalNormOneClassGroup K S × ℝ≥0ˣ) :
    sLocalIdeleClassNorm K S ((sLocalClassNormOneProdEquiv K S).symm p) = p.2 := by
  rw [sLocalClassNormOneProdEquiv_symm_apply, map_mul,
    sLocalIdeleClassNorm_sLocalNormOneInclusion, sLocalIdeleClassNorm_sLocalClassNormSection,
    one_mul]

end ClassGroupSplitting

/-! ### Multiplicative Haar measure `dt / t` on `ℝ>0` and Haar measure `μ_S` on `J_{K, S}` -/

section PosRealHaar

/-- The measurable space on `ℝ≥0ˣ` coincides with its Borel `σ`-algebra. -/
instance instBorelSpaceNNRealUnits : BorelSpace ℝ≥0ˣ :=
  ⟨by
    rw [Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap, ← BorelSpace.measurable_eq]
    rfl⟩

/-- `ℝ≥0ˣ` is second countable, as a subspace of `ℝ≥0`. -/
instance instSecondCountableTopologyNNRealUnits : SecondCountableTopology ℝ≥0ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

/-- The exponential homeomorphism `ℝ ≃ₜ ℝ≥0ˣ`, sending `u` to `exp u`. -/
def posRealExpHomeomorph : ℝ ≃ₜ ℝ≥0ˣ where
  toFun u := Units.mk0 (Real.exp u).toNNReal (Real.toNNReal_pos.mpr (Real.exp_pos u)).ne'
  invFun t := Real.log ((t : ℝ≥0) : ℝ)
  left_inv u := by
    dsimp only; rw [Units.val_mk0, Real.coe_toNNReal _ (Real.exp_pos u).le, Real.log_exp]
  right_inv t := Units.ext <| NNReal.eq <| by
    dsimp only
    rw [Units.val_mk0, Real.coe_toNNReal _ (Real.exp_pos _).le,
      Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)]
  continuous_toFun :=
    Units.isEmbedding_val₀.continuous_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp)
  continuous_invFun :=
    Real.continuousOn_log.comp_continuous (NNReal.continuous_coe.comp Units.continuous_val)
      fun t ↦ (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne'

@[simp]
theorem coe_posRealExpHomeomorph (u : ℝ) : ((posRealExpHomeomorph u : ℝ≥0) : ℝ) = Real.exp u :=
  Real.coe_toNNReal _ (Real.exp_pos u).le

@[simp]
theorem posRealExpHomeomorph_symm_apply (t : ℝ≥0ˣ) :
    posRealExpHomeomorph.symm t = Real.log ((t : ℝ≥0) : ℝ) := by rfl

@[simp] theorem posRealExpHomeomorph_zero : posRealExpHomeomorph 0 = 1 :=
  Units.ext (NNReal.eq (by simp))

@[simp] theorem posRealExpHomeomorph_add (u v : ℝ) :
    posRealExpHomeomorph (u + v) = posRealExpHomeomorph u * posRealExpHomeomorph v :=
  Units.ext (NNReal.eq (by simp [Real.exp_add]))

@[simp] theorem posRealExpHomeomorph_neg (u : ℝ) :
    posRealExpHomeomorph (-u) = (posRealExpHomeomorph u)⁻¹ :=
  Units.ext (NNReal.eq (by simp [Real.exp_neg]))

/-- Canonical map `ℝ → ℝ≥0ˣ` sending each `x > 0` to `x` in `ℝ≥0ˣ`, via `exp (log x)`. -/
def posRealOfPos (x : ℝ) : ℝ≥0ˣ := posRealExpHomeomorph (Real.log x)

@[simp] theorem coe_posRealOfPos {x : ℝ} (hx : 0 < x) : ((posRealOfPos x : ℝ≥0) : ℝ) = x := by
  rw [posRealOfPos, coe_posRealExpHomeomorph, Real.exp_log hx]

@[simp] theorem posRealOfPos_exp (u : ℝ) : posRealOfPos (Real.exp u) = posRealExpHomeomorph u := by
  rw [posRealOfPos, Real.log_exp]

@[simp] theorem posRealOfPos_coe (t : ℝ≥0ˣ) : posRealOfPos ((t : ℝ≥0) : ℝ) = t := by
  rw [posRealOfPos, ← posRealExpHomeomorph_symm_apply, Homeomorph.apply_symm_apply]

@[simp] theorem posRealOfPos_one : posRealOfPos 1 = 1 := by
  rw [posRealOfPos, Real.log_one, posRealExpHomeomorph_zero]

/-- On `(0, ∞)`, `posRealOfPos` is multiplicative. -/
theorem posRealOfPos_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    posRealOfPos (x * y) = posRealOfPos x * posRealOfPos y := by
  rw [posRealOfPos, Real.log_mul hx.ne' hy.ne', posRealExpHomeomorph_add, posRealOfPos,
    posRealOfPos]

/-- `posRealOfPos` is continuous on `(0, ∞)`. -/
theorem continuousOn_posRealOfPos : ContinuousOn posRealOfPos (Set.Ioi 0) :=
  posRealExpHomeomorph.continuous.comp_continuousOn <|
    Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx

/-- The canonical multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`, defined as the pushforward of
Lebesgue measure on `ℝ` along the exponential homeomorphism `ℝ ≃ₜ ℝ≥0ˣ`. -/
def posRealHaar : Measure ℝ≥0ˣ := Measure.map posRealExpHomeomorph volume

private def posRealExpMeasEquiv : ℝ ≃ᵐ ℝ≥0ˣ := posRealExpHomeomorph.toMeasurableEquiv

private lemma posRealHaar_eq_map_equiv : posRealHaar = Measure.map posRealExpMeasEquiv volume := rfl

/-- `posRealHaar` is left-multiplication invariant on `ℝ≥0ˣ`. -/
instance isMulLeftInvariant_posRealHaar : posRealHaar.IsMulLeftInvariant where
  map_mul_left_eq_self t := by
    have hmul : Continuous fun x : ℝ≥0ˣ ↦ t * x := continuous_const.mul continuous_id
    have hadd : Continuous fun u : ℝ ↦ Real.log ((t : ℝ≥0) : ℝ) + u :=
      continuous_const.add continuous_id
    rw [posRealHaar_eq_map_equiv, Measure.map_map hmul.measurable posRealExpMeasEquiv.measurable]
    have hcomp : ((t * ·) ∘ posRealExpMeasEquiv) =
        posRealExpMeasEquiv ∘ (Real.log ((t : ℝ≥0) : ℝ) + ·) := by
      funext u
      change t * posRealExpHomeomorph u = posRealExpHomeomorph (Real.log ((t : ℝ≥0) : ℝ) + u)
      rw [posRealExpHomeomorph_add, ← posRealOfPos, posRealOfPos_coe]
    rw [hcomp, ← Measure.map_map posRealExpMeasEquiv.measurable hadd.measurable,
      map_add_left_eq_self]

/-- `posRealHaar` is right-multiplication invariant on `ℝ≥0ˣ`. -/
instance isMulRightInvariant_posRealHaar : posRealHaar.IsMulRightInvariant where
  map_mul_right_eq_self t := by
    have h : (· * t : ℝ≥0ˣ → ℝ≥0ˣ) = (t * ·) := funext fun x ↦ mul_comm x t
    rw [h, map_mul_left_eq_self]

/-- `posRealHaar` is inversion invariant on `ℝ≥0ˣ`. -/
instance isInvInvariant_posRealHaar : posRealHaar.IsInvInvariant where
  inv_eq_self := by
    rw [posRealHaar_eq_map_equiv, Measure.inv,
      Measure.map_map continuous_inv.measurable posRealExpMeasEquiv.measurable]
    have hcomp : (Inv.inv ∘ posRealExpMeasEquiv) = posRealExpMeasEquiv ∘ Neg.neg :=
      funext fun u ↦ (posRealExpHomeomorph_neg u).symm
    rw [hcomp, ← Measure.map_map posRealExpMeasEquiv.measurable continuous_neg.measurable,
      Measure.map_neg_eq_self]

/-- `posRealHaar` is a Haar measure on `ℝ≥0ˣ`. -/
instance isHaarMeasure_posRealHaar : posRealHaar.IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [posRealHaar_eq_map_equiv, posRealExpMeasEquiv.map_apply]
    exact (posRealExpHomeomorph.isCompact_preimage.mpr hK).measure_lt_top
  open_pos U hU hUne := by
    rw [posRealHaar_eq_map_equiv, posRealExpMeasEquiv.map_apply]
    have hpre_ne : (posRealExpHomeomorph ⁻¹' U).Nonempty := by
      obtain ⟨t, ht⟩ := hUne
      refine ⟨posRealExpHomeomorph.symm t, ?_⟩
      change posRealExpHomeomorph (posRealExpHomeomorph.symm t) ∈ U
      rwa [Homeomorph.apply_symm_apply]
    exact (hU.preimage posRealExpHomeomorph.continuous).measure_ne_zero volume hpre_ne

/-- `posRealHaar` is `σ`-finite. -/
instance sigmaFinite_posRealHaar : SigmaFinite posRealHaar := by
  rw [posRealHaar_eq_map_equiv]; exact posRealExpMeasEquiv.sigmaFinite_map

private lemma exp_image_Ici_log {T : ℝ} (hT : 0 < T) :
    Real.exp '' Set.Ici (Real.log T) = Set.Ici T := by
  ext x; simp only [Set.mem_image, Set.mem_Ici]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (Real.exp_log hT).symm.trans_le (Real.exp_le_exp.mpr hu),
    fun hx ↦ ⟨Real.log x, Real.log_le_log hT hx, Real.exp_log (hT.trans_le hx)⟩⟩

private lemma exp_image_Iio_log {T : ℝ} (hT : 0 < T) :
    Real.exp '' Set.Iio (Real.log T) = Set.Ioo 0 T := by
  ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioo]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.exp_pos u, (Real.exp_lt_exp.mpr hu).trans_eq (Real.exp_log hT)⟩,
    fun ⟨hx0, hxT⟩ ↦ ⟨Real.log x, Real.log_lt_log hx0 hxT, Real.exp_log hx0⟩⟩

private lemma preimage_posRealExp_ge (T : ℝ) (hT : 0 < T) :
    posRealExpMeasEquiv ⁻¹' {t : ℝ≥0ˣ | T ≤ ((t : ℝ≥0) : ℝ)} = Set.Ici (Real.log T) := by
  ext u; change T ≤ ((posRealExpHomeomorph u : ℝ≥0) : ℝ) ↔ Real.log T ≤ u
  rw [coe_posRealExpHomeomorph, Real.log_le_iff_le_exp hT]

private lemma preimage_posRealExp_lt (T : ℝ) (hT : 0 < T) :
    posRealExpMeasEquiv ⁻¹' {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < T} = Set.Iio (Real.log T) := by
  ext u; change ((posRealExpHomeomorph u : ℝ≥0) : ℝ) < T ↔ u < Real.log T
  rw [coe_posRealExpHomeomorph, Real.lt_log_iff_exp_lt hT]

section PosRealIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integral_exp_image_inv_smul {A : Set ℝ} (hA : MeasurableSet A) (F : ℝ≥0ˣ → E) :
    ∫ x in Real.exp '' A, x⁻¹ • F (posRealOfPos x) = ∫ u in A, F (posRealExpHomeomorph u) := by
  rw [integral_image_eq_integral_abs_deriv_smul hA
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun hA fun u _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos u), smul_smul, mul_inv_cancel₀ (Real.exp_pos u).ne', one_smul,
    posRealOfPos_exp]

private lemma integrableOn_exp_image_inv_smul_iff {A : Set ℝ} (hA : MeasurableSet A)
    (F : ℝ≥0ˣ → E) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹ • F (posRealOfPos x)) (Real.exp '' A) volume ↔
      IntegrableOn (fun u : ℝ ↦ F (posRealExpHomeomorph u)) A volume := by
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hA
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  refine integrableOn_congr_fun (fun u _ ↦ ?_) hA
  rw [abs_of_pos (Real.exp_pos u), smul_smul, mul_inv_cancel₀ (Real.exp_pos u).ne', one_smul,
    posRealOfPos_exp]

/-- Change-of-variables formula expressing integration on `(ℝ>0, dt / t)` as a Lebesgue integral on
`(0, ∞)` with weight `x⁻¹`. -/
theorem integral_posRealHaar (F : ℝ≥0ˣ → E) :
    ∫ t, F t ∂posRealHaar = ∫ x in Set.Ioi (0 : ℝ), x⁻¹ • F (posRealOfPos x) := by
  rw [posRealHaar_eq_map_equiv, integral_map_equiv posRealExpMeasEquiv F, ← setIntegral_univ,
    ← Real.range_exp, ← Set.image_univ, integral_exp_image_inv_smul MeasurableSet.univ F]; rfl

/-- Integrability on `(ℝ>0, dt / t)` is equivalent to integrability of `x⁻¹ • F (posRealOfPos x)`
on `(0, ∞)`. -/
theorem integrable_posRealHaar_iff (F : ℝ≥0ˣ → E) :
    Integrable F posRealHaar ↔
      IntegrableOn (fun x : ℝ ↦ x⁻¹ • F (posRealOfPos x)) (Set.Ioi 0) volume := by
  rw [posRealHaar_eq_map_equiv, posRealExpMeasEquiv.measurableEmbedding.integrable_map_iff,
    ← integrableOn_univ, ← Real.range_exp, ← Set.image_univ,
    integrableOn_exp_image_inv_smul_iff MeasurableSet.univ F]; rfl

/-- Change-of-variables formula on `{t ∈ ℝ>0 | T ≤ t}` for `T > 0`, reducing the `posRealHaar`
integral to `∫ x in Set.Ioi T, x⁻¹ • F (posRealOfPos x)`. -/
theorem setIntegral_posRealHaar_ge {T : ℝ} (hT : 0 < T) (F : ℝ≥0ˣ → E) :
    ∫ t in {t : ℝ≥0ˣ | T ≤ ((t : ℝ≥0) : ℝ)}, F t ∂posRealHaar =
      ∫ x in Set.Ioi T, x⁻¹ • F (posRealOfPos x) := by
  rw [posRealHaar_eq_map_equiv, setIntegral_map_equiv posRealExpMeasEquiv F _,
    preimage_posRealExp_ge T hT, ← integral_Ici_eq_integral_Ioi, ← exp_image_Ici_log hT,
    integral_exp_image_inv_smul measurableSet_Ici F]; rfl

/-- Integrability on `{t ∈ ℝ>0 | T ≤ t}` with respect to `posRealHaar` for `T > 0`. -/
theorem integrableOn_posRealHaar_ge_iff {T : ℝ} (hT : 0 < T) (F : ℝ≥0ˣ → E) :
    IntegrableOn F {t : ℝ≥0ˣ | T ≤ ((t : ℝ≥0) : ℝ)} posRealHaar ↔
      IntegrableOn (fun x : ℝ ↦ x⁻¹ • F (posRealOfPos x)) (Set.Ioi T) volume := by
  rw [posRealHaar_eq_map_equiv, posRealExpMeasEquiv.measurableEmbedding.integrableOn_map_iff,
    preimage_posRealExp_ge T hT, ← integrableOn_Ici_iff_integrableOn_Ioi, ← exp_image_Ici_log hT,
    integrableOn_exp_image_inv_smul_iff measurableSet_Ici F]; rfl

/-- Change-of-variables formula on `{t ∈ ℝ>0 | t < T}` for `T > 0`, reducing the `posRealHaar`
integral to `∫ x in Set.Ioc 0 T, x⁻¹ • F (posRealOfPos x)`. -/
theorem setIntegral_posRealHaar_lt {T : ℝ} (hT : 0 < T) (F : ℝ≥0ˣ → E) :
    ∫ t in {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < T}, F t ∂posRealHaar =
      ∫ x in Set.Ioc 0 T, x⁻¹ • F (posRealOfPos x) := by
  rw [posRealHaar_eq_map_equiv, setIntegral_map_equiv posRealExpMeasEquiv F _,
    preimage_posRealExp_lt T hT, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← exp_image_Iio_log hT,
    integral_exp_image_inv_smul measurableSet_Iio F]; rfl

/-- Integrability on `{t ∈ ℝ>0 | t < T}` with respect to `posRealHaar` for `T > 0`. -/
theorem integrableOn_posRealHaar_lt_iff {T : ℝ} (hT : 0 < T) (F : ℝ≥0ˣ → E) :
    IntegrableOn F {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < T} posRealHaar ↔
      IntegrableOn (fun x : ℝ ↦ x⁻¹ • F (posRealOfPos x)) (Set.Ioc 0 T) volume := by
  rw [posRealHaar_eq_map_equiv, posRealExpMeasEquiv.measurableEmbedding.integrableOn_map_iff,
    preimage_posRealExp_lt T hT, ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc, ← exp_image_Iio_log hT,
    integrableOn_exp_image_inv_smul_iff measurableSet_Iio F]; rfl

end PosRealIntegrals

end PosRealHaar

section ClassGroupMeasure

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

variable (K S) in
/-- The multiplicative Haar measure `μ_{K, S} = μ_{K, S, 1} × (dt / t)` on the `S`-local idele
class group `J_{K, S}`, defined as the pushforward of the product measure along the canonical
topological splitting `J_{K, S} ≃ₜ* J_{K, S}¹ × ℝ>0`. -/
def sLocalClassMeasure : Measure (SLocalIdeleClassGroup K S) :=
  Measure.map (sLocalClassNormOneProdEquiv K S).symm ((sLocalNormOneHaar K S).prod posRealHaar)

variable (K S) in
private def sLocalClassSplitSymmMeasEquiv :
    SLocalNormOneClassGroup K S × ℝ≥0ˣ ≃ᵐ SLocalIdeleClassGroup K S :=
  (sLocalClassNormOneProdEquiv K S).symm.toHomeomorph.toMeasurableEquiv

private lemma sLocalClassMeasure_eq_map_equiv :
    sLocalClassMeasure K S =
      Measure.map (sLocalClassSplitSymmMeasEquiv K S)
        ((sLocalNormOneHaar K S).prod posRealHaar) := rfl

/-- `sLocalClassMeasure K S` is a Haar measure on `J_{K, S}`. -/
instance isHaarMeasure_sLocalClassMeasure : (sLocalClassMeasure K S).IsHaarMeasure := by
  change (Measure.map (sLocalClassNormOneProdEquiv K S).symm
    ((sLocalNormOneHaar K S).prod posRealHaar)).IsHaarMeasure
  exact (sLocalClassNormOneProdEquiv K S).symm.isHaarMeasure_map _

/-- `sLocalClassMeasure K S` is `σ`-finite. -/
instance sigmaFinite_sLocalClassMeasure : SigmaFinite (sLocalClassMeasure K S) := by
  rw [sLocalClassMeasure_eq_map_equiv]
  exact (sLocalClassSplitSymmMeasEquiv K S).sigmaFinite_map

/-- `sLocalClassMeasure K S` is right-translation invariant on `J_{K, S}`. -/
instance isMulRightInvariant_sLocalClassMeasure :
    (sLocalClassMeasure K S).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have h : (· * g : SLocalIdeleClassGroup K S → SLocalIdeleClassGroup K S) = (g * ·) :=
      funext fun x ↦ mul_comm x g
    rw [h, map_mul_left_eq_self]

section ClassGroupIntegrability

variable {E : Type*} [NormedAddCommGroup E]

/-- Integrability on `(J_{K, S}, μ_{K, S})` in product coordinates on `J_{K, S}¹ × ℝ>0`. -/
theorem integrable_sLocalClassMeasure_iff_prod (F : SLocalIdeleClassGroup K S → E) :
    Integrable F (sLocalClassMeasure K S) ↔
      Integrable (fun p : SLocalNormOneClassGroup K S × ℝ≥0ˣ ↦
        F (sLocalNormOneInclusion K S p.1 * sLocalClassNormSection K S p.2))
        ((sLocalNormOneHaar K S).prod posRealHaar) := by
  rw [sLocalClassMeasure_eq_map_equiv]
  exact (sLocalClassSplitSymmMeasEquiv K S).measurableEmbedding.integrable_map_iff

/-- A function on `J_{K, S}` is integrable with respect to `sLocalClassMeasure K S` if it is
integrable on both `{g | |g| < T}` and `{g | T ≤ |g|}`. -/
theorem integrable_sLocalClassMeasure_of_norm_lt_and_ge {T : ℝ}
    {F : SLocalIdeleClassGroup K S → E}
    (hlt : IntegrableOn F {g | ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ) < T}
      (sLocalClassMeasure K S))
    (hge : IntegrableOn F {g | T ≤ ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)}
      (sLocalClassMeasure K S)) :
    Integrable F (sLocalClassMeasure K S) := by
  rw [← integrableOn_univ]
  have huniv : ({g : SLocalIdeleClassGroup K S | ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ) < T} ∪
      {g : SLocalIdeleClassGroup K S | T ≤ ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)}) =
      Set.univ := Set.ext fun g ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lt_or_ge _ _
  rw [← huniv]
  exact hlt.union hge

end ClassGroupIntegrability

section ClassGroupIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma preimage_splitSymm_norm_pred (P : ℝ → Prop) :
    sLocalClassSplitSymmMeasEquiv K S ⁻¹'
        {g : SLocalIdeleClassGroup K S | P ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)} =
      Set.univ ×ˢ {t : ℝ≥0ˣ | P ((t : ℝ≥0) : ℝ)} := by
  ext ⟨g₁, t⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
  change P (((sLocalIdeleClassNorm K S ((sLocalClassNormOneProdEquiv K S).symm (g₁, t)) : ℝ≥0) :
    ℝ)) ↔ P ((t : ℝ≥0) : ℝ)
  rw [sLocalIdeleClassNorm_sLocalClassNormOneProdEquiv_symm]

private lemma setIntegral_sLocalClassMeasure_norm_pred (P : ℝ → Prop)
    {F : SLocalIdeleClassGroup K S → E}
    (hF : IntegrableOn F {g | P ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)}
      (sLocalClassMeasure K S)) :
    ∫ g in {g | P ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)}, F g ∂(sLocalClassMeasure K S) =
      ∫ g₁, (∫ t in {t : ℝ≥0ˣ | P ((t : ℝ≥0) : ℝ)},
        F (sLocalNormOneInclusion K S g₁ * sLocalClassNormSection K S t) ∂posRealHaar)
        ∂(sLocalNormOneHaar K S) := by
  let e := sLocalClassSplitSymmMeasEquiv K S
  have hpre := preimage_splitSymm_norm_pred (K := K) (S := S) P
  have hprod : Integrable (fun p : SLocalNormOneClassGroup K S × ℝ≥0ˣ ↦
      F (sLocalNormOneInclusion K S p.1 * sLocalClassNormSection K S p.2))
      ((sLocalNormOneHaar K S).prod (posRealHaar.restrict {t : ℝ≥0ˣ | P ((t : ℝ≥0) : ℝ)})) := by
    rw [sLocalClassMeasure_eq_map_equiv, e.measurableEmbedding.integrableOn_map_iff, hpre,
      IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hF
    exact hF
  rw [sLocalClassMeasure_eq_map_equiv, setIntegral_map_equiv e F _, hpre, ← Measure.prod_restrict,
    Measure.restrict_univ]
  exact integral_prod _ hprod

private lemma integrableOn_sLocalClassMeasure_norm_pred_real_iff (P : ℝ → Prop) {I : Set ℝ}
    (hI : MeasurableSet I) {F : SLocalIdeleClassGroup K S → E}
    (hmeas : AEStronglyMeasurable F
      ((sLocalClassMeasure K S).restrict {g | P ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)}))
    (hint : ∀ G : ℝ≥0ˣ → E, IntegrableOn G {t | P ((t : ℝ≥0) : ℝ)} posRealHaar ↔
      IntegrableOn (fun x : ℝ ↦ x⁻¹ • G (posRealOfPos x)) I volume)
    (heq : ∀ G : ℝ≥0ˣ → ℝ,
      ∫ t in {t | P ((t : ℝ≥0) : ℝ)}, G t ∂posRealHaar = ∫ x in I, x⁻¹ • G (posRealOfPos x)) :
    IntegrableOn F {g | P ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)} (sLocalClassMeasure K S) ↔
      (∀ᵐ g₁ ∂(sLocalNormOneHaar K S),
        IntegrableOn (fun x : ℝ ↦
          x⁻¹ • F (sLocalNormOneInclusion K S g₁ * sLocalClassNormSection K S (posRealOfPos x)))
          I volume) ∧
      Integrable (fun g₁ : SLocalNormOneClassGroup K S ↦
        ∫ x in I,
          ‖F (sLocalNormOneInclusion K S g₁ * sLocalClassNormSection K S (posRealOfPos x))‖ * x⁻¹)
        (sLocalNormOneHaar K S) := by
  let e := sLocalClassSplitSymmMeasEquiv K S
  have hpre := preimage_splitSymm_norm_pred (K := K) (S := S) P
  have hmeas' : AEStronglyMeasurable (F ∘ e)
      ((sLocalNormOneHaar K S).prod (posRealHaar.restrict {t : ℝ≥0ˣ | P ((t : ℝ≥0) : ℝ)})) := by
    rw [sLocalClassMeasure_eq_map_equiv, e.measurableEmbedding.restrict_map, hpre,
      ← Measure.prod_restrict, Measure.restrict_univ] at hmeas
    exact hmeas.comp_measurable e.measurable
  rw [sLocalClassMeasure_eq_map_equiv, e.measurableEmbedding.integrableOn_map_iff, hpre,
    IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, integrable_prod_iff hmeas']
  refine and_congr (Filter.eventually_congr (Filter.Eventually.of_forall fun g₁ ↦ hint _)) ?_
  refine integrable_congr (Filter.Eventually.of_forall fun g₁ ↦ ?_)
  exact (heq _).trans (setIntegral_congr_fun hI fun x _ ↦ by rw [smul_eq_mul, mul_comm]; rfl)

/-- Fubini disintegration of an integral over `(J_{K, S}, μ_{K, S})` into an iterated integral over
`(J_{K, S}¹, μ_{K, S, 1})` and `((0, ∞), dx / x)`. -/
theorem integral_sLocalClassMeasure {F : SLocalIdeleClassGroup K S → E}
    (hF : Integrable F (sLocalClassMeasure K S)) :
    ∫ g, F g ∂(sLocalClassMeasure K S) =
      ∫ g₁, (∫ x in Set.Ioi (0 : ℝ),
        x⁻¹ • F (sLocalNormOneInclusion K S g₁ * sLocalClassNormSection K S (posRealOfPos x)))
        ∂(sLocalNormOneHaar K S) := by
  have hprod := (integrable_sLocalClassMeasure_iff_prod F).mp hF
  rw [sLocalClassMeasure_eq_map_equiv, integral_map_equiv (sLocalClassSplitSymmMeasEquiv K S) F]
  change ∫ p : SLocalNormOneClassGroup K S × ℝ≥0ˣ,
      F (sLocalNormOneInclusion K S p.1 * sLocalClassNormSection K S p.2)
      ∂((sLocalNormOneHaar K S).prod posRealHaar) = _
  rw [integral_prod _ hprod]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g₁ ↦ integral_posRealHaar _)

/-- Fubini disintegration of an integral over `{g ∈ J_{K, S} | T ≤ |g|}` for `T > 0`, reducing to
an iterated integral over `J_{K, S}¹` and `(T, ∞)` with weight `dx / x`. -/
theorem setIntegral_sLocalClassMeasure_norm_ge {T : ℝ} (hT : 0 < T)
    {F : SLocalIdeleClassGroup K S → E}
    (hF : IntegrableOn F {g | T ≤ ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)}
      (sLocalClassMeasure K S)) :
    ∫ g in {g | T ≤ ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)}, F g ∂(sLocalClassMeasure K S) =
      ∫ g₁, (∫ x in Set.Ioi T,
        x⁻¹ • F (sLocalNormOneInclusion K S g₁ * sLocalClassNormSection K S (posRealOfPos x)))
        ∂(sLocalNormOneHaar K S) := by
  rw [setIntegral_sLocalClassMeasure_norm_pred (T ≤ ·) hF]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g₁ ↦ setIntegral_posRealHaar_ge hT _)

/-- Fubini disintegration of an integral over `{g ∈ J_{K, S} | |g| < T}` for `T > 0`, reducing to
an iterated integral over `J_{K, S}¹` and `(0, T]` with weight `dx / x`. -/
theorem setIntegral_sLocalClassMeasure_norm_lt {T : ℝ} (hT : 0 < T)
    {F : SLocalIdeleClassGroup K S → E}
    (hF : IntegrableOn F {g | ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ) < T}
      (sLocalClassMeasure K S)) :
    ∫ g in {g | ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ) < T}, F g ∂(sLocalClassMeasure K S) =
      ∫ g₁, (∫ x in Set.Ioc 0 T,
        x⁻¹ • F (sLocalNormOneInclusion K S g₁ * sLocalClassNormSection K S (posRealOfPos x)))
        ∂(sLocalNormOneHaar K S) := by
  rw [setIntegral_sLocalClassMeasure_norm_pred (· < T) hF]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g₁ ↦ setIntegral_posRealHaar_lt hT _)

/-- Tonelli/Fubini criterion for integrability on `{g ∈ J_{K, S} | T ≤ |g|}` for `T > 0`. -/
theorem integrableOn_sLocalClassMeasure_norm_ge_iff {T : ℝ} (hT : 0 < T)
    {F : SLocalIdeleClassGroup K S → E}
    (hmeas : AEStronglyMeasurable F
      ((sLocalClassMeasure K S).restrict {g | T ≤ ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)})) :
    IntegrableOn F {g | T ≤ ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ)} (sLocalClassMeasure K S) ↔
      (∀ᵐ g₁ ∂(sLocalNormOneHaar K S),
        IntegrableOn (fun x : ℝ ↦
          x⁻¹ • F (sLocalNormOneInclusion K S g₁ * sLocalClassNormSection K S (posRealOfPos x)))
          (Set.Ioi T) volume) ∧
      Integrable (fun g₁ : SLocalNormOneClassGroup K S ↦
        ∫ x in Set.Ioi T,
          ‖F (sLocalNormOneInclusion K S g₁ * sLocalClassNormSection K S (posRealOfPos x))‖ * x⁻¹)
        (sLocalNormOneHaar K S) :=
  integrableOn_sLocalClassMeasure_norm_pred_real_iff (T ≤ ·) measurableSet_Ioi hmeas
    (integrableOn_posRealHaar_ge_iff hT) (setIntegral_posRealHaar_ge hT)

/-- Tonelli/Fubini criterion for integrability on `{g ∈ J_{K, S} | |g| < T}` for `T > 0`. -/
theorem integrableOn_sLocalClassMeasure_norm_lt_iff {T : ℝ} (hT : 0 < T)
    {F : SLocalIdeleClassGroup K S → E}
    (hmeas : AEStronglyMeasurable F
      ((sLocalClassMeasure K S).restrict {g | ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ) < T})) :
    IntegrableOn F {g | ((sLocalIdeleClassNorm K S g : ℝ≥0) : ℝ) < T} (sLocalClassMeasure K S) ↔
      (∀ᵐ g₁ ∂(sLocalNormOneHaar K S),
        IntegrableOn (fun x : ℝ ↦
          x⁻¹ • F (sLocalNormOneInclusion K S g₁ * sLocalClassNormSection K S (posRealOfPos x)))
          (Set.Ioc 0 T) volume) ∧
      Integrable (fun g₁ : SLocalNormOneClassGroup K S ↦
        ∫ x in Set.Ioc 0 T,
          ‖F (sLocalNormOneInclusion K S g₁ * sLocalClassNormSection K S (posRealOfPos x))‖ * x⁻¹)
        (sLocalNormOneHaar K S) :=
  integrableOn_sLocalClassMeasure_norm_pred_real_iff (· < T) measurableSet_Ioc hmeas
    (integrableOn_posRealHaar_lt_iff hT) (setIntegral_posRealHaar_lt hT)

end ClassGroupIntegrals

end ClassGroupMeasure

/-! ### Continuous characters of compact groups and `J_{K, S}¹` are unitary -/

section UnitaryCharacters

/-- Every continuous complex character `ω : G →ₜ* ℂˣ` of a compact group takes values on the unit
circle. -/
theorem norm_continuousMonoidHom_eq_one_of_compact {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (ω : G →ₜ* ℂˣ) (g : G) :
    ‖(ω g : ℂ)‖ = 1 := by
  by_contra hne
  have hpos : 0 < ‖(ω g : ℂ)‖ := norm_pos_iff.mpr (ω g).ne_zero
  have hex : ∃ h : G, 1 < ‖(ω h : ℂ)‖ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨g⁻¹, ?_⟩
      rw [map_inv, Units.val_inv_eq_inv_val, norm_inv]
      exact (one_lt_inv₀ hpos).mpr hlt
    · exact ⟨g, hgt⟩
  obtain ⟨h, hh⟩ := hex
  have hf : Continuous (fun x : G ↦ ‖(ω x : ℂ)‖) :=
    continuous_norm.comp (Units.continuous_val.comp ω.continuous)
  obtain ⟨M, hM⟩ := (Set.image_univ (f := fun x : G ↦ ‖(ω x : ℂ)‖) ▸
    (isCompact_univ.image hf)).bddAbove
  have hpow : ∀ n : ℕ, ‖(ω h : ℂ)‖ ^ n ≤ M := fun n ↦ by
    have hle := hM (show ‖(ω (h ^ n) : ℂ)‖ ∈ Set.range (fun x : G ↦ ‖(ω x : ℂ)‖) from ⟨h ^ n, rfl⟩)
    rwa [map_pow, Units.val_pow_eq_pow_val, norm_pow] at hle
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hh).eventually_gt_atTop M).exists
  exact not_lt_of_ge (hpow n) hn

variable {K : Type*} [Field K] [NumberField K]

/-- Every continuous complex character `ω : J_{K, S}¹ →ₜ* ℂˣ` of the compact norm-one `S`-local
idele class group is automatically unitary. -/
theorem norm_sLocalNormOneChar_eq_one {S : Finset (HeightOneSpectrum (𝓞 K))}
    (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ) (g : SLocalNormOneClassGroup K S) :
    ‖(ω g : ℂ)‖ = 1 :=
  norm_continuousMonoidHom_eq_one_of_compact ω g

end UnitaryCharacters

/-! ### Non-vacuity sanity check on `ℚ` with `S = ∅` -/

/-- On `K = ℚ` with `S = ∅`, the norm-one `S`-local idele class group `J_{ℚ, ∅}¹` is compact with
total Haar probability mass `1`, its trivial continuous character has norm `1` everywhere, and the
full `S`-local idele class group `J_{ℚ, ∅}` is nontrivial. -/
theorem rat_empty_classGroup_nonvacuity :
    CompactSpace (SLocalNormOneClassGroup ℚ ∅) ∧
      sLocalNormOneHaar ℚ ∅ Set.univ = 1 ∧
      (∀ g : SLocalNormOneClassGroup ℚ ∅,
        ‖((1 : SLocalNormOneClassGroup ℚ ∅ →ₜ* ℂˣ) g : ℂ)‖ = 1) ∧
      Nontrivial (SLocalIdeleClassGroup ℚ ∅) := by
  refine ⟨inferInstance, sLocalNormOneHaar_univ ∅,
    fun g ↦ norm_sLocalNormOneChar_eq_one 1 g, ?_⟩
  refine ⟨⟨sLocalClassNormSection ℚ ∅ 1, sLocalClassNormSection ℚ ∅ (Units.mk0 2 two_ne_zero),
    fun h ↦ ?_⟩⟩
  have hnorm := congrArg (fun c ↦ ((sLocalIdeleClassNorm ℚ ∅ c : ℝ≥0) : ℝ)) h
  simp only [sLocalIdeleClassNorm_sLocalClassNormSection, Units.val_one, NNReal.coe_one,
    Units.val_mk0, NNReal.coe_ofNat] at hnorm
  norm_num at hnorm

end NumberField.AdelicTheta.Sec243
