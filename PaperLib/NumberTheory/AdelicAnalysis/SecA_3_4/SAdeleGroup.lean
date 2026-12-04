/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.GlobalTamagawa
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.NumberTheory.NumberField.SUnits.Lattice
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# The `S`-adele ring, `S`-idele group, and `S`-idele class groups

For a number field `F` and a finite set `S` of finite places of `F`, this module formalizes
the `S`-adele ring `𝔸_{F,S} = F_∞ × ∏_{v ∈ S} F_v`, the discrete cocompact lattice of
`S`-integers `O_{F,S}`, the `S`-idele group `GL₁(𝔸_{F,S}) = 𝔸_{F,S}ˣ`, the `S`-idele norm
and its norm-one subgroup `GL₁(𝔸_{F,S})¹`, and the `S`-idele class groups `C_{F,S}` and
`C_{F,S}¹`.

## Main declarations

### `S`-adele ring and `S`-integers
* `AdelicAnalysis.SAdeleRing`: the `S`-adele ring `F_∞ × ∏_{v ∈ S} F_v`.
* `AdelicAnalysis.sAdeleAlgebraMap`: the diagonal ring embedding `F →+* 𝔸_{F,S}` and its
  injectivity (`sAdeleAlgebraMap_injective`).
* `AdelicAnalysis.sIntegerAddSubgroup`: the additive subgroup of `S`-integers inside `𝔸_{F,S}`,
  shown discrete (`discreteTopology_sIntegerAddSubgroup`) and closed
  (`isClosed_sIntegerAddSubgroup`).
* `AdelicAnalysis.sAdeleFundamentalDomain` and
  `AdelicAnalysis.isAddFundamentalDomain_sAdeleFundamentalDomain`: explicit measurable
  fundamental domain for `O_{F,S}` acting on `𝔸_{F,S}` (unified via transparent alias with
  `NumberField.AdelicTamagawa.sAdeleFundamentalDomain`).
* `AdelicAnalysis.compactSpace_sAdeleQuotient`: compactness of `𝔸_{F,S} / O_{F,S}`.

### `S`-idele group and `S`-idele class groups
* `AdelicAnalysis.SIdeleGroup`: the `S`-idele group `(𝔸_{F,S})ˣ` and its product equivalence
  `AdelicAnalysis.sIdeleProdEquiv`.
* `AdelicAnalysis.sIdeleNorm`: the continuous `S`-idele norm `SIdeleGroup F S →* ℝ≥0ˣ`, its
  continuous section `AdelicAnalysis.sIdeleNormSection`, and norm-one kernel
  `AdelicAnalysis.sIdeleNormOne`.
* `AdelicAnalysis.sIdeleNormOneProdEquiv`, `AdelicAnalysis.sIdeleQuotientNormOneEquiv`:
  topological group splitting `GL₁(𝔸_{F,S}) ≃ₜ* GL₁(𝔸_{F,S})¹ × ℝ>0` and quotient
  identification `GL₁(𝔸_{F,S}) / GL₁(𝔸_{F,S})¹ ≃ₜ* ℝ>0`.
* `AdelicAnalysis.sUnitEmbedding`, `AdelicAnalysis.sUnitSubgroup`,
  `AdelicAnalysis.sUnitSubgroupNormOne`: embedding of the `S`-units `O_{F,S}ˣ` as a discrete
  subgroup of `GL₁(𝔸_{F,S})¹`.
* `AdelicAnalysis.SIdeleClassGroup`, `AdelicAnalysis.SIdeleClassGroupNormOne`: the `S`-idele
  class groups `C_{F,S}` and `C_{F,S}¹`, with compactness of `C_{F,S}¹`
  (`compactSpace_sIdeleClassGroupNormOne`) and the topological splitting
  `AdelicAnalysis.sIdeleClassNormOneProdEquiv`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  MeasureTheory TauCeti.GlobalNumberFields Topology
open scoped NNReal

namespace AdelicAnalysis

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-! ### Part 1: The `S`-adele ring and `S`-integers -/

/-- The `S`-adele ring `𝔸_{F,S} = F_∞ × ∏_{v ∈ S} F_v` for a number field `F` and a finite
set `S` of finite places of `F`. -/
abbrev SAdeleRing : Type _ :=
  InfiniteAdeleRing F × ((v : S) → v.1.adicCompletion F)

/-- Each finite-place completion of a number field has finite residue field. -/
instance instFiniteQuotientHeightOneSpectrum (v : HeightOneSpectrum (𝓞 F)) :
    Finite (𝓞 F ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- Each `v`-adic completion of a number field is a nonarchimedean local field. -/
instance instIsNonarchimedeanLocalFieldAdicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    IsNonarchimedeanLocalField (v.adicCompletion F) :=
  HeightOneSpectrum.isNonarchimedeanLocalField_adicCompletion v

/-- Each `v`-adic completion of a number field is second countable. -/
instance instSecondCountableTopologyAdicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    SecondCountableTopology (v.adicCompletion F) :=
  inferInstance

/-- Each `v`-adic completion of a number field is locally compact. -/
instance instLocallyCompactSpaceAdicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    LocallyCompactSpace (v.adicCompletion F) :=
  inferInstance

/-- Each `v`-adic completion of a number field is Hausdorff. -/
instance instT2SpaceAdicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    T2Space (v.adicCompletion F) :=
  inferInstance

/-- Each infinite-place completion of a number field is second countable. -/
instance instSecondCountableTopologyInfiniteCompletion (w : InfinitePlace F) :
    SecondCountableTopology w.Completion := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
      hw).toHomeomorph.secondCountableTopology
  · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      hw).toHomeomorph.secondCountableTopology

/-- The infinite adele ring of a number field is second countable. -/
instance instSecondCountableTopologyInfiniteAdeleRing :
    SecondCountableTopology (InfiniteAdeleRing F) :=
  (InfiniteAdeleRing.homeomorphMixedSpace F).secondCountableTopology

/-- The `S`-adele ring is locally compact. -/
instance instLocallyCompactSpaceSAdeleRing : LocallyCompactSpace (SAdeleRing F S) :=
  inferInstance

/-- The `S`-adele ring is Hausdorff. -/
instance instT2SpaceSAdeleRing : T2Space (SAdeleRing F S) :=
  inferInstance

/-- The `S`-adele ring is second countable. -/
instance instSecondCountableTopologySAdeleRing : SecondCountableTopology (SAdeleRing F S) :=
  inferInstance

/-- The Borel measurable space structure on an infinite-place completion of a number field. -/
instance instMeasurableSpaceInfiniteCompletion (w : InfinitePlace F) :
    MeasurableSpace w.Completion :=
  borel w.Completion

/-- Each infinite-place completion carries its Borel `σ`-algebra. -/
instance instBorelSpaceInfiniteCompletion (w : InfinitePlace F) :
    BorelSpace w.Completion :=
  ⟨rfl⟩

/-- The Borel measurable space on `InfiniteAdeleRing F` (matching `MeasurableSpace.pi`). -/
instance instMeasurableSpaceInfiniteAdeleRing : MeasurableSpace (InfiniteAdeleRing F) :=
  MeasurableSpace.pi

/-- The infinite adele ring carries its Borel `σ`-algebra. -/
instance instBorelSpaceInfiniteAdeleRing : BorelSpace (InfiniteAdeleRing F) :=
  inferInstanceAs <| BorelSpace ((w : InfinitePlace F) → w.Completion)

/-- The Borel measurable space structure on a `v`-adic completion of a number field. -/
instance instMeasurableSpaceAdicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) :=
  borel (v.adicCompletion F)

/-- Each `v`-adic completion carries its Borel `σ`-algebra. -/
instance instBorelSpaceAdicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) :=
  ⟨rfl⟩

/-- Each infinite-place unit group `w.Completionˣ` carries its Borel `σ`-algebra. -/
instance instBorelSpaceInfiniteCompletionUnits (w : InfinitePlace F) :
    BorelSpace w.Completionˣ := by
  have hval : IsOpenEmbedding (Units.val : w.Completionˣ → w.Completion) :=
    IsOpenUnits.isOpenEmbedding_unitsVal
  refine ⟨?_⟩
  change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace w.Completion) =
    borel w.Completionˣ
  rw [BorelSpace.measurable_eq (α := w.Completion), ← borel_comap, ← hval.isInducing.eq_induced]

/-- Each finite-place unit group `(v.adicCompletion F)ˣ` carries its Borel `σ`-algebra. -/
instance instBorelSpaceAdicCompletionUnits (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F)ˣ := by
  have hval : IsOpenEmbedding (Units.val : (v.adicCompletion F)ˣ → v.adicCompletion F) :=
    IsOpenUnits.isOpenEmbedding_unitsVal
  refine ⟨?_⟩
  change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace (v.adicCompletion F)) =
    borel (v.adicCompletion F)ˣ
  rw [BorelSpace.measurable_eq (α := v.adicCompletion F), ← borel_comap,
    ← hval.isInducing.eq_induced]

/-- Each infinite-place unit group `w.Completionˣ` is second countable. -/
instance instSecondCountableTopologyInfiniteCompletionUnits (w : InfinitePlace F) :
    SecondCountableTopology w.Completionˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

/-- Each infinite-place unit group `w.Completionˣ` is locally compact. -/
instance instLocallyCompactSpaceInfiniteCompletionUnits (w : InfinitePlace F) :
    LocallyCompactSpace w.Completionˣ :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).locallyCompactSpace

/-- Each infinite-place unit group `w.Completionˣ` is Hausdorff. -/
instance instT2SpaceInfiniteCompletionUnits (w : InfinitePlace F) :
    T2Space w.Completionˣ :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).isEmbedding.t2Space

/-- Each finite-place unit group `(v.adicCompletion F)ˣ` is locally compact. -/
instance instLocallyCompactSpaceAdicCompletionUnits (v : HeightOneSpectrum (𝓞 F)) :
    LocallyCompactSpace (v.adicCompletion F)ˣ :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := v.adicCompletion F)).locallyCompactSpace

/-- Each finite-place unit group `(v.adicCompletion F)ˣ` is Hausdorff. -/
instance instT2SpaceAdicCompletionUnits (v : HeightOneSpectrum (𝓞 F)) :
    T2Space (v.adicCompletion F)ˣ :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := v.adicCompletion F)).isEmbedding.t2Space

/-- The `S`-adele ring carries its Borel `σ`-algebra. -/
instance instBorelSpaceSAdeleRing : BorelSpace (SAdeleRing F S) :=
  inferInstance

/-- The diagonal ring homomorphism `F →+* 𝔸_{F,S}` sending `x` to its images in `F_∞` and
in `F_v` for every `v ∈ S`. -/
def sAdeleAlgebraMap : F →+* SAdeleRing F S :=
  RingHom.prod (algebraMap F (InfiniteAdeleRing F))
    (RingHom.pi fun v : S ↦ algebraMap F (v.1.adicCompletion F))

@[simp]
theorem sAdeleAlgebraMap_fst (x : F) :
    (sAdeleAlgebraMap F S x).1 = algebraMap F (InfiniteAdeleRing F) x := by
  rw [sAdeleAlgebraMap]
  rfl

@[simp]
theorem sAdeleAlgebraMap_snd (x : F) (v : S) :
    (sAdeleAlgebraMap F S x).2 v = algebraMap F (v.1.adicCompletion F) x := by
  rw [sAdeleAlgebraMap]
  rfl

/-- The diagonal embedding `F →+* 𝔸_{F,S}` is injective. -/
theorem sAdeleAlgebraMap_injective : Function.Injective (sAdeleAlgebraMap F S) :=
  fun _ _ h ↦ (algebraMap F (InfiniteAdeleRing F)).injective <| by
    have := congrArg Prod.fst h
    rwa [sAdeleAlgebraMap_fst, sAdeleAlgebraMap_fst] at this

/-- The additive subgroup of `S`-integers embedded diagonally into the `S`-adele ring `𝔸_{F,S}`. -/
def sIntegerAddSubgroup : AddSubgroup (SAdeleRing F S) :=
  (((S : Set (HeightOneSpectrum (𝓞 F))).integer F).toSubring.toAddSubgroup).map
    (sAdeleAlgebraMap F S).toAddMonoidHom

/-- Membership in `sIntegerAddSubgroup F S`. -/
theorem mem_sIntegerAddSubgroup_iff {a : SAdeleRing F S} :
    a ∈ sIntegerAddSubgroup F S ↔
      ∃ x ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F, sAdeleAlgebraMap F S x = a := by
  rw [sIntegerAddSubgroup, AddSubgroup.mem_map]
  rfl

/-- An `S`-integer whose image in `𝔸_{F,S}` has norm `< 1` at every infinite place and is
integral at every `v ∈ S` is zero. -/
private lemma eq_zero_of_mem_sInteger_of_norm_lt_one {x : F}
    (hxS : x ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F)
    (hinf : ∀ w : InfinitePlace F, ‖algebraMap F (InfiniteAdeleRing F) x w‖ < 1)
    (hfin : ∀ v : S, algebraMap F (v.1.adicCompletion F) x ∈ v.1.adicCompletionIntegers F) :
    x = 0 := by
  have hall : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≤ 1 := by
    intro v
    by_cases hv : v ∈ S
    · have h := hfin ⟨v, hv⟩
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        Algebra.algebraMap_self_apply] at h
      exact h
    · exact hxS v hv
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F x hall
  have hlt (w : InfinitePlace F) : w (algebraMap (𝓞 F) F a) < 1 := by
    have hw := hinf w
    rw [InfiniteAdeleRing.algebraMap_apply, AbsoluteValue.Completion.norm_coe,
      WithAbs.ofAbs_toAbs, ← InfinitePlace.coe_apply] at hw
    exact hw
  by_contra ha
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (hlt w).not_ge <| InfinitePlace.one_le_of_lt_one (by simpa using ha) fun z _ ↦ hlt z

/-- The `S`-integers form a discrete additive subgroup of the `S`-adele ring `𝔸_{F,S}`. -/
instance discreteTopology_sIntegerAddSubgroup :
    DiscreteTopology (sIntegerAddSubgroup F S) := by
  let U : Set (SAdeleRing F S) :=
    (⋂ w : InfinitePlace F, {a : SAdeleRing F S | ‖a.1 w‖ < 1}) ∩
      (⋂ v : S, {a : SAdeleRing F S | a.2 v ∈ v.1.adicCompletionIntegers F})
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_iInter_of_finite fun w ↦ isOpen_lt
        (continuous_norm.comp ((continuous_apply w).comp continuous_fst)) continuous_const
    · refine isOpen_iInter_of_finite fun v ↦ ?_
      have hv_open : IsOpen (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) := by
        have h : (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) =
            {z : v.1.adicCompletion F | Valued.v z ≤ 1} :=
          Set.ext fun _ ↦ HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v.1
        rw [h]
        exact v.1.isOpen_setOf_valued_le (K := F) one_ne_zero
      exact hv_open.preimage ((continuous_apply v).comp continuous_snd)
  rw [discreteTopology_iff_isOpen_singleton_zero]
  convert hU.preimage continuous_subtype_val
  ext ⟨a, ha⟩
  obtain ⟨x, hxS, rfl⟩ := (mem_sIntegerAddSubgroup_iff F S).mp ha
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq, U, sAdeleAlgebraMap_fst, sAdeleAlgebraMap_snd]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx0 : x = 0 := (sAdeleAlgebraMap_injective F S) <| by
      simpa using congrArg Subtype.val h
    subst hx0
    refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
    · rw [map_zero]
      change ‖(0 : w.Completion)‖ < 1
      simp
    · rw [map_zero]
      exact zero_mem _
  · have hx0 : x = 0 := eq_zero_of_mem_sInteger_of_norm_lt_one F S hxS h.1 h.2
    subst hx0
    apply Subtype.ext
    simp

/-- The `S`-integers form a closed additive subgroup of the `S`-adele ring `𝔸_{F,S}`. -/
theorem isClosed_sIntegerAddSubgroup :
    IsClosed (sIntegerAddSubgroup F S : Set (SAdeleRing F S)) :=
  AddSubgroup.isClosed_of_discreteTopology

/-- The additive quotient `𝔸_{F,S} / O_{F,S}` is Hausdorff. -/
instance t2Space_sAdeleQuotient : T2Space (SAdeleRing F S ⧸ sIntegerAddSubgroup F S) := by
  have : IsClosed (sIntegerAddSubgroup F S : Set (SAdeleRing F S)) :=
    isClosed_sIntegerAddSubgroup F S
  infer_instance

/-- The additive quotient `𝔸_{F,S} / O_{F,S}` is locally compact. -/
instance locallyCompactSpace_sAdeleQuotient :
    LocallyCompactSpace (SAdeleRing F S ⧸ sIntegerAddSubgroup F S) :=
  inferInstance

/-- The additive quotient `𝔸_{F,S} / O_{F,S}` is second countable. -/
instance secondCountableTopology_sAdeleQuotient :
    SecondCountableTopology (SAdeleRing F S ⧸ sIntegerAddSubgroup F S) :=
  inferInstance

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Explicit measurable fundamental domain for the diagonal action of `O_{F,S}` on `𝔸_{F,S}`:
the product of the Minkowski fundamental domain in `F_∞` and the local integer rings `𝒪_v`
for `v ∈ S`. Transparent compatibility alias for
`NumberField.AdelicTamagawa.sAdeleFundamentalDomain`. -/
abbrev sAdeleFundamentalDomain : Set (SAdeleRing F S) :=
  NumberField.AdelicTamagawa.sAdeleFundamentalDomain F S

section FundamentalDomainDef

attribute [local instance] Classical.propDecidable

/-- Definitional product formula for `sAdeleFundamentalDomain`. -/
theorem sAdeleFundamentalDomain_def :
    sAdeleFundamentalDomain F S =
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm ''
          ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)) ×ˢ
        (Set.univ.pi fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) := by
  rw [sAdeleFundamentalDomain, NumberField.AdelicTamagawa.sAdeleFundamentalDomain_def]
  congr 1
  ext z
  rw [NumberField.AdelicTamagawa.mem_infiniteFundamentalDomain_iff,
    InfiniteAdeleRing.homeomorphMixedSpace_apply, Set.mem_image]
  exact ⟨fun hz ↦ ⟨_, hz, RingEquiv.symm_apply_apply _ z⟩,
    fun ⟨y, hy, hyz⟩ ↦ by rw [← hyz, RingEquiv.apply_symm_apply]; exact hy⟩

end FundamentalDomainDef

/-- Agreement of the `S`-integer additive subgroup in `AdelicAnalysis` with the canonical
`NumberField.AdelicTamagawa.sIntegerSubgroup`. -/
private lemma sIntegerAddSubgroup_eq_sIntegerSubgroup :
    sIntegerAddSubgroup F S = NumberField.AdelicTamagawa.sIntegerSubgroup F S := by
  have hmap : sAdeleAlgebraMap F S = NumberField.AdelicTamagawa.sAdeleRingAlgebraMap F S :=
    RingHom.ext fun x ↦ Prod.ext (sAdeleAlgebraMap_fst F S x)
      (funext fun v ↦ sAdeleAlgebraMap_snd F S x v)
  ext a
  rw [mem_sIntegerAddSubgroup_iff, NumberField.AdelicTamagawa.mem_sIntegerSubgroup_iff, hmap]

/-- `sAdeleFundamentalDomain F S` is an additive fundamental domain for the right action of
`sIntegerAddSubgroup F S` on `SAdeleRing F S` with respect to any measure `ν`. -/
theorem isAddFundamentalDomain_sAdeleFundamentalDomain (ν : Measure (SAdeleRing F S)) :
    IsAddFundamentalDomain (sIntegerAddSubgroup F S).op (sAdeleFundamentalDomain F S) ν := by
  rw [sIntegerAddSubgroup_eq_sIntegerSubgroup F S]
  exact NumberField.AdelicTamagawa.isAddFundamentalDomain_sAdeleFundamentalDomain F S ν

/-- The additive `S`-adele quotient `𝔸_{F,S} / O_{F,S}` is compact. -/
instance compactSpace_sAdeleQuotient :
    CompactSpace (SAdeleRing F S ⧸ sIntegerAddSubgroup F S) := by
  rw [sIntegerAddSubgroup_eq_sIntegerSubgroup F S]
  exact NumberField.AdelicTamagawa.compactSpace_quotient_sIntegerSubgroup F S

/-! ### Part 2: The `S`-idele group, norm-one subgroup, and `S`-idele class groups -/

/-- The `S`-idele group `GL₁(𝔸_{F,S}) = (𝔸_{F,S})ˣ` for a number field `F` and finite set `S`
of finite places. -/
abbrev SIdeleGroup : Type _ :=
  (SAdeleRing F S)ˣ

/-- Topological group isomorphism decomposing `GL₁(𝔸_{F,S})` into the product of local unit
groups `(∏_{w ∣ ∞} F_wˣ) × (∏_{v ∈ S} F_vˣ)`. -/
def sIdeleProdEquiv :
    SIdeleGroup F S ≃ₜ*
      ((w : InfinitePlace F) → w.Completionˣ) × ((v : S) → (v.1.adicCompletion F)ˣ) where
  toMulEquiv := MulEquiv.prodUnits.trans (MulEquiv.prodCongr MulEquiv.piUnits MulEquiv.piUnits)
  continuous_toFun :=
    (ContinuousMulEquiv.piUnits.continuous.prodMap ContinuousMulEquiv.piUnits.continuous).comp
      Homeomorph.prodUnits.continuous
  continuous_invFun :=
    Homeomorph.prodUnits.symm.continuous.comp
      (ContinuousMulEquiv.piUnits.symm.continuous.prodMap
        ContinuousMulEquiv.piUnits.symm.continuous)

@[simp]
theorem coe_sIdeleProdEquiv_fst (x : SIdeleGroup F S) (w : InfinitePlace F) :
    ((sIdeleProdEquiv F S x).1 w : w.Completion) = (x : SAdeleRing F S).1 w := by
  rw [sIdeleProdEquiv]
  rfl

@[simp]
theorem coe_sIdeleProdEquiv_snd (x : SIdeleGroup F S) (v : S) :
    ((sIdeleProdEquiv F S x).2 v : v.1.adicCompletion F) = (x : SAdeleRing F S).2 v := by
  rw [sIdeleProdEquiv]
  rfl

/-- The `S`-idele group is locally compact. -/
instance instLocallyCompactSpaceSIdeleGroup : LocallyCompactSpace (SIdeleGroup F S) :=
  inferInstance

/-- The `S`-idele group is Hausdorff. -/
instance instT2SpaceSIdeleGroup : T2Space (SIdeleGroup F S) :=
  inferInstance

/-- The `S`-idele group is second countable. -/
instance instSecondCountableTopologySIdeleGroup : SecondCountableTopology (SIdeleGroup F S) := by
  have h : SecondCountableTopology (SAdeleRing F S)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact (Units.isClosedEmbedding_embedProduct
    (α := SAdeleRing F S)).isEmbedding.secondCountableTopology

/-- The `S`-idele group carries its Borel `σ`-algebra. -/
instance instBorelSpaceSIdeleGroup : BorelSpace (SIdeleGroup F S) := by
  have h1 : IsOpenEmbedding (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F) := by
    have hcomp := (IsOpenEmbedding.piMap
      (f := fun w : InfinitePlace F ↦ (Units.val : w.Completionˣ → w.Completion))
      (fun _ ↦ Units.isOpenEmbedding_val)).comp
      (ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace F ↦ w.Completion)).isOpenEmbedding
    exact hcomp
  have h2 : IsOpenEmbedding
      (Units.val : ((v : S) → v.1.adicCompletion F)ˣ → ((v : S) → v.1.adicCompletion F)) := by
    have hcomp := (IsOpenEmbedding.piMap
      (f := fun v : S ↦ (Units.val : (v.1.adicCompletion F)ˣ → v.1.adicCompletion F))
      (fun _ ↦ Units.isOpenEmbedding_val)).comp
      (ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.1.adicCompletion F)).isOpenEmbedding
    exact hcomp
  have hval : IsOpenEmbedding (Units.val : SIdeleGroup F S → SAdeleRing F S) :=
    (h1.prodMap h2).comp (Homeomorph.prodUnits (α := InfiniteAdeleRing F)
      (β := (v : S) → v.1.adicCompletion F)).isOpenEmbedding
  refine ⟨?_⟩
  change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace (SAdeleRing F S)) =
    borel (SIdeleGroup F S)
  rw [BorelSpace.measurable_eq (α := SAdeleRing F S), ← borel_comap, ← hval.isInducing.eq_induced]

/-! #### The `S`-idele norm and its section -/

/-- Auxiliary real-valued `S`-idele norm. -/
private def sIdeleNormAux (x : SIdeleGroup F S) : ℝ :=
  (∏ w : InfinitePlace F, completionNormalizedAbsValue w ((x : SAdeleRing F S).1 w)) *
    ∏ v : S, ‖(x : SAdeleRing F S).2 v‖

private lemma sIdeleNormAux_nonneg (x : SIdeleGroup F S) : 0 ≤ sIdeleNormAux F S x :=
  mul_nonneg
    (Finset.prod_nonneg fun w _ ↦ by simp [completionNormalizedAbsValue_apply])
    (Finset.prod_nonneg fun v _ ↦ norm_nonneg _)

private lemma sIdeleNormAux_one : sIdeleNormAux F S 1 = 1 := by
  have hinf : ∏ w : InfinitePlace F,
      completionNormalizedAbsValue w (((1 : SIdeleGroup F S) : SAdeleRing F S).1 w) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by
      change completionNormalizedAbsValue w 1 = 1
      exact map_one _
  have hfin : ∏ v : S, ‖((1 : SIdeleGroup F S) : SAdeleRing F S).2 v‖ = 1 :=
    Finset.prod_eq_one fun v _ ↦ by
      change ‖(1 : v.1.adicCompletion F)‖ = 1
      exact norm_one
  rw [sIdeleNormAux, hinf, hfin, mul_one]

private lemma sIdeleNormAux_mul (x y : SIdeleGroup F S) :
    sIdeleNormAux F S (x * y) = sIdeleNormAux F S x * sIdeleNormAux F S y := by
  have hinf : ∏ w : InfinitePlace F,
      completionNormalizedAbsValue w (((x * y : SIdeleGroup F S) : SAdeleRing F S).1 w) =
      (∏ w : InfinitePlace F, completionNormalizedAbsValue w ((x : SAdeleRing F S).1 w)) *
        ∏ w : InfinitePlace F, completionNormalizedAbsValue w ((y : SAdeleRing F S).1 w) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    change completionNormalizedAbsValue w ((x : SAdeleRing F S).1 w * (y : SAdeleRing F S).1 w) = _
    exact map_mul _ _ _
  have hfin : ∏ v : S, ‖((x * y : SIdeleGroup F S) : SAdeleRing F S).2 v‖ =
      (∏ v : S, ‖(x : SAdeleRing F S).2 v‖) * ∏ v : S, ‖(y : SAdeleRing F S).2 v‖ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    change ‖(x : SAdeleRing F S).2 v * (y : SAdeleRing F S).2 v‖ = _
    exact norm_mul _ _
  rw [sIdeleNormAux, hinf, hfin, sIdeleNormAux, sIdeleNormAux]
  ring

/-- The `S`-idele norm `‖·‖_S : GL₁(𝔸_{F,S}) →* ℝ≥0ˣ`, given by the product of the normalized
local absolute values over all infinite places and all finite places `v ∈ S`. -/
def sIdeleNorm : SIdeleGroup F S →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun x := (sIdeleNormAux F S x).toNNReal
      map_one' := by rw [sIdeleNormAux_one, Real.toNNReal_one]
      map_mul' x y := by
        rw [sIdeleNormAux_mul, Real.toNNReal_mul (sIdeleNormAux_nonneg F S x)] }

/-- Explicit formula for the `S`-idele norm as a real number. -/
theorem coe_sIdeleNorm (x : SIdeleGroup F S) :
    ((sIdeleNorm F S x : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace F, completionNormalizedAbsValue w ((x : SAdeleRing F S).1 w)) *
        ∏ v : S, ‖(x : SAdeleRing F S).2 v‖ :=
  Real.coe_toNNReal _ (sIdeleNormAux_nonneg F S x)

/-- The `S`-idele norm is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleNorm : Continuous (sIdeleNorm F S) := by
  have haux : Continuous (sIdeleNormAux F S) := by
    refine Continuous.mul ?_ ?_
    · exact continuous_finsetProd _ fun w _ ↦
        (continuous_completionNormalizedAbsValue w).comp
          (((continuous_apply w).comp continuous_fst).comp Units.continuous_val)
    · exact continuous_finsetProd _ fun v _ ↦
        continuous_norm.comp (((continuous_apply v).comp continuous_snd).comp Units.continuous_val)
  have h : Continuous fun x : SIdeleGroup F S ↦ (sIdeleNorm F S x : ℝ≥0) :=
    continuous_real_toNNReal.comp haux
  exact Units.continuous_iff.mpr ⟨h, (h.comp continuous_inv).congr fun x ↦ by simp⟩

/-- The embedding of the units of an infinite-place completion into the `S`-idele group,
putting `1` at all other places. -/
def sIdeleOfCompletion (w : InfinitePlace F) : w.Completionˣ →ₜ* SIdeleGroup F S where
  toMonoidHom := Units.map (MonoidHom.prod (InfiniteAdeleRing.ofCompletion w) 1)
  continuous_toFun :=
    ((InfiniteAdeleRing.continuous_ofCompletion F w).prodMk continuous_const).units_map _

@[simp]
theorem coe_sIdeleOfCompletion_fst_self (w : InfinitePlace F) (u : w.Completionˣ) :
    ((sIdeleOfCompletion F S w u : SAdeleRing F S).1 w) = (u : w.Completion) := by
  classical
  rw [sIdeleOfCompletion]
  change InfiniteAdeleRing.ofCompletion w (u : w.Completion) w = (u : w.Completion)
  rw [InfiniteAdeleRing.ofCompletion_apply]
  exact Pi.mulSingle_eq_same w (u : w.Completion)

@[simp]
theorem coe_sIdeleOfCompletion_fst_ne {w w' : InfinitePlace F} (h : w' ≠ w)
    (u : w.Completionˣ) :
    ((sIdeleOfCompletion F S w u : SAdeleRing F S).1 w') = 1 := by
  classical
  rw [sIdeleOfCompletion]
  change InfiniteAdeleRing.ofCompletion w (u : w.Completion) w' = 1
  rw [InfiniteAdeleRing.ofCompletion_apply]
  exact Pi.mulSingle_eq_of_ne h (u : w.Completion)

@[simp]
theorem coe_sIdeleOfCompletion_snd (w : InfinitePlace F) (u : w.Completionˣ) (v : S) :
    ((sIdeleOfCompletion F S w u : SAdeleRing F S).2 v) = 1 := by
  rw [sIdeleOfCompletion]
  rfl

/-- Continuous homomorphic section `ℝ≥0ˣ →ₜ* GL₁(𝔸_{F,S})` of the `S`-idele norm at an
infinite place `w`, placing `t ^ (1 / m_w)` at `w` and `1` at all other places. -/
def sIdeleNormSection (w : InfinitePlace F) : ℝ≥0ˣ →ₜ* SIdeleGroup F S :=
  (sIdeleOfCompletion F S w).comp (completionNormSection w)

/-- Evaluation of `sIdeleNormSection F S w` via `sIdeleOfCompletion`. -/
theorem sIdeleNormSection_apply (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleNormSection F S w t = sIdeleOfCompletion F S w (completionNormSection w t) := by
  rw [sIdeleNormSection]
  rfl

/-- The section `sIdeleNormSection F S w` is a right inverse to `sIdeleNorm F S`. -/
@[simp]
theorem sIdeleNorm_sIdeleNormSection (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleNorm F S (sIdeleNormSection F S w t) = t := by
  classical
  apply Units.ext
  apply NNReal.eq
  rw [coe_sIdeleNorm, sIdeleNormSection_apply]
  have hfin : ∏ v : S,
      ‖(sIdeleOfCompletion F S w (completionNormSection w t) : SAdeleRing F S).2 v‖ = 1 :=
    Finset.prod_eq_one fun v _ ↦ by rw [coe_sIdeleOfCompletion_snd, norm_one]
  rw [hfin, mul_one]
  rw [Finset.prod_eq_single w
    (fun w' _ hw' ↦ by rw [coe_sIdeleOfCompletion_fst_ne F S hw', map_one])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [coe_sIdeleOfCompletion_fst_self, completionNormalizedAbsValue_completionNormSection]

/-- The `S`-idele norm is surjective onto `ℝ≥0ˣ`. -/
theorem sIdeleNorm_surjective : Function.Surjective (sIdeleNorm F S) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact Function.RightInverse.surjective (sIdeleNorm_sIdeleNormSection F S w)

/-- The `S`-idele norm is an open quotient map. -/
theorem isOpenQuotientMap_sIdeleNorm : IsOpenQuotientMap (sIdeleNorm F S) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_inverse (sIdeleNormSection F S w).continuous (continuous_sIdeleNorm F S)
      (sIdeleNorm_sIdeleNormSection F S w)

/-! #### The norm-one `S`-ideles `GL₁(𝔸_{F,S})¹` -/

/-- The subgroup `GL₁(𝔸_{F,S})¹` of norm-one `S`-ideles: the kernel of `sIdeleNorm F S`. -/
abbrev sIdeleNormOne : Subgroup (SIdeleGroup F S) :=
  (sIdeleNorm F S).ker

theorem mem_sIdeleNormOne_iff {x : SIdeleGroup F S} :
    x ∈ sIdeleNormOne F S ↔ sIdeleNorm F S x = 1 :=
  MonoidHom.mem_ker

/-- `GL₁(𝔸_{F,S})¹` is a closed subgroup of `GL₁(𝔸_{F,S})`. -/
theorem isClosed_sIdeleNormOne :
    IsClosed (sIdeleNormOne F S : Set (SIdeleGroup F S)) :=
  isClosed_singleton.preimage (continuous_sIdeleNorm F S)

/-- `GL₁(𝔸_{F,S})¹` is locally compact. -/
instance instLocallyCompactSpaceSIdeleNormOne : LocallyCompactSpace (sIdeleNormOne F S) :=
  (isClosed_sIdeleNormOne F S).locallyCompactSpace

/-- `GL₁(𝔸_{F,S})¹` is second countable. -/
instance instSecondCountableTopologySIdeleNormOne :
    SecondCountableTopology (sIdeleNormOne F S) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- Topological group splitting `GL₁(𝔸_{F,S}) ≃ₜ* GL₁(𝔸_{F,S})¹ × ℝ≥0ˣ` determined by an
infinite place `w`. -/
def sIdeleNormOneProdEquiv (w : InfinitePlace F) :
    SIdeleGroup F S ≃ₜ* sIdeleNormOne F S × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse
    ⟨sIdeleNorm F S, continuous_sIdeleNorm F S⟩
    (sIdeleNormSection F S w)
    (sIdeleNorm_sIdeleNormSection F S w)
    (fun _ ↦ mem_sIdeleNormOne_iff F S)

@[simp]
theorem coe_sIdeleNormOneProdEquiv_fst (w : InfinitePlace F) (x : SIdeleGroup F S) :
    ((sIdeleNormOneProdEquiv F S w x).1 : SIdeleGroup F S) =
      x * (sIdeleNormSection F S w (sIdeleNorm F S x))⁻¹ := by
  rw [sIdeleNormOneProdEquiv, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]
  rfl

@[simp]
theorem sIdeleNormOneProdEquiv_snd (w : InfinitePlace F) (x : SIdeleGroup F S) :
    (sIdeleNormOneProdEquiv F S w x).2 = sIdeleNorm F S x := by
  rw [sIdeleNormOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]
  rfl

@[simp]
theorem sIdeleNormOneProdEquiv_symm_apply (w : InfinitePlace F)
    (p : sIdeleNormOne F S × ℝ≥0ˣ) :
    (sIdeleNormOneProdEquiv F S w).symm p =
      (p.1 : SIdeleGroup F S) * sIdeleNormSection F S w p.2 := by
  rw [sIdeleNormOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

/-- Topological group isomorphism `GL₁(𝔸_{F,S}) ⧸ GL₁(𝔸_{F,S})¹ ≃ₜ* ℝ≥0ˣ`. -/
def sIdeleQuotientNormOneEquiv :
    SIdeleGroup F S ⧸ sIdeleNormOne F S ≃ₜ* ℝ≥0ˣ :=
  ContinuousMulEquiv.quotientKerEquivOfSurjective (sIdeleNorm F S)
    ((isOpenQuotientMap_sIdeleNorm F S).isOpenMap.isStrictMap (continuous_sIdeleNorm F S))
    (sIdeleNorm_surjective F S)

@[simp]
theorem sIdeleQuotientNormOneEquiv_mk (x : SIdeleGroup F S) :
    sIdeleQuotientNormOneEquiv F S (x : SIdeleGroup F S ⧸ sIdeleNormOne F S) =
      sIdeleNorm F S x := by
  rw [sIdeleQuotientNormOneEquiv]
  exact ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk _ _ _ x

/-! #### `S`-units and `S`-idele class groups `C_{F,S}` and `C_{F,S}¹` -/

/-- The diagonal group homomorphism embedding the `S`-units `O_{F,S}ˣ` into `GL₁(𝔸_{F,S})`. -/
def sUnitEmbedding :
    ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) →* SIdeleGroup F S :=
  (Units.map (sAdeleAlgebraMap F S).toMonoidHom).comp
    ((S : Set (HeightOneSpectrum (𝓞 F))).unit F).subtype

@[simp]
theorem coe_sUnitEmbedding (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    (sUnitEmbedding F S u : SAdeleRing F S) = sAdeleAlgebraMap F S ((u : Fˣ) : F) := by
  rw [sUnitEmbedding]
  rfl

/-- The diagonal embedding of `S`-units into `GL₁(𝔸_{F,S})` is injective. -/
theorem sUnitEmbedding_injective : Function.Injective (sUnitEmbedding F S) := by
  intro u₁ u₂ h
  apply Subtype.ext
  apply Units.ext
  have := congrArg Units.val h
  rw [coe_sUnitEmbedding, coe_sUnitEmbedding] at this
  exact sAdeleAlgebraMap_injective F S this

/-- The image of the `S`-units `O_{F,S}ˣ` as a subgroup of `GL₁(𝔸_{F,S})`. -/
def sUnitSubgroup : Subgroup (SIdeleGroup F S) :=
  (sUnitEmbedding F S).range

/-- Every `S`-unit has `S`-idele norm `1`, by the global product formula. -/
@[simp]
theorem sIdeleNorm_sUnitEmbedding (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sIdeleNorm F S (sUnitEmbedding F S u) = 1 := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_sIdeleNorm, Units.val_one, NNReal.coe_one]
  set x : F := ((u : Fˣ) : F)
  have hx0 : x ≠ 0 := (u : Fˣ).ne_zero
  have hinf : ∏ w : InfinitePlace F,
      completionNormalizedAbsValue w ((sUnitEmbedding F S u : SAdeleRing F S).1 w) =
      ∏ w : InfinitePlace F, normalizedAbsValue (Sum.inr w) x := by
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have halg : (x : w.Completion) = algebraMap F w.Completion x := by
      rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
        Algebra.algebraMap_self_apply]
    rw [coe_sUnitEmbedding, sAdeleAlgebraMap_fst, InfiniteAdeleRing.algebraMap_apply, halg,
      normalizedAbsValue_inr]
    exact completionNormalizedAbsValue_algebraMap w x
  have hfin_eq (v : HeightOneSpectrum (𝓞 F)) :
      normalizedAbsValue (Sum.inl v) x = ‖algebraMap F (v.adicCompletion F) x‖ := by
    rw [normalizedAbsValue_inl_eq_norm_coe]
    rfl
  have hfin_out (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
      normalizedAbsValue (Sum.inl v) x = 1 := by
    rw [normalizedAbsValue_inl, ← FinitePlace.norm_embedding, ← FinitePlace.mk_apply,
      FinitePlace.mk_apply_eq_one_iff]
    exact u.2 v hv
  have hfin : (∏ v : S, ‖(sUnitEmbedding F S u : SAdeleRing F S).2 v‖) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), normalizedAbsValue (Sum.inl v) x := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    · rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [coe_sUnitEmbedding, sAdeleAlgebraMap_snd, hfin_eq v.1]
    · intro v hv
      by_contra hvS
      exact hv (hfin_out v hvS)
  rw [hinf, hfin]
  have hsup : Function.HasFiniteMulSupport
      ((fun v : Place F ↦ normalizedAbsValue v x) ∘ Sum.inl) := by
    have hfun : ((fun v : Place F ↦ normalizedAbsValue v x) ∘ Sum.inl) =
        fun v : HeightOneSpectrum (𝓞 F) ↦ NumberField.HeightOneSpectrum.adicAbv F v x :=
      funext fun v ↦ normalizedAbsValue_inl v x
    rw [hfun]
    exact hasFiniteMulSupport_adicAbv hx0
  have hpf := finprod_normalizedAbsValue_eq_one hx0
  rw [TauCeti.finprod_sum_type _ hsup (Set.toFinite _)] at hpf
  rw [finprod_eq_prod_of_fintype
    (fun b : InfinitePlace F ↦ normalizedAbsValue (Sum.inr b) x)] at hpf
  rw [mul_comm]
  exact hpf

/-- The `S`-units lie inside the norm-one `S`-ideles `GL₁(𝔸_{F,S})¹`. -/
theorem sUnitSubgroup_le_sIdeleNormOne :
    sUnitSubgroup F S ≤ sIdeleNormOne F S := by
  rintro _ ⟨u, rfl⟩
  exact (mem_sIdeleNormOne_iff F S).mpr (sIdeleNorm_sUnitEmbedding F S u)

/-- The `S`-units viewed as a subgroup of the norm-one `S`-ideles `GL₁(𝔸_{F,S})¹`. -/
def sUnitSubgroupNormOne : Subgroup (sIdeleNormOne F S) :=
  (sUnitSubgroup F S).subgroupOf (sIdeleNormOne F S)

@[simp]
theorem mem_sUnitSubgroupNormOne_iff {x : sIdeleNormOne F S} :
    x ∈ sUnitSubgroupNormOne F S ↔ (x : SIdeleGroup F S) ∈ sUnitSubgroup F S := by
  rw [sUnitSubgroupNormOne, Subgroup.mem_subgroupOf]

/-- The `S`-units form a discrete subgroup of `GL₁(𝔸_{F,S})`. -/
instance discreteTopology_sUnitSubgroup : DiscreteTopology (sUnitSubgroup F S) := by
  have hmaps : Set.MapsTo (fun x : SIdeleGroup F S ↦ (x : SAdeleRing F S))
      (sUnitSubgroup F S) (sIntegerAddSubgroup F S) := by
    rintro _ ⟨u, rfl⟩
    exact (mem_sIntegerAddSubgroup_iff F S).mpr
      ⟨((u : Fˣ) : F), fun v hv ↦ (u.2 v hv).le, (coe_sUnitEmbedding F S u).symm⟩
  let f : sUnitSubgroup F S → sIntegerAddSubgroup F S :=
    fun x ↦ ⟨(x.1 : SAdeleRing F S), hmaps x.2⟩
  have hf_cont : Continuous f :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f :=
    fun a b h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h))
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- The `S`-units form a discrete subgroup of `GL₁(𝔸_{F,S})¹`. -/
instance discreteTopology_sUnitSubgroupNormOne :
    DiscreteTopology (sUnitSubgroupNormOne F S) := by
  let f : sUnitSubgroupNormOne F S → sUnitSubgroup F S := fun x ↦ ⟨x.1.1, x.2⟩
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun a b h ↦ by
    have hval : a.1.1 = b.1.1 := congrArg (fun z : sUnitSubgroup F S ↦ z.1) h
    exact Subtype.ext (Subtype.ext hval)
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- The `S`-units form a closed subgroup of `GL₁(𝔸_{F,S})`. -/
theorem isClosed_sUnitSubgroup :
    IsClosed (sUnitSubgroup F S : Set (SIdeleGroup F S)) :=
  Subgroup.isClosed_of_discreteTopology

/-- The `S`-units form a closed subgroup of `GL₁(𝔸_{F,S})¹`. -/
theorem isClosed_sUnitSubgroupNormOne :
    IsClosed (sUnitSubgroupNormOne F S : Set (sIdeleNormOne F S)) :=
  Subgroup.isClosed_of_discreteTopology

/-- The `S`-idele class group `C_{F,S} = GL₁(𝔸_{F,S}) / O_{F,S}ˣ`. -/
abbrev SIdeleClassGroup : Type _ :=
  SIdeleGroup F S ⧸ sUnitSubgroup F S

/-- The norm-one `S`-idele class group `C_{F,S}¹ = GL₁(𝔸_{F,S})¹ / O_{F,S}ˣ`. -/
abbrev SIdeleClassGroupNormOne : Type _ :=
  sIdeleNormOne F S ⧸ sUnitSubgroupNormOne F S

/-- `C_{F,S}` is Hausdorff. -/
instance instT2SpaceSIdeleClassGroup : T2Space (SIdeleClassGroup F S) := by
  have : IsClosed (sUnitSubgroup F S : Set (SIdeleGroup F S)) := isClosed_sUnitSubgroup F S
  infer_instance

/-- `C_{F,S}` is locally compact. -/
instance instLocallyCompactSpaceSIdeleClassGroup :
    LocallyCompactSpace (SIdeleClassGroup F S) :=
  inferInstance

/-- `C_{F,S}` is second countable. -/
instance instSecondCountableTopologySIdeleClassGroup :
    SecondCountableTopology (SIdeleClassGroup F S) :=
  inferInstance

/-- `C_{F,S}¹` is Hausdorff. -/
instance instT2SpaceSIdeleClassGroupNormOne : T2Space (SIdeleClassGroupNormOne F S) := by
  have : IsClosed (sUnitSubgroupNormOne F S : Set (sIdeleNormOne F S)) :=
    isClosed_sUnitSubgroupNormOne F S
  infer_instance

/-- `C_{F,S}¹` is locally compact. -/
instance instLocallyCompactSpaceSIdeleClassGroupNormOne :
    LocallyCompactSpace (SIdeleClassGroupNormOne F S) :=
  inferInstance

/-- `C_{F,S}¹` is second countable. -/
instance instSecondCountableTopologySIdeleClassGroupNormOne :
    SecondCountableTopology (SIdeleClassGroupNormOne F S) :=
  inferInstance

omit [NumberField F] in
/-- A closed local annulus `{z | c₁ ≤ ‖z‖ ∧ ‖z‖ ≤ c₂}` in an archimedean completion is compact. -/
private lemma isCompact_archAnnulus (w : InfinitePlace F) (c₁ c₂ : ℝ) :
    IsCompact {z : w.Completion | c₁ ≤ ‖z‖ ∧ ‖z‖ ≤ c₂} := by
  have hball : IsCompact (Metric.closedBall (0 : w.Completion) c₂) := by
    by_cases hw : w.IsReal
    · let e := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
      have he0 : e 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
      have heq : Metric.closedBall (0 : w.Completion) c₂ = e ⁻¹' Metric.closedBall (0 : ℝ) c₂ := by
        ext z
        simp only [Metric.mem_closedBall, Set.mem_preimage]
        rw [← he0, e.dist_eq]
      rw [heq]
      exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : ℝ) c₂)
    · let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw)
      have he0 : e 0 = 0 :=
        map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (InfinitePlace.not_isReal_iff_isComplex.mp hw))
      have heq : Metric.closedBall (0 : w.Completion) c₂ = e ⁻¹' Metric.closedBall (0 : ℂ) c₂ := by
        ext z
        simp only [Metric.mem_closedBall, Set.mem_preimage]
        rw [← he0, e.dist_eq]
      rw [heq]
      exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : ℂ) c₂)
  refine hball.of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.2

/-- A closed local annulus `{z | c₁ ≤ ‖z‖ ∧ ‖z‖ ≤ c₂}` in a `v`-adic completion is compact. -/
private lemma isCompact_nonarchAnnulus (v : HeightOneSpectrum (𝓞 F)) (c₁ c₂ : ℝ) :
    IsCompact {z : v.adicCompletion F | c₁ ≤ ‖z‖ ∧ ‖z‖ ≤ c₂} := by
  -- Choose `n : ℕ` large enough that `c₂ ≤ (absNorm v.asIdeal : ℝ) ^ n`, and use compactness
  -- of the valuative closed ball `{z | ValuativeRel.valuation _ z ≤ γ}`.
  obtain ⟨n, hn⟩ := exists_nat_gt c₂
  obtain ⟨π, hπ⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (n : ℤ))
  have hπ0 : π ≠ 0 := (Valued.v).ne_zero_iff.mp (by rw [hπ]; exact WithZero.exp_ne_zero)
  have hball : IsCompact {z : v.adicCompletion F |
      ValuativeRel.valuation (v.adicCompletion F) z ≤
        ValuativeRel.valuation (v.adicCompletion F) π} :=
    IsNonarchimedeanLocalField.isCompact_closedBall (v.adicCompletion F) _
  refine hball.of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro z hz
    change ValuativeRel.valuation (v.adicCompletion F) z ≤
      ValuativeRel.valuation (v.adicCompletion F) π
    rw [← Valuation.vle_iff_le (ValuativeRel.valuation (v.adicCompletion F)),
      Valuation.vle_iff_le
        (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)))]
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have hnorm_π : (v.asIdeal.absNorm : ℝ) ^ (n : ℤ) = ‖π‖ := by
        rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hπ0, hπ, WithZero.log_exp]
      have h2le : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
        exact_mod_cast HeightOneSpectrum.two_le_absNorm_nnreal v
      have hn_le : (n : ℝ) ≤ (v.asIdeal.absNorm : ℝ) ^ n := by
        have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        exact h1.trans (pow_le_pow_left₀ (by norm_num) h2le n)
      have hz_le_π : ‖z‖ ≤ ‖π‖ := by
        calc ‖z‖ ≤ c₂ := hz.2
          _ ≤ (n : ℝ) := hn.le
          _ ≤ (v.asIdeal.absNorm : ℝ) ^ n := hn_le
          _ = (v.asIdeal.absNorm : ℝ) ^ (n : ℤ) := (zpow_natCast _ n).symm
          _ = ‖π‖ := hnorm_π
      rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hz0,
        FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hπ0] at hz_le_π
      have hbase : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
        exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal v
      have hlog_le : WithZero.log (Valued.v z) ≤ WithZero.log (Valued.v π) :=
        (zpow_le_zpow_iff_right₀ hbase).mp hz_le_π
      have hvz0 : Valued.v z ≠ 0 := (Valued.v).ne_zero_iff.mpr hz0
      have hvπ0 : Valued.v π ≠ 0 := (Valued.v).ne_zero_iff.mpr hπ0
      rw [← WithZero.exp_log hvz0, ← WithZero.exp_log hvπ0]
      exact WithZero.exp_le_exp.mpr hlog_le

/-- **Compactness of the norm-one `S`-idele class group `C_{F,S}¹`.**
Proved from the cocompactness of the `S`-unit lattice
(`TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le`) and compactness of local annuli. -/
instance compactSpace_sIdeleClassGroupNormOne :
    CompactSpace (SIdeleClassGroupNormOne F S) := by
  classical
  obtain ⟨R, hR0, hR⟩ := TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le (K := F) S
  -- Compact box in `𝔸_{F,S}` defined by upper and lower bounds on local norms.
  let c₁ : ℝ := Real.exp (-R)
  let c₂ : ℝ := Real.exp R
  let Kinf : Set (InfiniteAdeleRing F) :=
    Set.univ.pi fun w : InfinitePlace F ↦ {z : w.Completion | c₁ ≤ ‖z‖ ∧ ‖z‖ ≤ c₂}
  let Kfin : Set ((v : S) → v.1.adicCompletion F) :=
    Set.univ.pi fun v : S ↦ {z : v.1.adicCompletion F | c₁ ≤ ‖z‖ ∧ ‖z‖ ≤ c₂}
  let C : Set (SAdeleRing F S) := Kinf ×ˢ Kfin
  have hC : IsCompact C :=
    (isCompact_univ_pi fun w ↦ isCompact_archAnnulus F w c₁ c₂).prod
      (isCompact_univ_pi fun v ↦ isCompact_nonarchAnnulus F v.1 c₁ c₂)
  -- The set `W` of `S`-ideles whose value and inverse both lie in `C` is compact.
  let W : Set (SIdeleGroup F S) :=
    {x | (x : SAdeleRing F S) ∈ C ∧ ((x⁻¹ : SIdeleGroup F S) : SAdeleRing F S) ∈ C}
  have hW : IsCompact W :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hC.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hC))
  -- Pull `W` back to `sIdeleNormOne F S` (a closed subset of `SIdeleGroup F S`).
  let W₁ : Set (sIdeleNormOne F S) := Subtype.val ⁻¹' W
  have hW₁ : IsCompact W₁ :=
    (isClosed_sIdeleNormOne F S).isClosedEmbedding_subtypeVal.isCompact_preimage hW
  -- Show that the quotient projection maps `W₁` onto all of `C_{F,S}¹`.
  let q : sIdeleNormOne F S → SIdeleClassGroupNormOne F S :=
    QuotientGroup.mk' (sUnitSubgroupNormOne F S)
  have hsurj : q '' W₁ = Set.univ := by
    refine Set.eq_univ_of_forall fun c ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (sUnitSubgroupNormOne F S) c
    have hx_norm : ((sIdeleNorm F S x.1 : ℝ≥0) : ℝ) = 1 := by
      rw [(mem_sIdeleNormOne_iff F S).mp x.2, Units.val_one, NNReal.coe_one]
    -- Positivity of local norms of an `S`-idele.
    have hinf_pos (w : InfinitePlace F) :
        0 < completionNormalizedAbsValue w ((x.1 : SAdeleRing F S).1 w) := by
      rw [completionNormalizedAbsValue_apply]
      have hne : (x.1 : SAdeleRing F S).1 w ≠ 0 := ((sIdeleProdEquiv F S x.1).1 w).ne_zero
      exact pow_pos (norm_pos_iff.mpr hne) _
    have hfin_pos (v : S) : 0 < ‖(x.1 : SAdeleRing F S).2 v‖ :=
      norm_pos_iff.mpr ((sIdeleProdEquiv F S x.1).2 v).ne_zero
    -- Define the sum-zero log vector of `x⁻¹`.
    let z : InfinitePlace F → ℝ := fun w ↦
      -Real.log (completionNormalizedAbsValue w ((x.1 : SAdeleRing F S).1 w))
    let z' : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦
      if hv : v ∈ S then -Real.log ‖(x.1 : SAdeleRing F S).2 ⟨v, hv⟩‖ else 0
    have hsum : ∑ w : InfinitePlace F, z w + ∑ v ∈ S, z' v = 0 := by
      have hprod : (∏ w : InfinitePlace F,
          completionNormalizedAbsValue w ((x.1 : SAdeleRing F S).1 w)) *
          ∏ v : S, ‖(x.1 : SAdeleRing F S).2 v‖ = 1 := by
        rw [← coe_sIdeleNorm F S x.1, hx_norm]
      have hlog0 : Real.log ((∏ w : InfinitePlace F,
          completionNormalizedAbsValue w ((x.1 : SAdeleRing F S).1 w)) *
          ∏ v : S, ‖(x.1 : SAdeleRing F S).2 v‖) = 0 := by
        rw [hprod, Real.log_one]
      rw [Real.log_mul
        (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (hinf_pos w).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hfin_pos v).ne'),
        Real.log_prod (fun w _ ↦ (hinf_pos w).ne'),
        Real.log_prod (fun v _ ↦ (hfin_pos v).ne')] at hlog0
      have hS_eq : ∑ v ∈ S, z' v =
          -∑ v : S, Real.log ‖(x.1 : SAdeleRing F S).2 v‖ := by
        rw [← Finset.sum_coe_sort S, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [z', v.2, dite_true]
      rw [hS_eq]
      simp only [z, Finset.sum_neg_distrib]
      linarith
    obtain ⟨u, hu_inf, hu_fin⟩ := hR z z' hsum
    let u₁ : sIdeleNormOne F S :=
      ⟨sUnitEmbedding F S u, sUnitSubgroup_le_sIdeleNormOne F S ⟨u, rfl⟩⟩
    let y : sIdeleNormOne F S := x * u₁
    have hy_mem : y ∈ W₁ := by
      -- Helper: if `|log a| ≤ R` with `a > 0`, then `c₁ ≤ a ≤ c₂` and `c₁ ≤ a⁻¹ ≤ c₂`.
      have hbounds {a : ℝ} (ha : 0 < a) (hlog : |Real.log a| ≤ R) :
          (c₁ ≤ a ∧ a ≤ c₂) ∧ (c₁ ≤ a⁻¹ ∧ a⁻¹ ≤ c₂) := by
        rw [abs_le] at hlog
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · simpa [c₁, Real.exp_log ha] using Real.exp_le_exp.mpr hlog.1
        · simpa [c₂, Real.exp_log ha] using Real.exp_le_exp.mpr hlog.2
        · rw [← Real.exp_log (inv_pos.mpr ha), Real.log_inv]
          exact Real.exp_le_exp.mpr (by linarith)
        · rw [← Real.exp_log (inv_pos.mpr ha), Real.log_inv]
          exact Real.exp_le_exp.mpr (by linarith)
      -- Infinite coordinates of `y` and `y⁻¹`.
      have hy_inf (w : InfinitePlace F) :
          (c₁ ≤ ‖(y.1 : SAdeleRing F S).1 w‖ ∧ ‖(y.1 : SAdeleRing F S).1 w‖ ≤ c₂) ∧
          (c₁ ≤ ‖((y.1⁻¹ : SIdeleGroup F S) : SAdeleRing F S).1 w‖ ∧
            ‖((y.1⁻¹ : SIdeleGroup F S) : SAdeleRing F S).1 w‖ ≤ c₂) := by
        have hnw_pos : 0 < ‖(y.1 : SAdeleRing F S).1 w‖ :=
          norm_pos_iff.mpr ((sIdeleProdEquiv F S y.1).1 w).ne_zero
        have hlog_eq : (w.mult : ℝ) * Real.log ‖(y.1 : SAdeleRing F S).1 w‖ =
            w.mult * Real.log (w ((u : Fˣ) : F)) - z w := by
          have h1 : (y.1 : SAdeleRing F S).1 w =
              (x.1 : SAdeleRing F S).1 w * algebraMap F w.Completion ((u : Fˣ) : F) := by
            change ((x.1 : SAdeleRing F S).1 * (sUnitEmbedding F S u : SAdeleRing F S).1) w = _
            rw [coe_sUnitEmbedding, sAdeleAlgebraMap_fst]
            rfl
          have h2 : ‖algebraMap F w.Completion ((u : Fˣ) : F)‖ = w ((u : Fˣ) : F) := by
            rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
              Algebra.algebraMap_self_apply, AbsoluteValue.Completion.norm_coe,
              WithAbs.ofAbs_toAbs, ← InfinitePlace.coe_apply]
          have hu_pos : 0 < w ((u : Fˣ) : F) := (AbsoluteValue.pos_iff w.1).mpr (u : Fˣ).ne_zero
          have hx_pos : 0 < ‖(x.1 : SAdeleRing F S).1 w‖ :=
            norm_pos_iff.mpr ((sIdeleProdEquiv F S x.1).1 w).ne_zero
          simp only [z, completionNormalizedAbsValue_apply, Real.log_pow, h1, norm_mul, h2,
            Real.log_mul hx_pos.ne' hu_pos.ne']
          ring
        have hlog_le : |Real.log ‖(y.1 : SAdeleRing F S).1 w‖| ≤ R := by
          have hm1 : (1 : ℝ) ≤ (w.mult : ℝ) := by
            have := Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero
            exact_mod_cast this
          have h1 : (w.mult : ℝ) * |Real.log ‖(y.1 : SAdeleRing F S).1 w‖| ≤ R := by
            rw [← abs_of_pos (by positivity : (0 : ℝ) < w.mult), ← abs_mul, hlog_eq]
            exact hu_inf w
          nlinarith [abs_nonneg (Real.log ‖(y.1 : SAdeleRing F S).1 w‖)]
        have hinv_norm : ‖((y.1⁻¹ : SIdeleGroup F S) : SAdeleRing F S).1 w‖ =
            ‖(y.1 : SAdeleRing F S).1 w‖⁻¹ := by
          have hmul : ((y.1⁻¹ : SIdeleGroup F S) : SAdeleRing F S).1 w *
              (y.1 : SAdeleRing F S).1 w = 1 :=
            congrArg (fun a : SAdeleRing F S ↦ a.1 w) y.1.inv_val
          have := congrArg norm hmul
          rw [norm_mul, norm_one] at this
          exact eq_inv_of_mul_eq_one_left this
        rw [hinv_norm]
        exact hbounds hnw_pos hlog_le
      -- Finite coordinates of `y` and `y⁻¹`.
      have hy_fin (v : S) :
          (c₁ ≤ ‖(y.1 : SAdeleRing F S).2 v‖ ∧ ‖(y.1 : SAdeleRing F S).2 v‖ ≤ c₂) ∧
          (c₁ ≤ ‖((y.1⁻¹ : SIdeleGroup F S) : SAdeleRing F S).2 v‖ ∧
            ‖((y.1⁻¹ : SIdeleGroup F S) : SAdeleRing F S).2 v‖ ≤ c₂) := by
        have hnv_pos : 0 < ‖(y.1 : SAdeleRing F S).2 v‖ :=
          norm_pos_iff.mpr ((sIdeleProdEquiv F S y.1).2 v).ne_zero
        have hlog_eq : Real.log ‖(y.1 : SAdeleRing F S).2 v‖ =
            Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) - z' v.1 := by
          have h1 : (y.1 : SAdeleRing F S).2 v =
              (x.1 : SAdeleRing F S).2 v * algebraMap F (v.1.adicCompletion F) ((u : Fˣ) : F) := by
            change ((x.1 : SAdeleRing F S).2 * (sUnitEmbedding F S u : SAdeleRing F S).2) v = _
            rw [coe_sUnitEmbedding, Pi.mul_apply, sAdeleAlgebraMap_snd]
          have h2 : ‖algebraMap F (v.1.adicCompletion F) ((u : Fˣ) : F)‖ =
              FinitePlace.mk v.1 ((u : Fˣ) : F) := by
            rw [FinitePlace.mk_apply, FinitePlace.embedding_apply]
            rfl
          have hu_pos : 0 < FinitePlace.mk v.1 ((u : Fˣ) : F) :=
            FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
          simp only [z', v.2, dite_true, h1, norm_mul, h2,
            Real.log_mul (hfin_pos v).ne' hu_pos.ne']
          ring
        have hlog_le : |Real.log ‖(y.1 : SAdeleRing F S).2 v‖| ≤ R := by
          rw [hlog_eq]
          exact hu_fin v.1 v.2
        have hinv_norm : ‖((y.1⁻¹ : SIdeleGroup F S) : SAdeleRing F S).2 v‖ =
            ‖(y.1 : SAdeleRing F S).2 v‖⁻¹ := by
          have hmul : ((y.1⁻¹ : SIdeleGroup F S) : SAdeleRing F S).2 v *
              (y.1 : SAdeleRing F S).2 v = 1 :=
            congrArg (fun a : SAdeleRing F S ↦ a.2 v) y.1.inv_val
          have := congrArg norm hmul
          rw [norm_mul, norm_one] at this
          exact eq_inv_of_mul_eq_one_left this
        rw [hinv_norm]
        exact hbounds hnv_pos hlog_le
      exact ⟨⟨fun w _ ↦ (hy_inf w).1, fun v _ ↦ (hy_fin v).1⟩,
        ⟨fun w _ ↦ (hy_inf w).2, fun v _ ↦ (hy_fin v).2⟩⟩
    refine ⟨y, hy_mem, ?_⟩
    have hu₁_mem : u₁ ∈ sUnitSubgroupNormOne F S := ⟨u, rfl⟩
    change QuotientGroup.mk' (sUnitSubgroupNormOne F S) (x * u₁) =
      QuotientGroup.mk' (sUnitSubgroupNormOne F S) x
    have hqu₁ : QuotientGroup.mk' (sUnitSubgroupNormOne F S) u₁ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hu₁_mem
    rw [map_mul, hqu₁, mul_one]
  refine ⟨?_⟩
  rw [← hsurj]
  exact hW₁.image continuous_quot_mk

/-! #### The `S`-idele class norm and splitting `C_{F,S} ≃ₜ* C_{F,S}¹ × ℝ≥0ˣ` -/

/-- The `S`-idele class norm `‖·‖_S : C_{F,S} →* ℝ≥0ˣ`, obtained by descending `sIdeleNorm F S`
along the quotient by `O_{F,S}ˣ`. -/
def sIdeleClassNorm : SIdeleClassGroup F S →* ℝ≥0ˣ :=
  QuotientGroup.lift (sUnitSubgroup F S) (sIdeleNorm F S) (sUnitSubgroup_le_sIdeleNormOne F S)

@[simp]
theorem sIdeleClassNorm_mk (x : SIdeleGroup F S) :
    sIdeleClassNorm F S (x : SIdeleClassGroup F S) = sIdeleNorm F S x :=
  QuotientGroup.lift_mk _ _ x

/-- The `S`-idele class norm is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleClassNorm : Continuous (sIdeleClassNorm F S) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_sIdeleNorm F S)

/-- Continuous homomorphic section `ℝ≥0ˣ →ₜ* C_{F,S}` of the `S`-idele class norm at an
infinite place `w`. -/
def sIdeleClassNormSection (w : InfinitePlace F) : ℝ≥0ˣ →ₜ* SIdeleClassGroup F S where
  toMonoidHom := (QuotientGroup.mk' (sUnitSubgroup F S)).comp (sIdeleNormSection F S w).toMonoidHom
  continuous_toFun := continuous_quot_mk.comp (sIdeleNormSection F S w).continuous

/-- Evaluation of `sIdeleClassNormSection F S w` via `sIdeleNormSection`. -/
theorem sIdeleClassNormSection_apply (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleClassNormSection F S w t = (sIdeleNormSection F S w t : SIdeleClassGroup F S) := by
  rw [sIdeleClassNormSection]
  rfl

/-- `sIdeleClassNormSection F S w` is a right inverse to `sIdeleClassNorm F S`. -/
@[simp]
theorem sIdeleClassNorm_sIdeleClassNormSection (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleClassNorm F S (sIdeleClassNormSection F S w t) = t := by
  rw [sIdeleClassNormSection_apply, sIdeleClassNorm_mk, sIdeleNorm_sIdeleNormSection]

/-- The `S`-idele class norm is surjective. -/
theorem sIdeleClassNorm_surjective : Function.Surjective (sIdeleClassNorm F S) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact Function.RightInverse.surjective (sIdeleClassNorm_sIdeleClassNormSection F S w)

/-- Topological group isomorphism identifying `C_{F,S}¹ = GL₁(𝔸_{F,S})¹ / O_{F,S}ˣ` with
`ker(sIdeleClassNorm F S) ≤ C_{F,S}`. -/
private def sIdeleClassNormOneEquivKer :
    SIdeleClassGroupNormOne F S ≃ₜ* (sIdeleClassNorm F S).ker := by
  let f : sIdeleNormOne F S →* (sIdeleClassNorm F S).ker :=
    ((QuotientGroup.mk' (sUnitSubgroup F S)).comp (sIdeleNormOne F S).subtype).codRestrict
      (sIdeleClassNorm F S).ker fun x ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
          QuotientGroup.mk'_apply, sIdeleClassNorm_mk]
        exact (mem_sIdeleNormOne_iff F S).mp x.2
  have hf_cont : Continuous f :=
    (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
  have hker : f.ker = sUnitSubgroupNormOne F S := by
    ext x
    simp only [MonoidHom.mem_ker, f, Subtype.ext_iff, MonoidHom.codRestrict_apply,
      MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_one, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    rfl
  have hf_surj : Function.Surjective f := by
    rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    have hx : x ∈ sIdeleNormOne F S := by
      rw [mem_sIdeleNormOne_iff]
      simpa using hc
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
  let e : SIdeleClassGroupNormOne F S ≃* (sIdeleClassNorm F S).ker :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  have he_cont : Continuous e :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hf_cont
  exact {
    toMulEquiv := e
    continuous_toFun := he_cont
    continuous_invFun :=
      (he_cont : Continuous e.toEquiv).continuous_symm_of_equiv_compact_to_t2 }

private lemma sIdeleClassNormOneEquivKer_mk (x : sIdeleNormOne F S) :
    ((sIdeleClassNormOneEquivKer F S (x : SIdeleClassGroupNormOne F S) :
        (sIdeleClassNorm F S).ker) : SIdeleClassGroup F S) =
      ((x : SIdeleGroup F S) : SIdeleClassGroup F S) := by
  rfl

/-- Topological group splitting `C_{F,S} ≃ₜ* C_{F,S}¹ × ℝ≥0ˣ` determined by an infinite
place `w`. -/
def sIdeleClassNormOneProdEquiv (w : InfinitePlace F) :
    SIdeleClassGroup F S ≃ₜ* SIdeleClassGroupNormOne F S × ℝ≥0ˣ :=
  let f : SIdeleClassGroup F S →ₜ* ℝ≥0ˣ :=
    ⟨sIdeleClassNorm F S, continuous_sIdeleClassNorm F S⟩
  let e1 : SIdeleClassGroup F S ≃ₜ* (sIdeleClassNorm F S).ker × ℝ≥0ˣ :=
    ContinuousMulEquiv.kerProdOfRightInverse f
      (sIdeleClassNormSection F S w)
      (sIdeleClassNorm_sIdeleClassNormSection F S w)
      (N := (sIdeleClassNorm F S).ker)
      (fun _ ↦ MonoidHom.mem_ker)
  let e2 : (sIdeleClassNorm F S).ker × ℝ≥0ˣ ≃ₜ* SIdeleClassGroupNormOne F S × ℝ≥0ˣ :=
    { toMulEquiv := MulEquiv.prodCongr
        (sIdeleClassNormOneEquivKer F S).symm.toMulEquiv (MulEquiv.refl ℝ≥0ˣ)
      continuous_toFun :=
        (sIdeleClassNormOneEquivKer F S).symm.continuous.prodMap continuous_id
      continuous_invFun :=
        (sIdeleClassNormOneEquivKer F S).continuous.prodMap continuous_id }
  e1.trans e2

@[simp]
theorem sIdeleClassNormOneProdEquiv_snd (w : InfinitePlace F) (c : SIdeleClassGroup F S) :
    (sIdeleClassNormOneProdEquiv F S w c).2 = sIdeleClassNorm F S c := by
  rw [sIdeleClassNormOneProdEquiv]
  dsimp only [ContinuousMulEquiv.trans_apply]
  change (ContinuousMulEquiv.kerProdOfRightInverse
    ⟨sIdeleClassNorm F S, continuous_sIdeleClassNorm F S⟩
    (sIdeleClassNormSection F S w)
    (sIdeleClassNorm_sIdeleClassNormSection F S w)
    (N := (sIdeleClassNorm F S).ker)
    (fun _ ↦ MonoidHom.mem_ker) c).2 = sIdeleClassNorm F S c
  rw [ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]
  rfl

@[simp]
theorem sIdeleClassNormOneProdEquiv_symm_mk (w : InfinitePlace F)
    (x : sIdeleNormOne F S) (t : ℝ≥0ˣ) :
    (sIdeleClassNormOneProdEquiv F S w).symm ((x : SIdeleClassGroupNormOne F S), t) =
      ((x : SIdeleGroup F S) : SIdeleClassGroup F S) * sIdeleClassNormSection F S w t := by
  rw [sIdeleClassNormOneProdEquiv]
  dsimp only [ContinuousMulEquiv.symm_trans_apply]
  rw [ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]
  congr 1

end AdelicAnalysis
