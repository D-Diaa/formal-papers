module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_1.BruhatFunction
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteSIdeles
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.Units

/-!
# Orbit Quotient Radon Measures and Idelic Specializations for Proper Group Actions

This module constructs and characterizes the unique Radon (regular Borel) quotient measure `μ` on
the orbit space `X / G` induced by a `G`-invariant regular Borel measure `μX` on a locally compact
Hausdorff second-countable space `X` and a right-invariant Haar measure `μG` on a locally compact
Hausdorff group `G` acting properly on `X` (Bourbaki, *Integration*, Ch. VII, §2, n.2, Prop. 4).
It also records the second-countability transfer for open orbit quotients, subgroup measurability
and measure-invariance transfer, scoped counting-measure Haar instances, and the topological,
proper-action, second-countability, σ-compactness, Bruhat-function, and rational non-vacuity
specializations to the principal idele action `Fˣ ↷ 𝕀_F` and the `S`-unit action
`𝒪_{F,S}ˣ ↷ 𝕀_{F,S}` of a number field.

## Main declarations

- `ProperSMul.secondCountableTopology_quotient`: if `X` is second countable, then the orbit
  quotient `X / G` is second countable.
- `ProperSMul.sigmaCompactSpace_of_nonempty`: if `G` acts properly on a nonempty σ-compact space
  `X`, then `G` is σ-compact.
- `ProperSMul.rightOrbitIntegral`, `ProperSMul.IsQuotientRadonMeasure`,
  `ProperSMul.isQuotientRadonMeasure_iff`, `ProperSMul.orbitQuotientPositiveLinearMap`,
  `ProperSMul.orbitQuotientRadonMeasure`, `ProperSMul.orbitQuotientRadonMeasure_def`,
  `ProperSMul.isFiniteMeasureOnCompacts_orbitQuotientRadonMeasure`,
  `ProperSMul.sigmaFinite_orbitQuotientRadonMeasure`,
  `ProperSMul.isQuotientRadonMeasure_orbitQuotientRadonMeasure`,
  `ProperSMul.existsUnique_isQuotientRadonMeasure`,
  `ProperSMul.integral_orbitQuotientRadonMeasure_out`,
  `ProperSMul.integral_orbitQuotientRadonMeasure_complex_out`: existence, uniqueness, finiteness on
  compacts, σ-finiteness, and unfolding formulas for the quotient Radon measure.
- `ProperSMul.measurableConstSMul_subgroup`, `ProperSMul.smulInvariantMeasure_subgroup`,
  `ProperSMul.instSMulInvariantMeasureSubgroup`: measurability and invariance transfer for left
  translation by a subgroup `H ≤ G`.
- `MeasureTheory.Measure.isHaarMeasure_count`, `MeasureTheory.Measure.isInvInvariant_count`,
  `ProperSMul.instIsHaarMeasureCount`, `ProperSMul.instIsInvInvariantCount`: counting measure on
  a discrete topological group is a Haar measure and inversion-invariant.
- `NumberField.IdeleGroup.sigmaCompactSpace`,
  `NumberField.secondCountableTopology_sIntegralUnits`,
  `NumberField.secondCountableTopology_finiteIdeles`,
  `NumberField.IdeleGroup.secondCountableTopology`,
  `NumberField.IdeleClassGroup.secondCountableTopology`,
  `NumberField.IdeleGroup.countable_principalSubgroup`,
  `NumberField.IdeleGroup.discreteTopology_principalSubgroup`,
  `NumberField.IdeleGroup.properSMul_principalSubgroup`,
  `NumberField.IdeleGroup.exists_isBruhatFunction_principalSubgroup` (with scoped `ProperSMul`
  instances): idelic properness, second countability, σ-compactness, countability, and Bruhat
  functions for `Fˣ ↷ 𝕀_F`.
- `NumberField.IdeleGroup.isOpen_sIdeles`,
  `NumberField.IdeleGroup.isClosed_sIdeles`,
  `NumberField.IdeleGroup.locallyCompactSpace_sIdeles`,
  `NumberField.IdeleGroup.sigmaCompactSpace_sIdeles`,
  `NumberField.IdeleGroup.secondCountableTopology_sIdeles`, `NumberField.IdeleGroup.sUnitsSubgroup`,
  `NumberField.IdeleGroup.sUnitsSubgroup_def`, `NumberField.IdeleGroup.mem_sUnitsSubgroup_iff`,
  `NumberField.IdeleGroup.countable_sUnitsSubgroup`,
  `NumberField.IdeleGroup.secondCountableTopology_sIdeles_quotient`,
  `NumberField.IdeleGroup.isClosed_sUnitsSubgroup`,
  `NumberField.IdeleGroup.discreteTopology_sUnitsSubgroup`,
  `NumberField.IdeleGroup.properSMul_sUnitsSubgroup`,
  `NumberField.IdeleGroup.exists_isBruhatFunction_sUnitsSubgroup` (with scoped `ProperSMul`
  instances): `S`-idelic topological structure, properness, and Bruhat functions for
  `𝒪_{F,S}ˣ ↷ 𝕀_{F,S}`.
- `NumberField.IdeleGroup.exists_isBruhatFunction_rat`,
  `NumberField.IdeleGroup.existsUnique_isQuotientRadonMeasure_rat`,
  `NumberField.IdeleGroup.exists_isBruhatFunction_sIdeles_rat`,
  `NumberField.IdeleGroup.existsUnique_isQuotientRadonMeasure_sIdeles_rat`: concrete rational
  non-vacuity witnesses for Bruhat functions and quotient Radon measures.
-/

@[expose] public section

noncomputable section

open CompactlySupportedContinuousMap Filter IsDedekindDomain MeasureTheory MeasureTheory.Measure
  NumberField Set TopologicalSpace Topology
open scoped CompactlySupported ENNReal NumberField.AdeleRing Pointwise

namespace ProperSMul

/-! ### Second Countability of Orbit Quotients -/

section SecondCountable

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]

/-- The orbit quotient `X / G` of a second-countable space `X` by a continuous group action is
second countable, since the quotient map `X → X / G` is open. -/
theorem secondCountableTopology_quotient [SecondCountableTopology X] :
    SecondCountableTopology (Quotient (MulAction.orbitRel G X)) :=
  (⟨Quotient.mk_surjective, continuous_quot_mk, isOpenMap_quotient_mk'_mul⟩ :
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X))).secondCountableTopology

omit [ContinuousConstSMul G X] in
/-- A topological group acting properly on a nonempty σ-compact space is itself σ-compact. -/
theorem sigmaCompactSpace_of_nonempty [TopologicalSpace G] [SigmaCompactSpace X]
    [ProperSMul G X] [Nonempty X] : SigmaCompactSpace G := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨⟨fun n ↦ {g : G | (g • ({x₀} : Set X) ∩ compactCovering X n).Nonempty},
    fun n ↦ ProperSMul.isCompact_setOfPred_inter_nonempty isCompact_singleton
      (isCompact_compactCovering X n), ?_⟩⟩
  refine eq_univ_of_forall fun g ↦ ?_
  have hg : g • x₀ ∈ ⋃ n, compactCovering X n := by
    rw [iUnion_compactCovering]
    exact mem_univ _
  obtain ⟨n, hn⟩ := mem_iUnion.mp hg
  exact mem_iUnion.mpr ⟨n, g • x₀, mem_smul_set.mpr ⟨x₀, rfl, rfl⟩, hn⟩

end SecondCountable

/-! ### Quotient Radon Measure for Proper Group Actions -/

section QuotientRadonMeasure

/-- Right-invariant orbit integration `x ↦ ∫ g : G, f (g • x) ∂μG` on `X`. -/
def rightOrbitIntegral (G : Type*) {X E : Type*} [Group G] [MulAction G X] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μG : Measure G) (f : X → E) (x : X) : E :=
  ∫ g : G, f (g • x) ∂μG

theorem rightOrbitIntegral_def {G X E : Type*} [Group G] [MulAction G X] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μG : Measure G) (f : X → E) (x : X) :
    rightOrbitIntegral G μG f x = ∫ g : G, f (g • x) ∂μG :=
  rfl

/-- Right-invariance of `μG` implies `G`-invariance of `rightOrbitIntegral G μG f`. -/
theorem rightOrbitIntegral_smul {G X E : Type*} [Group G] [MulAction G X] [MeasurableSpace G]
    [MeasurableMul G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μG : Measure G) [μG.IsMulRightInvariant] (f : X → E) (s : G) (x : X) :
    rightOrbitIntegral G μG f (s • x) = rightOrbitIntegral G μG f x := by
  have heq : (fun g : G ↦ f (g • (s • x))) = fun g : G ↦ f ((g * s) • x) := by
    ext g
    rw [mul_smul]
  rw [rightOrbitIntegral_def, heq, integral_mul_right_eq_self (fun g : G ↦ f (g • x)) s]
  rfl

/-- On an inversion-invariant measure `μG` (such as any regular Haar measure on a locally compact
abelian group or counting measure on a discrete group), `rightOrbitIntegral` agrees with
`orbitIntegral`. -/
theorem rightOrbitIntegral_eq_orbitIntegral {G X E : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [MeasurableInv G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μG : Measure G) [μG.IsInvInvariant] (f : X → E) (x : X) :
    rightOrbitIntegral G μG f x = orbitIntegral G μG f x := by
  rw [rightOrbitIntegral_def, orbitIntegral_def, ← integral_inv_eq_self (fun g : G ↦ f (g • x)) μG]

/-- Along any orbit slice of a function with proper orbit support, `g ↦ f (g • x)` has compact
support in `G`. -/
theorem hasCompactSupport_smul_of_hasProperOrbitSupport {G X E : Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ProperSMul G X] [Zero E]
    {f : X → E} (hf : HasProperOrbitSupport G f) (x : X) :
    HasCompactSupport (fun g : G ↦ f (g • x)) := by
  let L : Set X := tsupport f ∩
    Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' {x})
  have hLc : IsCompact L := hf {x} isCompact_singleton
  have hTc : IsCompact ({g : G | (g • ({x} : Set X) ∩ L).Nonempty}) :=
    ProperSMul.isCompact_setOfPred_inter_nonempty isCompact_singleton hLc
  refine HasCompactSupport.of_support_subset_isCompact hTc fun g hg ↦ ?_
  have hmemL : g • x ∈ L :=
    ⟨subset_tsupport f hg, ⟨x, rfl, Quotient.sound ⟨g⁻¹, inv_smul_smul g x⟩⟩⟩
  exact ⟨g • x, mem_smul_set.mpr ⟨x, rfl, rfl⟩, hmemL⟩

/-- Every continuous function with proper orbit support is integrable along `g ↦ f (g • x)` for any
measure finite on compact sets. -/
theorem integrable_smul_of_hasProperOrbitSupport {G X E : Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [ProperSMul G X] [NormedAddCommGroup E] (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {f : X → E} (hf : Continuous f)
    (hsupp : HasProperOrbitSupport G f) (x : X) :
    Integrable (fun g : G ↦ f (g • x)) μG :=
  (hf.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport
    (hasCompactSupport_smul_of_hasProperOrbitSupport hsupp x)

/-- Continuity of `rightOrbitIntegral` for a proper action on a weakly locally compact space. -/
theorem continuous_rightOrbitIntegral {G X E : Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [ProperSMul G X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    {f : X → E} (hf : Continuous f) (hsupp : HasProperOrbitSupport G f) :
    Continuous (rightOrbitIntegral G μG f) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds x₀
  let L : Set X := tsupport f ∩
    Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' K)
  have hLc : IsCompact L := hsupp K hKc
  let T : Set G := {g : G | (g • K ∩ L).Nonempty}
  have hTc : IsCompact T := ProperSMul.isCompact_setOfPred_inter_nonempty hKc hLc
  have hcontOn : ContinuousOn (rightOrbitIntegral G μG f) K := by
    refine continuousOn_integral_of_compact_support hTc ?_ ?_
    · exact (hf.comp (continuous_snd.smul continuous_fst)).continuousOn
    · intro x g hxK hgT
      by_contra hne
      have hmemL : g • x ∈ L :=
        ⟨subset_tsupport f hne, ⟨x, hxK, Quotient.sound ⟨g⁻¹, inv_smul_smul g x⟩⟩⟩
      exact hgT ⟨g • x, mem_smul_set.mpr ⟨x, hxK, rfl⟩, hmemL⟩
  exact hcontOn.continuousAt hKnhds

/-- Descent of `rightOrbitIntegral G μG f` to the orbit quotient `X / G` when `μG` is
right-invariant. -/
def rightOrbitIntegralDescent (G : Type*) {X E : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [MeasurableMul G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μG : Measure G) [μG.IsMulRightInvariant] (f : X → E) :
    Quotient (MulAction.orbitRel G X) → E :=
  Quotient.lift (rightOrbitIntegral G μG f) fun _ _ ⟨g, hg⟩ ↦ by
    dsimp only at hg
    rw [← hg, rightOrbitIntegral_smul]

@[simp, grind =]
theorem rightOrbitIntegralDescent_mk {G X E : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [MeasurableMul G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μG : Measure G) [μG.IsMulRightInvariant] (f : X → E) (x : X) :
    rightOrbitIntegralDescent G μG f (Quotient.mk (MulAction.orbitRel G X) x) =
      rightOrbitIntegral G μG f x :=
  rfl

/-- Right-invariant orbit averaging as a linear map `C_c(X, ℝ) →ₗ[ℝ] C_c(X / G, ℝ)`. -/
def rightOrbitIntegralLinearMap (G : Type*) {X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [MulAction G X] [ProperSMul G X]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG] [μG.IsMulRightInvariant] :
    C_c(X, ℝ) →ₗ[ℝ] C_c(Quotient (MulAction.orbitRel G X), ℝ) where
  toFun f :=
    { toFun := rightOrbitIntegralDescent G μG f
      continuous_toFun := continuous_quot_lift _
        (continuous_rightOrbitIntegral μG f.continuous
          (HasCompactSupport.hasProperOrbitSupport (G := G) f.hasCompactSupport))
      hasCompactSupport' := by
        refine HasCompactSupport.of_support_subset_isCompact
          (f.hasCompactSupport.image continuous_quot_mk) ?_
        intro q hq
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        rw [Function.mem_support, rightOrbitIntegralDescent_mk, rightOrbitIntegral_def] at hq
        by_contra hnot
        apply hq
        have hzero : ∀ g : G, f (g • x) = 0 := by
          intro g
          by_contra hne
          exact hnot ⟨g • x, subset_tsupport f hne, Quotient.sound ⟨g, rfl⟩⟩
        simp [hzero] }
  map_add' f g := by
    ext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply,
      CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
      rightOrbitIntegralDescent_mk, rightOrbitIntegral_def]
    exact integral_add
      (integrable_smul_of_hasProperOrbitSupport μG f.continuous
        (HasCompactSupport.hasProperOrbitSupport (G := G) f.hasCompactSupport) x)
      (integrable_smul_of_hasProperOrbitSupport μG g.continuous
        (HasCompactSupport.hasProperOrbitSupport (G := G) g.hasCompactSupport) x)
  map_smul' c f := by
    ext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
      rightOrbitIntegralDescent_mk, rightOrbitIntegral_def, RingHom.id_apply]
    exact integral_const_mul c (fun g : G ↦ f (g • x))

@[simp, grind =]
theorem rightOrbitIntegralLinearMap_apply_mk {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [MulAction G X] [ProperSMul G X]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG] [μG.IsMulRightInvariant]
    (f : C_c(X, ℝ)) (x : X) :
    rightOrbitIntegralLinearMap G μG f (Quotient.mk (MulAction.orbitRel G X) x) =
      rightOrbitIntegral G μG f x :=
  rfl

/-- Key cancellation identity (Bourbaki, *Integration*, Ch. VII, §2, n.2, Lemma 1): if `μX` is
`G`-invariant and finite on compact sets on a locally compact Hausdorff second-countable space `X`,
and `μG` is a Haar measure on `G`, then for any `f ∈ C_c(X, ℝ)` whose right orbit integral
vanishes identically, `∫ x, f x ∂μX = 0`. -/
theorem integral_eq_zero_of_rightOrbitIntegral_eq_zero {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    (μG : Measure G) [μG.IsHaarMeasure]
    {f : C_c(X, ℝ)} (hf : ∀ x : X, rightOrbitIntegral G μG f x = 0) :
    ∫ x : X, f x ∂μX = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact integral_of_isEmpty
  have : SigmaCompactSpace G := sigmaCompactSpace_of_nonempty (X := X)
  obtain ⟨u₀, hu₀⟩ := exists_isBruhatFunction G X μG
  have h1 : ∫ x : X, f x ∂μX =
      ∫ x : X, (∫ g : G, f x * u₀ (g⁻¹ • x) ∂μG) ∂μX := by
    congr 1 with x
    rw [integral_const_mul, ← orbitIntegral_def, hu₀.orbitIntegral_eq_one x, mul_one]
  let F : X × G → ℝ := fun p ↦ f p.1 * u₀ (p.2⁻¹ • p.1)
  have hF_cont : Continuous F :=
    (f.continuous.comp continuous_fst).mul
      (hu₀.continuous.comp (continuous_snd.inv.smul continuous_fst))
  have hF_supp : HasCompactSupport F := by
    let K : Set X := tsupport f
    have hKc : IsCompact K := f.hasCompactSupport
    let L : Set X := tsupport u₀ ∩
      Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' K)
    have hLc : IsCompact L := hu₀.hasProperOrbitSupport K hKc
    let T : Set G := {g : G | (g • L ∩ K).Nonempty}
    have hTc : IsCompact T := ProperSMul.isCompact_setOfPred_inter_nonempty hLc hKc
    refine HasCompactSupport.of_support_subset_isCompact (hKc.prod hTc) ?_
    intro ⟨x, g⟩ hxg
    simp only [Function.mem_support, ne_eq, F] at hxg
    have hfx : x ∈ K := subset_tsupport f (left_ne_zero_of_mul hxg)
    have hu₀gx : u₀ (g⁻¹ • x) ≠ 0 := right_ne_zero_of_mul hxg
    have hmemL : g⁻¹ • x ∈ L :=
      ⟨subset_tsupport u₀ hu₀gx, ⟨x, hfx, Quotient.sound ⟨g, smul_inv_smul g x⟩⟩⟩
    exact ⟨hfx, ⟨x, mem_smul_set.mpr ⟨g⁻¹ • x, hmemL, smul_inv_smul g x⟩, hfx⟩⟩
  have hF_int : Integrable F (μX.prod μG) := hF_cont.integrable_of_hasCompactSupport hF_supp
  rw [h1, ← integral_prod F hF_int, integral_prod_symm F hF_int]
  have hinner : ∀ g : G, (∫ x : X, F (x, g) ∂μX) = ∫ y : X, f (g • y) * u₀ y ∂μX := by
    intro g
    have htrans := integral_smul_eq_self (μ := μX) (fun x : X ↦ F (x, g)) (g := g)
    rw [← htrans]
    congr 1 with y
    simp [F, inv_smul_smul]
  simp_rw [hinner]
  let Φ : G × X → ℝ := fun p ↦ f (p.1 • p.2) * u₀ p.2
  have hΦ_cont : Continuous Φ :=
    (f.continuous.comp (continuous_fst.smul continuous_snd)).mul
      (hu₀.continuous.comp continuous_snd)
  have hΦ_supp : HasCompactSupport Φ := by
    let K : Set X := tsupport f
    have hKc : IsCompact K := f.hasCompactSupport
    let L : Set X := tsupport u₀ ∩
      Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' K)
    have hLc : IsCompact L := hu₀.hasProperOrbitSupport K hKc
    let T : Set G := {g : G | (g • L ∩ K).Nonempty}
    have hTc : IsCompact T := ProperSMul.isCompact_setOfPred_inter_nonempty hLc hKc
    refine HasCompactSupport.of_support_subset_isCompact (hTc.prod hLc) ?_
    intro ⟨g, y⟩ hgy
    simp only [Function.mem_support, ne_eq, Φ] at hgy
    have hfgy : g • y ∈ K := subset_tsupport f (left_ne_zero_of_mul hgy)
    have hu₀y : y ∈ tsupport u₀ := subset_tsupport u₀ (right_ne_zero_of_mul hgy)
    have hyL : y ∈ L := ⟨hu₀y, ⟨g • y, hfgy, Quotient.sound ⟨g, rfl⟩⟩⟩
    exact ⟨⟨g • y, mem_smul_set.mpr ⟨y, hyL, rfl⟩, hfgy⟩, hyL⟩
  have hΦ_int : Integrable Φ (μG.prod μX) := hΦ_cont.integrable_of_hasCompactSupport hΦ_supp
  rw [← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int]
  have hzero : ∀ y : X, (∫ g : G, Φ (g, y) ∂μG) = 0 := by
    intro y
    change (∫ g : G, f (g • y) * u₀ y ∂μG) = 0
    have hrew : (fun g : G ↦ f (g • y) * u₀ y) = fun g : G ↦ u₀ y * f (g • y) := by
      ext g
      ring
    rw [hrew, integral_const_mul, ← rightOrbitIntegral_def, hf y, mul_zero]
  simp [hzero]

/-- If `f₁, f₂ ∈ C_c(X, ℝ)` have the same right-invariant orbit integral on `X / G`, then their
integrals against any `G`-invariant measure `μX` finite on compacts coincide. -/
theorem integral_eq_of_rightOrbitIntegralLinearMap_eq {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    {f₁ f₂ : C_c(X, ℝ)}
    (h : rightOrbitIntegralLinearMap G μG f₁ = rightOrbitIntegralLinearMap G μG f₂) :
    ∫ x : X, f₁ x ∂μX = ∫ x : X, f₂ x ∂μX := by
  have hsub : ∫ x : X, (f₁ - f₂ : C_c(X, ℝ)) x ∂μX = 0 := by
    refine integral_eq_zero_of_rightOrbitIntegral_eq_zero μX μG fun x ↦ ?_
    have hmk := congrArg (fun φ : C_c(Quotient (MulAction.orbitRel G X), ℝ) ↦
      φ (Quotient.mk (MulAction.orbitRel G X) x)) (sub_eq_zero.mpr h)
    rw [← rightOrbitIntegralLinearMap_apply_mk, map_sub]
    exact hmk
  have hdiff : ∫ x : X, (f₁ x - f₂ x) ∂μX = 0 := hsub
  rwa [integral_sub f₁.integrable f₂.integrable, sub_eq_zero] at hdiff

/-- Right-invariant Bruhat section `C_c(X / G, ℝ) →ₗ[ℝ] C_c(X, ℝ)` constructed from a left Bruhat
function `u₀` for `μG.inv`, satisfying `rightOrbitIntegralLinearMap G μG (s φ) = φ`. -/
theorem exists_rightInverse_rightOrbitIntegralLinearMap (G X : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X]
    [MulAction G X] [ProperSMul G X] (μG : Measure G) [μG.IsHaarMeasure]
    [μG.IsMulRightInvariant] :
    ∃ s : C_c(Quotient (MulAction.orbitRel G X), ℝ) →ₗ[ℝ] C_c(X, ℝ),
      (∀ φ, 0 ≤ φ → 0 ≤ s φ) ∧
      ∀ φ, rightOrbitIntegralLinearMap G μG (s φ) = φ := by
  let ν : Measure G := μG.inv
  let _ : ν.IsHaarMeasure := ⟨⟩
  obtain ⟨u₀, hu₀⟩ := exists_isBruhatFunction G X ν
  refine ⟨hu₀.liftCompactlySupported, fun φ hφ ↦ ?_, fun φ ↦ ?_⟩
  · simpa using hu₀.liftCompactlySupported_mono hφ
  · ext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rw [rightOrbitIntegralLinearMap_apply_mk, rightOrbitIntegral_def]
    have hinv : (∫ g : G, hu₀.liftCompactlySupported φ (g • x) ∂μG) =
        ∫ g : G, hu₀.liftCompactlySupported φ (g⁻¹ • x) ∂ν := by
      have hm : Measurable (Inv.inv : G → G) := continuous_inv.measurable
      have hae : AEStronglyMeasurable
          (fun g : G ↦ hu₀.liftCompactlySupported φ (g⁻¹ • x)) (Measure.map Inv.inv μG) := by
        have hcont : Continuous (fun g : G ↦ hu₀.liftCompactlySupported φ (g⁻¹ • x)) :=
          (hu₀.liftCompactlySupported φ).continuous.comp (continuous_inv.smul continuous_const)
        exact hcont.aestronglyMeasurable
      have hmap := integral_map hm.aemeasurable hae
      simpa [ν, Measure.inv_def, inv_inv] using hmap.symm
    rw [hinv, ← orbitIntegral_def, ← orbitIntegralLinearMap_apply_mk]
    exact congrArg (fun ψ : C_c(Quotient (MulAction.orbitRel G X), ℝ) ↦
      ψ (Quotient.mk (MulAction.orbitRel G X) x))
      (hu₀.orbitIntegralLinearMap_liftCompactlySupported φ)

/-- The canonical positive linear functional on `C_c(X / G, ℝ)` associated to a measure `μX` finite
on compact sets of `X` and a unimodular Haar measure `μG` on `G`. When `μX` is `G`-invariant and
`μG` is σ-finite, its values on orbit averages depend only on `μX` and `μG`. -/
def orbitQuotientPositiveLinearMap (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] :
    C_c(Quotient (MulAction.orbitRel G X), ℝ) →ₚ[ℝ] ℝ :=
  let hsec := exists_rightInverse_rightOrbitIntegralLinearMap G X μG
  let s := Classical.choose hsec
  PositiveLinearMap.mk₀
    { toFun := fun φ ↦ ∫ x : X, s φ x ∂μX
      map_add' := fun φ₁ φ₂ ↦ by
        rw [map_add]
        exact integral_add (s φ₁).integrable (s φ₂).integrable
      map_smul' := fun c φ ↦ by
        rw [map_smul]
        simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        exact integral_const_mul c (s φ) }
    fun φ hφ ↦ integral_nonneg fun x ↦ (Classical.choose_spec hsec).1 φ hφ x

/-- Characterizing equation of `orbitQuotientPositiveLinearMap`: evaluating on an orbit average
`rightOrbitIntegralLinearMap G μG f` gives `∫ x, f x ∂μX`. -/
@[simp]
theorem orbitQuotientPositiveLinearMap_orbitAverage {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (f : C_c(X, ℝ)) :
    orbitQuotientPositiveLinearMap G μX μG (rightOrbitIntegralLinearMap G μG f) =
      ∫ x : X, f x ∂μX := by
  let hsec := exists_rightInverse_rightOrbitIntegralLinearMap G X μG
  let s := Classical.choose hsec
  change ∫ x : X, s (rightOrbitIntegralLinearMap G μG f) x ∂μX = ∫ x : X, f x ∂μX
  exact integral_eq_of_rightOrbitIntegralLinearMap_eq μX μG
    ((Classical.choose_spec hsec).2 (rightOrbitIntegralLinearMap G μG f))

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- A Borel measure `μ` on the orbit quotient `X / G` is the *quotient Radon measure* induced by
`μX` and `μG` if `μ` is regular (Radon) and satisfies Bourbaki's disintegration formula
`∫ x, f x ∂μX = ∫ q, (rightOrbitIntegralLinearMap G μG f) q ∂μ` for every `f ∈ C_c(X, ℝ)`. -/
structure IsQuotientRadonMeasure (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) (μG : Measure G) [IsFiniteMeasureOnCompacts μG] [μG.IsMulRightInvariant]
    (μ : Measure (Quotient (MulAction.orbitRel G X))) : Prop where
  /-- Regularity (Radon property) of the quotient measure `μ`. -/
  regular : μ.Regular
  /-- Quotient integration formula on `C_c(X, ℝ)`. -/
  integral_eq : ∀ f : C_c(X, ℝ),
    ∫ x : X, f x ∂μX =
      ∫ q : Quotient (MulAction.orbitRel G X), rightOrbitIntegralLinearMap G μG f q ∂μ

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Equivalence characterizing `IsQuotientRadonMeasure G μX μG μ`. -/
theorem isQuotientRadonMeasure_iff {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) (μG : Measure G) [IsFiniteMeasureOnCompacts μG] [μG.IsMulRightInvariant]
    (μ : Measure (Quotient (MulAction.orbitRel G X))) :
    IsQuotientRadonMeasure G μX μG μ ↔
      μ.Regular ∧
      ∀ f : C_c(X, ℝ),
        ∫ x : X, f x ∂μX =
          ∫ q : Quotient (MulAction.orbitRel G X), rightOrbitIntegralLinearMap G μG f q ∂μ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- The canonical quotient Radon measure on `X / G` constructed via the Riesz–Markov–Kakutani
representation theorem applied to `orbitQuotientPositiveLinearMap G μX μG`. -/
def orbitQuotientRadonMeasure (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] :
    Measure (Quotient (MulAction.orbitRel G X)) :=
  have : LocallyCompactSpace (Quotient (MulAction.orbitRel G X)) :=
    (MulAction.isOpenQuotientMap_quotientMk :
      IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X))).locallyCompactSpace
  RealRMK.rieszMeasure (orbitQuotientPositiveLinearMap G μX μG)

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Definitional unfolding of `orbitQuotientRadonMeasure` as the Riesz measure of
`orbitQuotientPositiveLinearMap`. -/
theorem orbitQuotientRadonMeasure_def {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] :
    orbitQuotientRadonMeasure G μX μG =
      let _ : LocallyCompactSpace (Quotient (MulAction.orbitRel G X)) :=
        (MulAction.isOpenQuotientMap_quotientMk :
          IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X))).locallyCompactSpace
      RealRMK.rieszMeasure (orbitQuotientPositiveLinearMap G μX μG) :=
  rfl

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- The quotient Radon measure `orbitQuotientRadonMeasure G μX μG` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_orbitQuotientRadonMeasure (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] :
    IsFiniteMeasureOnCompacts (orbitQuotientRadonMeasure G μX μG) := by
  let _ : LocallyCompactSpace (Quotient (MulAction.orbitRel G X)) :=
    (MulAction.isOpenQuotientMap_quotientMk :
      IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X))).locallyCompactSpace
  have hreg : (orbitQuotientRadonMeasure G μX μG).Regular := by
    dsimp [orbitQuotientRadonMeasure]
    infer_instance
  exact hreg.toIsFiniteMeasureOnCompacts

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- The quotient Radon measure `orbitQuotientRadonMeasure G μX μG` is σ-finite. -/
theorem sigmaFinite_orbitQuotientRadonMeasure (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] :
    SigmaFinite (orbitQuotientRadonMeasure G μX μG) := by
  let Q := Quotient (MulAction.orbitRel G X)
  let _ : LocallyCompactSpace Q :=
    (MulAction.isOpenQuotientMap_quotientMk :
      IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X))).locallyCompactSpace
  let _ : SigmaCompactSpace Q := sigmaCompactSpace_quotient
  let _ : IsFiniteMeasureOnCompacts (orbitQuotientRadonMeasure G μX μG) :=
    isFiniteMeasureOnCompacts_orbitQuotientRadonMeasure G μX μG
  exact (orbitQuotientRadonMeasure G μX μG).finiteSpanningSetsInCompact.sigmaFinite

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- `orbitQuotientRadonMeasure G μX μG` satisfies `IsQuotientRadonMeasure G μX μG`. -/
theorem isQuotientRadonMeasure_orbitQuotientRadonMeasure (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] :
    IsQuotientRadonMeasure G μX μG (orbitQuotientRadonMeasure G μX μG) := by
  let _ : LocallyCompactSpace (Quotient (MulAction.orbitRel G X)) :=
    (MulAction.isOpenQuotientMap_quotientMk :
      IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X))).locallyCompactSpace
  refine ⟨by dsimp [orbitQuotientRadonMeasure]; infer_instance, fun f ↦ ?_⟩
  dsimp [orbitQuotientRadonMeasure]
  rw [RealRMK.integral_rieszMeasure, orbitQuotientPositiveLinearMap_orbitAverage]

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Existence and uniqueness of the quotient Radon measure on `X / G` (Bourbaki, *Integration*,
Ch. VII, §2, n.2, Prop. 4): given a `G`-invariant measure `μX` finite on compact sets on a locally
compact Hausdorff second-countable space `X` and a unimodular Haar measure `μG` on `G`,
there exists a unique regular Borel measure `μ` on `X / G` satisfying the quotient integral formula
`∫ x, f x ∂μX = ∫ q, (∫ g, f (g • x_q) ∂μG) ∂μ` for all `f ∈ C_c(X, ℝ)`. -/
theorem existsUnique_isQuotientRadonMeasure (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] :
    ∃! μ : Measure (Quotient (MulAction.orbitRel G X)),
      IsQuotientRadonMeasure G μX μG μ := by
  let Q := Quotient (MulAction.orbitRel G X)
  let _ : LocallyCompactSpace Q :=
    (MulAction.isOpenQuotientMap_quotientMk :
      IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X))).locallyCompactSpace
  have hμ₀ := isQuotientRadonMeasure_orbitQuotientRadonMeasure G μX μG
  refine ⟨orbitQuotientRadonMeasure G μX μG, hμ₀, fun ν hν ↦ ?_⟩
  let _ : (orbitQuotientRadonMeasure G μX μG).Regular := hμ₀.regular
  let _ : ν.Regular := hν.regular
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  obtain ⟨s, -, hs⟩ := exists_rightInverse_rightOrbitIntegralLinearMap G X μG
  rw [← hs φ, ← hν.integral_eq (s φ), hμ₀.integral_eq (s φ)]

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Unfolding formula for real `ϕ ∈ C_c(X, ℝ)` against `orbitQuotientRadonMeasure` via `q.out`. -/
theorem integral_orbitQuotientRadonMeasure_out {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (ϕ : C_c(X, ℝ)) :
    ∫ x : X, ϕ x ∂μX =
      ∫ q : Quotient (MulAction.orbitRel G X),
        (∫ g : G, ϕ (g • q.out) ∂μG) ∂(orbitQuotientRadonMeasure G μX μG) := by
  let Q := Quotient (MulAction.orbitRel G X)
  let _ : LocallyCompactSpace Q :=
    (MulAction.isOpenQuotientMap_quotientMk :
      IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X))).locallyCompactSpace
  have hbase : ∫ x : X, ϕ x ∂μX =
      ∫ q : Q, rightOrbitIntegralLinearMap G μG ϕ q ∂(orbitQuotientRadonMeasure G μX μG) := by
    dsimp [orbitQuotientRadonMeasure]
    rw [RealRMK.integral_rieszMeasure, orbitQuotientPositiveLinearMap_orbitAverage]
  rw [hbase]
  congr 1 with q
  have hq : Quotient.mk (MulAction.orbitRel G X) q.out = q := Quotient.out_eq q
  conv_lhs => rw [← hq, rightOrbitIntegralLinearMap_apply_mk, rightOrbitIntegral_def]

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Complex-valued quotient integration formula on `C_c(X, ℂ)` for `orbitQuotientRadonMeasure`. -/
theorem integral_orbitQuotientRadonMeasure_complex_out {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (ϕ : C_c(X, ℂ)) :
    ∫ x : X, ϕ x ∂μX =
      ∫ q : Quotient (MulAction.orbitRel G X),
        (∫ g : G, ϕ (g • q.out) ∂μG) ∂(orbitQuotientRadonMeasure G μX μG) := by
  let Q := Quotient (MulAction.orbitRel G X)
  let μ := orbitQuotientRadonMeasure G μX μG
  let ϕRe : C_c(X, ℝ) :=
    { toFun := fun x ↦ (ϕ x).re
      continuous_toFun := Complex.continuous_re.comp ϕ.continuous
      hasCompactSupport' := ϕ.hasCompactSupport.comp_left Complex.zero_re }
  let ϕIm : C_c(X, ℝ) :=
    { toFun := fun x ↦ (ϕ x).im
      continuous_toFun := Complex.continuous_im.comp ϕ.continuous
      hasCompactSupport' := ϕ.hasCompactSupport.comp_left Complex.zero_im }
  have hdecomp : ∀ x : X, ϕ x = (ϕRe x : ℂ) + Complex.I * (ϕIm x : ℂ) := by
    intro x
    change ϕ x = ((ϕ x).re : ℂ) + Complex.I * ((ϕ x).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hRe := integral_orbitQuotientRadonMeasure_out μX μG ϕRe
  have hIm := integral_orbitQuotientRadonMeasure_out μX μG ϕIm
  have hL : ∫ x : X, ϕ x ∂μX =
      ((∫ x : X, ϕRe x ∂μX : ℝ) : ℂ) + Complex.I * ((∫ x : X, ϕIm x ∂μX : ℝ) : ℂ) := by
    simp_rw [hdecomp]
    have hadd := integral_add (μ := μX)
      (f := fun x : X ↦ (ϕRe x : ℂ)) (g := fun x : X ↦ Complex.I * (ϕIm x : ℂ))
      ϕRe.integrable.ofReal (ϕIm.integrable.ofReal.const_mul Complex.I)
    rw [hadd, integral_complex_ofReal, integral_const_mul, integral_complex_ofReal]
  let _ : LocallyCompactSpace Q :=
    (MulAction.isOpenQuotientMap_quotientMk :
      IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X))).locallyCompactSpace
  have hμ_reg : μ.Regular := by
    dsimp [μ, orbitQuotientRadonMeasure]
    infer_instance
  let _ := hμ_reg
  let FRe : C_c(Q, ℝ) := rightOrbitIntegralLinearMap G μG ϕRe
  let FIm : C_c(Q, ℝ) := rightOrbitIntegralLinearMap G μG ϕIm
  have hR_eq : ∀ q : Q, (∫ g : G, ϕRe (g • q.out) ∂μG) = FRe q := by
    intro q
    have hq : Quotient.mk (MulAction.orbitRel G X) q.out = q := Quotient.out_eq q
    conv_rhs => rw [← hq]
    rfl
  have hI_eq : ∀ q : Q, (∫ g : G, ϕIm (g • q.out) ∂μG) = FIm q := by
    intro q
    have hq : Quotient.mk (MulAction.orbitRel G X) q.out = q := Quotient.out_eq q
    conv_rhs => rw [← hq]
    rfl
  have hinner : ∀ q : Q,
      (∫ g : G, ϕ (g • q.out) ∂μG) = (FRe q : ℂ) + Complex.I * (FIm q : ℂ) := by
    intro q
    have hslice_re : Integrable (fun g : G ↦ (ϕRe (g • q.out) : ℂ)) μG :=
      (integrable_smul_of_hasProperOrbitSupport μG ϕRe.continuous
        (HasCompactSupport.hasProperOrbitSupport (G := G) ϕRe.hasCompactSupport) q.out).ofReal
    have hslice_im : Integrable (fun g : G ↦ (ϕIm (g • q.out) : ℂ)) μG :=
      (integrable_smul_of_hasProperOrbitSupport μG ϕIm.continuous
        (HasCompactSupport.hasProperOrbitSupport (G := G) ϕIm.hasCompactSupport) q.out).ofReal
    simp_rw [hdecomp]
    have hadd_slice := integral_add (μ := μG)
      (f := fun g : G ↦ (ϕRe (g • q.out) : ℂ))
      (g := fun g : G ↦ Complex.I * (ϕIm (g • q.out) : ℂ))
      hslice_re (hslice_im.const_mul Complex.I)
    rw [hadd_slice, integral_complex_ofReal, integral_const_mul, integral_complex_ofReal,
      hR_eq q, hI_eq q]
  simp_rw [hinner]
  rw [hL, hRe, hIm]
  simp_rw [hR_eq, hI_eq]
  have haddQ := integral_add (μ := μ)
    (f := fun q : Q ↦ (FRe q : ℂ)) (g := fun q : Q ↦ Complex.I * (FIm q : ℂ))
    FRe.integrable.ofReal (FIm.integrable.ofReal.const_mul Complex.I)
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul]
  exact haddQ.symm

end QuotientRadonMeasure

section SubgroupInvariance

/-- For any subgroup `H` of a Borel topological group `G`, left translation by elements of `H` is
measurable. -/
theorem measurableConstSMul_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) :
    MeasurableConstSMul H G := by
  infer_instance

/-- Any left-invariant measure `μG` on a Borel topological group `G` is invariant under the left
multiplication action of every subgroup `H ≤ G`. -/
theorem smulInvariantMeasure_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)
    (μG : Measure G) [μG.IsMulLeftInvariant] : SMulInvariantMeasure H G μG := by
  have : MeasurableConstSMul G G := inferInstance
  infer_instance

/-- Scoped instance for `SMulInvariantMeasure H G μG` from `μG.IsMulLeftInvariant`. -/
scoped instance instSMulInvariantMeasureSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)
    (μG : Measure G) [μG.IsMulLeftInvariant] : SMulInvariantMeasure H G μG :=
  smulInvariantMeasure_subgroup H μG

end SubgroupInvariance

end ProperSMul

/-! ### Counting Measure on Discrete Topological Groups -/

section DiscreteCountHaar

namespace MeasureTheory.Measure

/-- Counting measure on a discrete topological group is a Haar measure. -/
theorem isHaarMeasure_count {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] :
    (Measure.count : Measure G).IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    have hfin : K.Finite := hK.finite_of_discrete
    rw [Measure.count_apply hfin.measurableSet]
    exact_mod_cast hfin.encard_lt_top
  open_pos U _ hUne := by
    obtain ⟨g, hg⟩ := hUne
    have hle : (1 : ℝ≥0∞) ≤ Measure.count U := by
      calc
        (1 : ℝ≥0∞) = Measure.count ({g} : Set G) := (Measure.count_singleton g).symm
        _ ≤ Measure.count U := measure_mono (singleton_subset_iff.mpr hg)
    exact (lt_of_lt_of_le zero_lt_one hle).ne'

/-- Counting measure on any measurable group is inversion-invariant. -/
theorem isInvInvariant_count {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableInv G] :
    (Measure.count : Measure G).IsInvInvariant := by
  constructor
  rw [Measure.inv_def]
  ext s hs
  rw [Measure.map_apply measurable_inv hs, Measure.count_apply hs,
    Measure.count_apply (measurable_inv hs)]
  have hpre : Inv.inv ⁻¹' s = (Equiv.inv G) '' s := by
    ext g
    simp [Equiv.inv]
  rw [hpre, (Equiv.inv G).injective.encard_image s]

end MeasureTheory.Measure

namespace ProperSMul

/-- Scoped Haar-measure instance for counting measure on a discrete topological group. -/
scoped instance instIsHaarMeasureCount {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] :
    (Measure.count : Measure G).IsHaarMeasure :=
  Measure.isHaarMeasure_count

/-- Scoped inversion-invariance instance for counting measure on a measurable group. -/
scoped instance instIsInvInvariantCount {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableInv G] :
    (Measure.count : Measure G).IsInvInvariant :=
  Measure.isInvInvariant_count

end ProperSMul

end DiscreteCountHaar

/-! ### Idelic and `S`-Idelic Specializations for Number Fields -/

section IdelicSpecializations

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

section IdeleGroup

variable (F : Type*) [Field F] [NumberField F]

namespace NumberField

namespace IdeleGroup

/-- The idele group `𝕀_F` of a number field is σ-compact in its units topology. -/
theorem sigmaCompactSpace :
    SigmaCompactSpace (IdeleGroup (𝓞 F) F) := by
  have : Countable (𝓞 F) := Countable.of_moduleFinite (R := ℤ)
  infer_instance

end IdeleGroup

private theorem countable_heightOneSpectrum_aux :
    Countable (HeightOneSpectrum (𝓞 F)) := by
  have : Countable (𝓞 F) := Countable.of_moduleFinite (R := ℤ)
  let gen : HeightOneSpectrum (𝓞 F) → Set (𝓞 F) := fun v ↦
    ((IsNoetherian.noetherian v.asIdeal).choose : Finset (𝓞 F))
  have hspan : ∀ v : HeightOneSpectrum (𝓞 F),
      Ideal.span (gen v) = v.asIdeal := fun v ↦
    (IsNoetherian.noetherian v.asIdeal).choose_spec
  let toFinset : HeightOneSpectrum (𝓞 F) → Finset (𝓞 F) := fun v ↦
    (IsNoetherian.noetherian v.asIdeal).choose
  have hinj : Function.Injective toFinset := by
    intro v₁ v₂ h
    apply HeightOneSpectrum.ext
    rw [← hspan v₁, ← hspan v₂]
    exact congrArg (fun s : Finset (𝓞 F) ↦ Ideal.span (s : Set (𝓞 F))) h
  exact hinj.countable

/-- The `S`-integral finite ideles of a number field for any finite set `S` of finite places have a
second-countable topology. -/
theorem secondCountableTopology_sIntegralUnits
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SecondCountableTopology
      (FiniteAdeleRing.sIntegralUnits (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))) := by
  have : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum_aux F
  let _ : ∀ v : HeightOneSpectrum (𝓞 F), IsNonarchimedeanLocalField (v.adicCompletion F) :=
    fun _ ↦ inferInstance
  have : ∀ v : HeightOneSpectrum (𝓞 F), SecondCountableTopology ((v.adicCompletion F)ˣ) :=
    fun v ↦
      ((Homeomorph.refl (v.adicCompletion F)).prodCongr
        MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
          Units.isClosedEmbedding_embedProduct |>.isEmbedding.secondCountableTopology
  exact (FiniteAdeleRing.isEmbedding_coe_sIntegralUnits S.finite_toSet).secondCountableTopology

/-- The finite idele group `𝔸ᶠ[𝓞 F, F]ˣ` of a number field is second countable in its units
topology, covered by the countable family of open subgroups `sIntegralUnits (𝓞 F) F S` as `S`
ranges over `Finset (HeightOneSpectrum (𝓞 F))`. -/
theorem secondCountableTopology_finiteIdeles :
    SecondCountableTopology (FiniteAdeleRing (𝓞 F) F)ˣ := by
  have : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum_aux F
  have : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      SecondCountableTopology
        ((FiniteAdeleRing.sIntegralUnits (𝓞 F) F (S : Set _) :
          Set (FiniteAdeleRing (𝓞 F) F)ˣ)) :=
    fun S ↦ NumberField.secondCountableTopology_sIntegralUnits F S
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun S : Finset (HeightOneSpectrum (𝓞 F)) ↦
      (FiniteAdeleRing.sIntegralUnits (𝓞 F) F (S : Set _) :
        Set (FiniteAdeleRing (𝓞 F) F)ˣ))
    (fun S ↦ TauCeti.isOpen_sIntegralUnits (𝓞 F) F (S : Set _)) ?_
  refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
  exact FiniteAdeleRing.exists_finset_mem_sIntegralUnits x

namespace IdeleGroup

/-- The idele group `𝕀_F` of a number field is second countable in its units topology. -/
theorem secondCountableTopology :
    SecondCountableTopology (IdeleGroup (𝓞 F) F) := by
  have : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F)ˣ :=
    NumberField.secondCountableTopology_finiteIdeles F
  have : SecondCountableTopology (InfiniteAdeleRing F) :=
    (InfiniteAdeleRing.homeomorphMixedSpace F).secondCountableTopology
  have : SecondCountableTopology (InfiniteAdeleRing F)ˣ :=
    ((Homeomorph.refl (InfiniteAdeleRing F)).prodCongr
      MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
        Units.isClosedEmbedding_embedProduct |>.isEmbedding.secondCountableTopology
  exact (ContinuousMulEquiv.prodUnits (M := InfiniteAdeleRing F)
    (N := FiniteAdeleRing (𝓞 F) F)).toHomeomorph.secondCountableTopology

end IdeleGroup

namespace IdeleClassGroup

/-- The idele class group `C_F = 𝕀_F / Fˣ` of a number field is second countable. -/
theorem secondCountableTopology :
    SecondCountableTopology (IdeleClassGroup (𝓞 F) F) := by
  have : SecondCountableTopology (IdeleGroup (𝓞 F) F) :=
    NumberField.IdeleGroup.secondCountableTopology F
  exact (QuotientGroup.isOpenQuotientMap_mk :
    IsOpenQuotientMap (QuotientGroup.mk : IdeleGroup (𝓞 F) F → IdeleClassGroup (𝓞 F) F))
      |>.secondCountableTopology

end IdeleClassGroup

namespace IdeleGroup

/-- The diagonal subgroup `Fˣ` of principal ideles of a number field is countable. -/
theorem countable_principalSubgroup :
    Countable (IdeleGroup.principalSubgroup (𝓞 F) F) := by
  have : Countable F := Countable.of_moduleFinite (R := ℚ)
  have hfun : ∀ x : IdeleGroup.principalSubgroup (𝓞 F) F,
      ∃ a : F, (x.1 : AdeleRing (𝓞 F) F) = algebraMap F (AdeleRing (𝓞 F) F) a := by
    rintro ⟨x, hx⟩
    rw [IdeleGroup.mem_principalSubgroup_iff] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, ha.symm⟩
  choose f hf using hfun
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Units.ext
    rw [hf x, hf y, hxy]
  exact hinj.countable

/-- The diagonal subgroup `Fˣ` of principal ideles is discrete in `𝕀_F`. -/
theorem discreteTopology_principalSubgroup :
    DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 F) F) := by
  let f : IdeleGroup.principalSubgroup (𝓞 F) F → AdeleRing.principalSubgroup (𝓞 F) F :=
    fun x ↦ ⟨(x.1 : AdeleRing (𝓞 F) F),
      (IdeleGroup.mem_principalSubgroup_iff (𝓞 F) F x.1).mp x.2⟩
  have hf_cont : Continuous f :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (Units.ext (congrArg Subtype.val hxy))
  rw [discreteTopology_iff_isOpen_singleton_one]
  have h1 : ({(1 : IdeleGroup.principalSubgroup (𝓞 F) F)} :
      Set (IdeleGroup.principalSubgroup (𝓞 F) F)) = f ⁻¹' {f 1} := by
    ext x
    simp [hf_inj.eq_iff]
  rw [h1]
  exact (isOpen_discrete {f 1}).preimage hf_cont

/-- The left-multiplication action of the principal ideles `Fˣ` on `𝕀_F` is proper. -/
theorem properSMul_principalSubgroup :
    ProperSMul (IdeleGroup.principalSubgroup (𝓞 F) F) (IdeleGroup (𝓞 F) F) := by
  let _ : IsClosed (IdeleGroup.principalSubgroup (𝓞 F) F : Set (IdeleGroup (𝓞 F) F)) :=
    IdeleGroup.isClosed_principalSubgroup F
  infer_instance

/-- Existence of a Bruhat function on the idele group `𝕀_F` for the closed subgroup of principal
ideles `Fˣ` equipped with any Haar measure `μ` (such as counting measure). -/
theorem exists_isBruhatFunction_principalSubgroup
    [MeasurableSpace (IdeleGroup.principalSubgroup (𝓞 F) F)]
    [BorelSpace (IdeleGroup.principalSubgroup (𝓞 F) F)]
    (μ : Measure (IdeleGroup.principalSubgroup (𝓞 F) F)) [μ.IsHaarMeasure] :
    ∃ u₀ : IdeleGroup (𝓞 F) F → ℝ,
      ProperSMul.IsBruhatFunction (IdeleGroup.principalSubgroup (𝓞 F) F) μ u₀ := by
  have : SigmaCompactSpace (IdeleGroup (𝓞 F) F) :=
    NumberField.IdeleGroup.sigmaCompactSpace F
  have : ProperSMul (IdeleGroup.principalSubgroup (𝓞 F) F) (IdeleGroup (𝓞 F) F) :=
    NumberField.IdeleGroup.properSMul_principalSubgroup F
  exact ProperSMul.exists_isBruhatFunction (IdeleGroup.principalSubgroup (𝓞 F) F)
    (IdeleGroup (𝓞 F) F) μ

end IdeleGroup

end NumberField

namespace ProperSMul

/-- Scoped σ-compactness instance for `IdeleGroup (𝓞 F) F`. -/
scoped instance instSigmaCompactSpaceIdeleGroup :
    SigmaCompactSpace (IdeleGroup (𝓞 F) F) :=
  NumberField.IdeleGroup.sigmaCompactSpace F

/-- Scoped second-countability instance for `(FiniteAdeleRing (𝓞 F) F)ˣ`. -/
scoped instance instSecondCountableTopologyFiniteIdeles :
    SecondCountableTopology (FiniteAdeleRing (𝓞 F) F)ˣ :=
  NumberField.secondCountableTopology_finiteIdeles F

/-- Scoped second-countability instance for `IdeleGroup (𝓞 F) F`. -/
scoped instance instSecondCountableTopologyIdeleGroup :
    SecondCountableTopology (IdeleGroup (𝓞 F) F) :=
  NumberField.IdeleGroup.secondCountableTopology F

/-- Scoped second-countability instance for `IdeleClassGroup (𝓞 F) F`. -/
scoped instance instSecondCountableTopologyIdeleClassGroup :
    SecondCountableTopology (IdeleClassGroup (𝓞 F) F) :=
  NumberField.IdeleClassGroup.secondCountableTopology F

/-- Scoped countability instance for `IdeleGroup.principalSubgroup (𝓞 F) F`. -/
scoped instance instCountablePrincipalSubgroup :
    Countable (IdeleGroup.principalSubgroup (𝓞 F) F) :=
  NumberField.IdeleGroup.countable_principalSubgroup F

/-- Scoped discrete-topology instance for `IdeleGroup.principalSubgroup (𝓞 F) F`. -/
scoped instance instDiscreteTopologyPrincipalSubgroup :
    DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 F) F) :=
  NumberField.IdeleGroup.discreteTopology_principalSubgroup F

/-- Scoped proper-action instance for `IdeleGroup.principalSubgroup (𝓞 F) F ↷ 𝕀_F`. -/
scoped instance instProperSMulPrincipalSubgroup :
    ProperSMul (IdeleGroup.principalSubgroup (𝓞 F) F) (IdeleGroup (𝓞 F) F) :=
  NumberField.IdeleGroup.properSMul_principalSubgroup F

end ProperSMul

end IdeleGroup

section SIdeles

section

variable (F : Type*) [Field F] [NumberField F]

private theorem continuous_toFiniteIdele_aux :
    Continuous (IdeleGroup.toFiniteIdele (𝓞 F) F) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · have h1 : (Units.val ∘ ⇑(IdeleGroup.toFiniteIdele (𝓞 F) F)) =
        fun x : IdeleGroup (𝓞 F) F ↦ (x : AdeleRing (𝓞 F) F).2 :=
      funext fun x ↦ IdeleGroup.coe_toFiniteIdele (𝓞 F) F x
    rw [h1]
    exact continuous_snd.comp Units.continuous_val
  · have h2 : ((fun u : (FiniteAdeleRing (𝓞 F) F)ˣ ↦ (↑u⁻¹ : FiniteAdeleRing (𝓞 F) F)) ∘
        ⇑(IdeleGroup.toFiniteIdele (𝓞 F) F)) =
        fun x : IdeleGroup (𝓞 F) F ↦ (↑x⁻¹ : AdeleRing (𝓞 F) F).2 :=
      funext fun x ↦ by
        dsimp only [Function.comp_apply]
        rw [← map_inv]
        exact IdeleGroup.coe_toFiniteIdele (𝓞 F) F x⁻¹
    change Continuous ((fun u : (FiniteAdeleRing (𝓞 F) F)ˣ ↦ (↑u⁻¹ : FiniteAdeleRing (𝓞 F) F)) ∘
      ⇑(IdeleGroup.toFiniteIdele (𝓞 F) F))
    rw [h2]
    exact continuous_snd.comp Units.continuous_coe_inv

variable (S : Set (HeightOneSpectrum (𝓞 F)))

namespace NumberField.IdeleGroup

/-- The subgroup `sIdeles F S` (`𝕀_{F,S}`) is an open subgroup of `𝕀_F`. -/
theorem isOpen_sIdeles :
    IsOpen (sIdeles F S : Set (IdeleGroup (𝓞 F) F)) := by
  have hpre : (sIdeles F S : Set (IdeleGroup (𝓞 F) F)) =
      IdeleGroup.toFiniteIdele (𝓞 F) F ⁻¹'
        (FiniteAdeleRing.sIntegralUnits (𝓞 F) F
          (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 F) S) :
            Set (FiniteAdeleRing (𝓞 F) F)ˣ) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, FiniteAdeleRing.mem_sIntegralUnits_iff,
      mem_sIdeles_iff, HeightOneSpectrum.mem_primesAbove_iff, IdeleGroup.coe_toFiniteIdele,
      HeightOneSpectrum.coe_ideleFiniteCoord]
    exact Iff.rfl
  rw [hpre]
  exact (TauCeti.isOpen_sIntegralUnits (𝓞 F) F _).preimage
    (continuous_toFiniteIdele_aux F)

/-- The subgroup `sIdeles F S` (`𝕀_{F,S}`) is a closed subgroup of `𝕀_F`. -/
theorem isClosed_sIdeles :
    IsClosed (sIdeles F S : Set (IdeleGroup (𝓞 F) F)) :=
  Subgroup.isClosed_of_isOpen _ (NumberField.IdeleGroup.isOpen_sIdeles F S)

/-- `sIdeles F S` is locally compact in the subspace topology from `𝕀_F`. -/
theorem locallyCompactSpace_sIdeles :
    LocallyCompactSpace (sIdeles F S) :=
  (NumberField.IdeleGroup.isClosed_sIdeles F S).locallyCompactSpace

/-- `sIdeles F S` is σ-compact in the subspace topology from `𝕀_F`. -/
theorem sigmaCompactSpace_sIdeles :
    SigmaCompactSpace (sIdeles F S) := by
  have : SigmaCompactSpace (IdeleGroup (𝓞 F) F) :=
    NumberField.IdeleGroup.sigmaCompactSpace F
  exact (NumberField.IdeleGroup.isClosed_sIdeles F S).sigmaCompactSpace

/-- `sIdeles F S` is second countable in the subspace topology from `𝕀_F`. -/
theorem secondCountableTopology_sIdeles :
    SecondCountableTopology (sIdeles F S) := by
  have : SecondCountableTopology (IdeleGroup (𝓞 F) F) :=
    NumberField.IdeleGroup.secondCountableTopology F
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- The subgroup of principal `S`-ideles (`𝒪_{F,S}ˣ` embedded diagonally inside `𝕀_{F,S}`). -/
def sUnitsSubgroup : Subgroup (sIdeles F S) :=
  (IdeleGroup.principalSubgroup (𝓞 F) F).comap (sIdeles F S).subtype

/-- Definitional characterization of `NumberField.IdeleGroup.sUnitsSubgroup`. -/
theorem sUnitsSubgroup_def :
    NumberField.IdeleGroup.sUnitsSubgroup F S =
      (IdeleGroup.principalSubgroup (𝓞 F) F).comap (sIdeles F S).subtype :=
  rfl

end NumberField.IdeleGroup

end

namespace NumberField.IdeleGroup

/-- Membership criterion for `NumberField.IdeleGroup.sUnitsSubgroup`. -/
@[simp, grind =]
theorem mem_sUnitsSubgroup_iff {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {x : sIdeles F S} :
    x ∈ NumberField.IdeleGroup.sUnitsSubgroup F S ↔
      (x : IdeleGroup (𝓞 F) F) ∈ IdeleGroup.principalSubgroup (𝓞 F) F :=
  Iff.rfl

end NumberField.IdeleGroup

section

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))

namespace NumberField.IdeleGroup

/-- The subgroup `sUnitsSubgroup F S` (`𝒪_{F,S}ˣ`) is countable. -/
theorem countable_sUnitsSubgroup :
    Countable (NumberField.IdeleGroup.sUnitsSubgroup F S) := by
  have : Countable (IdeleGroup.principalSubgroup (𝓞 F) F) :=
    NumberField.IdeleGroup.countable_principalSubgroup F
  let f : NumberField.IdeleGroup.sUnitsSubgroup F S → IdeleGroup.principalSubgroup (𝓞 F) F :=
    fun x ↦ ⟨x.1.1, x.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨x, hxS⟩, hxp⟩ ⟨⟨y, hyS⟩, hyp⟩ hxy
    have hval : x = y :=
      congrArg (Subtype.val : IdeleGroup.principalSubgroup (𝓞 F) F → IdeleGroup (𝓞 F) F) hxy
    subst hval
    rfl
  exact hinj.countable

/-- The `S`-idele class group `𝕀_{F,S} / 𝒪_{F,S}ˣ` is second countable. -/
theorem secondCountableTopology_sIdeles_quotient :
    SecondCountableTopology ((sIdeles F S) ⧸ (NumberField.IdeleGroup.sUnitsSubgroup F S)) := by
  have : SecondCountableTopology (sIdeles F S) :=
    NumberField.IdeleGroup.secondCountableTopology_sIdeles F S
  exact (QuotientGroup.isOpenQuotientMap_mk :
    IsOpenQuotientMap (QuotientGroup.mk :
      sIdeles F S → (sIdeles F S) ⧸ (NumberField.IdeleGroup.sUnitsSubgroup F S)))
        |>.secondCountableTopology

/-- The subgroup `sUnitsSubgroup F S` (`𝒪_{F,S}ˣ`) is closed in `𝕀_{F,S}`. -/
theorem isClosed_sUnitsSubgroup :
    IsClosed (NumberField.IdeleGroup.sUnitsSubgroup F S : Set (sIdeles F S)) :=
  (IdeleGroup.isClosed_principalSubgroup F).preimage continuous_subtype_val

/-- The subgroup `sUnitsSubgroup F S` (`𝒪_{F,S}ˣ`) is discrete in `𝕀_{F,S}`. -/
theorem discreteTopology_sUnitsSubgroup :
    DiscreteTopology (NumberField.IdeleGroup.sUnitsSubgroup F S) := by
  have : DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 F) F) :=
    NumberField.IdeleGroup.discreteTopology_principalSubgroup F
  let f : NumberField.IdeleGroup.sUnitsSubgroup F S → IdeleGroup.principalSubgroup (𝓞 F) F :=
    fun x ↦ ⟨x.1.1, x.2⟩
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨x, hxS⟩, hxp⟩ ⟨⟨y, hyS⟩, hyp⟩ hxy
    have hval : x = y :=
      congrArg (Subtype.val : IdeleGroup.principalSubgroup (𝓞 F) F → IdeleGroup (𝓞 F) F) hxy
    subst hval
    rfl
  rw [discreteTopology_iff_isOpen_singleton_one]
  have h1 : ({(1 : NumberField.IdeleGroup.sUnitsSubgroup F S)} :
      Set (NumberField.IdeleGroup.sUnitsSubgroup F S)) = f ⁻¹' {f 1} := by
    ext x
    simp [hf_inj.eq_iff]
  rw [h1]
  exact (isOpen_discrete {f 1}).preimage hf_cont

/-- The left-translation action of `𝒪_{F,S}ˣ` (`sUnitsSubgroup F S`) on `𝕀_{F,S}` (`sIdeles F S`)
is proper. -/
theorem properSMul_sUnitsSubgroup :
    ProperSMul (NumberField.IdeleGroup.sUnitsSubgroup F S) (sIdeles F S) := by
  let _ : IsClosed (NumberField.IdeleGroup.sUnitsSubgroup F S : Set (sIdeles F S)) :=
    NumberField.IdeleGroup.isClosed_sUnitsSubgroup F S
  infer_instance

/-- Existence of a Bruhat function on `𝕀_{F,S}` (`sIdeles F S`) for the closed discrete subgroup
`𝒪_{F,S}ˣ` (`sUnitsSubgroup F S`) equipped with any Haar measure `μ` (such as counting measure). -/
theorem exists_isBruhatFunction_sUnitsSubgroup
    [MeasurableSpace (NumberField.IdeleGroup.sUnitsSubgroup F S)]
    [BorelSpace (NumberField.IdeleGroup.sUnitsSubgroup F S)]
    (μ : Measure (NumberField.IdeleGroup.sUnitsSubgroup F S)) [μ.IsHaarMeasure] :
    ∃ u₀ : sIdeles F S → ℝ,
      ProperSMul.IsBruhatFunction (NumberField.IdeleGroup.sUnitsSubgroup F S) μ u₀ := by
  have : LocallyCompactSpace (sIdeles F S) :=
    NumberField.IdeleGroup.locallyCompactSpace_sIdeles F S
  have : SigmaCompactSpace (sIdeles F S) :=
    NumberField.IdeleGroup.sigmaCompactSpace_sIdeles F S
  have : ProperSMul (NumberField.IdeleGroup.sUnitsSubgroup F S) (sIdeles F S) :=
    NumberField.IdeleGroup.properSMul_sUnitsSubgroup F S
  exact ProperSMul.exists_isBruhatFunction (NumberField.IdeleGroup.sUnitsSubgroup F S)
    (sIdeles F S) μ

end NumberField.IdeleGroup

namespace ProperSMul

/-- Scoped locally compact space instance for `sIdeles F S`. -/
scoped instance instLocallyCompactSpaceSIdeles : LocallyCompactSpace (sIdeles F S) :=
  NumberField.IdeleGroup.locallyCompactSpace_sIdeles F S

/-- Scoped σ-compactness instance for `sIdeles F S`. -/
scoped instance instSigmaCompactSpaceSIdeles : SigmaCompactSpace (sIdeles F S) :=
  NumberField.IdeleGroup.sigmaCompactSpace_sIdeles F S

/-- Scoped second-countability instance for `sIdeles F S`. -/
scoped instance instSecondCountableTopologySIdeles : SecondCountableTopology (sIdeles F S) :=
  NumberField.IdeleGroup.secondCountableTopology_sIdeles F S

/-- Scoped countability instance for `NumberField.IdeleGroup.sUnitsSubgroup F S`. -/
scoped instance instCountableSUnitsSubgroup :
    Countable (NumberField.IdeleGroup.sUnitsSubgroup F S) :=
  NumberField.IdeleGroup.countable_sUnitsSubgroup F S

/-- Scoped second-countability instance for the `S`-idele class group `𝕀_{F,S} / 𝒪_{F,S}ˣ`. -/
scoped instance instSecondCountableTopologySIdelesQuotient :
    SecondCountableTopology ((sIdeles F S) ⧸ (NumberField.IdeleGroup.sUnitsSubgroup F S)) :=
  NumberField.IdeleGroup.secondCountableTopology_sIdeles_quotient F S

/-- Scoped discrete-topology instance for `NumberField.IdeleGroup.sUnitsSubgroup F S`. -/
scoped instance instDiscreteTopologySUnitsSubgroup :
    DiscreteTopology (NumberField.IdeleGroup.sUnitsSubgroup F S) :=
  NumberField.IdeleGroup.discreteTopology_sUnitsSubgroup F S

/-- Scoped proper-action instance for `NumberField.IdeleGroup.sUnitsSubgroup F S ↷ 𝕀_{F,S}`. -/
scoped instance instProperSMulSUnitsSubgroup :
    ProperSMul (NumberField.IdeleGroup.sUnitsSubgroup F S) (sIdeles F S) :=
  NumberField.IdeleGroup.properSMul_sUnitsSubgroup F S

end ProperSMul

end

end SIdeles

section RatNonVacuity

open scoped ProperSMul

namespace NumberField.IdeleGroup

/-- Concrete arithmetic non-vacuity: the action of `ℚˣ` on `𝕀_ℚ` admits a Bruhat function with
respect to counting measure on `ℚˣ`. -/
theorem exists_isBruhatFunction_rat :
    let _ : MeasurableSpace (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) := borel _
    ∃ u₀ : IdeleGroup (𝓞 ℚ) ℚ → ℝ,
      ProperSMul.IsBruhatFunction (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) Measure.count u₀ := by
  let _ : MeasurableSpace (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) := borel _
  have : BorelSpace (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) := ⟨rfl⟩
  exact IdeleGroup.exists_isBruhatFunction_principalSubgroup ℚ Measure.count

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Concrete arithmetic non-vacuity: the action `ℚˣ ↷ 𝕀_ℚ` equipped with a Haar measure on `𝕀_ℚ`
and counting measure on `ℚˣ` admits a unique quotient Radon measure on `𝕀_ℚ / ℚˣ`. -/
theorem existsUnique_isQuotientRadonMeasure_rat :
    let _ : MeasurableSpace (IdeleGroup (𝓞 ℚ) ℚ) := borel _
    let _ : BorelSpace (IdeleGroup (𝓞 ℚ) ℚ) := ⟨rfl⟩
    let _ : MeasurableSpace (Quotient (MulAction.orbitRel
      (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) (IdeleGroup (𝓞 ℚ) ℚ))) := borel _
    ∃! μ : Measure (Quotient (MulAction.orbitRel
        (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) (IdeleGroup (𝓞 ℚ) ℚ))),
      ProperSMul.IsQuotientRadonMeasure (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ)
        Measure.haar Measure.count μ := by
  let _ : MeasurableSpace (IdeleGroup (𝓞 ℚ) ℚ) := borel _
  have : BorelSpace (IdeleGroup (𝓞 ℚ) ℚ) := ⟨rfl⟩
  let _ : MeasurableSpace (Quotient (MulAction.orbitRel
    (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) (IdeleGroup (𝓞 ℚ) ℚ))) := borel _
  have : BorelSpace (Quotient (MulAction.orbitRel
    (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) (IdeleGroup (𝓞 ℚ) ℚ))) := ⟨rfl⟩
  exact ProperSMul.existsUnique_isQuotientRadonMeasure
    (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) Measure.haar Measure.count

/-- Concrete arithmetic non-vacuity: for any set `S` of finite places of `ℚ`, the action of
`𝒪_{ℚ,S}ˣ` on `𝕀_{ℚ,S}` admits a Bruhat function with respect to counting measure on
`𝒪_{ℚ,S}ˣ`. -/
theorem exists_isBruhatFunction_sIdeles_rat
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) :
    let _ : MeasurableSpace (NumberField.IdeleGroup.sUnitsSubgroup ℚ S) := borel _
    ∃ u₀ : sIdeles ℚ S → ℝ,
      ProperSMul.IsBruhatFunction (NumberField.IdeleGroup.sUnitsSubgroup ℚ S)
        Measure.count u₀ := by
  let _ : MeasurableSpace (NumberField.IdeleGroup.sUnitsSubgroup ℚ S) := borel _
  have : BorelSpace (NumberField.IdeleGroup.sUnitsSubgroup ℚ S) := ⟨rfl⟩
  exact NumberField.IdeleGroup.exists_isBruhatFunction_sUnitsSubgroup ℚ S Measure.count

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Concrete arithmetic non-vacuity: for any set `S` of finite places of `ℚ`, the action
`𝒪_{ℚ,S}ˣ ↷ 𝕀_{ℚ,S}` equipped with a Haar measure on `𝕀_{ℚ,S}` and counting measure on
`𝒪_{ℚ,S}ˣ` admits a unique quotient Radon measure on `𝕀_{ℚ,S} / 𝒪_{ℚ,S}ˣ`. -/
theorem existsUnique_isQuotientRadonMeasure_sIdeles_rat
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) :
    let _ : MeasurableSpace (sIdeles ℚ S) := borel _
    let _ : BorelSpace (sIdeles ℚ S) := ⟨rfl⟩
    let _ : MeasurableSpace (Quotient (MulAction.orbitRel
      (NumberField.IdeleGroup.sUnitsSubgroup ℚ S) (sIdeles ℚ S))) := borel _
    ∃! μ : Measure (Quotient (MulAction.orbitRel
        (NumberField.IdeleGroup.sUnitsSubgroup ℚ S) (sIdeles ℚ S))),
      ProperSMul.IsQuotientRadonMeasure (NumberField.IdeleGroup.sUnitsSubgroup ℚ S)
        Measure.haar Measure.count μ := by
  let _ : MeasurableSpace (sIdeles ℚ S) := borel _
  have : BorelSpace (sIdeles ℚ S) := ⟨rfl⟩
  let _ : MeasurableSpace (Quotient (MulAction.orbitRel
    (NumberField.IdeleGroup.sUnitsSubgroup ℚ S) (sIdeles ℚ S))) := borel _
  have : BorelSpace (Quotient (MulAction.orbitRel
    (NumberField.IdeleGroup.sUnitsSubgroup ℚ S) (sIdeles ℚ S))) := ⟨rfl⟩
  exact ProperSMul.existsUnique_isQuotientRadonMeasure
    (NumberField.IdeleGroup.sUnitsSubgroup ℚ S) Measure.haar Measure.count

end NumberField.IdeleGroup

end RatNonVacuity

end IdelicSpecializations
