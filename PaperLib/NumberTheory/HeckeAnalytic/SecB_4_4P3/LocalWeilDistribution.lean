module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Places.Rat

/-!
# Local-to-global embeddings and non-Archimedean Weil principal value distribution

This module formalizes the local-to-global embeddings of local unit groups into the idele class
group `C_K = 𝕀_K / Kˣ` of a number field `K`, together with the non-Archimedean local Weil
principal value distribution arising in explicit formulas for Hecke `L`-functions.

## Main declarations

* **Local-to-global embeddings**: `ofAdicCompletion_ideleClass_injective`,
  `isProperMap_ofAdicCompletion_ideleClass`, `isClosedEmbedding_ofAdicCompletion_ideleClass`,
  `hasCompactSupport_comp_ofAdicCompletion`, and their infinite-place counterparts
  `ofCompletion_ideleClass_injective`, `isProperMap_ofCompletion_ideleClass`,
  `isClosedEmbedding_ofCompletion_ideleClass`, `hasCompactSupport_comp_ofCompletion`.
* **Non-Archimedean Weil principal value**: `localUnits`, `exists_localUniformizer`,
  `nonArchWeilKernel`, `norm_one_sub_mul_uniformizer_zpow`,
  `nonArchWeilKernel_mul_uniformizer_zpow`, `nonArchWeilPVWith`, `nonArchWeilPV`,
  `normalizedNonArchWeilPV`, `nonArchWeilPV_indep_uniformizer`,
  `normalizedNonArchWeilPV_smul_measure`, `nonArchWeilPV_indicator_localUnits`,
  `nonArchWeilPV_eq_integral_of_apply_one_eq_zero`, `nonArchWeilPV_add`, `nonArchWeilPV_smul`,
  `norm_nonArchWeilPV_le`, `nonArchWeilPV_eq_zero_of_large_absNorm`, `finite_support_nonArchWeilPV`.
* **Concrete witnesses on `ℚ`**: `ratPrimeTwo`, `absNorm_ratPrimeTwo`, `rat_two_adic_witness`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace MeasureTheory Set Filter Topology
open TauCeti.GlobalNumberFields
open scoped NNReal ENNReal NumberField Pointwise WithZero

namespace NumberTheory.HeckeAnalytic

/-! ## Section 1: Local-to-global embeddings into the idele class group -/

section LocalEmbeddings

variable {K : Type*} [Field K] [NumberField K]

/-- The canonical homomorphism `K_vˣ → C_K` from a finite-place completion is injective. -/
theorem ofAdicCompletion_ideleClass_injective (v : HeightOneSpectrum (𝓞 K)) :
    Function.Injective (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) := by
  rw [injective_iff_map_eq_one]
  intro u hu
  rw [IdeleClassGroup.ofAdicCompletion_apply, QuotientGroup.eq_one_iff] at hu
  obtain ⟨x, hx⟩ := hu
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hw := congrArg w.ideleInfiniteCoord hx
  simp only [InfinitePlace.ideleInfiniteCoord_unitEmbedding,
    InfinitePlace.ideleInfiniteCoord_ofAdicCompletion] at hw
  have hx1 : x = 1 := by
    apply Units.ext
    have hval := congrArg Units.val hw
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Units.val_one] at hval
    exact (algebraMap K w.Completion).injective (hval.trans (map_one _).symm)
  rw [hx1, map_one] at hx
  simpa only [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self, map_one] using
    congrArg v.ideleFiniteCoord hx.symm

/-- The local integer ring `v.adicCompletionIntegers K` is compact in `v.adicCompletion K`. -/
private lemma isCompact_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  have : CompactSpace (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    inferInstanceAs (CompactSpace (v.adicCompletionIntegers K))
  exact isCompact_iff_compactSpace.mpr this

/-- Every closed ball centered at `0` in `v.adicCompletion K` is compact. -/
private lemma isCompact_closedBall_adicCompletion (v : HeightOneSpectrum (𝓞 K)) (R : ℝ) :
    IsCompact (Metric.closedBall (0 : v.adicCompletion K) R) := by
  have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R hq
  obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (n : ℤ))
  have ha0 : a ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (by rw [h0, map_zero] at ha; exact ha.symm)
  have hanorm : ‖a‖ = (v.asIdeal.absNorm : ℝ) ^ n := by
    rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v ha0, ha, WithZero.log_exp,
      zpow_natCast]
  have haO : IsCompact ((fun x : v.adicCompletion K ↦ a * x) ''
      (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :=
    (isCompact_adicCompletionIntegers v).image (continuous_const.mul continuous_id)
  refine haO.of_isClosed_subset Metric.isClosed_closedBall fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  refine ⟨a⁻¹ * x, ?_, by simp [ha0]⟩
  rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers,
    ← Valued.toNormedField.norm_le_one_iff, norm_mul, norm_inv, hanorm,
    inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) ^ n), mul_one]
  exact hx.trans hn.le

/-- Any set of units in `v.adicCompletion K` with bounded norms of `u` and `u⁻¹` is compact. -/
private lemma isCompact_setOf_norm_le_adicCompletion (v : HeightOneSpectrum (𝓞 K)) (R : ℝ) :
    IsCompact {u : (v.adicCompletion K)ˣ |
      ‖(u : v.adicCompletion K)‖ ≤ R ∧
      ‖((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ ≤ R} := by
  have hB := isCompact_closedBall_adicCompletion v R
  have hpre := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hB.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hB))
  convert hpre using 1; ext u
  simp [Units.embedProduct, Metric.mem_closedBall, dist_zero_right]

/-- The canonical embedding `K_vˣ → C_K` at a finite place `v` is a proper map. -/
theorem isProperMap_ofAdicCompletion_ideleClass (v : HeightOneSpectrum (𝓞 K)) :
    IsProperMap (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨IdeleClassGroup.continuous_ofAdicCompletion (𝓞 K) K v, fun C hC ↦ ?_⟩
  have hcont1 : Continuous fun c : IdeleClassGroup (𝓞 K) K ↦ ((ideleClassNorm c : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_ideleClassNorm (K := K)))
  have hcont2 : Continuous fun c : IdeleClassGroup (𝓞 K) K ↦
      ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) := hcont1.comp continuous_inv
  obtain ⟨M₁, hM₁⟩ := (hC.image hcont1).bddAbove
  obtain ⟨M₂, hM₂⟩ := (hC.image hcont2).bddAbove
  refine (isCompact_setOf_norm_le_adicCompletion v (max M₁ M₂)).of_isClosed_subset
    (hC.isClosed.preimage (IdeleClassGroup.continuous_ofAdicCompletion (𝓞 K) K v)) fun u hu ↦ ?_
  refine ⟨?_, ?_⟩
  · have h1 : ((ideleClassNorm (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) : ℝ≥0) : ℝ) ≤ M₁ :=
      hM₁ ⟨_, hu, rfl⟩
    rw [IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
      coe_ideleNorm_ofAdicCompletion] at h1
    exact h1.trans (le_max_left M₁ M₂)
  · have h2 : ((ideleClassNorm (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u)⁻¹ : ℝ≥0) : ℝ) ≤
        M₂ := hM₂ ⟨_, hu, rfl⟩
    rw [← map_inv, IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
      coe_ideleNorm_ofAdicCompletion] at h2
    exact h2.trans (le_max_right M₁ M₂)

/-- The canonical embedding `K_vˣ → C_K` at a finite place `v` is a closed embedding. -/
theorem isClosedEmbedding_ofAdicCompletion_ideleClass (v : HeightOneSpectrum (𝓞 K)) :
    IsClosedEmbedding (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (IdeleClassGroup.continuous_ofAdicCompletion (𝓞 K) K v)
    (ofAdicCompletion_ideleClass_injective v)
    (isProperMap_ofAdicCompletion_ideleClass v).isClosedMap

/-- Compactly supported functions on `C_K` pull back to compactly supported functions on `K_vˣ`. -/
theorem hasCompactSupport_comp_ofAdicCompletion {α : Type*} [Zero α]
    (v : HeightOneSpectrum (𝓞 K)) {f : IdeleClassGroup (𝓞 K) K → α}
    (hf : HasCompactSupport f) :
    HasCompactSupport (f ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) :=
  hf.comp_isClosedEmbedding (isClosedEmbedding_ofAdicCompletion_ideleClass v)

/-- The canonical homomorphism `K_wˣ → C_K` from an infinite-place completion is injective. -/
theorem ofCompletion_ideleClass_injective (w : InfinitePlace K) :
    Function.Injective (IdeleClassGroup.ofCompletion (𝓞 K) K w) := by
  rw [injective_iff_map_eq_one]
  intro u hu
  rw [IdeleClassGroup.ofCompletion_apply, QuotientGroup.eq_one_iff] at hu
  obtain ⟨x, hx⟩ := hu
  obtain ⟨v⟩ := (inferInstance : Nonempty (HeightOneSpectrum (𝓞 K)))
  have hv := congrArg v.ideleFiniteCoord hx
  simp only [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
    HeightOneSpectrum.ideleFiniteCoord_ofCompletion] at hv
  have hx1 : x = 1 := by
    apply Units.ext
    have hval := congrArg Units.val hv
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Units.val_one] at hval
    exact (algebraMap K (v.adicCompletion K)).injective (hval.trans (map_one _).symm)
  rw [hx1, map_one] at hx
  simpa only [InfinitePlace.ideleInfiniteCoord_ofCompletion_self, map_one] using
    congrArg w.ideleInfiniteCoord hx.symm

omit [NumberField K] in
/-- Every closed ball centered at `0` in an archimedean completion `w.Completion` is compact. -/
private lemma isCompact_closedBall_completion (w : InfinitePlace K) (R : ℝ) :
    IsCompact (Metric.closedBall (0 : w.Completion) R) := by
  by_cases hw : w.IsReal
  · let e := Completion.isometryEquivRealOfIsReal hw
    have hpre : Metric.closedBall (0 : w.Completion) R = e ⁻¹' Metric.closedBall (0 : ℝ) R := by
      ext x; simp only [Metric.mem_closedBall, Set.mem_preimage, dist_zero_right]
      rw [e.isometry.norm_map_of_map_zero (map_zero (Completion.ringEquivRealOfIsReal hw)) x]
    rw [hpre]; exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : ℝ) R)
  · have hwc : w.IsComplex := not_isReal_iff_isComplex.mp hw
    let e := Completion.isometryEquivComplexOfIsComplex hwc
    have hpre : Metric.closedBall (0 : w.Completion) R = e ⁻¹' Metric.closedBall (0 : ℂ) R := by
      ext x; simp only [Metric.mem_closedBall, Set.mem_preimage, dist_zero_right]
      rw [e.isometry.norm_map_of_map_zero (map_zero (Completion.ringEquivComplexOfIsComplex hwc)) x]
    rw [hpre]; exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : ℂ) R)

omit [NumberField K] in
/-- Any set of units in `w.Completion` with bounded norms of `u` and `u⁻¹` is compact. -/
theorem isCompact_setOf_norm_le_completion (w : InfinitePlace K) (R : ℝ) :
    IsCompact {u : w.Completionˣ |
      ‖(u : w.Completion)‖ ≤ R ∧ ‖((u⁻¹ : w.Completionˣ) : w.Completion)‖ ≤ R} := by
  have hB := isCompact_closedBall_completion w R
  have hpre := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hB.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hB))
  convert hpre using 1; ext u
  simp [Units.embedProduct, Metric.mem_closedBall, dist_zero_right]

/-- The canonical embedding `K_wˣ → C_K` at an infinite place `w` is a proper map. -/
theorem isProperMap_ofCompletion_ideleClass (w : InfinitePlace K) :
    IsProperMap (IdeleClassGroup.ofCompletion (𝓞 K) K w) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨IdeleClassGroup.continuous_ofCompletion (𝓞 K) K w, fun C hC ↦ ?_⟩
  have hcont1 : Continuous fun c : IdeleClassGroup (𝓞 K) K ↦ ((ideleClassNorm c : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_ideleClassNorm (K := K)))
  have hcont2 : Continuous fun c : IdeleClassGroup (𝓞 K) K ↦
      ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) := hcont1.comp continuous_inv
  obtain ⟨M₁, hM₁⟩ := (hC.image hcont1).bddAbove
  obtain ⟨M₂, hM₂⟩ := (hC.image hcont2).bddAbove
  refine (isCompact_setOf_norm_le_completion w (max 1 (max M₁ M₂))).of_isClosed_subset
    (hC.isClosed.preimage (IdeleClassGroup.continuous_ofCompletion (𝓞 K) K w)) fun u hu ↦ ?_
  have hpow : ∀ x : w.Completion, ‖x‖ ^ w.mult ≤ max M₁ M₂ → ‖x‖ ≤ max 1 (max M₁ M₂) := by
    intro x hx
    by_cases hx1 : ‖x‖ ≤ 1
    · exact hx1.trans (le_max_left 1 _)
    · push Not at hx1
      have h1 : 1 ≤ w.mult := Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero
      exact ((by simpa using pow_le_pow_right₀ hx1.le h1 : ‖x‖ ≤ ‖x‖ ^ w.mult).trans hx).trans
        (le_max_right 1 _)
  refine ⟨hpow _ ?_, hpow _ ?_⟩
  · have h1 : ((ideleClassNorm (IdeleClassGroup.ofCompletion (𝓞 K) K w u) : ℝ≥0) : ℝ) ≤ M₁ :=
      hM₁ ⟨_, hu, rfl⟩
    rw [IdeleClassGroup.ofCompletion_apply, ideleClassNorm_mk,
      coe_ideleNorm_ofCompletion, completionNormalizedAbsValue_apply] at h1
    exact h1.trans (le_max_left M₁ M₂)
  · have h2 : ((ideleClassNorm (IdeleClassGroup.ofCompletion (𝓞 K) K w u)⁻¹ : ℝ≥0) : ℝ) ≤ M₂ :=
      hM₂ ⟨_, hu, rfl⟩
    rw [← map_inv, IdeleClassGroup.ofCompletion_apply, ideleClassNorm_mk,
      coe_ideleNorm_ofCompletion, completionNormalizedAbsValue_apply] at h2
    exact h2.trans (le_max_right M₁ M₂)

/-- The canonical embedding `K_wˣ → C_K` at an infinite place `w` is a closed embedding. -/
theorem isClosedEmbedding_ofCompletion_ideleClass (w : InfinitePlace K) :
    IsClosedEmbedding (IdeleClassGroup.ofCompletion (𝓞 K) K w) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (IdeleClassGroup.continuous_ofCompletion (𝓞 K) K w)
    (ofCompletion_ideleClass_injective w)
    (isProperMap_ofCompletion_ideleClass w).isClosedMap

/-- Compactly supported functions on `C_K` pull back to compactly supported functions on `K_wˣ`. -/
theorem hasCompactSupport_comp_ofCompletion {α : Type*} [Zero α]
    (w : InfinitePlace K) {f : IdeleClassGroup (𝓞 K) K → α}
    (hf : HasCompactSupport f) :
    HasCompactSupport (f ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w) :=
  hf.comp_isClosedEmbedding (isClosedEmbedding_ofCompletion_ideleClass w)

end LocalEmbeddings

/-! ## Section 2: Non-Archimedean Weil principal value distribution -/

section NonArchimedean

variable {K : Type*} [Field K] [NumberField K]

/-- The residue cardinality `q_v = N(v)` of a finite place is at least `2`. -/
theorem two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ v.asIdeal.absNorm :=
  NumberField.HeightOneSpectrum.one_lt_absNorm v

/-- The residue cardinality `q_v = N(v)` is strictly greater than `1` as a real number. -/
theorem one_lt_absNorm_real (v : HeightOneSpectrum (𝓞 K)) : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

/-- The logarithm `log q_v` of the residue cardinality is strictly positive. -/
theorem log_absNorm_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < Real.log (v.asIdeal.absNorm : ℝ) :=
  Real.log_pos (one_lt_absNorm_real v)

/-- The compact open subgroup `𝒪_vˣ` of local integral units inside `(v.adicCompletion K)ˣ`. -/
def localUnits (v : HeightOneSpectrum (𝓞 K)) : Subgroup (v.adicCompletion K)ˣ :=
  (Submonoid.ofClass (v.adicCompletionIntegers K)).units

/-- A unit `u ∈ K_vˣ` lies in `localUnits v` iff its `v`-adic valuation is `1`. -/
@[simp] theorem mem_localUnits_iff_valued_eq_one (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) :
    u ∈ localUnits v ↔ Valued.v (u : v.adicCompletion K) = 1 := by
  change (u : v.adicCompletion K) ∈ v.adicCompletionIntegers K ∧
      ((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈ v.adicCompletionIntegers K ↔ _
  simp only [HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀]
  constructor
  · rintro ⟨h1, h2⟩
    have hne : Valued.v (u : v.adicCompletion K) ≠ 0 := (Valued.v).ne_zero_iff.mpr u.ne_zero
    have hmul := mul_le_mul_left h2 (Valued.v (u : v.adicCompletion K))
    rw [inv_mul_cancel₀ hne, one_mul] at hmul
    exact le_antisymm h1 hmul
  · intro h; simp [h]

/-- A unit `u ∈ K_vˣ` lies in `localUnits v` iff its `v`-adic norm is `1`. -/
theorem mem_localUnits_iff_norm_eq_one (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) :
    u ∈ localUnits v ↔ ‖(u : v.adicCompletion K)‖ = 1 := by
  rw [mem_localUnits_iff_valued_eq_one]
  constructor
  · intro h
    rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v u.ne_zero, h]; simp
  · intro h
    have h1 : Valued.v (u : v.adicCompletion K) ≤ 1 :=
      Valued.toNormedField.norm_le_one_iff.mp h.le
    have h2 : (Valued.v (u : v.adicCompletion K))⁻¹ ≤ 1 := by
      rw [← map_inv₀, ← Units.val_inv_eq_inv_val, ← Valued.toNormedField.norm_le_one_iff,
        Units.val_inv_eq_inv_val, norm_inv, h, inv_one]
    have hne : Valued.v (u : v.adicCompletion K) ≠ 0 := (Valued.v).ne_zero_iff.mpr u.ne_zero
    have hmul := mul_le_mul_left h2 (Valued.v (u : v.adicCompletion K))
    rw [inv_mul_cancel₀ hne, one_mul] at hmul
    exact le_antisymm h1 hmul

/-- The local unit group `localUnits v` is open in `K_vˣ`. -/
theorem isOpen_localUnits (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen (localUnits v : Set (v.adicCompletion K)ˣ) := by
  have hO : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.isOpen_valuationSubring _
  exact (hO.preimage Units.continuous_val).inter (hO.preimage Units.continuous_coe_inv)

/-- The local unit group `localUnits v` is compact in `K_vˣ`. -/
theorem isCompact_localUnits (v : HeightOneSpectrum (𝓞 K)) :
    IsCompact (localUnits v : Set (v.adicCompletion K)ˣ) := by
  have hO := isCompact_adicCompletionIntegers v
  have hpre := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hO.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hO))
  convert hpre using 1; ext u; rfl

/-- Existence of a local uniformizer `π ∈ K_vˣ` with valuation `exp (-1)` and norm `q_v⁻¹`. -/
theorem exists_localUniformizer (v : HeightOneSpectrum (𝓞 K)) :
    ∃ π : (v.adicCompletion K)ˣ,
      Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) ∧
      ‖(π : v.adicCompletion K)‖ = (v.asIdeal.absNorm : ℝ)⁻¹ := by
  obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (-1))
  have hx0 : x ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (by rw [h0, map_zero] at hx; exact hx.symm)
  refine ⟨Units.mk0 x hx0, by simpa using hx, ?_⟩
  rw [Units.val_mk0, NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hx0, hx,
    WithZero.log_exp, zpow_neg_one]

/-- The non-Archimedean Weil kernel `u ↦ |u|_v^{1/2} / |1 - u|_v` on `K_vˣ`. -/
def nonArchWeilKernel (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) : ℝ :=
  ‖(u : v.adicCompletion K)‖ ^ (1 / 2 : ℝ) / ‖(1 : v.adicCompletion K) - (u : v.adicCompletion K)‖

@[simp] theorem nonArchWeilKernel_one (v : HeightOneSpectrum (𝓞 K)) :
    nonArchWeilKernel v 1 = 0 := by
  simp [nonArchWeilKernel]

/-- Valuation of `g * π ^ m` for a local unit `g` and uniformizer `π`. -/
private lemma valued_mul_uniformizer_zpow (v : HeightOneSpectrum (𝓞 K))
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1))
    {g : (v.adicCompletion K)ˣ} (hg : g ∈ localUnits v) (m : ℤ) :
    Valued.v ((g * π ^ m : (v.adicCompletion K)ˣ) : v.adicCompletion K) = WithZero.exp (-m) := by
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
    (mem_localUnits_iff_valued_eq_one v g).mp hg, one_mul, hπ, ← WithZero.exp_zsmul]; simp

/-- Norm of `g * π ^ m` for a local unit `g` and uniformizer `π`. -/
private lemma norm_mul_uniformizer_zpow (v : HeightOneSpectrum (𝓞 K))
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1))
    {g : (v.adicCompletion K)ˣ} (hg : g ∈ localUnits v) (m : ℤ) :
    ‖((g * π ^ m : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ =
      (v.asIdeal.absNorm : ℝ) ^ (-m) := by
  rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v (g * π ^ m).ne_zero,
    valued_mul_uniformizer_zpow v hπ hg m, WithZero.log_exp]

/-- For a uniformizer `π`, a local unit `g ∈ 𝒪_vˣ`, and `m ≠ 0`, `‖1 - g * π ^ m‖` equals `1` when
`m > 0` and `q_v ^ (-m)` when `m < 0`. -/
theorem norm_one_sub_mul_uniformizer_zpow (v : HeightOneSpectrum (𝓞 K))
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1))
    {g : (v.adicCompletion K)ˣ} (hg : g ∈ localUnits v) {m : ℤ} (hm : m ≠ 0) :
    ‖(1 : v.adicCompletion K) - ((g * π ^ m : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ =
      if 0 < m then 1 else (v.asIdeal.absNorm : ℝ) ^ (-m) := by
  set x : v.adicCompletion K := ((g * π ^ m : (v.adicCompletion K)ˣ) : v.adicCompletion K)
  have hval : Valued.v x = WithZero.exp (-m) := valued_mul_uniformizer_zpow v hπ hg m
  have h1 : Valued.v (1 : v.adicCompletion K) = WithZero.exp (0 : ℤ) := by simp
  split_ifs with hpos
  · have hlt : Valued.v x < Valued.v (1 : v.adicCompletion K) := by
      rw [hval, h1]; exact WithZero.exp_lt_exp.mpr (by omega)
    have hvsub : Valued.v ((1 : v.adicCompletion K) - x) = 1 := by
      simpa using Valuation.map_sub_eq_of_lt_left
        (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) hlt
    have hne : (1 : v.adicCompletion K) - x ≠ 0 :=
      (Valued.v).ne_zero_iff.mp (by rw [hvsub]; exact one_ne_zero)
    rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hne, hvsub]; simp
  · have hneg : m < 0 := lt_of_le_of_ne (not_lt.mp hpos) hm
    have hlt : Valued.v (1 : v.adicCompletion K) < Valued.v x := by
      rw [hval, h1]; exact WithZero.exp_lt_exp.mpr (by omega)
    have hvsub : Valued.v ((1 : v.adicCompletion K) - x) = WithZero.exp (-m) := by
      rw [Valuation.map_sub_eq_of_lt_right
        (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) hlt, hval]
    have hne : (1 : v.adicCompletion K) - x ≠ 0 :=
      (Valued.v).ne_zero_iff.mp (by rw [hvsub]; exact WithZero.exp_ne_zero)
    rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hne, hvsub, WithZero.log_exp]

/-- **Ultrametric kernel identity**: for a uniformizer `π`, `g ∈ 𝒪_vˣ`, and `m ≠ 0`,
`nonArchWeilKernel v (g * π ^ m) = q_v ^ (-|m| / 2)`. -/
theorem nonArchWeilKernel_mul_uniformizer_zpow (v : HeightOneSpectrum (𝓞 K))
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1))
    {g : (v.adicCompletion K)ˣ} (hg : g ∈ localUnits v) {m : ℤ} (hm : m ≠ 0) :
    nonArchWeilKernel v (g * π ^ m) = (v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) := by
  have hqpos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := zero_lt_one.trans (one_lt_absNorm_real v)
  rw [nonArchWeilKernel, norm_mul_uniformizer_zpow v hπ hg m,
    norm_one_sub_mul_uniformizer_zpow v hπ hg hm]
  split_ifs with hpos
  · rw [div_one, ← Real.rpow_intCast, ← Real.rpow_mul hqpos.le]; congr 1
    rw [abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < (m : ℝ))]; push_cast; ring
  · have hneg : m < 0 := lt_of_le_of_ne (not_lt.mp hpos) hm
    rw [← Real.rpow_intCast, ← Real.rpow_mul hqpos.le, ← Real.rpow_sub hqpos]; congr 1
    rw [abs_of_neg (by exact_mod_cast hneg : (m : ℝ) < 0)]; push_cast; ring

/-- The non-Archimedean Weil principal value at `v` computed using a specified uniformizer `π`. -/
def nonArchWeilPVWith (v : HeightOneSpectrum (𝓞 K)) [MeasurableSpace (v.adicCompletion K)ˣ]
    (π : (v.adicCompletion K)ˣ) (μ : Measure (v.adicCompletion K)ˣ)
    (φ : (v.adicCompletion K)ˣ → ℂ) : ℂ :=
  (∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
      (φ g - φ 1) * (nonArchWeilKernel v g : ℂ) ∂μ) +
    ∑' m : ℤ, if m = 0 then (0 : ℂ) else
      (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ), φ (g * π ^ m) ∂μ

@[simp] theorem nonArchWeilPVWith_zero (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] (π : (v.adicCompletion K)ˣ)
    (μ : Measure (v.adicCompletion K)ˣ) :
    nonArchWeilPVWith v π μ 0 = 0 := by
  simp [nonArchWeilPVWith]

/-- The non-Archimedean Weil principal value at a finite place `v`. -/
def nonArchWeilPV (v : HeightOneSpectrum (𝓞 K)) [MeasurableSpace (v.adicCompletion K)ˣ]
    (μ : Measure (v.adicCompletion K)ˣ) (φ : (v.adicCompletion K)ˣ → ℂ) : ℂ :=
  nonArchWeilPVWith v (exists_localUniformizer v).choose μ φ

@[simp] theorem nonArchWeilPV_zero (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] (μ : Measure (v.adicCompletion K)ˣ) :
    nonArchWeilPV v μ 0 = 0 := by
  simp [nonArchWeilPV]

/-- The Haar-invariant normalized non-Archimedean Weil principal value
`(log q_v / μ(𝒪_vˣ)) * nonArchWeilPV v μ φ`. -/
def normalizedNonArchWeilPV (v : HeightOneSpectrum (𝓞 K)) [MeasurableSpace (v.adicCompletion K)ˣ]
    (μ : Measure (v.adicCompletion K)ˣ) (φ : (v.adicCompletion K)ˣ → ℂ) : ℂ :=
  ((Real.log (v.asIdeal.absNorm : ℝ) /
    (μ (localUnits v : Set (v.adicCompletion K)ˣ)).toReal : ℝ) : ℂ) * nonArchWeilPV v μ φ

@[simp] theorem normalizedNonArchWeilPV_zero (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] (μ : Measure (v.adicCompletion K)ˣ) :
    normalizedNonArchWeilPV v μ 0 = 0 := by
  simp [normalizedNonArchWeilPV]

/-- Translating an integral over `localUnits v` by an element of `localUnits v` preserves it. -/
private lemma setIntegral_localUnits_mul_right (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (μ : Measure (v.adicCompletion K)ˣ) [μ.IsMulLeftInvariant]
    {u₀ : (v.adicCompletion K)ˣ} (hu₀ : u₀ ∈ localUnits v) (f : (v.adicCompletion K)ˣ → ℂ) :
    ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ), f (g * u₀) ∂μ =
      ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ), f g ∂μ := by
  have hm : MeasurableSet (localUnits v : Set (v.adicCompletion K)ˣ) :=
    (isOpen_localUnits v).measurableSet
  rw [← integral_indicator hm, ← integral_indicator hm]
  have hinv := integral_mul_left_eq_self
    (fun g ↦ (localUnits v : Set (v.adicCompletion K)ˣ).indicator f g) u₀ (μ := μ)
  rw [← hinv]; congr 1; ext g
  by_cases hg : g ∈ localUnits v
  · simp [Set.indicator_of_mem hg, Set.indicator_of_mem ((localUnits v).mul_mem hu₀ hg), mul_comm]
  · have hgu : u₀ * g ∉ localUnits v := fun hmem ↦ hg <| by
      simpa [inv_mul_cancel_left] using (localUnits v).mul_mem ((localUnits v).inv_mem hu₀) hmem
    simp [Set.indicator_of_notMem hg, Set.indicator_of_notMem hgu]

/-- **Independence of uniformizer**: for any left-invariant measure `μ`, `nonArchWeilPVWith` is
independent of the choice of uniformizer `π`. -/
theorem nonArchWeilPV_indep_uniformizer (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (μ : Measure (v.adicCompletion K)ˣ) [μ.IsMulLeftInvariant]
    {π₁ π₂ : (v.adicCompletion K)ˣ}
    (hπ₁ : Valued.v (π₁ : v.adicCompletion K) = WithZero.exp (-1))
    (hπ₂ : Valued.v (π₂ : v.adicCompletion K) = WithZero.exp (-1))
    (φ : (v.adicCompletion K)ˣ → ℂ) :
    nonArchWeilPVWith v π₁ μ φ = nonArchWeilPVWith v π₂ μ φ := by
  unfold nonArchWeilPVWith; congr 1
  refine tsum_congr fun m ↦ ?_
  split_ifs with hm
  · rfl
  · congr 1
    set u₀ : (v.adicCompletion K)ˣ := π₂ * π₁⁻¹
    have hu₀ : u₀ ∈ localUnits v := by
      rw [mem_localUnits_iff_valued_eq_one, Units.val_mul, Units.val_inv_eq_inv_val,
        map_mul, map_inv₀, hπ₁, hπ₂, mul_inv_cancel₀ WithZero.exp_ne_zero]
    have hpow : π₂ ^ m = π₁ ^ m * u₀ ^ m := by rw [← mul_zpow]; congr 1; simp [u₀]
    have hshift : ∀ g : (v.adicCompletion K)ˣ, φ (g * π₂ ^ m) = φ ((g * u₀ ^ m) * π₁ ^ m) := by
      intro g; rw [hpow, mul_assoc, mul_comm (π₁ ^ m), ← mul_assoc]
    simp_rw [hshift]
    exact (setIntegral_localUnits_mul_right v μ ((localUnits v).zpow_mem hu₀ m)
      (fun g ↦ φ (g * π₁ ^ m))).symm

/-- Scaling invariance: multiplying the Haar measure `μ` by `0 < c < ∞` leaves
`normalizedNonArchWeilPV` unchanged. -/
theorem normalizedNonArchWeilPV_smul_measure (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ]
    (μ : Measure (v.adicCompletion K)ˣ) [μ.IsHaarMeasure]
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞) (φ : (v.adicCompletion K)ˣ → ℂ) :
    normalizedNonArchWeilPV v (c • μ) φ = normalizedNonArchWeilPV v μ φ := by
  have hscale : nonArchWeilPV v (c • μ) φ = (c.toReal : ℂ) * nonArchWeilPV v μ φ := by
    unfold nonArchWeilPV nonArchWeilPVWith
    simp only [Measure.restrict_smul, integral_smul_measure, Complex.real_smul, mul_add]
    congr 1; rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_; split_ifs <;> [simp; ring]
  have hμ0 : μ (localUnits v : Set (v.adicCompletion K)ˣ) ≠ 0 :=
    (isOpen_localUnits v).measure_ne_zero μ ⟨1, (localUnits v).one_mem⟩
  have hcrC : (c.toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hc0 hctop).ne'
  have hμrC : ((μ (localUnits v : Set (v.adicCompletion K)ˣ)).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_pos hμ0 (isCompact_localUnits v).measure_lt_top.ne).ne'
  unfold normalizedNonArchWeilPV
  rw [hscale, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul]; push_cast
  field_simp [hcrC, hμrC]

/-- The non-Archimedean Weil principal value vanishes on the indicator of `𝒪_vˣ`. -/
theorem nonArchWeilPV_indicator_localUnits (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] (μ : Measure (v.adicCompletion K)ˣ) :
    nonArchWeilPV v μ
      (Set.indicator (localUnits v : Set (v.adicCompletion K)ˣ) (fun _ ↦ (1 : ℂ))) = 0 := by
  unfold nonArchWeilPV nonArchWeilPVWith
  set π := (exists_localUniformizer v).choose
  have hπ := (exists_localUniformizer v).choose_spec.1
  have hfirst : ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
      (Set.indicator (localUnits v : Set (v.adicCompletion K)ˣ) (fun _ ↦ (1 : ℂ)) g -
        Set.indicator (localUnits v : Set (v.adicCompletion K)ˣ) (fun _ ↦ (1 : ℂ)) 1) *
        (nonArchWeilKernel v g : ℂ) ∂μ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun g hg ↦ by simp [Set.indicator_of_mem hg]
  have hsecond : ∀ m : ℤ, (if m = 0 then (0 : ℂ) else
      (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
          Set.indicator (localUnits v : Set (v.adicCompletion K)ˣ)
            (fun _ ↦ (1 : ℂ)) (g * π ^ m) ∂μ) = 0 := by
    intro m; split_ifs with hm
    · rfl
    · rw [setIntegral_eq_zero_of_forall_eq_zero fun g hg ↦ Set.indicator_of_notMem (by
        rw [SetLike.mem_coe, mem_localUnits_iff_valued_eq_one,
          valued_mul_uniformizer_zpow v hπ hg m]
        intro hEq; have := WithZero.exp_injective (hEq.trans WithZero.exp_zero.symm); omega) _,
        mul_zero]
  rw [hfirst, zero_add]; simp only [hsecond, tsum_zero]

/-- Decomposition of any unit `u ∈ K_vˣ` into a uniformizer coset `g * π ^ m`. -/
private lemma mul_inv_uniformizer_zpow_mem_localUnits (v : HeightOneSpectrum (𝓞 K))
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1))
    (u : (v.adicCompletion K)ˣ) :
    u * (π ^ (-WithZero.log (Valued.v (u : v.adicCompletion K))))⁻¹ ∈ localUnits v := by
  set m : ℤ := -WithZero.log (Valued.v (u : v.adicCompletion K))
  have hne : Valued.v (u : v.adicCompletion K) ≠ 0 := (Valued.v).ne_zero_iff.mpr u.ne_zero
  have hπm : Valued.v ((π ^ m : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      WithZero.exp (-m) := by
    simpa using valued_mul_uniformizer_zpow v hπ (localUnits v).one_mem m
  rw [mem_localUnits_iff_valued_eq_one, Units.val_mul, Units.val_inv_eq_inv_val,
    map_mul, map_inv₀, hπm, show Valued.v (u : v.adicCompletion K) = WithZero.exp (-m) by
      simp [m, WithZero.exp_log hne], mul_inv_cancel₀ WithZero.exp_ne_zero]

/-- Every compactly supported function on `K_vˣ` vanishes outside finitely many cosets
`π ^ m • 𝒪_vˣ`. -/
private lemma exists_finset_cosets_of_hasCompactSupport (v : HeightOneSpectrum (𝓞 K))
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1))
    {φ : (v.adicCompletion K)ˣ → ℂ} (hφ : HasCompactSupport φ) :
    ∃ F : Finset ℤ, 0 ∈ F ∧ ∀ m ∉ F, ∀ g ∈ localUnits v, φ (g * π ^ m) = 0 := by
  let C : ℤ → Set (v.adicCompletion K)ˣ := fun m ↦ (· * π ^ m) '' (localUnits v : Set _)
  have hcover : tsupport φ ⊆ ⋃ m : ℤ, C m := fun u _ ↦ Set.mem_iUnion.mpr
    ⟨-WithZero.log (Valued.v (u : v.adicCompletion K)),
     u * (π ^ (-WithZero.log (Valued.v (u : v.adicCompletion K))))⁻¹,
     mul_inv_uniformizer_zpow_mem_localUnits v hπ u, by simp⟩
  obtain ⟨F₀, hF₀⟩ := hφ.elim_finite_subcover C
    (fun m ↦ (Homeomorph.mulRight (π ^ m)).isOpenMap _ (isOpen_localUnits v)) hcover
  refine ⟨insert 0 F₀, Finset.mem_insert_self 0 F₀, fun m hm g hg ↦ ?_⟩
  by_contra hne
  obtain ⟨k, hkF₀, g', hg', hEq⟩ := Set.mem_iUnion₂.mp (hF₀ (subset_tsupport φ hne))
  have hval := congrArg (fun x : (v.adicCompletion K)ˣ ↦ Valued.v (x : v.adicCompletion K)) hEq
  rw [valued_mul_uniformizer_zpow v hπ hg' k, valued_mul_uniformizer_zpow v hπ hg m] at hval
  have hkm : k = m := by have := WithZero.exp_injective hval; omega
  exact hm (Finset.mem_insert_of_mem (hkm ▸ hkF₀))

/-- For locally constant `φ : K_vˣ → ℂ`, `g ↦ (φ g - φ 1) * nonArchWeilKernel v g` is continuous. -/
private lemma continuous_sub_apply_one_mul_nonArchWeilKernel (v : HeightOneSpectrum (𝓞 K))
    {φ : (v.adicCompletion K)ˣ → ℂ} (hφ : IsLocallyConstant φ) :
    Continuous fun g : (v.adicCompletion K)ˣ ↦ (φ g - φ 1) * (nonArchWeilKernel v g : ℂ) := by
  let U : Set (v.adicCompletion K)ˣ := φ ⁻¹' {φ 1}
  have hcont_U : ContinuousOn
      (fun g : (v.adicCompletion K)ˣ ↦ (φ g - φ 1) * (nonArchWeilKernel v g : ℂ)) U :=
    (continuousOn_const (c := (0 : ℂ))).congr fun g hg ↦ by
      have hfg : φ g = φ 1 := hg; simp [hfg]
  have hcont_compl : ContinuousOn
      (fun g : (v.adicCompletion K)ˣ ↦ (φ g - φ 1) * (nonArchWeilKernel v g : ℂ))
      ({(1 : (v.adicCompletion K)ˣ)}ᶜ) :=
    (hφ.continuous.sub continuous_const).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn <| ContinuousOn.div
        (((continuous_norm.comp Units.continuous_val).rpow_const fun _ ↦ by
          right; norm_num).continuousOn)
        (continuous_const.sub Units.continuous_val).norm.continuousOn
        fun g hg ↦ by
          rw [norm_ne_zero_iff, sub_ne_zero]; exact fun h ↦ hg (Units.ext h.symm))
  refine continuous_iff_continuousAt.mpr fun g ↦ ?_
  by_cases hg : g ∈ U
  · exact hcont_U.continuousAt ((hφ.isOpen_fiber (φ 1)).mem_nhds hg)
  · exact hcont_compl.continuousAt
      (isClosed_singleton.isOpen_compl.mem_nhds fun hEq ↦ hg (by simpa [U] using congrArg φ hEq))

/-- **Eq. (B.4.4.22)**: for any locally constant compactly supported function `φ : K_vˣ → ℂ`
vanishing at `1`, `nonArchWeilPV v μ φ = ∫ u, φ u * nonArchWeilKernel v u ∂μ`. -/
theorem nonArchWeilPV_eq_integral_of_apply_one_eq_zero (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (μ : Measure (v.adicCompletion K)ˣ) [μ.IsHaarMeasure]
    {φ : (v.adicCompletion K)ˣ → ℂ} (hφ_lc : IsLocallyConstant φ)
    (hφ_cs : HasCompactSupport φ) (hφ1 : φ 1 = 0) :
    nonArchWeilPV v μ φ = ∫ u, φ u * (nonArchWeilKernel v u : ℂ) ∂μ := by
  set π := (exists_localUniformizer v).choose
  have hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) :=
    (exists_localUniformizer v).choose_spec.1
  let Ff : (v.adicCompletion K)ˣ → ℂ := fun u ↦ φ u * (nonArchWeilKernel v u : ℂ)
  have hFf_int : Integrable Ff μ :=
    (by simpa [Ff, hφ1] using continuous_sub_apply_one_mul_nonArchWeilKernel v hφ_lc
      : Continuous Ff).integrable_of_hasCompactSupport hφ_cs.mul_right
  obtain ⟨F, h0F, hF⟩ := exists_finset_cosets_of_hasCompactSupport v hπ hφ_cs
  let C : ℤ → Set (v.adicCompletion K)ˣ := fun m ↦ (· * π ^ m) '' (localUnits v : Set _)
  have hC_meas : ∀ m : ℤ, MeasurableSet (C m) := fun m ↦
    ((Homeomorph.mulRight (π ^ m)).isOpenMap _ (isOpen_localUnits v)).measurableSet
  have hC_disj : PairwiseDisjoint (F : Set ℤ) C := by
    intro m₁ _ m₂ _ hne; change Disjoint (C m₁) (C m₂); rw [Set.disjoint_left]
    rintro u ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, hEq⟩
    have hval := congrArg (fun x : (v.adicCompletion K)ˣ ↦ Valued.v (x : v.adicCompletion K)) hEq
    rw [valued_mul_uniformizer_zpow v hπ hg₂ m₂, valued_mul_uniformizer_zpow v hπ hg₁ m₁] at hval
    have := WithZero.exp_injective hval; exact hne (by omega)
  have hzero_out : ∀ u ∉ ⋃ m ∈ F, C m, Ff u = 0 := by
    intro u hu
    set m : ℤ := -WithZero.log (Valued.v (u : v.adicCompletion K))
    have hg := mul_inv_uniformizer_zpow_mem_localUnits v hπ u
    have hmF : m ∉ F := fun hmF ↦ hu (Set.mem_biUnion hmF ⟨u * (π ^ m)⁻¹, hg, by simp⟩)
    simp [Ff, show φ u = 0 by simpa using hF m hmF (u * (π ^ m)⁻¹) hg]
  have hint_eq : ∫ u, Ff u ∂μ = ∑ m ∈ F, ∫ u in C m, Ff u ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
      integral_biUnion_finset F (fun m _ ↦ hC_meas m) hC_disj (fun m _ ↦ hFf_int.integrableOn)]
  have hcoset : ∀ m : ℤ, m ≠ 0 → ∫ u in C m, Ff u ∂μ =
      (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ), φ (g * π ^ m) ∂μ := by
    intro m hm
    rw [← integral_indicator (hC_meas m), ← integral_mul_left_eq_self _ (π ^ m) (μ := μ)]
    have heq : (fun g : (v.adicCompletion K)ˣ ↦ (C m).indicator Ff (π ^ m * g)) =
        (localUnits v : Set (v.adicCompletion K)ˣ).indicator
          (fun g ↦ (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
            φ (g * π ^ m)) := by
      ext g; by_cases hg : g ∈ localUnits v
      · rw [Set.indicator_of_mem (⟨g, hg, mul_comm _ _⟩ : π ^ m * g ∈ C m), Set.indicator_of_mem hg]
        simp only [Ff, mul_comm (π ^ m) g, nonArchWeilKernel_mul_uniformizer_zpow v hπ hg hm]; ring
      · have hnot : π ^ m * g ∉ C m := by
          rintro ⟨g', hg', hEq⟩
          exact hg ((by simpa [mul_comm (π ^ m) g] using congrArg (· * (π ^ m)⁻¹) hEq
            : g' = g) ▸ hg')
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hg]
    rw [heq, integral_indicator (isOpen_localUnits v).measurableSet, integral_const_mul]
  have htsum : (∑' m : ℤ, if m = 0 then (0 : ℂ) else
      (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ), φ (g * π ^ m) ∂μ) =
      ∑ m ∈ F.erase 0, ∫ u in C m, Ff u ∂μ := by
    rw [tsum_eq_sum (s := F.erase 0)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0), hcoset m hm0]
    · intro m hm; by_cases hm0 : m = 0
      · simp [hm0]
      · have hmF : m ∉ F := fun h ↦ hm (Finset.mem_erase.mpr ⟨hm0, h⟩)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0),
          setIntegral_eq_zero_of_forall_eq_zero fun g hg ↦ hF m hmF g hg, mul_zero]
  unfold nonArchWeilPV nonArchWeilPVWith
  rw [htsum, hint_eq, ← Finset.add_sum_erase F _ h0F,
    show C 0 = (localUnits v : Set (v.adicCompletion K)ˣ) by ext u; simp [C]]
  simp [Ff, hφ1]

/-- Helper: summability of the tail series in `nonArchWeilPV` for compactly supported `φ`. -/
private lemma summable_nonArchWeilPV_tail (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] (μ : Measure (v.adicCompletion K)ˣ)
    {φ : (v.adicCompletion K)ˣ → ℂ} (hφ_cs : HasCompactSupport φ) :
    Summable fun m : ℤ ↦ if m = 0 then (0 : ℂ) else
      (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
          φ (g * (exists_localUniformizer v).choose ^ m) ∂μ := by
  obtain ⟨F, -, hF⟩ := exists_finset_cosets_of_hasCompactSupport v
    (exists_localUniformizer v).choose_spec.1 hφ_cs
  refine summable_of_ne_finset_zero (s := F) fun m hm ↦ ?_
  split_ifs with hm0
  · rfl
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun g hg ↦ hF m hm g hg, mul_zero]

/-- Additivity of `nonArchWeilPV` on locally constant compactly supported functions. -/
theorem nonArchWeilPV_add (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (μ : Measure (v.adicCompletion K)ˣ) [μ.IsHaarMeasure]
    {φ₁ φ₂ : (v.adicCompletion K)ˣ → ℂ}
    (h1_lc : IsLocallyConstant φ₁) (h1_cs : HasCompactSupport φ₁)
    (h2_lc : IsLocallyConstant φ₂) (h2_cs : HasCompactSupport φ₂) :
    nonArchWeilPV v μ (φ₁ + φ₂) = nonArchWeilPV v μ φ₁ + nonArchWeilPV v μ φ₂ := by
  set π := (exists_localUniformizer v).choose
  have hK1 := (continuous_sub_apply_one_mul_nonArchWeilKernel v
    h1_lc).continuousOn.integrableOn_compact (μ := μ) (isCompact_localUnits v)
  have hK2 := (continuous_sub_apply_one_mul_nonArchWeilKernel v
    h2_lc).continuousOn.integrableOn_compact (μ := μ) (isCompact_localUnits v)
  have h1_int : ∀ m : ℤ, IntegrableOn (fun g ↦ φ₁ (g * π ^ m))
      (localUnits v : Set (v.adicCompletion K)ˣ) μ := fun m ↦
    (h1_lc.continuous.comp (continuous_id.mul continuous_const)).continuousOn.integrableOn_compact
      (isCompact_localUnits v)
  have h2_int : ∀ m : ℤ, IntegrableOn (fun g ↦ φ₂ (g * π ^ m))
      (localUnits v : Set (v.adicCompletion K)ˣ) μ := fun m ↦
    (h2_lc.continuous.comp (continuous_id.mul continuous_const)).continuousOn.integrableOn_compact
      (isCompact_localUnits v)
  unfold nonArchWeilPV nonArchWeilPVWith
  have hfirst : (∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
      ((φ₁ + φ₂) g - (φ₁ + φ₂) 1) * (nonArchWeilKernel v g : ℂ) ∂μ) =
      (∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
        (φ₁ g - φ₁ 1) * (nonArchWeilKernel v g : ℂ) ∂μ) +
      (∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
        (φ₂ g - φ₂ 1) * (nonArchWeilKernel v g : ℂ) ∂μ) := by
    rw [← integral_add hK1 hK2]
    refine setIntegral_congr_fun (isOpen_localUnits v).measurableSet fun g _ ↦ ?_
    simp only [Pi.add_apply]; ring
  have htail : (∑' m : ℤ, if m = 0 then (0 : ℂ) else
      (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ), (φ₁ + φ₂) (g * π ^ m) ∂μ) =
      (∑' m : ℤ, if m = 0 then (0 : ℂ) else
        (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
          ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ), φ₁ (g * π ^ m) ∂μ) +
      (∑' m : ℤ, if m = 0 then (0 : ℂ) else
        (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
          ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ), φ₂ (g * π ^ m) ∂μ) := by
    rw [← (summable_nonArchWeilPV_tail v μ h1_cs).tsum_add
      (summable_nonArchWeilPV_tail v μ h2_cs)]
    refine tsum_congr fun m ↦ ?_
    split_ifs
    · simp
    · rw [← mul_add, ← integral_add (h1_int m) (h2_int m)]; rfl
  rw [hfirst, htail]; ring

/-- Complex scalar homogeneity of `nonArchWeilPV`. -/
theorem nonArchWeilPV_smul (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ]
    (μ : Measure (v.adicCompletion K)ˣ) (c : ℂ) (φ : (v.adicCompletion K)ˣ → ℂ) :
    nonArchWeilPV v μ (c • φ) = c * nonArchWeilPV v μ φ := by
  unfold nonArchWeilPV nonArchWeilPVWith
  have hfirst : (∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
      ((c • φ) g - (c • φ) 1) * (nonArchWeilKernel v g : ℂ) ∂μ) =
      c * ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
        (φ g - φ 1) * (nonArchWeilKernel v g : ℂ) ∂μ := by
    rw [← integral_const_mul]; congr 1; ext g; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfirst, mul_add, ← tsum_mul_left]; congr 1
  refine tsum_congr fun m ↦ ?_
  split_ifs
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring

/-- Exact geometric sum `∑'_{m ≠ 0} q ^ (-|m| / 2) = 2 / (q ^ (1/2) - 1)` for `q > 1`. -/
private lemma hasSum_zpow_abs_half {q : ℝ} (hq : 1 < q) :
    HasSum (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else q ^ (-((|m| : ℝ) / 2)))
      (2 / (q ^ (1 / 2 : ℝ) - 1)) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  let f : ℤ → ℝ := fun m ↦ if m = 0 then (0 : ℝ) else q ^ (-((|m| : ℝ) / 2))
  let r : ℝ := q ^ (-(1 / 2 : ℝ))
  have hqhalf : 1 < q ^ (1 / 2 : ℝ) := Real.one_lt_rpow hq (by norm_num)
  have hr_eq : r = (q ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hqpos.le _
  have hr_lt : r < 1 := hr_eq ▸ inv_lt_one_of_one_lt₀ hqhalf
  have hsucc : ∀ k : ℕ, f ((k + 1 : ℕ) : ℤ) = r * r ^ k := by
    intro k
    have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [← pow_succ']
    simp only [f, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), r,
      ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
    congr 1
    rw [show (|((k + 1 : ℕ) : ℤ)| : ℝ) = (k : ℝ) + 1 by
      rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < ((k + 1 : ℕ) : ℤ))]; push_cast; rfl]
    push_cast; ring
  have hnat1 : HasSum (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℤ)) (r / (1 - r)) := by
    simp_rw [hsucc]
    have hg := (hasSum_geometric_of_lt_one (show 0 ≤ r from Real.rpow_nonneg hqpos.le _)
      hr_lt).mul_left r
    simpa [div_eq_mul_inv] using hg
  have hnat : HasSum (fun k : ℕ ↦ f (k : ℤ)) (r / (1 - r)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [f] using hnat1
  have hneg : HasSum (fun k : ℕ ↦ f (-(k : ℤ))) (r / (1 - r)) :=
    hnat.congr_fun fun k ↦ by simp [f]
  have hsumm : Summable f :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hnat.summable, hneg.summable⟩
  have hval : r / (1 - r) + r / (1 - r) = 2 / (q ^ (1 / 2 : ℝ) - 1) := by
    have hqhalf0 : q ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    have hsub1 : q ^ (1 / 2 : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hqhalf.ne'
    have hsub2 : 1 - (q ^ (1 / 2 : ℝ))⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hqhalf).ne'
    rw [hr_eq]; field_simp [hqhalf0, hsub1, hsub2]; ring
  have htsum : ∑' m : ℤ, f m = 2 / (q ^ (1 / 2 : ℝ) - 1) := by
    have h := tsum_nat_add_neg hsumm
    rw [hnat.summable.tsum_add hneg.summable, hnat.tsum_eq, hneg.tsum_eq,
      show f 0 = 0 by simp [f], add_zero, hval] at h
    exact h.symm
  exact htsum ▸ hsumm.hasSum

/-- **Continuity bound for `nonArchWeilPV`**: explicit sup-norm bound on functions supported in
`{u | A ≤ ‖u‖ ≤ B}` and invariant under the compact open unit subgroup `U_n(v)`. -/
theorem norm_nonArchWeilPV_le (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ]
    (μ : Measure (v.adicCompletion K)ˣ) [μ.IsHaarMeasure]
    {A B M : ℝ} (hA : 0 < A) (hM : 0 ≤ M) (n : ℕ)
    {φ : (v.adicCompletion K)ˣ → ℂ}
    (hsupp : Function.support φ ⊆ {u : (v.adicCompletion K)ˣ |
      A ≤ ‖(u : v.adicCompletion K)‖ ∧ ‖(u : v.adicCompletion K)‖ ≤ B})
    (hinv : ∀ u : (v.adicCompletion K)ˣ, ∀ h ∈ TauCeti.unitFiltration (v.adicCompletion K) n,
      φ (u * h) = φ u)
    (hbound : ∀ u : (v.adicCompletion K)ˣ, ‖φ u‖ ≤ M) :
    ‖nonArchWeilPV v μ φ‖ ≤
      (μ (localUnits v : Set (v.adicCompletion K)ˣ)).toReal *
        (2 * (v.asIdeal.absNorm : ℝ) ^ n +
          2 / ((v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ) - 1)) * M := by
  have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := one_lt_absNorm_real v
  have hqpos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := zero_lt_one.trans hq
  have hμfin : μ (localUnits v : Set (v.adicCompletion K)ˣ) < ∞ :=
    (isCompact_localUnits v).measure_lt_top
  -- Bound the `m = 0` integral over `localUnits v`.
  have hbound_zero : ‖∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
      (φ g - φ 1) * (nonArchWeilKernel v g : ℂ) ∂μ‖ ≤
      (2 * (v.asIdeal.absNorm : ℝ) ^ n * M) *
        (μ (localUnits v : Set (v.adicCompletion K)ˣ)).toReal := by
    have hpt : ∀ g ∈ (localUnits v : Set (v.adicCompletion K)ˣ),
        ‖(φ g - φ 1) * (nonArchWeilKernel v g : ℂ)‖ ≤ 2 * (v.asIdeal.absNorm : ℝ) ^ n * M := by
      intro g hg
      by_cases hgn : g ∈ TauCeti.unitFiltration (v.adicCompletion K) n
      · rw [show φ g = φ 1 by simpa using hinv 1 g hgn, sub_self, zero_mul, norm_zero]; positivity
      · have hgt : WithZero.exp (-(n : ℤ)) < Valued.v ((1 : v.adicCompletion K) - g) := by
          rw [Valuation.map_sub_swap]; by_contra hle; push Not at hle
          exact hgn ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v).mpr
            ⟨(mem_localUnits_iff_valued_eq_one v g).mp hg, hle⟩)
        have hne : (1 : v.adicCompletion K) - g ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero] at hgt; exact not_lt_of_ge (bot_le : (0 : ℤᵐ⁰) ≤ _) hgt
        have hlog : -(n : ℤ) < WithZero.log (Valued.v ((1 : v.adicCompletion K) - g)) := by
          rw [← WithZero.exp_log ((Valued.v).ne_zero_iff.mpr hne)] at hgt
          exact WithZero.exp_lt_exp.mp hgt
        have hnorm_ge : (v.asIdeal.absNorm : ℝ) ^ (-(n : ℤ)) ≤
            ‖(1 : v.adicCompletion K) - (g : v.adicCompletion K)‖ := by
          rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hne]
          exact zpow_le_zpow_right₀ hq.le hlog.le
        have hkern_le : nonArchWeilKernel v g ≤ (v.asIdeal.absNorm : ℝ) ^ n := by
          rw [nonArchWeilKernel, (mem_localUnits_iff_norm_eq_one v g).mp hg, Real.one_rpow, one_div]
          calc (‖(1 : v.adicCompletion K) - (g : v.adicCompletion K)‖)⁻¹
              ≤ ((v.asIdeal.absNorm : ℝ) ^ (-(n : ℤ)))⁻¹ := inv_anti₀ (zpow_pos hqpos _) hnorm_ge
            _ = (v.asIdeal.absNorm : ℝ) ^ n := by rw [zpow_neg, inv_inv, zpow_natCast]
        have hsub : ‖φ g - φ 1‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans (by linarith [hbound g, hbound 1])
        have hkn : 0 ≤ nonArchWeilKernel v g := by unfold nonArchWeilKernel; positivity
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hkn]
        calc ‖φ g - φ 1‖ * nonArchWeilKernel v g
            ≤ (2 * M) * (v.asIdeal.absNorm : ℝ) ^ n := mul_le_mul hsub hkern_le hkn (by positivity)
          _ = 2 * (v.asIdeal.absNorm : ℝ) ^ n * M := by ring
    simpa [Measure.real, mul_comm] using norm_setIntegral_le_of_norm_le_const hμfin hpt
  -- Bound the `m ≠ 0` tail sum: `hsupp` and `hA` cut it to a finite range `[-N, N]`.
  set π := (exists_localUniformizer v).choose
  have hπ := (exists_localUniformizer v).choose_spec.1
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt B hq
  obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt A⁻¹ hq
  set N : ℕ := max N₁ N₂
  let F : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let term : ℤ → ℂ := fun m ↦ if m = 0 then (0 : ℂ) else
    (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
      ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ), φ (g * π ^ m) ∂μ
  let major : ℤ → ℝ := fun m ↦
    (if m = 0 then (0 : ℝ) else (v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2))) *
      (M * (μ (localUnits v : Set (v.adicCompletion K)ˣ)).toReal)
  have hvan : ∀ m ∉ F, term m = 0 := by
    intro m hm
    by_cases hm0 : m = 0
    · simp [term, hm0]
    · suffices ∀ g ∈ localUnits v, φ (g * π ^ m) = 0 by
        simp [term, hm0, setIntegral_eq_zero_of_forall_eq_zero this]
      intro g hg; by_contra hne
      obtain ⟨hge, hle⟩ := hsupp hne
      rw [norm_mul_uniformizer_zpow v hπ hg m] at hge hle
      have hnot : m < -(N : ℤ) ∨ (N : ℤ) < m := by
        simp only [F, Finset.mem_Icc, not_and_or, not_le] at hm; exact hm
      rcases hnot with hlt | hgt
      · have hB : B < (v.asIdeal.absNorm : ℝ) ^ (-m) :=
          hN₁.trans_le (by
            simpa [zpow_natCast] using zpow_le_zpow_right₀ hq.le (by omega : (N₁ : ℤ) ≤ -m))
        linarith
      · have hAinv : A⁻¹ < (v.asIdeal.absNorm : ℝ) ^ m :=
          hN₂.trans_le (by
            simpa [zpow_natCast] using zpow_le_zpow_right₀ hq.le (by omega : (N₂ : ℤ) ≤ m))
        have hltA : (v.asIdeal.absNorm : ℝ) ^ (-m) < A := by
          rw [zpow_neg, inv_lt_comm₀ (zpow_pos hqpos m) hA]; exact hAinv
        linarith
  have hterm_le : ∀ m : ℤ, ‖term m‖ ≤ major m := by
    intro m; by_cases hm : m = 0
    · simp [term, major, hm]
    · simp only [term, major, ite_eq_right_iff.mpr (fun h ↦ absurd h hm), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hqpos.le _)]
      gcongr
      simpa [Measure.real, mul_comm] using norm_setIntegral_le_of_norm_le_const (μ := μ)
        (s := (localUnits v : Set (v.adicCompletion K)ˣ)) hμfin (fun g _ ↦ hbound (g * π ^ m))
  have hmajor_sum := (hasSum_zpow_abs_half hq).mul_right
    (M * (μ (localUnits v : Set (v.adicCompletion K)ˣ)).toReal)
  have hbound_tail : ‖∑' m : ℤ, term m‖ ≤
      (2 / ((v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ) - 1)) *
        (M * (μ (localUnits v : Set (v.adicCompletion K)ˣ)).toReal) := by
    rw [tsum_eq_sum hvan]
    calc ‖∑ m ∈ F, term m‖ ≤ ∑ m ∈ F, ‖term m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ F, major m := Finset.sum_le_sum fun m _ ↦ hterm_le m
      _ ≤ _ := sum_le_hasSum F (fun m _ ↦ by
          dsimp [major]; split_ifs <;> positivity) hmajor_sum
  unfold nonArchWeilPV nonArchWeilPVWith
  calc ‖(∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
          (φ g - φ 1) * (nonArchWeilKernel v g : ℂ) ∂μ) + ∑' m : ℤ, term m‖
      ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hbound_zero hbound_tail
    _ = _ := by ring

/-- **Almost-everywhere vanishing (quantitative form)**: if `φ` on `C_K` is supported where
`A ≤ |c|_K ≤ B`, is `𝒪_vˣ`-invariant at `v`, and `q_v > max B A⁻¹`, then
`nonArchWeilPV v μ (φ ∘ ofAdicCompletion v) = 0`. -/
theorem nonArchWeilPV_eq_zero_of_large_absNorm (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] (μ : Measure (v.adicCompletion K)ˣ)
    {φ : IdeleClassGroup (𝓞 K) K → ℂ} {A B : ℝ} (hA : 0 < A)
    (hsupp : ∀ c : IdeleClassGroup (𝓞 K) K, φ c ≠ 0 →
      A ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) ∧ ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ B)
    (hinv : ∀ u ∈ localUnits v, φ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = φ 1)
    (hlarge : max B A⁻¹ < (v.asIdeal.absNorm : ℝ)) :
    nonArchWeilPV v μ (φ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) = 0 := by
  unfold nonArchWeilPV nonArchWeilPVWith
  set π := (exists_localUniformizer v).choose
  have hπ := (exists_localUniformizer v).choose_spec.1
  have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := one_lt_absNorm_real v
  have hqB : B < (v.asIdeal.absNorm : ℝ) := (le_max_left B A⁻¹).trans_lt hlarge
  have hqinvA : (v.asIdeal.absNorm : ℝ)⁻¹ < A :=
    (inv_lt_comm₀ (zero_lt_one.trans hq) hA).mpr ((le_max_right B A⁻¹).trans_lt hlarge)
  have hfirst : ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
      ((φ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) g -
        (φ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) 1) *
        (nonArchWeilKernel v g : ℂ) ∂μ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun g hg ↦ by
      simp only [Function.comp_apply, map_one, hinv g hg, sub_self, zero_mul]
  have hsecond : ∀ m : ℤ, (if m = 0 then (0 : ℂ) else
      (((v.asIdeal.absNorm : ℝ) ^ (-((|m| : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ g in (localUnits v : Set (v.adicCompletion K)ˣ),
          (φ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) (g * π ^ m) ∂μ) = 0 := by
    intro m; split_ifs with hm
    · rfl
    · rw [setIntegral_eq_zero_of_forall_eq_zero fun g hg ↦ ?_, mul_zero]
      by_contra hne
      have ⟨hge, hle⟩ := hsupp _ hne
      rw [IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
        coe_ideleNorm_ofAdicCompletion, norm_mul_uniformizer_zpow v hπ hg m] at hge hle
      rcases lt_or_gt_of_ne hm with hneg | hpos
      · have hpow : (v.asIdeal.absNorm : ℝ) ≤ (v.asIdeal.absNorm : ℝ) ^ (-m) := by
          simpa using zpow_le_zpow_right₀ hq.le (by omega : (1 : ℤ) ≤ -m)
        linarith
      · have hpow : (v.asIdeal.absNorm : ℝ) ^ (-m) ≤ (v.asIdeal.absNorm : ℝ)⁻¹ := by
          simpa [zpow_neg_one] using zpow_le_zpow_right₀ hq.le (by omega : -m ≤ (-1 : ℤ))
        linarith
  rw [hfirst, zero_add]; simp only [hsecond, tsum_zero]

/-- **Almost-everywhere vanishing (finiteness of non-Archimedean Weil terms)**: for a compactly
supported function `φ : C_K → ℂ` that is `𝒪_vˣ`-invariant outside a finite set `S` of finite
places, only finitely many finite places have nonzero `normalizedNonArchWeilPV`. -/
theorem finite_support_nonArchWeilPV
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    (μ : ∀ v : HeightOneSpectrum (𝓞 K), Measure (v.adicCompletion K)ˣ)
    {φ : IdeleClassGroup (𝓞 K) K → ℂ} (hφ_cs : HasCompactSupport φ)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hinv : ∀ v ∉ S, ∀ u ∈ localUnits v,
      φ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = φ 1) :
    {v : HeightOneSpectrum (𝓞 K) |
      normalizedNonArchWeilPV v (μ v)
        (φ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) ≠ 0}.Finite := by
  have hcont : Continuous fun c : IdeleClassGroup (𝓞 K) K ↦ ((ideleClassNorm c : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_ideleClassNorm (K := K)))
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨cA, -, hmin⟩ := hφ_cs.exists_isMinOn hne hcont.continuousOn
    obtain ⟨cB, -, hmax⟩ := hφ_cs.exists_isMaxOn hne hcont.continuousOn
    set A : ℝ := ((ideleClassNorm cA : ℝ≥0) : ℝ)
    set B : ℝ := ((ideleClassNorm cB : ℝ≥0) : ℝ)
    set N : ℕ := Nat.ceil (max B A⁻¹)
    refine (S.finite_toSet.union
      (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) N)).subset ?_
    intro v hv; by_contra hnot
    simp only [Set.mem_union, Finset.mem_coe, not_or] at hnot
    have hgt : N < v.asIdeal.absNorm := lt_of_not_ge hnot.2
    have hlarge : max B A⁻¹ < (v.asIdeal.absNorm : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hgt)
    have hzero := nonArchWeilPV_eq_zero_of_large_absNorm v (μ v) (coe_ideleClassNorm_pos cA)
      (fun c hc ↦ ⟨hmin (subset_tsupport φ hc), hmax (subset_tsupport φ hc)⟩)
      (hinv v hnot.1) hlarge
    exact hv (by simp [normalizedNonArchWeilPV, hzero])
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hφ0 : φ = 0 := funext fun c ↦ image_eq_zero_of_notMem_tsupport (by simp [hne])
    suffices {v : HeightOneSpectrum (𝓞 K) |
        normalizedNonArchWeilPV v (μ v)
          (φ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) ≠ 0} = ∅ by
      rw [this]; exact Set.finite_empty
    ext v; simp [hφ0, normalizedNonArchWeilPV, nonArchWeilPV, nonArchWeilPVWith]

end NonArchimedean

/-! ## Section 3: Concrete `2`-adic witness over `ℚ` -/

section RatWitnesses

/-- The height-one prime of `𝓞 ℚ` lying over the rational prime `2`. -/
def ratPrimeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

/-- The residue norm of `ratPrimeTwo` is `2`. -/
theorem absNorm_ratPrimeTwo : ratPrimeTwo.asIdeal.absNorm = 2 := by
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact congrArg Subtype.val
    (Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)) ⟨2, Nat.prime_two⟩)

/-- Concrete witness over `ℚ`: the `2`-adic unit group embeds as a closed subgroup of `C_ℚ`, and
for a uniformizer `π`, `nonArchWeilKernel` on `g * π ^ m` (`m ≠ 0`) equals `2 ^ (-|m| / 2)`. -/
theorem rat_two_adic_witness :
    IsClosedEmbedding (IdeleClassGroup.ofAdicCompletion (𝓞 ℚ) ℚ ratPrimeTwo) ∧
      ∃ π : (ratPrimeTwo.adicCompletion ℚ)ˣ,
        Valued.v (π : ratPrimeTwo.adicCompletion ℚ) = WithZero.exp (-1) ∧
        ∀ g ∈ localUnits ratPrimeTwo, ∀ m : ℤ, m ≠ 0 →
          nonArchWeilKernel ratPrimeTwo (g * π ^ m) = (2 : ℝ) ^ (-((|m| : ℝ) / 2)) := by
  refine ⟨isClosedEmbedding_ofAdicCompletion_ideleClass ratPrimeTwo, ?_⟩
  obtain ⟨π, hπ, -⟩ := exists_localUniformizer ratPrimeTwo
  refine ⟨π, hπ, fun g hg m hm ↦ ?_⟩
  rw [nonArchWeilKernel_mul_uniformizer_zpow ratPrimeTwo hπ hg hm, absNorm_ratPrimeTwo]
  norm_num

end RatWitnesses

end NumberTheory.HeckeAnalytic
