/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Order
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.Variation.Regular

/-!
# Regular Signed Borel Measures and Compact Hausdorff Signed Riesz–Markov Representation

On any Borel `R₁` space `α`, the signed Borel measures whose total variation is a regular Borel
measure form a norm-closed abstract `L`-Banach sublattice
`MeasureTheory.RegularRadonSignedMeasure α` (`RadonSignedMeasure.regularSubmodule α`) of
`RadonSignedMeasure α`, coinciding with all finite signed Borel measures when `α` is `σ`-compact
and pseudometrizable. On every compact Hausdorff Borel space `K`, integration against Jordan parts
establishes a bipositive linear isometry equivalence
`StrongDual ℝ C(K, ℝ) ≃ₗᵢ[ℝ] RegularRadonSignedMeasure K` extending the compact metric
representation `MeasureTheory.signedRieszMarkovEquiv`, proved entirely under standard Lean axioms.

## Main definitions

* `MeasureTheory.RadonSignedMeasure.regularSubmodule`: the `ℝ`-submodule of `RadonSignedMeasure α`
  whose total variation is a regular Borel measure.
* `MeasureTheory.RegularRadonSignedMeasure`: abbreviation for
  `RadonSignedMeasure.regularSubmodule α`, equipped with its `AL`-Banach lattice structure.
* `MeasureTheory.RegularRadonSignedMeasure.ofMeasure`,
  `MeasureTheory.RegularRadonSignedMeasure.dirac`: canonical embeddings of finite regular Borel
  measures and Dirac point masses into `RegularRadonSignedMeasure α`.
* `MeasureTheory.RegularRadonSignedMeasure.toContinuousMapDual`: canonical linear isometry
  `RegularRadonSignedMeasure K →ₗᵢ[ℝ] StrongDual ℝ C(K, ℝ)` on a compact Hausdorff Borel space `K`.
* `MeasureTheory.compactSignedRieszMarkovEquiv`: the compact Hausdorff signed
  Riesz–Markov–Kakutani linear isometry equivalence
  `StrongDual ℝ C(K, ℝ) ≃ₗᵢ[ℝ] RegularRadonSignedMeasure K`.

## Main results

* `MeasureTheory.RadonSignedMeasure.norm_eq_apply_univ_of_nonneg`,
  `MeasureTheory.RadonSignedMeasure.instHasALNorm`: abstract `L`-norm on `RadonSignedMeasure α`.
* `MeasureTheory.RadonSignedMeasure.mem_regularSubmodule_iff_posPart_and_negPart`,
  `MeasureTheory.RadonSignedMeasure.ofMeasure_mem_regularSubmodule_iff`,
  `MeasureTheory.RadonSignedMeasure.posPart_mem_regularSubmodule`,
  `MeasureTheory.RadonSignedMeasure.negPart_mem_regularSubmodule`,
  `MeasureTheory.RadonSignedMeasure.sup_mem_regularSubmodule`,
  `MeasureTheory.RadonSignedMeasure.inf_mem_regularSubmodule`: Jordan-part characterization and
  lattice closure of `regularSubmodule α`.
* `MeasureTheory.RadonSignedMeasure.regularSubmodule.instLattice`,
  `MeasureTheory.RadonSignedMeasure.regularSubmodule.instHasSolidNorm`,
  `MeasureTheory.RadonSignedMeasure.regularSubmodule.instHasALNorm`,
  `MeasureTheory.RadonSignedMeasure.regularSubmodule.instCompleteSpace`,
  `MeasureTheory.RadonSignedMeasure.isClosed_regularSubmodule`,
  `MeasureTheory.RadonSignedMeasure.regularSubmodule_eq_top`: closed `AL`-Banach sublattice
  structure and equality with `⊤` on `σ`-compact pseudometrizable Borel spaces.
* `MeasureTheory.compactSignedRieszMarkovEquiv_apply_integral`,
  `MeasureTheory.compactSignedRieszMarkovEquiv_nonneg_iff`,
  `MeasureTheory.compactSignedRieszMarkovEquiv_symm_nonneg_iff`: integral representation and
  bipositivity of `compactSignedRieszMarkovEquiv`.
* `MeasureTheory.coe_compactSignedRieszMarkovEquiv_eq_signedRieszMarkovEquiv`: compatibility with
  the compact metric representation `MeasureTheory.signedRieszMarkovEquiv`.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987,
  ISBN 0-07-100276-6.
* V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer-Verlag, Berlin, 1974,
  doi:10.1007/978-3-642-65970-6.
* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  3rd ed., Springer, Berlin, 2006, doi:10.1007/3-540-29587-9.
* S. Kakutani, *Concrete Representation of Abstract (L)-Spaces and the Mean Ergodic Theorem*,
  Ann. of Math. (2) 42 (1941), 523–537, doi:10.2307/1968915.
-/

public section

noncomputable section

open Filter Set Topology
open scoped CompactlySupported ENNReal NNReal ZeroAtInfty

namespace MeasureTheory

namespace RadonSignedMeasure

section ALNorm

variable {α : Type*} [MeasurableSpace α]

/-- Total variation of `ofMeasure ρ` equals `ρ`. -/
theorem totalVariation_ofMeasure (ρ : Measure α) [IsFiniteMeasure ρ] :
    (ofMeasure ρ).toSignedMeasure.totalVariation = ρ := by
  have hjd : ρ.toSignedMeasure.toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [ofMeasure_def, toSignedMeasure_ofSignedMeasure, SignedMeasure.totalVariation, hjd, add_zero]

/-- For a nonnegative `RadonSignedMeasure`, the total-variation norm equals its value on `univ`. -/
theorem norm_eq_apply_univ_of_nonneg {μ : RadonSignedMeasure α} (hμ : 0 ≤ μ) :
    ‖μ‖ = μ Set.univ := by
  have habs := congrArg (fun ν : RadonSignedMeasure α ↦ ν Set.univ) (abs_eq_totalVariation μ)
  rw [abs_of_nonneg hμ, ofMeasure_apply MeasurableSet.univ] at habs
  exact habs.symm

/-- The total-variation norm on `RadonSignedMeasure α` is an abstract `L`-norm (`AL`-norm):
`‖μ + ν‖ = ‖μ‖ + ‖ν‖` for `0 ≤ μ` and `0 ≤ ν`. -/
instance instHasALNorm : HasALNorm (RadonSignedMeasure α) where
  norm_add_eq_add μ ν hμ hν := by
    rw [norm_eq_apply_univ_of_nonneg (add_nonneg hμ hν), add_apply,
      norm_eq_apply_univ_of_nonneg hμ, norm_eq_apply_univ_of_nonneg hν]

end ALNorm

section CompletenessHelpers

variable {α : Type*} [MeasurableSpace α]

private theorem sum_apply_eq_coe_tsum {ν : ℕ → Measure α} {s : Set α} (hs : MeasurableSet s)
    (hsum : Summable fun n ↦ (ν n).real s) (hfin : ∀ n, IsFiniteMeasure (ν n)) :
    Measure.sum ν s = ((∑' n : ℕ, Real.toNNReal ((ν n).real s) : ℝ≥0) : ℝ≥0∞) := by
  have hf : Summable fun n ↦ Real.toNNReal ((ν n).real s) := by
    refine NNReal.summable_coe.mp ?_
    simpa only [Real.coe_toNNReal _ measureReal_nonneg] using hsum
  rw [Measure.sum_apply _ hs, ENNReal.coe_tsum hf]
  refine tsum_congr fun n ↦ ?_
  have := hfin n
  rw [measureReal_def]
  exact (ENNReal.ofReal_toReal (measure_ne_top (ν n) s)).symm

private theorem sum_measure_isFiniteMeasure {ν : ℕ → Measure α}
    (hsum : Summable fun n ↦ (ν n).real Set.univ) (hfin : ∀ n, IsFiniteMeasure (ν n)) :
    IsFiniteMeasure (Measure.sum ν) :=
  ⟨by rw [sum_apply_eq_coe_tsum MeasurableSet.univ hsum hfin]; exact ENNReal.coe_lt_top⟩

private theorem sum_measure_real_apply {ν : ℕ → Measure α}
    (hsum : Summable fun n ↦ (ν n).real Set.univ) (hfin : ∀ n, IsFiniteMeasure (ν n))
    {s : Set α} (hs : MeasurableSet s) :
    (Measure.sum ν).real s = ∑' n : ℕ, (ν n).real s := by
  have hsum_s : Summable fun n ↦ (ν n).real s :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ by have := hfin n; exact measureReal_mono (subset_univ s)) hsum
  rw [measureReal_def, sum_apply_eq_coe_tsum hs hsum_s hfin, ENNReal.coe_toReal, NNReal.coe_tsum]
  exact tsum_congr fun _ ↦ Real.coe_toNNReal _ measureReal_nonneg

private theorem finset_range_sum_apply (u : ℕ → RadonSignedMeasure α) (m : ℕ) (s : Set α) :
    (∑ i ∈ Finset.range m, u i) s = ∑ i ∈ Finset.range m, u i s := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, add_apply, ih]

private theorem summable_posPart_univ_of_summable_norm {u : ℕ → RadonSignedMeasure α}
    (hu : Summable fun n ↦ ‖u n‖) :
    Summable fun n ↦ ((u n).toSignedMeasure.toJordanDecomposition.posPart).real Set.univ :=
  Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun n ↦ by
      rw [norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation,
        measureReal_add_apply]
      exact le_add_of_nonneg_right measureReal_nonneg) hu

private theorem summable_negPart_univ_of_summable_norm {u : ℕ → RadonSignedMeasure α}
    (hu : Summable fun n ↦ ‖u n‖) :
    Summable fun n ↦ ((u n).toSignedMeasure.toJordanDecomposition.negPart).real Set.univ :=
  Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun n ↦ by
      rw [norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation,
        measureReal_add_apply]
      exact le_add_of_nonneg_left measureReal_nonneg) hu

private theorem tendsto_sum_of_summable_norm {u : ℕ → RadonSignedMeasure α}
    (hu : Summable fun n ↦ ‖u n‖)
    [IsFiniteMeasure (Measure.sum fun n ↦ (u n).toSignedMeasure.toJordanDecomposition.posPart)]
    [IsFiniteMeasure (Measure.sum fun n ↦ (u n).toSignedMeasure.toJordanDecomposition.negPart)] :
    Tendsto (fun m ↦ ∑ i ∈ Finset.range m, u i) atTop
      (𝓝 (ofMeasure (Measure.sum fun n ↦ (u n).toSignedMeasure.toJordanDecomposition.posPart) -
        ofMeasure (Measure.sum fun n ↦ (u n).toSignedMeasure.toJordanDecomposition.negPart))) := by
  let p : ℕ → Measure α := fun n ↦ (u n).toSignedMeasure.toJordanDecomposition.posPart
  let q : ℕ → Measure α := fun n ↦ (u n).toSignedMeasure.toJordanDecomposition.negPart
  have hnorm_eq (n : ℕ) : ‖u n‖ = (p n).real Set.univ + (q n).real Set.univ := by
    rw [norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, measureReal_add_apply]
  have hp_sum : Summable fun n ↦ (p n).real Set.univ := summable_posPart_univ_of_summable_norm hu
  have hq_sum : Summable fun n ↦ (q n).real Set.univ := summable_negPart_univ_of_summable_norm hu
  let L : RadonSignedMeasure α := ofMeasure (Measure.sum p) - ofMeasure (Measure.sum q)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (tendsto_sum_nat_add fun n ↦ ‖u n‖)
  have hp_m : Summable fun k ↦ (p (k + m)).real Set.univ := (summable_nat_add_iff m).mpr hp_sum
  have hq_m : Summable fun k ↦ (q (k + m)).real Set.univ := (summable_nat_add_iff m).mpr hq_sum
  have hP_m : IsFiniteMeasure (Measure.sum fun k ↦ p (k + m)) :=
    sum_measure_isFiniteMeasure hp_m (fun _ ↦ inferInstance)
  have hQ_m : IsFiniteMeasure (Measure.sum fun k ↦ q (k + m)) :=
    sum_measure_isFiniteMeasure hq_m (fun _ ↦ inferInstance)
  have hdiff : ∑ i ∈ Finset.range m, u i - L =
      ofMeasure (Measure.sum fun k ↦ q (k + m)) - ofMeasure (Measure.sum fun k ↦ p (k + m)) := by
    ext1; ext s hs
    rw [coe_toSignedMeasure, coe_toSignedMeasure, sub_apply, sub_apply, sub_apply,
      finset_range_sum_apply, ofMeasure_apply hs, ofMeasure_apply hs,
      ofMeasure_apply hs, ofMeasure_apply hs,
      sum_measure_real_apply hp_sum (fun _ ↦ inferInstance) hs,
      sum_measure_real_apply hq_sum (fun _ ↦ inferInstance) hs,
      sum_measure_real_apply hp_m (fun _ ↦ inferInstance) hs,
      sum_measure_real_apply hq_m (fun _ ↦ inferInstance) hs]
    have hp_sum_s : Summable fun n ↦ (p n).real s :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ measureReal_mono (subset_univ s)) hp_sum
    have hq_sum_s : Summable fun n ↦ (q n).real s :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ measureReal_mono (subset_univ s)) hq_sum
    rw [← hp_sum_s.sum_add_tsum_nat_add m, ← hq_sum_s.sum_add_tsum_nat_add m]
    have hterm : ∑ i ∈ Finset.range m, u i s =
        ∑ i ∈ Finset.range m, (p i).real s - ∑ i ∈ Finset.range m, (q i).real s := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hjd := (u i).toSignedMeasure.toSignedMeasure_toJordanDecomposition
      have happ := congrArg (fun ν : SignedMeasure α ↦ ν s) hjd
      simpa [p, q, JordanDecomposition.toSignedMeasure, hs] using happ.symm
    rw [hterm]
    ring
  rw [hdiff]
  calc
    ‖ofMeasure (Measure.sum fun k ↦ q (k + m)) - ofMeasure (Measure.sum fun k ↦ p (k + m))‖
      ≤ ‖ofMeasure (Measure.sum fun k ↦ q (k + m))‖ +
          ‖ofMeasure (Measure.sum fun k ↦ p (k + m))‖ := norm_sub_le _ _
    _ = (Measure.sum fun k ↦ q (k + m)).real Set.univ +
          (Measure.sum fun k ↦ p (k + m)).real Set.univ := by
        rw [norm_ofMeasure, norm_ofMeasure]
    _ = ∑' k : ℕ, ‖u (k + m)‖ := by
        rw [sum_measure_real_apply hq_m (fun _ ↦ inferInstance) MeasurableSet.univ,
          sum_measure_real_apply hp_m (fun _ ↦ inferInstance) MeasurableSet.univ,
          ← hq_m.tsum_add hp_m]
        exact tsum_congr fun k ↦ by rw [hnorm_eq (k + m), add_comm]

end CompletenessHelpers

/-! ### 1. Closed `AL`-Banach sublattice of regular signed Borel measures -/

section RegularSubmodule

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-- Total variation of `(0 : RadonSignedMeasure α)` is a regular Borel measure. -/
theorem regular_totalVariation_zero :
    (0 : RadonSignedMeasure α).toSignedMeasure.totalVariation.Regular := by
  rw [toSignedMeasure_zero, SignedMeasure.totalVariation_zero]
  infer_instance

/-- Total variation of a scalar multiple of a regular signed Borel measure is regular. -/
theorem regular_totalVariation_smul (c : ℝ) {μ : RadonSignedMeasure α}
    (hμ : μ.toSignedMeasure.totalVariation.Regular) :
    (c • μ).toSignedMeasure.totalVariation.Regular := by
  rw [toSignedMeasure_smul, SignedMeasure.totalVariation_eq_variation]
  have : μ.toSignedMeasure.variation.Regular := by
    rwa [← SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.regular_variation_smul

variable [BorelSpace α] [R1Space α]

/-- Total variation of a sum of regular signed Borel measures on an `R₁` Borel space is regular. -/
theorem regular_totalVariation_add {μ ν : RadonSignedMeasure α}
    (hμ : μ.toSignedMeasure.totalVariation.Regular)
    (hν : ν.toSignedMeasure.totalVariation.Regular) :
    (μ + ν).toSignedMeasure.totalVariation.Regular := by
  rw [toSignedMeasure_add, SignedMeasure.totalVariation_eq_variation]
  have : μ.toSignedMeasure.variation.Regular := by
    rwa [← SignedMeasure.totalVariation_eq_variation]
  have : ν.toSignedMeasure.variation.Regular := by
    rwa [← SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.regular_variation_add

variable (α) in
/-- The `ℝ`-submodule of `RadonSignedMeasure α` consisting of signed Borel measures whose total
variation measure is regular. -/
@[expose]
def regularSubmodule : Submodule ℝ (RadonSignedMeasure α) where
  carrier := {μ | μ.toSignedMeasure.totalVariation.Regular}
  add_mem' hμ hν := regular_totalVariation_add hμ hν
  zero_mem' := regular_totalVariation_zero
  smul_mem' c _ hμ := regular_totalVariation_smul c hμ

/-- Membership characterization for `regularSubmodule α`. -/
@[simp, grind =]
theorem mem_regularSubmodule {μ : RadonSignedMeasure α} :
    μ ∈ regularSubmodule α ↔ μ.toSignedMeasure.totalVariation.Regular :=
  Iff.rfl

/-- If `μ ∈ regularSubmodule α`, its positive Jordan part is a regular Borel measure. -/
theorem regular_posPart_of_mem_regularSubmodule {μ : RadonSignedMeasure α}
    (hμ : μ ∈ regularSubmodule α) :
    μ.toSignedMeasure.toJordanDecomposition.posPart.Regular := by
  have : μ.toSignedMeasure.totalVariation.Regular := hμ
  have hle : μ.toSignedMeasure.toJordanDecomposition.posPart ≤
      μ.toSignedMeasure.totalVariation := by
    rw [SignedMeasure.totalVariation]
    exact Measure.le_add_right le_rfl
  exact (Measure.absolutelyContinuous_of_le hle).regular

/-- If `μ ∈ regularSubmodule α`, its negative Jordan part is a regular Borel measure. -/
theorem regular_negPart_of_mem_regularSubmodule {μ : RadonSignedMeasure α}
    (hμ : μ ∈ regularSubmodule α) :
    μ.toSignedMeasure.toJordanDecomposition.negPart.Regular := by
  have : μ.toSignedMeasure.totalVariation.Regular := hμ
  have hle : μ.toSignedMeasure.toJordanDecomposition.negPart ≤
      μ.toSignedMeasure.totalVariation := by
    rw [SignedMeasure.totalVariation]
    exact Measure.le_add_left le_rfl
  exact (Measure.absolutelyContinuous_of_le hle).regular

/-- Coercing a finite measure `ρ` into `RadonSignedMeasure α` lands in `regularSubmodule α` if and
only if `ρ` is regular. -/
theorem ofMeasure_mem_regularSubmodule_iff (ρ : Measure α) [IsFiniteMeasure ρ] :
    ofMeasure ρ ∈ regularSubmodule α ↔ ρ.Regular := by
  rw [mem_regularSubmodule, totalVariation_ofMeasure]

/-- Every finite regular Borel measure embeds into `regularSubmodule α`. -/
theorem ofMeasure_mem_regularSubmodule (ρ : Measure α) [IsFiniteMeasure ρ] [hρ : ρ.Regular] :
    ofMeasure ρ ∈ regularSubmodule α :=
  (ofMeasure_mem_regularSubmodule_iff ρ).mpr hρ

/-- Every Dirac point mass belongs to `regularSubmodule α`. -/
theorem dirac_mem_regularSubmodule (x : α) : dirac x ∈ regularSubmodule α := by
  rw [dirac_def]
  exact ofMeasure_mem_regularSubmodule (Measure.dirac x)

/-- `regularSubmodule α` is closed under the Jordan positive part `μ ↦ μ.posPart`. -/
theorem posPart_mem_regularSubmodule {μ : RadonSignedMeasure α} (hμ : μ ∈ regularSubmodule α) :
    μ.posPart ∈ regularSubmodule α := by
  have := regular_posPart_of_mem_regularSubmodule hμ
  rw [posPart_def]
  exact ofMeasure_mem_regularSubmodule _

/-- `regularSubmodule α` is closed under the Jordan negative part `μ ↦ μ.negPart`. -/
theorem negPart_mem_regularSubmodule {μ : RadonSignedMeasure α} (hμ : μ ∈ regularSubmodule α) :
    μ.negPart ∈ regularSubmodule α := by
  have := regular_negPart_of_mem_regularSubmodule hμ
  rw [negPart_def]
  exact ofMeasure_mem_regularSubmodule _

/-- A signed Borel measure belongs to `regularSubmodule α` if and only if both of its Jordan parts
are regular Borel measures. -/
theorem mem_regularSubmodule_iff_posPart_and_negPart {μ : RadonSignedMeasure α} :
    μ ∈ regularSubmodule α ↔
      μ.toSignedMeasure.toJordanDecomposition.posPart.Regular ∧
        μ.toSignedMeasure.toJordanDecomposition.negPart.Regular := by
  refine ⟨fun hμ ↦ ⟨regular_posPart_of_mem_regularSubmodule hμ,
    regular_negPart_of_mem_regularSubmodule hμ⟩, ?_⟩
  rintro ⟨hp, hn⟩
  rw [← posPart_sub_negPart μ, posPart_def, negPart_def]
  exact (regularSubmodule α).sub_mem (ofMeasure_mem_regularSubmodule _)
    (ofMeasure_mem_regularSubmodule _)

/-- `regularSubmodule α` is closed under binary lattice joins `⊔`. -/
theorem sup_mem_regularSubmodule {μ ν : RadonSignedMeasure α}
    (hμ : μ ∈ regularSubmodule α) (hν : ν ∈ regularSubmodule α) :
    μ ⊔ ν ∈ regularSubmodule α := by
  change ν + (μ - ν).posPart ∈ regularSubmodule α
  exact (regularSubmodule α).add_mem hν
    (posPart_mem_regularSubmodule ((regularSubmodule α).sub_mem hμ hν))

/-- `regularSubmodule α` is closed under binary lattice meets `⊓`. -/
theorem inf_mem_regularSubmodule {μ ν : RadonSignedMeasure α}
    (hμ : μ ∈ regularSubmodule α) (hν : ν ∈ regularSubmodule α) :
    μ ⊓ ν ∈ regularSubmodule α := by
  change μ - (μ - ν).posPart ∈ regularSubmodule α
  exact (regularSubmodule α).sub_mem hμ
    (posPart_mem_regularSubmodule ((regularSubmodule α).sub_mem hμ hν))

namespace regularSubmodule

/-- Total variation of `μ : regularSubmodule α` is regular. -/
instance instRegularTotalVariation (μ : regularSubmodule α) :
    (μ : RadonSignedMeasure α).toSignedMeasure.totalVariation.Regular :=
  μ.property

/-- Positive Jordan part of `μ : regularSubmodule α` is regular. -/
instance instRegularPosPart (μ : regularSubmodule α) :
    (μ : RadonSignedMeasure α).toSignedMeasure.toJordanDecomposition.posPart.Regular :=
  regular_posPart_of_mem_regularSubmodule μ.property

/-- Negative Jordan part of `μ : regularSubmodule α` is regular. -/
instance instRegularNegPart (μ : regularSubmodule α) :
    (μ : RadonSignedMeasure α).toSignedMeasure.toJordanDecomposition.negPart.Regular :=
  regular_negPart_of_mem_regularSubmodule μ.property

/-- Nonnegative scalar monotonicity on `regularSubmodule α`. -/
instance instPosSMulMono : PosSMulMono ℝ (regularSubmodule α) :=
  PosSMulMono.lift Subtype.val .rfl (fun _ _ ↦ rfl)

/-- Vector-sublattice structure on `regularSubmodule α` inherited from `RadonSignedMeasure α`. -/
instance instLattice : Lattice (regularSubmodule α) :=
  Subtype.lattice (fun _ _ ↦ sup_mem_regularSubmodule) (fun _ _ ↦ inf_mem_regularSubmodule)

/-- Coercion from `regularSubmodule α` to `RadonSignedMeasure α` preserves lattice modulus. -/
@[simp, norm_cast]
theorem coe_abs (μ : regularSubmodule α) :
    ((|μ| : regularSubmodule α) : RadonSignedMeasure α) = |(μ : RadonSignedMeasure α)| :=
  rfl

/-- The total-variation norm on `regularSubmodule α` is solid. -/
instance instHasSolidNorm : HasSolidNorm (regularSubmodule α) where
  solid _ _ h := HasSolidNorm.solid (α := RadonSignedMeasure α) h

/-- The total-variation norm on `regularSubmodule α` is an abstract `L`-norm (`AL`-norm). -/
instance instHasALNorm : HasALNorm (regularSubmodule α) where
  norm_add_eq_add _ _ hμ hν := HasALNorm.norm_add_eq_add (E := RadonSignedMeasure α) hμ hν

/-- `regularSubmodule α` is complete under the total-variation norm on every Borel `R₁` space. -/
instance instCompleteSpace : CompleteSpace (regularSubmodule α) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  let v : ℕ → RadonSignedMeasure α := fun n ↦ u n
  have hv : Summable fun n ↦ ‖v n‖ := hu
  let p : ℕ → Measure α := fun n ↦ (v n).toSignedMeasure.toJordanDecomposition.posPart
  let q : ℕ → Measure α := fun n ↦ (v n).toSignedMeasure.toJordanDecomposition.negPart
  have : IsFiniteMeasure (Measure.sum p) :=
    sum_measure_isFiniteMeasure (summable_posPart_univ_of_summable_norm hv) (fun _ ↦ inferInstance)
  have : IsFiniteMeasure (Measure.sum q) :=
    sum_measure_isFiniteMeasure (summable_negPart_univ_of_summable_norm hv) (fun _ ↦ inferInstance)
  have : ∀ n, (p n).InnerRegular := fun n ↦ inferInstance
  have : ∀ n, (q n).InnerRegular := fun n ↦ inferInstance
  have : (Measure.sum p).Regular := inferInstance
  have : (Measure.sum q).Regular := inferInstance
  let L : regularSubmodule α :=
    ⟨ofMeasure (Measure.sum p) - ofMeasure (Measure.sum q),
      (regularSubmodule α).sub_mem (ofMeasure_mem_regularSubmodule _)
        (ofMeasure_mem_regularSubmodule _)⟩
  refine ⟨L, tendsto_subtype_rng.mpr ?_⟩
  simpa only [Submodule.coe_sum] using tendsto_sum_of_summable_norm hv

end regularSubmodule

/-- `regularSubmodule α` is a norm-closed subspace of `RadonSignedMeasure α`. -/
theorem isClosed_regularSubmodule :
    IsClosed (regularSubmodule α : Set (RadonSignedMeasure α)) := by
  have hc : CompleteSpace (regularSubmodule α : Set (RadonSignedMeasure α)) :=
    inferInstanceAs (CompleteSpace (regularSubmodule α))
  exact (completeSpace_coe_iff_isComplete.mp hc).isClosed

/-- On any `σ`-compact pseudometrizable Borel space, every finite signed Borel measure has regular
total variation, so `regularSubmodule β = ⊤`. -/
theorem regularSubmodule_eq_top {β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SigmaCompactSpace β]
    [MeasurableSpace β] [BorelSpace β] :
    regularSubmodule β = ⊤ :=
  Submodule.eq_top_iff'.mpr fun _ ↦ mem_regularSubmodule.mpr inferInstance

end RegularSubmodule
end RadonSignedMeasure

/-- The real `AL`-Banach lattice of finite signed Borel measures of regular total variation on a
Borel `R₁` space `α`, defined as `RadonSignedMeasure.regularSubmodule α`. -/
abbrev RegularRadonSignedMeasure (α : Type*) [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [R1Space α] : Type _ :=
  RadonSignedMeasure.regularSubmodule α

namespace RegularRadonSignedMeasure

section Basic

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [R1Space α]

/-- Coerce a finite regular Borel measure into `RegularRadonSignedMeasure α`. -/
@[expose]
def ofMeasure (ρ : Measure α) [IsFiniteMeasure ρ] [ρ.Regular] : RegularRadonSignedMeasure α :=
  ⟨RadonSignedMeasure.ofMeasure ρ, RadonSignedMeasure.ofMeasure_mem_regularSubmodule ρ⟩

/-- Definitional unfolding of `RegularRadonSignedMeasure.ofMeasure`. -/
theorem ofMeasure_def (ρ : Measure α) [IsFiniteMeasure ρ] [ρ.Regular] :
    ofMeasure ρ =
      ⟨RadonSignedMeasure.ofMeasure ρ, RadonSignedMeasure.ofMeasure_mem_regularSubmodule ρ⟩ := by
  rw [ofMeasure]

/-- Coercion of `RegularRadonSignedMeasure.ofMeasure ρ` to `RadonSignedMeasure α`. -/
@[simp]
theorem coe_ofMeasure (ρ : Measure α) [IsFiniteMeasure ρ] [ρ.Regular] :
    (ofMeasure ρ : RadonSignedMeasure α) = RadonSignedMeasure.ofMeasure ρ := by
  rw [ofMeasure_def]

/-- Total-variation norm of a regular nonnegative measure `ρ` in `RegularRadonSignedMeasure α`. -/
@[grind =]
theorem norm_ofMeasure (ρ : Measure α) [IsFiniteMeasure ρ] [ρ.Regular] :
    ‖ofMeasure ρ‖ = ρ.real Set.univ := by
  rw [← Submodule.norm_coe, coe_ofMeasure, RadonSignedMeasure.norm_ofMeasure]

/-- Every finite regular nonnegative Borel measure embeds as a nonnegative element of
`RegularRadonSignedMeasure α`. -/
theorem ofMeasure_nonneg (ρ : Measure α) [IsFiniteMeasure ρ] [ρ.Regular] :
    0 ≤ ofMeasure ρ :=
  RadonSignedMeasure.ofMeasure_nonneg ρ

/-- Dirac point mass at `x` as an element of `RegularRadonSignedMeasure α`. -/
@[expose]
def dirac (x : α) : RegularRadonSignedMeasure α :=
  ⟨RadonSignedMeasure.dirac x, RadonSignedMeasure.dirac_mem_regularSubmodule x⟩

/-- Definitional unfolding of `RegularRadonSignedMeasure.dirac`. -/
theorem dirac_def (x : α) :
    dirac x = ⟨RadonSignedMeasure.dirac x, RadonSignedMeasure.dirac_mem_regularSubmodule x⟩ := by
  rw [dirac]

/-- Coercion of `RegularRadonSignedMeasure.dirac x` to `RadonSignedMeasure α`. -/
@[simp]
theorem coe_dirac (x : α) :
    (dirac x : RadonSignedMeasure α) = RadonSignedMeasure.dirac x := by
  rw [dirac_def]

/-- Total-variation norm of a regular Dirac point mass in `RegularRadonSignedMeasure α`. -/
@[grind =]
theorem norm_dirac (x : α) : ‖dirac x‖ = 1 := by
  rw [← Submodule.norm_coe, coe_dirac, RadonSignedMeasure.norm_dirac]

/-- Every Dirac point mass in `RegularRadonSignedMeasure α` is nonnegative. -/
theorem dirac_nonneg (x : α) : 0 ≤ dirac x :=
  RadonSignedMeasure.dirac_nonneg x

end Basic
end RegularRadonSignedMeasure

/-! ### 2. Compact Hausdorff signed Riesz–Markov–Kakutani representation -/

section DualPosDecomposition

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

private theorem exists_regular_integral_sub_eq (φ : StrongDual ℝ C(K, ℝ)) :
    ∃ μ₁ μ₂ : Measure K, IsFiniteMeasure μ₁ ∧ μ₁.Regular ∧ IsFiniteMeasure μ₂ ∧ μ₂.Regular ∧
      ∀ f : C(K, ℝ), φ f = ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ := by
  let Λ : C_c(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ φ f.toContinuousMap
      map_add' := fun f g ↦ map_add φ f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f ↦ map_smul φ c f.toContinuousMap }
  have hΛ : ∀ f : C_c(K, ℝ), BddAbove (Λ '' Icc 0 f) := fun f ↦ by
    refine ⟨‖φ‖ * ‖f.toContinuousMap‖, ?_⟩
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    have hgnorm : ‖g.toContinuousMap‖ ≤ ‖f.toContinuousMap‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g.toContinuousMap x from hg0 x)]
      exact (hgf x).trans ((le_abs_self _).trans
        (ContinuousMap.norm_coe_le_norm f.toContinuousMap x))
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      ((φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hgnorm (norm_nonneg φ))))
  obtain ⟨μ₁, μ₂, hreg₁, hreg₂, hrepr⟩ :=
    (TauCeti.RealRMK.forall_bddAbove_image_Icc_iff_exists_regular Λ).mp hΛ
  exact ⟨μ₁, μ₂, ⟨isCompact_univ.measure_lt_top⟩, hreg₁, ⟨isCompact_univ.measure_lt_top⟩, hreg₂,
    fun f ↦ hrepr (CompactlySupportedContinuousMap.continuousMapEquiv f)⟩

end DualPosDecomposition

section CompactHausdorffRieszMarkov

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

/-- Canonical linear isometry sending a regular signed Borel measure
`μ : RegularRadonSignedMeasure K` on a compact Hausdorff space `K` to the continuous dual
functional `f ↦ ∫ f dμ⁺ - ∫ f dμ⁻` on `C(K, ℝ)`. -/
@[expose]
def RegularRadonSignedMeasure.toContinuousMapDual :
    RegularRadonSignedMeasure K →ₗᵢ[ℝ] StrongDual ℝ C(K, ℝ) :=
  let emb : C(K, ℝ) ≃ₗᵢ[ℝ] C₀(K, ℝ) :=
    { toFun := fun f ↦ ⟨f, (HasCompactSupport.of_compactSpace f).is_zero_at_infty⟩
      invFun := fun f ↦ f.toContinuousMap
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun f ↦ by rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; rfl }
  { toLinearMap :=
      { toFun := fun μ ↦
          (μ : RadonSignedMeasure K).toSignedMeasure.toC0DualCLM.comp
            (emb : C(K, ℝ) →L[ℝ] C₀(K, ℝ))
        map_add' := fun μ ν ↦ by ext f; simp [map_add]
        map_smul' := fun c μ ↦ by ext f; simp [map_smul] }
    norm_map' := fun μ ↦ by
      change ‖(μ : RadonSignedMeasure K).toSignedMeasure.toC0DualCLM.comp
        (emb : C(K, ℝ) →L[ℝ] C₀(K, ℝ))‖ = (μ : RadonSignedMeasure K).toSignedMeasure.radonNorm
      rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
      exact (μ : RadonSignedMeasure K).toSignedMeasure.norm_toC0DualCLM }

/-- Evaluation formula for `RegularRadonSignedMeasure.toContinuousMapDual` via Jordan parts. -/
@[grind =]
theorem RegularRadonSignedMeasure.toContinuousMapDual_apply (μ : RegularRadonSignedMeasure K)
    (f : C(K, ℝ)) :
    μ.toContinuousMapDual f =
      ∫ x, f x ∂(μ : RadonSignedMeasure K).toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, f x ∂(μ : RadonSignedMeasure K).toSignedMeasure.toJordanDecomposition.negPart := by
  rw [toContinuousMapDual]; rfl

/-- Evaluation of `toContinuousMapDual` on an embedded finite regular Borel measure. -/
@[simp]
theorem RegularRadonSignedMeasure.toContinuousMapDual_ofMeasure (ρ : Measure K)
    [IsFiniteMeasure ρ] [ρ.Regular] (f : C(K, ℝ)) :
    (RegularRadonSignedMeasure.ofMeasure ρ).toContinuousMapDual f = ∫ x, f x ∂ρ := by
  have hjd : ρ.toSignedMeasure.toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [toContinuousMapDual_apply, coe_ofMeasure, RadonSignedMeasure.ofMeasure_def,
    RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hjd]
  simp

/-- Evaluation of `toContinuousMapDual` on a Dirac point mass. -/
@[simp]
theorem RegularRadonSignedMeasure.toContinuousMapDual_dirac (x : K) (f : C(K, ℝ)) :
    (RegularRadonSignedMeasure.dirac x).toContinuousMapDual f = f x := by
  have : (Measure.dirac x).Regular := inferInstance
  have heq : RegularRadonSignedMeasure.dirac x =
      RegularRadonSignedMeasure.ofMeasure (Measure.dirac x) := by
    ext1; rw [coe_dirac, coe_ofMeasure, RadonSignedMeasure.dirac_def]
  rw [heq, toContinuousMapDual_ofMeasure, integral_dirac]

/-- On any compact Hausdorff space `K`, every continuous linear functional on `C(K, ℝ)` is
represented by a regular signed Borel measure `μ : RegularRadonSignedMeasure K`. -/
theorem RegularRadonSignedMeasure.toContinuousMapDual_surjective :
    Function.Surjective (RegularRadonSignedMeasure.toContinuousMapDual (K := K)) := by
  intro φ
  obtain ⟨μ₁, μ₂, hfin₁, hreg₁, hfin₂, hreg₂, hφ⟩ := exists_regular_integral_sub_eq φ
  refine ⟨RegularRadonSignedMeasure.ofMeasure μ₁ - RegularRadonSignedMeasure.ofMeasure μ₂, ?_⟩
  ext f
  rw [← LinearIsometry.coe_toLinearMap, map_sub, LinearIsometry.coe_toLinearMap, _root_.sub_apply,
    RegularRadonSignedMeasure.toContinuousMapDual_ofMeasure,
    RegularRadonSignedMeasure.toContinuousMapDual_ofMeasure, ← hφ f]

/-- **General Compact Hausdorff Signed Riesz–Markov–Kakutani Representation Theorem**: on any
compact Hausdorff space `K` with its Borel `σ`-algebra, the strong dual `StrongDual ℝ C(K, ℝ)` is
linearly isometric to `RegularRadonSignedMeasure K`. -/
@[expose]
def compactSignedRieszMarkovEquiv : StrongDual ℝ C(K, ℝ) ≃ₗᵢ[ℝ] RegularRadonSignedMeasure K :=
  (LinearIsometryEquiv.ofSurjective
    (RegularRadonSignedMeasure.toContinuousMapDual (K := K))
    RegularRadonSignedMeasure.toContinuousMapDual_surjective).symm

/-- The inverse of `compactSignedRieszMarkovEquiv` equals
`RegularRadonSignedMeasure.toContinuousMapDual`. -/
theorem compactSignedRieszMarkovEquiv_symm_apply (μ : RegularRadonSignedMeasure K) :
    compactSignedRieszMarkovEquiv.symm μ = μ.toContinuousMapDual := by
  rw [compactSignedRieszMarkovEquiv]; rfl

/-- Pointwise evaluation formula for `compactSignedRieszMarkovEquiv.symm` via Jordan parts. -/
theorem compactSignedRieszMarkovEquiv_symm_apply_apply (μ : RegularRadonSignedMeasure K)
    (f : C(K, ℝ)) :
    compactSignedRieszMarkovEquiv.symm μ f =
      ∫ x, f x ∂(μ : RadonSignedMeasure K).toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, f x ∂(μ : RadonSignedMeasure K).toSignedMeasure.toJordanDecomposition.negPart := by
  rw [compactSignedRieszMarkovEquiv_symm_apply, RegularRadonSignedMeasure.toContinuousMapDual_apply]

/-- Integral representation formula for `compactSignedRieszMarkovEquiv φ` on a compact Hausdorff
space `K`. -/
theorem compactSignedRieszMarkovEquiv_apply_integral (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) :
    φ f =
      ∫ x, f x ∂((compactSignedRieszMarkovEquiv φ : RadonSignedMeasure K).toSignedMeasure
          |>.toJordanDecomposition.posPart) -
        ∫ x, f x ∂((compactSignedRieszMarkovEquiv φ : RadonSignedMeasure K).toSignedMeasure
          |>.toJordanDecomposition.negPart) := by
  have h := congrArg (fun L : StrongDual ℝ C(K, ℝ) ↦ L f)
    (compactSignedRieszMarkovEquiv.symm_apply_apply φ)
  rw [compactSignedRieszMarkovEquiv_symm_apply_apply] at h
  exact h.symm

/-- Evaluation of `compactSignedRieszMarkovEquiv.symm` on an embedded finite regular Borel
measure. -/
@[simp]
theorem compactSignedRieszMarkovEquiv_symm_ofMeasure (ρ : Measure K) [IsFiniteMeasure ρ]
    [ρ.Regular] (f : C(K, ℝ)) :
    compactSignedRieszMarkovEquiv.symm (RegularRadonSignedMeasure.ofMeasure ρ) f =
      ∫ x, f x ∂ρ := by
  rw [compactSignedRieszMarkovEquiv_symm_apply,
    RegularRadonSignedMeasure.toContinuousMapDual_ofMeasure]

/-- Evaluation of `compactSignedRieszMarkovEquiv.symm` on a Dirac point mass. -/
@[simp]
theorem compactSignedRieszMarkovEquiv_symm_dirac (x : K) (f : C(K, ℝ)) :
    compactSignedRieszMarkovEquiv.symm (RegularRadonSignedMeasure.dirac x) f = f x := by
  rw [compactSignedRieszMarkovEquiv_symm_apply,
    RegularRadonSignedMeasure.toContinuousMapDual_dirac]

/-- Bipositivity of `compactSignedRieszMarkovEquiv`: on a compact Hausdorff space `K`, a continuous
functional `φ ∈ C(K, ℝ)*` corresponds to a nonnegative regular signed Borel measure if and only if
`φ` is nonnegative on nonnegative continuous functions. -/
theorem compactSignedRieszMarkovEquiv_nonneg_iff (φ : StrongDual ℝ C(K, ℝ)) :
    0 ≤ compactSignedRieszMarkovEquiv φ ↔ ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ φ f := by
  refine ⟨fun hμ f hf ↦ ?_, fun hφ ↦ ?_⟩
  · rw [compactSignedRieszMarkovEquiv_apply_integral φ f,
      RadonSignedMeasure.negPart_eq_zero_of_nonneg hμ, integral_zero_measure, sub_zero]
    exact integral_nonneg fun x ↦ hf x
  · obtain ⟨ρ, hreg, hρ⟩ := LinearMap.exists_regular_integral_eq φ.toLinearMap hφ
    have : IsFiniteMeasure ρ := ⟨isCompact_univ.measure_lt_top⟩
    have heq : compactSignedRieszMarkovEquiv.symm (RegularRadonSignedMeasure.ofMeasure ρ) = φ := by
      ext f; rw [compactSignedRieszMarkovEquiv_symm_ofMeasure, hρ f]; rfl
    have hμ : compactSignedRieszMarkovEquiv φ = RegularRadonSignedMeasure.ofMeasure ρ := by
      rw [← heq, (compactSignedRieszMarkovEquiv (K := K)).apply_symm_apply]
    rw [hμ]
    exact RegularRadonSignedMeasure.ofMeasure_nonneg ρ

/-- A regular signed Borel measure `μ : RegularRadonSignedMeasure K` on a compact Hausdorff space
`K` is nonnegative if and only if its dual functional is nonnegative on nonnegative continuous
functions. -/
theorem compactSignedRieszMarkovEquiv_symm_nonneg_iff (μ : RegularRadonSignedMeasure K) :
    0 ≤ μ ↔ ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ compactSignedRieszMarkovEquiv.symm μ f := by
  have h := compactSignedRieszMarkovEquiv_nonneg_iff (compactSignedRieszMarkovEquiv.symm μ)
  rwa [(compactSignedRieszMarkovEquiv (K := K)).apply_symm_apply] at h

end CompactHausdorffRieszMarkov

section CompactMetricCompatibility

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- On any compact metric space `K`, the general compact Hausdorff Riesz–Markov–Kakutani
equivalence `compactSignedRieszMarkovEquiv` agrees with `signedRieszMarkovEquiv`. -/
theorem coe_compactSignedRieszMarkovEquiv_eq_signedRieszMarkovEquiv (φ : StrongDual ℝ C(K, ℝ)) :
    (compactSignedRieszMarkovEquiv φ : RadonSignedMeasure K) = signedRieszMarkovEquiv φ := by
  refine (signedRieszMarkovEquiv (K := K)).symm.injective ?_
  ext f
  rw [(signedRieszMarkovEquiv (K := K)).symm_apply_apply, signedRieszMarkovEquiv_symm_apply_apply,
    ← compactSignedRieszMarkovEquiv_apply_integral]

end CompactMetricCompatibility

end MeasureTheory
