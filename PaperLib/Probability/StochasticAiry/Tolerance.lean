module

public import PaperLib.Probability.PointProcess.NumberRigidity
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ghosh–Peres Regular Conditional Tolerance of Random Counting Measures

Regular conditional spatial tolerance for random counting measures on `ℝ` following Ghosh–Peres,
together with canonical Borel-measurable interior configuration quantiles, uniformly symmetrized
tuple laws, almost-everywhere invariance, a positive continuous-law witness, and the deterministic
half-lattice separation showing that bounded-above number rigidity does not imply spatial
tolerance.

## Main declarations

- `ProbabilityTheory.countEvent`, `ProbabilityTheory.normalizedInteriorMeasure`,
  `ProbabilityTheory.orderedInteriorConfig`, `ProbabilityTheory.symmetrizedTupleMeasure`,
  `ProbabilityTheory.interiorSymmetrizedMeasure`.
- `ProbabilityTheory.measurable_orderedInteriorConfig`,
  `ProbabilityTheory.orderedInteriorConfig_of_sum_dirac`,
  `ProbabilityTheory.measurable_interiorSymmetrizedMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_symmetrizedTupleMeasure`.
- `ProbabilityTheory.IsTolerantAt`, `ProbabilityTheory.IsTolerant`,
  `ProbabilityTheory.IsTolerantAbove`, `ProbabilityTheory.IsTolerantAt.congr_ae`,
  `ProbabilityTheory.IsTolerantAt.congr_ae_iff`, `ProbabilityTheory.IsTolerant.congr_ae`,
  `ProbabilityTheory.IsTolerant.congr_ae_iff`, `ProbabilityTheory.IsTolerantAbove.congr_ae`,
  `ProbabilityTheory.IsTolerantAbove.congr_ae_iff`,
  `ProbabilityTheory.IsTolerantAbove.isTolerant`.
- `ProbabilityTheory.isTolerantAt_dirac_uniform`,
  `ProbabilityTheory.isNumberRigidAbove_halfLattice`,
  `ProbabilityTheory.not_isTolerantAt_halfLattice_Ioo`,
  `ProbabilityTheory.not_isTolerant_halfLattice`,
  `ProbabilityTheory.not_isTolerantAbove_halfLattice`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Canonical ordered and uniformly symmetrized interior configurations -/

section InteriorConfigurations

/-- Event `{ω | M ω B = N}` on which a random measure `M` assigns exact integer mass `N` to `B`. -/
def countEvent {Ω : Type*} (M : Ω → Measure ℝ) (B : Set ℝ) (N : ℕ) : Set Ω :=
  {ω | M ω B = (N : ℝ≥0∞)}

theorem countEvent_def {Ω : Type*} (M : Ω → Measure ℝ) (B : Set ℝ) (N : ℕ) :
    countEvent M B N = {ω | M ω B = (N : ℝ≥0∞)} := by
  rfl

@[simp]
theorem mem_countEvent {Ω : Type*} {M : Ω → Measure ℝ} {B : Set ℝ} {N : ℕ} {ω : Ω} :
    ω ∈ countEvent M B N ↔ M ω B = (N : ℝ≥0∞) :=
  Iff.rfl

/-- Normalized probability law of `μ.restrict B` when `μ B = N` with `N ≠ 0`, with fallback
`Measure.dirac 0` outside `{μ | μ B = N ∧ N ≠ 0}`. -/
def normalizedInteriorMeasure (B : Set ℝ) (N : ℕ) (μ : Measure ℝ) : Measure ℝ :=
  if μ B = (N : ℝ≥0∞) ∧ N ≠ 0 then (N : ℝ≥0∞)⁻¹ • μ.restrict B else Measure.dirac 0

theorem normalizedInteriorMeasure_def (B : Set ℝ) (N : ℕ) (μ : Measure ℝ) :
    normalizedInteriorMeasure B N μ =
      if μ B = (N : ℝ≥0∞) ∧ N ≠ 0 then (N : ℝ≥0∞)⁻¹ • μ.restrict B else Measure.dirac 0 := by
  rfl

instance isProbabilityMeasure_normalizedInteriorMeasure (B : Set ℝ) (N : ℕ) (μ : Measure ℝ) :
    IsProbabilityMeasure (normalizedInteriorMeasure B N μ) := by
  rw [normalizedInteriorMeasure_def]
  split_ifs with h
  · refine ⟨?_⟩
    simp only [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, h.1]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h.2) (ENNReal.natCast_ne_top N)
  · infer_instance

theorem measurable_normalizedInteriorMeasure {B : Set ℝ} (hB : MeasurableSet B) (N : ℕ) :
    Measurable (normalizedInteriorMeasure B N) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hE : MeasurableSet {μ : Measure ℝ | μ B = (N : ℝ≥0∞) ∧ N ≠ 0} :=
    (measurableSet_eq_fun (Measure.measurable_coe hB) measurable_const).inter
      (MeasurableSet.const (N ≠ 0))
  have h_eq : (fun μ : Measure ℝ ↦ normalizedInteriorMeasure B N μ s) =
      fun μ ↦ if μ B = (N : ℝ≥0∞) ∧ N ≠ 0 then (N : ℝ≥0∞)⁻¹ * μ (s ∩ B)
        else Measure.dirac 0 s := by
    ext μ
    by_cases h : μ B = (N : ℝ≥0∞) ∧ N ≠ 0
    · simp [normalizedInteriorMeasure_def, h, Measure.restrict_apply hs]
    · simp [normalizedInteriorMeasure_def, h]
  rw [h_eq]
  exact Measurable.ite hE (measurable_const.mul (Measure.measurable_coe (hs.inter hB)))
    measurable_const

/-- Canonical nondecreasing `N`-tuple of interior atom locations of `μ.restrict B` extracted at the
midpoint quantile levels `(2j + 1) / (2N)` (`j : Fin N`). -/
def orderedInteriorConfig (B : Set ℝ) (N : ℕ) (μ : Measure ℝ) : Fin N → ℝ :=
  fun j ↦ (normalizedInteriorMeasure B N μ).quantile ((2 * (j.val : ℝ) + 1) / (2 * (N : ℝ)))

theorem orderedInteriorConfig_def (B : Set ℝ) (N : ℕ) (μ : Measure ℝ) :
    orderedInteriorConfig B N μ =
      fun j ↦ (normalizedInteriorMeasure B N μ).quantile
        ((2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))) := by
  rfl

private lemma midpoint_quantile_mem_Ioo {N : ℕ} (j : Fin N) :
    (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ)) ∈ Ioo (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hj : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  exact ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem monotone_orderedInteriorConfig (B : Set ℝ) (N : ℕ) (μ : Measure ℝ) :
    Monotone (orderedInteriorConfig B N μ) := by
  intro i j hij
  have hi := midpoint_quantile_mem_Ioo i
  have hj := midpoint_quantile_mem_Ioo j
  have hN : (0 : ℝ) < 2 * (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
    positivity
  have hij_real : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
  refine Measure.monotoneOn_quantile (normalizedInteriorMeasure B N μ) hi hj ?_
  exact div_le_div_of_nonneg_right (by linarith) hN.le

theorem measurable_orderedInteriorConfig {B : Set ℝ} (hB : MeasurableSet B) (N : ℕ) :
    Measurable (orderedInteriorConfig B N) := by
  rw [measurable_pi_iff]
  intro j
  let p : Ioo (0 : ℝ) 1 := ⟨(2 * (j.val : ℝ) + 1) / (2 * (N : ℝ)), midpoint_quantile_mem_Ioo j⟩
  exact (Measure.measurable_quantile_cdf_family (normalizedInteriorMeasure B N)
    (measurable_normalizedInteriorMeasure hB N)
    (isProbabilityMeasure_normalizedInteriorMeasure B N)).comp
    (measurable_id.prodMk measurable_const : Measurable fun μ : Measure ℝ ↦ (μ, p))

/-- On any measure whose restriction to `B` equals `∑ i : Fin N, Measure.dirac (x i)` for a
nondecreasing tuple `x : Fin N → ℝ` in `B`, `orderedInteriorConfig B N μ` recovers `x`
identically. -/
theorem orderedInteriorConfig_of_sum_dirac {B : Set ℝ} {N : ℕ} {μ : Measure ℝ}
    {x : Fin N → ℝ} (hmono : Monotone x) (hxB : ∀ i, x i ∈ B)
    (hsum : μ.restrict B = ∑ i : Fin N, Measure.dirac (x i)) :
    orderedInteriorConfig B N μ = x := by
  have _ := hxB
  ext j
  have hN_pos : 0 < N := Nat.zero_lt_of_lt j.isLt
  have hmass : μ B = (N : ℝ≥0∞) := by
    have h1 : μ.restrict B univ = (∑ i : Fin N, Measure.dirac (x i)) univ :=
      congrArg (fun ν : Measure ℝ ↦ ν univ) hsum
    simpa [Measure.restrict_apply_univ, sum_apply] using h1
  have hnorm : normalizedInteriorMeasure B N μ =
      (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i) := by
    simp [normalizedInteriorMeasure_def, hmass, hN_pos.ne', hsum]
  let ν := normalizedInteriorMeasure B N μ
  have hp := midpoint_quantile_mem_Ioo j
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hcdf (y : ℝ) : cdf ν y =
      ((Finset.univ.filter fun i : Fin N ↦ x i ≤ y).card : ℝ) / (N : ℝ) := by
    rw [cdf_eq_real]
    rw [show ν = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i) from hnorm]
    have hsum_Iic : (∑ i : Fin N, Measure.dirac (x i)) (Iic y) =
        ((Finset.univ.filter fun i : Fin N ↦ x i ≤ y).card : ℝ≥0∞) := by
      rw [sum_apply, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Measure.dirac_apply' (x i) measurableSet_Iic]
      by_cases hiy : x i ≤ y <;> simp [hiy]
    have hval : ((N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i)) (Iic y) =
        (N : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun i : Fin N ↦ x i ≤ y).card : ℝ≥0∞) := by
      rw [smul_apply, smul_eq_mul, hsum_Iic]
    simp [Measure.real, hval, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  refine le_antisymm ?_ ?_
  · rw [orderedInteriorConfig_def]
    change ν.quantile ((2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))) ≤ x j
    rw [Measure.quantile_le_iff ν hp.1 hp.2, hcdf]
    have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun i : Fin N ↦ x i ≤ x j) :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmono (Finset.mem_Iic.mp hi)⟩
    have hcard : j.val + 1 ≤ (Finset.univ.filter fun i : Fin N ↦ x i ≤ x j).card := by
      simpa only [Fin.card_Iic] using Finset.card_le_card hsub
    have hcard_real : (j.val : ℝ) + 1 ≤
        ((Finset.univ.filter fun i : Fin N ↦ x i ≤ x j).card : ℝ) := by
      exact_mod_cast hcard
    rw [div_le_div_iff₀ (by positivity) hN_real]
    nlinarith
  · by_contra hlt
    push Not at hlt
    set q := orderedInteriorConfig B N μ j with hq_def
    have hle_cdf : (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ)) ≤ cdf ν q := by
      rw [hq_def, orderedInteriorConfig_def]
      exact Measure.le_cdf_quantile ν hp.2
    rw [hcdf] at hle_cdf
    have hsub : Finset.univ.filter (fun i : Fin N ↦ x i ≤ q) ⊆ Finset.Iio j := by
      intro i hi
      rw [Finset.mem_Iio]
      by_contra hge
      exact absurd ((hmono (not_lt.mp hge)).trans (Finset.mem_filter.mp hi).2) (not_le.mpr hlt)
    have hcard : (Finset.univ.filter fun i : Fin N ↦ x i ≤ q).card ≤ j.val := by
      simpa only [Fin.card_Iio] using Finset.card_le_card hsub
    have hcard_real : ((Finset.univ.filter fun i : Fin N ↦ x i ≤ q).card : ℝ) ≤ (j.val : ℝ) := by
      exact_mod_cast hcard
    rw [div_le_div_iff₀ (by positivity) hN_real] at hle_cdf
    nlinarith

/-- Uniformly symmetrized probability measure `(N!)⁻¹ • ∑ σ : Perm (Fin N), δ_{v ∘ σ}` on
`Fin N → ℝ` associated to a tuple `v : Fin N → ℝ`. -/
def symmetrizedTupleMeasure {N : ℕ} (v : Fin N → ℝ) : Measure (Fin N → ℝ) :=
  ((N.factorial : ℝ≥0∞))⁻¹ • ∑ σ : Equiv.Perm (Fin N), Measure.dirac (v ∘ σ)

theorem symmetrizedTupleMeasure_def {N : ℕ} (v : Fin N → ℝ) :
    symmetrizedTupleMeasure v =
      ((N.factorial : ℝ≥0∞))⁻¹ • ∑ σ : Equiv.Perm (Fin N), Measure.dirac (v ∘ σ) := by
  rfl

instance isProbabilityMeasure_symmetrizedTupleMeasure {N : ℕ} (v : Fin N → ℝ) :
    IsProbabilityMeasure (symmetrizedTupleMeasure v) := by
  refine ⟨?_⟩
  rw [symmetrizedTupleMeasure_def, smul_apply, sum_apply, smul_eq_mul]
  have hsum : (∑ σ : Equiv.Perm (Fin N), Measure.dirac (v ∘ σ) univ) = (N.factorial : ℝ≥0∞) := by
    simp [Fintype.card_perm]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
    (ENNReal.natCast_ne_top _)

@[simp]
theorem symmetrizedTupleMeasure_fin_one (v : Fin 1 → ℝ) :
    symmetrizedTupleMeasure v = Measure.dirac v := by
  ext s hs
  rw [symmetrizedTupleMeasure_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, sum_apply,
    Finset.univ_unique, Finset.sum_singleton]
  have hcomp : v ∘ (default : Equiv.Perm (Fin 1)) = v := by
    ext i
    fin_cases i
    simp
  rw [hcomp]

theorem symmetrizedTupleMeasure_comp_perm {N : ℕ} (v : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) :
    symmetrizedTupleMeasure (v ∘ τ) = symmetrizedTupleMeasure v := by
  rw [symmetrizedTupleMeasure_def, symmetrizedTupleMeasure_def]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  rfl

theorem measurable_symmetrizedTupleMeasure (N : ℕ) :
    Measurable (@symmetrizedTupleMeasure N) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h_eq : (fun v : Fin N → ℝ ↦ symmetrizedTupleMeasure v s) =
      fun v ↦ (N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N), Measure.dirac (v ∘ σ) s := by
    ext v
    simp [symmetrizedTupleMeasure_def, sum_apply]
  rw [h_eq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦ ?_)
  have hcomp : Measurable fun v : Fin N → ℝ ↦ v ∘ σ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
  exact (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hcomp)

/-- Canonical uniformly symmetrized `N`-point interior configuration measure on `Fin N → ℝ`
extracted from `μ.restrict B`. -/
def interiorSymmetrizedMeasure (B : Set ℝ) (N : ℕ) (μ : Measure ℝ) : Measure (Fin N → ℝ) :=
  symmetrizedTupleMeasure (orderedInteriorConfig B N μ)

theorem interiorSymmetrizedMeasure_def (B : Set ℝ) (N : ℕ) (μ : Measure ℝ) :
    interiorSymmetrizedMeasure B N μ =
      symmetrizedTupleMeasure (orderedInteriorConfig B N μ) := by
  rfl

instance isProbabilityMeasure_interiorSymmetrizedMeasure (B : Set ℝ) (N : ℕ) (μ : Measure ℝ) :
    IsProbabilityMeasure (interiorSymmetrizedMeasure B N μ) := by
  rw [interiorSymmetrizedMeasure_def]
  infer_instance

theorem measurable_interiorSymmetrizedMeasure {B : Set ℝ} (hB : MeasurableSet B) (N : ℕ) :
    Measurable (interiorSymmetrizedMeasure B N) :=
  (measurable_symmetrizedTupleMeasure N).comp (measurable_orderedInteriorConfig hB N)

end InteriorConfigurations

/-! ### Regular conditional Ghosh–Peres tolerance -/

section TolerancePredicates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Restricted `N`-dimensional Lebesgue measure on the Cartesian power `B^N ⊆ (Fin N → ℝ)`. -/
def boxLebesgue (B : Set ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  volume.restrict {v : Fin N → ℝ | ∀ i, v i ∈ B}

theorem boxLebesgue_def (B : Set ℝ) (N : ℕ) :
    boxLebesgue B N = volume.restrict {v : Fin N → ℝ | ∀ i, v i ∈ B} := by
  rfl

/-- **Ghosh–Peres regular conditional tolerance at `B`.** A random measure `M : Ω → Measure ℝ`
under `P` is tolerant at `B` if on `{ω | M ω B < ∞}`, `(M ω).restrict B` is almost surely
integer-valued, and for every integer `N ≥ 1` with `P {ω | M ω B = N} ≠ 0`, there exists a Markov
kernel `ν : Kernel (Measure ℝ) (Fin N → ℝ)` which is a regular conditional distribution of the
uniformly symmetrized `N`-point interior configuration `interiorSymmetrizedMeasure B N (M ω)` given
the exterior configuration `(M ω).restrict Bᶜ` on `countEvent M B N`, and whose fiber
`ν ((M ω).restrict Bᶜ)` is mutually absolutely continuous with `boxLebesgue B N` for `P`-almost
every `ω ∈ countEvent M B N`. -/
def IsTolerantAt (P : Measure Ω) (M : Ω → Measure ℝ) (B : Set ℝ) : Prop :=
  (∀ᵐ ω ∂P, M ω B < ∞ → ((M ω).restrict B).IsIntegerValued) ∧
    ∀ ⦃N : ℕ⦄, 1 ≤ N → P (countEvent M B N) ≠ 0 →
      ∃ ν : Kernel (Measure ℝ) (Fin N → ℝ), IsMarkovKernel ν ∧
        (∀ S : Set (Fin N → ℝ), MeasurableSet S → ∀ A : Set (Measure ℝ), MeasurableSet A →
          ∫⁻ ω in countEvent M B N ∩ (fun ω ↦ (M ω).restrict Bᶜ) ⁻¹' A,
            interiorSymmetrizedMeasure B N (M ω) S ∂P =
          ∫⁻ ω in countEvent M B N ∩ (fun ω ↦ (M ω).restrict Bᶜ) ⁻¹' A,
            ν ((M ω).restrict Bᶜ) S ∂P) ∧
        (∀ᵐ ω ∂P, ω ∈ countEvent M B N →
          ν ((M ω).restrict Bᶜ) ≪ boxLebesgue B N ∧
            boxLebesgue B N ≪ ν ((M ω).restrict Bᶜ))

theorem isTolerantAt_def {P : Measure Ω} {M : Ω → Measure ℝ} {B : Set ℝ} :
    IsTolerantAt P M B ↔
      (∀ᵐ ω ∂P, M ω B < ∞ → ((M ω).restrict B).IsIntegerValued) ∧
        ∀ ⦃N : ℕ⦄, 1 ≤ N → P (countEvent M B N) ≠ 0 →
          ∃ ν : Kernel (Measure ℝ) (Fin N → ℝ), IsMarkovKernel ν ∧
            (∀ S : Set (Fin N → ℝ), MeasurableSet S → ∀ A : Set (Measure ℝ), MeasurableSet A →
              ∫⁻ ω in countEvent M B N ∩ (fun ω ↦ (M ω).restrict Bᶜ) ⁻¹' A,
                interiorSymmetrizedMeasure B N (M ω) S ∂P =
              ∫⁻ ω in countEvent M B N ∩ (fun ω ↦ (M ω).restrict Bᶜ) ⁻¹' A,
                ν ((M ω).restrict Bᶜ) S ∂P) ∧
            (∀ᵐ ω ∂P, ω ∈ countEvent M B N →
              ν ((M ω).restrict Bᶜ) ≪ boxLebesgue B N ∧
                boxLebesgue B N ≪ ν ((M ω).restrict Bᶜ)) := by
  rfl

/-- Tolerance at `B` is invariant under `P`-almost everywhere modification of `M`. -/
theorem IsTolerantAt.congr_ae {P : Measure Ω} {M M' : Ω → Measure ℝ} {B : Set ℝ}
    (h : IsTolerantAt P M B) (hM : M =ᵐ[P] M') : IsTolerantAt P M' B := by
  refine ⟨?_, fun N hN hpos' ↦ ?_⟩
  · filter_upwards [h.1, hM] with ω hω hEq
    rwa [← hEq]
  · have hEv : (countEvent M B N : Set Ω) =ᵐ[P] countEvent M' B N := by
      filter_upwards [hM] with ω hEq
      simp [countEvent_def, hEq]
    have hpos : P (countEvent M B N) ≠ 0 := by
      rwa [measure_congr hEv]
    obtain ⟨ν, hmarkov, hrcd, hac⟩ := h.2 hN hpos
    refine ⟨ν, hmarkov, fun S hS A hA ↦ ?_, ?_⟩
    · have hSetEq : (countEvent M B N ∩ (fun ω ↦ (M ω).restrict Bᶜ) ⁻¹' A : Set Ω) =ᵐ[P]
          countEvent M' B N ∩ (fun ω ↦ (M' ω).restrict Bᶜ) ⁻¹' A := by
        filter_upwards [hM] with ω hEq
        simp [countEvent_def, hEq]
      have hLHS :
          ∫⁻ ω in countEvent M B N ∩ (fun ω ↦ (M ω).restrict Bᶜ) ⁻¹' A,
            interiorSymmetrizedMeasure B N (M ω) S ∂P =
          ∫⁻ ω in countEvent M' B N ∩ (fun ω ↦ (M' ω).restrict Bᶜ) ⁻¹' A,
            interiorSymmetrizedMeasure B N (M' ω) S ∂P := by
        rw [setLIntegral_congr hSetEq]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hM] with ω hEq
        rw [hEq]
      have hRHS :
          ∫⁻ ω in countEvent M B N ∩ (fun ω ↦ (M ω).restrict Bᶜ) ⁻¹' A,
            ν ((M ω).restrict Bᶜ) S ∂P =
          ∫⁻ ω in countEvent M' B N ∩ (fun ω ↦ (M' ω).restrict Bᶜ) ⁻¹' A,
            ν ((M' ω).restrict Bᶜ) S ∂P := by
        rw [setLIntegral_congr hSetEq]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hM] with ω hEq
        rw [hEq]
      rw [← hLHS, ← hRHS, hrcd S hS A hA]
    · filter_upwards [hac, hM] with ω hω hEq hmem'
      rw [← hEq]
      exact hω (by simpa [countEvent_def, hEq] using hmem')

/-- A random measure `M : Ω → Measure ℝ` is tolerant on bounded-above sets if it is tolerant at
every bounded-above Borel set `B ⊆ ℝ`. -/
def IsTolerantAbove (P : Measure Ω) (M : Ω → Measure ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → BddAbove B → IsTolerantAt P M B

theorem isTolerantAbove_def {P : Measure Ω} {M : Ω → Measure ℝ} :
    IsTolerantAbove P M ↔ ∀ B : Set ℝ, MeasurableSet B → BddAbove B → IsTolerantAt P M B := by
  rfl

/-- Tolerance on bounded-above sets is invariant under `P`-almost everywhere modification of `M`. -/
theorem IsTolerantAbove.congr_ae {P : Measure Ω} {M M' : Ω → Measure ℝ}
    (h : IsTolerantAbove P M) (hM : M =ᵐ[P] M') : IsTolerantAbove P M' :=
  fun B hBm hBb ↦ (h B hBm hBb).congr_ae hM

@[simp]
theorem isTolerantAt_empty (P : Measure Ω) (M : Ω → Measure ℝ) : IsTolerantAt P M ∅ := by
  refine ⟨Eventually.of_forall fun ω _ ↦ ?_, fun N hN hpos ↦ ?_⟩
  · simp only [Measure.restrict_empty]
    exact Measure.isIntegerValued_zero
  · exfalso
    apply hpos
    have hEmpty : countEvent M ∅ N = ∅ := by
      ext ω
      simp only [mem_countEvent, measure_empty, mem_empty_iff_false, iff_false]
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN) |>.symm
    simp [hEmpty]

end TolerancePredicates

/-! ### Positive witness and deterministic half-lattice separation -/

section SeparationAndWitnesses

/-- Positive witness: a single random atom `ω ↦ δ_ω` under uniform measure on `(0, 1)` is both
number rigid and regular-conditionally tolerant at `(0, 1)`. -/
theorem isTolerantAt_dirac_uniform :
    let P : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let M : ℝ → Measure ℝ := Measure.dirac
    IsNumberRigidAt P M (Ioo 0 1) ∧ IsTolerantAt P M (Ioo 0 1) := by
  intro P M
  have hB : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hae_mem : ∀ᵐ ω ∂P, ω ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem hB
  have hrest_Ioo (ω : ℝ) (hω : ω ∈ Ioo (0 : ℝ) 1) :
      (M ω).restrict (Ioo 0 1) = Measure.dirac ω := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.dirac_apply' ω (hs.inter hB),
      Measure.dirac_apply' ω hs]
    by_cases hωs : ω ∈ s <;> simp [hωs, hω]
  refine ⟨?_, ?_, fun N hN hpos ↦ ?_⟩
  · refine IsNumberRigidAt.of_ae_const (c := 1) ?_
    filter_upwards [hae_mem] with ω hω
    simp [M, Measure.real, Measure.dirac_apply' ω hB, Set.indicator_of_mem hω]
  · filter_upwards [hae_mem] with ω hω _
    rw [hrest_Ioo ω hω]
    exact Measure.isIntegerValued_dirac ω
  · by_cases hN1 : N = 1
    · subst hN1
      have hbox_eq : {v : Fin 1 → ℝ | ∀ i, v i ∈ Ioo (0 : ℝ) 1} =
          Set.univ.pi fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1 := by
        ext v; simp
      have hbox_prob : IsProbabilityMeasure (boxLebesgue (Ioo (0 : ℝ) 1) 1) := by
        refine ⟨?_⟩
        rw [boxLebesgue_def, Measure.restrict_apply_univ, hbox_eq, Real.volume_pi_Ioo]
        simp
      let ν : Kernel (Measure ℝ) (Fin 1 → ℝ) := Kernel.const (Measure ℝ) (boxLebesgue (Ioo 0 1) 1)
      refine ⟨ν, inferInstance, fun S hS A _ ↦ ?_,
        Eventually.of_forall fun _ _ ↦ ⟨Measure.AbsolutelyContinuous.rfl,
          Measure.AbsolutelyContinuous.rfl⟩⟩
      have hEv : countEvent M (Ioo 0 1) 1 = Ioo 0 1 := by
        ext ω
        by_cases hω : ω ∈ Ioo (0 : ℝ) 1 <;>
          simp [M, countEvent_def, hω]
      have hcompl (ω : ℝ) (hω : ω ∈ Ioo (0 : ℝ) 1) : (M ω).restrict (Ioo 0 1)ᶜ = 0 := by
        ext s hs
        have hnot : ω ∉ s ∩ (Ioo 0 1)ᶜ := fun hm ↦ hm.2 hω
        simp [M, Measure.restrict_apply hs, Measure.dirac_apply' ω (hs.inter hB.compl), hnot]
      have hint (ω : ℝ) (hω : ω ∈ Ioo (0 : ℝ) 1) :
          interiorSymmetrizedMeasure (Ioo 0 1) 1 (M ω) = Measure.dirac (fun _ : Fin 1 ↦ ω) := by
        have hrest : (M ω).restrict (Ioo 0 1) = ∑ _i : Fin 1, Measure.dirac ω := by
          simpa using hrest_Ioo ω hω
        rw [interiorSymmetrizedMeasure_def,
          orderedInteriorConfig_of_sum_dirac (x := fun _ : Fin 1 ↦ ω) monotone_const
            (fun _ ↦ hω) hrest,
          symmetrizedTupleMeasure_fin_one]
      by_cases h0A : (0 : Measure ℝ) ∈ A
      · have hset : countEvent M (Ioo 0 1) 1 ∩ (fun ω ↦ (M ω).restrict (Ioo 0 1)ᶜ) ⁻¹' A =
            Ioo 0 1 := by
          ext ω
          simp only [hEv, mem_inter_iff, mem_preimage]
          exact ⟨fun h ↦ h.1, fun hω ↦ ⟨hω, by simpa [hcompl ω hω] using h0A⟩⟩
        rw [hset, Measure.restrict_restrict_of_subset Subset.rfl]
        have hL : ∫⁻ ω, interiorSymmetrizedMeasure (Ioo 0 1) 1 (M ω) S ∂P =
            boxLebesgue (Ioo 0 1) 1 S := by
          have hcongr : ∫⁻ ω, interiorSymmetrizedMeasure (Ioo 0 1) 1 (M ω) S ∂P =
              ∫⁻ ω, Measure.dirac (fun _ : Fin 1 ↦ ω) S ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [hae_mem] with ω hω
            rw [hint ω hω]
          rw [hcongr]
          have hdirac : ∀ ω : ℝ, Measure.dirac (fun _ : Fin 1 ↦ ω) S =
              ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' S).indicator 1 ω := by
            intro ω
            rw [Measure.dirac_apply' _ hS]
            rfl
          simp_rw [hdirac]
          have hmS : MeasurableSet ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' S) :=
            (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable hS
          rw [lintegral_indicator hmS, Pi.one_def, setLIntegral_one,
            Measure.restrict_apply hmS]
          have hmp := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
          have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' S ∩ Ioo 0 1 =
              (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹'
                (S ∩ {v : Fin 1 → ℝ | ∀ i, v i ∈ Ioo (0 : ℝ) 1}) := by
            ext ω
            simp [MeasurableEquiv.funUnique]
          have hmBox : MeasurableSet {v : Fin 1 → ℝ | ∀ i, v i ∈ Ioo (0 : ℝ) 1} := by
            rw [hbox_eq]
            exact MeasurableSet.univ_pi fun _ ↦ hB
          rw [hpre, hmp.measure_preimage (hS.inter hmBox).nullMeasurableSet,
            boxLebesgue_def, Measure.restrict_apply hS]
          rfl
        have hR : ∫⁻ ω, ν ((M ω).restrict (Ioo 0 1)ᶜ) S ∂P = boxLebesgue (Ioo 0 1) 1 S := by
          simp [ν, P]
        rw [hL, hR]
      · have hset : countEvent M (Ioo 0 1) 1 ∩ (fun ω ↦ (M ω).restrict (Ioo 0 1)ᶜ) ⁻¹' A =
            ∅ := by
          ext ω
          simp only [hEv, mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro hω
          simpa [hcompl ω hω] using h0A
        simp [hset]
    · exfalso
      apply hpos
      have hgt : 1 < N := lt_of_le_of_ne hN (Ne.symm hN1)
      have hEv : countEvent M (Ioo 0 1) N = ∅ := by
        ext ω
        rw [mem_countEvent]
        simp only [M, Measure.dirac_apply' ω hB, mem_empty_iff_false, iff_false]
        by_cases hω : ω ∈ Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hω, Pi.one_apply]
          exact ne_of_lt (by exact_mod_cast hgt)
        · rw [Set.indicator_of_notMem hω]
          exact (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)).symm
      simp [hEv]

/-- Deterministic half-lattice `∑_{k = 0}^∞ δ_k` is number rigid on all bounded-above Borel sets
on every probability space. -/
theorem isNumberRigidAbove_halfLattice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    IsNumberRigidAbove P (pointProcessOfSeq (fun (k : ℕ) (_ : Ω) ↦ (k : ℝ))) := by
  intro B _ _
  refine IsNumberRigidAt.of_ae_const
    (c := ((Measure.sum fun k : ℕ ↦ Measure.dirac (k : ℝ)).real B))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [pointProcessOfSeq_def]

/-- **Deterministic lattice non-tolerance (`\label{thm:sao-tolerance-half-lattice}`(1)).** On
any probability space, the deterministic half-lattice `∑_{k = 0}^∞ δ_k` fails Ghosh–Peres regular
conditional tolerance on `B = (-1, 1/2)`. -/
theorem not_isTolerantAt_halfLattice_Ioo {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsTolerantAt P (pointProcessOfSeq (fun (k : ℕ) (_ : Ω) ↦ (k : ℝ))) (Ioo (-1) (1 / 2)) := by
  intro htol
  let M : Ω → Measure ℝ := pointProcessOfSeq (fun (k : ℕ) (_ : Ω) ↦ (k : ℝ))
  let B : Set ℝ := Ioo (-1 : ℝ) (1 / 2)
  have hB : MeasurableSet B := measurableSet_Ioo
  have h0B : (0 : ℝ) ∈ B := by
    simp only [B, mem_Ioo]
    norm_num
  have hrest (ω : Ω) : (M ω).restrict B = Measure.dirac (0 : ℝ) := by
    ext s hs
    change (pointProcessOfSeq (fun (k : ℕ) (_ : Ω) ↦ (k : ℝ)) ω).restrict B s = _
    rw [Measure.restrict_apply hs, pointProcessOfSeq_def, Measure.sum_apply _ (hs.inter hB),
      tsum_eq_single 0]
    · rw [Nat.cast_zero, Measure.dirac_apply' 0 (hs.inter hB), Measure.dirac_apply' 0 hs]
      by_cases h0s : (0 : ℝ) ∈ s <;> simp [h0s, h0B]
    · intro k hk
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hk_not : (k : ℝ) ∉ s ∩ B := fun hm ↦ by
        have := hm.2.2
        linarith
      simp [Measure.dirac_apply' (k : ℝ) (hs.inter hB), hk_not]
  have hEv : countEvent M B 1 = univ := by
    ext ω
    have h1 := congrArg (fun ν : Measure ℝ ↦ ν univ) (hrest ω)
    simpa [countEvent_def, Measure.restrict_apply_univ] using h1
  have hpos : P (countEvent M B 1) ≠ 0 := by simp [hEv]
  obtain ⟨ν, _, hrcd, hac⟩ := htol.2 le_rfl hpos
  let S₀ : Set (Fin 1 → ℝ) := {fun _ ↦ (0 : ℝ)}
  have hS₀ : MeasurableSet S₀ := measurableSet_singleton _
  have hvol_zero : boxLebesgue B 1 S₀ = 0 := by
    have hle : boxLebesgue B 1 S₀ ≤ volume S₀ := Measure.restrict_apply_le _ _
    have hpi : S₀ = Set.univ.pi fun _ : Fin 1 ↦ {(0 : ℝ)} := by
      ext v
      simp [S₀, funext_iff]
    have hv : (volume : Measure (Fin 1 → ℝ)) S₀ = 0 := by
      rw [hpi, volume_pi_pi]
      simp
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hv)
  have hmeas_rest : Measurable fun μ : Measure ℝ ↦ μ.restrict Bᶜ :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      have h_eq : (fun μ : Measure ℝ ↦ μ.restrict Bᶜ s) = fun μ ↦ μ (s ∩ Bᶜ) := by
        ext μ; exact Measure.restrict_apply hs
      rw [h_eq]
      exact Measure.measurable_coe (hs.inter hB.compl)
  have hRHS_zero :
      ∫⁻ ω in countEvent M B 1 ∩ (fun ω ↦ (M ω).restrict Bᶜ) ⁻¹' univ,
        ν ((M ω).restrict Bᶜ) S₀ ∂P = 0 := by
    rw [hEv, preimage_univ, univ_inter, Measure.restrict_univ]
    refine (lintegral_eq_zero_iff ((Kernel.measurable_coe ν hS₀).comp
      (hmeas_rest.comp (measurable_pointProcessOfSeq fun _ ↦ measurable_const)))).mpr ?_
    filter_upwards [hac] with ω hω
    have hmem : ω ∈ countEvent M B 1 := by simp [hEv]
    exact (hω hmem).1 hvol_zero
  have hLHS_one :
      ∫⁻ ω in countEvent M B 1 ∩ (fun ω ↦ (M ω).restrict Bᶜ) ⁻¹' univ,
        interiorSymmetrizedMeasure B 1 (M ω) S₀ ∂P = 1 := by
    rw [hEv, preimage_univ, univ_inter, Measure.restrict_univ]
    have hint (ω : Ω) : interiorSymmetrizedMeasure B 1 (M ω) = Measure.dirac (fun _ ↦ 0) := by
      have hsum : (M ω).restrict B = ∑ _i : Fin 1, Measure.dirac (0 : ℝ) := by
        simpa using hrest ω
      rw [interiorSymmetrizedMeasure_def,
        orderedInteriorConfig_of_sum_dirac (x := fun _ : Fin 1 ↦ (0 : ℝ)) monotone_const
          (fun _ ↦ h0B) hsum,
        symmetrizedTupleMeasure_fin_one]
    simp [hint, S₀]
  have hcontra := (hLHS_one.symm.trans (hrcd S₀ hS₀ univ MeasurableSet.univ)).trans hRHS_zero
  exact one_ne_zero hcontra

/-- Consequently, the deterministic half-lattice fails bounded-above spatial tolerance on every
probability space, even though it is bounded-above number rigid. -/
theorem not_isTolerantAbove_halfLattice {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsTolerantAbove P (pointProcessOfSeq (fun (k : ℕ) (_ : Ω) ↦ (k : ℝ))) := fun h ↦
  not_isTolerantAt_halfLattice_Ioo P (h (Ioo (-1) (1 / 2)) measurableSet_Ioo bddAbove_Ioo)

end SeparationAndWitnesses

end ProbabilityTheory
