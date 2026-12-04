module

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.KernelInterop.MatrixKernelEquiv
public import PaperLib.Probability.MarkovChain.MixingMcDiarmid
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.MarkovChain.Stationary

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Reversibility, Stationarity, Total Variation, and Mixing-Time Bridges

Interoperability bridge on a finite measurable state space
`[Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]` connecting finite stochastic-matrix
notions from `FiniteMixing`, `MixingMcDiarmid`, and `DobrushinSpan` with `ProbabilityTheory.Kernel`
invariance, reversibility, total variation, and Dobrushin contraction from `Mathlib`, `TauCeti`,
`LocalSpecification`, and `DoeblinMinorization`:

1. **Stationarity and shift-invariance**: `stationaryVec_iff_kernelInvariant`,
   `kernelInvariant_iff_stationaryVec`, and
   `stationaryVec_iff_measurePreserving_shift_markovChainLaw` bridging `π ᵥ* P = π` to
   `Kernel.Invariant` and `TauCeti`'s shift-invariant `markovChainLaw`.
2. **Reversibility and $\ell^2(\pi)$ self-adjointness**: `detailedBalance_iff_kernelIsReversible`,
   `kernelIsReversible_iff_detailedBalance`, `detailedBalance_iff_l2Inner_selfAdjoint`, and
   `kernelIsReversible_iff_l2Inner_selfAdjoint`.
3. **Total-variation unification**: `tvDistVec_eq_probTvDist`, `tvDistVec_eq_half_tvDist`,
   `tvDistVec_eq_half_l1_and_mathlib_tvDist`, `probTvDist_eq_tvDistVec_measureToVec`, and
   `half_tvDist_eq_tvDistVec_measureToVec`.
4. **Mixing distances, mixing times, and submultiplicativity**: `kernelMixingDist`,
   `kernelPairwiseMixingDist`, `kernelMixingTime`, exact reconciliation of `Matrix.mixingTime`,
   `ProbabilityTheory.mixingTime`, and `kernelMixingTime` (`matrixMixingTime_eq_kernelMixingTime`),
   and submultiplicativity of pairwise and worst-case mixing distances.
5. **Dobrushin ergodicity coefficient contraction**: reconciliation of
   `ProbabilityTheory.dobrushinCoeff`, `Matrix.dobrushinCoeff`, and `pairwiseMixingDist P 1`,
   together with one-step and multi-step TV contraction (`dobrushinCoeff_tv_contraction_bridge`).
6. **Worked examples**: reversible contracting `Matrix.flipChainFinTwo` on `Fin 2`
   (Dobrushin coefficient `1 / 2`) and stationary non-reversible `cyclicShiftFinThree` on
   `Fin 3` (Dobrushin coefficient `1`).

## Main declarations

* `ProbabilityTheory.MarkovKernelInterop.stationaryVec_iff_kernelInvariant`
* `ProbabilityTheory.MarkovKernelInterop.stationaryVec_iff_measurePreserving_shift_markovChainLaw`
* `ProbabilityTheory.MarkovKernelInterop.detailedBalance_iff_kernelIsReversible`
* `ProbabilityTheory.MarkovKernelInterop.detailedBalance_iff_l2Inner_selfAdjoint`
* `ProbabilityTheory.MarkovKernelInterop.tvDistVec_eq_probTvDist`
* `ProbabilityTheory.MarkovKernelInterop.tvDistVec_eq_half_tvDist`
* `ProbabilityTheory.MarkovKernelInterop.kernelMixingDist`
* `ProbabilityTheory.MarkovKernelInterop.kernelPairwiseMixingDist`
* `ProbabilityTheory.MarkovKernelInterop.kernelMixingTime`
* `ProbabilityTheory.MarkovKernelInterop.matrixMixingTime_eq_kernelMixingTime`
* `ProbabilityTheory.MarkovKernelInterop.kernelPairwiseMixingDist_add_le`
* `ProbabilityTheory.MarkovKernelInterop.dobrushinCoeff_tv_contraction_bridge`
* `ProbabilityTheory.MarkovKernelInterop.cyclicShiftFinThree`
-/

public section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

namespace ProbabilityTheory.MarkovKernelInterop

/-! ### 1. Stationarity and shift-invariance bridges -/

section StationarityBridge

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Stationarity bridge**: for entrywise nonnegative `P : Matrix S S ℝ` and nonnegative
`π : S → ℝ`, vector stationarity `π ᵥ* P = π` (`IsStationaryMeasure P π`) is equivalent to kernel
invariance `(stochasticMatrixToKernel P).Invariant (probVecToMeasure π)`. -/
theorem stationaryVec_iff_kernelInvariant {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) :
    ProbabilityTheory.IsStationaryMeasure P π ↔
      (stochasticMatrixToKernel P).Invariant (probVecToMeasure π) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff, Kernel.Invariant,
    ← probVecToMeasure_vecMul hπ hP]
  have hmul_nn : ∀ y, 0 ≤ (π ᵥ* P) y := fun y ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (hP x y)
  refine ⟨fun h ↦ congrArg probVecToMeasure h, fun h ↦ ?_⟩
  have hvec := congrArg measureToVec h
  rwa [measureToVec_probVecToMeasure hmul_nn, measureToVec_probVecToMeasure hπ] at hvec

/-- Stationarity bridge formulated directly on the induced PMF probability measure
`hπ.toPMF.toMeasure`. -/
theorem stationaryVec_iff_kernelInvariant_toPMF {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : IsProbDist π) :
    ProbabilityTheory.IsStationaryMeasure P π ↔
      (stochasticMatrixToKernel P).Invariant hπ.toPMF.toMeasure := by
  rw [← probVecToMeasure_eq_toPMF_toMeasure hπ]
  exact stationaryVec_iff_kernelInvariant hP hπ.nonneg

/-- Inverse stationarity bridge for an arbitrary finite kernel `κ` and finite measure `μ`. -/
theorem kernelInvariant_iff_stationaryVec (κ : Kernel S S) [IsFiniteKernel κ]
    (μ : Measure S) [IsFiniteMeasure μ] :
    κ.Invariant μ ↔
      ProbabilityTheory.IsStationaryMeasure (kernelToStochasticMatrix κ) (measureToVec μ) := by
  have h := stationaryVec_iff_kernelInvariant (kernelToStochasticMatrix_nonneg κ)
    (measureToVec_nonneg μ)
  rw [stochasticMatrixToKernel_kernelToStochasticMatrix, probVecToMeasure_measureToVec] at h
  exact h.symm

/-- **Stationarity to `TauCeti` path-shift invariance**: for an entrywise nonnegative matrix `P`
inducing a Markov kernel and nonnegative initial weights `π`, vector stationarity `π ᵥ* P = π`
holds iff the one-sided path shift on `ℕ → S` is measure-preserving for `markovChainLaw`. -/
theorem stationaryVec_iff_measurePreserving_shift_markovChainLaw {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) [IsMarkovKernel (stochasticMatrixToKernel P)]
    (hπ : ∀ x, 0 ≤ π x) :
    ProbabilityTheory.IsStationaryMeasure P π ↔
      MeasurePreserving (shift S)
        (markovChainLaw (probVecToMeasure π) (stochasticMatrixToKernel P))
        (markovChainLaw (probVecToMeasure π) (stochasticMatrixToKernel P)) := by
  let _ := isFiniteMeasure_probVecToMeasure π
  rw [Measure.measurePreserving_shift_markovChainLaw_iff,
    stationaryVec_iff_kernelInvariant hP hπ]

end StationarityBridge

/-! ### 2. Detailed balance, kernel reversibility, and $\ell^2(\pi)$ self-adjointness -/

section ReversibilityBridge

variable {S : Type*}

/-- **Detailed balance iff $\ell^2(\pi)$ self-adjointness**: a real matrix `P` satisfies detailed
balance with respect to `π` iff `P *ᵥ ·` is self-adjoint for `ProbabilityTheory.l2Inner π`. -/
theorem detailedBalance_iff_l2Inner_selfAdjoint [Fintype S] (P : Matrix S S ℝ) (π : S → ℝ) :
    ProbabilityTheory.IsReversibleMeasure P π ↔
      ∀ f g : S → ℝ, ProbabilityTheory.l2Inner π (P *ᵥ f) g =
        ProbabilityTheory.l2Inner π f (P *ᵥ g) := by
  classical
  refine ⟨fun hrev f g ↦ ProbabilityTheory.l2Inner_mulVec_eq hrev f g, fun hsa x y ↦ ?_⟩
  have h := hsa (Pi.single (M := fun _ : S ↦ ℝ) y (1 : ℝ))
    (Pi.single (M := fun _ : S ↦ ℝ) x (1 : ℝ))
  simp only [ProbabilityTheory.l2Inner_def, Matrix.mulVec, dotProduct] at h
  have hlhs : ∑ a : S, π a * ((∑ b : S, P a b * Pi.single (M := fun _ : S ↦ ℝ) y (1 : ℝ) b) *
      Pi.single (M := fun _ : S ↦ ℝ) x (1 : ℝ) a) = π x * P x y := by
    rw [Finset.sum_eq_single x]
    · simp [Pi.single_apply]
    · intro a _ hax; simp [Pi.single_eq_of_ne hax]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hrhs : ∑ a : S, π a * (Pi.single (M := fun _ : S ↦ ℝ) y (1 : ℝ) a *
      ∑ b : S, P a b * Pi.single (M := fun _ : S ↦ ℝ) x (1 : ℝ) b) = π y * P y x := by
    rw [Finset.sum_eq_single y]
    · simp [Pi.single_apply]
    · intro a _ hay; simp [Pi.single_eq_of_ne hay]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  rw [hlhs, hrhs] at h
  exact h

section MeasurableReversibility

variable [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma setLIntegral_stochasticMatrixToKernel [Fintype S] (P : Matrix S S ℝ) (π : S → ℝ)
    (hπ : ∀ x, 0 ≤ π x) (A B : Set S) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ x in A, stochasticMatrixToKernel P x B ∂(probVecToMeasure π) =
      ∑ x : S, ∑ y : S,
        A.indicator (fun _ ↦ B.indicator (fun _ ↦ ENNReal.ofReal (π x * P x y)) y) x := by
  classical
  rw [← lintegral_indicator hA, lintegral_countable', tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Set.indicator_apply, probVecToMeasure_apply_singleton]
  by_cases hx : x ∈ A
  · simp only [hx, ↓reduceIte, Set.indicator_of_mem]
    have hB_eval : stochasticMatrixToKernel P x B =
        ∑ y : S, B.indicator (fun _ ↦ ENNReal.ofReal (P x y)) y := by
      rw [stochasticMatrixToKernel_apply, Measure.sum_apply _ hB, tsum_fintype]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' y hB, Set.indicator_apply,
        Set.indicator_apply]
      split_ifs <;> simp
    rw [hB_eval, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_comm, ENNReal.ofReal_mul (hπ x)]
    · simp [hy]
  · simp [hx]

/-- **Detailed balance bridge**: for entrywise nonnegative `P : Matrix S S ℝ` and nonnegative
`π : S → ℝ`, matrix detailed balance `π x * P x y = π y * P y x` is equivalent to Mathlib's
kernel reversibility `(stochasticMatrixToKernel P).IsReversible (probVecToMeasure π)`. -/
theorem detailedBalance_iff_kernelIsReversible [Finite S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) :
    ProbabilityTheory.IsReversibleMeasure P π ↔
      (stochasticMatrixToKernel P).IsReversible (probVecToMeasure π) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  refine ⟨fun hrev A B hA hB ↦ ?_, fun hrev x y ↦ ?_⟩
  · rw [setLIntegral_stochasticMatrixToKernel P π hπ A B hA hB,
      setLIntegral_stochasticMatrixToKernel P π hπ B A hB hA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B
    · simp [hx, hy, hrev x y]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  · have hxy := hrev (measurableSet_singleton x) (measurableSet_singleton y)
    rw [setLIntegral_stochasticMatrixToKernel P π hπ {x} {y}
        (measurableSet_singleton x) (measurableSet_singleton y),
      setLIntegral_stochasticMatrixToKernel P π hπ {y} {x}
        (measurableSet_singleton y) (measurableSet_singleton x)] at hxy
    have h1 : (∑ a : S, ∑ b : S, ({x} : Set S).indicator
        (fun _ ↦ ({y} : Set S).indicator (fun _ ↦ ENNReal.ofReal (π a * P a b)) b) a) =
        ENNReal.ofReal (π x * P x y) := by
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hby; simp [Set.mem_singleton_iff, hby]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro a _ hax
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Set.mem_singleton_iff, hax]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have h2 : (∑ a : S, ∑ b : S, ({y} : Set S).indicator
        (fun _ ↦ ({x} : Set S).indicator (fun _ ↦ ENNReal.ofReal (π a * P a b)) b) a) =
        ENNReal.ofReal (π y * P y x) := by
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hbx; simp [Set.mem_singleton_iff, hbx]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro a _ hay
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Set.mem_singleton_iff, hay]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    rw [h1, h2] at hxy
    exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (hπ x) (hP x y))
      (mul_nonneg (hπ y) (hP y x))).mp hxy

/-- Detailed balance bridge formulated directly on the induced PMF measure `hπ.toPMF.toMeasure`. -/
theorem detailedBalance_iff_kernelIsReversible_toPMF [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : IsProbDist π) :
    ProbabilityTheory.IsReversibleMeasure P π ↔
      (stochasticMatrixToKernel P).IsReversible hπ.toPMF.toMeasure := by
  rw [← probVecToMeasure_eq_toPMF_toMeasure hπ]
  exact detailedBalance_iff_kernelIsReversible hP hπ.nonneg

/-- Inverse reversibility bridge for an arbitrary finite kernel `κ` and finite measure `μ`. -/
theorem kernelIsReversible_iff_detailedBalance [Finite S] (κ : Kernel S S) [IsFiniteKernel κ]
    (μ : Measure S) [IsFiniteMeasure μ] :
    κ.IsReversible μ ↔
      ProbabilityTheory.IsReversibleMeasure (kernelToStochasticMatrix κ) (measureToVec μ) := by
  have h := detailedBalance_iff_kernelIsReversible (kernelToStochasticMatrix_nonneg κ)
    (measureToVec_nonneg μ)
  rw [stochasticMatrixToKernel_kernelToStochasticMatrix, probVecToMeasure_measureToVec] at h
  exact h.symm

/-- Kernel reversibility of `stochasticMatrixToKernel P` with respect to `probVecToMeasure π` is
equivalent to self-adjointness of `P` in weighted `ℓ²(π)`. -/
theorem kernelIsReversible_iff_l2Inner_selfAdjoint [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) :
    (stochasticMatrixToKernel P).IsReversible (probVecToMeasure π) ↔
      ∀ f g : S → ℝ, ProbabilityTheory.l2Inner π (P *ᵥ f) g =
        ProbabilityTheory.l2Inner π f (P *ᵥ g) :=
  (detailedBalance_iff_kernelIsReversible hP hπ).symm.trans
    (detailedBalance_iff_l2Inner_selfAdjoint P π)

end MeasurableReversibility

end ReversibilityBridge

/-! ### 3. Total-variation distance unification -/

section TotalVariationBridge

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- For finite measures `μ, ν` on a finite measurable singleton space, `probTvDist μ ν` equals
`tvDistVec (measureToVec μ) (measureToVec ν)`. -/
theorem probTvDist_eq_tvDistVec_measureToVec (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ProbabilityTheory.probTvDist μ ν =
      ProbabilityTheory.tvDistVec (measureToVec μ) (measureToVec ν) := by
  rw [ProbabilityTheory.probTvDist_def, MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype,
    ProbabilityTheory.tvDistVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, Measure.real, measureToVec_apply, measureToVec_apply]

/-- For finite measures `μ, ν`, `(1 / 2) * MeasureTheory.tvDist μ ν` equals
`tvDistVec (measureToVec μ) (measureToVec ν)`. -/
theorem half_tvDist_eq_tvDistVec_measureToVec (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν =
      ProbabilityTheory.tvDistVec (measureToVec μ) (measureToVec ν) := by
  rw [← ProbabilityTheory.probTvDist_def, probTvDist_eq_tvDistVec_measureToVec]

/-- **Vector-to-measure total-variation unification (`probTvDist`)**: for any nonnegative vectors
`p, q : S → ℝ`, `tvDistVec p q` equals `probTvDist (probVecToMeasure p) (probVecToMeasure q)`. -/
theorem tvDistVec_eq_probTvDist {p q : S → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    ProbabilityTheory.tvDistVec p q =
      ProbabilityTheory.probTvDist (probVecToMeasure p) (probVecToMeasure q) := by
  let _ := isFiniteMeasure_probVecToMeasure p
  let _ := isFiniteMeasure_probVecToMeasure q
  rw [probTvDist_eq_tvDistVec_measureToVec, measureToVec_probVecToMeasure hp,
    measureToVec_probVecToMeasure hq]

/-- **Vector-to-measure total-variation unification (`MeasureTheory.tvDist`)**: for any
nonnegative vectors `p, q : S → ℝ`, `tvDistVec p q` equals
`(1 / 2) * MeasureTheory.tvDist (probVecToMeasure p) (probVecToMeasure q)`. -/
theorem tvDistVec_eq_half_tvDist {p q : S → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    ProbabilityTheory.tvDistVec p q =
      (1 / 2 : ℝ) * MeasureTheory.tvDist (probVecToMeasure p) (probVecToMeasure q) :=
  (tvDistVec_eq_probTvDist hp hq).trans (ProbabilityTheory.probTvDist_def _ _)

/-- **Three-way total-variation unification**: for nonnegative vectors `p, q : S → ℝ`, `tvDistVec`
equals both `(1 / 2) * ∑ x, |p x - q x|` and `(1 / 2) * MeasureTheory.tvDist` of the induced
discrete measures. -/
theorem tvDistVec_eq_half_l1_and_mathlib_tvDist {p q : S → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    ProbabilityTheory.tvDistVec p q = (1 / 2 : ℝ) * ∑ x : S, |p x - q x| ∧
    ProbabilityTheory.tvDistVec p q =
      (1 / 2 : ℝ) * MeasureTheory.tvDist (probVecToMeasure p) (probVecToMeasure q) :=
  ⟨ProbabilityTheory.tvDistVec_apply p q, tvDistVec_eq_half_tvDist hp hq⟩

end TotalVariationBridge

/-! ### 4. Kernel mixing distances, mixing-time reconciliation, and submultiplicativity -/

section MixingTimeBridge

variable {S : Type*} [MeasurableSpace S]

/-- Worst-case total-variation distance to a reference measure `π` after `t` steps of a kernel
`κ : Kernel S S`: `sSup (insert 0 {r | ∃ x, r = probTvDist ((κ ^ t) x) π})`. -/
noncomputable def kernelMixingDist (κ : Kernel S S) (π : Measure S) (t : ℕ) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ x : S, r = ProbabilityTheory.probTvDist ((κ ^ t) x) π})

/-- Definitional unfolding of `kernelMixingDist`. -/
theorem kernelMixingDist_def (κ : Kernel S S) (π : Measure S) (t : ℕ) :
    kernelMixingDist κ π t =
      sSup (insert (0 : ℝ) {r : ℝ | ∃ x : S, r = ProbabilityTheory.probTvDist ((κ ^ t) x) π}) := by
  rfl

/-- Worst-case pairwise total-variation distance between `t`-step rows of a kernel `κ`:
`sSup (insert 0 {r | ∃ x y, r = probTvDist ((κ ^ t) x) ((κ ^ t) y)})`. -/
noncomputable def kernelPairwiseMixingDist (κ : Kernel S S) (t : ℕ) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ |
    ∃ x y : S, r = ProbabilityTheory.probTvDist ((κ ^ t) x) ((κ ^ t) y)})

/-- Definitional unfolding of `kernelPairwiseMixingDist`. -/
theorem kernelPairwiseMixingDist_def (κ : Kernel S S) (t : ℕ) :
    kernelPairwiseMixingDist κ t =
      sSup (insert (0 : ℝ) {r : ℝ |
        ∃ x y : S, r = ProbabilityTheory.probTvDist ((κ ^ t) x) ((κ ^ t) y)}) := by rfl

/-- Total-variation mixing time of a kernel `κ` with respect to `π` at threshold `ε`. -/
noncomputable def kernelMixingTime (κ : Kernel S S) (π : Measure S) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | kernelMixingDist κ π t ≤ ε}

/-- Definitional unfolding of `kernelMixingTime`. -/
theorem kernelMixingTime_def (κ : Kernel S S) (π : Measure S) (ε : ℝ) :
    kernelMixingTime κ π ε = sInf {t : ℕ | kernelMixingDist κ π t ≤ ε} := by rfl

/-- `kernelMixingTime κ π ε ≤ t` whenever `kernelMixingDist κ π t ≤ ε`. -/
theorem kernelMixingTime_le {κ : Kernel S S} {π : Measure S} {ε : ℝ} {t : ℕ}
    (ht : kernelMixingDist κ π t ≤ ε) : kernelMixingTime κ π ε ≤ t :=
  Nat.sInf_le ht

/-- Attainment of the threshold at `kernelMixingTime κ π ε` when some step achieves `≤ ε`. -/
theorem kernelMixingDist_kernelMixingTime_le {κ : Kernel S S} {π : Measure S} {ε : ℝ}
    (h : ∃ t : ℕ, kernelMixingDist κ π t ≤ ε) :
    kernelMixingDist κ π (kernelMixingTime κ π ε) ≤ ε :=
  Nat.sInf_mem (s := {t : ℕ | kernelMixingDist κ π t ≤ ε}) h

section FiniteKernelMixing

variable [Finite S]

private lemma bddAbove_kernelMixingDist_set (κ : Kernel S S) (π : Measure S) (t : ℕ) :
    BddAbove (insert (0 : ℝ) {r : ℝ |
      ∃ x : S, r = ProbabilityTheory.probTvDist ((κ ^ t) x) π}) := by
  have hfin : (insert (0 : ℝ) {r : ℝ |
      ∃ x : S, r = ProbabilityTheory.probTvDist ((κ ^ t) x) π}).Finite :=
    ((Set.finite_range fun x : S ↦ ProbabilityTheory.probTvDist ((κ ^ t) x) π).subset
      fun r hr ↦ by rcases hr with ⟨x, rfl⟩; exact ⟨x, rfl⟩).insert 0
  exact hfin.bddAbove

private lemma bddAbove_kernelPairwiseMixingDist_set (κ : Kernel S S) (t : ℕ) :
    BddAbove (insert (0 : ℝ) {r : ℝ |
      ∃ x y : S, r = ProbabilityTheory.probTvDist ((κ ^ t) x) ((κ ^ t) y)}) := by
  have hfin : (insert (0 : ℝ) {r : ℝ |
      ∃ x y : S, r = ProbabilityTheory.probTvDist ((κ ^ t) x) ((κ ^ t) y)}).Finite :=
    ((Set.finite_range fun p : S × S ↦
      ProbabilityTheory.probTvDist ((κ ^ t) p.1) ((κ ^ t) p.2)).subset
      fun r hr ↦ by rcases hr with ⟨x, y, rfl⟩; exact ⟨(x, y), rfl⟩).insert 0
  exact hfin.bddAbove

/-- `kernelMixingDist` is always nonnegative on a finite state space. -/
theorem kernelMixingDist_nonneg (κ : Kernel S S) (π : Measure S) (t : ℕ) :
    0 ≤ kernelMixingDist κ π t :=
  le_csSup (bddAbove_kernelMixingDist_set κ π t) (Set.mem_insert 0 _)

/-- Rowwise upper bound `probTvDist ((κ ^ t) x) π ≤ kernelMixingDist κ π t`. -/
theorem probTvDist_pow_le_kernelMixingDist (κ : Kernel S S) (π : Measure S) (t : ℕ) (x : S) :
    ProbabilityTheory.probTvDist ((κ ^ t) x) π ≤ kernelMixingDist κ π t :=
  le_csSup (bddAbove_kernelMixingDist_set κ π t) (Set.mem_insert_of_mem 0 ⟨x, rfl⟩)

/-- Upper-bound characterization of `kernelMixingDist` on a finite state space. -/
theorem kernelMixingDist_le_iff (κ : Kernel S S) (π : Measure S) (t : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    kernelMixingDist κ π t ≤ c ↔
      ∀ x : S, ProbabilityTheory.probTvDist ((κ ^ t) x) π ≤ c := by
  refine ⟨fun h x ↦ (probTvDist_pow_le_kernelMixingDist κ π t x).trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨x, rfl⟩)
  · exact hc
  · exact h x

/-- `kernelPairwiseMixingDist` is always nonnegative on a finite state space. -/
theorem kernelPairwiseMixingDist_nonneg (κ : Kernel S S) (t : ℕ) :
    0 ≤ kernelPairwiseMixingDist κ t :=
  le_csSup (bddAbove_kernelPairwiseMixingDist_set κ t) (Set.mem_insert 0 _)

/-- Pairwise row upper bound `probTvDist ((κ ^ t) x) ((κ ^ t) y) ≤ kernelPairwiseMixingDist κ t`.
-/
theorem probTvDist_pow_le_kernelPairwiseMixingDist (κ : Kernel S S) (t : ℕ) (x y : S) :
    ProbabilityTheory.probTvDist ((κ ^ t) x) ((κ ^ t) y) ≤ kernelPairwiseMixingDist κ t :=
  le_csSup (bddAbove_kernelPairwiseMixingDist_set κ t) (Set.mem_insert_of_mem 0 ⟨x, y, rfl⟩)

/-- Upper-bound characterization of `kernelPairwiseMixingDist` on a finite state space. -/
theorem kernelPairwiseMixingDist_le_iff (κ : Kernel S S) (t : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    kernelPairwiseMixingDist κ t ≤ c ↔
      ∀ x y : S, ProbabilityTheory.probTvDist ((κ ^ t) x) ((κ ^ t) y) ≤ c := by
  refine ⟨fun h x y ↦ (probTvDist_pow_le_kernelPairwiseMixingDist κ t x y).trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨x, y, rfl⟩)
  · exact hc
  · exact h x y

/-- **Pairwise mixing distance = Dobrushin coefficient of `κ ^ t`**: for every Markov kernel `κ`
on a finite state space, `kernelPairwiseMixingDist κ t = ProbabilityTheory.dobrushinCoeff (κ ^ t)`.
-/
theorem kernelPairwiseMixingDist_eq_dobrushinCoeff_pow (κ : Kernel S S) [IsMarkovKernel κ]
    (t : ℕ) :
    kernelPairwiseMixingDist κ t = ProbabilityTheory.dobrushinCoeff (κ ^ t) := by
  refine le_antisymm ?_ ?_
  · refine (kernelPairwiseMixingDist_le_iff κ t (dobrushinCoeff_nonneg _)).mpr fun x y ↦ ?_
    rw [ProbabilityTheory.probTvDist_def]
    linarith [ProbabilityTheory.tvDist_le_two_mul_dobrushinCoeff (κ ^ t) x y]
  · refine (ProbabilityTheory.dobrushinCoeff_le_iff (kernelPairwiseMixingDist_nonneg κ t)).mpr
      fun x y ↦ ?_
    have h := probTvDist_pow_le_kernelPairwiseMixingDist κ t x y
    rw [ProbabilityTheory.probTvDist_def] at h
    linarith

/-- **Submultiplicativity of pairwise kernel mixing distance**:
`kernelPairwiseMixingDist κ (s + t) ≤ kernelPairwiseMixingDist κ s * kernelPairwiseMixingDist κ t`.
-/
theorem kernelPairwiseMixingDist_add_le (κ : Kernel S S) [IsMarkovKernel κ] (s t : ℕ) :
    kernelPairwiseMixingDist κ (s + t) ≤
      kernelPairwiseMixingDist κ s * kernelPairwiseMixingDist κ t := by
  rw [kernelPairwiseMixingDist_eq_dobrushinCoeff_pow,
    kernelPairwiseMixingDist_eq_dobrushinCoeff_pow,
    kernelPairwiseMixingDist_eq_dobrushinCoeff_pow, pow_add]
  exact (ProbabilityTheory.dobrushinCoeff_comp_le (κ ^ t) (κ ^ s)).trans_eq (mul_comm _ _)

/-- **Cross-submultiplicativity of worst-case mixing distance**:
`kernelMixingDist κ π (s + t) ≤ kernelPairwiseMixingDist κ s * kernelMixingDist κ π t` for any
invariant probability measure `π`. -/
theorem kernelMixingDist_add_le_pairwise_mul (κ : Kernel S S) [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (s t : ℕ) :
    kernelMixingDist κ π (s + t) ≤
      kernelPairwiseMixingDist κ s * kernelMixingDist κ π t := by
  have hprod_nn : 0 ≤ kernelPairwiseMixingDist κ s * kernelMixingDist κ π t :=
    mul_nonneg (kernelPairwiseMixingDist_nonneg κ s) (kernelMixingDist_nonneg κ π t)
  refine (kernelMixingDist_le_iff κ π (s + t) hprod_nn).mpr fun x ↦ ?_
  have hpow : ((κ ^ (s + t)) x) = (κ ^ s : Kernel S S) ∘ₘ ((κ ^ t) x) := by
    rw [pow_add]; rfl
  have hinv : (κ ^ s : Kernel S S) ∘ₘ π = π := hπ.pow_comp s
  conv_lhs => rw [hpow, ← hinv]
  rw [ProbabilityTheory.probTvDist_def, kernelPairwiseMixingDist_eq_dobrushinCoeff_pow]
  have hcon := ProbabilityTheory.tvDist_comp_le_mul_dobrushinCoeff (κ ^ s)
    (μ := (κ ^ t) x) (μ' := π) (by simp)
  have hrow := probTvDist_pow_le_kernelMixingDist κ π t x
  rw [ProbabilityTheory.probTvDist_def] at hrow
  have hdob : 0 ≤ ProbabilityTheory.dobrushinCoeff (κ ^ s) := dobrushinCoeff_nonneg _
  nlinarith

/-- Pairwise mixing distance is at most twice the distance to stationarity:
`kernelPairwiseMixingDist κ t ≤ 2 * kernelMixingDist κ π t`. -/
theorem kernelPairwiseMixingDist_le_two_mul_kernelMixingDist (κ : Kernel S S)
    (π : Measure S) [IsFiniteMeasure π] (t : ℕ) :
    kernelPairwiseMixingDist κ t ≤ 2 * kernelMixingDist κ π t := by
  refine (kernelPairwiseMixingDist_le_iff κ t
    (mul_nonneg zero_le_two (kernelMixingDist_nonneg κ π t))).mpr fun x y ↦ ?_
  calc
    ProbabilityTheory.probTvDist ((κ ^ t) x) ((κ ^ t) y)
      ≤ ProbabilityTheory.probTvDist ((κ ^ t) x) π +
          ProbabilityTheory.probTvDist π ((κ ^ t) y) :=
        ProbabilityTheory.probTvDist_triangle _ _ _
    _ = ProbabilityTheory.probTvDist ((κ ^ t) x) π +
          ProbabilityTheory.probTvDist ((κ ^ t) y) π := by
        rw [ProbabilityTheory.probTvDist_comm π]
    _ ≤ kernelMixingDist κ π t + kernelMixingDist κ π t :=
        add_le_add (probTvDist_pow_le_kernelMixingDist κ π t x)
          (probTvDist_pow_le_kernelMixingDist κ π t y)
    _ = 2 * kernelMixingDist κ π t := by ring

/-- Factor-2 submultiplicativity of worst-case kernel mixing distance:
`kernelMixingDist κ π (s + t) ≤ 2 * kernelMixingDist κ π s * kernelMixingDist κ π t`. -/
theorem kernelMixingDist_add_le_two_mul (κ : Kernel S S) [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (s t : ℕ) :
    kernelMixingDist κ π (s + t) ≤
      2 * kernelMixingDist κ π s * kernelMixingDist κ π t :=
  (kernelMixingDist_add_le_pairwise_mul κ hπ s t).trans
    (mul_le_mul_of_nonneg_right
      (kernelPairwiseMixingDist_le_two_mul_kernelMixingDist κ π s)
      (kernelMixingDist_nonneg κ π t))

end FiniteKernelMixing

end MixingTimeBridge

section MatrixMixingReconciliation

variable {S : Type*} [Fintype S]

private lemma matrix_pow_nonneg [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (t : ℕ) : ∀ x y, 0 ≤ (P ^ t) x y := by
  induction t with
  | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ihm =>
    intro x y; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ihm x z) (hP z y)

/-- Exact reconciliation of `Matrix.maxTvDist` (from `FiniteMixing`) and
`ProbabilityTheory.mixingDist` (from `MixingMcDiarmid`). -/
theorem maxTvDist_eq_probMixingDist [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    P.maxTvDist π t = ProbabilityTheory.mixingDist P π t := by
  by_cases hS : Nonempty S
  · rw [Matrix.maxTvDist_eq_sup']
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun x _ ↦ ?_
      exact ProbabilityTheory.tvDistVec_pow_le_mixingDist P π t x
    · refine (ProbabilityTheory.mixingDist_le_iff
        (Finset.le_sup'_of_le _ (Finset.mem_univ hS.some)
          (ProbabilityTheory.tvDistVec_nonneg _ _))).mpr fun x ↦ ?_
      exact Finset.le_sup' (fun y : S ↦ ProbabilityTheory.tvDistVec ((P ^ t) y) π)
        (Finset.mem_univ x)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    rw [ProbabilityTheory.mixingDist_of_isEmpty, Matrix.maxTvDist_def]
    have hemp : {r : ℝ | ∃ ν : S → ℝ, IsProbDist ν ∧
        r = ProbabilityTheory.tvDistVec (ν ᵥ* P ^ t) π} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro ν hν
      exact absurd hν.nonempty hS
    rw [hemp, Real.sSup_empty]

/-- Exact reconciliation of `Matrix.mixingTime` and `ProbabilityTheory.mixingTime`. -/
theorem matrixMixingTime_eq_probMixingTime [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ)
    (ε : ℝ) :
    P.mixingTime π ε = ProbabilityTheory.mixingTime P π ε := by
  simp only [Matrix.mixingTime_def, ProbabilityTheory.mixingTime_def, maxTvDist_eq_probMixingDist]

section KernelMatrixMixingReconciliation

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- `ProbabilityTheory.mixingDist P π t` equals `kernelMixingDist` of the induced kernel and
discrete measure. -/
theorem mixingDist_eq_kernelMixingDist [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) (t : ℕ) :
    ProbabilityTheory.mixingDist P π t =
      kernelMixingDist (stochasticMatrixToKernel P) (probVecToMeasure π) t := by
  have hrow (x : S) : ProbabilityTheory.tvDistVec (fun y ↦ (P ^ t) x y) π =
      ProbabilityTheory.probTvDist (((stochasticMatrixToKernel P) ^ t) x) (probVecToMeasure π) := by
    rw [← matrixPow_toKernel_eq_iterComp hP t, stochasticMatrixToKernel_apply_eq_probVecToMeasure]
    exact tvDistVec_eq_probTvDist (fun y ↦ matrix_pow_nonneg hP t x y) hπ
  simp only [ProbabilityTheory.mixingDist_def, kernelMixingDist_def, hrow]

/-- `Matrix.maxTvDist P π t` equals `kernelMixingDist` of the induced kernel and discrete measure.
-/
theorem maxTvDist_eq_kernelMixingDist [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) (t : ℕ) :
    P.maxTvDist π t = kernelMixingDist (stochasticMatrixToKernel P) (probVecToMeasure π) t :=
  (maxTvDist_eq_probMixingDist P π t).trans (mixingDist_eq_kernelMixingDist hP hπ t)

/-- **Mixing-time unification (`Matrix.mixingTime` = `kernelMixingTime`)**: exact equality between
matrix mixing time and kernel mixing time for every entrywise nonnegative matrix `P` and
nonnegative reference vector `π`. -/
theorem matrixMixingTime_eq_kernelMixingTime [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) (ε : ℝ) :
    P.mixingTime π ε = kernelMixingTime (stochasticMatrixToKernel P) (probVecToMeasure π) ε := by
  simp only [Matrix.mixingTime_def, kernelMixingTime_def, maxTvDist_eq_kernelMixingDist hP hπ]

/-- Exact equality between `ProbabilityTheory.mixingTime` and `kernelMixingTime`. -/
theorem probMixingTime_eq_kernelMixingTime [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) (ε : ℝ) :
    ProbabilityTheory.mixingTime P π ε =
      kernelMixingTime (stochasticMatrixToKernel P) (probVecToMeasure π) ε := by
  rw [← matrixMixingTime_eq_probMixingTime, matrixMixingTime_eq_kernelMixingTime hP hπ]

/-- `ProbabilityTheory.pairwiseMixingDist P t` equals `kernelPairwiseMixingDist` of the induced
kernel. -/
theorem pairwiseMixingDist_eq_kernelPairwiseMixingDist [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (t : ℕ) :
    ProbabilityTheory.pairwiseMixingDist P t =
      kernelPairwiseMixingDist (stochasticMatrixToKernel P) t := by
  have hrow (x y : S) :
      ProbabilityTheory.tvDistVec (fun z ↦ (P ^ t) x z) (fun z ↦ (P ^ t) y z) =
      ProbabilityTheory.probTvDist
        (((stochasticMatrixToKernel P) ^ t) x) (((stochasticMatrixToKernel P) ^ t) y) := by
    rw [← matrixPow_toKernel_eq_iterComp hP t,
      stochasticMatrixToKernel_apply_eq_probVecToMeasure,
      stochasticMatrixToKernel_apply_eq_probVecToMeasure]
    exact tvDistVec_eq_probTvDist (fun z ↦ matrix_pow_nonneg hP t x z)
      (fun z ↦ matrix_pow_nonneg hP t y z)
  simp only [ProbabilityTheory.pairwiseMixingDist_def, kernelPairwiseMixingDist_def, hrow]

/-- Factor-2 submultiplicativity for `Matrix.maxTvDist` via the kernel bridge. -/
theorem maxTvDist_add_le_two_mul [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hπ_prob : IsProbDist π)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) (s t : ℕ) :
    P.maxTvDist π (s + t) ≤ 2 * P.maxTvDist π s * P.maxTvDist π t := by
  let _ := isMarkovKernel_stochasticMatrixToKernel hP
  let _ := isProbabilityMeasure_probVecToMeasure hπ_prob
  have hinv := (stationaryVec_iff_kernelInvariant hP.nonneg hπ_prob.nonneg).mp hπ_stat
  simp only [maxTvDist_eq_kernelMixingDist hP.nonneg hπ_prob.nonneg]
  exact kernelMixingDist_add_le_two_mul (stochasticMatrixToKernel P) hinv s t

end KernelMatrixMixingReconciliation

end MatrixMixingReconciliation

/-! ### 5. Dobrushin ergodicity coefficient TV contraction bridge -/

section DobrushinContractionBridge

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- On a finite state space, `ProbabilityTheory.dobrushinCoeff (stochasticMatrixToKernel P)` equals
the one-step pairwise mixing distance `ProbabilityTheory.pairwiseMixingDist P 1`. -/
theorem dobrushinCoeff_stochasticMatrixToKernel_eq_pairwiseMixingDist_one [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) :
    ProbabilityTheory.dobrushinCoeff (stochasticMatrixToKernel P) =
      ProbabilityTheory.pairwiseMixingDist P 1 := by
  let _ := isMarkovKernel_stochasticMatrixToKernel hP
  rw [pairwiseMixingDist_eq_kernelPairwiseMixingDist hP.nonneg 1,
    kernelPairwiseMixingDist_eq_dobrushinCoeff_pow, pow_one]

/-- On a nonempty finite state space, the kernel Dobrushin coefficient
`ProbabilityTheory.dobrushinCoeff (stochasticMatrixToKernel P)` coincides identically with the
matrix Dobrushin coefficient `Matrix.dobrushinCoeff P` from `DobrushinSpan`. -/
theorem dobrushinCoeff_stochasticMatrixToKernel_eq_matrix_dobrushinCoeff [Nonempty S]
    {P : Matrix S S ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) :
    ProbabilityTheory.dobrushinCoeff (stochasticMatrixToKernel P) = Matrix.dobrushinCoeff P := by
  let _ := isMarkovKernel_stochasticMatrixToKernel hP
  rw [Matrix.dobrushinCoeff_eq_sup']
  have hrow_eq (x y : S) :
      1 - ∑ z : S, min (P x z) (P y z) =
        ProbabilityTheory.probTvDist
          (stochasticMatrixToKernel P x) (stochasticMatrixToKernel P y) := by
    rw [← ProbabilityTheory.tvDistVec_eq_one_sub_sum_min (hP.row_sum x) (hP.row_sum y),
      stochasticMatrixToKernel_apply_eq_probVecToMeasure,
      stochasticMatrixToKernel_apply_eq_probVecToMeasure]
    exact tvDistVec_eq_probTvDist (hP.nonneg x) (hP.nonneg y)
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun xy : S × S ↦ 1 - ∑ z : S, min (P xy.1 z) (P xy.2 z)) := by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    refine le_trans ?_ (Finset.le_sup' (f := fun xy : S × S ↦
      1 - ∑ z : S, min (P xy.1 z) (P xy.2 z)) (Finset.mem_univ (x₀, x₀)))
    rw [hrow_eq]
    exact ProbabilityTheory.probTvDist_nonneg _ _
  refine le_antisymm ?_ ?_
  · refine (ProbabilityTheory.dobrushinCoeff_le_iff hsup_nn).mpr fun x y ↦ ?_
    have hle := Finset.le_sup' (f := fun xy : S × S ↦
      1 - ∑ z : S, min (P xy.1 z) (P xy.2 z)) (Finset.mem_univ (x, y))
    rw [hrow_eq, ProbabilityTheory.probTvDist_def] at hle
    linarith
  · refine Finset.sup'_le _ _ fun xy _ ↦ ?_
    rw [hrow_eq, ProbabilityTheory.probTvDist_def]
    linarith [ProbabilityTheory.tvDist_le_two_mul_dobrushinCoeff
      (stochasticMatrixToKernel P) xy.1 xy.2]

/-- **Dobrushin ergodicity coefficient TV contraction bridge**: for a row-stochastic matrix `P`
and nonnegative vectors `μ, ν : S → ℝ` of equal total mass, right multiplication contracts
`tvDistVec` by at least the kernel Dobrushin coefficient
`ProbabilityTheory.dobrushinCoeff (stochasticMatrixToKernel P)`. -/
theorem dobrushinCoeff_tv_contraction_bridge {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) {μ ν : S → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (hsum : ∑ x : S, μ x = ∑ x : S, ν x) :
    ProbabilityTheory.tvDistVec (μ ᵥ* P) (ν ᵥ* P) ≤
      ProbabilityTheory.dobrushinCoeff (stochasticMatrixToKernel P) *
        ProbabilityTheory.tvDistVec μ ν := by
  let _ := isMarkovKernel_stochasticMatrixToKernel hP
  let _ := isFiniteMeasure_probVecToMeasure μ
  let _ := isFiniteMeasure_probVecToMeasure ν
  have hμP_nn : ∀ y, 0 ≤ (μ ᵥ* P) y := fun y ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (hP.nonneg x y)
  have hνP_nn : ∀ y, 0 ≤ (ν ᵥ* P) y := fun y ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν x) (hP.nonneg x y)
  have huniv : probVecToMeasure μ Set.univ = probVecToMeasure ν Set.univ := by
    rw [probVecToMeasure_apply_univ, probVecToMeasure_apply_univ,
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hμ x),
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hν x), hsum]
  rw [tvDistVec_eq_probTvDist hμP_nn hνP_nn, tvDistVec_eq_probTvDist hμ hν,
    probVecToMeasure_vecMul hμ hP.nonneg, probVecToMeasure_vecMul hν hP.nonneg,
    ProbabilityTheory.probTvDist_def, ProbabilityTheory.probTvDist_def]
  have hcon := ProbabilityTheory.tvDist_comp_le_mul_dobrushinCoeff (stochasticMatrixToKernel P)
    (μ := probVecToMeasure μ) (μ' := probVecToMeasure ν) huniv
  change MeasureTheory.tvDist ((probVecToMeasure μ).bind (stochasticMatrixToKernel P))
      ((probVecToMeasure ν).bind (stochasticMatrixToKernel P)) ≤ _ at hcon
  linarith

/-- Dobrushin TV contraction stated directly with `Matrix.dobrushinCoeff P` on a nonempty finite
state space. -/
theorem matrix_dobrushinCoeff_tv_contraction [Nonempty S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) {μ ν : S → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (hsum : ∑ x : S, μ x = ∑ x : S, ν x) :
    ProbabilityTheory.tvDistVec (μ ᵥ* P) (ν ᵥ* P) ≤
      Matrix.dobrushinCoeff P * ProbabilityTheory.tvDistVec μ ν := by
  rw [← dobrushinCoeff_stochasticMatrixToKernel_eq_matrix_dobrushinCoeff hP]
  exact dobrushinCoeff_tv_contraction_bridge hP hμ hν hsum

/-- Multi-step Dobrushin TV contraction for `n`-th matrix powers `P ^ n`. -/
theorem dobrushinCoeff_tv_pow_contraction_bridge [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) {μ ν : S → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (hsum : ∑ x : S, μ x = ∑ x : S, ν x) (n : ℕ) :
    ProbabilityTheory.tvDistVec (μ ᵥ* P ^ n) (ν ᵥ* P ^ n) ≤
      ProbabilityTheory.dobrushinCoeff (stochasticMatrixToKernel P) ^ n *
        ProbabilityTheory.tvDistVec μ ν := by
  let _ := isMarkovKernel_stochasticMatrixToKernel hP
  have hPn : ProbabilityTheory.IsStochasticMatrix (P ^ n) := hP.pow n
  have hstep := dobrushinCoeff_tv_contraction_bridge hPn hμ hν hsum
  rw [matrixPow_toKernel_eq_iterComp hP.nonneg n] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right
    (ProbabilityTheory.dobrushinCoeff_pow_le (stochasticMatrixToKernel P) n)
    (ProbabilityTheory.tvDistVec_nonneg μ ν))

end DobrushinContractionBridge

/-! ### 6. Worked examples -/

section Examples

/-- The 2-state flip chain `Matrix.flipChainFinTwo` has matrix Dobrushin coefficient `1 / 2`. -/
theorem dobrushinCoeff_flipChainFinTwo :
    Matrix.dobrushinCoeff Matrix.flipChainFinTwo = 1 / 2 := by
  rw [Matrix.dobrushinCoeff_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun xy _ ↦ ?_
    rcases xy with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two, Matrix.flipChainFinTwo_apply]
  · refine le_trans ?_ (Finset.le_sup' (f := fun xy : Fin 2 × Fin 2 ↦
      1 - ∑ z : Fin 2, min (Matrix.flipChainFinTwo xy.1 z) (Matrix.flipChainFinTwo xy.2 z))
      (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
    norm_num [Fin.sum_univ_two, Matrix.flipChainFinTwo_apply]

/-- The Markov kernel induced by `Matrix.flipChainFinTwo` has Dobrushin coefficient `1 / 2`. -/
theorem dobrushinCoeff_stochasticMatrixToKernel_flipChainFinTwo :
    ProbabilityTheory.dobrushinCoeff (stochasticMatrixToKernel Matrix.flipChainFinTwo) = 1 / 2 :=
  (dobrushinCoeff_stochasticMatrixToKernel_eq_matrix_dobrushinCoeff
    Matrix.isStochasticMatrix_flipChainFinTwo).trans dobrushinCoeff_flipChainFinTwo

/-- Deterministic cyclic 3-state shift matrix `0 → 1 → 2 → 0` on `Fin 3`. -/
def cyclicShiftFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

/-- Definitional unfolding of `cyclicShiftFinThree`. -/
theorem cyclicShiftFinThree_def :
    cyclicShiftFinThree = Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `cyclicShiftFinThree`. -/
@[simp, grind =]
theorem cyclicShiftFinThree_apply (i j : Fin 3) :
    cyclicShiftFinThree i j = if j = i + 1 then 1 else 0 := by rfl

/-- `cyclicShiftFinThree` is a row-stochastic matrix. -/
theorem isStochasticMatrix_cyclicShiftFinThree :
    ProbabilityTheory.IsStochasticMatrix cyclicShiftFinThree := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cyclicShiftFinThree_apply]
  · fin_cases i <;> norm_num [Fin.sum_univ_three, cyclicShiftFinThree_apply]

/-- The uniform measure on `Fin 3` is invariant for
`stochasticMatrixToKernel cyclicShiftFinThree`. -/
theorem invariant_stochasticMatrixToKernel_cyclicShiftFinThree :
    (stochasticMatrixToKernel cyclicShiftFinThree).Invariant
      (probVecToMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ))) := by
  have hπ_nn : ∀ _ : Fin 3, (0 : ℝ) ≤ 1 / 3 := fun _ ↦ by norm_num
  have hstat : ProbabilityTheory.IsStationaryMeasure cyclicShiftFinThree
      (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
    rw [ProbabilityTheory.isStationaryMeasure_iff]
    ext j
    fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, cyclicShiftFinThree_apply]
  exact (stationaryVec_iff_kernelInvariant
    isStochasticMatrix_cyclicShiftFinThree.nonneg hπ_nn).mp hstat

/-- `stochasticMatrixToKernel cyclicShiftFinThree` is not reversible with respect to the uniform
measure on `Fin 3`. -/
theorem not_isReversible_stochasticMatrixToKernel_cyclicShiftFinThree :
    ¬ (stochasticMatrixToKernel cyclicShiftFinThree).IsReversible
      (probVecToMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ))) := by
  have hπ_nn : ∀ _ : Fin 3, (0 : ℝ) ≤ 1 / 3 := fun _ ↦ by norm_num
  have hnotrev : ¬ ProbabilityTheory.IsReversibleMeasure cyclicShiftFinThree
      (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
    intro hrev
    have h01 := hrev 0 1
    norm_num [cyclicShiftFinThree_apply] at h01
  exact fun h ↦ hnotrev
    ((detailedBalance_iff_kernelIsReversible
      isStochasticMatrix_cyclicShiftFinThree.nonneg hπ_nn).mpr h)

/-- `cyclicShiftFinThree` has matrix Dobrushin coefficient `1`. -/
theorem dobrushinCoeff_cyclicShiftFinThree :
    Matrix.dobrushinCoeff cyclicShiftFinThree = 1 := by
  rw [Matrix.dobrushinCoeff_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun xy _ ↦ ?_
    rcases xy with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_three, cyclicShiftFinThree_apply]
  · refine le_trans ?_ (Finset.le_sup' (f := fun xy : Fin 3 × Fin 3 ↦
      1 - ∑ z : Fin 3, min (cyclicShiftFinThree xy.1 z) (cyclicShiftFinThree xy.2 z))
      (Finset.mem_univ ((0 : Fin 3), (1 : Fin 3))))
    norm_num [Fin.sum_univ_three, cyclicShiftFinThree_apply]

/-- The Markov kernel induced by `cyclicShiftFinThree` has Dobrushin coefficient `1`. -/
theorem dobrushinCoeff_stochasticMatrixToKernel_cyclicShiftFinThree :
    ProbabilityTheory.dobrushinCoeff (stochasticMatrixToKernel cyclicShiftFinThree) = 1 :=
  (dobrushinCoeff_stochasticMatrixToKernel_eq_matrix_dobrushinCoeff
    isStochasticMatrix_cyclicShiftFinThree).trans dobrushinCoeff_cyclicShiftFinThree

end Examples

end ProbabilityTheory.MarkovKernelInterop
