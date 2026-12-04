module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Coding.SphereShaping.Basic
public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.PopoviciuVariance
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import PaperLib.InformationTheory.Entropy.Polymatroid
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rate Loss, Energy Dispersion Index, and Linear-Band Dispersion Bounds

This module develops multi-dimensional windowed energy sums, uniform codebook ensembles, shaping
rates, finite-length and unshaped rate losses, ensemble dispersion and kurtosis inequalities, and
linear-band Energy Dispersion Index (EDI) bounds for constrained sphere shaping:

1. **Multi-dimensional slot and windowed energies**: $d$-dimensional slot energy sums, $W$-slot
   sliding window energy sums, and exact prefix-energy telescoping on `ℕ → ℕ` and
   `Fin (d * m) → ℕ`.
2. **Uniform codebook ensemble, shaping rate, and rate loss**: uniform distribution on nonempty
   codebooks, coordinate-averaged 1D amplitude marginal, base-$2$ and dyadic shaping rates,
   nonnegativity of finite-length rate loss via entropic Han's inequality and concavity of
   `Real.negMulLog`, domination by unshaped rate loss, and vanishing rate loss for unshaped
   product codebooks.
3. **Ensemble expectation, variance, kurtosis, and EDI**: finite-ensemble central moments,
   kurtosis lower bound $1 \le \kappa_4(X)$ and equality characterization, and Popoviciu variance
   and EDI upper bounds via `ProbabilityTheory.finset_variance_le_sq_of_bounded`.
4. **Linear-band window oscillation and EDI bounds**: uniform $W$-slot oscillation bounds
   $\lvert G_{d,W,t}(w) - W K \rvert \le B_0 - A_0$ and ensemble variance and EDI suppression
   under linear slot-boundary energy bands.
5. **Concrete finite-alphabet witnesses**: explicit ESS, block-band, kurtosis, and
   Popoviciu-equality witnesses under standard Lean axioms.

## Main declarations

* `PaperLib.InformationTheory.SphereShaping.slotEnergy`,
  `PaperLib.InformationTheory.SphereShaping.windowSlotEnergy`,
  `PaperLib.InformationTheory.SphereShaping.finSlotEnergy`,
  `PaperLib.InformationTheory.SphereShaping.finWindowSlotEnergy`,
  `PaperLib.InformationTheory.SphereShaping.slotEnergy_add_partialEnergy`,
  `PaperLib.InformationTheory.SphereShaping.windowSlotEnergy_add_partialEnergy`,
  `PaperLib.InformationTheory.SphereShaping.finSlotEnergy_add_finPartialEnergy`,
  `PaperLib.InformationTheory.SphereShaping.finWindowSlotEnergy_add_finPartialEnergy`.
* `PaperLib.InformationTheory.SphereShaping.codebookUniformPMF`,
  `PaperLib.InformationTheory.SphereShaping.marginalAmplitudePMF`,
  `PaperLib.InformationTheory.SphereShaping.marginalAmplitudeFinsetPMF`,
  `PaperLib.InformationTheory.SphereShaping.toReal_pmfShannonEntropy_marginalAmplitudePMF`.
* `PaperLib.InformationTheory.SphereShaping.shapingRate`,
  `PaperLib.InformationTheory.SphereShaping.dyadicShapingRate`,
  `PaperLib.InformationTheory.SphereShaping.dyadicShapingRate_le_shapingRate`,
  `PaperLib.InformationTheory.SphereShaping.shapingRate_sub_inv_lt_dyadicShapingRate`,
  `PaperLib.InformationTheory.SphereShaping.finiteLengthRateLoss`,
  `PaperLib.InformationTheory.SphereShaping.unshapedRateLoss`,
  `PaperLib.InformationTheory.SphereShaping.finiteLengthRateLoss_nonneg`,
  `PaperLib.InformationTheory.SphereShaping.finiteLengthRateLoss_le_unshapedRateLoss`,
  `PaperLib.InformationTheory.SphereShaping.finiteLengthRateLoss_energyShapedCodebook_true`.
* `PaperLib.InformationTheory.SphereShaping.finsetExpectation`,
  `PaperLib.InformationTheory.SphereShaping.finsetVariance`,
  `PaperLib.InformationTheory.SphereShaping.finsetFourthCentralMoment`,
  `PaperLib.InformationTheory.SphereShaping.finsetKurtosis`,
  `PaperLib.InformationTheory.SphereShaping.finsetDispersionIndex`,
  `PaperLib.InformationTheory.SphereShaping.one_le_finsetKurtosis`,
  `PaperLib.InformationTheory.SphereShaping.finsetKurtosis_eq_one_iff`,
  `PaperLib.InformationTheory.SphereShaping.finsetVariance_le_sq_of_bounded`,
  `PaperLib.InformationTheory.SphereShaping.finsetDispersionIndex_le_of_bounded`.
* `PaperLib.InformationTheory.SphereShaping.finWindowSlotEnergy_mem_Icc_of_linearBand`,
  `PaperLib.InformationTheory.SphereShaping.windowEnergy_variance_and_edi_le_of_linearBand`,
  `PaperLib.InformationTheory.SphereShaping.windowEnergy_edi_le_div_of_linearBand`,
  `PaperLib.InformationTheory.SphereShaping.blockBandCodebook_windowEnergy_variance_and_edi_le`.
-/

public section

open InformationTheory

namespace PaperLib.InformationTheory.SphereShaping

/-! ### 1. Multi-Dimensional Slot Energies and Windowed Energy Sums -/

section SlotEnergy

/-- Squared-amplitude energy `∑ r ∈ Finset.range d, (w (j * d + r)) ^ 2` of the `j`-th
`d`-dimensional slot along `w : ℕ → ℕ`. -/
def slotEnergy (d : ℕ) (w : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ r ∈ Finset.range d, (w (j * d + r)) ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.slotEnergy`. -/
theorem slotEnergy_def (d : ℕ) (w : ℕ → ℕ) (j : ℕ) :
    slotEnergy d w j = ∑ r ∈ Finset.range d, (w (j * d + r)) ^ 2 := by rfl

/-- For slot dimension `d = 0`, every slot energy vanishes. -/
@[simp, grind =]
theorem slotEnergy_zero (w : ℕ → ℕ) (j : ℕ) : slotEnergy 0 w j = 0 := by simp [slotEnergy_def]

/-- One-step slot-dimension recurrence for `slotEnergy`. -/
theorem slotEnergy_succ (d : ℕ) (w : ℕ → ℕ) (j : ℕ) :
    slotEnergy (d + 1) w j =
      (∑ r ∈ Finset.range d, (w (j * (d + 1) + r)) ^ 2) + (w (j * (d + 1) + d)) ^ 2 := by
  rw [slotEnergy_def, Finset.sum_range_succ]

private lemma partialEnergy_add (w : ℕ → ℕ) (a b : ℕ) :
    partialEnergy w (a + b) = partialEnergy w a + ∑ r ∈ Finset.range b, (w (a + r)) ^ 2 := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, partialEnergy_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Exact prefix-energy decomposition of a single `d`-dimensional slot:
`slotEnergy d w j + partialEnergy w (j * d) = partialEnergy w ((j + 1) * d)`. -/
theorem slotEnergy_add_partialEnergy (d : ℕ) (w : ℕ → ℕ) (j : ℕ) :
    slotEnergy d w j + partialEnergy w (j * d) = partialEnergy w ((j + 1) * d) := by
  rw [show (j + 1) * d = j * d + d by ring, partialEnergy_add, slotEnergy_def, add_comm]

/-- `W`-slot sliding window energy sum `∑ j ∈ Finset.range W, slotEnergy d w (t + j)` starting at
slot index `t` along `w : ℕ → ℕ`. -/
def windowSlotEnergy (d W : ℕ) (w : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range W, slotEnergy d w (t + j)

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.windowSlotEnergy`. -/
theorem windowSlotEnergy_def (d W : ℕ) (w : ℕ → ℕ) (t : ℕ) :
    windowSlotEnergy d W w t = ∑ j ∈ Finset.range W, slotEnergy d w (t + j) := by rfl

/-- A zero-length window has energy `0`. -/
@[simp, grind =]
theorem windowSlotEnergy_zero (d : ℕ) (w : ℕ → ℕ) (t : ℕ) : windowSlotEnergy d 0 w t = 0 := by
  simp [windowSlotEnergy_def]

/-- A single-slot window equals the corresponding slot energy. -/
@[simp, grind =]
theorem windowSlotEnergy_one (d : ℕ) (w : ℕ → ℕ) (t : ℕ) :
    windowSlotEnergy d 1 w t = slotEnergy d w t := by simp [windowSlotEnergy_def]

/-- Window-length recurrence for `windowSlotEnergy`. -/
theorem windowSlotEnergy_succ (d W : ℕ) (w : ℕ → ℕ) (t : ℕ) :
    windowSlotEnergy d (W + 1) w t = windowSlotEnergy d W w t + slotEnergy d w (t + W) := by
  rw [windowSlotEnergy_def, Finset.sum_range_succ, windowSlotEnergy_def]

/-- Exact telescoping identity for `windowSlotEnergy`:
`windowSlotEnergy d W w t + partialEnergy w (t * d) = partialEnergy w ((t + W) * d)`. -/
theorem windowSlotEnergy_add_partialEnergy (d W : ℕ) (w : ℕ → ℕ) (t : ℕ) :
    windowSlotEnergy d W w t + partialEnergy w (t * d) = partialEnergy w ((t + W) * d) := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [windowSlotEnergy_succ, add_right_comm, ih, add_comm, slotEnergy_add_partialEnergy,
      add_assoc]

/-- Squared-amplitude energy of the `j`-th `d`-dimensional slot of a finite sequence
`w : Fin (d * m) → ℕ`. -/
def finSlotEnergy {d m : ℕ} (w : Fin (d * m) → ℕ) (j : Fin m) : ℕ :=
  ∑ r : Fin d, (w ⟨(j : ℕ) * d + (r : ℕ), by
    calc (j : ℕ) * d + (r : ℕ) < (j : ℕ) * d + d := Nat.add_lt_add_left r.isLt _
      _ = ((j : ℕ) + 1) * d := by ring
      _ ≤ m * d := Nat.mul_le_mul_right d j.isLt
      _ = d * m := Nat.mul_comm m d⟩) ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.finSlotEnergy`. -/
theorem finSlotEnergy_def {d m : ℕ} (w : Fin (d * m) → ℕ) (j : Fin m) :
    finSlotEnergy w j =
      ∑ r : Fin d, (w ⟨(j : ℕ) * d + (r : ℕ), by
        calc (j : ℕ) * d + (r : ℕ) < (j : ℕ) * d + d := Nat.add_lt_add_left r.isLt _
          _ = ((j : ℕ) + 1) * d := by ring
          _ ≤ m * d := Nat.mul_le_mul_right d j.isLt
          _ = d * m := Nat.mul_comm m d⟩) ^ 2 := by rfl

/-- Bridge identifying `finSlotEnergy w j` with `slotEnergy d` of the zero-extended sequence. -/
theorem finSlotEnergy_eq_slotEnergy {d m : ℕ} (w : Fin (d * m) → ℕ) (j : Fin m) :
    finSlotEnergy w j =
      slotEnergy d (fun k ↦ if h : k < d * m then w ⟨k, h⟩ else 0) j := by
  rw [finSlotEnergy_def, slotEnergy_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr : (j : ℕ) * d + (r : ℕ) < d * m := by
    calc (j : ℕ) * d + (r : ℕ) < (j : ℕ) * d + d := Nat.add_lt_add_left r.isLt _
      _ = ((j : ℕ) + 1) * d := by ring
      _ ≤ m * d := Nat.mul_le_mul_right d j.isLt
      _ = d * m := Nat.mul_comm m d
  simp [hr]

private lemma finPartialEnergy_eq_partialEnergy_extend {N : ℕ} (w : Fin N → ℕ) (n : ℕ) :
    finPartialEnergy w n =
      partialEnergy (fun k ↦ if h : k < N then w ⟨k, h⟩ else 0) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [finPartialEnergy_succ_eq_ite, partialEnergy_succ, ih]; split_ifs <;> simp

/-- Exact prefix-energy decomposition of a single `d`-dimensional slot on `Fin (d * m) → ℕ`. -/
theorem finSlotEnergy_add_finPartialEnergy {d m : ℕ} (w : Fin (d * m) → ℕ) (j : Fin m) :
    finSlotEnergy w j + finPartialEnergy w ((j : ℕ) * d) =
      finPartialEnergy w (((j : ℕ) + 1) * d) := by
  rw [finSlotEnergy_eq_slotEnergy, finPartialEnergy_eq_partialEnergy_extend,
    finPartialEnergy_eq_partialEnergy_extend]
  exact slotEnergy_add_partialEnergy d _ j

/-- `W`-slot sliding window energy sum starting at slot index `t` for `w : Fin (d * m) → ℕ`,
clamping out-of-range slots (`t + j ≥ m`) to `0`. -/
def finWindowSlotEnergy {d m : ℕ} (W : ℕ) (w : Fin (d * m) → ℕ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range W, if h : t + j < m then finSlotEnergy w ⟨t + j, h⟩ else 0

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.finWindowSlotEnergy`. -/
theorem finWindowSlotEnergy_def {d m : ℕ} (W : ℕ) (w : Fin (d * m) → ℕ) (t : ℕ) :
    finWindowSlotEnergy W w t =
      ∑ j ∈ Finset.range W, if h : t + j < m then finSlotEnergy w ⟨t + j, h⟩ else 0 := by rfl

/-- For `W = 0`, `finWindowSlotEnergy 0 w t` equals `0`. -/
@[simp, grind =]
theorem finWindowSlotEnergy_zero {d m : ℕ} (w : Fin (d * m) → ℕ) (t : ℕ) :
    finWindowSlotEnergy 0 w t = 0 := by simp [finWindowSlotEnergy_def]

/-- Unconditional window-length recurrence for `finWindowSlotEnergy`. -/
theorem finWindowSlotEnergy_succ {d m : ℕ} (W : ℕ) (w : Fin (d * m) → ℕ) (t : ℕ) :
    finWindowSlotEnergy (W + 1) w t =
      finWindowSlotEnergy W w t + if h : t + W < m then finSlotEnergy w ⟨t + W, h⟩ else 0 := by
  rw [finWindowSlotEnergy_def, Finset.sum_range_succ, finWindowSlotEnergy_def]

/-- In-range window-length recurrence for `finWindowSlotEnergy` when `t + W < m`. -/
theorem finWindowSlotEnergy_succ_of_lt {d m W : ℕ} (w : Fin (d * m) → ℕ) {t : ℕ}
    (h : t + W < m) :
    finWindowSlotEnergy (W + 1) w t = finWindowSlotEnergy W w t + finSlotEnergy w ⟨t + W, h⟩ := by
  rw [finWindowSlotEnergy_succ, dite_eq_left h]

/-- Unclamped slot-sum formula for `finWindowSlotEnergy` when `t + W ≤ m`. -/
theorem finWindowSlotEnergy_eq_sum_of_le {d m W : ℕ} (w : Fin (d * m) → ℕ) {t : ℕ}
    (htW : t + W ≤ m) :
    finWindowSlotEnergy W w t = ∑ j : Fin W, finSlotEnergy w ⟨t + (j : ℕ), by omega⟩ := by
  rw [finWindowSlotEnergy_def, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ dite_eq_left (by omega)

/-- Bridge identifying `finWindowSlotEnergy W w t` with `windowSlotEnergy d W` of the
zero-extended sequence. -/
theorem finWindowSlotEnergy_eq_windowSlotEnergy {d m : ℕ} (W : ℕ)
    (w : Fin (d * m) → ℕ) (t : ℕ) :
    finWindowSlotEnergy W w t =
      windowSlotEnergy d W (fun k ↦ if h : k < d * m then w ⟨k, h⟩ else 0) t := by
  rw [finWindowSlotEnergy_def, windowSlotEnergy_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · exact finSlotEnergy_eq_slotEnergy w ⟨t + j, hj⟩
  · rw [slotEnergy_def]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    have hge : d * m ≤ (t + j) * d + r := by
      calc d * m = m * d := Nat.mul_comm d m
        _ ≤ (t + j) * d := Nat.mul_le_mul_right d (Nat.le_of_not_lt hj)
        _ ≤ (t + j) * d + r := Nat.le_add_right _ _
    simp [Nat.not_lt.mpr hge]

/-- Exact telescoping identity for `finWindowSlotEnergy`: whenever `t + W ≤ m`,
`finWindowSlotEnergy W w t + finPartialEnergy w (t * d) = finPartialEnergy w ((t + W) * d)`. -/
theorem finWindowSlotEnergy_add_finPartialEnergy {d m W : ℕ} (w : Fin (d * m) → ℕ)
    {t : ℕ} (htW : t + W ≤ m) :
    finWindowSlotEnergy W w t + finPartialEnergy w (t * d) =
      finPartialEnergy w ((t + W) * d) := by
  induction W with
  | zero => simp
  | succ W ih =>
    have hlt : t + W < m := by omega
    rw [finWindowSlotEnergy_succ_of_lt w hlt, add_right_comm, ih (by omega), add_comm,
      finSlotEnergy_add_finPartialEnergy w ⟨t + W, hlt⟩, add_assoc]

end SlotEnergy

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### 2. Uniform Codebook Ensemble, Marginal 1D Law, Shaping Rate, and Rate Loss -/

section RateLoss

/-- Uniform probability mass function on a nonempty finite codebook `C : Finset (Fin N → ℕ)`. -/
def codebookUniformPMF {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty) : PMF C :=
  @PMF.uniformFintype ↥C inferInstance hC.coe_sort

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.codebookUniformPMF`. -/
theorem codebookUniformPMF_def {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty) :
    codebookUniformPMF C hC = @PMF.uniformFintype ↥C inferInstance hC.coe_sort := by rfl

/-- Pointwise mass `(C.card : ℝ≥0∞)⁻¹` assigned to each codeword by `codebookUniformPMF`. -/
@[simp, grind =]
theorem codebookUniformPMF_apply {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty) (w : C) :
    codebookUniformPMF C hC w = (C.card : ℝ≥0∞)⁻¹ := by
  have _ : Nonempty ↥C := hC.coe_sort
  rw [codebookUniformPMF_def]
  change PMF.uniformFintype ↥C w = (C.card : ℝ≥0∞)⁻¹
  rw [PMF.uniformFintype_apply, Fintype.card_coe]

/-- Real-valued pointwise mass `(C.card : ℝ)⁻¹` of `codebookUniformPMF C hC`. -/
@[grind =]
theorem toReal_codebookUniformPMF_apply {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (w : C) :
    (codebookUniformPMF C hC w).toReal = (C.card : ℝ)⁻¹ := by
  rw [codebookUniformPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma pmfShannonEntropyReal_codebookUniformPMF {N : ℕ} (C : Finset (Fin N → ℕ))
    (hC : C.Nonempty) :
    pmfShannonEntropyReal (codebookUniformPMF C hC) = Real.log C.card := by
  have _ : Nonempty ↥C := hC.coe_sort
  have hu : codebookUniformPMF C hC = PMF.uniformFintype ↥C := by rfl
  rw [hu, (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype ↥C)).mpr rfl,
    Fintype.card_coe]

/-- Marginal 1D symbol amplitude distribution on `ℕ` obtained as the uniform average over
coordinates `k : Fin N` of the pushforward of `codebookUniformPMF C hC` along `w ↦ w.1 k`. -/
def marginalAmplitudePMF {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) : PMF ℕ :=
  (@PMF.uniformFintype (Fin N) inferInstance ⟨⟨0, hN⟩⟩).bind fun k ↦
    (codebookUniformPMF C hC).map fun w ↦ w.1 k

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.marginalAmplitudePMF`. -/
theorem marginalAmplitudePMF_def {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) :
    marginalAmplitudePMF C hC hN =
      (@PMF.uniformFintype (Fin N) inferInstance ⟨⟨0, hN⟩⟩).bind fun k ↦
        (codebookUniformPMF C hC).map fun w ↦ w.1 k := by rfl

/-- Coordinate-average evaluation formula for `marginalAmplitudePMF`. -/
theorem marginalAmplitudePMF_apply {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) (a : ℕ) :
    marginalAmplitudePMF C hC hN a =
      ∑ k : Fin N, (N : ℝ≥0∞)⁻¹ * ((codebookUniformPMF C hC).map (fun w ↦ w.1 k) a) := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [marginalAmplitudePMF_def, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change PMF.uniformFintype (Fin N) k * _ = _
  rw [PMF.uniformFintype_apply, Fintype.card_fin]

/-- Explicit real-valued empirical frequency formula for `marginalAmplitudePMF`. -/
theorem toReal_marginalAmplitudePMF_apply {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) (a : ℕ) :
    (marginalAmplitudePMF C hC hN a).toReal =
      (∑ w ∈ C, ∑ k : Fin N, if w k = a then (1 : ℝ) else 0) / (N * C.card : ℝ) := by
  classical
  let cnt : ℕ := ∑ w ∈ C, ∑ k : Fin N, if w k = a then 1 else 0
  have hcoord : ∀ k : Fin N,
      (codebookUniformPMF C hC).map (fun w ↦ w.1 k) a =
        (∑ w ∈ C, if w k = a then (1 : ℝ≥0∞) else 0) * (C.card : ℝ≥0∞)⁻¹ := fun k ↦ by
    rw [PMF.map_apply, tsum_fintype]
    refine (Finset.sum_congr rfl (g := fun w : C ↦
      (if w.1 k = a then (1 : ℝ≥0∞) else 0) * (C.card : ℝ≥0∞)⁻¹) fun w _ ↦ ?_).trans ?_
    · by_cases hw : a = w.1 k
      · simp only [ite_eq_left hw, ite_eq_left hw.symm, codebookUniformPMF_apply, one_mul]
      · simp only [ite_eq_right hw, ite_eq_right (Ne.symm hw), zero_mul]
    · rw [← Finset.sum_mul, Finset.sum_coe_sort C (fun w ↦ if w k = a then (1 : ℝ≥0∞) else 0)]
  have henn : marginalAmplitudePMF C hC hN a =
      (cnt : ℝ≥0∞) * ((N : ℝ≥0∞) * C.card)⁻¹ := by
    rw [marginalAmplitudePMF_apply]
    simp_rw [hcoord]
    have hterm : ∀ k : Fin N,
        (N : ℝ≥0∞)⁻¹ * ((∑ w ∈ C, if w k = a then (1 : ℝ≥0∞) else 0) * (C.card : ℝ≥0∞)⁻¹) =
          (∑ w ∈ C, if w k = a then (1 : ℝ≥0∞) else 0) * ((N : ℝ≥0∞) * C.card)⁻¹ := fun k ↦ by
      rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hN.ne'))
        (Or.inl (ENNReal.natCast_ne_top N))]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    simp [cnt]
  rw [henn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
  congr 1
  simp [cnt]

/-- Restriction of the marginal 1D amplitude law of `C` to any finite alphabet `A : Finset ℕ`
containing all coordinates of codewords in `C`. -/
def marginalAmplitudeFinsetPMF {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) (A : Finset ℕ) (hCA : ∀ w ∈ C, ∀ k, w k ∈ A) : PMF A :=
  (@PMF.uniformFintype (Fin N) inferInstance ⟨⟨0, hN⟩⟩).bind fun k ↦
    (codebookUniformPMF C hC).map fun w ↦ ⟨w.1 k, hCA w.1 w.2 k⟩

/-- Definitional unfolding of
`PaperLib.InformationTheory.SphereShaping.marginalAmplitudeFinsetPMF`. -/
theorem marginalAmplitudeFinsetPMF_def {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) (A : Finset ℕ) (hCA : ∀ w ∈ C, ∀ k, w k ∈ A) :
    marginalAmplitudeFinsetPMF C hC hN A hCA =
      (@PMF.uniformFintype (Fin N) inferInstance ⟨⟨0, hN⟩⟩).bind fun k ↦
        (codebookUniformPMF C hC).map fun w ↦ ⟨w.1 k, hCA w.1 w.2 k⟩ := by rfl

/-- Pointwise evaluation of `marginalAmplitudeFinsetPMF`. -/
@[simp, grind =]
theorem marginalAmplitudeFinsetPMF_apply {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) (A : Finset ℕ) (hCA : ∀ w ∈ C, ∀ k, w k ∈ A) (a : A) :
    marginalAmplitudeFinsetPMF C hC hN A hCA a =
      ∑ k : Fin N, (N : ℝ≥0∞)⁻¹ *
        ((codebookUniformPMF C hC).map (fun w ↦ (⟨w.1 k, hCA w.1 w.2 k⟩ : A)) a) := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [marginalAmplitudeFinsetPMF_def, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change PMF.uniformFintype (Fin N) k * _ = _
  rw [PMF.uniformFintype_apply, Fintype.card_fin]

/-- Real-valued coordinate-average formula for `marginalAmplitudeFinsetPMF`. -/
theorem toReal_marginalAmplitudeFinsetPMF_apply {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) (A : Finset ℕ) (hCA : ∀ w ∈ C, ∀ k, w k ∈ A) (a : A) :
    (marginalAmplitudeFinsetPMF C hC hN A hCA a).toReal =
      ∑ k : Fin N, (N : ℝ)⁻¹ *
        (((codebookUniformPMF C hC).map (fun w ↦ (⟨w.1 k, hCA w.1 w.2 k⟩ : A)) a)).toReal := by
  have hinv_ne : (N : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN.ne')
  rw [marginalAmplitudeFinsetPMF_apply, ENNReal.toReal_sum fun k _ ↦
    ENNReal.mul_ne_top hinv_ne (PMF.apply_ne_top _ a)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Pushing `marginalAmplitudeFinsetPMF` forward along `Subtype.val : A → ℕ` recovers
`marginalAmplitudePMF`. -/
theorem map_subtypeVal_marginalAmplitudeFinsetPMF {N : ℕ} (C : Finset (Fin N → ℕ))
    (hC : C.Nonempty) (hN : 0 < N) (A : Finset ℕ) (hCA : ∀ w ∈ C, ∀ k, w k ∈ A) :
    (marginalAmplitudeFinsetPMF C hC hN A hCA).map Subtype.val = marginalAmplitudePMF C hC hN := by
  rw [marginalAmplitudeFinsetPMF_def, marginalAmplitudePMF_def, PMF.map_bind]
  congr 1; ext k a; rw [PMF.map_comp]; rfl

/-- Bridge equating `(pmfShannonEntropy (marginalAmplitudePMF C hC hN)).toReal` with the finite-type
real Shannon entropy `pmfShannonEntropyReal` on any alphabet `A : Finset ℕ` containing all
coordinates of codewords in `C`. -/
theorem toReal_pmfShannonEntropy_marginalAmplitudePMF {N : ℕ} (C : Finset (Fin N → ℕ))
    (hC : C.Nonempty) (hN : 0 < N) {A : Finset ℕ} (hCA : ∀ w ∈ C, ∀ k, w k ∈ A) :
    (pmfShannonEntropy (marginalAmplitudePMF C hC hN)).toReal =
      pmfShannonEntropyReal (marginalAmplitudeFinsetPMF C hC hN A hCA) := by
  let p := marginalAmplitudePMF C hC hN
  let q := marginalAmplitudeFinsetPMF C hC hN A hCA
  have hp_eq : p = q.map Subtype.val :=
    (map_subtypeVal_marginalAmplitudeFinsetPMF C hC hN A hCA).symm
  have hp_zero : ∀ y ∉ A, p y = 0 := fun y hy ↦ by
    rw [hp_eq, PMF.map_apply]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    simp [show y ≠ x.1 from fun h ↦ hy (h ▸ x.2)]
  have hp_val : ∀ x : A, p x.1 = q x := fun x ↦ by
    rw [hp_eq, PMF.map_apply, tsum_eq_single x]
    · simp
    · intro x' hx'; simp [show (x : ℕ) ≠ x'.1 from fun h ↦ hx' (Subtype.ext h.symm)]
  have hsum : pmfShannonEntropy p = pmfShannonEntropy q := by
    rw [pmfShannonEntropy_def, tsum_eq_sum (s := A) fun y hy ↦ by simp [hp_zero y hy],
      ← Finset.sum_coe_sort A (fun y ↦ ENNReal.ofReal (-(p y).toReal * Real.log (p y).toReal)),
      pmfShannonEntropy_def, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hp_val x]
  rw [hsum, toReal_pmfShannonEntropy]

/-- Shaping rate `Real.logb 2 C.card / N` (in bits per 1D symbol) of `C : Finset (Fin N → ℕ)`. -/
def shapingRate {N : ℕ} (C : Finset (Fin N → ℕ)) : ℝ := Real.logb 2 C.card / N

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.shapingRate`. -/
theorem shapingRate_def {N : ℕ} (C : Finset (Fin N → ℕ)) :
    shapingRate C = Real.logb 2 C.card / N := by rfl

/-- At block length `N = 0`, `shapingRate` evaluates to `0`. -/
@[simp, grind =]
theorem shapingRate_zero_length (C : Finset (Fin 0 → ℕ)) : shapingRate C = 0 := by
  simp [shapingRate_def]

/-- The empty codebook has shaping rate `0`. -/
@[simp, grind =]
theorem shapingRate_empty {N : ℕ} : shapingRate (∅ : Finset (Fin N → ℕ)) = 0 := by
  simp [shapingRate_def]

/-- Shaping rate is always nonnegative. -/
theorem shapingRate_nonneg {N : ℕ} (C : Finset (Fin N → ℕ)) : 0 ≤ shapingRate C := by
  rw [shapingRate_def, ← Real.log_div_log]
  have hlog : 0 ≤ Real.log C.card := by
    rcases eq_or_ne C.card 0 with h0 | hne
    · simp [h0]
    · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne))
  exact div_nonneg (div_nonneg hlog (Real.log_nonneg one_le_two)) (Nat.cast_nonneg N)

/-- Subset monotonicity of `shapingRate`: `C₁ ⊆ C₂ → shapingRate C₁ ≤ shapingRate C₂`. -/
theorem shapingRate_le_of_subset {N : ℕ} {C₁ C₂ : Finset (Fin N → ℕ)} (hsub : C₁ ⊆ C₂) :
    shapingRate C₁ ≤ shapingRate C₂ := by
  rcases C₁.eq_empty_or_nonempty with rfl | hC₁
  · rw [shapingRate_empty]; exact shapingRate_nonneg C₂
  · rw [shapingRate_def, shapingRate_def]
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le one_lt_two
      (Nat.cast_pos.mpr hC₁.card_pos) (Nat.cast_le.mpr (Finset.card_le_card hsub)))
      (Nat.cast_nonneg N)

/-- Maximal dyadic shaping rate `(Nat.log 2 C.card : ℝ) / N` (in bits per 1D symbol). -/
def dyadicShapingRate {N : ℕ} (C : Finset (Fin N → ℕ)) : ℝ := (Nat.log 2 C.card : ℝ) / N

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.dyadicShapingRate`. -/
theorem dyadicShapingRate_def {N : ℕ} (C : Finset (Fin N → ℕ)) :
    dyadicShapingRate C = (Nat.log 2 C.card : ℝ) / N := by rfl

/-- At block length `N = 0`, `dyadicShapingRate` evaluates to `0`. -/
@[simp, grind =]
theorem dyadicShapingRate_zero_length (C : Finset (Fin 0 → ℕ)) : dyadicShapingRate C = 0 := by
  simp [dyadicShapingRate_def]

/-- The empty codebook has dyadic shaping rate `0`. -/
@[simp, grind =]
theorem dyadicShapingRate_empty {N : ℕ} : dyadicShapingRate (∅ : Finset (Fin N → ℕ)) = 0 := by
  simp [dyadicShapingRate_def]

/-- Dyadic shaping rate is always nonnegative. -/
theorem dyadicShapingRate_nonneg {N : ℕ} (C : Finset (Fin N → ℕ)) : 0 ≤ dyadicShapingRate C := by
  rw [dyadicShapingRate_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N)

/-- Dyadic shaping rate is at most the real-valued shaping rate:
`dyadicShapingRate C ≤ shapingRate C`. -/
theorem dyadicShapingRate_le_shapingRate {N : ℕ} (C : Finset (Fin N → ℕ)) :
    dyadicShapingRate C ≤ shapingRate C := by
  rcases eq_or_ne C.card 0 with h0 | hne
  · simp [dyadicShapingRate_def, shapingRate_def, h0]
  · rw [dyadicShapingRate_def, shapingRate_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    rw [Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)),
      Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hne

/-- Dyadic shaping rate approximates `shapingRate C` within `1 / N`:
`shapingRate C - 1 / N < dyadicShapingRate C` for nonempty `C` and `0 < N`. -/
theorem shapingRate_sub_inv_lt_dyadicShapingRate {N : ℕ} {C : Finset (Fin N → ℕ)}
    (hC : C.Nonempty) (hN : 0 < N) :
    shapingRate C - 1 / N < dyadicShapingRate C := by
  rw [shapingRate_def, dyadicShapingRate_def, ← sub_div, div_lt_div_iff_of_pos_right
    (Nat.cast_pos.mpr hN)]
  have hlt : (C.card : ℝ) < (2 : ℝ) ^ ((Nat.log 2 C.card + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two C.card
  have hlogb : Real.logb 2 C.card < (Nat.log 2 C.card : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (Real.logb_lt_iff_lt_rpow one_lt_two (Nat.cast_pos.mpr hC.card_pos)).mpr hlt
  linarith

/-- Finite-length rate loss `H_2(marginalAmplitudePMF C hC hN) - shapingRate C` (in bits per
1D symbol) of a nonempty codebook `C : Finset (Fin N → ℕ)` with `0 < N`. -/
def finiteLengthRateLoss {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty) (hN : 0 < N) : ℝ :=
  (pmfShannonEntropy (marginalAmplitudePMF C hC hN)).toReal / Real.log 2 - shapingRate C

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.finiteLengthRateLoss`. -/
theorem finiteLengthRateLoss_def {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) :
    finiteLengthRateLoss C hC hN =
      (pmfShannonEntropy (marginalAmplitudePMF C hC hN)).toReal / Real.log 2 - shapingRate C := by
    rfl

/-- Finite-type `pmfShannonEntropyReal` formula for `finiteLengthRateLoss` over any finite alphabet
`A : Finset ℕ` containing all coordinates of codewords in `C`. -/
theorem finiteLengthRateLoss_eq_pmfShannonEntropyReal {N : ℕ} (C : Finset (Fin N → ℕ))
    (hC : C.Nonempty) (hN : 0 < N) {A : Finset ℕ} (hCA : ∀ w ∈ C, ∀ k, w k ∈ A) :
    finiteLengthRateLoss C hC hN =
      pmfShannonEntropyReal (marginalAmplitudeFinsetPMF C hC hN A hCA) / Real.log 2 -
        shapingRate C := by
  rw [finiteLengthRateLoss_def, toReal_pmfShannonEntropy_marginalAmplitudePMF C hC hN hCA]

/-- Explicit finite-sum formula for `finiteLengthRateLoss` over any alphabet `A : Finset ℕ`
containing all coordinates of codewords in `C`. -/
theorem finiteLengthRateLoss_eq_sum {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) {A : Finset ℕ} (hCA : ∀ w ∈ C, ∀ k, w k ∈ A) :
    finiteLengthRateLoss C hC hN =
      (∑ a ∈ A, Real.negMulLog ((marginalAmplitudePMF C hC hN a).toReal)) / Real.log 2 -
        shapingRate C := by
  rw [finiteLengthRateLoss_eq_pmfShannonEntropyReal C hC hN hCA, pmfShannonEntropyReal_def,
    ← Finset.sum_coe_sort A (fun a ↦ Real.negMulLog ((marginalAmplitudePMF C hC hN a).toReal))]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmap : marginalAmplitudePMF C hC hN a.1 = marginalAmplitudeFinsetPMF C hC hN A hCA a := by
    rw [← map_subtypeVal_marginalAmplitudeFinsetPMF C hC hN A hCA, PMF.map_apply, tsum_eq_single a]
    · simp
    · intro b hb; simp [show (a : ℕ) ≠ b.1 from fun h ↦ hb (Subtype.ext h.symm)]
  rw [hmap]

private def codebookAlphabet {N : ℕ} (C : Finset (Fin N → ℕ)) : Finset ℕ :=
  C.biUnion fun w ↦ Finset.univ.image w

private lemma mem_codebookAlphabet {N : ℕ} {C : Finset (Fin N → ℕ)} {w : Fin N → ℕ}
    (hw : w ∈ C) (k : Fin N) : w k ∈ codebookAlphabet C :=
  Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩

private lemma codebookAlphabet_nonempty {N : ℕ} {C : Finset (Fin N → ℕ)}
    (hC : C.Nonempty) (hN : 0 < N) : (codebookAlphabet C).Nonempty := by
  obtain ⟨w, hw⟩ := hC
  exact ⟨w ⟨0, hN⟩, mem_codebookAlphabet hw ⟨0, hN⟩⟩

/-- **Nonnegativity of finite-length rate loss**: for every nonempty codebook `C` of length `N > 0`,
`0 ≤ finiteLengthRateLoss C hC hN`. Proved via entropic Han's inequality
(`subsetEntropyReal_subsetAvg_anti`) and concavity of `Real.negMulLog`. -/
theorem finiteLengthRateLoss_nonneg {N : ℕ} (C : Finset (Fin N → ℕ)) (hC : C.Nonempty)
    (hN : 0 < N) : 0 ≤ finiteLengthRateLoss C hC hN := by
  let A₀ : Finset ℕ := codebookAlphabet C
  let α : Type := ↥A₀
  have _ : Nonempty α := (codebookAlphabet_nonempty hC hN).coe_sort
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let uC : PMF ↥C := codebookUniformPMF C hC
  let embed : ↥C → (Fin N → α) := fun w k ↦ ⟨w.1 k, mem_codebookAlphabet w.2 k⟩
  have hembed_inj : Function.Injective embed := fun w₁ w₂ h ↦
    Subtype.ext <| funext fun k ↦ congrArg Subtype.val (congrFun h k)
  let pJoint : PMF (Fin N → α) := uC.map embed
  let μ : Measure (Fin N → α) := pJoint.toMeasure
  have hH_joint : shannonEntropyReal μ = Real.log C.card := by
    rw [shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective uC hembed_inj,
      pmfShannonEntropyReal_codebookUniformPMF C hC]
  have hhan := subsetEntropyReal_subsetAvg_anti μ (j := 1) (k := N) (le_refl 1) hN (by simp)
  have hlhs : polymatroidSubsetAvg (subsetEntropyReal μ) N = Real.log C.card / N := by
    have hcard : N = Fintype.card (Fin N) := (Fintype.card_fin N).symm
    conv_lhs => arg 2; rw [hcard]
    rw [polymatroidSubsetAvg_card, subsetEntropyReal_univ, hH_joint, Fintype.card_fin]
  let q : Fin N → PMF α := fun k ↦ uC.map fun w ↦ (⟨w.1 k, mem_codebookAlphabet w.2 k⟩ : α)
  have hsingle : ∀ k : Fin N, subsetEntropyReal μ {k} = pmfShannonEntropyReal (q k) := fun k ↦ by
    have hmeas : Measurable (({k} : Finset (Fin N)).restrict : (Fin N → α) → _) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hmap_p : μ.map ({k} : Finset (Fin N)).restrict =
        (pJoint.map ({k} : Finset (Fin N)).restrict).toMeasure :=
      PMF.toMeasure_map ({k} : Finset (Fin N)).restrict pJoint hmeas
    rw [subsetEntropyReal_eq_shannonEntropyReal, hmap_p, shannonEntropyReal_toMeasure]
    let eSingle : α ≃ ∀ _ : ({k} : Finset (Fin N)), α :=
      { toFun := fun a _ ↦ a
        invFun := fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
          obtain rfl := Finset.mem_singleton.mp hi; rfl }
    have hcomp : pJoint.map ({k} : Finset (Fin N)).restrict = (q k).map eSingle := by
      simp only [pJoint, q, PMF.map_comp]
      congr 1; ext w ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; rfl
    rw [hcomp, pmfShannonEntropyReal_map_of_injective (q k) eSingle.injective]
  have hrhs : polymatroidSubsetAvg (subsetEntropyReal μ) 1 =
      (∑ k : Fin N, pmfShannonEntropyReal (q k)) / N := by
    rw [polymatroidSubsetAvg_def, Finset.powersetCard_one, Finset.sum_map,
      Fintype.card_fin, Nat.choose_one_right]
    refine congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp [hsingle k]
  have hhan_ineq : Real.log C.card / N ≤ (∑ k : Fin N, pmfShannonEntropyReal (q k)) / N := by
    linarith [hlhs, hrhs, hhan]
  let qBar : PMF α := marginalAmplitudeFinsetPMF C hC hN A₀ (fun w hw k ↦ mem_codebookAlphabet hw k)
  have hqBar_apply : ∀ a : α, (qBar a).toReal = ∑ k : Fin N, (N : ℝ)⁻¹ * (q k a).toReal :=
    fun a ↦ toReal_marginalAmplitudeFinsetPMF_apply C hC hN A₀
      (fun w hw k ↦ mem_codebookAlphabet hw k) a
  have hjensen : ∀ a : α,
      ∑ k : Fin N, (N : ℝ)⁻¹ * Real.negMulLog (q k a).toReal ≤ Real.negMulLog (qBar a).toReal :=
    fun a ↦ by
      have hsum_one : ∑ _k : Fin N, (N : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]
      have hconc := Real.concaveOn_negMulLog.le_map_sum
        (t := (Finset.univ : Finset (Fin N))) (w := fun _ ↦ (N : ℝ)⁻¹)
        (p := fun k ↦ (q k a).toReal)
        (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N)) hsum_one (fun k _ ↦ ENNReal.toReal_nonneg)
      simpa only [smul_eq_mul, ← hqBar_apply a] using hconc
  have havg_le : (∑ k : Fin N, pmfShannonEntropyReal (q k)) / N ≤ pmfShannonEntropyReal qBar := by
    calc (∑ k : Fin N, pmfShannonEntropyReal (q k)) / N
        = (N : ℝ)⁻¹ * ∑ k : Fin N, ∑ a : α, Real.negMulLog (q k a).toReal := by
            simp_rw [pmfShannonEntropyReal_def]; ring
      _ = ∑ a : α, ∑ k : Fin N, (N : ℝ)⁻¹ * Real.negMulLog (q k a).toReal := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ a : α, Real.negMulLog (qBar a).toReal := Finset.sum_le_sum fun a _ ↦ hjensen a
      _ = pmfShannonEntropyReal qBar := (pmfShannonEntropyReal_def qBar).symm
  have hent_le :
      Real.log C.card / N ≤ (pmfShannonEntropy (marginalAmplitudePMF C hC hN)).toReal := by
    rw [toReal_pmfShannonEntropy_marginalAmplitudePMF C hC hN
      (fun w hw k ↦ mem_codebookAlphabet hw k)]
    exact hhan_ineq.trans havg_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [finiteLengthRateLoss_def, shapingRate_def, ← Real.log_div_log, sub_nonneg]
  calc (Real.log C.card / Real.log 2) / N
      = (Real.log C.card / N) / Real.log 2 := by ring
    _ ≤ (pmfShannonEntropy (marginalAmplitudePMF C hC hN)).toReal / Real.log 2 :=
        div_le_div_of_nonneg_right hent_le hlog2.le

/-- Unshaped rate loss `Real.logb 2 A.card - shapingRate C` (in bits per 1D symbol) of a
codebook `C : Finset (Fin N → ℕ)` relative to symbol alphabet `A : Finset ℕ`. -/
def unshapedRateLoss {N : ℕ} (A : Finset ℕ) (C : Finset (Fin N → ℕ)) : ℝ :=
  Real.logb 2 A.card - shapingRate C

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.unshapedRateLoss`. -/
theorem unshapedRateLoss_def {N : ℕ} (A : Finset ℕ) (C : Finset (Fin N → ℕ)) :
    unshapedRateLoss A C = Real.logb 2 A.card - shapingRate C := by rfl

/-- Enlarging the codebook reduces `unshapedRateLoss`:
`C₁ ⊆ C₂ → unshapedRateLoss A C₂ ≤ unshapedRateLoss A C₁`. -/
theorem unshapedRateLoss_le_of_subset {N : ℕ} (A : Finset ℕ) {C₁ C₂ : Finset (Fin N → ℕ)}
    (hsub : C₁ ⊆ C₂) :
    unshapedRateLoss A C₂ ≤ unshapedRateLoss A C₁ := by
  rw [unshapedRateLoss_def, unshapedRateLoss_def]
  exact sub_le_sub_left (shapingRate_le_of_subset hsub) _

/-- Enlarging the symbol alphabet increases `unshapedRateLoss`:
`A₁ ⊆ A₂ → unshapedRateLoss A₁ C ≤ unshapedRateLoss A₂ C`. -/
theorem unshapedRateLoss_le_of_subset_alphabet {N : ℕ} {A₁ A₂ : Finset ℕ} (hsub : A₁ ⊆ A₂)
    (C : Finset (Fin N → ℕ)) :
    unshapedRateLoss A₁ C ≤ unshapedRateLoss A₂ C := by
  rw [unshapedRateLoss_def, unshapedRateLoss_def]
  refine sub_le_sub_right ?_ _
  rcases A₁.eq_empty_or_nonempty with rfl | hA₁
  · simp only [Finset.card_empty, CharP.cast_eq_zero, Real.logb_zero]
    rcases eq_or_ne A₂.card 0 with h0 | hne
    · simp [h0]
    · exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne))
  · exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hA₁.card_pos)
      (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- Finite-length rate loss never exceeds unshaped rate loss: if `∀ w ∈ C, ∀ k, w k ∈ A`, then
`finiteLengthRateLoss C hC hN ≤ unshapedRateLoss A C`. -/
theorem finiteLengthRateLoss_le_unshapedRateLoss {N : ℕ} (A : Finset ℕ)
    (C : Finset (Fin N → ℕ)) (hC : C.Nonempty) (hN : 0 < N)
    (hCA : ∀ w ∈ C, ∀ k, w k ∈ A) :
    finiteLengthRateLoss C hC hN ≤ unshapedRateLoss A C := by
  rw [finiteLengthRateLoss_eq_pmfShannonEntropyReal C hC hN hCA, unshapedRateLoss_def]
  refine sub_le_sub_right ?_ _
  have hle : pmfShannonEntropyReal (marginalAmplitudeFinsetPMF C hC hN A hCA) ≤
      Real.log A.card := by
    simpa [Fintype.card_coe] using
      pmfShannonEntropyReal_le_log_card (marginalAmplitudeFinsetPMF C hC hN A hCA)
  rw [← Real.log_div_log]
  exact div_le_div_of_nonneg_right hle (Real.log_pos one_lt_two).le

/-- Unshaped rate loss is nonnegative whenever all coordinates of `C` lie in `A`. -/
theorem unshapedRateLoss_nonneg {N : ℕ} (A : Finset ℕ) (C : Finset (Fin N → ℕ))
    (hCA : ∀ w ∈ C, ∀ k, w k ∈ A) :
    0 ≤ unshapedRateLoss A C := by
  have hlog : 0 ≤ Real.logb 2 A.card := by
    rcases eq_or_ne A.card 0 with h0 | hne
    · simp [h0]
    · exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne))
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simpa [unshapedRateLoss_def] using hlog
  · rcases eq_or_ne N 0 with rfl | hN
    · simpa [unshapedRateLoss_def] using hlog
    · exact (finiteLengthRateLoss_nonneg C hC (Nat.pos_of_ne_zero hN)).trans
        (finiteLengthRateLoss_le_unshapedRateLoss A C hC (Nat.pos_of_ne_zero hN) hCA)

/-- Cardinality of the unshaped product codebook `energyShapedCodebook A N (fun _ _ ↦ True)` is
`A.card ^ N`. -/
@[simp]
theorem card_energyShapedCodebook_true (A : Finset ℕ) (N : ℕ) :
    (energyShapedCodebook A N (fun _ _ ↦ True)).card = A.card ^ N := by
  have hpi : energyShapedCodebook A N (fun _ _ ↦ True) =
      Fintype.piFinset fun _ : Fin N ↦ A := by
    ext w; simp [energyShapedCodebook_def]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Shaping rate of the unshaped product codebook equals `Real.logb 2 A.card` for `0 < N`. -/
theorem shapingRate_energyShapedCodebook_true (A : Finset ℕ) {N : ℕ} (hN : 0 < N) :
    shapingRate (energyShapedCodebook A N (fun _ _ ↦ True)) = Real.logb 2 A.card := by
  rw [shapingRate_def, card_energyShapedCodebook_true, Nat.cast_pow, Real.logb_pow]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')

/-- Unshaped rate loss of the unshaped product codebook `energyShapedCodebook A N (fun _ _ ↦ True)`
vanishes identically for `0 < N`. -/
@[simp]
theorem unshapedRateLoss_energyShapedCodebook_true (A : Finset ℕ) {N : ℕ} (hN : 0 < N) :
    unshapedRateLoss A (energyShapedCodebook A N (fun _ _ ↦ True)) = 0 := by
  rw [unshapedRateLoss_def, shapingRate_energyShapedCodebook_true A hN, sub_self]

/-- Finite-length rate loss of the unshaped product codebook over a nonempty alphabet `A` vanishes
identically for `0 < N`. -/
theorem finiteLengthRateLoss_energyShapedCodebook_true (A : Finset ℕ) {N : ℕ}
    (hC : (energyShapedCodebook A N (fun _ _ ↦ True)).Nonempty) (hN : 0 < N) :
    finiteLengthRateLoss (energyShapedCodebook A N (fun _ _ ↦ True)) hC hN = 0 :=
  le_antisymm
    ((finiteLengthRateLoss_le_unshapedRateLoss A _ hC hN
      fun _ hw k ↦ (mem_energyShapedCodebook_iff.mp hw).1 k).trans_eq
      (unshapedRateLoss_energyShapedCodebook_true A hN))
    (finiteLengthRateLoss_nonneg _ hC hN)

end RateLoss

/-! ### 3. Ensemble Expectation, Variance, Kurtosis, and Energy Dispersion Index (EDI) -/

section EnsembleDispersion

/-- Weighted finite-set expectation `∑ i ∈ s, p i * X i`. -/
def finsetExpectation {ι : Type*} (s : Finset ι) (p : ι → ℝ) (X : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * X i

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.finsetExpectation`. -/
theorem finsetExpectation_def {ι : Type*} (s : Finset ι) (p : ι → ℝ) (X : ι → ℝ) :
    finsetExpectation s p X = ∑ i ∈ s, p i * X i := by rfl

/-- Expectation over the empty finset is `0`. -/
@[simp, grind =]
theorem finsetExpectation_empty {ι : Type*} (p : ι → ℝ) (X : ι → ℝ) :
    finsetExpectation ∅ p X = 0 := by simp [finsetExpectation_def]

/-- Expectation over a singleton `{i}` equals `p i * X i`. -/
@[simp, grind =]
theorem finsetExpectation_singleton {ι : Type*} (i : ι) (p : ι → ℝ) (X : ι → ℝ) :
    finsetExpectation {i} p X = p i * X i := by simp [finsetExpectation_def]

/-- Expectation of a constant `c` under unit-sum weights equals `c`. -/
theorem finsetExpectation_const {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp_sum : ∑ i ∈ s, p i = 1) (c : ℝ) :
    finsetExpectation s p (fun _ ↦ c) = c := by
  rw [finsetExpectation_def, ← Finset.sum_mul, hp_sum, one_mul]

/-- Nonnegativity of `finsetExpectation` for nonnegative weights and nonnegative observables. -/
theorem finsetExpectation_nonneg {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hX_nn : ∀ i ∈ s, 0 ≤ X i) :
    0 ≤ finsetExpectation s p X :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp_nn i hi) (hX_nn i hi)

/-- Pointwise upper bound on `finsetExpectation` under nonnegative unit-sum weights. -/
theorem finsetExpectation_le_of_le {ι : Type*} {s : Finset ι} {p X : ι → ℝ} {b : ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (hX : ∀ i ∈ s, X i ≤ b) :
    finsetExpectation s p X ≤ b := by
  calc finsetExpectation s p X
      = ∑ i ∈ s, p i * X i := finsetExpectation_def s p X
    _ ≤ ∑ i ∈ s, p i * b :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hX i hi) (hp_nn i hi)
    _ = b := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Pointwise lower bound on `finsetExpectation` under nonnegative unit-sum weights. -/
theorem le_finsetExpectation_of_le {ι : Type*} {s : Finset ι} {p X : ι → ℝ} {a : ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (hX : ∀ i ∈ s, a ≤ X i) :
    a ≤ finsetExpectation s p X := by
  calc a = ∑ i ∈ s, p i * a := by rw [← Finset.sum_mul, hp_sum, one_mul]
    _ ≤ ∑ i ∈ s, p i * X i :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hX i hi) (hp_nn i hi)
    _ = finsetExpectation s p X := (finsetExpectation_def s p X).symm

/-- Bridge identifying `finsetExpectation` with the Bochner integral against
`ProbabilityTheory.finsetWeightMeasure`. -/
theorem finsetExpectation_eq_integral_finsetWeightMeasure {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (X : ι → ℝ) :
    finsetExpectation s p X =
      ∫ i, X i.1 ∂(ProbabilityTheory.finsetWeightMeasure s p hp_nn hp_sum) :=
  (ProbabilityTheory.integral_finsetWeightMeasure s p hp_nn hp_sum X).symm

/-- Weighted finite-set variance `∑ i ∈ s, p i * (X i - finsetExpectation s p X) ^ 2`. -/
def finsetVariance {ι : Type*} (s : Finset ι) (p : ι → ℝ) (X : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * (X i - finsetExpectation s p X) ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.finsetVariance`. -/
theorem finsetVariance_def {ι : Type*} (s : Finset ι) (p : ι → ℝ) (X : ι → ℝ) :
    finsetVariance s p X = ∑ i ∈ s, p i * (X i - finsetExpectation s p X) ^ 2 := by rfl

/-- Variance over the empty finset is `0`. -/
@[simp, grind =]
theorem finsetVariance_empty {ι : Type*} (p : ι → ℝ) (X : ι → ℝ) :
    finsetVariance ∅ p X = 0 := by simp [finsetVariance_def]

/-- Nonnegativity of `finsetVariance` under nonnegative weights. -/
theorem finsetVariance_nonneg {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) :
    0 ≤ finsetVariance s p X :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp_nn i hi) (sq_nonneg _)

/-- Variance of a constant observable under unit-sum weights vanishes. -/
theorem finsetVariance_eq_zero_of_const {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    (hp_sum : ∑ i ∈ s, p i = 1) (c : ℝ) (hX : ∀ i ∈ s, X i = c) :
    finsetVariance s p X = 0 := by
  have hE : finsetExpectation s p X = c := by
    rw [finsetExpectation_def]
    calc ∑ i ∈ s, p i * X i = ∑ i ∈ s, p i * c := Finset.sum_congr rfl fun i hi ↦ by rw [hX i hi]
      _ = c := by rw [← Finset.sum_mul, hp_sum, one_mul]
  rw [finsetVariance_def, hE]
  exact Finset.sum_eq_zero fun i hi ↦ by simp [hX i hi]

/-- Centered expansion `finsetVariance s p X = E[X ^ 2] - E[X] ^ 2` under unit-sum weights. -/
theorem finsetVariance_eq_sub_sq {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp_sum : ∑ i ∈ s, p i = 1) (X : ι → ℝ) :
    finsetVariance s p X =
      finsetExpectation s p (fun i ↦ X i ^ 2) - (finsetExpectation s p X) ^ 2 := by
  set μ := finsetExpectation s p X
  have hexp : ∀ i ∈ s,
      p i * (X i - μ) ^ 2 = p i * X i ^ 2 - 2 * μ * (p i * X i) + μ ^ 2 * p i :=
    fun i _ ↦ by ring
  rw [finsetVariance_def, Finset.sum_congr rfl hexp, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum,
    ← finsetExpectation_def s p (fun i ↦ X i ^ 2), ← finsetExpectation_def s p X]
  change finsetExpectation s p (fun i ↦ X i ^ 2) - 2 * μ * μ + μ ^ 2 * 1 =
    finsetExpectation s p (fun i ↦ X i ^ 2) - μ ^ 2
  ring

/-- Bridge identifying `finsetVariance` with `ProbabilityTheory.variance` under
`ProbabilityTheory.finsetWeightMeasure`. -/
theorem finsetVariance_eq_variance_finsetWeightMeasure {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (X : ι → ℝ) :
    finsetVariance s p X =
      Var[fun i ↦ X i.1; ProbabilityTheory.finsetWeightMeasure s p hp_nn hp_sum] := by
  rw [finsetVariance_def]
  simp_rw [← finsetExpectation_def]
  exact (ProbabilityTheory.variance_finsetWeightMeasure s p hp_nn hp_sum X).symm

/-- Weighted finite-set fourth central moment
`∑ i ∈ s, p i * (X i - finsetExpectation s p X) ^ 4`. -/
def finsetFourthCentralMoment {ι : Type*} (s : Finset ι) (p : ι → ℝ) (X : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * (X i - finsetExpectation s p X) ^ 4

/-- Definitional unfolding of
`PaperLib.InformationTheory.SphereShaping.finsetFourthCentralMoment`. -/
theorem finsetFourthCentralMoment_def {ι : Type*} (s : Finset ι) (p : ι → ℝ) (X : ι → ℝ) :
    finsetFourthCentralMoment s p X = ∑ i ∈ s, p i * (X i - finsetExpectation s p X) ^ 4 := by rfl

/-- Fourth central moment over the empty finset is `0`. -/
@[simp, grind =]
theorem finsetFourthCentralMoment_empty {ι : Type*} (p : ι → ℝ) (X : ι → ℝ) :
    finsetFourthCentralMoment ∅ p X = 0 := by simp [finsetFourthCentralMoment_def]

/-- Nonnegativity of `finsetFourthCentralMoment` under nonnegative weights. -/
theorem finsetFourthCentralMoment_nonneg {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) :
    0 ≤ finsetFourthCentralMoment s p X :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp_nn i hi) (by positivity)

/-- Bridge identifying `finsetFourthCentralMoment` with `ProbabilityTheory.centralMoment` of
order `4` under `ProbabilityTheory.finsetWeightMeasure`. -/
theorem finsetFourthCentralMoment_eq_centralMoment_finsetWeightMeasure {ι : Type*}
    (s : Finset ι) (p : ι → ℝ) (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (X : ι → ℝ) :
    finsetFourthCentralMoment s p X =
      ProbabilityTheory.centralMoment (fun i : s ↦ X i.1) 4
        (ProbabilityTheory.finsetWeightMeasure s p hp_nn hp_sum) := by
  rw [ProbabilityTheory.centralMoment]
  simp only [Pi.pow_apply, Pi.sub_apply,
    ProbabilityTheory.integral_finsetWeightMeasure s p hp_nn hp_sum X]
  rw [← finsetExpectation_def,
    ProbabilityTheory.integral_finsetWeightMeasure s p hp_nn hp_sum
      (fun i ↦ (X i - finsetExpectation s p X) ^ 4)]
  rfl

/-- Exact fourth-central-moment defect identity:
`finsetFourthCentralMoment s p X - (finsetVariance s p X) ^ 2` equals
`∑ i ∈ s, p i * ((X i - finsetExpectation s p X) ^ 2 - finsetVariance s p X) ^ 2`. -/
theorem finsetFourthCentralMoment_sub_sq_variance {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    (hp_sum : ∑ i ∈ s, p i = 1) :
    finsetFourthCentralMoment s p X - (finsetVariance s p X) ^ 2 =
      ∑ i ∈ s, p i * ((X i - finsetExpectation s p X) ^ 2 - finsetVariance s p X) ^ 2 := by
  set μ := finsetExpectation s p X
  set σ2 := finsetVariance s p X
  have hexp : ∀ i ∈ s,
      p i * ((X i - μ) ^ 2 - σ2) ^ 2 =
        p i * (X i - μ) ^ 4 - 2 * σ2 * (p i * (X i - μ) ^ 2) + σ2 ^ 2 * p i :=
    fun i _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp_sum, ← finsetFourthCentralMoment_def s p X,
    ← finsetVariance_def s p X]
  change finsetFourthCentralMoment s p X - σ2 ^ 2 =
    finsetFourthCentralMoment s p X - 2 * σ2 * σ2 + σ2 ^ 2 * 1
  ring

/-- Standardized fourth central moment (Pearson kurtosis)
`finsetFourthCentralMoment s p X / (finsetVariance s p X) ^ 2`. -/
def finsetKurtosis {ι : Type*} (s : Finset ι) (p : ι → ℝ) (X : ι → ℝ) : ℝ :=
  finsetFourthCentralMoment s p X / (finsetVariance s p X) ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.finsetKurtosis`. -/
theorem finsetKurtosis_def {ι : Type*} (s : Finset ι) (p : ι → ℝ) (X : ι → ℝ) :
    finsetKurtosis s p X = finsetFourthCentralMoment s p X / (finsetVariance s p X) ^ 2 := by rfl

/-- **Kurtosis lower bound**: for any nonnegative unit-sum weights on `s` and observable `X` with
strictly positive variance, `1 ≤ finsetKurtosis s p X`. -/
theorem one_le_finsetKurtosis {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hvar : 0 < finsetVariance s p X) :
    1 ≤ finsetKurtosis s p X := by
  have hnonneg : 0 ≤ finsetFourthCentralMoment s p X - (finsetVariance s p X) ^ 2 := by
    rw [finsetFourthCentralMoment_sub_sq_variance hp_sum]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp_nn i hi) (sq_nonneg _)
  rw [finsetKurtosis_def]
  exact (one_le_div (sq_pos_of_pos hvar)).mpr (by linarith)

/-- **Kurtosis equality characterization**: under strictly positive unit-sum weights,
`finsetKurtosis s p X = 1` iff `(X i - finsetExpectation s p X) ^ 2 = finsetVariance s p X`
for every `i ∈ s`. -/
theorem finsetKurtosis_eq_one_iff {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    (hp_pos : ∀ i ∈ s, 0 < p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hvar : 0 < finsetVariance s p X) :
    finsetKurtosis s p X = 1 ↔
      ∀ i ∈ s, (X i - finsetExpectation s p X) ^ 2 = finsetVariance s p X := by
  rw [finsetKurtosis_def, div_eq_one_iff_eq (sq_pos_of_pos hvar).ne', ← sub_eq_zero,
    finsetFourthCentralMoment_sub_sq_variance hp_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg (hp_pos i hi).le (sq_nonneg _)]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ by simp [h i hi]⟩
  rcases mul_eq_zero.mp (h i hi) with hp0 | hsq0
  · exact absurd hp0 (hp_pos i hi).ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Ensemble Energy Dispersion Index (EDI) `finsetVariance s p X / finsetExpectation s p X`. -/
def finsetDispersionIndex {ι : Type*} (s : Finset ι) (p : ι → ℝ) (X : ι → ℝ) : ℝ :=
  finsetVariance s p X / finsetExpectation s p X

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.finsetDispersionIndex`. -/
theorem finsetDispersionIndex_def {ι : Type*} (s : Finset ι) (p : ι → ℝ) (X : ι → ℝ) :
    finsetDispersionIndex s p X = finsetVariance s p X / finsetExpectation s p X := by rfl

/-- Nonnegativity of `finsetDispersionIndex` when weights and expectation are nonnegative. -/
theorem finsetDispersionIndex_nonneg {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hE : 0 ≤ finsetExpectation s p X) :
    0 ≤ finsetDispersionIndex s p X :=
  div_nonneg (finsetVariance_nonneg hp_nn) hE

/-- The Energy Dispersion Index of a constant observable vanishes under unit-sum weights. -/
theorem finsetDispersionIndex_eq_zero_of_const {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    (hp_sum : ∑ i ∈ s, p i = 1) (c : ℝ) (hX : ∀ i ∈ s, X i = c) :
    finsetDispersionIndex s p X = 0 := by
  rw [finsetDispersionIndex_def, finsetVariance_eq_zero_of_const hp_sum c hX, zero_div]

/-- **Popoviciu variance inequality on finite ensembles**: if `∀ i ∈ s, X i ∈ Set.Icc a b`, then
`finsetVariance s p X ≤ ((b - a) / 2) ^ 2`. Bridges directly to
`ProbabilityTheory.finset_variance_le_sq_of_bounded`. -/
theorem finsetVariance_le_sq_of_bounded {ι : Type*} {s : Finset ι} {p X : ι → ℝ} {a b : ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hX : ∀ i ∈ s, X i ∈ Set.Icc a b) :
    finsetVariance s p X ≤ ((b - a) / 2) ^ 2 := by
  rw [finsetVariance_def]
  simp_rw [← finsetExpectation_def]
  exact ProbabilityTheory.finset_variance_le_sq_of_bounded hp_nn hp_sum hX

/-- **Popoviciu Energy Dispersion Index bound on finite ensembles**: if `∀ i ∈ s, X i ∈ Set.Icc a b`
and `0 < finsetExpectation s p X`, then
`finsetDispersionIndex s p X ≤ ((b - a) / 2) ^ 2 / finsetExpectation s p X`. -/
theorem finsetDispersionIndex_le_of_bounded {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    {a b : ℝ} (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hX : ∀ i ∈ s, X i ∈ Set.Icc a b) (hE : 0 < finsetExpectation s p X) :
    finsetDispersionIndex s p X ≤ ((b - a) / 2) ^ 2 / finsetExpectation s p X := by
  rw [finsetDispersionIndex_def]
  exact div_le_div_of_nonneg_right (finsetVariance_le_sq_of_bounded hp_nn hp_sum hX) hE.le

end EnsembleDispersion

/-! ### 4. Linear-Band Window Oscillation and EDI Dispersion Bounds -/

section LinearBandDispersion

private lemma finWindowSlotEnergy_mem_Icc_of_endpoints {d m : ℕ} (w : Fin (d * m) → ℕ)
    {A₀ B₀ K : ℤ} {t W : ℕ} (htW : t + W ≤ m)
    (ht_band : A₀ + (t : ℤ) * K ≤ (finPartialEnergy w (t * d) : ℤ) ∧
      (finPartialEnergy w (t * d) : ℤ) ≤ B₀ + (t : ℤ) * K)
    (htW_band : A₀ + ((t + W : ℕ) : ℤ) * K ≤ (finPartialEnergy w ((t + W) * d) : ℤ) ∧
      (finPartialEnergy w ((t + W) * d) : ℤ) ≤ B₀ + ((t + W : ℕ) : ℤ) * K) :
    (W : ℤ) * K - (B₀ - A₀) ≤ (finWindowSlotEnergy W w t : ℤ) ∧
      (finWindowSlotEnergy W w t : ℤ) ≤ (W : ℤ) * K + (B₀ - A₀) := by
  have htele : (finWindowSlotEnergy W w t : ℤ) + (finPartialEnergy w (t * d) : ℤ) =
      (finPartialEnergy w ((t + W) * d) : ℤ) := by
    exact_mod_cast finWindowSlotEnergy_add_finPartialEnergy w htW
  have hcast : ((t + W : ℕ) : ℤ) * K = (t : ℤ) * K + (W : ℤ) * K := by push_cast; ring
  rw [hcast] at htW_band
  constructor <;> linarith

/-- **Uniform window-energy oscillation bound**: if `w : Fin (d * m) → ℕ` satisfies the linear
slot-boundary band `A₀ + i * K ≤ finPartialEnergy w (i * d) ≤ B₀ + i * K` for all `1 ≤ i ≤ m`,
then for every `1 ≤ t` and `W : ℕ` with `t + W ≤ m`,
`(W : ℤ) * K - (B₀ - A₀) ≤ (finWindowSlotEnergy W w t : ℤ) ≤ (W : ℤ) * K + (B₀ - A₀)`. -/
theorem finWindowSlotEnergy_mem_Icc_of_linearBand {d m : ℕ} (w : Fin (d * m) → ℕ)
    {A₀ B₀ K : ℤ}
    (hband : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      A₀ + (i : ℤ) * K ≤ (finPartialEnergy w (i * d) : ℤ) ∧
        (finPartialEnergy w (i * d) : ℤ) ≤ B₀ + (i : ℤ) * K)
    {t W : ℕ} (ht : 1 ≤ t) (htW : t + W ≤ m) :
    (W : ℤ) * K - (B₀ - A₀) ≤ (finWindowSlotEnergy W w t : ℤ) ∧
      (finWindowSlotEnergy W w t : ℤ) ≤ (W : ℤ) * K + (B₀ - A₀) :=
  finWindowSlotEnergy_mem_Icc_of_endpoints w htW (hband t ht (by omega))
    (hband (t + W) (by omega) htW)

/-- **Uniform window-energy oscillation bound (including `t = 0`)**: if `w : Fin (d * m) → ℕ`
satisfies `A₀ + i * K ≤ finPartialEnergy w (i * d) ≤ B₀ + i * K` for all `i ≤ m`, then for every
`t, W : ℕ` with `t + W ≤ m`,
`(W : ℤ) * K - (B₀ - A₀) ≤ (finWindowSlotEnergy W w t : ℤ) ≤ (W : ℤ) * K + (B₀ - A₀)`. -/
theorem finWindowSlotEnergy_mem_Icc_of_linearBand_of_zero {d m : ℕ} (w : Fin (d * m) → ℕ)
    {A₀ B₀ K : ℤ}
    (hband : ∀ i : ℕ, i ≤ m →
      A₀ + (i : ℤ) * K ≤ (finPartialEnergy w (i * d) : ℤ) ∧
        (finPartialEnergy w (i * d) : ℤ) ≤ B₀ + (i : ℤ) * K)
    {t W : ℕ} (htW : t + W ≤ m) :
    (W : ℤ) * K - (B₀ - A₀) ≤ (finWindowSlotEnergy W w t : ℤ) ∧
      (finWindowSlotEnergy W w t : ℤ) ≤ (W : ℤ) * K + (B₀ - A₀) :=
  finWindowSlotEnergy_mem_Icc_of_endpoints w htW (hband t (by omega)) (hband (t + W) htW)

private lemma windowEnergy_variance_and_edi_le_of_osc {d m : ℕ}
    (s : Finset (Fin (d * m) → ℕ)) (p : (Fin (d * m) → ℕ) → ℝ)
    (hp_nn : ∀ w ∈ s, 0 ≤ p w) (hp_sum : ∑ w ∈ s, p w = 1)
    {A₀ B₀ K : ℤ} {t W : ℕ}
    (hosc : ∀ w ∈ s,
      (W : ℤ) * K - (B₀ - A₀) ≤ (finWindowSlotEnergy W w t : ℤ) ∧
        (finWindowSlotEnergy W w t : ℤ) ≤ (W : ℤ) * K + (B₀ - A₀)) :
    finsetVariance s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) ≤
        ((B₀ - A₀ : ℤ) : ℝ) ^ 2 ∧
      (0 < finsetExpectation s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) →
        finsetDispersionIndex s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) ≤
          ((B₀ - A₀ : ℤ) : ℝ) ^ 2 /
            finsetExpectation s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ))) := by
  let a : ℝ := ((W : ℤ) * K - (B₀ - A₀) : ℤ)
  let b : ℝ := ((W : ℤ) * K + (B₀ - A₀) : ℤ)
  let X : (Fin (d * m) → ℕ) → ℝ := fun w ↦ (finWindowSlotEnergy W w t : ℝ)
  have hX : ∀ w ∈ s, X w ∈ Set.Icc a b := fun w hw ↦ by
    obtain ⟨hlb, hub⟩ := hosc w hw
    refine ⟨?_, ?_⟩
    · change (((W : ℤ) * K - (B₀ - A₀) : ℤ) : ℝ) ≤ ((finWindowSlotEnergy W w t : ℕ) : ℝ)
      exact_mod_cast hlb
    · change ((finWindowSlotEnergy W w t : ℕ) : ℝ) ≤ (((W : ℤ) * K + (B₀ - A₀) : ℤ) : ℝ)
      exact_mod_cast hub
  have hhalf : ((b - a) / 2) ^ 2 = ((B₀ - A₀ : ℤ) : ℝ) ^ 2 := by
    dsimp [a, b]; push_cast; ring
  have hvar : finsetVariance s p X ≤ ((B₀ - A₀ : ℤ) : ℝ) ^ 2 :=
    hhalf ▸ finsetVariance_le_sq_of_bounded hp_nn hp_sum hX
  exact ⟨hvar, fun hE ↦ div_le_div_of_nonneg_right hvar hE.le⟩

/-- **Linear-band Popoviciu variance and EDI bounds**: for any finite ensemble `s` of sequences
satisfying `A₀ + i * K ≤ finPartialEnergy w (i * d) ≤ B₀ + i * K` (`1 ≤ i ≤ m`) and any `1 ≤ t`,
`t + W ≤ m`, the window-energy variance is at most `((B₀ - A₀ : ℤ) : ℝ) ^ 2` and, whenever the
expected window energy is strictly positive, the Energy Dispersion Index is at most
`((B₀ - A₀ : ℤ) : ℝ) ^ 2 / E[finWindowSlotEnergy W w t]`. -/
theorem windowEnergy_variance_and_edi_le_of_linearBand {d m : ℕ}
    (s : Finset (Fin (d * m) → ℕ)) (p : (Fin (d * m) → ℕ) → ℝ)
    (hp_nn : ∀ w ∈ s, 0 ≤ p w) (hp_sum : ∑ w ∈ s, p w = 1)
    {A₀ B₀ K : ℤ}
    (hband : ∀ w ∈ s, ∀ i : ℕ, 1 ≤ i → i ≤ m →
      A₀ + (i : ℤ) * K ≤ (finPartialEnergy w (i * d) : ℤ) ∧
        (finPartialEnergy w (i * d) : ℤ) ≤ B₀ + (i : ℤ) * K)
    {t W : ℕ} (ht : 1 ≤ t) (htW : t + W ≤ m) :
    finsetVariance s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) ≤
        ((B₀ - A₀ : ℤ) : ℝ) ^ 2 ∧
      (0 < finsetExpectation s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) →
        finsetDispersionIndex s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) ≤
          ((B₀ - A₀ : ℤ) : ℝ) ^ 2 /
            finsetExpectation s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ))) :=
  windowEnergy_variance_and_edi_le_of_osc s p hp_nn hp_sum (K := K) fun w hw ↦
    finWindowSlotEnergy_mem_Icc_of_linearBand w (hband w hw) ht htW

/-- **Linear-band Popoviciu variance and EDI bounds (including `t = 0`)**: version of
`windowEnergy_variance_and_edi_le_of_linearBand` assuming the linear band for all `i ≤ m`. -/
theorem windowEnergy_variance_and_edi_le_of_linearBand_of_zero {d m : ℕ}
    (s : Finset (Fin (d * m) → ℕ)) (p : (Fin (d * m) → ℕ) → ℝ)
    (hp_nn : ∀ w ∈ s, 0 ≤ p w) (hp_sum : ∑ w ∈ s, p w = 1)
    {A₀ B₀ K : ℤ}
    (hband : ∀ w ∈ s, ∀ i : ℕ, i ≤ m →
      A₀ + (i : ℤ) * K ≤ (finPartialEnergy w (i * d) : ℤ) ∧
        (finPartialEnergy w (i * d) : ℤ) ≤ B₀ + (i : ℤ) * K)
    {t W : ℕ} (htW : t + W ≤ m) :
    finsetVariance s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) ≤
        ((B₀ - A₀ : ℤ) : ℝ) ^ 2 ∧
      (0 < finsetExpectation s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) →
        finsetDispersionIndex s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) ≤
          ((B₀ - A₀ : ℤ) : ℝ) ^ 2 /
            finsetExpectation s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ))) :=
  windowEnergy_variance_and_edi_le_of_osc s p hp_nn hp_sum (K := K) fun w hw ↦
    finWindowSlotEnergy_mem_Icc_of_linearBand_of_zero w (hband w hw) htW

/-- **Explicit closed-form linear-band EDI bound**: whenever `B₀ - A₀ < W * K`, the expected
`W`-slot window energy is bounded below by `(W * K - (B₀ - A₀) : ℝ) > 0` and the Energy
Dispersion Index is bounded above by `((B₀ - A₀ : ℤ) : ℝ) ^ 2 / ((W * K - (B₀ - A₀) : ℤ) : ℝ)`. -/
theorem windowEnergy_edi_le_div_of_linearBand {d m : ℕ}
    (s : Finset (Fin (d * m) → ℕ)) (p : (Fin (d * m) → ℕ) → ℝ)
    (hp_nn : ∀ w ∈ s, 0 ≤ p w) (hp_sum : ∑ w ∈ s, p w = 1)
    {A₀ B₀ K : ℤ}
    (hband : ∀ w ∈ s, ∀ i : ℕ, 1 ≤ i → i ≤ m →
      A₀ + (i : ℤ) * K ≤ (finPartialEnergy w (i * d) : ℤ) ∧
        (finPartialEnergy w (i * d) : ℤ) ≤ B₀ + (i : ℤ) * K)
    {t W : ℕ} (ht : 1 ≤ t) (htW : t + W ≤ m) (hWK : B₀ - A₀ < (W : ℤ) * K) :
    (((W : ℤ) * K - (B₀ - A₀) : ℤ) : ℝ) ≤
        finsetExpectation s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) ∧
      finsetDispersionIndex s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) ≤
        ((B₀ - A₀ : ℤ) : ℝ) ^ 2 / (((W : ℤ) * K - (B₀ - A₀) : ℤ) : ℝ) := by
  let X : (Fin (d * m) → ℕ) → ℝ := fun w ↦ (finWindowSlotEnergy W w t : ℝ)
  have hlb : ∀ w ∈ s, (((W : ℤ) * K - (B₀ - A₀) : ℤ) : ℝ) ≤ X w := fun w hw ↦ by
    have h := (finWindowSlotEnergy_mem_Icc_of_linearBand w (hband w hw) ht htW).1
    change (((W : ℤ) * K - (B₀ - A₀) : ℤ) : ℝ) ≤ ((finWindowSlotEnergy W w t : ℕ) : ℝ)
    exact_mod_cast h
  have hE_ge : (((W : ℤ) * K - (B₀ - A₀) : ℤ) : ℝ) ≤ finsetExpectation s p X :=
    le_finsetExpectation_of_le hp_nn hp_sum hlb
  have hden_pos : (0 : ℝ) < (((W : ℤ) * K - (B₀ - A₀) : ℤ) : ℝ) := by
    exact_mod_cast Int.sub_pos.mpr hWK
  have hedi := (windowEnergy_variance_and_edi_le_of_linearBand s p hp_nn hp_sum hband ht htW).2
    (hden_pos.trans_le hE_ge)
  exact ⟨hE_ge, hedi.trans (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hE_ge)⟩

/-- **Block-band codebook Popoviciu variance and EDI bounds**: if `0 < d` and the block-band
profiles `lb, ub : ℕ → ℕ` satisfy `A₀ + i * K ≤ lb i` and `ub i ≤ B₀ + i * K` for all
`1 ≤ i ≤ m`, then any ensemble `s ⊆ blockBandCodebook A d m Emax lb ub` satisfies the linear-band
Popoviciu variance and EDI bounds for all `1 ≤ t` and `t + W ≤ m`. -/
theorem blockBandCodebook_windowEnergy_variance_and_edi_le
    {A : Finset ℕ} {d m Emax : ℕ} {lb ub : ℕ → ℕ}
    (hd : 0 < d) (s : Finset (Fin (d * m) → ℕ))
    (hs : s ⊆ blockBandCodebook A d m Emax lb ub)
    (p : (Fin (d * m) → ℕ) → ℝ)
    (hp_nn : ∀ w ∈ s, 0 ≤ p w) (hp_sum : ∑ w ∈ s, p w = 1)
    {A₀ B₀ K : ℤ}
    (hlb : ∀ i : ℕ, 1 ≤ i → i ≤ m → A₀ + (i : ℤ) * K ≤ (lb i : ℤ))
    (hub : ∀ i : ℕ, 1 ≤ i → i ≤ m → (ub i : ℤ) ≤ B₀ + (i : ℤ) * K)
    {t W : ℕ} (ht : 1 ≤ t) (htW : t + W ≤ m) :
    finsetVariance s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) ≤
        ((B₀ - A₀ : ℤ) : ℝ) ^ 2 ∧
      (0 < finsetExpectation s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) →
        finsetDispersionIndex s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ)) ≤
          ((B₀ - A₀ : ℤ) : ℝ) ^ 2 /
            finsetExpectation s p (fun w ↦ (finWindowSlotEnergy W w t : ℝ))) := by
  refine windowEnergy_variance_and_edi_le_of_linearBand s p hp_nn hp_sum (K := K) ?_ ht htW
  intro w hw i hi1 him
  obtain ⟨hlo, hhi⟩ := finPartialEnergy_sandwiched_of_mem_blockBand (hs hw) hd hi1 him
  rw [Nat.mul_comm i d]
  have hlo' : (lb i : ℤ) ≤ (finPartialEnergy w (d * i) : ℤ) := by exact_mod_cast hlo
  have hhi' : (finPartialEnergy w (d * i) : ℤ) ≤ (ub i : ℤ) := by exact_mod_cast hhi
  exact ⟨(hlb i hi1 him).trans hlo', hhi'.trans (hub i hi1 him)⟩

end LinearBandDispersion

/-! ### 5. Concrete Finite-Alphabet Witnesses -/

section Witnesses

private lemma oddAmplitudeAlphabet_two_eq : oddAmplitudeAlphabet 2 = {1, 3} := by
  rw [oddAmplitudeAlphabet_def]; decide

private lemma finPartialEnergy_three (w : Fin 3 → ℕ) :
    finPartialEnergy w 3 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [finPartialEnergy_succ w (by decide), finPartialEnergy_succ w (by decide),
    finPartialEnergy_succ w (by decide), finPartialEnergy_zero]
  simp

private lemma finPartialEnergy_two_of_four (w : Fin 4 → ℕ) :
    finPartialEnergy w 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [finPartialEnergy_succ w (by decide), finPartialEnergy_succ w (by decide),
    finPartialEnergy_zero]
  simp

private lemma finPartialEnergy_four (w : Fin 4 → ℕ) :
    finPartialEnergy w 4 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
  rw [finPartialEnergy_succ w (by decide), finPartialEnergy_succ w (by decide),
    finPartialEnergy_two_of_four]
  simp [add_assoc]

private lemma card_four_of_ne {α : Type*} [DecidableEq α] {x₀ x₁ x₂ x₃ : α}
    (h01 : x₀ ∉ ({x₁, x₂, x₃} : Finset α)) (h12 : x₁ ∉ ({x₂, x₃} : Finset α))
    (h23 : x₂ ∉ ({x₃} : Finset α)) :
    ({x₀, x₁, x₂, x₃} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem h12,
    Finset.card_insert_of_notMem h23, Finset.card_singleton]

private lemma essCodebook_two_three_eleven_eq :
    essCodebook (oddAmplitudeAlphabet 2) 3 11 =
      ({![1, 1, 1], ![1, 1, 3], ![1, 3, 1], ![3, 1, 1]} : Finset (Fin 3 → ℕ)) := by
  ext w
  rw [mem_essCodebook_iff, finPartialEnergy_three]
  simp only [oddAmplitudeAlphabet_two_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hwA, hE⟩
    have hw_eq : w = ![w 0, w 1, w 2] := by ext k; fin_cases k <;> rfl
    rw [hw_eq]
    rcases hwA 0 with h0 | h0 <;> rcases hwA 1 with h1 | h1 <;>
      rcases hwA 2 with h2 | h2 <;> simp [h0, h1, h2] at hE ⊢
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨fun k ↦ by fin_cases k <;> simp, by norm_num⟩

private lemma blockBandCodebook_two_two_twenty_eq :
    blockBandCodebook (oddAmplitudeAlphabet 2) 2 2 20
        (fun j ↦ 8 * j - 2) (fun j ↦ 8 * j + 4) =
      ({![1, 3, 1, 3], ![1, 3, 3, 1], ![3, 1, 1, 3], ![3, 1, 3, 1]} : Finset (Fin 4 → ℕ)) := by
  have hmem : ∀ w : Fin 4 → ℕ,
      w 0 ^ 2 + w 1 ^ 2 = 10 → w 2 ^ 2 + w 3 ^ 2 = 10 → (∀ k : Fin 4, w k = 1 ∨ w k = 3) →
      w ∈ blockBandCodebook (oddAmplitudeAlphabet 2) 2 2 20
        (fun j ↦ 8 * j - 2) (fun j ↦ 8 * j + 4) := by
    intro w h12 h34 hwA
    rw [mem_blockBandCodebook_iff_of_pos (by norm_num : 0 < 2)]
    refine ⟨fun k ↦ by simp [oddAmplitudeAlphabet_two_eq, hwA k], ?_, fun i hi1 him ↦ ?_⟩
    · have hE4 : finPartialEnergy w (2 * 2) = 20 := by
        change finPartialEnergy w 4 = 20; rw [finPartialEnergy_four]; omega
      omega
    · interval_cases i
      · have hE2 : finPartialEnergy w (2 * 1) = 10 := by
          change finPartialEnergy w 2 = 10; rw [finPartialEnergy_two_of_four]; omega
        omega
      · have hE4 : finPartialEnergy w (2 * 2) = 20 := by
          change finPartialEnergy w 4 = 20; rw [finPartialEnergy_four]; omega
        omega
  ext w
  constructor
  · intro hw
    rw [mem_blockBandCodebook_iff_of_pos (by norm_num : 0 < 2)] at hw
    rcases hw with ⟨hwA, _, hband⟩
    have h1 := hband 1 (by norm_num) (by norm_num)
    have h2 : 14 ≤ finPartialEnergy w 4 ∧ finPartialEnergy w 4 ≤ 20 :=
      hband 2 (by norm_num) (by norm_num)
    simp only [mul_one] at h1
    rw [finPartialEnergy_two_of_four] at h1
    rw [finPartialEnergy_four] at h2
    have hwA' : ∀ k : Fin 4, w k = 1 ∨ w k = 3 := fun k ↦ by
      simpa [oddAmplitudeAlphabet_two_eq] using hwA k
    have hw_eq : w = ![w 0, w 1, w 2, w 3] := by ext k; fin_cases k <;> rfl
    rw [hw_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hwA' 0 with hw0 | hw0 <;> rcases hwA' 1 with hw1 | hw1 <;>
      rcases hwA' 2 with hw2 | hw2 <;> rcases hwA' 3 with hw3 | hw3 <;>
      simp [hw0, hw1, hw2, hw3] at h1 h2 ⊢
  · intro hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      exact hmem _ (by norm_num) (by norm_num) (fun k ↦ by fin_cases k <;> simp)

private lemma marginal_C1_val (C : Finset (Fin 3 → ℕ)) (hC : C.Nonempty)
    (hC_eq : C = {![1, 1, 1], ![1, 1, 3], ![1, 3, 1], ![3, 1, 1]}) (hcard : C.card = 4)
    (a : ℕ) (val : ℝ) (k0 k1 k2 k3 : ℕ)
    (hk_sum : ((k0 + k1 + k2 + k3 : ℕ) : ℝ) / 12 = val)
    (c0 : (Finset.univ.filter fun k : Fin 3 ↦ (![1, 1, 1] : Fin 3 → ℕ) k = a).card = k0)
    (c1 : (Finset.univ.filter fun k : Fin 3 ↦ (![1, 1, 3] : Fin 3 → ℕ) k = a).card = k1)
    (c2 : (Finset.univ.filter fun k : Fin 3 ↦ (![1, 3, 1] : Fin 3 → ℕ) k = a).card = k2)
    (c3 : (Finset.univ.filter fun k : Fin 3 ↦ (![3, 1, 1] : Fin 3 → ℕ) k = a).card = k3) :
    marginalAmplitudePMF C hC (by norm_num) a = ENNReal.ofReal val := by
  have h01 : (![1, 1, 1] : Fin 3 → ℕ) ∉ ({![1, 1, 3], ![1, 3, 1], ![3, 1, 1]} : Finset _) := by
    simp [funext_iff, Fin.forall_fin_succ]
  have h12 : (![1, 1, 3] : Fin 3 → ℕ) ∉ ({![1, 3, 1], ![3, 1, 1]} : Finset _) := by
    simp [funext_iff, Fin.forall_fin_succ]
  have h23 : (![1, 3, 1] : Fin 3 → ℕ) ∉ ({![3, 1, 1]} : Finset _) := by
    simp [funext_iff, Fin.forall_fin_succ]
  have hcnt : (∑ w ∈ C, ∑ k : Fin 3, if w k = a then (1 : ℝ) else 0) =
      ((k0 + k1 + k2 + k3 : ℕ) : ℝ) := by
    rw [hC_eq, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
      Finset.sum_singleton]
    simp [c0, c1, c2, c3]; ring
  have htr : (marginalAmplitudePMF C hC (by norm_num) a).toReal = val := by
    rw [toReal_marginalAmplitudePMF_apply, hcnt, hcard]
    calc ((k0 + k1 + k2 + k3 : ℕ) : ℝ) / ((3 : ℕ) * (4 : ℕ) : ℝ)
        = ((k0 + k1 + k2 + k3 : ℕ) : ℝ) / 12 := by norm_num
      _ = val := hk_sum
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ a), htr]

/-- Concrete witness on `(oddAmplitudeAlphabet 2, N = 3, Emax = 11)` demonstrating strictly
positive finite-length rate loss `4 / 3 - (3 / 4) * Real.logb 2 3 > 0`, exact shaping rate
`2 / 3`, dyadic shaping rate `2 / 3`, and unshaped rate loss `1 / 3`. -/
private theorem rateLoss_pos_witness :
    ∃ (C : Finset (Fin 3 → ℕ)) (hC : C.Nonempty),
      C = essCodebook (oddAmplitudeAlphabet 2) 3 11 ∧
      C.card = 4 ∧
      shapingRate C = 2 / 3 ∧
      dyadicShapingRate C = 2 / 3 ∧
      finiteLengthRateLoss C hC (by norm_num) = 4 / 3 - (3 / 4) * Real.logb 2 3 ∧
      0 < finiteLengthRateLoss C hC (by norm_num) ∧
      unshapedRateLoss (oddAmplitudeAlphabet 2) C = 1 / 3 := by
  let C : Finset (Fin 3 → ℕ) := essCodebook (oddAmplitudeAlphabet 2) 3 11
  have hC_eq : C = {![1, 1, 1], ![1, 1, 3], ![1, 3, 1], ![3, 1, 1]} :=
    essCodebook_two_three_eleven_eq
  have hC : C.Nonempty := by rw [hC_eq]; simp
  have hcard : C.card = 4 := by
    rw [hC_eq]
    exact card_four_of_ne (by simp [funext_iff, Fin.forall_fin_succ])
      (by simp [funext_iff, Fin.forall_fin_succ]) (by simp [funext_iff, Fin.forall_fin_succ])
  have hrate : shapingRate C = 2 / 3 := by
    rw [shapingRate_def, hcard, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow]
    simp
  have hdyad : dyadicShapingRate C = 2 / 3 := by
    rw [dyadicShapingRate_def, hcard, show Nat.log 2 4 = 2 by decide]; norm_num
  have hCA : ∀ w ∈ C, ∀ k, w k ∈ oddAmplitudeAlphabet 2 := fun w hw k ↦
    (mem_essCodebook_iff.mp hw).1 k
  have hm1 : marginalAmplitudePMF C hC (by norm_num) 1 = 3 / 4 := by
    rw [marginal_C1_val C hC hC_eq hcard 1 (3 / 4) 3 2 2 2 (by norm_num)
      (by decide) (by decide) (by decide) (by decide),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hm3 : marginalAmplitudePMF C hC (by norm_num) 3 = 1 / 4 := by
    rw [marginal_C1_val C hC hC_eq hcard 3 (1 / 4) 0 1 1 1 (by norm_num)
      (by decide) (by decide) (by decide) (by decide),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hloss : finiteLengthRateLoss C hC (by norm_num) = 4 / 3 - (3 / 4) * Real.logb 2 3 := by
    rw [finiteLengthRateLoss_eq_sum C hC (by norm_num) hCA, oddAmplitudeAlphabet_two_eq,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), hm1, hm3, hrate]
    have htr34 : ((3 / 4 : ℝ≥0∞)).toReal = 3 / 4 := by norm_num
    have htr14 : ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 := by norm_num
    rw [htr34, htr14, Real.negMulLog, Real.negMulLog,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, ← Real.log_div_log]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp; ring
  have hpos : 0 < finiteLengthRateLoss C hC (by norm_num) := by
    rw [hloss]
    have hlog : 9 * Real.log 3 < 16 * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) ^ 9 < 2 ^ 16)
    have hlogb : Real.logb 2 3 < 16 / 9 := by
      rw [← Real.log_div_log, div_lt_iff₀ (Real.log_pos one_lt_two)]; linarith
    linarith
  have hunsh : unshapedRateLoss (oddAmplitudeAlphabet 2) C = 1 / 3 := by
    rw [unshapedRateLoss_def, card_oddAmplitudeAlphabet, hrate]; simp; norm_num
  exact ⟨C, hC, rfl, hcard, hrate, hdyad, hloss, hpos, hunsh⟩

/-- Concrete witness on the `4`-dimensional (`d = 2, m = 2`) block-band codebook over
`oddAmplitudeAlphabet 2` with linear band `[8j - 2, 8j + 4]`: every codeword has constant
`1`-slot energy `10`, so the ensemble variance and Energy Dispersion Index vanish identically. -/
private theorem constantWindowEnergy_edi_zero_witness :
    ∃ C : Finset (Fin 4 → ℕ),
      C = blockBandCodebook (oddAmplitudeAlphabet 2) 2 2 20
        (fun j ↦ 8 * j - 2) (fun j ↦ 8 * j + 4) ∧
      C.Nonempty ∧
      C.card = 4 ∧
      (∀ w ∈ C, ∀ t ≤ 1, finWindowSlotEnergy (d := 2) (m := 2) 1 w t = 10) ∧
      ∀ t ≤ 1,
        let p : (Fin 4 → ℕ) → ℝ := fun _ ↦ (C.card : ℝ)⁻¹
        let X : (Fin 4 → ℕ) → ℝ := fun w ↦ (finWindowSlotEnergy (d := 2) (m := 2) 1 w t : ℝ)
        finsetExpectation C p X = 10 ∧
        finsetVariance C p X = 0 ∧
        finsetDispersionIndex C p X = 0 := by
  let C : Finset (Fin 4 → ℕ) :=
    blockBandCodebook (oddAmplitudeAlphabet 2) 2 2 20 (fun j ↦ 8 * j - 2) (fun j ↦ 8 * j + 4)
  have hC_eq : C = {![1, 3, 1, 3], ![1, 3, 3, 1], ![3, 1, 1, 3], ![3, 1, 3, 1]} :=
    blockBandCodebook_two_two_twenty_eq
  have hC : C.Nonempty := by rw [hC_eq]; simp
  have hcard : C.card = 4 := by
    rw [hC_eq]
    exact card_four_of_ne (by simp [funext_iff, Fin.forall_fin_succ])
      (by simp [funext_iff, Fin.forall_fin_succ]) (by simp [funext_iff, Fin.forall_fin_succ])
  have hwin : ∀ w ∈ C, ∀ t ≤ 1, finWindowSlotEnergy (d := 2) (m := 2) 1 w t = 10 := by
    rw [hC_eq]
    intro w hw t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    interval_cases t <;> rcases hw with rfl | rfl | rfl | rfl <;>
      simp [finWindowSlotEnergy_def, finSlotEnergy_def]
  refine ⟨C, rfl, hC, hcard, hwin, fun t ht ↦ ?_⟩
  dsimp only
  have hp_sum : ∑ _w ∈ C, (C.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
  have hX : ∀ w ∈ C, ((finWindowSlotEnergy (d := 2) (m := 2) 1 w t : ℕ) : ℝ) = 10 :=
    fun w hw ↦ by exact_mod_cast hwin w hw t ht
  have hE : finsetExpectation C (fun _ ↦ (C.card : ℝ)⁻¹)
      (fun w ↦ (finWindowSlotEnergy (d := 2) (m := 2) 1 w t : ℝ)) = 10 := by
    rw [finsetExpectation_def, Finset.sum_congr rfl fun w hw ↦ by rw [hX w hw],
      ← Finset.sum_mul, hp_sum, one_mul]
  exact ⟨hE, finsetVariance_eq_zero_of_const hp_sum 10 hX,
    finsetDispersionIndex_eq_zero_of_const hp_sum 10 hX⟩

/-- Concrete witness demonstrating strict kurtosis `1 < finsetKurtosis` on a unimodal 3-point
ensemble and exact Popoviciu variance equality `finsetVariance s p X = ((b - a) / 2) ^ 2` on the
two-point `2`-dimensional codebook `{![1, 1], ![3, 3]}`. -/
private theorem popoviciu_and_kurtosis_witness :
    (∃ (s : Finset ℕ) (p X : ℕ → ℝ),
      (∀ i ∈ s, 0 ≤ p i) ∧ ∑ i ∈ s, p i = 1 ∧
      0 < finsetVariance s p X ∧ 1 < finsetKurtosis s p X) ∧
    (∃ (s : Finset (Fin 2 → ℕ)) (p : (Fin 2 → ℕ) → ℝ),
      (∀ w ∈ s, 0 ≤ p w) ∧ ∑ w ∈ s, p w = 1 ∧
      (∀ w ∈ s, (finWindowSlotEnergy (d := 2) (m := 1) 1 w 0 : ℝ) ∈ Set.Icc (2 : ℝ) 18) ∧
      finsetExpectation s p (fun w ↦ (finWindowSlotEnergy (d := 2) (m := 1) 1 w 0 : ℝ)) = 10 ∧
      finsetVariance s p (fun w ↦ (finWindowSlotEnergy (d := 2) (m := 1) 1 w 0 : ℝ)) =
        ((18 - 2 : ℝ) / 2) ^ 2 ∧
      finsetDispersionIndex s p (fun w ↦ (finWindowSlotEnergy (d := 2) (m := 1) 1 w 0 : ℝ)) =
        32 / 5) := by
  refine ⟨?_, ?_⟩
  · let s : Finset ℕ := {0, 1, 2}
    let p : ℕ → ℝ := fun i ↦ if i = 1 then 1 / 2 else 1 / 4
    let X : ℕ → ℝ := fun i ↦ (i : ℝ)
    have hp_nn : ∀ i ∈ s, 0 ≤ p i := fun i _ ↦ by dsimp [p]; split_ifs <;> norm_num
    have hp_sum : ∑ i ∈ s, p i = 1 := by
      simp [s, p, Finset.sum_insert, Finset.sum_singleton]; norm_num
    have hE : finsetExpectation s p X = 1 := by
      simp [finsetExpectation_def, s, p, X, Finset.sum_insert, Finset.sum_singleton]; norm_num
    have hvar : finsetVariance s p X = 1 / 2 := by
      rw [finsetVariance_def, hE]
      simp [s, p, X, Finset.sum_insert, Finset.sum_singleton]; norm_num
    have hm4 : finsetFourthCentralMoment s p X = 1 / 2 := by
      rw [finsetFourthCentralMoment_def, hE]
      simp [s, p, X, Finset.sum_insert, Finset.sum_singleton]; norm_num
    have hkurt : finsetKurtosis s p X = 2 := by
      rw [finsetKurtosis_def, hm4, hvar]; norm_num
    exact ⟨s, p, X, hp_nn, hp_sum, by linarith, by linarith⟩
  · let u₀ : Fin 2 → ℕ := ![1, 1]
    let u₁ : Fin 2 → ℕ := ![3, 3]
    have h01 : u₀ ≠ u₁ := by simp [u₀, u₁, funext_iff]
    let s : Finset (Fin 2 → ℕ) := {u₀, u₁}
    let p : (Fin 2 → ℕ) → ℝ := fun _ ↦ 1 / 2
    let X : (Fin 2 → ℕ) → ℝ := fun w ↦ (finWindowSlotEnergy (d := 2) (m := 1) 1 w 0 : ℝ)
    have hX0 : X u₀ = 2 := by
      simp [X, finWindowSlotEnergy_def, finSlotEnergy_def, u₀]; norm_num
    have hX1 : X u₁ = 18 := by
      simp [X, finWindowSlotEnergy_def, finSlotEnergy_def, u₁]; norm_num
    have hp_nn : ∀ w ∈ s, 0 ≤ p w := fun _ _ ↦ by norm_num
    have hp_sum : ∑ w ∈ s, p w = 1 := by rw [Finset.sum_pair h01]; norm_num
    have hIcc : ∀ w ∈ s, X w ∈ Set.Icc (2 : ℝ) 18 := by
      intro w hw
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> [rw [hX0]; rw [hX1]] <;> constructor <;> norm_num
    have hE : finsetExpectation s p X = 10 := by
      rw [finsetExpectation_def, Finset.sum_pair h01, hX0, hX1]; norm_num
    have hvar : finsetVariance s p X = ((18 - 2 : ℝ) / 2) ^ 2 := by
      rw [finsetVariance_def, Finset.sum_pair h01, hE, hX0, hX1]; norm_num
    have hedi : finsetDispersionIndex s p X = 32 / 5 := by
      rw [finsetDispersionIndex_def, hvar, hE]; norm_num
    exact ⟨s, p, hp_nn, hp_sum, hIcc, hE, hvar, hedi⟩

end Witnesses

end

end PaperLib.InformationTheory.SphereShaping
