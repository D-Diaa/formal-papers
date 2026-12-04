/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.NumericalAnalysis.NeuralNetwork.LinearRelaxation.BackSubstitution

/-!
# Triangle Linear Relaxation for Leaky-ReLU Activations

Develops the symbolic linear relaxation `PaperLib.NumericalAnalysis.leakyReluRelax α I` for the
scalar Leaky-ReLU activation `Real.leakyRelu α x = max x (α * x)` over a closed interval `I`,
proves its regime specializations (`leakyReluRelax_of_nonpos`, `leakyReluRelax_of_nonneg`,
`leakyReluRelax_crossing`), verifies agreement with `PaperLib.NumericalAnalysis.reluRelax` at
`α = 0`, proves exact soundness across all slopes `α ≤ 1` (`isSound_leakyReluRelax`) and the
resulting network enclosure via `PaperLib.NeuralNetwork.ANN.backSubstitute`
(`mem_leakyReluRelax_of_isSound`), and gives a refutation witness when `1 < α`
(`not_isSound_leakyReluRelax_of_one_lt`).

## Main declarations

- `PaperLib.NumericalAnalysis.leakyReluRelax`, `PaperLib.NumericalAnalysis.leakyReluRelax_def`,
  `PaperLib.NumericalAnalysis.leakyReluRelax_of_nonpos`,
  `PaperLib.NumericalAnalysis.leakyReluRelax_of_nonneg`,
  `PaperLib.NumericalAnalysis.leakyReluRelax_crossing`,
  `PaperLib.NumericalAnalysis.leakyReluRelax_zero_eq_reluRelax`.
- `PaperLib.NumericalAnalysis.isSound_leakyReluRelax`,
  `PaperLib.NumericalAnalysis.mem_leakyReluRelax_of_isSound`,
  `PaperLib.NumericalAnalysis.not_isSound_leakyReluRelax_of_one_lt`.

## References

- R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*, SIAM, 2009,
  `doi:10.1137/1.9780898717716`.
- H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh, and L. Daniel, *Efficient Neural Network
  Robustness Certification with General Activation Functions*, Advances in Neural Information
  Processing Systems 31 (NeurIPS 2018), `doi:10.48550/arxiv.1811.00866`.
-/

public section

open _root_.NumericalAnalysis _root_.NeuralNetwork

namespace PaperLib.NumericalAnalysis

noncomputable section

/-- Triangle linear relaxation of `Real.leakyRelu α` (`x ↦ max x (α * x)`) on a closed real
interval `I`:
- Negative (`I.hi ≤ 0`): exact linear function `α * z`.
- Positive (`0 ≤ I.lo`): exact identity `z`.
- Crossing (`I.lo < 0 < I.hi`): lower slope `α` (if `-I.lo ≥ I.hi`) or `1` (otherwise), and upper
  chord joining `(I.lo, α * I.lo)` to `(I.hi, I.hi)`. -/
@[expose] def leakyReluRelax (α : ℝ) (I : RealInterval) : LinearBounds 1 :=
  if I.hi ≤ 0 then
    ⟨⟨fun _ ↦ α, 0⟩, ⟨fun _ ↦ α, 0⟩⟩
  else if 0 ≤ I.lo then
    ⟨⟨fun _ ↦ 1, 0⟩, ⟨fun _ ↦ 1, 0⟩⟩
  else
    { lower := if -I.lo ≥ I.hi then ⟨fun _ ↦ α, 0⟩ else ⟨fun _ ↦ 1, 0⟩
      upper := ⟨fun _ ↦ (I.hi - α * I.lo) / (I.hi - I.lo),
        -((1 - α) * I.lo * I.hi) / (I.hi - I.lo)⟩ }

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.leakyReluRelax`. -/
theorem leakyReluRelax_def (α : ℝ) (I : RealInterval) :
    leakyReluRelax α I =
      if I.hi ≤ 0 then
        ⟨⟨fun _ ↦ α, 0⟩, ⟨fun _ ↦ α, 0⟩⟩
      else if 0 ≤ I.lo then
        ⟨⟨fun _ ↦ 1, 0⟩, ⟨fun _ ↦ 1, 0⟩⟩
      else
        { lower := if -I.lo ≥ I.hi then ⟨fun _ ↦ α, 0⟩ else ⟨fun _ ↦ 1, 0⟩
          upper := ⟨fun _ ↦ (I.hi - α * I.lo) / (I.hi - I.lo),
            -((1 - α) * I.lo * I.hi) / (I.hi - I.lo)⟩ } := by
  rfl

/-- Specialization of `leakyReluRelax` in the nonpositive regime `I.hi ≤ 0`. -/
theorem leakyReluRelax_of_nonpos (α : ℝ) {I : RealInterval} (hhi : I.hi ≤ 0) :
    leakyReluRelax α I = ⟨⟨fun _ ↦ α, 0⟩, ⟨fun _ ↦ α, 0⟩⟩ := by
  rw [leakyReluRelax_def, ite_eq_left hhi]

/-- Specialization of `leakyReluRelax` in the nonnegative regime `0 ≤ I.lo` (`I.hi > 0`). -/
theorem leakyReluRelax_of_nonneg (α : ℝ) {I : RealInterval} (hlo : 0 ≤ I.lo) (hhi : 0 < I.hi) :
    leakyReluRelax α I = ⟨⟨fun _ ↦ 1, 0⟩, ⟨fun _ ↦ 1, 0⟩⟩ := by
  rw [leakyReluRelax_def, ite_eq_right (not_le.mpr hhi), ite_eq_left hlo]

/-- Specialization of `leakyReluRelax` in the crossing regime `I.lo < 0 < I.hi`. -/
theorem leakyReluRelax_crossing (α : ℝ) {I : RealInterval} (hlo : I.lo < 0) (hhi : 0 < I.hi) :
    leakyReluRelax α I =
      { lower := if -I.lo ≥ I.hi then ⟨fun _ ↦ α, 0⟩ else ⟨fun _ ↦ 1, 0⟩
        upper := ⟨fun _ ↦ (I.hi - α * I.lo) / (I.hi - I.lo),
          -((1 - α) * I.lo * I.hi) / (I.hi - I.lo)⟩ } := by
  rw [leakyReluRelax_def, ite_eq_right (not_le.mpr hhi), ite_eq_right (not_le.mpr hlo)]

private lemma reluRelax_of_nonpos {I : RealInterval} (hhi : I.hi ≤ 0) :
    reluRelax I = ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ :=
  ite_eq_left hhi

private lemma reluRelax_of_nonneg {I : RealInterval} (hlo : 0 ≤ I.lo) (hhi : 0 < I.hi) :
    reluRelax I = ⟨⟨fun _ ↦ 1, 0⟩, ⟨fun _ ↦ 1, 0⟩⟩ :=
  (ite_eq_right (not_le.mpr hhi)).trans (ite_eq_left hlo)

private lemma reluRelax_crossing {I : RealInterval} (hlo : I.lo < 0) (hhi : 0 < I.hi) :
    reluRelax I =
      { lower := if -I.lo ≥ I.hi then ⟨0, 0⟩ else ⟨fun _ ↦ 1, 0⟩
        upper := ⟨fun _ ↦ I.hi / (I.hi - I.lo), -(I.lo * I.hi) / (I.hi - I.lo)⟩ } :=
  (ite_eq_right (not_le.mpr hhi)).trans (ite_eq_right (not_le.mpr hlo))

/-- At slope `α = 0`, `leakyReluRelax 0 I` coincides with `reluRelax I`. -/
theorem leakyReluRelax_zero_eq_reluRelax (I : RealInterval) :
    leakyReluRelax 0 I = reluRelax I := by
  by_cases hhi : I.hi ≤ 0
  · rw [leakyReluRelax_of_nonpos 0 hhi, reluRelax_of_nonpos hhi]
    ext _ <;> simp
  · have hhi_pos : 0 < I.hi := lt_of_not_ge hhi
    by_cases hlo : 0 ≤ I.lo
    · rw [leakyReluRelax_of_nonneg 0 hlo hhi_pos, reluRelax_of_nonneg hlo hhi_pos]
    · have hlo_neg : I.lo < 0 := lt_of_not_ge hlo
      rw [leakyReluRelax_crossing 0 hlo_neg hhi_pos, reluRelax_crossing hlo_neg hhi_pos]
      by_cases hcmp : -I.lo ≥ I.hi
      · rw [ite_eq_left hcmp, ite_eq_left hcmp]
        ext _ <;> simp [sub_zero, one_mul]
      · rw [ite_eq_right hcmp, ite_eq_right hcmp]
        ext _ <;> simp [sub_zero, one_mul]

private lemma leakyRelu_eq_mul_of_nonpos {α x : ℝ} (hα : α ≤ 1) (hx : x ≤ 0) :
    Real.leakyRelu α x = α * x := by
  rw [Real.leakyRelu_def, max_eq_right]
  nlinarith

private lemma leakyRelu_eq_self_of_nonneg {α x : ℝ} (hα : α ≤ 1) (hx : 0 ≤ x) :
    Real.leakyRelu α x = x := by
  rw [Real.leakyRelu_def, max_eq_left]
  nlinarith

/-- Soundness of `leakyReluRelax α I` for `Real.leakyRelu α` on `RealBox.singleton I` under the
sharp convexity condition `α ≤ 1`. -/
theorem isSound_leakyReluRelax {α : ℝ} (hα : α ≤ 1) (I : RealInterval) :
    (leakyReluRelax α I).IsSound (fun z ↦ Real.leakyRelu α (z 0)) (RealBox.singleton I) := by
  rw [LinearBounds.isSound_iff]
  intro z hz
  rw [RealBox.mem_singleton_iff, RealInterval.mem_def] at hz
  by_cases hhi : I.hi ≤ 0
  · rw [leakyReluRelax_of_nonpos α hhi]
    have hx : z 0 ≤ 0 := hz.2.trans hhi
    simp [AffineBound.eval_apply, leakyRelu_eq_mul_of_nonpos hα hx]
  · have hhi_pos : 0 < I.hi := lt_of_not_ge hhi
    by_cases hlo : 0 ≤ I.lo
    · rw [leakyReluRelax_of_nonneg α hlo hhi_pos]
      have hx : 0 ≤ z 0 := hlo.trans hz.1
      simp [AffineBound.eval_apply, leakyRelu_eq_self_of_nonneg hα hx]
    · have hlo_neg : I.lo < 0 := lt_of_not_ge hlo
      have hden : 0 < I.hi - I.lo := sub_pos.mpr (hlo_neg.trans hhi_pos)
      rw [leakyReluRelax_crossing α hlo_neg hhi_pos]
      refine ⟨?_, ?_⟩
      · split_ifs
        · simp [AffineBound.eval_apply, Real.leakyRelu_def]
        · simp [AffineBound.eval_apply, Real.leakyRelu_def]
      · simp only [AffineBound.eval_apply, Fin.sum_univ_one]
        have h1 : z 0 ≤ ((I.hi - α * I.lo) / (I.hi - I.lo)) * z 0 +
            -((1 - α) * I.lo * I.hi) / (I.hi - I.lo) := by
          have hnum : 0 ≤ (1 - α) * (-I.lo) * (I.hi - z 0) :=
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hα) (neg_nonneg.mpr hlo_neg.le))
              (sub_nonneg.mpr hz.2)
          have hdiff : ((I.hi - α * I.lo) / (I.hi - I.lo)) * z 0 +
              -((1 - α) * I.lo * I.hi) / (I.hi - I.lo) - z 0 =
              ((1 - α) * (-I.lo) * (I.hi - z 0)) / (I.hi - I.lo) := by
            field_simp [hden.ne']
            ring
          linarith [div_nonneg hnum hden.le]
        have h2 : α * z 0 ≤ ((I.hi - α * I.lo) / (I.hi - I.lo)) * z 0 +
            -((1 - α) * I.lo * I.hi) / (I.hi - I.lo) := by
          have hnum : 0 ≤ (1 - α) * I.hi * (z 0 - I.lo) :=
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hα) hhi_pos.le) (sub_nonneg.mpr hz.1)
          have hdiff : ((I.hi - α * I.lo) / (I.hi - I.lo)) * z 0 +
              -((1 - α) * I.lo * I.hi) / (I.hi - I.lo) - α * z 0 =
              ((1 - α) * I.hi * (z 0 - I.lo)) / (I.hi - I.lo) := by
            field_simp [hden.ne']
            ring
          linarith [div_nonneg hnum hden.le]
        rw [Real.leakyRelu_def]
        exact max_le h1 h2

/-- Concrete interval enclosure for a neural network realized with `Real.leakyRelu α` (`α ≤ 1`) via
`PaperLib.NeuralNetwork.ANN.backSubstitute (leakyReluRelax α) B`. -/
theorem mem_leakyReluRelax_of_isSound {α : ℝ} (hα : α ≤ 1) (Φ : ANN)
    (B : RealBox Φ.inDim) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) (i : Fin Φ.outDim) :
    ((PaperLib.NeuralNetwork.ANN.backSubstitute Φ (leakyReluRelax α) B i).boundInterval B).mem
      (Φ.realize (Real.leakyRelu α) x i) :=
  LinearBounds.mem_boundInterval_of_isSound
    (PaperLib.NeuralNetwork.ANN.isSound_backSubstitute Φ (leakyReluRelax α)
      (isSound_leakyReluRelax hα) B i) hx

/-- Sharpness of `α ≤ 1`: whenever `1 < α`, the upper secant of `leakyReluRelax α [-1, 1]` falls
strictly below `Real.leakyRelu α 0 = 0`, refuting soundness on `[-1, 1]`. -/
theorem not_isSound_leakyReluRelax_of_one_lt {α : ℝ} (hα : 1 < α) :
    ∃ I : RealInterval, ¬ (leakyReluRelax α I).IsSound (fun z ↦ Real.leakyRelu α (z 0))
      (RealBox.singleton I) := by
  let I : RealInterval := ⟨-1, 1, by norm_num⟩
  refine ⟨I, fun hSound ↦ ?_⟩
  have hmem : (RealBox.singleton I).mem (0 : Fin 1 → ℝ) :=
    (RealBox.mem_singleton_iff I 0).mpr ⟨by norm_num, by norm_num⟩
  have hup := (LinearBounds.isSound_iff _ _ _).mp hSound 0 hmem |>.2
  rw [leakyReluRelax_crossing α (by norm_num : I.lo < 0) (by norm_num : (0 : ℝ) < I.hi)] at hup
  simp only [AffineBound.eval_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    Real.leakyRelu_zero, I] at hup
  linarith

end

end PaperLib.NumericalAnalysis
