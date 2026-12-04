/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Matrix.Normed

/-!
# $\ell_\infty$ Lipschitz Constants for Feedforward Neural Networks

Establishes quantitative $\ell_\infty$ Lipschitz constants and global `LipschitzWith` certificates
for dimension casts (`NeuralNetwork.castVec`), coordinatewise activations
(`NeuralNetwork.multidimAct`), affine layers (`NeuralNetwork.AffineLayer.linfLipConst`, matching
Mathlib's induced `ℓ_∞` matrix operator norm `Matrix.linfty_opNNNorm_def`), layered chains
(`NeuralNetwork.ANNChain.linfLipConst`), and bundled feedforward networks
(`NeuralNetwork.ANN.linfLipConst`), including specialization to `Real.leakyRelu α` for
`0 ≤ α ≤ 1` and a counterexample when `α = 2`.

## Main declarations

- `NeuralNetwork.lipschitzWith_castVec`, `NeuralNetwork.lipschitzWith_multidimAct`.
- `NeuralNetwork.AffineLayer.linfLipConst`, `NeuralNetwork.AffineLayer.linfLipConst_def`,
  `NeuralNetwork.AffineLayer.linfLipConst_eq_linfty_opNNNorm`,
  `NeuralNetwork.AffineLayer.lipschitzWith_eval`.
- `NeuralNetwork.ANNChain.linfLipConst`, `NeuralNetwork.ANNChain.linfLipConst_single`,
  `NeuralNetwork.ANNChain.linfLipConst_cons`, `NeuralNetwork.ANNChain.lipschitzWith_realize`.
- `NeuralNetwork.ANN.linfLipConst`, `NeuralNetwork.ANN.linfLipConst_def`,
  `NeuralNetwork.ANN.linfLipConst_single`, `NeuralNetwork.ANN.lipschitzWith_realize`,
  `NeuralNetwork.ANN.lipschitzWith_realizeAt`,
  `NeuralNetwork.ANN.lipschitzWith_realize_leakyRelu`,
  `NeuralNetwork.ANN.lipschitzWith_realizeAt_leakyRelu`,
  `NeuralNetwork.ANN.not_lipschitzWith_realize_leakyRelu_two`.
-/

public section

namespace NeuralNetwork

noncomputable section

open scoped NNReal

/-- Dimension transport `castVec h` is `1`-Lipschitz in the `ℓ_∞` norm on `Fin n → ℝ`. -/
theorem lipschitzWith_castVec {m n : ℕ} (h : m = n) :
    LipschitzWith 1 (castVec h) := by
  subst h
  have hId : castVec (rfl : m = m) = id := funext castVec_rfl
  rw [hId]
  exact LipschitzWith.id

/-- Coordinatewise application `multidimAct a` of a `Ka`-Lipschitz scalar activation
`a : ℝ → ℝ` is `Ka`-Lipschitz in the `ℓ_∞` norm on `Fin d → ℝ`. -/
theorem lipschitzWith_multidimAct {a : ℝ → ℝ} {Ka : ℝ≥0} (ha : LipschitzWith Ka a) {d : ℕ} :
    LipschitzWith Ka (multidimAct a (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg Ka.coe_nonneg dist_nonneg)]
  intro i
  simp only [multidimAct_apply]
  exact (ha.dist_le_mul (x i) (y i)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) Ka.coe_nonneg)

namespace AffineLayer

/-- Induced `ℓ_∞` matrix operator norm `max_i ∑_j |W_{i,j}|` of an affine layer `L`. -/
def linfLipConst {m n : ℕ} (L : AffineLayer m n) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin m, ‖L.weight i j‖₊

/-- Definitional characterization of `AffineLayer.linfLipConst`. -/
theorem linfLipConst_def {m n : ℕ} (L : AffineLayer m n) :
    L.linfLipConst = Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin m, ‖L.weight i j‖₊ := by
  rfl

/-- `L.linfLipConst` coincides with Mathlib's induced `ℓ_∞` operator norm `‖L.weight‖₊`. -/
theorem linfLipConst_eq_linfty_opNNNorm {m n : ℕ} (L : AffineLayer m n) :
    L.linfLipConst = (open scoped Matrix.Norms.Operator in ‖L.weight‖₊) := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linfty_opNNNorm_def, linfLipConst_def]

/-- Every affine layer `L` is globally `L.linfLipConst`-Lipschitz in the `ℓ_∞` norm. -/
theorem lipschitzWith_eval {m n : ℕ} (L : AffineLayer m n) :
    LipschitzWith L.linfLipConst L.eval := by
  open scoped Matrix.Norms.Operator in
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsub : L.eval x - L.eval y = L.weight.mulVec (x - y) := by
    rw [L.eval_def, L.eval_def, add_sub_add_right_eq_sub, Matrix.mulVec_sub]
  rw [dist_eq_norm, hsub, dist_eq_norm, linfLipConst_eq_linfty_opNNNorm]
  exact_mod_cast Matrix.linfty_opNNNorm_mulVec L.weight (x - y)

end AffineLayer

namespace ANNChain

/-- Product Lipschitz constant of an `ANNChain` for scalar activation Lipschitz bound `Ka`. -/
def linfLipConst (Ka : ℝ≥0) : {m n : ℕ} → ANNChain m n → ℝ≥0
  | _, _, single L => L.linfLipConst
  | _, _, cons head tail => tail.linfLipConst Ka * (Ka * head.linfLipConst)

/-- Single-layer specialization of `ANNChain.linfLipConst`. -/
@[simp]
theorem linfLipConst_single {m n : ℕ} (Ka : ℝ≥0) (L : AffineLayer m n) :
    (single L).linfLipConst Ka = L.linfLipConst := by
  rfl

/-- Cons-layer recurrence of `ANNChain.linfLipConst`. -/
@[simp]
theorem linfLipConst_cons {m k n : ℕ} (Ka : ℝ≥0) (head : AffineLayer m k)
    (tail : ANNChain k n) :
    (cons head tail).linfLipConst Ka = tail.linfLipConst Ka * (Ka * head.linfLipConst) := by
  rfl

/-- If the scalar activation `a` is `Ka`-Lipschitz, then the chain realization `c.realize a` is
globally `(c.linfLipConst Ka)`-Lipschitz in the `ℓ_∞` norm. -/
theorem lipschitzWith_realize {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ} {Ka : ℝ≥0}
    (ha : LipschitzWith Ka a) :
    LipschitzWith (c.linfLipConst Ka) (c.realize a) := by
  induction c with
  | single L => exact L.lipschitzWith_eval
  | cons head tail ih =>
    rw [linfLipConst_cons]
    exact ih.comp ((lipschitzWith_multidimAct ha).comp head.lipschitzWith_eval)

end ANNChain

namespace ANN

/-- Product `ℓ_∞` Lipschitz constant of a bundled `ANN` for scalar activation Lipschitz bound
`Ka`. -/
def linfLipConst (Φ : ANN) (Ka : ℝ≥0) : ℝ≥0 :=
  Φ.chain.linfLipConst Ka

/-- Definitional characterization of `ANN.linfLipConst`. -/
theorem linfLipConst_def (Φ : ANN) (Ka : ℝ≥0) :
    Φ.linfLipConst Ka = Φ.chain.linfLipConst Ka := by
  rfl

/-- Single-layer specialization of `ANN.linfLipConst`. -/
@[simp]
theorem linfLipConst_single {m n : ℕ} (Ka : ℝ≥0) (L : AffineLayer m n) :
    (single L).linfLipConst Ka = L.linfLipConst := by
  rfl

/-- If the scalar activation `a` is `Ka`-Lipschitz, then `Φ.realize a` is globally
`(Φ.linfLipConst Ka)`-Lipschitz in the `ℓ_∞` norm. -/
theorem lipschitzWith_realize (Φ : ANN) {a : ℝ → ℝ} {Ka : ℝ≥0} (ha : LipschitzWith Ka a) :
    LipschitzWith (Φ.linfLipConst Ka) (Φ.realize a) :=
  Φ.chain.lipschitzWith_realize ha

/-- Dimension-transported `ANN.realizeAt a hin hout` is globally `(Φ.linfLipConst Ka)`-Lipschitz
whenever `a` is `Ka`-Lipschitz. -/
theorem lipschitzWith_realizeAt (Φ : ANN) {a : ℝ → ℝ} {Ka : ℝ≥0} (ha : LipschitzWith Ka a)
    {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    LipschitzWith (Φ.linfLipConst Ka) (Φ.realizeAt a hin hout) := by
  have h : Φ.realizeAt a hin hout =
      (castVec hout.symm ∘ Φ.realize a) ∘ castVec hin :=
    rfl
  rw [h]
  simpa only [one_mul, mul_one] using
    ((lipschitzWith_castVec hout.symm).comp (Φ.lipschitzWith_realize ha)).comp
      (lipschitzWith_castVec hin)

/-- For Leaky-ReLU slope `0 ≤ α ≤ 1`, `Φ.realize (Real.leakyRelu α)` is globally
`(Φ.linfLipConst 1)`-Lipschitz in the `ℓ_∞` norm. -/
theorem lipschitzWith_realize_leakyRelu (Φ : ANN) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    LipschitzWith (Φ.linfLipConst 1) (Φ.realize (Real.leakyRelu α)) :=
  Φ.lipschitzWith_realize (Real.lipschitzWith_one_leakyRelu hα0 hα1)

/-- For Leaky-ReLU slope `0 ≤ α ≤ 1`, `Φ.realizeAt (Real.leakyRelu α) hin hout` is globally
`(Φ.linfLipConst 1)`-Lipschitz in the `ℓ_∞` norm. -/
theorem lipschitzWith_realizeAt_leakyRelu (Φ : ANN) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    LipschitzWith (Φ.linfLipConst 1) (Φ.realizeAt (Real.leakyRelu α) hin hout) :=
  Φ.lipschitzWith_realizeAt (Real.lipschitzWith_one_leakyRelu hα0 hα1) hin hout

/-- Sharpness witness for `α ≤ 1`: there exists a depth-2 positive-dimension network `Φ` whose
Leaky-ReLU realization at `α = 2` is not `(Φ.linfLipConst 1)`-Lipschitz. -/
theorem not_lipschitzWith_realize_leakyRelu_two :
    ∃ Φ : ANN, Φ.HasPosDims ∧ Φ.length = 2 ∧
      ¬ LipschitzWith (Φ.linfLipConst 1) (Φ.realize (Real.leakyRelu 2)) := by
  let L₁ : AffineLayer 1 1 := ⟨1, 0⟩
  let L₂ : AffineLayer 1 1 := ⟨1, 0⟩
  let Φ : ANN := ⟨1, 1, ANNChain.cons L₁ (ANNChain.single L₂)⟩
  refine ⟨Φ, ?_, rfl, ?_⟩
  · rw [ANN.hasPosDims_iff]
    intro k hk
    rw [ANN.length_mk, ANNChain.length_cons, ANNChain.length_single] at hk
    match k with
    | 0 => exact by decide
    | 1 => exact by decide
    | 2 => exact by decide
    | _ + 3 => omega
  · intro hLip
    have hconst : Φ.linfLipConst 1 = 1 := by
      simp [Φ, linfLipConst_def, ANNChain.linfLipConst_cons, ANNChain.linfLipConst_single,
        AffineLayer.linfLipConst_def, L₁, L₂]
    have hdist := hLip.dist_le_mul (fun _ ↦ (1 : ℝ)) (0 : Fin 1 → ℝ)
    rw [hconst, NNReal.coe_one, one_mul] at hdist
    have hy1 : Φ.realize (Real.leakyRelu 2) (fun _ ↦ (1 : ℝ)) (0 : Fin 1) = 2 := by
      simp [Φ, ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
        AffineLayer.eval_apply, multidimAct_apply, L₁, L₂, Real.leakyRelu_def,
        Matrix.mulVec, dotProduct]
    have hy0 : Φ.realize (Real.leakyRelu 2) (0 : Fin 1 → ℝ) (0 : Fin 1) = 0 := by
      simp [Φ, ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
        AffineLayer.eval_apply, multidimAct_apply, L₁, L₂, Matrix.mulVec_zero]
    have hle : dist (2 : ℝ) 0 ≤ dist (fun _ : Fin 1 ↦ (1 : ℝ)) (0 : Fin 1 → ℝ) := by
      calc dist (2 : ℝ) 0
        _ = dist (Φ.realize (Real.leakyRelu 2) (fun _ ↦ (1 : ℝ)) (0 : Fin 1))
            (Φ.realize (Real.leakyRelu 2) (0 : Fin 1 → ℝ) (0 : Fin 1)) := by rw [hy1, hy0]
        _ ≤ dist (Φ.realize (Real.leakyRelu 2) (fun _ ↦ (1 : ℝ)))
            (Φ.realize (Real.leakyRelu 2) (0 : Fin 1 → ℝ)) :=
          dist_le_pi_dist _ _ (0 : Fin 1)
        _ ≤ dist (fun _ : Fin 1 ↦ (1 : ℝ)) (0 : Fin 1 → ℝ) := hdist
    have hpi : dist (fun _ : Fin 1 ↦ (1 : ℝ)) (0 : Fin 1 → ℝ) = 1 := by
      rw [dist_eq_norm, sub_zero, pi_norm_const]
      norm_num
    rw [hpi, Real.dist_eq, sub_zero, abs_of_pos (by norm_num)] at hle
    norm_num at hle

end ANN

end

end NeuralNetwork
