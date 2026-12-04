module

public import PaperLib.Analysis.Calculus.EuclideanJacobian
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Parameter Jacobians and Reverse-Mode Backpropagation for `ANNChain`

This module extends the canonical feedforward network carrier `NeuralNetwork.ANNChain`
(`PaperLib.NumericalAnalysis.NeuralNetwork.Defs`) with flattened Euclidean parameter
packing, vector-valued hidden activation schedules, explicit input and parameter Jacobian matrices
via `CalculusMatrix.euclideanJacobianMat`, and reverse-mode parameter backpropagation.

All results are proved under standard Lean axioms.

## Main declarations

- `NeuralNetwork.affineLayerOfParams`, `NeuralNetwork.affineLayerOfParams_packWeightBias`,
  `NeuralNetwork.affinePreAct`, `NeuralNetwork.affinePreAct_ofLp`: bijective identification
  between flattened Euclidean parameter vectors and `NeuralNetwork.AffineLayer`.
- `NeuralNetwork.oneLayerParamJacobian`, `NeuralNetwork.oneLayerParamFDerivCLM`,
  `NeuralNetwork.affineInputFDerivCLM`, `NeuralNetwork.hasFDerivAt_affinePreAct`,
  `NeuralNetwork.differentiableAt_affinePreAct`,
  `NeuralNetwork.euclideanJacobianMat_affinePreAct`, `NeuralNetwork.gradient_oneLayer_loss`,
  `NeuralNetwork.hasFDerivAt_affineInput`, `NeuralNetwork.euclideanJacobianMat_affineInput`:
  single-layer parameter and input Jacobians and loss gradients.
- `NeuralNetwork.ANNChain.VectorActSchedule`, `NeuralNetwork.ANNChain.elemActSchedule`,
  `NeuralNetwork.ANNChain.paramBlockDim`, `NeuralNetwork.ANNChain.paramBlockDim_eq_paramCount`,
  `NeuralNetwork.ANNChain.packParams`, `NeuralNetwork.ANNChain.headParams`,
  `NeuralNetwork.ANNChain.tailParams`, `NeuralNetwork.ANNChain.evalPreAct`,
  `NeuralNetwork.ANNChain.evalPreAct_elemActSchedule_eq_realize`: multi-layer parameter packing,
  forward pre-activation evaluation, and bridge to `ANNChain.realize`.
- `NeuralNetwork.ANNChain.DifferentiableAtInput`, `NeuralNetwork.ANNChain.inputJacobian`,
  `NeuralNetwork.ANNChain.paramJacobian`, `NeuralNetwork.ANNChain.adjointAtOutput`,
  `NeuralNetwork.ANNChain.backpropParamGrad`,
  `NeuralNetwork.ANNChain.inputJacobian_eq_euclideanJacobianMat`,
  `NeuralNetwork.ANNChain.paramJacobian_eq_euclideanJacobianMat`,
  `NeuralNetwork.ANNChain.adjointAtOutput_eq_inputJacobian_transpose_mulVec`,
  `NeuralNetwork.ANNChain.adjointAtOutput_eq_euclideanJacobianMat_transpose`,
  `NeuralNetwork.ANNChain.backpropParamGrad_eq_paramJacobian_transpose_mulVec`,
  `NeuralNetwork.ANNChain.backpropParamGrad_eq_gradient`: recursive input/parameter Jacobian
  factorizations and reverse-mode parameter gradient theorem.
-/

public section

namespace NeuralNetwork

open scoped Gradient Matrix

/-! ### 1. Single-Layer Affine Parameter Map and Jacobian -/

section OneLayer

/-- Reconstruct an `AffineLayer dIn dOut` from a packed Euclidean parameter vector
`θ ∈ EuclideanSpace ℝ (Fin (dOut * dIn + dOut))`, where weights are stored column-major for
`L.weightᵀ` (equivalently row-major for `L.weight`) followed by the bias vector `L.bias`. -/
@[expose] def affineLayerOfParams (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) : AffineLayer dIn dOut where
  weight := (CalculusMatrix.unpackWeight dIn dOut θ)ᵀ
  bias := CalculusMatrix.unpackBias dIn dOut θ

lemma affineLayerOfParams_def (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    affineLayerOfParams dIn dOut θ =
      ⟨(CalculusMatrix.unpackWeight dIn dOut θ)ᵀ, CalculusMatrix.unpackBias dIn dOut θ⟩ := rfl

@[simp]
lemma affineLayerOfParams_weight (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    (affineLayerOfParams dIn dOut θ).weight = (CalculusMatrix.unpackWeight dIn dOut θ)ᵀ := rfl

@[simp]
lemma affineLayerOfParams_bias (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    (affineLayerOfParams dIn dOut θ).bias = CalculusMatrix.unpackBias dIn dOut θ := rfl

/-- Unpacking a packed `AffineLayer` recovers the original layer. -/
@[simp]
lemma affineLayerOfParams_packWeightBias {dIn dOut : ℕ} (L : AffineLayer dIn dOut) :
    affineLayerOfParams dIn dOut (CalculusMatrix.packWeightBias L.weightᵀ L.bias) = L := by
  ext i j
  · simp [affineLayerOfParams]
  · simp [affineLayerOfParams]

/-- Packing an unpacked parameter vector recovers the original parameter vector. -/
lemma packWeightBias_affineLayerOfParams (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    CalculusMatrix.packWeightBias
      (affineLayerOfParams dIn dOut θ).weightᵀ (affineLayerOfParams dIn dOut θ).bias = θ := by
  simp [affineLayerOfParams]

/-- Single-layer affine pre-activation map `θ ↦ (affineLayerOfParams dIn dOut θ).eval x` as a
map into `EuclideanSpace ℝ (Fin dOut)`. -/
@[expose] def affinePreAct (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) : EuclideanSpace ℝ (Fin dOut) :=
  CalculusMatrix.euclidOfFun ((affineLayerOfParams dIn dOut θ).eval x)

lemma affinePreAct_def (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    affinePreAct dIn dOut x θ =
      CalculusMatrix.euclidOfFun ((affineLayerOfParams dIn dOut θ).eval x) := rfl

/-- Coordinate expansion of `affinePreAct dIn dOut x θ`. -/
lemma affinePreAct_ofLp (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) (i : Fin dOut) :
    (affinePreAct dIn dOut x θ).ofLp i =
      (∑ j : Fin dIn, CalculusMatrix.unpackWeight dIn dOut θ j i * x j) +
        CalculusMatrix.unpackBias dIn dOut θ i := by
  simp [affinePreAct, AffineLayer.eval_def, Matrix.mulVec, dotProduct]

/-- Evaluating `affinePreAct` on packed layer parameters agrees with `L.eval x`. -/
@[simp]
lemma affinePreAct_packWeightBias {dIn dOut : ℕ} (L : AffineLayer dIn dOut) (x : Fin dIn → ℝ) :
    affinePreAct dIn dOut x (CalculusMatrix.packWeightBias L.weightᵀ L.bias) =
      CalculusMatrix.euclidOfFun (L.eval x) := by
  rw [affinePreAct_def, affineLayerOfParams_packWeightBias]

/-- Block parameter Jacobian matrix `[I_{dOut} ⊗ xᵀ | I_{dOut}]` of dimension
`dOut × (dOut * dIn + dOut)`. -/
@[expose] def oneLayerParamJacobian (dIn dOut : ℕ) (x : Fin dIn → ℝ) :
    Matrix (Fin dOut) (Fin (dOut * dIn + dOut)) ℝ :=
  Matrix.of fun i idx ↦
    Fin.addCases
      (fun k : Fin (dOut * dIn) ↦
        if i = (finProdFinEquiv.symm k).1 then x (finProdFinEquiv.symm k).2 else 0)
      (fun r : Fin dOut ↦ if i = r then 1 else 0)
      idx

lemma oneLayerParamJacobian_def (dIn dOut : ℕ) (x : Fin dIn → ℝ) :
    oneLayerParamJacobian dIn dOut x =
      Matrix.of fun i idx ↦
        Fin.addCases
          (fun k : Fin (dOut * dIn) ↦
            if i = (finProdFinEquiv.symm k).1 then x (finProdFinEquiv.symm k).2 else 0)
          (fun r : Fin dOut ↦ if i = r then 1 else 0)
          idx := rfl

/-- Continuous linear map implementing multiplication by `oneLayerParamJacobian dIn dOut x`. -/
noncomputable def oneLayerParamFDerivCLM (dIn dOut : ℕ) (x : Fin dIn → ℝ) :
    EuclideanSpace ℝ (Fin (dOut * dIn + dOut)) →L[ℝ] EuclideanSpace ℝ (Fin dOut) :=
  (WithLp.linearEquiv 2 ℝ (Fin dOut → ℝ)).symm.toContinuousLinearMap.comp
    ((Matrix.mulVecLin (oneLayerParamJacobian dIn dOut x)).toContinuousLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin (dOut * dIn + dOut) → ℝ)).toContinuousLinearMap)

@[simp]
lemma oneLayerParamFDerivCLM_apply (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (dθ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    oneLayerParamFDerivCLM dIn dOut x dθ =
      CalculusMatrix.euclidOfFun ((oneLayerParamJacobian dIn dOut x).mulVec dθ.ofLp) := by rfl

/-- Continuous linear map `dx ↦ euclidOfFun (W *ᵥ dx.ofLp)` giving the input Fréchet derivative
of an affine layer with weight matrix `W : Matrix (Fin dOut) (Fin dIn) ℝ`. -/
noncomputable def affineInputFDerivCLM {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ) :
    EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin dOut) :=
  (WithLp.linearEquiv 2 ℝ (Fin dOut → ℝ)).symm.toContinuousLinearMap.comp
    ((Matrix.mulVecLin W).toContinuousLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin dIn → ℝ)).toContinuousLinearMap)

@[simp]
lemma affineInputFDerivCLM_apply {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (dx : EuclideanSpace ℝ (Fin dIn)) :
    affineInputFDerivCLM W dx = CalculusMatrix.euclidOfFun (W.mulVec dx.ofLp) := by rfl

private lemma oneLayerParamJacobian_mulVec_apply (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (v : Fin (dOut * dIn + dOut) → ℝ) (i : Fin dOut) :
    (oneLayerParamJacobian dIn dOut x).mulVec v i =
      (∑ j : Fin dIn, v (Fin.castAdd dOut (finProdFinEquiv (i, j))) * x j) +
        v (Fin.natAdd (dOut * dIn) i) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  congr 1
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have houter :
        (∑ k : Fin dOut, ∑ j : Fin dIn,
          oneLayerParamJacobian dIn dOut x i (Fin.castAdd dOut (finProdFinEquiv (k, j))) *
            v (Fin.castAdd dOut (finProdFinEquiv (k, j)))) =
        ∑ k : Fin dOut, if i = k then
          ∑ j : Fin dIn, v (Fin.castAdd dOut (finProdFinEquiv (k, j))) * x j else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm :
          ∀ j : Fin dIn,
            oneLayerParamJacobian dIn dOut x i (Fin.castAdd dOut (finProdFinEquiv (k, j))) *
              v (Fin.castAdd dOut (finProdFinEquiv (k, j))) =
              if i = k then v (Fin.castAdd dOut (finProdFinEquiv (k, j))) * x j else 0 := by
        intro j
        rw [oneLayerParamJacobian_def, Matrix.of_apply, Fin.addCases_left,
          Equiv.symm_apply_apply]
        split_ifs <;> simp [mul_comm]
      simp_rw [hterm]
      split_ifs <;> simp
    rw [houter, Finset.sum_ite_eq]
    simp
  · have hbias :
        (∑ r : Fin dOut,
          oneLayerParamJacobian dIn dOut x i (Fin.natAdd (dOut * dIn) r) *
            v (Fin.natAdd (dOut * dIn) r)) =
        ∑ r : Fin dOut, if i = r then v (Fin.natAdd (dOut * dIn) r) else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [oneLayerParamJacobian_def, Matrix.of_apply, Fin.addCases_right]
      split_ifs <;> simp
    rw [hbias, Finset.sum_ite_eq]
    simp

/-- `affinePreAct dIn dOut x` agrees pointwise with `oneLayerParamFDerivCLM dIn dOut x`. -/
lemma affinePreAct_eq_oneLayerParamFDerivCLM (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    affinePreAct dIn dOut x θ = oneLayerParamFDerivCLM dIn dOut x θ := by
  ext i
  rw [affinePreAct_ofLp, oneLayerParamFDerivCLM_apply, CalculusMatrix.euclidOfFun_ofLp,
    oneLayerParamJacobian_mulVec_apply, CalculusMatrix.unpackWeight_def,
    CalculusMatrix.unpackBias_def]
  simp [Matrix.unvecFin_apply]

/-- Fréchet differentiability of `affinePreAct dIn dOut x` with derivative
`oneLayerParamFDerivCLM dIn dOut x`. -/
theorem hasFDerivAt_affinePreAct (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    HasFDerivAt (affinePreAct dIn dOut x) (oneLayerParamFDerivCLM dIn dOut x) θ := by
  have hfn : affinePreAct dIn dOut x = ⇑(oneLayerParamFDerivCLM dIn dOut x) :=
    funext (affinePreAct_eq_oneLayerParamFDerivCLM dIn dOut x)
  exact hfn ▸ (oneLayerParamFDerivCLM dIn dOut x).hasFDerivAt

/-- `affinePreAct dIn dOut x` is Fréchet differentiable at every parameter vector `θ`. -/
theorem differentiableAt_affinePreAct (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    DifferentiableAt ℝ (affinePreAct dIn dOut x) θ :=
  (hasFDerivAt_affinePreAct dIn dOut x θ).differentiableAt

/-- The Euclidean Jacobian matrix of `affinePreAct dIn dOut x` equals
`oneLayerParamJacobian dIn dOut x`. -/
theorem euclideanJacobianMat_affinePreAct (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    CalculusMatrix.euclideanJacobianMat (affinePreAct dIn dOut x) θ =
      oneLayerParamJacobian dIn dOut x := by
  rw [CalculusMatrix.hasFDerivAt_euclideanJacobianMat_eq (hasFDerivAt_affinePreAct dIn dOut x θ)]
  ext i idx
  rw [Matrix.of_apply, oneLayerParamFDerivCLM_apply]
  change ((oneLayerParamJacobian dIn dOut x).mulVec (EuclideanSpace.single idx (1 : ℝ)).ofLp) i = _
  rw [Matrix.mulVec, dotProduct]
  have hsingle :
      ∀ k : Fin (dOut * dIn + dOut),
        oneLayerParamJacobian dIn dOut x i k * (EuclideanSpace.single idx (1 : ℝ)).ofLp k =
          if k = idx then oneLayerParamJacobian dIn dOut x i idx else 0 := by
    intro k
    rw [EuclideanSpace.single, PiLp.single_apply]
    split_ifs with hk
    · subst hk; simp
    · simp
  simp_rw [hsingle, Finset.sum_ite_eq']
  simp

/-- One-layer parameter gradient theorem: for any differentiable loss
`loss : EuclideanSpace ℝ (Fin dOut) → ℝ`, the parameter gradient equals
`(oneLayerParamJacobian dIn dOut x)ᵀ *ᵥ (gradient loss (affinePreAct dIn dOut x θ)).ofLp`. -/
theorem gradient_oneLayer_loss {dIn dOut : ℕ}
    {loss : EuclideanSpace ℝ (Fin dOut) → ℝ}
    (x : Fin dIn → ℝ) (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut)))
    (hloss : DifferentiableAt ℝ loss (affinePreAct dIn dOut x θ)) :
    (gradient (fun t ↦ loss (affinePreAct dIn dOut x t)) θ).ofLp =
      (oneLayerParamJacobian dIn dOut x)ᵀ.mulVec
        (gradient loss (affinePreAct dIn dOut x θ)).ofLp := by
  rw [CalculusMatrix.gradient_comp_eq_euclideanJacobianMat_transpose_mulVec hloss
    (differentiableAt_affinePreAct dIn dOut x θ), euclideanJacobianMat_affinePreAct]

/-- Input Fréchet differentiability of an `AffineLayer` map `u ↦ euclidOfFun (L.eval u.ofLp)`. -/
lemma hasFDerivAt_affineInput {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) :
    HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin dIn) ↦ CalculusMatrix.euclidOfFun (L.eval u.ofLp))
      (affineInputFDerivCLM L.weight) x := by
  have hdecomp :
      (fun u : EuclideanSpace ℝ (Fin dIn) ↦ CalculusMatrix.euclidOfFun (L.eval u.ofLp)) =
        fun u ↦ affineInputFDerivCLM L.weight u + CalculusMatrix.euclidOfFun L.bias := by
    ext u i; rfl
  rw [hdecomp]
  simpa using (affineInputFDerivCLM L.weight).hasFDerivAt.add_const
    (CalculusMatrix.euclidOfFun L.bias)

/-- The Euclidean input Jacobian matrix of an `AffineLayer` equals its weight matrix `L.weight`. -/
lemma euclideanJacobianMat_affineInput {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) :
    CalculusMatrix.euclideanJacobianMat
      (fun u : EuclideanSpace ℝ (Fin dIn) ↦ CalculusMatrix.euclidOfFun (L.eval u.ofLp)) x =
      L.weight := by
  rw [CalculusMatrix.hasFDerivAt_euclideanJacobianMat_eq (hasFDerivAt_affineInput L x)]
  ext i j
  rw [Matrix.of_apply, affineInputFDerivCLM_apply]
  change (L.weight.mulVec (EuclideanSpace.single j (1 : ℝ)).ofLp) i = _
  rw [Matrix.mulVec, dotProduct]
  have hsingle :
      ∀ k : Fin dIn,
        L.weight i k * (EuclideanSpace.single j (1 : ℝ)).ofLp k =
          if k = j then L.weight i j else 0 := by
    intro k
    rw [EuclideanSpace.single, PiLp.single_apply]
    split_ifs with hk
    · subst hk; simp
    · simp
  simp_rw [hsingle, Finset.sum_ite_eq']
  simp

end OneLayer

/-! ### 2. `ANNChain` Parameter Packing, Jacobians, and Reverse-Mode Backpropagation -/

namespace ANNChain

/-- Schedule of vector-valued hidden activation maps indexed by layer `l`, where layer `l`
transforms `EuclideanSpace ℝ (Fin (c.dimAt (l + 1)))`. -/
abbrev VectorActSchedule {m n : ℕ} (c : ANNChain m n) : Type :=
  (l : ℕ) → EuclideanSpace ℝ (Fin (c.dimAt (l + 1))) → EuclideanSpace ℝ (Fin (c.dimAt (l + 1)))

/-- Lift a scalar layerwise activation schedule `s : ℕ → ℝ → ℝ` to a coordinatewise
`VectorActSchedule` on `c`. -/
@[expose] def elemActSchedule {m n : ℕ} (c : ANNChain m n) (s : ℕ → ℝ → ℝ) :
    c.VectorActSchedule :=
  fun l z ↦ CalculusMatrix.euclidOfFun (multidimAct (s l) z.ofLp)

@[simp]
lemma elemActSchedule_apply {m n : ℕ} (c : ANNChain m n) (s : ℕ → ℝ → ℝ) (l : ℕ)
    (z : EuclideanSpace ℝ (Fin (c.dimAt (l + 1)))) :
    c.elemActSchedule s l z = CalculusMatrix.euclidOfFun (multidimAct (s l) z.ofLp) := rfl

/-- Total flattened parameter dimension `∑_{l=0}^{L-1} (d_{l+1} * d_l + d_{l+1})` aligned with
concatenated `(W_l, b_l)` blocks. -/
@[expose] def paramBlockDim : {m n : ℕ} → ANNChain m n → ℕ
  | m, n, single _ => n * m + n
  | m, _, cons (k := k) _ tail => (k * m + k) + tail.paramBlockDim

@[simp]
lemma paramBlockDim_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).paramBlockDim = n * m + n := rfl

@[simp]
lemma paramBlockDim_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).paramBlockDim = (k * m + k) + tail.paramBlockDim := rfl

/-- `c.paramBlockDim` equals the canonical parameter count `c.paramCount`. -/
theorem paramBlockDim_eq_paramCount {m n : ℕ} (c : ANNChain m n) :
    c.paramBlockDim = c.paramCount := by
  induction c with
  | single L => simp [Nat.mul_add]
  | cons head tail ih => simp [ih, Nat.mul_add]

/-- Pack all weight matrices and bias vectors of an `ANNChain` into a single parameter vector
in `EuclideanSpace ℝ (Fin c.paramBlockDim)`. -/
@[expose] def packParams : {m n : ℕ} → (c : ANNChain m n) →
    EuclideanSpace ℝ (Fin c.paramBlockDim)
  | _, _, single L => CalculusMatrix.packWeightBias L.weightᵀ L.bias
  | _, _, cons head tail =>
      CalculusMatrix.euclidOfFun
        (Fin.append (CalculusMatrix.packWeightBias head.weightᵀ head.bias).ofLp
          tail.packParams.ofLp)

@[simp]
lemma packParams_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).packParams = CalculusMatrix.packWeightBias L.weightᵀ L.bias := rfl

@[simp]
lemma packParams_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).packParams =
      CalculusMatrix.euclidOfFun
        (Fin.append (CalculusMatrix.packWeightBias head.weightᵀ head.bias).ofLp
          tail.packParams.ofLp) := rfl

/-- Extract the leading single-layer parameter block from a concatenated parameter vector. -/
@[expose] def headParams {dIn dMid pTail : ℕ}
    (θ : EuclideanSpace ℝ (Fin ((dMid * dIn + dMid) + pTail))) :
    EuclideanSpace ℝ (Fin (dMid * dIn + dMid)) :=
  CalculusMatrix.euclidOfFun fun k ↦ θ.ofLp (Fin.castAdd pTail k)

/-- Extract the trailing network parameter block from a concatenated parameter vector. -/
@[expose] def tailParams {dIn dMid pTail : ℕ}
    (θ : EuclideanSpace ℝ (Fin ((dMid * dIn + dMid) + pTail))) :
    EuclideanSpace ℝ (Fin pTail) :=
  CalculusMatrix.euclidOfFun fun k ↦ θ.ofLp (Fin.natAdd (dMid * dIn + dMid) k)

lemma headParams_packParams_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    headParams (cons head tail).packParams =
      CalculusMatrix.packWeightBias head.weightᵀ head.bias := by
  ext j
  simp only [headParams, packParams_cons, CalculusMatrix.euclidOfFun_ofLp]
  exact Fin.append_left _ _ j

lemma tailParams_packParams_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    tailParams (cons head tail).packParams = tail.packParams := by
  ext j
  simp only [tailParams, packParams_cons, CalculusMatrix.euclidOfFun_ofLp]
  exact Fin.append_right _ _ j

/-- Forward pass evaluating the final pre-activation `z^[L](x; θ)` of an `ANNChain` with
vector-valued hidden activation schedule `σ`. -/
@[expose] def evalPreAct : {m n : ℕ} → (c : ANNChain m n) → c.VectorActSchedule →
    (Fin m → ℝ) → EuclideanSpace ℝ (Fin c.paramBlockDim) → EuclideanSpace ℝ (Fin n)
  | m, n, single _, _, x, θ => affinePreAct m n x θ
  | m, _, cons (k := k) _ tail, σ, x, θ =>
      let z₁ := affinePreAct m k x (headParams θ)
      tail.evalPreAct (fun j ↦ σ (j + 1)) (σ 0 z₁).ofLp (tailParams θ)

@[simp]
lemma evalPreAct_single {m n : ℕ} (L : AffineLayer m n) (σ : (single L).VectorActSchedule)
    (x : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin (single L).paramBlockDim)) :
    (single L).evalPreAct σ x θ = affinePreAct m n x θ := rfl

@[simp]
lemma evalPreAct_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : (cons head tail).VectorActSchedule) (x : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin (cons head tail).paramBlockDim)) :
    (cons head tail).evalPreAct σ x θ =
      tail.evalPreAct (fun j ↦ σ (j + 1))
        (σ 0 (affinePreAct m k x (headParams θ))).ofLp (tailParams θ) := rfl

/-- Evaluating `evalPreAct` at `c.packParams` with constant scalar activation `a` on hidden layers
coincides coordinatewise with `c.realize a x`. -/
theorem evalPreAct_elemActSchedule_eq_realize {m n : ℕ} (c : ANNChain m n)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (c.evalPreAct (c.elemActSchedule (fun _ ↦ a)) x c.packParams).ofLp = c.realize a x := by
  induction c with
  | single L =>
      rw [evalPreAct_single, packParams_single, affinePreAct_packWeightBias, realize_single]
      rfl
  | cons head tail ih =>
      have hcons :
          (cons head tail).evalPreAct ((cons head tail).elemActSchedule fun _ ↦ a) x
            (cons head tail).packParams =
          tail.evalPreAct (tail.elemActSchedule fun _ ↦ a)
            (multidimAct a (head.eval x)) tail.packParams := by
        rw [evalPreAct_cons, headParams_packParams_cons, tailParams_packParams_cons,
          affinePreAct_packWeightBias]
        rfl
      rw [hcons, realize_cons]
      exact ih (multidimAct a (head.eval x))

/-- Pointwise differentiability of all hidden activations along the forward pass of `c` at `x`. -/
@[expose] def DifferentiableAtInput : {m n : ℕ} → (c : ANNChain m n) → c.VectorActSchedule →
    (Fin m → ℝ) → Prop
  | _, _, single _, _, _ => True
  | _, _, cons head tail, σ, x =>
      let z₁ := CalculusMatrix.euclidOfFun (head.eval x)
      DifferentiableAt ℝ (σ 0) z₁ ∧
        tail.DifferentiableAtInput (fun j ↦ σ (j + 1)) (σ 0 z₁).ofLp

@[simp]
lemma differentiableAtInput_single {m n : ℕ} (L : AffineLayer m n)
    (σ : (single L).VectorActSchedule) (x : Fin m → ℝ) :
    (single L).DifferentiableAtInput σ x ↔ True := Iff.rfl

@[simp]
lemma differentiableAtInput_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : (cons head tail).VectorActSchedule) (x : Fin m → ℝ) :
    (cons head tail).DifferentiableAtInput σ x ↔
      DifferentiableAt ℝ (σ 0) (CalculusMatrix.euclidOfFun (head.eval x)) ∧
        tail.DifferentiableAtInput (fun j ↦ σ (j + 1))
          (σ 0 (CalculusMatrix.euclidOfFun (head.eval x))).ofLp := Iff.rfl

/-- Recursive input-sensitivity Jacobian matrix `J_x z^[L](x)` at input `x`. -/
noncomputable def inputJacobian : {m n : ℕ} → (c : ANNChain m n) → c.VectorActSchedule →
    (Fin m → ℝ) → Matrix (Fin n) (Fin m) ℝ
  | _, _, single L, _, _ => L.weight
  | _, _, cons (k := k) head tail, σ, x =>
      let σ₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := σ 0
      let z₁ := CalculusMatrix.euclidOfFun (head.eval x)
      tail.inputJacobian (fun j ↦ σ (j + 1)) (σ₀ z₁).ofLp *
        CalculusMatrix.euclideanJacobianMat σ₀ z₁ * head.weight

@[simp]
lemma inputJacobian_single {m n : ℕ} (L : AffineLayer m n) (σ : (single L).VectorActSchedule)
    (x : Fin m → ℝ) :
    (single L).inputJacobian σ x = L.weight := by
  unfold inputJacobian
  rfl

@[simp]
lemma inputJacobian_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : (cons head tail).VectorActSchedule) (x : Fin m → ℝ) :
    (cons head tail).inputJacobian σ x =
      tail.inputJacobian (fun j ↦ σ (j + 1))
          (σ 0 (CalculusMatrix.euclidOfFun (head.eval x))).ofLp *
        CalculusMatrix.euclideanJacobianMat (ι := Fin k) (κ := Fin k)
          (σ 0) (CalculusMatrix.euclidOfFun (head.eval x)) *
        head.weight := by
  unfold inputJacobian
  rfl

/-- Explicit block parameter Jacobian matrix `J_θ z^[L](x; θ)` of dimension
`n × c.paramBlockDim`. -/
noncomputable def paramJacobian : {m n : ℕ} → (c : ANNChain m n) → c.VectorActSchedule →
    (Fin m → ℝ) → Matrix (Fin n) (Fin c.paramBlockDim) ℝ
  | m, n, single _, _, x => oneLayerParamJacobian m n x
  | m, _, cons (k := k) head tail, σ, x =>
      let σ₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := σ 0
      let z₁ := CalculusMatrix.euclidOfFun (head.eval x)
      let a₁ := (σ₀ z₁).ofLp
      let headJac :=
        tail.inputJacobian (fun j ↦ σ (j + 1)) a₁ *
          CalculusMatrix.euclideanJacobianMat σ₀ z₁ * oneLayerParamJacobian m k x
      let tailJac := tail.paramJacobian (fun j ↦ σ (j + 1)) a₁
      Matrix.of fun i idx ↦
        Fin.addCases (fun k₁ ↦ headJac i k₁) (fun k₂ ↦ tailJac i k₂) idx

@[simp]
lemma paramJacobian_single {m n : ℕ} (L : AffineLayer m n) (σ : (single L).VectorActSchedule)
    (x : Fin m → ℝ) :
    (single L).paramJacobian σ x = oneLayerParamJacobian m n x := by
  unfold paramJacobian
  rfl

@[simp]
lemma paramJacobian_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : (cons head tail).VectorActSchedule) (x : Fin m → ℝ) :
    (cons head tail).paramJacobian σ x =
      let σ₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := σ 0
      let z₁ := CalculusMatrix.euclidOfFun (head.eval x)
      let a₁ := (σ₀ z₁).ofLp
      let headJac :=
        tail.inputJacobian (fun j ↦ σ (j + 1)) a₁ *
          CalculusMatrix.euclideanJacobianMat σ₀ z₁ * oneLayerParamJacobian m k x
      let tailJac := tail.paramJacobian (fun j ↦ σ (j + 1)) a₁
      Matrix.of fun i idx ↦
        Fin.addCases (fun k₁ ↦ headJac i k₁) (fun k₂ ↦ tailJac i k₂) idx := by
  unfold paramJacobian
  rfl

/-- Backward adjoint sensitivity `(J_x z^[L](x))ᵀ *ᵥ δOut` propagated from the output pre-activation
back to the input `x`. -/
noncomputable def adjointAtOutput : {m n : ℕ} → (c : ANNChain m n) → c.VectorActSchedule →
    (Fin m → ℝ) → (Fin n → ℝ) → Fin m → ℝ
  | _, _, single L, _, _, δOut => L.weightᵀ.mulVec δOut
  | _, _, cons (k := k) head tail, σ, x, δOut =>
      let σ₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := σ 0
      let z₁ := CalculusMatrix.euclidOfFun (head.eval x)
      let δ₁ := tail.adjointAtOutput (fun j ↦ σ (j + 1)) (σ₀ z₁).ofLp δOut
      head.weightᵀ.mulVec ((CalculusMatrix.euclideanJacobianMat σ₀ z₁)ᵀ.mulVec δ₁)

@[simp]
lemma adjointAtOutput_single {m n : ℕ} (L : AffineLayer m n) (σ : (single L).VectorActSchedule)
    (x : Fin m → ℝ) (δOut : Fin n → ℝ) :
    (single L).adjointAtOutput σ x δOut = L.weightᵀ.mulVec δOut := by
  unfold adjointAtOutput
  rfl

@[simp]
lemma adjointAtOutput_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : (cons head tail).VectorActSchedule) (x : Fin m → ℝ) (δOut : Fin n → ℝ) :
    (cons head tail).adjointAtOutput σ x δOut =
      head.weightᵀ.mulVec
        ((CalculusMatrix.euclideanJacobianMat (ι := Fin k) (κ := Fin k)
          (σ 0) (CalculusMatrix.euclidOfFun (head.eval x)))ᵀ.mulVec
            (tail.adjointAtOutput (fun j ↦ σ (j + 1))
              (σ 0 (CalculusMatrix.euclidOfFun (head.eval x))).ofLp δOut)) := by
  unfold adjointAtOutput
  rfl

/-- Reverse-mode parameter gradient computed layer by layer from the output sensitivity `δOut`. -/
noncomputable def backpropParamGrad : {m n : ℕ} → (c : ANNChain m n) → c.VectorActSchedule →
    (Fin m → ℝ) → (Fin n → ℝ) → Fin c.paramBlockDim → ℝ
  | m, n, single _, _, x, δOut => (oneLayerParamJacobian m n x)ᵀ.mulVec δOut
  | m, _, cons (k := k) head tail, σ, x, δOut =>
      let σ₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := σ 0
      let z₁ := CalculusMatrix.euclidOfFun (head.eval x)
      let a₁ := (σ₀ z₁).ofLp
      let δ₁ := tail.adjointAtOutput (fun j ↦ σ (j + 1)) a₁ δOut
      let g₁ := (CalculusMatrix.euclideanJacobianMat σ₀ z₁)ᵀ.mulVec δ₁
      Fin.append
        ((oneLayerParamJacobian m k x)ᵀ.mulVec g₁)
        (tail.backpropParamGrad (fun j ↦ σ (j + 1)) a₁ δOut)

@[simp]
lemma backpropParamGrad_single {m n : ℕ} (L : AffineLayer m n) (σ : (single L).VectorActSchedule)
    (x : Fin m → ℝ) (δOut : Fin n → ℝ) :
    (single L).backpropParamGrad σ x δOut = (oneLayerParamJacobian m n x)ᵀ.mulVec δOut := by
  unfold backpropParamGrad
  rfl

@[simp]
lemma backpropParamGrad_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : (cons head tail).VectorActSchedule) (x : Fin m → ℝ) (δOut : Fin n → ℝ) :
    (cons head tail).backpropParamGrad σ x δOut =
      Fin.append
        ((oneLayerParamJacobian m k x)ᵀ.mulVec
          ((CalculusMatrix.euclideanJacobianMat (ι := Fin k) (κ := Fin k)
            (σ 0) (CalculusMatrix.euclidOfFun (head.eval x)))ᵀ.mulVec
              (tail.adjointAtOutput (fun j ↦ σ (j + 1))
                (σ 0 (CalculusMatrix.euclidOfFun (head.eval x))).ofLp δOut)))
        (tail.backpropParamGrad (fun j ↦ σ (j + 1))
          (σ 0 (CalculusMatrix.euclidOfFun (head.eval x))).ofLp δOut) := by
  unfold backpropParamGrad
  rfl

private noncomputable def euclidPiCLM {m n : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi f)

private lemma differentiableAt_ofLp_coord {P m : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin m)}
    {θ₀ : EuclideanSpace ℝ (Fin P)} (hf : DifferentiableAt ℝ f θ₀) (i : Fin m) :
    DifferentiableAt ℝ (fun t ↦ (f t).ofLp i) θ₀ := by
  have hfn : (fun t ↦ (f t).ofLp i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f := rfl
  rw [hfn]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp θ₀ hf

private lemma differentiableAt_affinePreAct_joint {P dIn dOut : ℕ}
    {xFun : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin dIn)}
    {pFun : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin (dOut * dIn + dOut))}
    {θ₀ : EuclideanSpace ℝ (Fin P)}
    (hx : DifferentiableAt ℝ xFun θ₀) (hp : DifferentiableAt ℝ pFun θ₀) :
    DifferentiableAt ℝ (fun t ↦ affinePreAct dIn dOut (xFun t).ofLp (pFun t)) θ₀ := by
  refine ((WithLp.linearEquiv 2 ℝ (Fin dOut → ℝ)).symm.toContinuousLinearMap.differentiableAt).comp
    θ₀ (differentiableAt_pi.mpr fun i ↦ ?_)
  have hsum :
      DifferentiableAt ℝ
        (fun t ↦ ∑ j : Fin dIn,
          (pFun t).ofLp (Fin.castAdd dOut (finProdFinEquiv (i, j))) * (xFun t).ofLp j) θ₀ :=
    DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_ofLp_coord hp (Fin.castAdd dOut (finProdFinEquiv (i, j)))).mul
        (differentiableAt_ofLp_coord hx j)
  have hb :
      DifferentiableAt ℝ (fun t ↦ (pFun t).ofLp (Fin.natAdd (dOut * dIn) i)) θ₀ :=
    differentiableAt_ofLp_coord hp (Fin.natAdd (dOut * dIn) i)
  have heq :
      (fun t ↦ (affinePreAct dIn dOut (xFun t).ofLp (pFun t)).ofLp i) =
      (fun t ↦ (∑ j : Fin dIn,
        (pFun t).ofLp (Fin.castAdd dOut (finProdFinEquiv (i, j))) * (xFun t).ofLp j) +
          (pFun t).ofLp (Fin.natAdd (dOut * dIn) i)) := by
    ext t
    rw [affinePreAct_ofLp, CalculusMatrix.unpackWeight_def, CalculusMatrix.unpackBias_def]
    simp [Matrix.unvecFin_apply]
  exact heq ▸ hsum.fun_add hb

private lemma differentiableAt_evalPreAct_joint :
    ∀ {P m n : ℕ} (c : ANNChain m n) (σ : c.VectorActSchedule)
      {xFun : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin m)}
      {pFun : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin c.paramBlockDim)}
      {θ₀ : EuclideanSpace ℝ (Fin P)},
      c.DifferentiableAtInput σ (xFun θ₀).ofLp →
      pFun θ₀ = c.packParams →
      DifferentiableAt ℝ xFun θ₀ →
      DifferentiableAt ℝ pFun θ₀ →
      DifferentiableAt ℝ (fun t ↦ c.evalPreAct σ (xFun t).ofLp (pFun t)) θ₀
  | _, _, _, single (m := m) (n := n) _, _, _, _, _, _, _, hx, hp =>
      differentiableAt_affinePreAct_joint hx hp
  | _, _, _, cons (m := m) (k := k) head tail, σ, xFun, pFun, θ₀, hdiff, hp₀, hx, hp => by
      rcases hdiff with ⟨hact, htail⟩
      have hhead : DifferentiableAt ℝ (fun t ↦ headParams (pFun t)) θ₀ :=
        ((WithLp.linearEquiv 2 ℝ (Fin (k * m + k) →
          ℝ)).symm.toContinuousLinearMap.differentiableAt).comp
          θ₀ (differentiableAt_pi.mpr fun r ↦
            differentiableAt_ofLp_coord hp (Fin.castAdd tail.paramBlockDim r))
      have hz₁ :
          DifferentiableAt ℝ
            (fun t ↦ affinePreAct m k (xFun t).ofLp (headParams (pFun t))) θ₀ :=
        differentiableAt_affinePreAct_joint hx hhead
      have hz₁_val :
          affinePreAct m k (xFun θ₀).ofLp (headParams (pFun θ₀)) =
            CalculusMatrix.euclidOfFun (head.eval (xFun θ₀).ofLp) := by
        rw [hp₀, headParams_packParams_cons, affinePreAct_packWeightBias]
      have ha₁ :
          DifferentiableAt ℝ
            (fun t ↦ σ 0 (affinePreAct m k (xFun t).ofLp (headParams (pFun t)))) θ₀ :=
        (hz₁_val.symm ▸ hact).comp θ₀ hz₁
      have htailp : DifferentiableAt ℝ (fun t ↦ tailParams (pFun t)) θ₀ :=
        ((WithLp.linearEquiv 2 ℝ (Fin tail.paramBlockDim →
          ℝ)).symm.toContinuousLinearMap.differentiableAt).comp
          θ₀ (differentiableAt_pi.mpr fun r ↦
            differentiableAt_ofLp_coord hp (Fin.natAdd (k * m + k) r))
      exact differentiableAt_evalPreAct_joint tail (fun j ↦ σ (j + 1)) (hz₁_val.symm ▸ htail)
        (hp₀ ▸ tailParams_packParams_cons head tail) ha₁ htailp

private lemma differentiableAt_evalPreAct_input {m n : ℕ} (c : ANNChain m n)
    (σ : c.VectorActSchedule) {x : Fin m → ℝ} (hdiff : c.DifferentiableAtInput σ x) :
    DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin m) ↦ c.evalPreAct σ u.ofLp c.packParams)
      (CalculusMatrix.euclidOfFun x) :=
  differentiableAt_evalPreAct_joint c σ hdiff rfl differentiableAt_id (differentiableAt_const _)

private lemma differentiableAt_evalPreAct_params {m n : ℕ} (c : ANNChain m n)
    (σ : c.VectorActSchedule) {x : Fin m → ℝ} (hdiff : c.DifferentiableAtInput σ x) :
    DifferentiableAt ℝ (c.evalPreAct σ x) c.packParams :=
  differentiableAt_evalPreAct_joint c σ hdiff rfl (differentiableAt_const _) differentiableAt_id

/-- **Input Jacobian Theorem**: under pointwise differentiability `c.DifferentiableAtInput σ x`,
`c.inputJacobian σ x` equals the Euclidean Jacobian matrix `J_x z^[L](x)` at `euclidOfFun x`. -/
theorem inputJacobian_eq_euclideanJacobianMat :
    ∀ {m n : ℕ} (c : ANNChain m n) (σ : c.VectorActSchedule) {x : Fin m → ℝ},
      c.DifferentiableAtInput σ x →
      c.inputJacobian σ x =
        CalculusMatrix.euclideanJacobianMat
          (fun u : EuclideanSpace ℝ (Fin m) ↦ c.evalPreAct σ u.ofLp c.packParams)
          (CalculusMatrix.euclidOfFun x)
  | _, _, single L, σ, x, _ => by
      have hfn :
          (fun u : EuclideanSpace ℝ (Fin _) ↦
            (single L).evalPreAct σ u.ofLp (single L).packParams) =
            fun u ↦ CalculusMatrix.euclidOfFun (L.eval u.ofLp) :=
        funext fun u ↦ affinePreAct_packWeightBias L u.ofLp
      rw [hfn, euclideanJacobianMat_affineInput, inputJacobian_single]
  | _, _, cons (k := k) head tail, σ, x, hdiff => by
      rcases hdiff with ⟨hact, htail⟩
      let σ₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := σ 0
      let z₁ : EuclideanSpace ℝ (Fin k) := CalculusMatrix.euclidOfFun (head.eval x)
      have hfn :
          (fun u : EuclideanSpace ℝ (Fin _) ↦
            (cons head tail).evalPreAct σ u.ofLp (cons head tail).packParams) =
            ((fun a : EuclideanSpace ℝ (Fin k) ↦
                tail.evalPreAct (fun j ↦ σ (j + 1)) a.ofLp tail.packParams) ∘ σ₀) ∘
              (fun u : EuclideanSpace ℝ (Fin _) ↦ CalculusMatrix.euclidOfFun (head.eval u.ofLp)) :=
        by
        ext u
        simp only [evalPreAct_cons, Function.comp_apply]
        rw [headParams_packParams_cons, tailParams_packParams_cons, affinePreAct_packWeightBias]
      have h_eq :
          CalculusMatrix.euclidOfFun (head.eval (CalculusMatrix.euclidOfFun x).ofLp) = z₁ := rfl
      have hact' : DifferentiableAt ℝ σ₀ z₁ := hact
      have hact_eq : CalculusMatrix.euclidOfFun (σ₀ z₁).ofLp = σ₀ z₁ := rfl
      have hdiff_tail :
          DifferentiableAt ℝ
            (fun u : EuclideanSpace ℝ (Fin k) ↦
              tail.evalPreAct (fun j ↦ σ (j + 1)) u.ofLp tail.packParams) (σ₀ z₁) :=
        differentiableAt_evalPreAct_input tail (fun j ↦ σ (j + 1)) htail
      have hdiff_aff :=
        (hasFDerivAt_affineInput head (CalculusMatrix.euclidOfFun x)).differentiableAt
      rw [hfn, CalculusMatrix.euclideanJacobianMat_comp (hdiff_tail.comp z₁ hact') hdiff_aff, h_eq,
        CalculusMatrix.euclideanJacobianMat_comp hdiff_tail hact', euclideanJacobianMat_affineInput,
        ← hact_eq, ← inputJacobian_eq_euclideanJacobianMat tail (fun j ↦ σ (j + 1)) htail,
        inputJacobian_cons]
      rfl

private noncomputable def embedHeadCLM (pHead pTail : ℕ) :
    EuclideanSpace ℝ (Fin pHead) →L[ℝ] EuclideanSpace ℝ (Fin (pHead + pTail)) :=
  euclidPiCLM fun idx ↦
    Fin.addCases (fun i : Fin pHead ↦ EuclideanSpace.proj (𝕜 := ℝ) i)
      (fun _ : Fin pTail ↦ 0) idx

private noncomputable def embedTailCLM (pHead pTail : ℕ) :
    EuclideanSpace ℝ (Fin pTail) →L[ℝ] EuclideanSpace ℝ (Fin (pHead + pTail)) :=
  euclidPiCLM fun idx ↦
    Fin.addCases (fun _ : Fin pHead ↦ 0)
      (fun i : Fin pTail ↦ EuclideanSpace.proj (𝕜 := ℝ) i) idx

private lemma hasFDerivAt_embedHead {pHead pTail : ℕ}
    (v : Fin pTail → ℝ) (u : EuclideanSpace ℝ (Fin pHead)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin pHead) ↦ CalculusMatrix.euclidOfFun (Fin.append w.ofLp v))
      (embedHeadCLM pHead pTail) u := by
  have hfn :
      (fun w : EuclideanSpace ℝ (Fin pHead) ↦ CalculusMatrix.euclidOfFun (Fin.append w.ofLp v)) =
        fun w ↦ embedHeadCLM pHead pTail w + CalculusMatrix.euclidOfFun (Fin.append 0 v) := by
    ext w idx
    refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) idx <;>
      simp [embedHeadCLM, euclidPiCLM, Fin.append_left, Fin.append_right]
  rw [hfn]
  simpa using
    (embedHeadCLM pHead pTail).hasFDerivAt.add_const (CalculusMatrix.euclidOfFun (Fin.append 0 v))

private lemma hasFDerivAt_embedTail {pHead pTail : ℕ}
    (u : Fin pHead → ℝ) (v : EuclideanSpace ℝ (Fin pTail)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin pTail) ↦ CalculusMatrix.euclidOfFun (Fin.append u w.ofLp))
      (embedTailCLM pHead pTail) v := by
  have hfn :
      (fun w : EuclideanSpace ℝ (Fin pTail) ↦ CalculusMatrix.euclidOfFun (Fin.append u w.ofLp)) =
        fun w ↦ embedTailCLM pHead pTail w + CalculusMatrix.euclidOfFun (Fin.append u 0) := by
    ext w idx
    refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) idx <;>
      simp [embedTailCLM, euclidPiCLM, Fin.append_left, Fin.append_right]
  rw [hfn]
  simpa using
    (embedTailCLM pHead pTail).hasFDerivAt.add_const (CalculusMatrix.euclidOfFun (Fin.append u 0))

private lemma embedHeadCLM_single {pHead pTail : ℕ} (k₁ : Fin pHead) :
    embedHeadCLM pHead pTail (EuclideanSpace.single k₁ (1 : ℝ)) =
      EuclideanSpace.single (Fin.castAdd pTail k₁) (1 : ℝ) := by
  ext j
  refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) j
  · simp [embedHeadCLM, euclidPiCLM, EuclideanSpace.single, PiLp.single_apply]
  · have hne : Fin.natAdd pHead r₂ ≠ Fin.castAdd pTail k₁ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [embedHeadCLM, euclidPiCLM, EuclideanSpace.single, hne]

private lemma embedTailCLM_single {pHead pTail : ℕ} (k₂ : Fin pTail) :
    embedTailCLM pHead pTail (EuclideanSpace.single k₂ (1 : ℝ)) =
      EuclideanSpace.single (Fin.natAdd pHead k₂) (1 : ℝ) := by
  ext j
  refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) j
  · have hne : Fin.castAdd pTail r₁ ≠ Fin.natAdd pHead k₂ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [embedTailCLM, euclidPiCLM, EuclideanSpace.single, hne]
  · simp [embedTailCLM, euclidPiCLM, EuclideanSpace.single, PiLp.single_apply]

private lemma euclideanJacobianMat_split_finAdd {dOut pHead pTail : ℕ}
    (f : EuclideanSpace ℝ (Fin (pHead + pTail)) → EuclideanSpace ℝ (Fin dOut))
    (u₀ : EuclideanSpace ℝ (Fin pHead)) (v₀ : EuclideanSpace ℝ (Fin pTail))
    (hf : DifferentiableAt ℝ f (CalculusMatrix.euclidOfFun (Fin.append u₀.ofLp v₀.ofLp))) :
    CalculusMatrix.euclideanJacobianMat f
        (CalculusMatrix.euclidOfFun (Fin.append u₀.ofLp v₀.ofLp)) =
      Matrix.of fun i idx ↦
        Fin.addCases
          (fun k₁ ↦
            CalculusMatrix.euclideanJacobianMat
              (fun u ↦ f (CalculusMatrix.euclidOfFun (Fin.append u.ofLp v₀.ofLp))) u₀ i k₁)
          (fun k₂ ↦
            CalculusMatrix.euclideanJacobianMat
              (fun v ↦ f (CalculusMatrix.euclidOfFun (Fin.append u₀.ofLp v.ofLp))) v₀ i k₂)
          idx := by
  ext i idx
  refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) idx
  · simp only [Matrix.of_apply, Fin.addCases_left, CalculusMatrix.euclideanJacobianMat_apply]
    have hcomp :
        (fun u : EuclideanSpace ℝ (Fin pHead) ↦
          f (CalculusMatrix.euclidOfFun (Fin.append u.ofLp v₀.ofLp))) =
          f ∘ fun u ↦ CalculusMatrix.euclidOfFun (Fin.append u.ofLp v₀.ofLp) := rfl
    rw [hcomp, fderiv_comp u₀ hf (hasFDerivAt_embedHead v₀.ofLp u₀).differentiableAt,
      (hasFDerivAt_embedHead v₀.ofLp u₀).fderiv, ContinuousLinearMap.comp_apply,
      embedHeadCLM_single]
  · simp only [Matrix.of_apply, Fin.addCases_right, CalculusMatrix.euclideanJacobianMat_apply]
    have hcomp :
        (fun v : EuclideanSpace ℝ (Fin pTail) ↦
          f (CalculusMatrix.euclidOfFun (Fin.append u₀.ofLp v.ofLp))) =
          f ∘ fun v ↦ CalculusMatrix.euclidOfFun (Fin.append u₀.ofLp v.ofLp) := rfl
    rw [hcomp, fderiv_comp v₀ hf (hasFDerivAt_embedTail u₀.ofLp v₀).differentiableAt,
      (hasFDerivAt_embedTail u₀.ofLp v₀).fderiv, ContinuousLinearMap.comp_apply,
      embedTailCLM_single]

private lemma headParams_append {dIn dMid pTail : ℕ}
    (u : EuclideanSpace ℝ (Fin (dMid * dIn + dMid))) (v : EuclideanSpace ℝ (Fin pTail)) :
    headParams (dIn := dIn) (dMid := dMid) (pTail := pTail)
      (CalculusMatrix.euclidOfFun (Fin.append u.ofLp v.ofLp)) = u := by
  ext j; exact Fin.append_left _ _ j

private lemma tailParams_append {dIn dMid pTail : ℕ}
    (u : EuclideanSpace ℝ (Fin (dMid * dIn + dMid))) (v : EuclideanSpace ℝ (Fin pTail)) :
    tailParams (dIn := dIn) (dMid := dMid) (pTail := pTail)
      (CalculusMatrix.euclidOfFun (Fin.append u.ofLp v.ofLp)) = v := by
  ext j; exact Fin.append_right _ _ j

/-- **Parameter Jacobian Theorem**: under pointwise differentiability
`c.DifferentiableAtInput σ x`, `c.paramJacobian σ x` equals the Euclidean Jacobian matrix
`J_θ z^[L](x; c.packParams)`. -/
theorem paramJacobian_eq_euclideanJacobianMat :
    ∀ {m n : ℕ} (c : ANNChain m n) (σ : c.VectorActSchedule) {x : Fin m → ℝ},
      c.DifferentiableAtInput σ x →
      c.paramJacobian σ x =
        CalculusMatrix.euclideanJacobianMat (c.evalPreAct σ x) c.packParams
  | _, _, single (m := m) (n := n) _, _, x, _ => by
      simp only [paramJacobian_single]
      exact (euclideanJacobianMat_affinePreAct m n x _).symm
  | _, _, cons (m := m) (k := k) head tail, σ, x, hdiff => by
      rcases hdiff with ⟨hact, htail⟩
      let σ₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := σ 0
      let z₁ : EuclideanSpace ℝ (Fin k) := CalculusMatrix.euclidOfFun (head.eval x)
      let a₁ : Fin k → ℝ := (σ₀ z₁).ofLp
      let pHead := CalculusMatrix.packWeightBias head.weightᵀ head.bias
      let f : EuclideanSpace ℝ (Fin ((k * m + k) + tail.paramBlockDim)) →
          EuclideanSpace ℝ (Fin _) :=
        fun θ ↦ (cons head tail).evalPreAct σ x θ
      have hf :
          DifferentiableAt ℝ f
            (CalculusMatrix.euclidOfFun (Fin.append pHead.ofLp tail.packParams.ofLp)) :=
        differentiableAt_evalPreAct_params (cons head tail) σ ⟨hact, htail⟩
      have hact' : DifferentiableAt ℝ σ₀ z₁ := hact
      rw [paramJacobian_cons]
      change
        (Matrix.of fun i idx ↦
          Fin.addCases
            (fun k₁ ↦
              (tail.inputJacobian (fun j ↦ σ (j + 1)) a₁ *
                CalculusMatrix.euclideanJacobianMat σ₀ z₁ *
                oneLayerParamJacobian m k x) i k₁)
            (fun k₂ ↦ tail.paramJacobian (fun j ↦ σ (j + 1)) a₁ i k₂) idx) =
        CalculusMatrix.euclideanJacobianMat f
          (CalculusMatrix.euclidOfFun (Fin.append pHead.ofLp tail.packParams.ofLp))
      rw [euclideanJacobianMat_split_finAdd f pHead tail.packParams hf]
      congr 1
      ext i idx
      refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) idx
      · simp only [Fin.addCases_left]
        let tailInFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin _) :=
          fun a ↦ tail.evalPreAct (fun j ↦ σ (j + 1)) a.ofLp tail.packParams
        have hcomp_head :
            (fun u : EuclideanSpace ℝ (Fin (k * m + k)) ↦
              f (CalculusMatrix.euclidOfFun (Fin.append u.ofLp tail.packParams.ofLp))) =
              (tailInFn ∘ σ₀) ∘ affinePreAct m k x := by
          ext u
          change (tail.evalPreAct (fun j ↦ σ (j + 1))
            (σ₀ (affinePreAct m k x
              (headParams (CalculusMatrix.euclidOfFun
                (Fin.append u.ofLp tail.packParams.ofLp))))).ofLp
            (tailParams (CalculusMatrix.euclidOfFun
              (Fin.append u.ofLp tail.packParams.ofLp)))).ofLp _ =
            (tail.evalPreAct (fun j ↦ σ (j + 1))
              (σ₀ (affinePreAct m k x u)).ofLp tail.packParams).ofLp _
          rw [headParams_append, tailParams_append]
        have haff_val : affinePreAct m k x pHead = z₁ :=
          affinePreAct_packWeightBias head x
        have hact_eq : CalculusMatrix.euclidOfFun a₁ = σ₀ z₁ := rfl
        have hdiff_tailIn :
            DifferentiableAt ℝ tailInFn (σ₀ (affinePreAct m k x pHead)) := by
          have hd : DifferentiableAt ℝ tailInFn (CalculusMatrix.euclidOfFun a₁) :=
            differentiableAt_evalPreAct_input tail (fun j ↦ σ (j + 1)) htail
          rw [haff_val, ← hact_eq]
          exact hd
        rw [hcomp_head,
          CalculusMatrix.euclideanJacobianMat_comp (hdiff_tailIn.comp _ (haff_val.symm ▸ hact'))
            (differentiableAt_affinePreAct m k x pHead),
          CalculusMatrix.euclideanJacobianMat_comp hdiff_tailIn (haff_val.symm ▸ hact'),
          euclideanJacobianMat_affinePreAct, haff_val, ← hact_eq,
          ← inputJacobian_eq_euclideanJacobianMat tail (fun j ↦ σ (j + 1)) htail]
      · simp only [Fin.addCases_right]
        have hcomp_tail :
            (fun v : EuclideanSpace ℝ (Fin tail.paramBlockDim) ↦
              f (CalculusMatrix.euclidOfFun (Fin.append pHead.ofLp v.ofLp))) =
              tail.evalPreAct (fun j ↦ σ (j + 1)) a₁ := by
          ext v
          change (tail.evalPreAct (fun j ↦ σ (j + 1))
            (σ₀ (affinePreAct m k x
              (headParams (CalculusMatrix.euclidOfFun (Fin.append pHead.ofLp v.ofLp))))).ofLp
            (tailParams (CalculusMatrix.euclidOfFun (Fin.append pHead.ofLp v.ofLp)))).ofLp _ =
            (tail.evalPreAct (fun j ↦ σ (j + 1)) (σ₀ z₁).ofLp v).ofLp _
          rw [headParams_append, tailParams_append, affinePreAct_packWeightBias]
        rw [hcomp_tail, ← paramJacobian_eq_euclideanJacobianMat tail (fun j ↦ σ (j + 1)) htail]

/-- Backward adjoint sensitivity `c.adjointAtOutput σ x δOut` equals
`(c.inputJacobian σ x)ᵀ *ᵥ δOut`. -/
theorem adjointAtOutput_eq_inputJacobian_transpose_mulVec :
    ∀ {m n : ℕ} (c : ANNChain m n) (σ : c.VectorActSchedule) (x : Fin m → ℝ) (δOut : Fin n → ℝ),
      c.adjointAtOutput σ x δOut = (c.inputJacobian σ x)ᵀ.mulVec δOut
  | _, _, single _, _, _, _ => by simp
  | _, _, cons head tail, σ, x, δOut => by
      simp only [adjointAtOutput_cons, inputJacobian_cons, Matrix.transpose_mul,
        ← Matrix.mulVec_mulVec]
      congr 2
      exact adjointAtOutput_eq_inputJacobian_transpose_mulVec tail (fun j ↦ σ (j + 1)) _ δOut

/-- **Adjoint Sensitivity Theorem**: under `c.DifferentiableAtInput σ x`,
`c.adjointAtOutput σ x δOut` equals `(J_x z^[L](x))ᵀ *ᵥ δOut`. -/
theorem adjointAtOutput_eq_euclideanJacobianMat_transpose {m n : ℕ} (c : ANNChain m n)
    (σ : c.VectorActSchedule) {x : Fin m → ℝ} (hdiff : c.DifferentiableAtInput σ x)
    (δOut : Fin n → ℝ) :
    c.adjointAtOutput σ x δOut =
      (CalculusMatrix.euclideanJacobianMat
        (fun u : EuclideanSpace ℝ (Fin m) ↦ c.evalPreAct σ u.ofLp c.packParams)
        (CalculusMatrix.euclidOfFun x))ᵀ.mulVec δOut := by
  rw [adjointAtOutput_eq_inputJacobian_transpose_mulVec,
    inputJacobian_eq_euclideanJacobianMat c σ hdiff]

private lemma blockMatrix_transpose_mulVec {dOut pHead pTail : ℕ}
    (A : Matrix (Fin dOut) (Fin pHead) ℝ) (B : Matrix (Fin dOut) (Fin pTail) ℝ)
    (δ : Fin dOut → ℝ) :
    (Matrix.of fun i (idx : Fin (pHead + pTail)) ↦
      Fin.addCases (fun k₁ ↦ A i k₁) (fun k₂ ↦ B i k₂) idx)ᵀ.mulVec δ =
      Fin.append (Aᵀ.mulVec δ) (Bᵀ.mulVec δ) := by
  ext idx
  refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) idx <;>
    simp [Matrix.mulVec, dotProduct, Fin.append_left, Fin.append_right]

/-- Reverse-mode matrix-product identity: `c.backpropParamGrad σ x δOut` equals
`(c.paramJacobian σ x)ᵀ *ᵥ δOut`. -/
theorem backpropParamGrad_eq_paramJacobian_transpose_mulVec :
    ∀ {m n : ℕ} (c : ANNChain m n) (σ : c.VectorActSchedule) (x : Fin m → ℝ) (δOut : Fin n → ℝ),
      c.backpropParamGrad σ x δOut = (c.paramJacobian σ x)ᵀ.mulVec δOut
  | _, _, single _, _, _, _ => by
      rw [backpropParamGrad_single, paramJacobian_single]
      rfl
  | _, _, cons (m := m) (k := k) head tail, σ, x, δOut => by
      let σ₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := σ 0
      let z₁ : EuclideanSpace ℝ (Fin k) := CalculusMatrix.euclidOfFun (head.eval x)
      let a₁ : Fin k → ℝ := (σ₀ z₁).ofLp
      let g₁ :=
        (CalculusMatrix.euclideanJacobianMat σ₀ z₁)ᵀ.mulVec
          (tail.adjointAtOutput (fun j ↦ σ (j + 1)) a₁ δOut)
      let headJac :=
        tail.inputJacobian (fun j ↦ σ (j + 1)) a₁ *
          CalculusMatrix.euclideanJacobianMat σ₀ z₁ * oneLayerParamJacobian m k x
      let tailJac := tail.paramJacobian (fun j ↦ σ (j + 1)) a₁
      rw [backpropParamGrad_cons, paramJacobian_cons]
      change Fin.append ((oneLayerParamJacobian m k x)ᵀ.mulVec g₁)
        (tail.backpropParamGrad (fun j ↦ σ (j + 1)) a₁ δOut) =
        (Matrix.of fun i (idx : Fin ((k * m + k) + tail.paramBlockDim)) ↦
          Fin.addCases (fun k₁ ↦ headJac i k₁) (fun k₂ ↦ tailJac i k₂) idx)ᵀ.mulVec δOut
      rw [blockMatrix_transpose_mulVec]
      congr 1
      · simp only [headJac, g₁, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
        congr 2
        exact adjointAtOutput_eq_inputJacobian_transpose_mulVec tail (fun j ↦ σ (j + 1)) a₁ δOut
      · exact backpropParamGrad_eq_paramJacobian_transpose_mulVec tail (fun j ↦ σ (j + 1)) a₁ δOut

/-- **Main Parameter Backpropagation Theorem**: for any `ANNChain` satisfying
`c.DifferentiableAtInput σ x` and any loss `loss` differentiable at
`c.evalPreAct σ x c.packParams`, `c.backpropParamGrad` computes the exact Euclidean parameter
gradient `(gradient (fun θ ↦ loss (c.evalPreAct σ x θ)) c.packParams).ofLp`. -/
theorem backpropParamGrad_eq_gradient {m n : ℕ} (c : ANNChain m n)
    (σ : c.VectorActSchedule) {x : Fin m → ℝ}
    (hdiff : c.DifferentiableAtInput σ x)
    {loss : EuclideanSpace ℝ (Fin n) → ℝ}
    (hloss : DifferentiableAt ℝ loss (c.evalPreAct σ x c.packParams)) :
    c.backpropParamGrad σ x (gradient loss (c.evalPreAct σ x c.packParams)).ofLp =
      (gradient (fun θ ↦ loss (c.evalPreAct σ x θ)) c.packParams).ofLp := by
  rw [backpropParamGrad_eq_paramJacobian_transpose_mulVec,
    paramJacobian_eq_euclideanJacobianMat c σ hdiff,
    ← CalculusMatrix.gradient_comp_eq_euclideanJacobianMat_transpose_mulVec hloss
      (differentiableAt_evalPreAct_params c σ hdiff)]

end ANNChain

end NeuralNetwork

end

/- Internal non-degenerate sanity check (not exported in the public API). -/

section

namespace NeuralNetwork

open scoped Gradient Matrix

section Witness

private lemma differentiableAt_euclid_elemAct {d : ℕ} {a : ℝ → ℝ}
    (ha : Differentiable ℝ a) (z : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin d) ↦ CalculusMatrix.euclidOfFun (multidimAct a u.ofLp)) z := by
  refine ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.differentiableAt).comp z
    (differentiableAt_pi.mpr fun i ↦ ?_)
  exact (ha (z.ofLp i)).comp z (ANNChain.differentiableAt_ofLp_coord differentiableAt_id i)

private lemma hasFDerivAt_halfNormSq (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, (u.ofLp i) ^ 2)
      (∑ i : Fin 2, z.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
  have hcoord : ∀ i : Fin 2,
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u.ofLp i) ^ 2)
        ((2 * z.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
    intro i
    have hproj :
        HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    simpa [pow_one, mul_comm] using hproj.pow 2
  have hsum :
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, (u.ofLp i) ^ 2)
        (∑ i : Fin 2, (2 * z.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i) z :=
    HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  have hscaled := hsum.const_mul (1 / 2 : ℝ)
  have hclm :
      (1 / 2 : ℝ) • ∑ i : Fin 2, (2 * z.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i =
        ∑ i : Fin 2, z.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring
  exact hclm ▸ hscaled

private lemma gradient_halfNormSq_ofLp (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (gradient
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ∑ k : Fin 2, (u.ofLp k) ^ 2) z).ofLp i =
      z.ofLp i := by
  rw [CalculusMatrix.gradient_apply_eq_fderiv, (hasFDerivAt_halfNormSq z).fderiv,
    sum_apply]
  have hsingle :
      ∀ k : Fin 2,
        (z.ofLp k • EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single i (1 : ℝ)) =
          if k = i then z.ofLp i else 0 := by
    intro k
    rw [smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
      EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
    split_ifs with hk
    · subst hk; simp
    · simp
  simp_rw [hsingle, Finset.sum_ite_eq']
  simp

/-- Unconditional non-degenerate depth-2 witness for `ANNChain.backpropParamGrad_eq_gradient` on
`ℝ² → ℝ² → ℝ²` with coordinatewise softplus hidden activation and Euclidean squared-error loss,
verifying `c.length = 2`, `c.HasPosDims`, `c.paramBlockDim = 12`, a strictly nonzero parameter
gradient, and exact agreement with the Euclidean gradient. -/
theorem exists_annChain_backpropParamGrad_witness :
    ∃ (c : ANNChain 2 2) (σ : c.VectorActSchedule) (x : Fin 2 → ℝ)
      (loss : EuclideanSpace ℝ (Fin 2) → ℝ),
      c.length = 2 ∧
      c.HasPosDims ∧
      c.paramBlockDim = 12 ∧
      c.DifferentiableAtInput σ x ∧
      DifferentiableAt ℝ loss (c.evalPreAct σ x c.packParams) ∧
      c.backpropParamGrad σ x (gradient loss (c.evalPreAct σ x c.packParams)).ofLp ≠ 0 ∧
      c.backpropParamGrad σ x (gradient loss (c.evalPreAct σ x c.packParams)).ofLp =
        (gradient (fun θ ↦ loss (c.evalPreAct σ x θ)) c.packParams).ofLp := by
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => -1 | _, _ => 1
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 2 | _, _ => 1
  let c : ANNChain 2 2 := ANNChain.cons ⟨W₁, 0⟩ (ANNChain.single ⟨W₂, 0⟩)
  let softplus : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp t)
  let σ : c.VectorActSchedule := c.elemActSchedule (fun _ ↦ softplus)
  let x : Fin 2 → ℝ := 0
  let loss : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, (u.ofLp i) ^ 2
  have hsoftplus_diff : Differentiable ℝ softplus := fun t ↦
    (Real.differentiableAt_exp.const_add 1).log (by positivity)
  have hdiff : c.DifferentiableAtInput σ x := by
    refine ⟨?_, trivial⟩
    exact differentiableAt_euclid_elemAct hsoftplus_diff _
  have hloss : DifferentiableAt ℝ loss (c.evalPreAct σ x c.packParams) :=
    (hasFDerivAt_halfNormSq _).differentiableAt
  have hgrad_eq :
      c.backpropParamGrad σ x (gradient loss (c.evalPreAct σ x c.packParams)).ofLp =
        (gradient (fun θ ↦ loss (c.evalPreAct σ x θ)) c.packParams).ofLp :=
    c.backpropParamGrad_eq_gradient σ hdiff hloss
  have hne :
      c.backpropParamGrad σ x (gradient loss (c.evalPreAct σ x c.packParams)).ofLp ≠ 0 := by
    intro hzero
    let idx : Fin c.paramBlockDim := Fin.natAdd (2 * 2 + 2) (Fin.natAdd (2 * 2) (1 : Fin 2))
    have hidx := congrArg (fun v : Fin c.paramBlockDim → ℝ ↦ v idx) hzero
    have hval :
        c.backpropParamGrad σ x (gradient loss (c.evalPreAct σ x c.packParams)).ofLp idx =
          3 * Real.log 2 := by
      have hpre :
          (c.evalPreAct σ x c.packParams).ofLp (1 : Fin 2) = 3 * Real.log 2 := by
        rw [ANNChain.evalPreAct_elemActSchedule_eq_realize]
        simp [c, W₁, W₂, x, softplus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          one_add_one_eq_two]
        ring
      have hδ :
          (gradient loss (c.evalPreAct σ x c.packParams)).ofLp (1 : Fin 2) = 3 * Real.log 2 := by
        rw [gradient_halfNormSq_ofLp, hpre]
      have hbp1 := congrArg (fun v ↦ v idx)
        (ANNChain.backpropParamGrad_cons (head := ⟨W₁, 0⟩)
          (tail := ANNChain.single ⟨W₂, 0⟩) σ x
          (gradient loss (c.evalPreAct σ x c.packParams)).ofLp)
      have hbp2 := congrArg (fun v ↦ v (Fin.natAdd (2 * 2) (1 : Fin 2)))
        (ANNChain.backpropParamGrad_single (L := ⟨W₂, 0⟩) (fun j ↦ σ (j + 1))
          (σ 0 (CalculusMatrix.euclidOfFun ((⟨W₁, 0⟩ : AffineLayer 2 2).eval x))).ofLp
          (gradient loss (c.evalPreAct σ x c.packParams)).ofLp)
      have hstep :
          c.backpropParamGrad σ x (gradient loss (c.evalPreAct σ x c.packParams)).ofLp idx =
            ((oneLayerParamJacobian 2 2
              (σ 0 (CalculusMatrix.euclidOfFun ((⟨W₁, 0⟩ : AffineLayer 2 2).eval x))).ofLp)ᵀ.mulVec
              (gradient loss (c.evalPreAct σ x c.packParams)).ofLp)
              (Fin.natAdd (2 * 2) (1 : Fin 2)) :=
        hbp1.trans ((Fin.append_right _ _ _).trans hbp2)
      have hbias_entry : ∀ (u δ : Fin 2 → ℝ),
          ((oneLayerParamJacobian 2 2 u)ᵀ.mulVec δ) (Fin.natAdd (2 * 2) (1 : Fin 2)) =
            δ (1 : Fin 2) := by
        intro u δ
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
          oneLayerParamJacobian_def, Matrix.of_apply, Fin.addCases_right]
        simp
      exact (hstep.trans (hbias_entry _ _)).trans hδ
    rw [hval] at hidx
    have hpos : 0 < 3 * Real.log 2 := by
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    simp only [Pi.zero_apply] at hidx
    linarith
  exact ⟨c, σ, x, loss, rfl, by simp [c], rfl, hdiff, hloss, hne, hgrad_eq⟩

end Witness

end NeuralNetwork

end
