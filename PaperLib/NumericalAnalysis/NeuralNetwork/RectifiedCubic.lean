module

public import PaperLib.NumericalAnalysis.NeuralNetwork.LoopedNetwork
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card

/-!
# Rectified Cubic Activation and Budgeted Feedforward Neural Networks

This module defines the rectified cubic activation $\sigma(u) = \max(u, 0)^3$, proves its $C^2$
regularity and exact polynomial reconstruction identities, and defines budgeted feedforward
neural networks built on canonical `NeuralNetwork.AffineLayer` layers with depth, width, entry
magnitude, sparsity, and activation bounds together with smoothness inheritance, under standard
Lean axioms.

## Main Definitions

* `NeuralNetwork.rectifiedCubic`: the rectified cubic activation $u \mapsto \max(u, 0)^3$.
* `NeuralNetwork.AffineLayer.entryBound`, `NeuralNetwork.AffineLayer.contDiff`: uniform entry bound
  and analyticity (`ContDiff ℝ ⊤`) for canonical `NeuralNetwork.AffineLayer` layers.
* `NeuralNetwork.BudgetedNet`: feedforward network with explicit hidden-layer widths, hidden
  `AffineLayer` layers, linear scalar readout, recursive hidden-layer evaluation, and budget
  predicates.
* `NeuralNetwork.budgetedNNClass`: set of scalar functions realized by networks meeting a given
  architecture, entry-magnitude, sparsity, and activation budget.

## Main Results

* `NeuralNetwork.contDiff_rectifiedCubic`: `rectifiedCubic` is twice continuously differentiable
  (`ContDiff ℝ 2`).
* `NeuralNetwork.cube_eq_rectifiedCubic_sub`, `NeuralNetwork.six_mul_eq_rectifiedCubic_comb`,
  `NeuralNetwork.six_mul_sq_eq_rectifiedCubic_comb`: exact representations of $u^3$, $6u$, and
  $6u^2$ as linear combinations of shifted rectified cubics.
* `NeuralNetwork.BudgetedNet.contDiff_eval`: every `BudgetedNet` inherits $C^n$ regularity from
  its hidden and last-hidden activations.
-/

namespace NeuralNetwork

public section

section RectifiedCubic

/-- The rectified cubic activation function $u \mapsto \max(u, 0)^3$. -/
def rectifiedCubic (u : ℝ) : ℝ :=
  (max u 0) ^ 3

/-- Unfolding lemma for `rectifiedCubic`. -/
theorem rectifiedCubic_def : rectifiedCubic = fun u ↦ (max u 0) ^ 3 := by
  rfl

/-- Pointwise evaluation of `rectifiedCubic`. -/
@[simp]
theorem rectifiedCubic_apply (u : ℝ) : rectifiedCubic u = (max u 0) ^ 3 := by
  rfl

/-- `rectifiedCubic` is nonnegative everywhere. -/
theorem rectifiedCubic_nonneg (u : ℝ) : 0 ≤ rectifiedCubic u := by
  rw [rectifiedCubic_apply]
  exact pow_nonneg (le_max_right u 0) 3

/-- `rectifiedCubic` vanishes on nonpositive inputs. -/
theorem rectifiedCubic_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : rectifiedCubic u = 0 := by
  rw [rectifiedCubic_apply, max_eq_right hu]
  norm_num

/-- `rectifiedCubic` agrees with `u ^ 3` on nonnegative inputs. -/
theorem rectifiedCubic_eq_pow_of_nonneg {u : ℝ} (hu : 0 ≤ u) : rectifiedCubic u = u ^ 3 := by
  rw [rectifiedCubic_apply, max_eq_left hu]

/-- Exact representation of `u ^ 3` as a difference of rectified cubics. -/
theorem cube_eq_rectifiedCubic_sub (u : ℝ) :
    u ^ 3 = rectifiedCubic u - rectifiedCubic (-u) := by
  rcases le_total 0 u with hu | hu
  · rw [rectifiedCubic_eq_pow_of_nonneg hu,
      rectifiedCubic_eq_zero_of_nonpos (neg_nonpos.mpr hu), sub_zero]
  · rw [rectifiedCubic_eq_zero_of_nonpos hu,
      rectifiedCubic_eq_pow_of_nonneg (neg_nonneg.mpr hu)]
    ring

/-- Exact representation of `6 * u` as a linear combination of shifted rectified cubics. -/
theorem six_mul_eq_rectifiedCubic_comb (u : ℝ) :
    6 * u =
      (rectifiedCubic (u + 1) - rectifiedCubic (-(u + 1))) -
        2 * (rectifiedCubic u - rectifiedCubic (-u)) +
        (rectifiedCubic (u - 1) - rectifiedCubic (-(u - 1))) := by
  rw [← cube_eq_rectifiedCubic_sub (u + 1), ← cube_eq_rectifiedCubic_sub u,
    ← cube_eq_rectifiedCubic_sub (u - 1)]
  ring

/-- Exact representation of `6 * u ^ 2` as a linear combination of shifted rectified cubics. -/
theorem six_mul_sq_eq_rectifiedCubic_comb (u : ℝ) :
    6 * u ^ 2 =
      (rectifiedCubic (u + 1) - rectifiedCubic (-(u + 1))) -
        (rectifiedCubic (u - 1) - rectifiedCubic (-(u - 1))) - 2 := by
  rw [← cube_eq_rectifiedCubic_sub (u + 1), ← cube_eq_rectifiedCubic_sub (u - 1)]
  ring

/-- First derivative of `rectifiedCubic` at every real point. -/
theorem hasDerivAt_rectifiedCubic (u : ℝ) :
    HasDerivAt rectifiedCubic (3 * (max u 0) ^ 2) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hEq : rectifiedCubic =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      exact rectifiedCubic_eq_zero_of_nonpos (le_of_lt hx)
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 u := hasDerivAt_const u 0
    have h := h0.congr_of_eventuallyEq hEq
    simpa [max_eq_right (le_of_lt hu)] using h
  · rw [max_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ 2) (fun t ↦ ?_) ?_
    · rw [rectifiedCubic_eq_zero_of_nonpos le_rfl, sub_zero, zero_add, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, rectifiedCubic_apply, abs_pow,
        abs_of_nonneg (le_max_right t 0)]
      by_cases ht : t = 0
      · simp [ht]
      · have hmax : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
        have hpos : 0 < |t| := abs_pos.mpr ht
        calc
          |t|⁻¹ * max t 0 ^ 3 ≤ |t|⁻¹ * |t| ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right t 0) hmax 3)
              (inv_nonneg.mpr hpos.le)
          _ = |t| ^ 2 := by field_simp [hpos.ne']
    · have hcont : Continuous (fun t : ℝ ↦ |t| ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hEq : rectifiedCubic =ᶠ[nhds u] fun x : ℝ ↦ x ^ 3 := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      exact rectifiedCubic_eq_pow_of_nonneg (le_of_lt hx)
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 3) ((3 : ℕ) * u ^ (3 - 1)) u := hasDerivAt_pow 3 u
    have h := hp.congr_of_eventuallyEq hEq
    simpa [max_eq_left (le_of_lt hu)] using h

/-- Explicit formula for `deriv rectifiedCubic`. -/
@[simp]
theorem deriv_rectifiedCubic (u : ℝ) :
    deriv rectifiedCubic u = 3 * (max u 0) ^ 2 :=
  (hasDerivAt_rectifiedCubic u).deriv

/-- Second derivative of `rectifiedCubic` at every real point. -/
theorem hasDerivAt_deriv_rectifiedCubic (u : ℝ) :
    HasDerivAt (deriv rectifiedCubic) (6 * max u 0) u := by
  have hfun : deriv rectifiedCubic = fun x ↦ 3 * (max x 0) ^ 2 := funext deriv_rectifiedCubic
  rw [hfun]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hEq : (fun x : ℝ ↦ 3 * (max x 0) ^ 2) =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      simp [max_eq_right (le_of_lt hx)]
    have h := (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hEq
    simpa [max_eq_right (le_of_lt hu)] using h
  · rw [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ 3 * |t|) (fun t ↦ ?_) ?_
    · rw [max_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, zero_add, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        abs_pow, abs_of_nonneg (le_max_right t 0)]
      by_cases ht : t = 0
      · simp [ht]
      · have hmax : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
        have hpos : 0 < |t| := abs_pos.mpr ht
        calc
          |t|⁻¹ * (3 * max t 0 ^ 2) ≤ |t|⁻¹ * (3 * |t| ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right t 0) hmax 2)
                (by norm_num))
              (inv_nonneg.mpr hpos.le)
          _ = 3 * |t| := by field_simp [hpos.ne']
    · have hcont : Continuous (fun t : ℝ ↦ 3 * |t|) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hEq : (fun x : ℝ ↦ 3 * (max x 0) ^ 2) =ᶠ[nhds u] fun x : ℝ ↦ 3 * x ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      rw [max_eq_left (le_of_lt hx)]
    have hp : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (0 * u ^ 2 + 3 * ((2 : ℕ) * u ^ (2 - 1))) u :=
      (hasDerivAt_const u (3 : ℝ)).mul (hasDerivAt_pow 2 u)
    have h := hp.congr_of_eventuallyEq hEq
    have hval : 0 * u ^ 2 + 3 * ((2 : ℕ) * u ^ (2 - 1)) = 6 * max u 0 := by
      rw [max_eq_left (le_of_lt hu)]
      norm_num
      ring
    rwa [hval] at h

/-- Explicit formula for the second derivative of `rectifiedCubic`. -/
@[simp]
theorem deriv_deriv_rectifiedCubic (u : ℝ) :
    deriv (deriv rectifiedCubic) u = 6 * max u 0 :=
  (hasDerivAt_deriv_rectifiedCubic u).deriv

/-- `rectifiedCubic` is twice continuously differentiable on `ℝ`. -/
theorem contDiff_rectifiedCubic : ContDiff ℝ 2 rectifiedCubic := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_rectifiedCubic u).differentiableAt, by simp, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_deriv_rectifiedCubic u).differentiableAt, by simp, ?_⟩
  rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 by norm_num, contDiff_zero]
  have hfun : deriv (deriv rectifiedCubic) = fun u ↦ 6 * max u 0 :=
    funext deriv_deriv_rectifiedCubic
  rw [hfun]
  fun_prop

end RectifiedCubic

section BudgetedLayersAndNets

namespace AffineLayer

variable {inDim outDim : ℕ}

/-- Uniform magnitude bound `Λ` on all weights and biases of an affine layer. -/
def entryBound (layer : AffineLayer inDim outDim) (Λ : ℝ) : Prop :=
  (∀ i j, |layer.weight i j| ≤ Λ) ∧ (∀ i, |layer.bias i| ≤ Λ)

/-- Unfolding lemma for `AffineLayer.entryBound`. -/
theorem entryBound_def (layer : AffineLayer inDim outDim) (Λ : ℝ) :
    layer.entryBound Λ =
      ((∀ i j, |layer.weight i j| ≤ Λ) ∧ (∀ i, |layer.bias i| ≤ Λ)) := by
  rfl

/-- Characterization of `AffineLayer.entryBound`. -/
theorem entryBound_iff (layer : AffineLayer inDim outDim) (Λ : ℝ) :
    layer.entryBound Λ ↔
      (∀ i j, |layer.weight i j| ≤ Λ) ∧ (∀ i, |layer.bias i| ≤ Λ) := by
  rfl

/-- Every `AffineLayer` evaluation is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff (layer : AffineLayer inDim outDim) : ContDiff ℝ ⊤ layer.eval := by
  rw [contDiff_pi]
  intro i
  have hfun : (fun x : Fin inDim → ℝ ↦ layer.eval x i) =
      fun x ↦ (∑ j, layer.weight i j * x j) + layer.bias i :=
    funext fun x ↦ by
      rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine ContDiff.add ?_ contDiff_const
  refine ContDiff.sum fun j _ ↦ ?_
  exact contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin inDim ↦ ℝ) j)

end AffineLayer

/-- A feedforward neural network with `depth` hidden layers, explicit layer widths, and a linear
scalar readout. -/
structure BudgetedNet (inDim : ℕ) where
  /-- Number of hidden layers. -/
  depth : ℕ
  /-- Widths of the input layer (`0`) and each hidden layer (`1, ..., depth`). -/
  widths : Fin (depth + 1) → ℕ
  /-- Input width matches `inDim`. -/
  widths_zero : widths 0 = inDim
  /-- Hidden affine layers connecting consecutive widths. -/
  hiddenLayers : (ℓ : Fin depth) → AffineLayer (widths ℓ.castSucc) (widths ℓ.succ)
  /-- Linear readout weights applied to the final hidden representation. -/
  readoutWeight : Fin (widths (Fin.last depth)) → ℝ
  /-- Scalar readout bias. -/
  readoutBias : ℝ

namespace BudgetedNet

variable {inDim : ℕ}

/-- Recursive hidden-layer representation of `net`, applying `σ` on interior hidden layers and
`σLast` on the final hidden layer. -/
def hiddenEval (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ) :
    (ℓ : Fin (net.depth + 1)) → (Fin inDim → ℝ) → (Fin (net.widths ℓ) → ℝ) :=
  Fin.induction
    (fun z i ↦ z (i.cast net.widths_zero))
    (fun k prev z i ↦
      (if k.val + 1 = net.depth then σLast else σ) ((net.hiddenLayers k).eval (prev z) i))

/-- Unfolding lemma for `BudgetedNet.hiddenEval`. -/
theorem hiddenEval_def (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ) :
    net.hiddenEval σ σLast =
      Fin.induction
        (fun z i ↦ z (i.cast net.widths_zero))
        (fun k prev z i ↦
          (if k.val + 1 = net.depth then σLast else σ)
            ((net.hiddenLayers k).eval (prev z) i)) := by
  rfl

/-- Evaluation of `hiddenEval` at layer `0` (input layer). -/
@[simp]
theorem hiddenEval_zero (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ)
    (z : Fin inDim → ℝ) (i : Fin (net.widths 0)) :
    net.hiddenEval σ σLast 0 z i = z (i.cast net.widths_zero) := by
  rw [hiddenEval_def, Fin.induction_zero]

/-- Evaluation of `hiddenEval` at a successor hidden layer `k.succ`. -/
@[simp]
theorem hiddenEval_succ (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ)
    (k : Fin net.depth) (z : Fin inDim → ℝ) (i : Fin (net.widths k.succ)) :
    net.hiddenEval σ σLast k.succ z i =
      (if k.val + 1 = net.depth then σLast else σ)
        ((net.hiddenLayers k).eval (net.hiddenEval σ σLast k.castSucc z) i) := by
  dsimp only [hiddenEval]
  rw [Fin.induction_succ]

/-- Scalar evaluation of a `BudgetedNet` with hidden activation `σ` and last-hidden activation
`σLast`. -/
def eval (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ) (z : Fin inDim → ℝ) : ℝ :=
  (∑ j, net.readoutWeight j * net.hiddenEval σ σLast (Fin.last net.depth) z j) +
    net.readoutBias

/-- Unfolding lemma for `BudgetedNet.eval`. -/
theorem eval_def (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ) :
    net.eval σ σLast =
      fun z ↦
        (∑ j, net.readoutWeight j * net.hiddenEval σ σLast (Fin.last net.depth) z j) +
          net.readoutBias := by
  rfl

/-- Pointwise evaluation of `BudgetedNet.eval`. -/
@[simp]
theorem eval_apply (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ) (z : Fin inDim → ℝ) :
    net.eval σ σLast z =
      (∑ j, net.readoutWeight j * net.hiddenEval σ σLast (Fin.last net.depth) z j) +
        net.readoutBias := by
  rfl

/-- All hidden-layer widths of `net` are bounded by `W`. -/
def HiddenWidthsLe (net : BudgetedNet inDim) (W : ℕ) : Prop :=
  ∀ ℓ : Fin net.depth, net.widths ℓ.succ ≤ W

/-- Unfolding lemma for `BudgetedNet.HiddenWidthsLe`. -/
theorem hiddenWidthsLe_def (net : BudgetedNet inDim) (W : ℕ) :
    net.HiddenWidthsLe W = (∀ ℓ : Fin net.depth, net.widths ℓ.succ ≤ W) := by
  rfl

/-- Characterization of `BudgetedNet.HiddenWidthsLe`. -/
theorem hiddenWidthsLe_iff (net : BudgetedNet inDim) (W : ℕ) :
    net.HiddenWidthsLe W ↔ ∀ ℓ : Fin net.depth, net.widths ℓ.succ ≤ W := by
  rfl

/-- All hidden-layer and readout parameters of `net` are bounded in magnitude by `Λ`. -/
def EntriesBounded (net : BudgetedNet inDim) (Λ : ℝ) : Prop :=
  (∀ ℓ : Fin net.depth, (net.hiddenLayers ℓ).entryBound Λ) ∧
    (∀ j, |net.readoutWeight j| ≤ Λ) ∧ |net.readoutBias| ≤ Λ

/-- Unfolding lemma for `BudgetedNet.EntriesBounded`. -/
theorem entriesBounded_def (net : BudgetedNet inDim) (Λ : ℝ) :
    net.EntriesBounded Λ =
      ((∀ ℓ : Fin net.depth, (net.hiddenLayers ℓ).entryBound Λ) ∧
        (∀ j, |net.readoutWeight j| ≤ Λ) ∧ |net.readoutBias| ≤ Λ) := by
  rfl

/-- Characterization of `BudgetedNet.EntriesBounded`. -/
theorem entriesBounded_iff (net : BudgetedNet inDim) (Λ : ℝ) :
    net.EntriesBounded Λ ↔
      (∀ ℓ : Fin net.depth, (net.hiddenLayers ℓ).entryBound Λ) ∧
        (∀ j, |net.readoutWeight j| ≤ Λ) ∧ |net.readoutBias| ≤ Λ := by
  rfl

/-- Total number of nonzero parameters across all hidden layers and the linear readout. -/
noncomputable def totalNnz (net : BudgetedNet inDim) : ℕ :=
  (∑ ℓ : Fin net.depth, (net.hiddenLayers ℓ).nnz) +
    ({ j : Fin (net.widths (Fin.last net.depth)) | net.readoutWeight j ≠ 0 }).ncard +
    ({ _u : Unit | net.readoutBias ≠ 0 }).ncard

/-- Unfolding lemma for `BudgetedNet.totalNnz`. -/
theorem totalNnz_def (net : BudgetedNet inDim) :
    net.totalNnz =
      (∑ ℓ : Fin net.depth, (net.hiddenLayers ℓ).nnz) +
        ({ j : Fin (net.widths (Fin.last net.depth)) | net.readoutWeight j ≠ 0 }).ncard +
        ({ _u : Unit | net.readoutBias ≠ 0 }).ncard := by
  rfl

/-- Total nonzero parameter count is bounded by `P₀`. -/
def SparsityLe (net : BudgetedNet inDim) (P₀ : ℕ) : Prop :=
  net.totalNnz ≤ P₀

/-- Unfolding lemma for `BudgetedNet.SparsityLe`. -/
theorem sparsityLe_def (net : BudgetedNet inDim) (P₀ : ℕ) :
    net.SparsityLe P₀ = (net.totalNnz ≤ P₀) := by
  rfl

/-- Characterization of `BudgetedNet.SparsityLe`. -/
theorem sparsityLe_iff (net : BudgetedNet inDim) (P₀ : ℕ) :
    net.SparsityLe P₀ ↔ net.totalNnz ≤ P₀ := by
  rfl

/-- All hidden-layer post-activations are uniformly bounded by `A` on the input set `Z`. -/
def ActivationsBoundedOn (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ)
    (Z : Set (Fin inDim → ℝ)) (A : ℝ) : Prop :=
  ∀ z ∈ Z, ∀ ℓ : Fin net.depth, ∀ i : Fin (net.widths ℓ.succ),
    |net.hiddenEval σ σLast ℓ.succ z i| ≤ A

/-- Unfolding lemma for `BudgetedNet.ActivationsBoundedOn`. -/
theorem activationsBoundedOn_def (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ)
    (Z : Set (Fin inDim → ℝ)) (A : ℝ) :
    net.ActivationsBoundedOn σ σLast Z A =
      (∀ z ∈ Z, ∀ ℓ : Fin net.depth, ∀ i : Fin (net.widths ℓ.succ),
        |net.hiddenEval σ σLast ℓ.succ z i| ≤ A) := by
  rfl

/-- Characterization of `BudgetedNet.ActivationsBoundedOn`. -/
theorem activationsBoundedOn_iff (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ)
    (Z : Set (Fin inDim → ℝ)) (A : ℝ) :
    net.ActivationsBoundedOn σ σLast Z A ↔
      ∀ z ∈ Z, ∀ ℓ : Fin net.depth, ∀ i : Fin (net.widths ℓ.succ),
        |net.hiddenEval σ σLast ℓ.succ z i| ≤ A := by
  rfl

/-- Combined architectural, magnitude, sparsity, and activation budget predicate on a
`BudgetedNet`. -/
def InBudget (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ) (Z : Set (Fin inDim → ℝ))
    (W L P₀ : ℕ) (Λ A : ℝ) : Prop :=
  net.depth ≤ L ∧ net.HiddenWidthsLe W ∧ net.EntriesBounded Λ ∧
    net.SparsityLe P₀ ∧ net.ActivationsBoundedOn σ σLast Z A

/-- Unfolding lemma for `BudgetedNet.InBudget`. -/
theorem inBudget_def (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ) (Z : Set (Fin inDim → ℝ))
    (W L P₀ : ℕ) (Λ A : ℝ) :
    net.InBudget σ σLast Z W L P₀ Λ A =
      (net.depth ≤ L ∧ net.HiddenWidthsLe W ∧ net.EntriesBounded Λ ∧
        net.SparsityLe P₀ ∧ net.ActivationsBoundedOn σ σLast Z A) := by
  rfl

/-- Characterization of `BudgetedNet.InBudget`. -/
theorem inBudget_iff (net : BudgetedNet inDim) (σ σLast : ℝ → ℝ) (Z : Set (Fin inDim → ℝ))
    (W L P₀ : ℕ) (Λ A : ℝ) :
    net.InBudget σ σLast Z W L P₀ Λ A ↔
      net.depth ≤ L ∧ net.HiddenWidthsLe W ∧ net.EntriesBounded Λ ∧
        net.SparsityLe P₀ ∧ net.ActivationsBoundedOn σ σLast Z A := by
  rfl

/-- Every hidden-layer representation of a `BudgetedNet` inherits `ContDiff ℝ n` regularity from
its activations `σ` and `σLast`. -/
theorem contDiff_hiddenEval {n : WithTop ℕ∞} (net : BudgetedNet inDim) {σ σLast : ℝ → ℝ}
    (hσ : ContDiff ℝ n σ) (hσLast : ContDiff ℝ n σLast) (ℓ : Fin (net.depth + 1)) :
    ContDiff ℝ n (net.hiddenEval σ σLast ℓ) := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [contDiff_pi]
    intro i
    simpa only [hiddenEval_zero] using
      contDiff_apply ℝ (fun _ : Fin inDim ↦ ℝ) (i.cast net.widths_zero)
  | succ k ih =>
    rw [contDiff_pi]
    intro i
    have hact : ContDiff ℝ n (if k.val + 1 = net.depth then σLast else σ) := by
      split_ifs
      · exact hσLast
      · exact hσ
    have hlayer : ContDiff ℝ n ((net.hiddenLayers k).eval ∘ net.hiddenEval σ σLast k.castSucc) :=
      ((net.hiddenLayers k).contDiff.of_le le_top).comp ih
    have hcoord :
        ContDiff ℝ n (fun z ↦ (net.hiddenLayers k).eval (net.hiddenEval σ σLast k.castSucc z) i) :=
      (contDiff_apply ℝ (fun _ : Fin (net.widths k.succ) ↦ ℝ) i).comp hlayer
    simpa only [hiddenEval_succ, Function.comp_def] using hact.comp hcoord

/-- Scalar evaluation of a `BudgetedNet` inherits `ContDiff ℝ n` regularity from `σ` and `σLast`.
-/
theorem contDiff_eval {n : WithTop ℕ∞} (net : BudgetedNet inDim) {σ σLast : ℝ → ℝ}
    (hσ : ContDiff ℝ n σ) (hσLast : ContDiff ℝ n σLast) :
    ContDiff ℝ n (net.eval σ σLast) := by
  rw [eval_def]
  refine ContDiff.add ?_ contDiff_const
  refine ContDiff.sum fun j _ ↦ ?_
  exact contDiff_const.mul
    ((contDiff_apply ℝ (fun _ : Fin (net.widths (Fin.last net.depth)) ↦ ℝ) j).comp
      (net.contDiff_hiddenEval hσ hσLast (Fin.last net.depth)))

/-- Every `BudgetedNet` with rectified cubic hidden activations and `C^2` final hidden activation
is `C^2`. -/
theorem contDiff_two_eval_rectifiedCubic (net : BudgetedNet inDim) {σLast : ℝ → ℝ}
    (hσLast : ContDiff ℝ 2 σLast) :
    ContDiff ℝ 2 (net.eval rectifiedCubic σLast) :=
  net.contDiff_eval contDiff_rectifiedCubic hσLast

end BudgetedNet

/-- The class of scalar functions `(Fin inDim → ℝ) → ℝ` realized by `BudgetedNet`s satisfying a
given width, depth, sparsity, parameter-magnitude, and activation budget. -/
def budgetedNNClass (inDim : ℕ) (σ σLast : ℝ → ℝ) (Z : Set (Fin inDim → ℝ))
    (W L P₀ : ℕ) (Λ A : ℝ) : Set ((Fin inDim → ℝ) → ℝ) :=
  { f | ∃ net : BudgetedNet inDim, net.InBudget σ σLast Z W L P₀ Λ A ∧ f = net.eval σ σLast }

/-- Unfolding lemma for `budgetedNNClass`. -/
theorem budgetedNNClass_def (inDim : ℕ) (σ σLast : ℝ → ℝ) (Z : Set (Fin inDim → ℝ))
    (W L P₀ : ℕ) (Λ A : ℝ) :
    budgetedNNClass inDim σ σLast Z W L P₀ Λ A =
      { f | ∃ net : BudgetedNet inDim, net.InBudget σ σLast Z W L P₀ Λ A ∧
        f = net.eval σ σLast } := by
  rfl

/-- Membership characterization for `budgetedNNClass`. -/
@[simp]
theorem mem_budgetedNNClass_iff {inDim : ℕ} {σ σLast : ℝ → ℝ} {Z : Set (Fin inDim → ℝ)}
    {W L P₀ : ℕ} {Λ A : ℝ} {f : (Fin inDim → ℝ) → ℝ} :
    f ∈ budgetedNNClass inDim σ σLast Z W L P₀ Λ A ↔
      ∃ net : BudgetedNet inDim, net.InBudget σ σLast Z W L P₀ Λ A ∧ f = net.eval σ σLast := by
  rfl

/-- Every function in `budgetedNNClass` inherits `ContDiff ℝ n` regularity from its activations. -/
theorem contDiff_of_mem_budgetedNNClass {inDim : ℕ} {n : WithTop ℕ∞} {σ σLast : ℝ → ℝ}
    {Z : Set (Fin inDim → ℝ)} {W L P₀ : ℕ} {Λ A : ℝ} {f : (Fin inDim → ℝ) → ℝ}
    (hf : f ∈ budgetedNNClass inDim σ σLast Z W L P₀ Λ A)
    (hσ : ContDiff ℝ n σ) (hσLast : ContDiff ℝ n σLast) :
    ContDiff ℝ n f := by
  rcases hf with ⟨net, -, rfl⟩
  exact net.contDiff_eval hσ hσLast

end BudgetedLayersAndNets

end

end NeuralNetwork
