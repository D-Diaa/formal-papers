module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Spectral Perturbation Bounds and Positive-Homogeneity Layer Balancing for Neural Networks

This module develops spectral-norm forward bounds, exact inductive and linearized perturbation
estimates, positive `1`-homogeneity layer balancing, and a four-layer sharpness counterexample
for zero-bias feedforward neural networks (`NeuralNetwork.ANNChain`), following Neyshabur,
Bhojanapalli, and Srebro (2018, ICLR).

## Main declarations

- Zero-bias layer chain constructors: `NeuralNetwork.ANNChain.ofLinearWeights`,
  `NeuralNetwork.ANNChain.ofUniformWeights`, together with recursion, depth, and realization API.
- Euclidean norm helpers: `NeuralNetwork.norm_toLp_multidimAct_sub_le`,
  `NeuralNetwork.norm_toLp_multidimAct_le`, `NeuralNetwork.norm_toLp_mulVec_le_spectralNorm`,
  and `NeuralNetwork.abs_apply_le_norm_toLp`.
- Forward and inductive perturbation bounds: `NeuralNetwork.norm_realize_ofLinearWeights_sub_le`,
  `NeuralNetwork.norm_realize_ofLinearWeights_le`, and
  `NeuralNetwork.norm_realize_ofLinearWeights_add_sub_le`.
- Spectral perturbation theorem: `NeuralNetwork.prod_one_add_sub_one_le_exp_one_mul_sum`,
  `NeuralNetwork.spectral_perturbation_le`, and
  `NeuralNetwork.spectral_perturbation_le_of_layerwise`.
- Positive `1`-homogeneity and layer balancing: `NeuralNetwork.IsPosHomogeneous`,
  `NeuralNetwork.isPosHomogeneous_relu`, `NeuralNetwork.lipschitzWith_one_relu`,
  `NeuralNetwork.realize_ofLinearWeights_smul_input`,
  `NeuralNetwork.realize_ofLinearWeights_smul_eq`,
  `NeuralNetwork.realize_ofLinearWeights_smul_eq_of_prod_eq_one`,
  `NeuralNetwork.balancedWeights`, and `NeuralNetwork.exists_balanced_ofLinearWeights`.
- Sharpness counterexample: `NeuralNetwork.not_spectral_perturbation_of_le_one_four_layers`.
-/

public section

namespace NeuralNetwork

/-! ### 1. Zero-Bias Linear Layer Chains -/

namespace ANNChain

/-- Construct a zero-bias `(L + 1)`-layer `ANNChain` with layer widths `dims : Fin (L + 2) → ℕ`
and weight matrices `W l : Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ`. -/
def ofLinearWeights :
    (L : ℕ) → (dims : Fin (L + 2) → ℕ) →
      (∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) →
      ANNChain (dims 0) (dims (Fin.last (L + 1)))
  | 0, _, W => ANNChain.single ⟨W 0, 0⟩
  | L + 1, dims, W =>
      ANNChain.cons ⟨W 0, 0⟩
        (ofLinearWeights L (fun i ↦ dims i.succ) (fun l ↦ W l.succ))

/-- Base case (`1`-layer network) of `ANNChain.ofLinearWeights`. -/
@[simp, grind =]
lemma ofLinearWeights_zero (dims : Fin 2 → ℕ)
    (W : ∀ l : Fin 1, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    ofLinearWeights 0 dims W = ANNChain.single ⟨W 0, 0⟩ := by rfl

/-- Inductive step of `ANNChain.ofLinearWeights`. -/
@[simp, grind =]
lemma ofLinearWeights_succ (L : ℕ) (dims : Fin (L + 3) → ℕ)
    (W : ∀ l : Fin (L + 2), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    ofLinearWeights (L + 1) dims W =
      ANNChain.cons ⟨W 0, 0⟩
        (ofLinearWeights L (fun i ↦ dims i.succ) (fun l ↦ W l.succ)) := by rfl

/-- The depth of `ANNChain.ofLinearWeights L dims W` is `L + 1`. -/
@[simp, grind =]
lemma length_ofLinearWeights (L : ℕ) (dims : Fin (L + 2) → ℕ)
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    (ofLinearWeights L dims W).length = L + 1 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [ofLinearWeights_succ]
    exact (length_cons ⟨W 0, 0⟩ _).trans (congrArg (· + 1) (ih (fun i ↦ dims i.succ) _))

/-- Realization of a single-layer zero-bias chain equals matrix-vector multiplication. -/
theorem realize_ofLinearWeights_zero (dims : Fin 2 → ℕ)
    (W : ∀ l : Fin 1, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (a : ℝ → ℝ) (x : Fin (dims 0) → ℝ) :
    (ofLinearWeights 0 dims W).realize a x = (W 0).mulVec x := by
  rw [ofLinearWeights_zero]
  exact (realize_single ⟨W 0, 0⟩ a x).trans (by rw [AffineLayer.eval_def, add_zero])

/-- Recursive realization formula for `ANNChain.ofLinearWeights (L + 1)`. -/
theorem realize_ofLinearWeights_succ (L : ℕ) (dims : Fin (L + 3) → ℕ)
    (W : ∀ l : Fin (L + 2), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (a : ℝ → ℝ) (x : Fin (dims 0) → ℝ) :
    (ofLinearWeights (L + 1) dims W).realize a x =
      (ofLinearWeights L (fun i ↦ dims i.succ) (fun l ↦ W l.succ)).realize a
        (multidimAct a ((W 0).mulVec x)) := by
  rw [ofLinearWeights_succ]
  exact (realize_cons ⟨W 0, 0⟩ _ a x).trans <|
    congrArg _ (congrArg (multidimAct a) ((AffineLayer.eval_def ⟨W 0, 0⟩ x).trans (add_zero _)))

/-- A zero-bias chain with an origin-preserving activation (`a 0 = 0`) maps `0` to `0`. -/
theorem realize_ofLinearWeights_zero_vec {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {a : ℝ → ℝ} (ha0 : a 0 = 0) :
    (ofLinearWeights L dims W).realize a 0 = 0 := by
  induction L with
  | zero =>
    rw [realize_ofLinearWeights_zero]
    exact Matrix.mulVec_zero (W 0)
  | succ L ih =>
    rw [realize_ofLinearWeights_succ]
    have hmul : (W 0).mulVec (0 : Fin (dims 0) → ℝ) = 0 := Matrix.mulVec_zero (W 0)
    have hact : multidimAct a (0 : Fin (dims (Fin.succ 0)) → ℝ) = 0 := by
      funext i; rw [multidimAct_apply, Pi.zero_apply, ha0]
    rw [hmul, hact]
    exact ih (dims := fun i ↦ dims i.succ) (fun l ↦ W l.succ)

/-- Construct a zero-bias `(L + 1)`-layer uniform-width `ANNChain d d` from weight matrices
`W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ`. -/
def ofUniformWeights {d : ℕ} (L : ℕ) (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) :
    ANNChain d d :=
  ofLinearWeights L (fun _ ↦ d) W

/-- Definitional expansion of `ANNChain.ofUniformWeights`. -/
theorem ofUniformWeights_def {d : ℕ} (L : ℕ)
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) :
    ofUniformWeights L W = ofLinearWeights L (fun _ ↦ d) W := by rfl

/-- Base case (`1`-layer uniform-width network) of `ANNChain.ofUniformWeights`. -/
@[simp, grind =]
lemma ofUniformWeights_zero {d : ℕ} (W : Fin 1 → Matrix (Fin d) (Fin d) ℝ) :
    ofUniformWeights 0 W = ANNChain.single ⟨W 0, 0⟩ := by rfl

/-- Inductive step of `ANNChain.ofUniformWeights`. -/
@[simp, grind =]
lemma ofUniformWeights_succ {d : ℕ} (L : ℕ)
    (W : Fin (L + 2) → Matrix (Fin d) (Fin d) ℝ) :
    ofUniformWeights (L + 1) W =
      ANNChain.cons ⟨W 0, 0⟩ (ofUniformWeights L (fun l ↦ W l.succ)) := by rfl

/-- The depth of `ANNChain.ofUniformWeights L W` is `L + 1`. -/
@[simp, grind =]
lemma length_ofUniformWeights {d : ℕ} (L : ℕ)
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) :
    (ofUniformWeights L W).length = L + 1 :=
  length_ofLinearWeights L (fun _ ↦ d) W

/-- Realization of a single-layer uniform-width zero-bias chain. -/
theorem realize_ofUniformWeights_zero {d : ℕ} (W : Fin 1 → Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (ofUniformWeights 0 W).realize a x = (W 0).mulVec x :=
  realize_ofLinearWeights_zero (fun _ ↦ d) W a x

/-- Recursive realization formula for `ANNChain.ofUniformWeights (L + 1)`. -/
theorem realize_ofUniformWeights_succ {d : ℕ} (L : ℕ)
    (W : Fin (L + 2) → Matrix (Fin d) (Fin d) ℝ) (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (ofUniformWeights (L + 1) W).realize a x =
      (ofUniformWeights L (fun l ↦ W l.succ)).realize a
        (multidimAct a ((W 0).mulVec x)) :=
  realize_ofLinearWeights_succ L (fun _ ↦ d) W a x

end ANNChain

/-! ### 2. Euclidean Norm Helpers for Activations and Linear Maps -/

section EuclideanHelpers

/-- Coordinatewise application of a `1`-Lipschitz scalar activation is `1`-Lipschitz in the
Euclidean `ℓ²` norm. -/
theorem norm_toLp_multidimAct_sub_le {n : ℕ} {a : ℝ → ℝ} (ha : LipschitzWith 1 a)
    (x y : Fin n → ℝ) :
    ‖WithLp.toLp 2 (multidimAct a x) - WithLp.toLp 2 (multidimAct a y)‖ ≤
      ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlip : |a (x i) - a (y i)| ≤ |x i - y i| := by
    simpa [Real.dist_eq] using ha.dist_le_mul (x i) (y i)
  simpa [multidimAct_apply, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlip 2

/-- A `1`-Lipschitz activation with `a 0 = 0` contracts Euclidean `ℓ²` norms coordinatewise. -/
theorem norm_toLp_multidimAct_le {n : ℕ} {a : ℝ → ℝ} (ha : LipschitzWith 1 a)
    (ha0 : a 0 = 0) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (multidimAct a x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  have hzero : multidimAct a (0 : Fin n → ℝ) = 0 := by
    funext i; simpa [multidimAct_apply] using ha0
  simpa [hzero] using norm_toLp_multidimAct_sub_le ha x 0

/-- Euclidean operator-norm bound for matrix-vector multiplication via `Matrix.spectralNorm`. -/
theorem norm_toLp_mulVec_le_spectralNorm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (W.mulVec x)‖ ≤ Matrix.spectralNorm W * ‖WithLp.toLp 2 x‖ := by
  have heq : W.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (W.mulVec x) := by ext i; rfl
  rw [← heq]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm W (WithLp.toLp 2 x)

/-- Every coordinate of a real vector is bounded in absolute value by its Euclidean `ℓ²` norm. -/
theorem abs_apply_le_norm_toLp {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    |v j| ≤ ‖WithLp.toLp 2 v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) j

end EuclideanHelpers

/-! ### 3. Forward Spectral Bounds and Exact Inductive Perturbation -/

section ForwardAndInductivePerturbation

/-- Global Lipschitz bound for a zero-bias `(L + 1)`-layer network with a `1`-Lipschitz
activation: the Lipschitz constant is bounded by the product of the layer spectral norms. -/
theorem norm_realize_ofLinearWeights_sub_le {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {a : ℝ → ℝ} (ha : LipschitzWith 1 a) (x y : Fin (dims 0) → ℝ) :
    ‖WithLp.toLp 2 ((ANNChain.ofLinearWeights L dims W).realize a x -
        (ANNChain.ofLinearWeights L dims W).realize a y)‖ ≤
      (∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) * ‖WithLp.toLp 2 (x - y)‖ := by
  induction L with
  | zero =>
    rw [ANNChain.realize_ofLinearWeights_zero, ANNChain.realize_ofLinearWeights_zero,
      Fin.prod_univ_one]
    have hsub : (W 0).mulVec x - (W 0).mulVec y = (W 0).mulVec (x - y) :=
      (Matrix.mulVec_sub (W 0) x y).symm
    rw [hsub]
    exact norm_toLp_mulVec_le_spectralNorm (W 0) (x - y)
  | succ L ih =>
    rw [ANNChain.realize_ofLinearWeights_succ, ANNChain.realize_ofLinearWeights_succ]
    have htail := ih (dims := fun i ↦ dims i.succ) (fun l ↦ W l.succ)
      (multidimAct a ((W 0).mulVec x)) (multidimAct a ((W 0).mulVec y))
    have hprod_nonneg : 0 ≤ ∏ l : Fin (L + 1), Matrix.spectralNorm (W l.succ) :=
      Finset.prod_nonneg fun _ _ ↦ Matrix.spectralNorm_nonneg _
    have hsub : (W 0).mulVec x - (W 0).mulVec y = (W 0).mulVec (x - y) :=
      (Matrix.mulVec_sub (W 0) x y).symm
    have hact :
        ‖WithLp.toLp 2 (multidimAct a ((W 0).mulVec x) - multidimAct a ((W 0).mulVec y))‖ ≤
          Matrix.spectralNorm (W 0) * ‖WithLp.toLp 2 (x - y)‖ := by
      rw [WithLp.toLp_sub]
      refine (norm_toLp_multidimAct_sub_le ha _ _).trans ?_
      rw [← WithLp.toLp_sub, hsub]
      exact norm_toLp_mulVec_le_spectralNorm (W 0) (x - y)
    refine htail.trans ((mul_le_mul_of_nonneg_left hact hprod_nonneg).trans_eq ?_)
    rw [Fin.prod_univ_succ (f := fun l : Fin (L + 2) ↦ Matrix.spectralNorm (W l))]
    ring

/-- Forward Euclidean norm bound for a zero-bias `(L + 1)`-layer network with a `1`-Lipschitz
activation satisfying `a 0 = 0`. -/
theorem norm_realize_ofLinearWeights_le {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {a : ℝ → ℝ} (ha : LipschitzWith 1 a) (ha0 : a 0 = 0) (x : Fin (dims 0) → ℝ) :
    ‖WithLp.toLp 2 ((ANNChain.ofLinearWeights L dims W).realize a x)‖ ≤
      (∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) * ‖WithLp.toLp 2 x‖ := by
  have h := norm_realize_ofLinearWeights_sub_le W ha x 0
  rw [ANNChain.realize_ofLinearWeights_zero_vec W ha0, sub_zero, sub_zero] at h
  exact h

/-- Exact inductive spectral perturbation bound for zero-bias `(L + 1)`-layer networks with a
`1`-Lipschitz activation satisfying `a 0 = 0`: perturbing each layer `W l` by `S l` changes the
output by at most `‖x‖₂ * (∏ l, (‖W l‖₂ + ‖S l‖₂) - ∏ l, ‖W l‖₂)`. -/
theorem norm_realize_ofLinearWeights_add_sub_le {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (W S : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {a : ℝ → ℝ} (ha : LipschitzWith 1 a) (ha0 : a 0 = 0) (x : Fin (dims 0) → ℝ) :
    ‖WithLp.toLp 2 ((ANNChain.ofLinearWeights L dims (fun l ↦ W l + S l)).realize a x -
        (ANNChain.ofLinearWeights L dims W).realize a x)‖ ≤
      ‖WithLp.toLp 2 x‖ *
        ((∏ l : Fin (L + 1), (Matrix.spectralNorm (W l) + Matrix.spectralNorm (S l))) -
          ∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) := by
  induction L with
  | zero =>
    rw [ANNChain.realize_ofLinearWeights_zero, ANNChain.realize_ofLinearWeights_zero,
      Fin.prod_univ_one, Fin.prod_univ_one, add_sub_cancel_left, mul_comm]
    have hadd : (W 0 + S 0).mulVec x - (W 0).mulVec x = (S 0).mulVec x := by
      rw [Matrix.add_mulVec (W 0) (S 0) x, add_sub_cancel_left]
    rw [hadd]
    exact norm_toLp_mulVec_le_spectralNorm (S 0) x
  | succ L ih =>
    rw [ANNChain.realize_ofLinearWeights_succ, ANNChain.realize_ofLinearWeights_succ]
    set dims' : Fin (L + 2) → ℕ := fun i ↦ dims i.succ
    set W' : ∀ l : Fin (L + 1), Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ :=
      fun l ↦ W l.succ
    set S' : ∀ l : Fin (L + 1), Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ :=
      fun l ↦ S l.succ
    set y : Fin (dims' 0) → ℝ := multidimAct a ((W 0).mulVec x)
    set y' : Fin (dims' 0) → ℝ := multidimAct a ((W 0 + S 0).mulVec x)
    set cWS := ANNChain.ofLinearWeights L dims' (fun l ↦ W' l + S' l)
    set cW := ANNChain.ofLinearWeights L dims' W'
    set Pws : ℝ := ∏ l : Fin (L + 1), (Matrix.spectralNorm (W' l) + Matrix.spectralNorm (S' l))
    set Pw : ℝ := ∏ l : Fin (L + 1), Matrix.spectralNorm (W' l)
    have hsplit :
        WithLp.toLp 2 (cWS.realize a y' - cW.realize a y) =
          WithLp.toLp 2 (cWS.realize a y' - cWS.realize a y) +
            WithLp.toLp 2 (cWS.realize a y - cW.realize a y) := by
      rw [← WithLp.toLp_add, sub_add_sub_cancel]
    have hprod_ws_le : (∏ l : Fin (L + 1), Matrix.spectralNorm (W' l + S' l)) ≤ Pws :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Matrix.spectralNorm_nonneg _)
        (fun l _ ↦ Matrix.spectralNorm_add_le (W' l) (S' l))
    have hPws_nonneg : 0 ≤ Pws :=
      Finset.prod_nonneg fun _ _ ↦
        add_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
    have hPw_le_Pws : Pw ≤ Pws :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Matrix.spectralNorm_nonneg _)
        (fun _ _ ↦ le_add_of_nonneg_right (Matrix.spectralNorm_nonneg _))
    have hadd0 : (W 0 + S 0).mulVec x - (W 0).mulVec x = (S 0).mulVec x := by
      rw [Matrix.add_mulVec (W 0) (S 0) x, add_sub_cancel_left]
    have hdy : ‖WithLp.toLp 2 (y' - y)‖ ≤ Matrix.spectralNorm (S 0) * ‖WithLp.toLp 2 x‖ := by
      rw [WithLp.toLp_sub]
      refine (norm_toLp_multidimAct_sub_le ha _ _).trans ?_
      rw [← WithLp.toLp_sub, hadd0]
      exact norm_toLp_mulVec_le_spectralNorm (S 0) x
    have hy : ‖WithLp.toLp 2 y‖ ≤ Matrix.spectralNorm (W 0) * ‖WithLp.toLp 2 x‖ :=
      (norm_toLp_multidimAct_le ha ha0 _).trans (norm_toLp_mulVec_le_spectralNorm (W 0) x)
    have hterm1 :
        ‖WithLp.toLp 2 (cWS.realize a y' - cWS.realize a y)‖ ≤
          Pws * (Matrix.spectralNorm (S 0) * ‖WithLp.toLp 2 x‖) :=
      (norm_realize_ofLinearWeights_sub_le (fun l ↦ W' l + S' l) ha y' y).trans <|
        (mul_le_mul_of_nonneg_right hprod_ws_le (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hdy hPws_nonneg)
    have hterm2 :
        ‖WithLp.toLp 2 (cWS.realize a y - cW.realize a y)‖ ≤
          (Matrix.spectralNorm (W 0) * ‖WithLp.toLp 2 x‖) * (Pws - Pw) :=
      (ih W' S' y).trans (mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hPw_le_Pws))
    refine (by rw [hsplit]; exact norm_add_le _ _ :
      ‖WithLp.toLp 2 (cWS.realize a y' - cW.realize a y)‖ ≤
        ‖WithLp.toLp 2 (cWS.realize a y' - cWS.realize a y)‖ +
          ‖WithLp.toLp 2 (cWS.realize a y - cW.realize a y)‖).trans ?_
    refine (add_le_add hterm1 hterm2).trans_eq ?_
    rw [Fin.prod_univ_succ (f := fun l : Fin (L + 2) ↦
        Matrix.spectralNorm (W l) + Matrix.spectralNorm (S l)),
      Fin.prod_univ_succ (f := fun l : Fin (L + 2) ↦ Matrix.spectralNorm (W l))]
    change Pws * (Matrix.spectralNorm (S 0) * ‖WithLp.toLp 2 x‖) +
        (Matrix.spectralNorm (W 0) * ‖WithLp.toLp 2 x‖) * (Pws - Pw) =
      ‖WithLp.toLp 2 x‖ *
        ((Matrix.spectralNorm (W 0) + Matrix.spectralNorm (S 0)) * Pws -
          Matrix.spectralNorm (W 0) * Pw)
    ring

end ForwardAndInductivePerturbation

/-! ### 4. Neyshabur–Bhojanapalli–Srebro Spectral Perturbation Theorem -/

section SpectralPerturbation

private theorem exp_sub_one_le_exp_one_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp s - 1 ≤ Real.exp 1 * s := by
  rcases eq_or_lt_of_le hs0 with rfl | hspos
  · simp
  · have hcont : ContinuousOn Real.exp (Set.Icc 0 s) := Real.continuous_exp.continuousOn
    have hderiv : ∀ t ∈ Set.Ioo 0 s, HasDerivAt Real.exp (Real.exp t) t :=
      fun t _ ↦ Real.hasDerivAt_exp t
    obtain ⟨c, ⟨_, hcs⟩, hc⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hspos hcont hderiv
    rw [Real.exp_zero, sub_zero] at hc
    have hslope : Real.exp s - 1 = Real.exp c * s := ((eq_div_iff hspos.ne').mp hc).symm
    rw [hslope]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hcs.le.trans hs1)) hspos.le

/-- Elementary exponential product bound: if `u i ≥ 0` for all `i` and `∑ i, u i ≤ 1`, then
`(∏ i, (1 + u i)) - 1 ≤ exp 1 * ∑ i, u i`. -/
theorem prod_one_add_sub_one_le_exp_one_mul_sum {ι : Type*} [Fintype ι] {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hsum : ∑ i, u i ≤ 1) :
    (∏ i, (1 + u i)) - 1 ≤ Real.exp 1 * ∑ i, u i := by
  have hprod : ∏ i, (1 + u i) ≤ Real.exp (∑ i, u i) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ ↦ by linarith [hu i]) fun i _ ↦ ?_
    simpa [add_comm] using Real.add_one_le_exp (u i)
  have hsum_nonneg : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ ↦ hu i
  exact (sub_le_sub_right hprod 1).trans (exp_sub_one_le_exp_one_mul hsum_nonneg hsum)

/-- Neyshabur–Bhojanapalli–Srebro spectral perturbation bound: for a zero-bias `(L + 1)`-layer
network with a `1`-Lipschitz activation satisfying `a 0 = 0`, strictly positive layer spectral
norms `‖W l‖₂ > 0`, and total relative perturbation `∑ l, ‖S l‖₂ / ‖W l‖₂ ≤ 1`, the Euclidean
output change is bounded by `exp 1 * ‖x‖₂ * (∏ l, ‖W l‖₂) * ∑ l, ‖S l‖₂ / ‖W l‖₂`. -/
theorem spectral_perturbation_le {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (W S : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {a : ℝ → ℝ} (ha : LipschitzWith 1 a) (ha0 : a 0 = 0)
    (hW : ∀ l : Fin (L + 1), 0 < Matrix.spectralNorm (W l))
    (hS : ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) ≤ 1)
    (x : Fin (dims 0) → ℝ) :
    ‖WithLp.toLp 2 ((ANNChain.ofLinearWeights L dims (fun l ↦ W l + S l)).realize a x -
        (ANNChain.ofLinearWeights L dims W).realize a x)‖ ≤
      Real.exp 1 * ‖WithLp.toLp 2 x‖ *
        (∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) *
        ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) := by
  let u : Fin (L + 1) → ℝ := fun l ↦ Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l)
  have hu : ∀ l, 0 ≤ u l := fun l ↦ div_nonneg (Matrix.spectralNorm_nonneg _) (hW l).le
  have hprod_eq :
      ∏ l : Fin (L + 1), (Matrix.spectralNorm (W l) + Matrix.spectralNorm (S l)) =
        (∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) * ∏ l : Fin (L + 1), (1 + u l) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hne : Matrix.spectralNorm (W l) ≠ 0 := (hW l).ne'
    simp only [u]; field_simp [hne]
  have hprod_pos : 0 ≤ ∏ l : Fin (L + 1), Matrix.spectralNorm (W l) :=
    Finset.prod_nonneg fun l _ ↦ (hW l).le
  have hexp : (∏ l : Fin (L + 1), (1 + u l)) - 1 ≤ Real.exp 1 * ∑ l : Fin (L + 1), u l :=
    prod_one_add_sub_one_le_exp_one_mul_sum hu hS
  refine (norm_realize_ofLinearWeights_add_sub_le W S ha ha0 x).trans ?_
  rw [hprod_eq, ← mul_sub_one]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hexp hprod_pos) (norm_nonneg _)).trans_eq ?_
  simp only [u]; ring

/-- Layerwise form of the Neyshabur–Bhojanapalli–Srebro spectral perturbation bound under the
sufficient condition `‖S l‖₂ ≤ ‖W l‖₂ / (L + 1)` for every layer `l`. -/
theorem spectral_perturbation_le_of_layerwise {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (W S : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {a : ℝ → ℝ} (ha : LipschitzWith 1 a) (ha0 : a 0 = 0)
    (hW : ∀ l : Fin (L + 1), 0 < Matrix.spectralNorm (W l))
    (hS : ∀ l : Fin (L + 1),
      Matrix.spectralNorm (S l) ≤ Matrix.spectralNorm (W l) / (L + 1 : ℝ))
    (x : Fin (dims 0) → ℝ) :
    ‖WithLp.toLp 2 ((ANNChain.ofLinearWeights L dims (fun l ↦ W l + S l)).realize a x -
        (ANNChain.ofLinearWeights L dims W).realize a x)‖ ≤
      Real.exp 1 * ‖WithLp.toLp 2 x‖ *
        (∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) *
        ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) := by
  have hLpos : (0 : ℝ) < (L + 1 : ℝ) := by positivity
  have hsum :
      ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) ≤ 1 := by
    have hterm :
        ∀ l : Fin (L + 1),
          Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) ≤ (L + 1 : ℝ)⁻¹ := fun l ↦ by
      rw [div_le_iff₀ (hW l)]
      simpa [div_eq_mul_inv, mul_comm] using hS l
    refine (Finset.sum_le_sum fun l _ ↦ hterm l).trans_eq ?_
    simp [mul_inv_cancel₀ hLpos.ne']
  exact spectral_perturbation_le W S ha ha0 hW hsum x

end SpectralPerturbation

/-! ### 5. Positive `1`-Homogeneity and Layer Balancing -/

section PositiveHomogeneityAndBalancing

/-- A scalar activation `a : ℝ → ℝ` is positively `1`-homogeneous if `a (c * u) = c * a u`
for every `c ≥ 0` and `u : ℝ`. -/
def IsPosHomogeneous (a : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ u : ℝ, a (c * u) = c * a u

/-- Definitional characterization of `NeuralNetwork.IsPosHomogeneous`. -/
theorem isPosHomogeneous_def (a : ℝ → ℝ) :
    IsPosHomogeneous a ↔ ∀ c : ℝ, 0 ≤ c → ∀ u : ℝ, a (c * u) = c * a u := Iff.rfl

/-- Characterization of `NeuralNetwork.IsPosHomogeneous`. -/
theorem isPosHomogeneous_iff (a : ℝ → ℝ) :
    IsPosHomogeneous a ↔ ∀ c : ℝ, 0 ≤ c → ∀ u : ℝ, a (c * u) = c * a u := Iff.rfl

/-- Applying positive `1`-homogeneity to a nonnegative scalar multiple. -/
theorem IsPosHomogeneous.apply {a : ℝ → ℝ} (ha : IsPosHomogeneous a) {c : ℝ} (hc : 0 ≤ c)
    (u : ℝ) : a (c * u) = c * a u :=
  ha c hc u

/-- Every positively `1`-homogeneous activation vanishes at `0`. -/
theorem IsPosHomogeneous.map_zero {a : ℝ → ℝ} (ha : IsPosHomogeneous a) : a 0 = 0 := by
  simpa using ha 0 le_rfl 0

/-- Coordinatewise activation commutes with nonnegative scalar multiplication for positively
`1`-homogeneous activations. -/
theorem IsPosHomogeneous.multidimAct_smul {a : ℝ → ℝ} (ha : IsPosHomogeneous a) {n : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    multidimAct a (c • x) = c • multidimAct a x := by
  funext i; simpa [multidimAct_apply, Pi.smul_apply, smul_eq_mul] using ha c hc (x i)

/-- The identity activation `id : ℝ → ℝ` is positively `1`-homogeneous. -/
theorem isPosHomogeneous_id : IsPosHomogeneous id := fun _ _ _ ↦ rfl

/-- The ReLU activation `NeuralNetwork.relu` is positively `1`-homogeneous. -/
theorem isPosHomogeneous_relu : IsPosHomogeneous relu := fun _ hc u ↦ relu_mul_of_nonneg hc u

/-- The ReLU activation `NeuralNetwork.relu` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_relu : LipschitzWith 1 relu := lipschitzWith_relu

/-- Input scaling equivariance of a zero-bias network with positively `1`-homogeneous
activation. -/
theorem realize_ofLinearWeights_smul_input {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {a : ℝ → ℝ} (ha : IsPosHomogeneous a) {c : ℝ} (hc : 0 ≤ c) (x : Fin (dims 0) → ℝ) :
    (ANNChain.ofLinearWeights L dims W).realize a (c • x) =
      c • (ANNChain.ofLinearWeights L dims W).realize a x := by
  induction L with
  | zero =>
    rw [ANNChain.realize_ofLinearWeights_zero, ANNChain.realize_ofLinearWeights_zero]
    exact Matrix.mulVec_smul (W 0) c x
  | succ L ih =>
    rw [ANNChain.realize_ofLinearWeights_succ, ANNChain.realize_ofLinearWeights_succ]
    have hmul : (W 0).mulVec (c • x) = c • (W 0).mulVec x := Matrix.mulVec_smul (W 0) c x
    rw [hmul, ha.multidimAct_smul hc]
    exact ih (dims := fun i ↦ dims i.succ) (fun l ↦ W l.succ) (multidimAct a ((W 0).mulVec x))

/-- Layerwise nonnegative scalar rescaling of a zero-bias network with positively
`1`-homogeneous activation multiplies its output by the product of the scale factors. -/
theorem realize_ofLinearWeights_smul_eq {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {a : ℝ → ℝ} (ha : IsPosHomogeneous a) {α : Fin (L + 1) → ℝ} (hα : ∀ l, 0 ≤ α l)
    (x : Fin (dims 0) → ℝ) :
    (ANNChain.ofLinearWeights L dims (fun l ↦ α l • W l)).realize a x =
      (∏ l : Fin (L + 1), α l) • (ANNChain.ofLinearWeights L dims W).realize a x := by
  induction L with
  | zero =>
    rw [ANNChain.realize_ofLinearWeights_zero, ANNChain.realize_ofLinearWeights_zero,
      Fin.prod_univ_one]
    exact Matrix.smul_mulVec (α 0) (W 0) x
  | succ L ih =>
    rw [ANNChain.realize_ofLinearWeights_succ, ANNChain.realize_ofLinearWeights_succ]
    have hmul : (α 0 • W 0).mulVec x = α 0 • (W 0).mulVec x := Matrix.smul_mulVec (α 0) (W 0) x
    rw [hmul, ha.multidimAct_smul (hα 0)]
    have htail := ih (dims := fun i ↦ dims i.succ) (fun l ↦ W l.succ) (fun l ↦ hα l.succ)
      (α 0 • multidimAct a ((W 0).mulVec x))
    have hscale := realize_ofLinearWeights_smul_input (dims := fun i ↦ dims i.succ)
      (fun l ↦ W l.succ) ha (hα 0) (multidimAct a ((W 0).mulVec x))
    rw [htail, hscale, smul_smul, mul_comm, Fin.prod_univ_succ (f := α)]

/-- Unit-product nonnegative layer rescaling leaves the realization of a positively
`1`-homogeneous zero-bias network unchanged. -/
theorem realize_ofLinearWeights_smul_eq_of_prod_eq_one {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {a : ℝ → ℝ} (ha : IsPosHomogeneous a) {α : Fin (L + 1) → ℝ} (hα : ∀ l, 0 ≤ α l)
    (hprod : ∏ l : Fin (L + 1), α l = 1) (x : Fin (dims 0) → ℝ) :
    (ANNChain.ofLinearWeights L dims (fun l ↦ α l • W l)).realize a x =
      (ANNChain.ofLinearWeights L dims W).realize a x := by
  rw [realize_ofLinearWeights_smul_eq W ha hα x, hprod, one_smul]

/-- Balanced rescaling of a weight family `W` to common layer spectral norm
`β = (∏ l, ‖W l‖₂) ^ (1 / (L + 1))`. -/
noncomputable def balancedWeights (L : ℕ) (dims : Fin (L + 2) → ℕ)
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ :=
  fun l ↦
    (((∏ k : Fin (L + 1), Matrix.spectralNorm (W k)) ^ ((L + 1 : ℝ)⁻¹)) /
      Matrix.spectralNorm (W l)) • W l

/-- Definitional expansion of `NeuralNetwork.balancedWeights`. -/
theorem balancedWeights_def (L : ℕ) (dims : Fin (L + 2) → ℕ)
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    balancedWeights L dims W =
      fun l ↦
        (((∏ k : Fin (L + 1), Matrix.spectralNorm (W k)) ^ ((L + 1 : ℝ)⁻¹)) /
          Matrix.spectralNorm (W l)) • W l := by rfl

/-- Layerwise evaluation formula for `NeuralNetwork.balancedWeights`. -/
@[simp]
theorem balancedWeights_apply (L : ℕ) (dims : Fin (L + 2) → ℕ)
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (l : Fin (L + 1)) :
    balancedWeights L dims W l =
      (((∏ k : Fin (L + 1), Matrix.spectralNorm (W k)) ^ ((L + 1 : ℝ)⁻¹)) /
        Matrix.spectralNorm (W l)) • W l := by rfl

open scoped Matrix.Norms.Frobenius in
/-- Positive `1`-homogeneity layer balancing: every zero-bias network with strictly positive
layer spectral norms and positively `1`-homogeneous activation admits an equivalent weight
family `W'` with equal spectral norms `β = (∏ l, ‖W l‖₂) ^ (1 / (L + 1))`, preserved spectral
norm product, and preserved layerwise Frobenius-to-spectral-norm ratios. -/
theorem exists_balanced_ofLinearWeights {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (W : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {a : ℝ → ℝ} (ha : IsPosHomogeneous a)
    (hW : ∀ l : Fin (L + 1), 0 < Matrix.spectralNorm (W l)) :
    ∃ W' : ∀ l : Fin (L + 1), Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ,
      let β : ℝ := (∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) ^ ((L + 1 : ℝ)⁻¹)
      (ANNChain.ofLinearWeights L dims W').realize a =
        (ANNChain.ofLinearWeights L dims W).realize a ∧
      (∀ l : Fin (L + 1), Matrix.spectralNorm (W' l) = β) ∧
      (∏ l : Fin (L + 1), Matrix.spectralNorm (W' l) =
        ∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) ∧
      (∀ l : Fin (L + 1),
        ‖W' l‖ ^ 2 / Matrix.spectralNorm (W' l) ^ 2 =
          ‖W l‖ ^ 2 / Matrix.spectralNorm (W l) ^ 2) := by
  let P : ℝ := ∏ l : Fin (L + 1), Matrix.spectralNorm (W l)
  let β : ℝ := P ^ ((L + 1 : ℝ)⁻¹)
  let α : Fin (L + 1) → ℝ := fun l ↦ β / Matrix.spectralNorm (W l)
  have hP : 0 < P := Finset.prod_pos fun l _ ↦ hW l
  have hβ : 0 < β := Real.rpow_pos_of_pos hP _
  have hLne : (L + 1 : ℝ) ≠ 0 := by positivity
  have hβ_pow : β ^ (L + 1) = P := by
    rw [← Real.rpow_natCast β (L + 1)]
    dsimp only [β]
    rw [← Real.rpow_mul hP.le]
    push_cast
    rw [inv_mul_cancel₀ hLne, Real.rpow_one]
  have hα_pos : ∀ l : Fin (L + 1), 0 < α l := fun l ↦ div_pos hβ (hW l)
  have hα_prod : ∏ l : Fin (L + 1), α l = 1 := by
    dsimp only [α]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hβ_pow, div_self hP.ne']
  have hspec : ∀ l : Fin (L + 1), Matrix.spectralNorm (balancedWeights L dims W l) = β := by
    intro l
    rw [balancedWeights_apply]
    change Matrix.spectralNorm (α l • W l) = β
    rw [Matrix.spectralNorm_smul, abs_of_pos (hα_pos l)]
    exact div_mul_cancel₀ β (hW l).ne'
  refine ⟨balancedWeights L dims W, ?_, hspec, ?_, ?_⟩
  · funext x
    exact realize_ofLinearWeights_smul_eq_of_prod_eq_one W ha (fun l ↦ (hα_pos l).le) hα_prod x
  · simp_rw [hspec]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hβ_pow]
  · intro l
    rw [balancedWeights_apply]
    change ‖α l • W l‖ ^ 2 / Matrix.spectralNorm (α l • W l) ^ 2 =
      ‖W l‖ ^ 2 / Matrix.spectralNorm (W l) ^ 2
    rw [norm_smul, Matrix.spectralNorm_smul, Real.norm_eq_abs, mul_pow, mul_pow]
    exact mul_div_mul_left (‖W l‖ ^ 2) (Matrix.spectralNorm (W l) ^ 2)
      (pow_ne_zero 2 (abs_ne_zero.mpr (hα_pos l).ne'))

end PositiveHomogeneityAndBalancing

/-! ### 6. Four-Layer Sharpness Counterexample -/

section SharpnessCounterexample

private theorem spectralNorm_one_fin_one :
    Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  have hle : Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1 := by
    rw [Matrix.spectralNorm_le_iff zero_le_one]
    intro x
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x = x := by
      ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
    rw [h1, one_mul]
  have hge : 1 ≤ Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have he : ‖e‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin e = e := by
      ext i; exact congrFun (Matrix.one_mulVec e.ofLp) i
    have hbound := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) e
    rwa [h1, he, mul_one] at hbound
  exact le_antisymm hle hge

private theorem norm_toLp_fin_one (c : ℝ) : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ = |c| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private theorem two_mulVec_fin_one (c : ℝ) :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1).mulVec (fun _ : Fin 1 ↦ c) = fun _ : Fin 1 ↦ 2 * c := by
  funext i; rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]; ring

/-- Sharpness counterexample on four scalar (`Fin 1 × Fin 1`) layers: relaxing the depth-scaled
perturbation hypothesis `∑ l, ‖S l‖₂ / ‖W l‖₂ ≤ 1` (or `‖S l‖₂ ≤ ‖W l‖₂ / (L + 1)`) to the
unscaled condition `∀ l, ‖S l‖₂ ≤ ‖W l‖₂` falsifies the Neyshabur–Bhojanapalli–Srebro bound.
With `a = id`, `W l = S l = 1`, and `x = 1`, the perturbation norm is `15` whereas
`exp 1 * ‖x‖₂ * (∏ l, ‖W l‖₂) * ∑ l, ‖S l‖₂ / ‖W l‖₂ = 4 * exp 1 < 15`. -/
theorem not_spectral_perturbation_of_le_one_four_layers :
    ∃ (dims : Fin 5 → ℕ)
      (W S : ∀ l : Fin 4, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
      (a : ℝ → ℝ) (x : Fin (dims 0) → ℝ),
      LipschitzWith 1 a ∧ a 0 = 0 ∧
      (∀ l : Fin 4, 0 < Matrix.spectralNorm (W l)) ∧
      (∀ l : Fin 4, Matrix.spectralNorm (S l) ≤ Matrix.spectralNorm (W l)) ∧
      Real.exp 1 * ‖WithLp.toLp 2 x‖ *
          (∏ l : Fin 4, Matrix.spectralNorm (W l)) *
          (∑ l : Fin 4, Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l)) <
        ‖WithLp.toLp 2 ((ANNChain.ofLinearWeights 3 dims (fun l ↦ W l + S l)).realize a x -
          (ANNChain.ofLinearWeights 3 dims W).realize a x)‖ := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, id, fun _ ↦ 1, LipschitzWith.id, rfl,
    fun _ ↦ by rw [spectralNorm_one_fin_one]; exact zero_lt_one, fun _ ↦ le_rfl, ?_⟩
  have hW : (ANNChain.ofLinearWeights 3 (fun _ ↦ 1)
      (fun _ : Fin 4 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))).realize id (fun _ ↦ 1) =
      fun _ ↦ 1 := by
    simp only [ANNChain.realize_ofLinearWeights_succ, ANNChain.realize_ofLinearWeights_zero,
      multidimAct_id, Matrix.one_mulVec]
  have hWS : (ANNChain.ofLinearWeights 3 (fun _ ↦ 1)
      (fun _ : Fin 4 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)).realize id (fun _ ↦ 1) =
      fun _ ↦ 16 := by
    simp only [ANNChain.realize_ofLinearWeights_succ, ANNChain.realize_ofLinearWeights_zero,
      multidimAct_id, two_mulVec_fin_one]
    funext _; norm_num
  have hdiff :
      ‖WithLp.toLp 2
          ((ANNChain.ofLinearWeights 3 (fun _ ↦ 1)
              (fun _ : Fin 4 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)).realize id (fun _ ↦ 1) -
            (ANNChain.ofLinearWeights 3 (fun _ ↦ 1)
              (fun _ : Fin 4 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))).realize id (fun _ ↦ 1))‖ = 15 := by
    rw [hWS, hW]
    have hsub : (fun _ : Fin 1 ↦ (16 : ℝ)) - (fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ ↦ 15 := by
      funext _; norm_num
    rw [hsub, norm_toLp_fin_one]; norm_num
  have hlhs :
      Real.exp 1 * ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ *
          (∏ _l : Fin 4, Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          (∑ _l : Fin 4,
            Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) /
              Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 4 * Real.exp 1 := by
    rw [norm_toLp_fin_one, spectralNorm_one_fin_one]; norm_num; ring
  rw [hdiff, hlhs]
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  linarith

end SharpnessCounterexample

end NeuralNetwork
