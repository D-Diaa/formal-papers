module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Residual and Feedforward Deep Neural Networks on Euclidean Space

This module develops basic analytical foundations for residual and feedforward deep neural networks
acting between finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin q)`. All results in this
module are proved under standard Lean axioms.

## Main declarations

* `NeuralNetwork.reluActivation`, `NeuralNetwork.tanhActivation`: the scalar ReLU and hyperbolic
  tangent activation functions, together with $1$-Lipschitz regularity, continuity, derivative,
  strict unit-interval bound for $\tanh$, and real-analytic ($C^\omega$) smoothness of $\tanh$.
* `NeuralNetwork.applyActivation`, `NeuralNetwork.affineLayer`: coordinatewise activation and
  Euclidean affine layers $x \mapsto W x + b$, with Lipschitz, continuity, and $C^n$ regularity.
* `NeuralNetwork.ResidualDNN`, `NeuralNetwork.FeedforwardDNN`: parameter bundles, hidden-layer
  recursions (`NeuralNetwork.residualHiddenState`, `NeuralNetwork.feedforwardHiddenState`),
  evaluation maps, forgetful projection `NeuralNetwork.ResidualDNN.toFeedforward`, and
  variable-width feedforward evaluation `NeuralNetwork.evalVariableFeedforward`.
* Structural comparison and regularity: single-hidden-layer coincidence
  (`NeuralNetwork.ResidualDNN.eval_eq_feedforward_of_zero`), skip-connection separation at depth
  $m = 1$ (`NeuralNetwork.exists_residual_ne_feedforward_succ` and its ReLU and $\tanh$
  specializations), global Lipschitz continuity, continuity, and $C^n$ / $C^\omega$ smoothness of
  both architectures.
-/

public section

namespace NeuralNetwork

open scoped ContDiff

noncomputable section

/-! ### Scalar activation functions -/

/-- The Rectified Linear Unit (ReLU) scalar activation function $\sigma(x) = \max\{x, 0\}$. -/
def reluActivation (x : ℝ) : ℝ := max x 0

/-- Definitional formula for `reluActivation`. -/
theorem reluActivation_def (x : ℝ) : reluActivation x = max x 0 := by rfl

/-- Evaluation rule for `reluActivation`. -/
@[simp, grind =]
theorem reluActivation_apply (x : ℝ) : reluActivation x = max x 0 := by rfl

/-- The ReLU activation takes nonnegative values everywhere on $\mathbb{R}$. -/
theorem reluActivation_nonneg (x : ℝ) : 0 ≤ reluActivation x := le_max_right x 0

/-- The ReLU activation acts as the identity on nonnegative inputs. -/
theorem reluActivation_of_nonneg {x : ℝ} (hx : 0 ≤ x) : reluActivation x = x := max_eq_left hx

/-- The ReLU activation vanishes on nonpositive inputs. -/
theorem reluActivation_of_nonpos {x : ℝ} (hx : x ≤ 0) : reluActivation x = 0 := max_eq_right hx

/-- The ReLU activation is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_reluActivation : LipschitzWith 1 reluActivation := by
  unfold reluActivation
  simpa only [max_eq_left (zero_le_one' NNReal), id_eq] using
    LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))

/-- The ReLU activation is continuous on $\mathbb{R}$. -/
theorem continuous_reluActivation : Continuous reluActivation :=
  lipschitzWith_one_reluActivation.continuous

/-- The hyperbolic tangent scalar activation function $\sigma(x) = \tanh(x)$. -/
def tanhActivation (x : ℝ) : ℝ := Real.tanh x

/-- Definitional formula for `tanhActivation`. -/
theorem tanhActivation_def (x : ℝ) : tanhActivation x = Real.tanh x := by rfl

/-- Evaluation rule for `tanhActivation`. -/
@[simp, grind =]
theorem tanhActivation_apply (x : ℝ) : tanhActivation x = Real.tanh x := by rfl

/-- The hyperbolic tangent activation vanishes at the origin. -/
theorem tanhActivation_zero : tanhActivation 0 = 0 := by simp

/-- The hyperbolic tangent activation is real-analytic (hence $C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_tanhActivation : ContDiff ℝ ⊤ tanhActivation := by
  have h_eq : tanhActivation = fun x ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  exact h_eq ▸ Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- For every real input $x$, $|\tanh(x)| < 1$ because $\cosh(x)^2 - \sinh(x)^2 = 1$. -/
theorem abs_tanhActivation_lt_one (x : ℝ) : |tanhActivation x| < 1 := by
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  have hsq : |Real.sinh x| ^ 2 < Real.cosh x ^ 2 := by
    rw [sq_abs]
    linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [tanhActivation, Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh]
  exact (div_lt_one hcosh).2 (by nlinarith [abs_nonneg (Real.sinh x)])

/-- The derivative of $\tanh$ at $x$ is $\cosh(x)^{-2}$. -/
theorem hasDerivAt_tanhActivation (x : ℝ) :
    HasDerivAt tanhActivation ((Real.cosh x ^ 2)⁻¹) x := by
  have h_eq : tanhActivation = fun y ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [h_eq]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']
  linarith

/-- The hyperbolic tangent activation is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_tanhActivation : LipschitzWith 1 tanhActivation := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_tanhActivation x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hasDerivAt_tanhActivation x).deriv,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity))]
  exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh x])

/-- The hyperbolic tangent activation is continuous on $\mathbb{R}$. -/
theorem continuous_tanhActivation : Continuous tanhActivation :=
  contDiff_tanhActivation.continuous

/-! ### Coordinatewise activations and Euclidean affine layers -/

/-- Coordinatewise application of a scalar activation $\sigma : \mathbb{R} \to \mathbb{R}$ on the
Euclidean space $\mathbb{R}^q$ endowed with the $L^2$ norm. -/
def applyActivation {q : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i ↦ σ (v i)

/-- Definitional formula for coordinatewise activation `applyActivation`. -/
theorem applyActivation_def {q : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin q)) :
    applyActivation σ v = WithLp.toLp 2 fun i ↦ σ (v i) := by rfl

/-- Coordinatewise evaluation rule for `applyActivation`. -/
@[simp, grind =]
theorem applyActivation_apply {q : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    applyActivation σ v i = σ (v i) := by rfl

/-- Coordinatewise application of a $K$-Lipschitz scalar activation is $K$-Lipschitz with respect
to the Euclidean $L^2$ norm. -/
theorem lipschitzWith_applyActivation {q : ℕ} {σ : ℝ → ℝ} {K : NNReal} (hσ : LipschitzWith K σ) :
    LipschitzWith K (applyActivation (q := q) σ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [EuclideanSpace.dist_sq_eq, mul_pow, EuclideanSpace.dist_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [mul_pow] using (sq_le_sq₀ dist_nonneg (by positivity)).2 (hσ.dist_le_mul (u i) (v i))

/-- Coordinatewise application of a continuous scalar activation is continuous on Euclidean
space. -/
theorem continuous_applyActivation {q : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (applyActivation (q := q) σ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hσ.comp (PiLp.continuous_apply 2 _ i))

/-- Coordinatewise application of a $C^n$ scalar activation is $C^n$ on Euclidean space. -/
theorem contDiff_applyActivation {q : ℕ} {σ : ℝ → ℝ} {n : WithTop ℕ∞} (hσ : ContDiff ℝ n σ) :
    ContDiff ℝ n (applyActivation (q := q) σ) :=
  (contDiff_piLp 2).2 fun _ ↦ hσ.comp (contDiff_piLp_apply 2)

/-- An affine layer $x \mapsto W x + b$ between Euclidean spaces $\mathbb{R}^a$ and
$\mathbb{R}^b$. -/
def affineLayer {a b : ℕ} (W : Matrix (Fin b) (Fin a) ℝ) (bias : EuclideanSpace ℝ (Fin b))
    (x : EuclideanSpace ℝ (Fin a)) : EuclideanSpace ℝ (Fin b) :=
  Matrix.toEuclideanLin W x + bias

/-- Definitional formula for `affineLayer`. -/
theorem affineLayer_def {a b : ℕ} (W : Matrix (Fin b) (Fin a) ℝ)
    (bias : EuclideanSpace ℝ (Fin b)) (x : EuclideanSpace ℝ (Fin a)) :
    affineLayer W bias x = Matrix.toEuclideanLin W x + bias := by rfl

/-- Evaluation rule for `affineLayer`. -/
@[simp, grind =]
theorem affineLayer_apply {a b : ℕ} (W : Matrix (Fin b) (Fin a) ℝ)
    (bias : EuclideanSpace ℝ (Fin b)) (x : EuclideanSpace ℝ (Fin a)) :
    affineLayer W bias x = Matrix.toEuclideanLin W x + bias := by rfl

/-- Every affine layer on Euclidean space is globally Lipschitz with Lipschitz constant equal to
the operator norm of the underlying linear map. -/
theorem lipschitzWith_affineLayer {a b : ℕ} (W : Matrix (Fin b) (Fin a) ℝ)
    (bias : EuclideanSpace ℝ (Fin b)) :
    LipschitzWith ‖(Matrix.toEuclideanLin W).toContinuousLinearMap‖₊ (affineLayer W bias) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  let L := (Matrix.toEuclideanLin W).toContinuousLinearMap
  have hdist : dist (affineLayer W bias x) (affineLayer W bias y) = ‖L (x - y)‖ := by
    simp [affineLayer, L, dist_eq_norm, map_sub]
  rw [hdist, dist_eq_norm]
  exact L.le_opNorm (x - y)

/-- Every affine layer between finite-dimensional Euclidean spaces is $C^n$ for every $n$ (in
particular smooth and real-analytic). -/
theorem contDiff_affineLayer {a b : ℕ} {n : WithTop ℕ∞} (W : Matrix (Fin b) (Fin a) ℝ)
    (bias : EuclideanSpace ℝ (Fin b)) : ContDiff ℝ n (affineLayer W bias) :=
  (Matrix.toEuclideanLin W).toContinuousLinearMap.contDiff.add contDiff_const

/-! ### Residual and plain feedforward deep neural networks -/

/-- Parameter structure for an $\ell = m + 2$ layer residual deep neural network mapping
$\mathbb{R}^p \to \mathbb{R}^r$ with hidden width $w$ across $m + 1$ hidden layers. -/
@[ext]
structure ResidualDNN (p w r m : ℕ) where
  /-- Input weight matrix $W_1 \in \mathbb{R}^{w \times p}$. -/
  WIn : Matrix (Fin w) (Fin p) ℝ
  /-- Input bias vector $b_1 \in \mathbb{R}^w$. -/
  bIn : EuclideanSpace ℝ (Fin w)
  /-- Hidden residual weight matrices $W_{k+2} \in \mathbb{R}^{w \times w}$. -/
  WHid : Fin m → Matrix (Fin w) (Fin w) ℝ
  /-- Hidden residual bias vectors $b_{k+2} \in \mathbb{R}^w$. -/
  bHid : Fin m → EuclideanSpace ℝ (Fin w)
  /-- Output weight matrix $W_\ell \in \mathbb{R}^{r \times w}$. -/
  WOut : Matrix (Fin r) (Fin w) ℝ
  /-- Output bias vector $b_\ell \in \mathbb{R}^r$. -/
  bOut : EuclideanSpace ℝ (Fin r)

/-- Auxiliary recursion computing the hidden activation of a residual network after `k` blocks. -/
def residualHiddenStateAux {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m) :
    ∀ (k : ℕ), k ≤ m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin w)
  | 0, _, x => applyActivation σ (affineLayer net.WIn net.bIn x)
  | j + 1, hj, x =>
      let prev := residualHiddenStateAux σ net j (Nat.le_of_succ_le hj) x
      prev + applyActivation σ (affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩) prev)

/-- Hidden-layer state $h_{k+1} \in \mathbb{R}^w$ of a `ResidualDNN` at hidden index `k`. -/
def residualHiddenState {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m) (k : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin w) :=
  residualHiddenStateAux σ net k.1 (Nat.le_of_lt_succ k.2) x

/-- Initial hidden state $h_1(x) = \sigma(W_1 x + b_1)$ of a `ResidualDNN`. -/
@[simp]
theorem residualHiddenState_zero {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) :
    residualHiddenState σ net 0 x = applyActivation σ (affineLayer net.WIn net.bIn x) := by rfl

/-- Recursive residual update $h_{k+2}(x) = h_{k+1}(x) + \sigma(W_{k+2} h_{k+1}(x) + b_{k+2})$. -/
@[simp]
theorem residualHiddenState_succ {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin p)) :
    residualHiddenState σ net k.succ x =
      residualHiddenState σ net k.castSucc x +
        applyActivation σ
          (affineLayer (net.WHid k) (net.bHid k) (residualHiddenState σ net k.castSucc x)) := by rfl

/-- Evaluation map $f(x) = W_\ell h_{\ell - 1}(x) + b_\ell$ of a `ResidualDNN`. -/
def ResidualDNN.eval {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin r) :=
  affineLayer net.WOut net.bOut (residualHiddenState σ net (Fin.last m) x)

/-- Definitional formula for `ResidualDNN.eval`. -/
theorem ResidualDNN.eval_def {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) :
    net.eval σ x = affineLayer net.WOut net.bOut (residualHiddenState σ net (Fin.last m) x) := by
      rfl

/-- Parameter structure for an $\ell = m + 2$ layer plain feedforward deep neural network mapping
$\mathbb{R}^p \to \mathbb{R}^r$ with hidden width $w$ across $m + 1$ hidden layers. -/
@[ext]
structure FeedforwardDNN (p w r m : ℕ) where
  /-- Input weight matrix $W_1 \in \mathbb{R}^{w \times p}$. -/
  WIn : Matrix (Fin w) (Fin p) ℝ
  /-- Input bias vector $b_1 \in \mathbb{R}^w$. -/
  bIn : EuclideanSpace ℝ (Fin w)
  /-- Hidden weight matrices $W_{k+2} \in \mathbb{R}^{w \times w}$. -/
  WHid : Fin m → Matrix (Fin w) (Fin w) ℝ
  /-- Hidden bias vectors $b_{k+2} \in \mathbb{R}^w$. -/
  bHid : Fin m → EuclideanSpace ℝ (Fin w)
  /-- Output weight matrix $W_\ell \in \mathbb{R}^{r \times w}$. -/
  WOut : Matrix (Fin r) (Fin w) ℝ
  /-- Output bias vector $b_\ell \in \mathbb{R}^r$. -/
  bOut : EuclideanSpace ℝ (Fin r)

/-- Auxiliary recursion computing the hidden activation of a feedforward network after `k` steps. -/
def feedforwardHiddenStateAux {p w r m : ℕ} (σ : ℝ → ℝ) (net : FeedforwardDNN p w r m) :
    ∀ (k : ℕ), k ≤ m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin w)
  | 0, _, x => applyActivation σ (affineLayer net.WIn net.bIn x)
  | j + 1, hj, x =>
      let prev := feedforwardHiddenStateAux σ net j (Nat.le_of_succ_le hj) x
      applyActivation σ (affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩) prev)

/-- Hidden-layer state $h_{k+1} \in \mathbb{R}^w$ of a `FeedforwardDNN` at hidden index `k`. -/
def feedforwardHiddenState {p w r m : ℕ} (σ : ℝ → ℝ) (net : FeedforwardDNN p w r m)
    (k : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin w) :=
  feedforwardHiddenStateAux σ net k.1 (Nat.le_of_lt_succ k.2) x

/-- Initial hidden state $h_1(x) = \sigma(W_1 x + b_1)$ of a `FeedforwardDNN`. -/
@[simp]
theorem feedforwardHiddenState_zero {p w r m : ℕ} (σ : ℝ → ℝ) (net : FeedforwardDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) :
    feedforwardHiddenState σ net 0 x = applyActivation σ (affineLayer net.WIn net.bIn x) := by rfl

/-- Recursive feedforward update $h_{k+2}(x) = \sigma(W_{k+2} h_{k+1}(x) + b_{k+2})$. -/
@[simp]
theorem feedforwardHiddenState_succ {p w r m : ℕ} (σ : ℝ → ℝ)
    (net : FeedforwardDNN p w r m) (k : Fin m) (x : EuclideanSpace ℝ (Fin p)) :
    feedforwardHiddenState σ net k.succ x =
      applyActivation σ
        (affineLayer (net.WHid k) (net.bHid k) (feedforwardHiddenState σ net k.castSucc x)) := by
          rfl

/-- Evaluation map $f(x) = W_\ell h_{\ell - 1}(x) + b_\ell$ of a `FeedforwardDNN`. -/
def FeedforwardDNN.eval {p w r m : ℕ} (σ : ℝ → ℝ) (net : FeedforwardDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin r) :=
  affineLayer net.WOut net.bOut (feedforwardHiddenState σ net (Fin.last m) x)

/-- Definitional formula for `FeedforwardDNN.eval`. -/
theorem FeedforwardDNN.eval_def {p w r m : ℕ} (σ : ℝ → ℝ) (net : FeedforwardDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) :
    net.eval σ x = affineLayer net.WOut net.bOut (feedforwardHiddenState σ net (Fin.last m) x) := by
  rfl

/-- Underlying feedforward parameter bundle obtained from a `ResidualDNN` by dropping skips. -/
def ResidualDNN.toFeedforward {p w r m : ℕ} (net : ResidualDNN p w r m) : FeedforwardDNN p w r m :=
  ⟨net.WIn, net.bIn, net.WHid, net.bHid, net.WOut, net.bOut⟩

/-- Definitional formula for `ResidualDNN.toFeedforward`. -/
theorem ResidualDNN.toFeedforward_def {p w r m : ℕ} (net : ResidualDNN p w r m) :
    net.toFeedforward = ⟨net.WIn, net.bIn, net.WHid, net.bHid, net.WOut, net.bOut⟩ := by rfl

/-- Input weight projection of `ResidualDNN.toFeedforward`. -/
@[simp]
theorem ResidualDNN.toFeedforward_WIn {p w r m : ℕ} (net : ResidualDNN p w r m) :
    net.toFeedforward.WIn = net.WIn := by rfl

/-- Input bias projection of `ResidualDNN.toFeedforward`. -/
@[simp]
theorem ResidualDNN.toFeedforward_bIn {p w r m : ℕ} (net : ResidualDNN p w r m) :
    net.toFeedforward.bIn = net.bIn := by rfl

/-- Hidden weight projection of `ResidualDNN.toFeedforward`. -/
@[simp]
theorem ResidualDNN.toFeedforward_WHid {p w r m : ℕ} (net : ResidualDNN p w r m) :
    net.toFeedforward.WHid = net.WHid := by rfl

/-- Hidden bias projection of `ResidualDNN.toFeedforward`. -/
@[simp]
theorem ResidualDNN.toFeedforward_bHid {p w r m : ℕ} (net : ResidualDNN p w r m) :
    net.toFeedforward.bHid = net.bHid := by rfl

/-- Output weight projection of `ResidualDNN.toFeedforward`. -/
@[simp]
theorem ResidualDNN.toFeedforward_WOut {p w r m : ℕ} (net : ResidualDNN p w r m) :
    net.toFeedforward.WOut = net.WOut := by rfl

/-- Output bias projection of `ResidualDNN.toFeedforward`. -/
@[simp]
theorem ResidualDNN.toFeedforward_bOut {p w r m : ℕ} (net : ResidualDNN p w r m) :
    net.toFeedforward.bOut = net.bOut := by rfl

/-- Variable-width feedforward evaluation across $\ell + 1$ layers with arbitrary layer widths. -/
def evalVariableFeedforward (σ : ℝ → ℝ) :
    ∀ {ℓ : ℕ} (q : Fin (ℓ + 2) → ℕ),
      (∀ k : Fin (ℓ + 1), Matrix (Fin (q k.succ)) (Fin (q k.castSucc)) ℝ) →
      (∀ k : Fin (ℓ + 1), EuclideanSpace ℝ (Fin (q k.succ))) →
      EuclideanSpace ℝ (Fin (q 0)) → EuclideanSpace ℝ (Fin (q (Fin.last (ℓ + 1))))
  | 0, _, W, b, x => affineLayer (W 0) (b 0) x
  | _ + 1, q, W, b, x =>
      evalVariableFeedforward σ (fun k ↦ q k.succ) (fun k ↦ W k.succ) (fun k ↦ b k.succ)
        (applyActivation σ (affineLayer (W 0) (b 0) x))

/-- Base case ($\ell = 0$): a single-layer variable-width feedforward network is an affine
layer. -/
@[simp]
theorem evalVariableFeedforward_zero (σ : ℝ → ℝ) (q : Fin 2 → ℕ)
    (W : ∀ k : Fin 1, Matrix (Fin (q k.succ)) (Fin (q k.castSucc)) ℝ)
    (b : ∀ k : Fin 1, EuclideanSpace ℝ (Fin (q k.succ)))
    (x : EuclideanSpace ℝ (Fin (q 0))) :
    evalVariableFeedforward σ q W b x = affineLayer (W 0) (b 0) x := by rfl

/-- Recursive step for variable-width feedforward network evaluation. -/
@[simp]
theorem evalVariableFeedforward_succ (σ : ℝ → ℝ) {ℓ : ℕ} (q : Fin (ℓ + 3) → ℕ)
    (W : ∀ k : Fin (ℓ + 2), Matrix (Fin (q k.succ)) (Fin (q k.castSucc)) ℝ)
    (b : ∀ k : Fin (ℓ + 2), EuclideanSpace ℝ (Fin (q k.succ)))
    (x : EuclideanSpace ℝ (Fin (q 0))) :
    evalVariableFeedforward σ q W b x =
      evalVariableFeedforward σ (fun k ↦ q k.succ) (fun k ↦ W k.succ) (fun k ↦ b k.succ)
        (applyActivation σ (affineLayer (W 0) (b 0) x)) := by rfl

/-! ### Comparison, skip-connection separation, and regularity -/

/-- When $m = 0$ (single hidden layer), residual and feedforward networks coincide identically. -/
theorem ResidualDNN.eval_eq_feedforward_of_zero {p w r : ℕ} (σ : ℝ → ℝ)
    (net : ResidualDNN p w r 0) (x : EuclideanSpace ℝ (Fin p)) :
    net.eval σ x = net.toFeedforward.eval σ x := by rfl

/-- For $m = 1$, whenever $\sigma(0) = 0$ and $\sigma(1) \neq 0$, there exist matching weights and
an input on which residual and plain feedforward evaluations differ. -/
theorem exists_residual_ne_feedforward_succ (σ : ℝ → ℝ) (h0 : σ 0 = 0) (h1 : σ 1 ≠ 0) :
    ∃ (net : ResidualDNN 1 1 1 1) (x : EuclideanSpace ℝ (Fin 1)),
      net.eval σ x ≠ net.toFeedforward.eval σ x := by
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let net : ResidualDNN 1 1 1 1 := ⟨1, 0, fun _ ↦ 0, fun _ ↦ 0, 1, 0⟩
  refine ⟨net, e1, fun heq ↦ h1 ?_⟩
  have h_eval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  have hId :
      ∀ v : EuclideanSpace ℝ (Fin 1), affineLayer (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 v = v := by
    intro v
    ext i
    simp [affineLayer, Matrix.toEuclideanLin]
  have hlast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  have h_res : net.eval σ e1 0 = σ 1 := by
    rw [ResidualDNN.eval_def, hId, hlast, residualHiddenState_succ]
    simp [net, e1, h0]
  have h_ff : net.toFeedforward.eval σ e1 0 = 0 := by
    rw [FeedforwardDNN.eval_def]
    change (affineLayer (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (feedforwardHiddenState σ net.toFeedforward (Fin.last 1) e1)) 0 = 0
    rw [hId, hlast, feedforwardHiddenState_succ]
    simp [net, h0]
  rwa [h_res, h_ff] at h_eval

/-- For ReLU activation and $m = 1$, there exist matching parameters and an input on which residual
and plain feedforward evaluations differ. -/
theorem exists_residual_ne_feedforward_succ_relu :
    ∃ (net : ResidualDNN 1 1 1 1) (x : EuclideanSpace ℝ (Fin 1)),
      net.eval reluActivation x ≠ net.toFeedforward.eval reluActivation x :=
  exists_residual_ne_feedforward_succ reluActivation (by simp) (by simp)

/-- For $\tanh$ activation and $m = 1$, there exist matching parameters and an input on which
residual and plain feedforward evaluations differ. -/
theorem exists_residual_ne_feedforward_succ_tanh :
    ∃ (net : ResidualDNN 1 1 1 1) (x : EuclideanSpace ℝ (Fin 1)),
      net.eval tanhActivation x ≠ net.toFeedforward.eval tanhActivation x :=
  exists_residual_ne_feedforward_succ tanhActivation tanhActivation_zero <| by
    rw [tanhActivation_apply, Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_pos_iff.2 one_pos).ne' (Real.cosh_pos 1).ne'

private lemma exists_lipschitzWith_residualHiddenStateAux {p w r m : ℕ} {σ : ℝ → ℝ} {K : NNReal}
    (hσ : LipschitzWith K σ) (net : ResidualDNN p w r m) :
    ∀ (k : ℕ) (hk : k ≤ m), ∃ L : NNReal, LipschitzWith L (residualHiddenStateAux σ net k hk)
  | 0, _ => ⟨_, (lipschitzWith_applyActivation hσ).comp (lipschitzWith_affineLayer net.WIn net.bIn)⟩
  | j + 1, hj => by
      obtain ⟨_, hLp⟩ :=
        exists_lipschitzWith_residualHiddenStateAux hσ net j (Nat.le_of_succ_le hj)
      exact ⟨_, hLp.add (((lipschitzWith_applyActivation hσ).comp
        (lipschitzWith_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩))).comp hLp)⟩

private lemma exists_lipschitzWith_feedforwardHiddenStateAux {p w r m : ℕ} {σ : ℝ → ℝ}
    {K : NNReal} (hσ : LipschitzWith K σ) (net : FeedforwardDNN p w r m) :
    ∀ (k : ℕ) (hk : k ≤ m), ∃ L : NNReal, LipschitzWith L (feedforwardHiddenStateAux σ net k hk)
  | 0, _ => ⟨_, (lipschitzWith_applyActivation hσ).comp (lipschitzWith_affineLayer net.WIn net.bIn)⟩
  | j + 1, hj => by
      obtain ⟨_, hLp⟩ :=
        exists_lipschitzWith_feedforwardHiddenStateAux hσ net j (Nat.le_of_succ_le hj)
      exact ⟨_, ((lipschitzWith_applyActivation hσ).comp
        (lipschitzWith_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩))).comp hLp⟩

/-- Every `ResidualDNN` with a $K$-Lipschitz activation is globally Lipschitz. -/
theorem ResidualDNN.exists_lipschitzWith_eval {p w r m : ℕ} {σ : ℝ → ℝ} {K : NNReal}
    (hσ : LipschitzWith K σ) (net : ResidualDNN p w r m) :
    ∃ L : NNReal, LipschitzWith L (net.eval σ) := by
  obtain ⟨_, hLh⟩ := exists_lipschitzWith_residualHiddenStateAux hσ net m le_rfl
  exact ⟨_, (lipschitzWith_affineLayer net.WOut net.bOut).comp hLh⟩

/-- Every `FeedforwardDNN` with a $K$-Lipschitz activation is globally Lipschitz. -/
theorem FeedforwardDNN.exists_lipschitzWith_eval {p w r m : ℕ} {σ : ℝ → ℝ} {K : NNReal}
    (hσ : LipschitzWith K σ) (net : FeedforwardDNN p w r m) :
    ∃ L : NNReal, LipschitzWith L (net.eval σ) := by
  obtain ⟨_, hLh⟩ := exists_lipschitzWith_feedforwardHiddenStateAux hσ net m le_rfl
  exact ⟨_, (lipschitzWith_affineLayer net.WOut net.bOut).comp hLh⟩

/-- Every `ResidualDNN` with a continuous activation function is continuous. -/
theorem ResidualDNN.continuous_eval {p w r m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (net : ResidualDNN p w r m) : Continuous (net.eval σ) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ m), Continuous (residualHiddenStateAux σ net k hk) from
    (contDiff_affineLayer net.WOut net.bOut (n := ⊤)).continuous.comp (haux m le_rfl)
  intro k
  induction k with
  | zero =>
      exact fun _ ↦ (continuous_applyActivation hσ).comp
        (contDiff_affineLayer net.WIn net.bIn (n := ⊤)).continuous
  | succ j ih =>
      intro hj
      have hp := ih (Nat.le_of_succ_le hj)
      exact hp.add (((continuous_applyActivation hσ).comp
        (contDiff_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩) (n := ⊤)).continuous).comp hp)

/-- Every `FeedforwardDNN` with a continuous activation function is continuous. -/
theorem FeedforwardDNN.continuous_eval {p w r m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (net : FeedforwardDNN p w r m) : Continuous (net.eval σ) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ m), Continuous (feedforwardHiddenStateAux σ net k hk) from
    (contDiff_affineLayer net.WOut net.bOut (n := ⊤)).continuous.comp (haux m le_rfl)
  intro k
  induction k with
  | zero =>
      exact fun _ ↦ (continuous_applyActivation hσ).comp
        (contDiff_affineLayer net.WIn net.bIn (n := ⊤)).continuous
  | succ j ih =>
      exact fun hj ↦ ((continuous_applyActivation hσ).comp
        (contDiff_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩) (n := ⊤)).continuous).comp
        (ih (Nat.le_of_succ_le hj))

/-- Every ReLU `ResidualDNN` is globally Lipschitz. -/
theorem ResidualDNN.exists_lipschitzWith_eval_relu {p w r m : ℕ} (net : ResidualDNN p w r m) :
    ∃ L : NNReal, LipschitzWith L (net.eval reluActivation) :=
  net.exists_lipschitzWith_eval lipschitzWith_one_reluActivation

/-- Every ReLU `FeedforwardDNN` is globally Lipschitz. -/
theorem FeedforwardDNN.exists_lipschitzWith_eval_relu {p w r m : ℕ}
    (net : FeedforwardDNN p w r m) : ∃ L : NNReal, LipschitzWith L (net.eval reluActivation) :=
  net.exists_lipschitzWith_eval lipschitzWith_one_reluActivation

/-- Every $\tanh$ `ResidualDNN` is globally Lipschitz. -/
theorem ResidualDNN.exists_lipschitzWith_eval_tanh {p w r m : ℕ} (net : ResidualDNN p w r m) :
    ∃ L : NNReal, LipschitzWith L (net.eval tanhActivation) :=
  net.exists_lipschitzWith_eval lipschitzWith_one_tanhActivation

/-- Every $\tanh$ `FeedforwardDNN` is globally Lipschitz. -/
theorem FeedforwardDNN.exists_lipschitzWith_eval_tanh {p w r m : ℕ}
    (net : FeedforwardDNN p w r m) : ∃ L : NNReal, LipschitzWith L (net.eval tanhActivation) :=
  net.exists_lipschitzWith_eval lipschitzWith_one_tanhActivation

/-- Every `ResidualDNN` with a $C^n$ activation defines a $C^n$ map between Euclidean spaces. -/
theorem ResidualDNN.contDiff_eval {p w r m : ℕ} {σ : ℝ → ℝ} {n : WithTop ℕ∞}
    (hσ : ContDiff ℝ n σ) (net : ResidualDNN p w r m) : ContDiff ℝ n (net.eval σ) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ m), ContDiff ℝ n (residualHiddenStateAux σ net k hk) from
    (contDiff_affineLayer net.WOut net.bOut).comp (haux m le_rfl)
  intro k
  induction k with
  | zero => exact fun _ ↦ (contDiff_applyActivation hσ).comp (contDiff_affineLayer net.WIn net.bIn)
  | succ j ih =>
      intro hj
      have hp := ih (Nat.le_of_succ_le hj)
      exact hp.add (((contDiff_applyActivation hσ).comp
        (contDiff_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩))).comp hp)

/-- Every `FeedforwardDNN` with a $C^n$ activation defines a $C^n$ map between Euclidean spaces. -/
theorem FeedforwardDNN.contDiff_eval {p w r m : ℕ} {σ : ℝ → ℝ} {n : WithTop ℕ∞}
    (hσ : ContDiff ℝ n σ) (net : FeedforwardDNN p w r m) : ContDiff ℝ n (net.eval σ) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ m), ContDiff ℝ n (feedforwardHiddenStateAux σ net k hk) from
    (contDiff_affineLayer net.WOut net.bOut).comp (haux m le_rfl)
  intro k
  induction k with
  | zero => exact fun _ ↦ (contDiff_applyActivation hσ).comp (contDiff_affineLayer net.WIn net.bIn)
  | succ j ih =>
      exact fun hj ↦ ((contDiff_applyActivation hσ).comp
        (contDiff_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩))).comp
        (ih (Nat.le_of_succ_le hj))

/-- Every $\tanh$ `ResidualDNN` is real-analytic (hence $C^\infty$) on Euclidean space. -/
theorem ResidualDNN.contDiff_top_eval_tanh {p w r m : ℕ} (net : ResidualDNN p w r m) :
    ContDiff ℝ ⊤ (net.eval tanhActivation) := net.contDiff_eval contDiff_tanhActivation

/-- Every $\tanh$ `FeedforwardDNN` is real-analytic (hence $C^\infty$) on Euclidean space. -/
theorem FeedforwardDNN.contDiff_top_eval_tanh {p w r m : ℕ} (net : FeedforwardDNN p w r m) :
    ContDiff ℝ ⊤ (net.eval tanhActivation) := net.contDiff_eval contDiff_tanhActivation

end

end NeuralNetwork
