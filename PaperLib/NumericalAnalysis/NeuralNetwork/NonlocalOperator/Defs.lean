module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Nonlocal Neural Operators: Architecture, Realizations, and Regularity

This module formalizes Nonlocal Neural Operators (NNOs) in the sense of Lanthaler, Li, and Stuart
(2025): compositional architectures $\hat{\Psi} = \mathcal{Q} \circ \mathcal{L}_L \circ \cdots \circ
\mathcal{L}_1 \circ \mathcal{R}$ combining a pointwise lifting neural network $\mathcal{R}$,
$L \ge 1$ nonlocal integral-kernel hidden layers $\mathcal{L}_l$, and a pointwise projection
neural network $\mathcal{Q}$. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.NeuralNetwork.joinEuclid`, `PaperLib.NeuralNetwork.fstEuclid`,
  `PaperLib.NeuralNetwork.sndEuclid`: concatenation and splitting between
  `EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)` and `EuclideanSpace ℝ (Fin (a + b))`.
- `PaperLib.NeuralNetwork.zeroExtend`: canonical zero-extension of `u : C(closure Ω, F)` to the
  ambient Euclidean space.
- `PaperLib.NeuralNetwork.NonlocalHiddenLayer`, `PaperLib.NeuralNetwork.NonlocalHiddenLayer.eval`,
  `PaperLib.NeuralNetwork.NonlocalHiddenLayer.averaging`: nonlocal integral-kernel hidden layer
  `y ↦ σ (W v(coordMap y) + b + ∫ x in Ω, K(y, x) v(x) dx)` and its constant averaging-kernel
  specialization.
- `PaperLib.NeuralNetwork.NonlocalNeuralOperator`,
  `PaperLib.NeuralNetwork.NonlocalNeuralOperator.depth`,
  `PaperLib.NeuralNetwork.NonlocalNeuralOperator.realize`,
  `PaperLib.NeuralNetwork.NonlocalNeuralOperator.evalContinuousSingleHidden`,
  `PaperLib.NeuralNetwork.NonlocalNeuralOperator.singleHidden`: bundled NNO architecture, ambient
  and `ContinuousMap` realizations, and single-hidden-layer averaging-kernel constructor.

## Main results

- `PaperLib.NeuralNetwork.NonlocalHiddenLayer.eval_averaging`: explicit evaluation formula for
  constant averaging-kernel hidden layers.
- `PaperLib.NeuralNetwork.NonlocalNeuralOperator.realize_singleHidden_apply`,
  `PaperLib.NeuralNetwork.NonlocalNeuralOperator.contDiff_realize_singleHidden_sigmoid`,
  `PaperLib.NeuralNetwork.NonlocalNeuralOperator.continuous_evalContinuousSingleHidden`:
  explicit formula, infinite differentiability, and uniform-norm operator continuity for
  single-hidden-layer averaging-kernel sigmoid NNOs.
- `PaperLib.NeuralNetwork.NonlocalNeuralOperator.zero_channel_independent_of_input`,
  `PaperLib.NeuralNetwork.NonlocalNeuralOperator.exists_active_singleHidden_finOne`:
  channel-dimension sharpness and non-vacuity theorems.

## References

- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  `doi:10.1007/978-3-662-02888-9`.
- N. Kovachki, Z. Li, B. Liu, K. Azizzadenesheli, K. Bhattacharya, A. M. Stuart, and
  A. Anandkumar, *Neural Operator: Learning Maps Between Function Spaces*, 2021,
  `arXiv:2108.08481`, `doi:10.48550/arxiv.2108.08481`.
- S. Lanthaler, Z. Li, and A. M. Stuart, *Nonlocality and Nonlinearity Implies Universality in
  Operator Learning*, Constructive Approximation 62 (2025), 261–303,
  `doi:10.1007/s00365-025-09718-3`.

## Tags

neural operator, nonlocal neural operator, operator learning, neural network
-/

public section

open Filter MeasureTheory Metric Set Topology
open NeuralNetwork

namespace PaperLib.NeuralNetwork

/-! ### Euclidean Concatenation and Canonical Zero-Extension -/

section EuclidHelpers

/-- Concatenate `x : EuclideanSpace ℝ (Fin a)` and `y : EuclideanSpace ℝ (Fin b)` into
`EuclideanSpace ℝ (Fin (a + b))`. -/
def joinEuclid {a b : ℕ} (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    EuclideanSpace ℝ (Fin (a + b)) :=
  WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)

lemma joinEuclid_def {a b : ℕ} (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    joinEuclid x y = WithLp.toLp 2 (Fin.append x.ofLp y.ofLp) := by
  rfl

@[simp, grind =]
lemma ofLp_joinEuclid {a b : ℕ} (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    (joinEuclid x y).ofLp = Fin.append x.ofLp y.ofLp := by
  rfl

/-- First `a`-dimensional block of `z : EuclideanSpace ℝ (Fin (a + b))`. -/
def fstEuclid {a b : ℕ} (z : EuclideanSpace ℝ (Fin (a + b))) : EuclideanSpace ℝ (Fin a) :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (Fin.castAdd b i))

/-- Pointwise coordinate evaluation of `fstEuclid`. -/
@[simp, grind =]
lemma fstEuclid_apply {a b : ℕ} (z : EuclideanSpace ℝ (Fin (a + b))) (i : Fin a) :
    fstEuclid z i = z (Fin.castAdd b i) := by
  rfl

/-- Second `b`-dimensional block of `z : EuclideanSpace ℝ (Fin (a + b))`. -/
def sndEuclid {a b : ℕ} (z : EuclideanSpace ℝ (Fin (a + b))) : EuclideanSpace ℝ (Fin b) :=
  WithLp.toLp 2 (fun j ↦ z.ofLp (Fin.natAdd a j))

/-- Pointwise coordinate evaluation of `sndEuclid`. -/
@[simp, grind =]
lemma sndEuclid_apply {a b : ℕ} (z : EuclideanSpace ℝ (Fin (a + b))) (j : Fin b) :
    sndEuclid z j = z (Fin.natAdd a j) := by
  rfl

@[simp, grind =]
lemma fstEuclid_joinEuclid {a b : ℕ}
    (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    fstEuclid (joinEuclid x y) = x := by
  ext i; simp [fstEuclid]

@[simp, grind =]
lemma sndEuclid_joinEuclid {a b : ℕ}
    (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    sndEuclid (joinEuclid x y) = y := by
  ext j; simp [sndEuclid]

@[simp, grind =]
lemma joinEuclid_fst_snd {a b : ℕ} (z : EuclideanSpace ℝ (Fin (a + b))) :
    joinEuclid (fstEuclid z) (sndEuclid z) = z := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [joinEuclid, fstEuclid]
  · simp [joinEuclid, sndEuclid]

/-- Concatenation `(x, y) ↦ joinEuclid x y` is `ContDiff ℝ k` for every `k : WithTop ℕ∞`. -/
theorem contDiff_joinEuclid {a b : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) ↦
      joinEuclid p.1 p.2) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun m ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simp only [Fin.append_left]
    exact (contDiff_apply ℝ (fun _ : Fin a ↦ ℝ) i).comp
      ((PiLp.contDiff_ofLp (p := 2) (E := fun _ : Fin a ↦ ℝ) (n := k)).comp
        (contDiff_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin a))
          (F := EuclideanSpace ℝ (Fin b))))
  · simp only [Fin.append_right]
    exact (contDiff_apply ℝ (fun _ : Fin b ↦ ℝ) j).comp
      ((PiLp.contDiff_ofLp (p := 2) (E := fun _ : Fin b ↦ ℝ) (n := k)).comp
        (contDiff_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin a))
          (F := EuclideanSpace ℝ (Fin b))))

/-- Concatenation `(x, y) ↦ joinEuclid x y` is continuous. -/
theorem continuous_joinEuclid {a b : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) ↦
      joinEuclid p.1 p.2) :=
  (contDiff_joinEuclid (k := 0)).continuous

/-- First-block projection `fstEuclid` is continuous. -/
theorem continuous_fstEuclid {a b : ℕ} : Continuous (fstEuclid (a := a) (b := b)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_apply (Fin.castAdd b i)).comp (PiLp.continuous_ofLp 2 _))

/-- Second-block projection `sndEuclid` is continuous. -/
theorem continuous_sndEuclid {a b : ℕ} : Continuous (sndEuclid (a := a) (b := b)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply (Fin.natAdd a j)).comp (PiLp.continuous_ofLp 2 _))

/-- Euclidean norm squared of `joinEuclid x y` equals `‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem norm_sq_joinEuclid {a b : ℕ}
    (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    ‖joinEuclid x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ofLp_joinEuclid,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- `‖joinEuclid x y‖ ≤ ‖x‖ + ‖y‖`. -/
theorem norm_joinEuclid_le {a b : ℕ}
    (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    ‖joinEuclid x y‖ ≤ ‖x‖ + ‖y‖ := by
  have hsq : ‖joinEuclid x y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    rw [norm_sq_joinEuclid]
    nlinarith [norm_nonneg x, norm_nonneg y]
  exact le_of_sq_le_sq hsq (by positivity)

/-- `‖fstEuclid z‖ ≤ ‖z‖`. -/
theorem norm_fstEuclid_le {a b : ℕ} (z : EuclideanSpace ℝ (Fin (a + b))) :
    ‖fstEuclid z‖ ≤ ‖z‖ := by
  have hsq : ‖fstEuclid z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [← joinEuclid_fst_snd z, norm_sq_joinEuclid]
    linarith [sq_nonneg ‖sndEuclid z‖]
  exact le_of_sq_le_sq hsq (norm_nonneg z)

/-- `‖sndEuclid z‖ ≤ ‖z‖`. -/
theorem norm_sndEuclid_le {a b : ℕ} (z : EuclideanSpace ℝ (Fin (a + b))) :
    ‖sndEuclid z‖ ≤ ‖z‖ := by
  have hsq : ‖sndEuclid z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [← joinEuclid_fst_snd z, norm_sq_joinEuclid]
    linarith [sq_nonneg ‖fstEuclid z‖]
  exact le_of_sq_le_sq hsq (norm_nonneg z)

/-- Canonical zero-extension of `u : C(closure Ω, F)` to the ambient Euclidean space. -/
noncomputable def zeroExtend {d : ℕ} {F : Type*} [TopologicalSpace F] [Zero F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(closure Ω, F))
    (x : EuclideanSpace ℝ (Fin d)) : F :=
  @dite _ (x ∈ closure Ω) (Classical.propDecidable _) (fun hx ↦ u ⟨x, hx⟩) (fun _ ↦ 0)

lemma zeroExtend_def {d : ℕ} {F : Type*} [TopologicalSpace F] [Zero F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(closure Ω, F))
    (x : EuclideanSpace ℝ (Fin d)) :
    zeroExtend u x =
      @dite _ (x ∈ closure Ω) (Classical.propDecidable _) (fun hx ↦ u ⟨x, hx⟩) (fun _ ↦ 0) := by
  rfl

@[simp, grind =]
lemma zeroExtend_of_mem_closure {d : ℕ} {F : Type*} [TopologicalSpace F] [Zero F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(closure Ω, F))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    zeroExtend u x = u ⟨x, hx⟩ := by
  classical
  simp [zeroExtend_def, hx]

@[simp, grind =]
lemma zeroExtend_of_notMem_closure {d : ℕ} {F : Type*} [TopologicalSpace F] [Zero F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(closure Ω, F))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closure Ω) :
    zeroExtend u x = 0 := by
  classical
  simp [zeroExtend_def, hx]

lemma zeroExtend_of_mem {d : ℕ} {F : Type*} [TopologicalSpace F] [Zero F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(closure Ω, F))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    zeroExtend u x = u ⟨x, subset_closure hx⟩ :=
  zeroExtend_of_mem_closure u (subset_closure hx)

/-- Pointwise norm of `zeroExtend u` is uniformly bounded by `‖u‖` on compact `closure Ω`. -/
theorem norm_zeroExtend_le {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)]
    (u : C(closure Ω, F)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖zeroExtend u x‖ ≤ ‖u‖ := by
  by_cases hx : x ∈ closure Ω
  · rw [zeroExtend_of_mem_closure u hx]
    exact ContinuousMap.norm_coe_le_norm u ⟨x, hx⟩
  · rw [zeroExtend_of_notMem_closure u hx, norm_zero]
    exact norm_nonneg u

/-- `zeroExtend u` is `AEStronglyMeasurable` with respect to Lebesgue measure. -/
theorem aestronglyMeasurable_zeroExtend {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(closure Ω, F)) :
    AEStronglyMeasurable (zeroExtend u) volume := by
  classical
  have hmeas : MeasurableSet (closure Ω) := isClosed_closure.measurableSet
  have hcont : ContinuousOn (zeroExtend u) (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert u.continuous using 1
    ext ⟨x, hx⟩
    exact zeroExtend_of_mem_closure u hx
  exact ((aestronglyMeasurable_indicator_iff hmeas).mpr
    (hcont.aestronglyMeasurable hmeas)).congr
    (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ closure Ω
      · exact Set.indicator_of_mem hx (zeroExtend u)
      · exact (Set.indicator_of_notMem hx (zeroExtend u)).trans
          (zeroExtend_of_notMem_closure u hx).symm)

end EuclidHelpers

/-! ### Nonlocal Hidden Layers and Nonlocal Neural Operators -/

section NonlocalArchitecture

/-- A single nonlocal integral-kernel hidden layer mapping `Ω_in ⊆ ℝ^din` to `ℝ^dout` with
channel dimension `dc`:
`v ↦ (y ↦ act (W v(coordMap y) + b + ∫ x in Ω_in, K(y, x) v(x) dx))`. -/
@[ext]
structure NonlocalHiddenLayer (dc din dout : ℕ) where
  /-- Pointwise linear weight matrix `W ∈ ℝ^{dc × dc}`. -/
  weight : Matrix (Fin dc) (Fin dc) ℝ
  /-- Channel bias vector `b ∈ ℝ^{dc}`. -/
  bias : Fin dc → ℝ
  /-- Nonlocal integral kernel `K : ℝ^{dout} × ℝ^{din} → ℝ^{dc × dc}`. -/
  kernel : EuclideanSpace ℝ (Fin dout) → EuclideanSpace ℝ (Fin din) →
    Matrix (Fin dc) (Fin dc) ℝ
  /-- Spatial point correspondence `ℝ^{dout} → ℝ^{din}` (typically `id` when `din = dout`). -/
  coordMap : EuclideanSpace ℝ (Fin dout) → EuclideanSpace ℝ (Fin din)
  /-- Scalar activation function applied componentwise. -/
  act : ℝ → ℝ

namespace NonlocalHiddenLayer

/-- Evaluate a `NonlocalHiddenLayer` on domain `Ω` and vector field `v` at point `y`. -/
noncomputable def eval {dc din dout : ℕ} (L : NonlocalHiddenLayer dc din dout)
    (Ω : Set (EuclideanSpace ℝ (Fin din)))
    (v : EuclideanSpace ℝ (Fin din) → EuclideanSpace ℝ (Fin dc))
    (y : EuclideanSpace ℝ (Fin dout)) : EuclideanSpace ℝ (Fin dc) :=
  WithLp.toLp 2 (multidimAct L.act
    (L.weight.mulVec (v (L.coordMap y)).ofLp + L.bias +
      (∫ x in Ω, WithLp.toLp 2 ((L.kernel y x).mulVec (v x).ofLp) ∂volume).ofLp))

lemma eval_def {dc din dout : ℕ} (L : NonlocalHiddenLayer dc din dout)
    (Ω : Set (EuclideanSpace ℝ (Fin din)))
    (v : EuclideanSpace ℝ (Fin din) → EuclideanSpace ℝ (Fin dc))
    (y : EuclideanSpace ℝ (Fin dout)) :
    L.eval Ω v y = WithLp.toLp 2 (multidimAct L.act
      (L.weight.mulVec (v (L.coordMap y)).ofLp + L.bias +
        (∫ x in Ω, WithLp.toLp 2 ((L.kernel y x).mulVec (v x).ofLp) ∂volume).ofLp)) := by
  rfl

@[simp, grind =]
lemma eval_apply {dc din dout : ℕ} (L : NonlocalHiddenLayer dc din dout)
    (Ω : Set (EuclideanSpace ℝ (Fin din)))
    (v : EuclideanSpace ℝ (Fin din) → EuclideanSpace ℝ (Fin dc))
    (y : EuclideanSpace ℝ (Fin dout)) (i : Fin dc) :
    L.eval Ω v y i = L.act
      ((L.weight.mulVec (v (L.coordMap y)).ofLp) i + L.bias i +
        (∫ x in Ω, WithLp.toLp 2 ((L.kernel y x).mulVec (v x).ofLp) ∂volume) i) := by
  rfl

/-- Constant averaging-kernel nonlocal hidden layer with zero local weight, zero bias, and
scaled identity kernel `K(y, x) = scale • I_{dc}`. -/
def averaging (dc din dout : ℕ) (scale : ℝ) (act : ℝ → ℝ) :
    NonlocalHiddenLayer dc din dout where
  weight := 0
  bias := 0
  kernel := fun _ _ ↦ scale • (1 : Matrix (Fin dc) (Fin dc) ℝ)
  coordMap := fun _ ↦ 0
  act := act

lemma averaging_def (dc din dout : ℕ) (scale : ℝ) (act : ℝ → ℝ) :
    averaging dc din dout scale act =
      ⟨0, 0, fun _ _ ↦ scale • (1 : Matrix (Fin dc) (Fin dc) ℝ), fun _ ↦ 0, act⟩ := by
  rfl

/-- Evaluation of `averaging dc din dout scale act` is independent of `y` and equals
`WithLp.toLp 2 (multidimAct act (scale • ∫ x in Ω, v x ∂volume).ofLp)`. -/
@[simp, grind =]
theorem eval_averaging (dc din dout : ℕ) (scale : ℝ) (act : ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin din)))
    (v : EuclideanSpace ℝ (Fin din) → EuclideanSpace ℝ (Fin dc))
    (y : EuclideanSpace ℝ (Fin dout)) :
    (averaging dc din dout scale act).eval Ω v y =
      WithLp.toLp 2 (multidimAct act (scale • ∫ x in Ω, v x ∂volume).ofLp) := by
  rw [eval_def]
  simp only [averaging, Matrix.zero_mulVec, zero_add]
  have hint : (∫ x in Ω, WithLp.toLp 2
      (((scale • (1 : Matrix (Fin dc) (Fin dc) ℝ)).mulVec (v x).ofLp)) ∂volume) =
      scale • ∫ x in Ω, v x ∂volume := by
    have hpt : (fun x ↦ WithLp.toLp 2
        ((scale • (1 : Matrix (Fin dc) (Fin dc) ℝ)).mulVec (v x).ofLp)) =
        fun x ↦ scale • v x := by
      ext x i
      simp [Matrix.smul_mulVec]
    rw [hpt, integral_smul]
  rw [hint]

end NonlocalHiddenLayer

/-- A Nonlocal Neural Operator mapping functions `u : Ω_u → ℝ^{du₂}` to functions
`Ω_v → ℝ^{dv₂}` via lifting `R : ℝ^{du₂ + du₁} → ℝ^{dc}`, `L ≥ 1` nonlocal integral hidden
layers, and projection `Q : ℝ^{dc + dv₁} → ℝ^{dv₂}`. -/
@[ext]
structure NonlocalNeuralOperator (du₁ du₂ dv₁ dv₂ dc : ℕ) where
  /-- Pointwise lifting neural network `ℝ^{du₂ + du₁} → ℝ^{dc}`. -/
  lifting : ANNChain (du₂ + du₁) dc
  /-- Scalar activation for the lifting network. -/
  liftingAct : ℝ → ℝ
  /-- First nonlocal hidden layer bridging `Ω_u ⊆ ℝ^{du₁}` to `Ω_v ⊆ ℝ^{dv₁}`. -/
  firstLayer : NonlocalHiddenLayer dc du₁ dv₁
  /-- Additional nonlocal hidden layers on `Ω_v ⊆ ℝ^{dv₁}`. -/
  hiddenLayers : List (NonlocalHiddenLayer dc dv₁ dv₁)
  /-- Pointwise projection neural network `ℝ^{dc + dv₁} → ℝ^{dv₂}`. -/
  projection : ANNChain (dc + dv₁) dv₂
  /-- Scalar activation for the projection network. -/
  projectionAct : ℝ → ℝ

namespace NonlocalNeuralOperator

/-- Total number of nonlocal hidden layers `L = 1 + hiddenLayers.length ≥ 1`. -/
def depth {du₁ du₂ dv₁ dv₂ dc : ℕ} (Φ : NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ dc) : ℕ :=
  1 + Φ.hiddenLayers.length

lemma depth_pos {du₁ du₂ dv₁ dv₂ dc : ℕ} (Φ : NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ dc) :
    0 < Φ.depth := by
  simp [depth]

/-- Lifting layer evaluation `(x ↦ R (u x, x))`. -/
def evalLifting {du₁ du₂ dv₁ dv₂ dc : ℕ} (Φ : NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ dc)
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂))
    (x : EuclideanSpace ℝ (Fin du₁)) : EuclideanSpace ℝ (Fin dc) :=
  WithLp.toLp 2 (Φ.lifting.realize Φ.liftingAct (joinEuclid (u x) x).ofLp)

lemma evalLifting_def {du₁ du₂ dv₁ dv₂ dc : ℕ} (Φ : NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ dc)
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂))
    (x : EuclideanSpace ℝ (Fin du₁)) :
    Φ.evalLifting u x =
      WithLp.toLp 2 (Φ.lifting.realize Φ.liftingAct (joinEuclid (u x) x).ofLp) := by
  rfl

@[simp, grind =]
lemma evalLifting_apply {du₁ du₂ dv₁ dv₂ dc : ℕ} (Φ : NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ dc)
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂))
    (x : EuclideanSpace ℝ (Fin du₁)) (i : Fin dc) :
    Φ.evalLifting u x i = Φ.lifting.realize Φ.liftingAct (joinEuclid (u x) x).ofLp i := by
  rfl

/-- Hidden-layer state on `ℝ^{dv₁}` after applying `firstLayer` and `hiddenLayers`. -/
noncomputable def evalHidden {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (Φ : NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ dc)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁)))
    (Ωv : Set (EuclideanSpace ℝ (Fin dv₁)))
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂)) :
    EuclideanSpace ℝ (Fin dv₁) → EuclideanSpace ℝ (Fin dc) :=
  Φ.hiddenLayers.foldl (fun acc L ↦ L.eval Ωv acc)
    (Φ.firstLayer.eval Ωu (Φ.evalLifting u))

lemma evalHidden_def {du₁ du₂ dv₁ dv₂ dc : ℕ} (Φ : NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ dc)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁)))
    (Ωv : Set (EuclideanSpace ℝ (Fin dv₁)))
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂)) :
    Φ.evalHidden Ωu Ωv u =
      Φ.hiddenLayers.foldl (fun acc L ↦ L.eval Ωv acc)
        (Φ.firstLayer.eval Ωu (Φ.evalLifting u)) := by
  rfl

/-- Ambient operator realization `Φ.realize Ωu Ωv u : ℝ^{dv₁} → ℝ^{dv₂}`. -/
noncomputable def realize {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (Φ : NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ dc)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁)))
    (Ωv : Set (EuclideanSpace ℝ (Fin dv₁)))
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂))
    (y : EuclideanSpace ℝ (Fin dv₁)) : EuclideanSpace ℝ (Fin dv₂) :=
  WithLp.toLp 2 (Φ.projection.realize Φ.projectionAct
    (joinEuclid (Φ.evalHidden Ωu Ωv u y) y).ofLp)

lemma realize_def {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (Φ : NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ dc)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁)))
    (Ωv : Set (EuclideanSpace ℝ (Fin dv₁)))
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂))
    (y : EuclideanSpace ℝ (Fin dv₁)) :
    Φ.realize Ωu Ωv u y = WithLp.toLp 2 (Φ.projection.realize Φ.projectionAct
      (joinEuclid (Φ.evalHidden Ωu Ωv u y) y).ofLp) := by
  rfl

/-- Single-hidden-layer (`L = 1`) averaging-kernel Nonlocal Neural Operator with
`Real.sigmoid` activation. -/
noncomputable def singleHidden {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
    (projection : ANNChain (dc + dv₁) dv₂) :
    NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ dc where
  lifting := lifting
  liftingAct := Real.sigmoid
  firstLayer := NonlocalHiddenLayer.averaging dc du₁ dv₁ scale Real.sigmoid
  hiddenLayers := []
  projection := projection
  projectionAct := Real.sigmoid

lemma singleHidden_def {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
    (projection : ANNChain (dc + dv₁) dv₂) :
    singleHidden lifting scale projection =
      ⟨lifting, Real.sigmoid, NonlocalHiddenLayer.averaging dc du₁ dv₁ scale Real.sigmoid,
        [], projection, Real.sigmoid⟩ := by
  rfl

@[simp, grind =]
lemma depth_singleHidden {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
    (projection : ANNChain (dc + dv₁) dv₂) :
    (singleHidden lifting scale projection).depth = 1 := by
  rfl

/-- Explicit formula for `singleHidden` realization: the hidden state is constant in `y` and
equals `WithLp.toLp 2 (multidimAct Real.sigmoid (scale • ∫ x in Ωu, evalLifting u x).ofLp)`. -/
theorem realize_singleHidden_apply {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
    (projection : ANNChain (dc + dv₁) dv₂)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁)))
    (Ωv : Set (EuclideanSpace ℝ (Fin dv₁)))
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂))
    (y : EuclideanSpace ℝ (Fin dv₁)) :
    (singleHidden lifting scale projection).realize Ωu Ωv u y =
      WithLp.toLp 2 (projection.realize Real.sigmoid
        (joinEuclid
          (WithLp.toLp 2 (multidimAct Real.sigmoid
            (scale • ∫ x in Ωu, (singleHidden lifting scale projection).evalLifting u x
              ∂volume).ofLp))
          y).ofLp) := by
  simp only [realize_def, evalHidden, singleHidden_def, List.foldl_nil,
    NonlocalHiddenLayer.eval_averaging]

/-- Every single-hidden-layer averaging-kernel `Real.sigmoid` Nonlocal Neural Operator outputs
infinitely differentiable (`ContDiff ℝ ⊤`) functions on `ℝ^{dv₁}` for every input `u`. -/
theorem contDiff_realize_singleHidden_sigmoid {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
    (projection : ANNChain (dc + dv₁) dv₂)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁)))
    (Ωv : Set (EuclideanSpace ℝ (Fin dv₁)))
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂)) :
    ContDiff ℝ ⊤ ((singleHidden lifting scale projection).realize Ωu Ωv u) := by
  have hfun : (singleHidden lifting scale projection).realize Ωu Ωv u =
      fun y : EuclideanSpace ℝ (Fin dv₁) ↦
        WithLp.toLp 2 (projection.realize Real.sigmoid
          (joinEuclid
            (WithLp.toLp 2 (multidimAct Real.sigmoid
              (scale • ∫ x in Ωu, (singleHidden lifting scale projection).evalLifting u x
                ∂volume).ofLp))
            y).ofLp) :=
    funext fun y ↦ realize_singleHidden_apply lifting scale projection Ωu Ωv u y
  rw [hfun]
  have hproj : ContDiff ℝ ⊤ (projection.realize Real.sigmoid) :=
    projection.contDiff_realize contDiff_sigmoid'
  have hpair : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin dv₁) ↦
      (joinEuclid
        (WithLp.toLp 2 (multidimAct Real.sigmoid
          (scale • ∫ x in Ωu, (singleHidden lifting scale projection).evalLifting u x
            ∂volume).ofLp))
        y).ofLp) :=
    (PiLp.contDiff_ofLp (p := 2)).comp
      (contDiff_joinEuclid.comp (contDiff_const.prodMk contDiff_id))
  exact (PiLp.contDiff_toLp (p := 2)).comp (hproj.comp hpair)

/-- Continuous-map realization of `singleHidden` mapping `C(closure Ωu, ℝ^{du₂})` into
`C(closure Ωv, ℝ^{dv₂})`. -/
noncomputable def evalContinuousSingleHidden {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
    (projection : ANNChain (dc + dv₁) dv₂)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁)))
    (Ωv : Set (EuclideanSpace ℝ (Fin dv₁)))
    (u : C(closure Ωu, EuclideanSpace ℝ (Fin du₂))) :
    C(closure Ωv, EuclideanSpace ℝ (Fin dv₂)) where
  toFun y := (singleHidden lifting scale projection).realize Ωu Ωv (zeroExtend u) y.1
  continuous_toFun :=
    (contDiff_realize_singleHidden_sigmoid lifting scale projection Ωu Ωv
      (zeroExtend u)).continuous.comp continuous_subtype_val

@[simp, grind =]
lemma evalContinuousSingleHidden_apply {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
    (projection : ANNChain (dc + dv₁) dv₂)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁)))
    (Ωv : Set (EuclideanSpace ℝ (Fin dv₁)))
    (u : C(closure Ωu, EuclideanSpace ℝ (Fin du₂)))
    (y : closure Ωv) :
    evalContinuousSingleHidden lifting scale projection Ωu Ωv u y =
      (singleHidden lifting scale projection).realize Ωu Ωv (zeroExtend u) y.1 := by
  rfl

private lemma continuous_liftPair {du₁ du₂ dc : ℕ} (lifting : ANNChain (du₂ + du₁) dc)
    {act : ℝ → ℝ} (hact : Continuous act) :
    Continuous (fun p : EuclideanSpace ℝ (Fin du₂) × EuclideanSpace ℝ (Fin du₁) ↦
      (WithLp.toLp 2 (lifting.realize act (joinEuclid p.1 p.2).ofLp) :
        EuclideanSpace ℝ (Fin dc))) :=
  (PiLp.continuous_toLp 2 _).comp
    ((lifting.continuous_realize hact).comp ((PiLp.continuous_ofLp 2 _).comp continuous_joinEuclid))

private noncomputable def liftFun {du₁ du₂ dc : ℕ} (lifting : ANNChain (du₂ + du₁) dc)
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂))
    (x : EuclideanSpace ℝ (Fin du₁)) : EuclideanSpace ℝ (Fin dc) :=
  WithLp.toLp 2 (lifting.realize Real.sigmoid (joinEuclid (u x) x).ofLp)

private lemma integrableOn_liftFun {du₁ du₂ dc : ℕ} (lifting : ANNChain (du₂ + du₁) dc)
    {Ωu : Set (EuclideanSpace ℝ (Fin du₁))} (hΩu : Bornology.IsBounded Ωu)
    (u : C(closure Ωu, EuclideanSpace ℝ (Fin du₂))) :
    IntegrableOn (liftFun lifting (zeroExtend u)) Ωu volume := by
  have : CompactSpace (closure Ωu) := isCompact_iff_compactSpace.mp hΩu.isCompact_closure
  obtain ⟨Mx, hMx⟩ := hΩu.isCompact_closure.isBounded.subset_closedBall 0
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin du₂)) ‖u‖ ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin du₁)) Mx) :=
    (isCompact_closedBall 0 ‖u‖).prod (isCompact_closedBall 0 Mx)
  obtain ⟨MG, hMG⟩ := hK.exists_bound_of_continuousOn
    (continuous_liftPair lifting continuous_sigmoid).continuousOn
  have hbound : ∀ x ∈ closure Ωu, ‖liftFun lifting (zeroExtend u) x‖ ≤ MG := fun x hx_cl ↦ by
    have hx_ball : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin du₁)) Mx := hMx hx_cl
    have hu_ball : zeroExtend u x ∈ closedBall (0 : EuclideanSpace ℝ (Fin du₂)) ‖u‖ := by
      rw [mem_closedBall, dist_zero_right]
      exact norm_zeroExtend_le u x
    exact hMG (zeroExtend u x, x) ⟨hu_ball, hx_ball⟩
  have hint_cl : IntegrableOn (liftFun lifting (zeroExtend u)) (closure Ωu) volume :=
    (integrableOn_const (C := MG) (hs := hΩu.isCompact_closure.measure_lt_top.ne)).mono'
      ((continuous_liftPair lifting continuous_sigmoid).comp_aestronglyMeasurable
        ((aestronglyMeasurable_zeroExtend u).prodMk
          measurable_id.aemeasurable.aestronglyMeasurable)).restrict
      (ae_restrict_of_forall_mem measurableSet_closure hbound)
  exact hint_cl.mono_set subset_closure

private noncomputable def singleHiddenLiftOp {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
    (_projection : ANNChain (dc + dv₁) dv₂)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁)))
    (u : C(closure Ωu, EuclideanSpace ℝ (Fin du₂))) :
    EuclideanSpace ℝ (Fin dc) :=
  WithLp.toLp 2 (multidimAct Real.sigmoid
    (scale • ∫ x in Ωu, liftFun lifting (zeroExtend u) x ∂volume).ofLp)

private lemma continuous_singleHiddenLiftOp {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
    (projection : ANNChain (dc + dv₁) dv₂)
    {Ωu : Set (EuclideanSpace ℝ (Fin du₁))} (hΩu : Bornology.IsBounded Ωu) :
    Continuous (singleHiddenLiftOp lifting scale projection Ωu) := by
  have : CompactSpace (closure Ωu) := isCompact_iff_compactSpace.mp hΩu.isCompact_closure
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  obtain ⟨Mx, hMx⟩ := hΩu.isCompact_closure.isBounded.subset_closedBall 0
  set K_lift : Set (EuclideanSpace ℝ (Fin du₂) × EuclideanSpace ℝ (Fin du₁)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin du₂)) (‖u₀‖ + 1) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin du₁)) Mx
  have hK_lift : IsCompact K_lift :=
    (isCompact_closedBall 0 (‖u₀‖ + 1)).prod (isCompact_closedBall 0 Mx)
  set G_lift := fun p : EuclideanSpace ℝ (Fin du₂) × EuclideanSpace ℝ (Fin du₁) ↦
    (WithLp.toLp 2 (lifting.realize Real.sigmoid (joinEuclid p.1 p.2).ofLp) :
      EuclideanSpace ℝ (Fin dc))
  have huc_lift : UniformContinuousOn G_lift K_lift :=
    hK_lift.uniformContinuousOn_of_continuous
      (continuous_liftPair lifting continuous_sigmoid).continuousOn
  set actEuclid : EuclideanSpace ℝ (Fin dc) → EuclideanSpace ℝ (Fin dc) :=
    fun v ↦ WithLp.toLp 2 (multidimAct Real.sigmoid (scale • v.ofLp))
  have hcont_act : Continuous actEuclid :=
    (PiLp.continuous_toLp 2 _).comp
      ((continuous_multidimAct continuous_sigmoid).comp
        ((continuous_const_smul scale).comp (PiLp.continuous_ofLp 2 _)))
  obtain ⟨δ₁, hδ₁, hact_ball⟩ := Metric.continuousAt_iff.mp hcont_act.continuousAt ε hε
  set Cvol : ℝ := (volume Ωu).toReal + 1
  have hCvol : 0 < Cvol := by positivity
  have hvol_lt : (volume Ωu).toReal < Cvol := lt_add_one _
  obtain ⟨δ₂, hδ₂, hG_ball⟩ :=
    Metric.uniformContinuousOn_iff.mp huc_lift (δ₁ / Cvol) (div_pos hδ₁ hCvol)
  refine ⟨min 1 δ₂, lt_min zero_lt_one hδ₂, fun u hu ↦ ?_⟩
  have hu1 : dist u u₀ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : dist u u₀ < δ₂ := lt_of_lt_of_le hu (min_le_right _ _)
  have hint_u : IntegrableOn (liftFun lifting (zeroExtend u)) Ωu volume :=
    integrableOn_liftFun lifting hΩu u
  have hint_u₀ : IntegrableOn (liftFun lifting (zeroExtend u₀)) Ωu volume :=
    integrableOn_liftFun lifting hΩu u₀
  have hdiff_pt : ∀ x ∈ Ωu,
      dist (liftFun lifting (zeroExtend u) x) (liftFun lifting (zeroExtend u₀) x) ≤ δ₁ / Cvol := by
    classical
    intro x hx
    have hx_cl : x ∈ closure Ωu := subset_closure hx
    have hx_ball : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin du₁)) Mx := hMx hx_cl
    have hzu : zeroExtend u x = u ⟨x, hx_cl⟩ := zeroExtend_of_mem_closure u hx_cl
    have hzu₀ : zeroExtend u₀ x = u₀ ⟨x, hx_cl⟩ := zeroExtend_of_mem_closure u₀ hx_cl
    have hu_norm : ‖u ⟨x, hx_cl⟩‖ ≤ ‖u₀‖ + 1 := by
      have h1 := ContinuousMap.norm_coe_le_norm u ⟨x, hx_cl⟩
      have h2 : ‖u‖ - ‖u₀‖ ≤ dist u u₀ := by rw [dist_eq_norm]; exact norm_sub_norm_le u u₀
      exact h1.trans (sub_le_iff_le_add'.mp (h2.trans hu1.le))
    have hu₀_norm : ‖u₀ ⟨x, hx_cl⟩‖ ≤ ‖u₀‖ + 1 :=
      (ContinuousMap.norm_coe_le_norm u₀ ⟨x, hx_cl⟩).trans (le_add_of_nonneg_right zero_le_one)
    have hp1 : (zeroExtend u x, x) ∈ K_lift :=
      ⟨by rw [mem_closedBall, dist_zero_right, hzu]; exact hu_norm, hx_ball⟩
    have hp2 : (zeroExtend u₀ x, x) ∈ K_lift :=
      ⟨by rw [mem_closedBall, dist_zero_right, hzu₀]; exact hu₀_norm, hx_ball⟩
    have hdist_p : dist (zeroExtend u x, x) (zeroExtend u₀ x, x) < δ₂ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, hzu, hzu₀, dist_eq_norm]
      exact (ContinuousMap.norm_coe_le_norm (u - u₀) ⟨x, hx_cl⟩).trans_lt
        (by simpa [dist_eq_norm] using hu2)
    have heq1 : liftFun lifting (zeroExtend u) x = G_lift (zeroExtend u x, x) := rfl
    have heq2 : liftFun lifting (zeroExtend u₀) x = G_lift (zeroExtend u₀ x, x) := rfl
    rw [heq1, heq2]
    exact (hG_ball _ hp1 _ hp2 hdist_p).le
  have hdist_v :
      dist (∫ x in Ωu, liftFun lifting (zeroExtend u) x ∂volume)
        (∫ x in Ωu, liftFun lifting (zeroExtend u₀) x ∂volume) < δ₁ := by
    rw [dist_eq_norm, ← integral_sub hint_u hint_u₀]
    have hle : ‖∫ x in Ωu, (liftFun lifting (zeroExtend u) x -
        liftFun lifting (zeroExtend u₀) x) ∂volume‖ ≤ (δ₁ / Cvol) * (volume Ωu).toReal :=
      norm_setIntegral_le_of_norm_le_const hΩu.measure_lt_top
        (fun x hx ↦ (dist_eq_norm _ _).symm.trans_le (hdiff_pt x hx))
    have hlt : (δ₁ / Cvol) * (volume Ωu).toReal < δ₁ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hCvol]
      exact mul_lt_mul_of_pos_left hvol_lt hδ₁
    exact hle.trans_lt hlt
  exact hact_ball hdist_v

/-- For bounded domains `Ωu, Ωv`, `evalContinuousSingleHidden` is continuous from
`C(closure Ωu, ℝ^{du₂})` to `C(closure Ωv, ℝ^{dv₂})`. -/
theorem continuous_evalContinuousSingleHidden {du₁ du₂ dv₁ dv₂ dc : ℕ}
    (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
    (projection : ANNChain (dc + dv₁) dv₂)
    {Ωu : Set (EuclideanSpace ℝ (Fin du₁))} (hΩu : Bornology.IsBounded Ωu)
    {Ωv : Set (EuclideanSpace ℝ (Fin dv₁))} (hΩv : Bornology.IsBounded Ωv) :
    Continuous (evalContinuousSingleHidden lifting scale projection Ωu Ωv) := by
  have : CompactSpace (closure Ωu) := isCompact_iff_compactSpace.mp hΩu.isCompact_closure
  have : CompactSpace (closure Ωv) := isCompact_iff_compactSpace.mp hΩv.isCompact_closure
  have hcont_liftOp := continuous_singleHiddenLiftOp lifting scale projection hΩu
  let liftOp := singleHiddenLiftOp lifting scale projection Ωu
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  obtain ⟨My, hMy⟩ := hΩv.isCompact_closure.isBounded.subset_closedBall 0
  let K_proj : Set (EuclideanSpace ℝ (Fin dc) × EuclideanSpace ℝ (Fin dv₁)) :=
    closedBall (liftOp u₀) 1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin dv₁)) My
  have hK_proj : IsCompact K_proj :=
    (isCompact_closedBall (liftOp u₀) 1).prod (isCompact_closedBall 0 My)
  let G_proj := fun q : EuclideanSpace ℝ (Fin dc) × EuclideanSpace ℝ (Fin dv₁) ↦
    (WithLp.toLp 2 (projection.realize Real.sigmoid (joinEuclid q.1 q.2).ofLp) :
      EuclideanSpace ℝ (Fin dv₂))
  have huc_proj : UniformContinuousOn G_proj K_proj :=
    hK_proj.uniformContinuousOn_of_continuous
      (continuous_liftPair projection continuous_sigmoid).continuousOn
  obtain ⟨δp, hδp, hG_proj⟩ :=
    Metric.uniformContinuousOn_iff.mp huc_proj (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hlift_ball⟩ :=
    Metric.continuousAt_iff.mp hcont_liftOp.continuousAt (min 1 δp) (lt_min zero_lt_one hδp)
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have hlu1 : dist (liftOp u) (liftOp u₀) < 1 :=
    lt_of_lt_of_le (hlift_ball hu) (min_le_left _ _)
  have hlup : dist (liftOp u) (liftOp u₀) < δp :=
    lt_of_lt_of_le (hlift_ball hu) (min_le_right _ _)
  have hle_half :
      dist (evalContinuousSingleHidden lifting scale projection Ωu Ωv u)
        (evalContinuousSingleHidden lifting scale projection Ωu Ωv u₀) ≤ ε / 2 := by
    rw [ContinuousMap.dist_le (half_pos hε).le]
    intro y
    have hy_ball : y.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin dv₁)) My := hMy y.2
    have hq1 : (liftOp u, y.1) ∈ K_proj := ⟨hlu1.le, hy_ball⟩
    have hq2 : (liftOp u₀, y.1) ∈ K_proj := ⟨mem_closedBall_self zero_le_one, hy_ball⟩
    have hdist_q : dist (liftOp u, y.1) (liftOp u₀, y.1) < δp := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hlup
    have heq1 : evalContinuousSingleHidden lifting scale projection Ωu Ωv u y =
        G_proj (liftOp u, y.1) :=
      realize_singleHidden_apply lifting scale projection Ωu Ωv (zeroExtend u) y.1
    have heq2 : evalContinuousSingleHidden lifting scale projection Ωu Ωv u₀ y =
        G_proj (liftOp u₀, y.1) :=
      realize_singleHidden_apply lifting scale projection Ωu Ωv (zeroExtend u₀) y.1
    rw [heq1, heq2]
    exact (hG_proj _ hq1 _ hq2 hdist_q).le
  linarith

/-- Sharpness witness for channel dimension `dc`: when `dc = 0`, every Nonlocal Neural
Operator collapses to a function of `y` completely independent of the input function `u`. -/
theorem zero_channel_independent_of_input {du₁ du₂ dv₁ dv₂ : ℕ}
    (Φ : NonlocalNeuralOperator du₁ du₂ dv₁ dv₂ 0)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁))) (Ωv : Set (EuclideanSpace ℝ (Fin dv₁)))
    (u₁ u₂ : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂)) :
    Φ.realize Ωu Ωv u₁ = Φ.realize Ωu Ωv u₂ := by
  ext y i
  simp only [realize_def]
  have hsub : Φ.evalHidden Ωu Ωv u₁ y = Φ.evalHidden Ωu Ωv u₂ y := Subsingleton.elim _ _
  rw [hsub]

/-- Non-vacuity witness: there exists a single-hidden-layer averaging-kernel Nonlocal Neural
Operator (`dc = 1`) on `Ωu = Ωv = ball 0 1` distinguishing distinct constant input functions. -/
theorem exists_active_singleHidden_finOne :
    ∃ Φ : NonlocalNeuralOperator 1 1 1 1 1,
      ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        Φ.realize (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) u₁ 0 ≠
        Φ.realize (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) u₂ 0 := by
  let L₁ : AffineLayer (1 + 1) 1 := ⟨Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0, 0⟩
  let L₂ : AffineLayer (1 + 1) 1 := ⟨Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0, 0⟩
  let Φ := singleHidden (ANNChain.single L₁) 1 (ANNChain.single L₂)
  let c₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  refine ⟨Φ, fun _ ↦ 0, fun _ ↦ c₁, ?_⟩
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1
  have hl1 : ∀ (a b : EuclideanSpace ℝ (Fin 1)),
      (L₁.eval (joinEuclid a b).ofLp) 0 = a 0 := fun a b ↦ by
    change (∑ j : Fin (1 + 1), (if j.1 = 0 then (1 : ℝ) else 0) *
      (Fin.append a.ofLp b.ofLp j)) + 0 = a 0
    rw [Fin.sum_univ_add (a := 1) (b := 1), Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.append_left, Fin.append_right]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero]
    norm_num
  have hl2 : ∀ (a b : EuclideanSpace ℝ (Fin 1)),
      (L₂.eval (joinEuclid a b).ofLp) 0 = a 0 := fun a b ↦ by
    change (∑ j : Fin (1 + 1), (if j.1 = 0 then (1 : ℝ) else 0) *
      (Fin.append a.ofLp b.ofLp j)) + 0 = a 0
    rw [Fin.sum_univ_add (a := 1) (b := 1), Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.append_left, Fin.append_right]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero]
    norm_num
  have hlift₁ : ∀ x, Φ.evalLifting (fun _ ↦ 0) x = 0 := fun x ↦ by
    ext i
    fin_cases i
    change (L₁.eval (joinEuclid (0 : EuclideanSpace ℝ (Fin 1)) x).ofLp) 0 = 0
    rw [hl1]
    rfl
  have hlift₂ : ∀ x, Φ.evalLifting (fun _ ↦ c₁) x = c₁ := fun x ↦ by
    ext i
    fin_cases i
    change (L₁.eval (joinEuclid c₁ x).ofLp) 0 = 1
    rw [hl1]
  have hint₁ : (∫ x in Ω, Φ.evalLifting (fun _ ↦ 0) x ∂volume) = 0 := by
    simp [hlift₁]
  have hint₂ : (∫ x in Ω, Φ.evalLifting (fun _ ↦ c₁) x ∂volume) = (volume Ω).toReal • c₁ := by
    simp [hlift₂, Measure.real_def]
  have hvol_pos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' isBounded_ball.measure_lt_top.ne
  intro heq
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  rw [realize_singleHidden_apply, realize_singleHidden_apply, hint₁, hint₂] at hcoord
  change (L₂.eval (joinEuclid
      (WithLp.toLp 2 (multidimAct Real.sigmoid ((1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1))).ofLp))
      0).ofLp) 0 =
    (L₂.eval (joinEuclid
      (WithLp.toLp 2 (multidimAct Real.sigmoid ((1 : ℝ) • ((volume Ω).toReal • c₁)).ofLp))
      0).ofLp) 0 at hcoord
  rw [hl2, hl2] at hcoord
  have hs0 : (WithLp.toLp 2 (multidimAct Real.sigmoid
      ((1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1))).ofLp)) (0 : Fin 1) = Real.sigmoid 0 := by
    change Real.sigmoid (1 * 0) = _
    rw [mul_zero]
  have hs1 : (WithLp.toLp 2 (multidimAct Real.sigmoid
      ((1 : ℝ) • ((volume Ω).toReal • c₁)).ofLp)) (0 : Fin 1) =
      Real.sigmoid ((volume Ω).toReal) := by
    change Real.sigmoid (1 * ((volume Ω).toReal * 1)) = _
    ring_nf
  rw [hs0, hs1] at hcoord
  have hlt : Real.sigmoid 0 < Real.sigmoid ((volume Ω).toReal) :=
    Real.sigmoid_lt_iff.mpr hvol_pos
  linarith

end NonlocalNeuralOperator

end NonlocalArchitecture

end PaperLib.NeuralNetwork
