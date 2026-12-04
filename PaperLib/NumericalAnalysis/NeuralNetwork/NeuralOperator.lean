module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Neural Operators and Universal Approximation on Compact Function Sets

This module develops foundational theory (under standard Lean axioms) for neural operators
mapping between spaces of continuous functions on compact Euclidean domains, following the
compositional lifting-integral-projection architecture of Lanthaler, Li, and Stuart (2024):

1. **Compositional neural operator architecture (`NeuralNetwork.NeuralOperatorLayer`,
   `NeuralNetwork.NeuralOperator`)**:
   lifting feedforward network `R : ANN` mapping `(u(y), y) ↦ R(u(y), y) ∈ ℝ^{d_c}`, nonlocal
   integral-kernel hidden layers
   `(ℒ_l v)(x) = σ (W_l v(x) + b_l + ∫_{Ω_u} K_l(x, y) v(y) dy)`,
   and projection feedforward network `Q : ANN` mapping `(s(z), z) ↦ Q(s(z), z) ∈ ℝ^v`.
2. **Single-hidden-layer averaging neural operators
   (`NeuralNetwork.SingleHiddenLayerAveragingNO`)**:
   specialization with one hidden layer, averaging kernel `K_1(x, y) = (vol Ω_u)⁻¹ • I`, zero
   local affine weights, and continuous realization into `C(Ω_v, Fin v → ℝ)`.
3. **Universal approximation theorem
   (`NeuralNetwork.exists_singleHiddenLayerAveragingNO_approx_compact`)**:
   any continuous nonlinear operator `Ψ : C(Ω_u, Fin c → ℝ) → C(Ω_v, Fin v → ℝ)` on a compact
   set `K ⊆ C(Ω_u, Fin c → ℝ)` over a compact domain `Ω_u` with positive ball-intersection
   Lebesgue measure can be uniformly approximated within any `ε > 0` by a single-hidden-layer
   averaging neural operator with logistic sigmoid activation.
4. **Base-case realization and nonlocality sharpness**:
   exact realization of constant operators
   (`NeuralNetwork.exists_singleHiddenLayerAveragingNO_const`) and a counterexample showing that
   purely local neural operators with zero integral kernel cannot uniformly approximate the
   nonlocal integral functional `u ↦ ∫ y in [0, 1], u y 0`
   (`NeuralNetwork.not_exists_zeroKernelNO_approx_integral`).

## Main declarations

- `NeuralNetwork.NeuralOperatorLayer`, `NeuralNetwork.NeuralOperatorLayer.apply`
- `NeuralNetwork.NeuralOperator`, `NeuralNetwork.NeuralOperator.realize`
- `NeuralNetwork.SingleHiddenLayerAveragingNO`,
  `NeuralNetwork.SingleHiddenLayerAveragingNO.channelAvg`,
  `NeuralNetwork.SingleHiddenLayerAveragingNO.realize`,
  `NeuralNetwork.SingleHiddenLayerAveragingNO.continuous_realize`
- `NeuralNetwork.exists_singleHiddenLayerAveragingNO_approx_compact`
- `NeuralNetwork.exists_singleHiddenLayerAveragingNO_const`
- `NeuralNetwork.not_exists_zeroKernelNO_approx_integral`
-/

@[expose] public section

open scoped ContinuousMap
open Filter MeasureTheory Metric Set Topology

namespace NeuralNetwork

/-! ### 1. Compositional Neural Operator Architecture -/

section Architecture

/-- A single hidden layer of a neural operator with channel dimension `d_c` over spatial domain
`Fin d_s → ℝ`, combining a local affine transformation `(W, b)` with a nonlocal integral kernel
`K : (Fin d_s → ℝ) → (Fin d_s → ℝ) → Matrix (Fin d_c) (Fin d_c) ℝ`. -/
@[ext]
structure NeuralOperatorLayer (d_c d_s : ℕ) where
  /-- Local channel-mixing weight matrix `W ∈ ℝ^{d_c × d_c}`. -/
  weight : Matrix (Fin d_c) (Fin d_c) ℝ
  /-- Channel bias vector `b ∈ ℝ^{d_c}`. -/
  bias : Fin d_c → ℝ
  /-- Integral operator kernel `K(x, y) ∈ ℝ^{d_c × d_c}`. -/
  kernel : (Fin d_s → ℝ) → (Fin d_s → ℝ) → Matrix (Fin d_c) (Fin d_c) ℝ

namespace NeuralOperatorLayer

/-- Evaluate a hidden neural operator layer with activation `act : ℝ → ℝ` over spatial domain
`Ω ⊆ Fin d_s → ℝ` on a channel field `v : (Fin d_s → ℝ) → (Fin d_c → ℝ)` at point `x`. -/
noncomputable def apply {d_c d_s : ℕ} (L : NeuralOperatorLayer d_c d_s) (act : ℝ → ℝ)
    (Ω : Set (Fin d_s → ℝ)) (v : (Fin d_s → ℝ) → (Fin d_c → ℝ)) (x : Fin d_s → ℝ) :
    Fin d_c → ℝ :=
  multidimAct act (L.weight.mulVec (v x) + L.bias +
    fun i ↦ ∫ y in Ω, ((L.kernel x y).mulVec (v y)) i)

lemma apply_def {d_c d_s : ℕ} (L : NeuralOperatorLayer d_c d_s) (act : ℝ → ℝ)
    (Ω : Set (Fin d_s → ℝ)) (v : (Fin d_s → ℝ) → (Fin d_c → ℝ)) (x : Fin d_s → ℝ) :
    L.apply act Ω v x =
      multidimAct act (L.weight.mulVec (v x) + L.bias +
        fun i ↦ ∫ y in Ω, ((L.kernel x y).mulVec (v y)) i) := rfl

@[simp, grind =]
lemma apply_coord {d_c d_s : ℕ} (L : NeuralOperatorLayer d_c d_s) (act : ℝ → ℝ)
    (Ω : Set (Fin d_s → ℝ)) (v : (Fin d_s → ℝ) → (Fin d_c → ℝ)) (x : Fin d_s → ℝ)
    (i : Fin d_c) :
    L.apply act Ω v x i =
      act ((L.weight.mulVec (v x)) i + L.bias i +
        ∫ y in Ω, ((L.kernel x y).mulVec (v y)) i) := rfl

end NeuralOperatorLayer

/-- Compositional neural operator `Ψ̂ = Q ∘ ℒ_L ∘ ⋯ ∘ ℒ_1 ∘ R` mapping functions on
`Ω_u ⊆ Fin d_u → ℝ` with `c` channels to functions on `Ω_v ⊆ Fin d_v → ℝ` with `v` channels,
via a lifting feedforward network `lift`, a list of nonlocal hidden layers `layers`, and a
projection feedforward network `proj`. -/
structure NeuralOperator (d_u d_v c v d_c : ℕ) where
  /-- Lifting feedforward network `R : ℝ^{c + d_u} → ℝ^{d_c}`. -/
  lift : ANN
  /-- Input dimension compatibility of `lift` with `(u(y), y) ∈ ℝ^{c + d_u}`. -/
  lift_inDim : lift.inDim = c + d_u
  /-- Output dimension compatibility of `lift` with channel width `d_c`. -/
  lift_outDim : lift.outDim = d_c
  /-- Sequence of nonlocal hidden operator layers `(ℒ_1, ..., ℒ_L)`. -/
  layers : List (NeuralOperatorLayer d_c d_u)
  /-- Projection feedforward network `Q : ℝ^{d_c + d_v} → ℝ^v`. -/
  proj : ANN
  /-- Input dimension compatibility of `proj` with `(s(z), z) ∈ ℝ^{d_c + d_v}`. -/
  proj_inDim : proj.inDim = d_c + d_v
  /-- Output dimension compatibility of `proj` with target dimension `v`. -/
  proj_outDim : proj.outDim = v
  /-- Scalar nonlinear activation function `σ : ℝ → ℝ`. -/
  act : ℝ → ℝ

namespace NeuralOperator

/-- Concatenate a function value `w : Fin c → ℝ` and spatial point `y : Fin d_u → ℝ` into
`Fin (c + d_u) → ℝ`. -/
def concatInput {c d_u : ℕ} (w : Fin c → ℝ) (y : Fin d_u → ℝ) : Fin (c + d_u) → ℝ :=
  Fin.addCases w y

@[simp]
lemma concatInput_castAdd {c d_u : ℕ} (w : Fin c → ℝ) (y : Fin d_u → ℝ) (i : Fin c) :
    concatInput w y (Fin.castAdd d_u i) = w i :=
  Fin.addCases_left i

@[simp]
lemma concatInput_natAdd {c d_u : ℕ} (w : Fin c → ℝ) (y : Fin d_u → ℝ) (j : Fin d_u) :
    concatInput w y (Fin.natAdd c j) = y j :=
  Fin.addCases_right j

/-- Realization of a compositional neural operator on `u : (Fin d_u → ℝ) → (Fin c → ℝ)`
integrated over `Ω_u`, evaluated at `z : Fin d_v → ℝ` with hidden field evaluated at `x₀`. -/
noncomputable def realize {d_u d_v c v d_c : ℕ} (Ψ : NeuralOperator d_u d_v c v d_c)
    (Ω_u : Set (Fin d_u → ℝ)) (x₀ : Fin d_u → ℝ)
    (u : (Fin d_u → ℝ) → (Fin c → ℝ)) (z : Fin d_v → ℝ) : Fin v → ℝ :=
  let s₀ : (Fin d_u → ℝ) → (Fin d_c → ℝ) := fun y ↦
    Ψ.lift.realizeAt Ψ.act Ψ.lift_inDim Ψ.lift_outDim (concatInput (u y) y)
  let s_L : (Fin d_u → ℝ) → (Fin d_c → ℝ) :=
    Ψ.layers.foldl (fun acc L ↦ L.apply Ψ.act Ω_u acc) s₀
  Ψ.proj.realizeAt Ψ.act Ψ.proj_inDim Ψ.proj_outDim (concatInput (s_L x₀) z)

lemma realize_def {d_u d_v c v d_c : ℕ} (Ψ : NeuralOperator d_u d_v c v d_c)
    (Ω_u : Set (Fin d_u → ℝ)) (x₀ : Fin d_u → ℝ)
    (u : (Fin d_u → ℝ) → (Fin c → ℝ)) (z : Fin d_v → ℝ) :
    Ψ.realize Ω_u x₀ u z =
      Ψ.proj.realizeAt Ψ.act Ψ.proj_inDim Ψ.proj_outDim
        (concatInput
          ((Ψ.layers.foldl (fun acc L ↦ L.apply Ψ.act Ω_u acc)
            (fun y ↦ Ψ.lift.realizeAt Ψ.act Ψ.lift_inDim Ψ.lift_outDim
              (concatInput (u y) y))) x₀)
          z) := rfl

end NeuralOperator

end Architecture

/-! ### 2. Single-Hidden-Layer Averaging Neural Operators -/

section AveragingNO

/-- A single-hidden-layer neural operator with channel width `d_c`, lifting network `lift`,
projection network `proj`, and activation `act`, using the averaging integral kernel
`K_1(x, y) = (volume.real Ω_u)⁻¹ • I` and zero local affine weights. -/
structure SingleHiddenLayerAveragingNO (d_u d_v c v d_c : ℕ) where
  /-- Lifting feedforward network `R : ℝ^{c + d_u} → ℝ^{d_c}`. -/
  lift : ANN
  /-- Input dimension compatibility of `lift`. -/
  lift_inDim : lift.inDim = c + d_u
  /-- Output dimension compatibility of `lift`. -/
  lift_outDim : lift.outDim = d_c
  /-- Projection feedforward network `Q : ℝ^{d_c + d_v} → ℝ^v`. -/
  proj : ANN
  /-- Input dimension compatibility of `proj`. -/
  proj_inDim : proj.inDim = d_c + d_v
  /-- Output dimension compatibility of `proj`. -/
  proj_outDim : proj.outDim = v
  /-- Scalar activation function `σ : ℝ → ℝ`. -/
  act : ℝ → ℝ

namespace SingleHiddenLayerAveragingNO

/-- Convert a `SingleHiddenLayerAveragingNO` into a general `NeuralOperator` with one hidden
layer having kernel `K_1(x, y) = (volume.real Ω_u)⁻¹ • 1`. -/
noncomputable def toNeuralOperator {d_u d_v c v d_c : ℕ}
    (Ψ : SingleHiddenLayerAveragingNO d_u d_v c v d_c) (Ω_u : Set (Fin d_u → ℝ)) :
    NeuralOperator d_u d_v c v d_c where
  lift := Ψ.lift
  lift_inDim := Ψ.lift_inDim
  lift_outDim := Ψ.lift_outDim
  layers := [{
    weight := 0
    bias := 0
    kernel := fun _ _ ↦ (volume.real Ω_u)⁻¹ • (1 : Matrix (Fin d_c) (Fin d_c) ℝ)
  }]
  proj := Ψ.proj
  proj_inDim := Ψ.proj_inDim
  proj_outDim := Ψ.proj_outDim
  act := Ψ.act

/-- Averaged hidden channel vector
`ξ(u)_i = σ ((volume.real Ω_u)⁻¹ * ∫ y in Ω_u, R(u(y), y)_i)`. -/
noncomputable def channelAvg {d_u d_v c v d_c : ℕ}
    (Ψ : SingleHiddenLayerAveragingNO d_u d_v c v d_c)
    (Ω_u : Set (Fin d_u → ℝ)) (u : (Fin d_u → ℝ) → (Fin c → ℝ)) : Fin d_c → ℝ :=
  fun i ↦ Ψ.act ((volume.real Ω_u)⁻¹ *
    ∫ y in Ω_u, Ψ.lift.realizeAt Ψ.act Ψ.lift_inDim Ψ.lift_outDim
      (NeuralOperator.concatInput (u y) y) i)

lemma channelAvg_def {d_u d_v c v d_c : ℕ}
    (Ψ : SingleHiddenLayerAveragingNO d_u d_v c v d_c)
    (Ω_u : Set (Fin d_u → ℝ)) (u : (Fin d_u → ℝ) → (Fin c → ℝ)) :
    Ψ.channelAvg Ω_u u = fun i ↦ Ψ.act ((volume.real Ω_u)⁻¹ *
      ∫ y in Ω_u, Ψ.lift.realizeAt Ψ.act Ψ.lift_inDim Ψ.lift_outDim
        (NeuralOperator.concatInput (u y) y) i) := rfl

/-- Realization of a single-hidden-layer averaging neural operator at `z : Fin d_v → ℝ`. -/
noncomputable def realize {d_u d_v c v d_c : ℕ}
    (Ψ : SingleHiddenLayerAveragingNO d_u d_v c v d_c)
    (Ω_u : Set (Fin d_u → ℝ)) (u : (Fin d_u → ℝ) → (Fin c → ℝ))
    (z : Fin d_v → ℝ) : Fin v → ℝ :=
  Ψ.proj.realizeAt Ψ.act Ψ.proj_inDim Ψ.proj_outDim
    (NeuralOperator.concatInput (Ψ.channelAvg Ω_u u) z)

lemma realize_def {d_u d_v c v d_c : ℕ}
    (Ψ : SingleHiddenLayerAveragingNO d_u d_v c v d_c)
    (Ω_u : Set (Fin d_u → ℝ)) (u : (Fin d_u → ℝ) → (Fin c → ℝ))
    (z : Fin d_v → ℝ) :
    Ψ.realize Ω_u u z =
      Ψ.proj.realizeAt Ψ.act Ψ.proj_inDim Ψ.proj_outDim
        (NeuralOperator.concatInput (Ψ.channelAvg Ω_u u) z) := rfl

/-- The realization of `SingleHiddenLayerAveragingNO` agrees identically with
`NeuralOperator.realize` of `Ψ.toNeuralOperator Ω_u` at every base point `x₀`. -/
theorem toNeuralOperator_realize_eq {d_u d_v c v d_c : ℕ}
    (Ψ : SingleHiddenLayerAveragingNO d_u d_v c v d_c)
    (Ω_u : Set (Fin d_u → ℝ)) (x₀ : Fin d_u → ℝ)
    (u : (Fin d_u → ℝ) → (Fin c → ℝ)) (z : Fin d_v → ℝ) :
    (Ψ.toNeuralOperator Ω_u).realize Ω_u x₀ u z = Ψ.realize Ω_u u z := by
  rw [NeuralOperator.realize_def, realize_def]
  congr 2
  ext i
  simp only [toNeuralOperator, List.foldl_cons, List.foldl_nil, NeuralOperatorLayer.apply_coord,
    Matrix.zero_mulVec, Pi.zero_apply, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, MeasureTheory.integral_const_mul, channelAvg]

/-- Spatial continuity of `z ↦ Ψ.realize Ω_u u z` whenever `Ψ.act` is continuous. -/
theorem continuous_realize {d_u d_v c v d_c : ℕ}
    (Ψ : SingleHiddenLayerAveragingNO d_u d_v c v d_c) (hact : Continuous Ψ.act)
    (Ω_u : Set (Fin d_u → ℝ)) (u : (Fin d_u → ℝ) → (Fin c → ℝ)) :
    Continuous (Ψ.realize Ω_u u) := by
  have hconcat : Continuous (fun z : Fin d_v → ℝ ↦
      NeuralOperator.concatInput (Ψ.channelAvg Ω_u u) z) := by
    refine continuous_pi fun k ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using continuous_const
    · simpa using continuous_apply j
  exact (Ψ.proj.continuous_realizeAt hact Ψ.proj_inDim Ψ.proj_outDim).comp hconcat

/-- Continuous-map realization `C(Ω_u, Fin c → ℝ) → C(Ω_v, Fin v → ℝ)` extending an input
function `u : C(Ω_u, Fin c → ℝ)` by `0` outside `Ω_u`. -/
noncomputable def realizeCMap {d_u d_v c v d_c : ℕ}
    (Ψ : SingleHiddenLayerAveragingNO d_u d_v c v d_c) (hact : Continuous Ψ.act)
    (Ω_u : Set (Fin d_u → ℝ)) (Ω_v : Set (Fin d_v → ℝ))
    (u : C(Ω_u, Fin c → ℝ)) : C(Ω_v, Fin v → ℝ) where
  toFun z := by
    classical
    exact Ψ.realize Ω_u (fun y ↦ if hy : y ∈ Ω_u then u ⟨y, hy⟩ else 0) z.1
  continuous_toFun := (Ψ.continuous_realize hact Ω_u _).comp continuous_subtype_val

end SingleHiddenLayerAveragingNO

end AveragingNO

/-! ### 3. Universal Approximation for Single-Hidden-Layer Averaging Neural Operators -/

section UniversalApproximation

private lemma strictMono_sigmoid : StrictMono Real.sigmoid := Real.sigmoid_strictMono

lemma continuous_sigmoid : Continuous Real.sigmoid := _root_.continuous_sigmoid

/-- The logistic sigmoid `Real.sigmoid` is not an algebraic polynomial, since it takes values
strictly in `(0, 1)` whereas any nonconstant polynomial is unbounded and any constant polynomial
cannot separate `Real.sigmoid 0` from `Real.sigmoid 1`. -/
theorem not_isPolynomialFun_sigmoid : ¬ IsPolynomialFun Real.sigmoid := by
  rintro ⟨p, hp⟩
  have h01 : Real.sigmoid 0 ≠ Real.sigmoid 1 :=
    (strictMono_sigmoid zero_lt_one).ne
  have hdeg : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.natDegree_eq_zero] at h0
    obtain ⟨a, rfl⟩ := h0
    have e0 := hp 0
    have e1 := hp 1
    simp only [Polynomial.eval_C] at e0 e1
    exact h01 (e0.symm.trans e1)
  obtain ⟨x, hx⟩ := ((p.abs_tendsto_atTop
    (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg))).eventually
    (Filter.eventually_gt_atTop 1)).exists
  have hpx := hp x
  have hbd : |Real.sigmoid x| < 1 := by
    rw [abs_of_pos (Real.sigmoid_pos x)]
    exact Real.sigmoid_lt_one x
  rw [hpx] at hx
  linarith

/-- Explicit inverse `sigmoidInv y = Real.log (y / (1 - y))` of `Real.sigmoid` on `(0, 1)`. -/
noncomputable def sigmoidInv (y : ℝ) : ℝ := Real.log (y / (1 - y))

lemma sigmoid_sigmoidInv {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Real.sigmoid (sigmoidInv y) = y := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  rw [Real.sigmoid_def, sigmoidInv, Real.exp_neg, Real.exp_log (div_pos hy0 h1y)]
  have hy_ne : y ≠ 0 := hy0.ne'
  field_simp [hy_ne, h1y.ne']
  ring

lemma sigmoidInv_sigmoid (x : ℝ) : sigmoidInv (Real.sigmoid x) = x := by
  have h1s : 1 - Real.sigmoid x = Real.exp (-x) / (1 + Real.exp (-x)) := by
    rw [Real.sigmoid_def]
    have hpos : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
    field_simp [hpos.ne']
    ring
  rw [sigmoidInv, h1s, Real.sigmoid_def]
  have hpos : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
  have hexp_ne : Real.exp (-x) ≠ 0 := Real.exp_ne_zero (-x)
  have hdiv : (1 + Real.exp (-x))⁻¹ / (Real.exp (-x) / (1 + Real.exp (-x))) = Real.exp x := by
    rw [Real.exp_neg]
    field_simp [hpos.ne', hexp_ne]
  rw [hdiv, Real.log_exp]

lemma continuousOn_sigmoidInv : ContinuousOn sigmoidInv (Set.Ioo 0 1) := by
  refine Real.continuousOn_log.comp ?_ (fun y hy ↦ (div_pos hy.1 (sub_pos.mpr hy.2)).ne')
  exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    (fun y hy ↦ (sub_pos.mpr hy.2).ne')

lemma abs_sigmoid_sub_le (x y : ℝ) : |Real.sigmoid x - Real.sigmoid y| ≤ |x - y| := by
  have hlip := lipschitzWith_of_nnNorm_deriv_le _root_.differentiable_sigmoid fun t ↦ by
    have hp := Real.sigmoid_pos t
    have hl := Real.sigmoid_lt_one t
    exact NNReal.coe_le_coe.mp (by
      rw [coe_nnNorm, Real.norm_eq_abs, Real.deriv_sigmoid,
        abs_of_pos (mul_pos hp (sub_pos.mpr hl)), NNReal.coe_one]
      nlinarith)
  simpa [Real.dist_eq] using hlip.dist_le_mul x y

private lemma exists_finset_open_ball_cover {α : Type*} [PseudoMetricSpace α]
    {s : Set α} (hs : IsCompact s) {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (x : Fin N → α), (∀ j, x j ∈ s) ∧ s ⊆ ⋃ j, Metric.ball (x j) r := by
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hs.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hr⟩)
  let e := ht_fin.toFinset.equivFin
  refine ⟨ht_fin.toFinset.card, fun j ↦ (e.symm j).1, fun j ↦ ?_, fun y hy ↦ ?_⟩
  · have hmem := (e.symm j).2
    rw [Set.Finite.mem_toFinset] at hmem
    exact ht_sub hmem
  · obtain ⟨x₀, hx₀t, hyb⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    have hx₀_fin : x₀ ∈ ht_fin.toFinset := ht_fin.mem_toFinset.mpr hx₀t
    refine Set.mem_iUnion.mpr ⟨e ⟨x₀, hx₀_fin⟩, ?_⟩
    simpa using hyb

private lemma exists_partition_encoder_decoder
    {d_u c : ℕ}
    {Ω_u : Set (Fin d_u → ℝ)} (hΩu_comp : IsCompact Ω_u)
    [CompactSpace Ω_u]
    (hΩu_pos : 0 < volume.real Ω_u)
    (hΩu_pos_ball : ∀ x ∈ Ω_u, ∀ r > 0, 0 < volume (Metric.ball x r ∩ Ω_u))
    {K : Set C(Ω_u, Fin c → ℝ)} (hK_comp : IsCompact K)
    {B_K : ℝ} (hu_norm_le : ∀ u ∈ K, ∀ x : Ω_u, ‖u x‖ ≤ B_K)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ (d_c : ℕ)
      (φ : Fin d_c → (Fin d_u → ℝ) → ℝ)
      (chan : Fin d_c → Fin c)
      (D_rec : (Fin d_c → ℝ) → C(Ω_u, Fin c → ℝ)),
      (∀ idx, Continuous (φ idx)) ∧
      Continuous D_rec ∧
      (∀ u ∈ K, ∀ idx : Fin d_c,
        |(volume.real Ω_u)⁻¹ *
          ∫ y in Ω_u, φ idx y * Function.extend Subtype.val (⇑u) 0 y (chan idx)| ≤ B_K) ∧
      (∀ u ∈ K, dist (D_rec (fun idx ↦
        (volume.real Ω_u)⁻¹ *
          ∫ y in Ω_u, φ idx y * Function.extend Subtype.val (⇑u) 0 y (chan idx))) u < δ) := by
  classical
  have h_ext : ∀ (u : C(Ω_u, Fin c → ℝ)) (y : Fin d_u → ℝ) (α : Fin c),
      Function.extend Subtype.val (⇑u) 0 y α = if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0 := by
    intro u y α
    by_cases hy : y ∈ Ω_u
    · rw [dite_eq_left hy]
      exact congrFun (Subtype.val_injective.extend_apply (⇑u) 0 ⟨y, hy⟩) α
    · rw [dite_eq_right hy]
      exact congrFun (Function.extend_apply' (⇑u) (0 : (Fin d_u → ℝ) → (Fin c → ℝ)) y
        (by rintro ⟨⟨y', hy'⟩, rfl⟩; exact hy hy')) α
  simp_rw [h_ext]
  obtain ⟨M, u_net, _, hu_net_cov⟩ :=
    exists_finset_open_ball_cover hK_comp (r := δ / 6) (by linarith)
  have hex_r : ∃ r > 0, ∀ m : Fin M, ∀ x y : Ω_u, dist x y < r →
      dist (u_net m x) (u_net m y) < δ / 6 := by
    by_cases hM0 : M = 0
    · subst hM0; exact ⟨1, zero_lt_one, fun m ↦ m.elim0⟩
    · have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero hM0⟩⟩
      have h_each : ∀ m : Fin M, ∃ r_m > 0, ∀ x y : Ω_u, dist x y < r_m →
          dist (u_net m x) (u_net m y) < δ / 6 :=
        fun m ↦ Metric.uniformContinuous_iff.mp
          (CompactSpace.uniformContinuous_of_continuous (u_net m).continuous) (δ / 6) (by linarith)
      choose r_m hr_m_pos hr_m using h_each
      refine ⟨Finset.univ.inf' Finset.univ_nonempty r_m, ?_, fun m x y hxy ↦
        hr_m m x y (lt_of_lt_of_le hxy (Finset.inf'_le _ (Finset.mem_univ m)))⟩
      rw [gt_iff_lt, Finset.lt_inf'_iff]
      exact fun m _ ↦ hr_m_pos m
  obtain ⟨r, hr_pos, hr_equi⟩ := hex_r
  obtain ⟨N, x_cov, hx_cov_mem, hx_cov⟩ :=
    exists_finset_open_ball_cover hΩu_comp (r := r / 2) (half_pos hr_pos)
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN0' : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN0'
    have hΩ_empty : Ω_u = ∅ := by
      ext y; simp only [mem_empty_iff_false, iff_false]
      intro hy; simpa using hx_cov hy
    simp [hΩ_empty] at hΩu_pos
  let ψ : Fin N → (Fin d_u → ℝ) → ℝ := fun j y ↦ max 0 (r / 2 - dist y (x_cov j))
  have hψ_cont : ∀ j, Continuous (ψ j) :=
    fun j ↦ continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hψ_nonneg : ∀ j y, 0 ≤ ψ j y := fun _ _ ↦ le_max_left _ _
  have hψ_sum_pos : ∀ y ∈ Ω_u, 0 < ∑ j : Fin N, ψ j y := by
    intro y hy
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hx_cov hy)
    rw [Metric.mem_ball] at hj₀
    have hpos : 0 < ψ j₀ y := lt_max_of_lt_right (sub_pos.mpr hj₀)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ hψ_nonneg j y) (Finset.mem_univ j₀))
  let I_int : Fin N → ℝ := fun j ↦ ∫ y in Ω_u, ψ j y
  have hI_pos : ∀ j : Fin N, 0 < I_int j := by
    intro j
    have hint : IntegrableOn (ψ j) Ω_u volume :=
      (hψ_cont j).continuousOn.integrableOn_compact hΩu_comp
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y ↦ hψ_nonneg j y) hint]
    have hsub : Metric.ball (x_cov j) (r / 2) ∩ Ω_u ⊆ Function.support (ψ j) ∩ Ω_u := by
      rintro y ⟨hyb, hyΩ⟩
      rw [Metric.mem_ball] at hyb
      exact ⟨ne_of_gt (lt_max_of_lt_right (sub_pos.mpr hyb)), hyΩ⟩
    exact (hΩu_pos_ball (x_cov j) (hx_cov_mem j) (r / 2) (half_pos hr_pos)).trans_le
      (measure_mono hsub)
  let ρ : Fin N → (Fin d_u → ℝ) → ℝ := fun j y ↦ ψ j y / ∑ k : Fin N, ψ k y
  have hsum_ψ_cont : Continuous (fun y ↦ ∑ k : Fin N, ψ k y) := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hψ_cont a).add ih
  have hρ_cont : ∀ j, ContinuousOn (ρ j) Ω_u := fun j ↦
    (hψ_cont j).continuousOn.div hsum_ψ_cont.continuousOn
      (fun y hy ↦ (hψ_sum_pos y hy).ne')
  have hρ_nonneg : ∀ j, ∀ y ∈ Ω_u, 0 ≤ ρ j y :=
    fun j y hy ↦ div_nonneg (hψ_nonneg j y) (hψ_sum_pos y hy).le
  have hρ_sum_one : ∀ y ∈ Ω_u, ∑ j : Fin N, ρ j y = 1 := by
    intro y hy
    simp only [ρ, ← Finset.sum_div]
    exact div_self (hψ_sum_pos y hy).ne'
  let eIdx : Fin N × Fin c ≃ Fin (N * c) := finProdFinEquiv
  let d_c : ℕ := N * c
  let φ : Fin d_c → (Fin d_u → ℝ) → ℝ := fun idx y ↦
    volume.real Ω_u * (I_int (eIdx.symm idx).1)⁻¹ * ψ (eIdx.symm idx).1 y
  let chan : Fin d_c → Fin c := fun idx ↦ (eIdx.symm idx).2
  let D_rec : (Fin d_c → ℝ) → C(Ω_u, Fin c → ℝ) := fun ξ ↦
    { toFun := fun x α ↦ ∑ j : Fin N, ρ j x.1 * ξ (eIdx (j, α))
      continuous_toFun := continuous_pi fun α ↦ by
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (((hρ_cont a).domRestrict).mul continuous_const).add ih }
  have hφ_cont : ∀ idx, Continuous (φ idx) := fun idx ↦
    continuous_const.mul (hψ_cont (eIdx.symm idx).1)
  have hD_rec_cont : Continuous D_rec := by
    rw [continuous_iff_continuousAt]
    intro ξ₀
    rw [Metric.continuousAt_iff]
    intro η hη
    refine ⟨η / (N + 1), by positivity, fun ξ hξ ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hη]
    intro x
    rw [dist_pi_lt_iff hη]
    intro α
    have hterm : ∀ j : Fin N,
        |ρ j x.1 * ξ (eIdx (j, α)) - ρ j x.1 * ξ₀ (eIdx (j, α))| ≤
          ρ j x.1 * (η / (N + 1)) := by
      intro j
      rw [← mul_sub, abs_mul, abs_of_nonneg (hρ_nonneg j x.1 x.2)]
      have hcoord : |ξ (eIdx (j, α)) - ξ₀ (eIdx (j, α))| ≤ dist ξ ξ₀ :=
        Real.dist_eq _ _ ▸ dist_le_pi_dist ξ ξ₀ (eIdx (j, α))
      exact mul_le_mul_of_nonneg_left (hcoord.trans hξ.le) (hρ_nonneg j x.1 x.2)
    calc dist (D_rec ξ x α) (D_rec ξ₀ x α)
      _ = |∑ j : Fin N, (ρ j x.1 * ξ (eIdx (j, α)) - ρ j x.1 * ξ₀ (eIdx (j, α)))| := by
        simp [D_rec, Real.dist_eq, Finset.sum_sub_distrib]
      _ ≤ ∑ j : Fin N, |ρ j x.1 * ξ (eIdx (j, α)) - ρ j x.1 * ξ₀ (eIdx (j, α))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, ρ j x.1 * (η / (N + 1)) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j : Fin N, ρ j x.1) * (η / (N + 1)) := (Finset.sum_mul _ _ _).symm
      _ = η / (N + 1) := by rw [hρ_sum_one x.1 x.2, one_mul]
      _ < η := div_lt_self hη (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN_pos])
  have h_enc_eq : ∀ (u : C(Ω_u, Fin c → ℝ)) (idx : Fin d_c),
      (volume.real Ω_u)⁻¹ *
        (∫ y in Ω_u, φ idx y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ (chan idx) else 0)) =
      (I_int (eIdx.symm idx).1)⁻¹ *
        ∫ y in Ω_u, ψ (eIdx.symm idx).1 y *
          (if hy : y ∈ Ω_u then u ⟨y, hy⟩ (eIdx.symm idx).2 else 0) := by
    intro u idx
    have hmul : (fun y : Fin d_u → ℝ ↦
        φ idx y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ (chan idx) else 0)) =
        fun y ↦ volume.real Ω_u * ((I_int (eIdx.symm idx).1)⁻¹ *
          (ψ (eIdx.symm idx).1 y *
            (if hy : y ∈ Ω_u then u ⟨y, hy⟩ (eIdx.symm idx).2 else 0))) := by
      ext y; dsimp only [φ, chan]; ring
    rw [hmul, MeasureTheory.integral_const_mul, inv_mul_cancel_left₀ hΩu_pos.ne',
      MeasureTheory.integral_const_mul]
  refine ⟨d_c, φ, chan, D_rec, hφ_cont, hD_rec_cont, fun u hu idx ↦ ?_, fun u hu ↦ ?_⟩
  · rw [h_enc_eq]
    let p := eIdx.symm idx
    have hint_g : IntegrableOn (fun y ↦ ψ p.1 y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ p.2 else 0))
        Ω_u volume := by
      have hu_contOn : ContinuousOn (fun y ↦ if hy : y ∈ Ω_u then u ⟨y, hy⟩ p.2 else 0) Ω_u :=
        continuousOn_iff_continuous_domRestrict.mpr (by
          convert (continuous_apply p.2).comp u.continuous
          ext ⟨y, hy⟩; simp [hy])
      exact ((hψ_cont p.1).continuousOn.mul hu_contOn).integrableOn_compact hΩu_comp
    have habs : |∫ y in Ω_u, ψ p.1 y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ p.2 else 0)| ≤
        B_K * I_int p.1 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_rhs : IntegrableOn (fun y ↦ ψ p.1 y * B_K) Ω_u volume :=
        ((hψ_cont p.1).mul continuous_const).continuousOn.integrableOn_compact hΩu_comp
      refine (setIntegral_mono_on hint_g.norm hint_rhs hΩu_comp.measurableSet ?_).trans ?_
      · intro y hyΩ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nonneg p.1 y), dite_eq_left hyΩ]
        have hu_le : |u ⟨y, hyΩ⟩ p.2| ≤ B_K :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (u ⟨y, hyΩ⟩) p.2).trans (hu_norm_le u hu ⟨y, hyΩ⟩)
        exact mul_le_mul_of_nonneg_left hu_le (hψ_nonneg p.1 y)
      · rw [MeasureTheory.integral_mul_const, mul_comm]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hI_pos p.1))]
    calc (I_int p.1)⁻¹ * |∫ y in Ω_u, ψ p.1 y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ p.2 else 0)|
      _ ≤ (I_int p.1)⁻¹ * (B_K * I_int p.1) :=
        mul_le_mul_of_nonneg_left habs (inv_pos.mpr (hI_pos p.1)).le
      _ = B_K := by rw [mul_comm B_K, inv_mul_cancel_left₀ (hI_pos p.1).ne']
  · simp_rw [h_enc_eq]
    rw [ContinuousMap.dist_lt_iff hδ_pos]
    intro x
    rw [dist_pi_lt_iff hδ_pos]
    intro α
    obtain ⟨m, hm_ball⟩ := Set.mem_iUnion.mp (hu_net_cov hu)
    rw [Metric.mem_ball] at hm_ball
    have hm_le : dist (u_net m) u ≤ δ / 6 := dist_comm u (u_net m) ▸ hm_ball.le
    have h_osc : ∀ y : Ω_u, dist y x < r → dist (u y α) (u x α) ≤ 5 * (δ / 6) := by
      intro y hyx
      have h1 : dist (u y α) (u_net m y α) ≤ δ / 6 :=
        (dist_le_pi_dist _ _ α).trans
          ((ContinuousMap.dist_apply_le_dist y).trans (dist_comm u (u_net m) ▸ hm_le))
      have h2 : dist (u_net m y α) (u_net m x α) ≤ δ / 6 :=
        (dist_le_pi_dist _ _ α).trans (hr_equi m y x hyx).le
      have h3 : dist (u_net m x α) (u x α) ≤ δ / 6 :=
        (dist_le_pi_dist _ _ α).trans ((ContinuousMap.dist_apply_le_dist x).trans hm_le)
      linarith [dist_triangle (u y α) (u_net m y α) (u x α),
        dist_triangle (u_net m y α) (u_net m x α) (u x α)]
    have hterm_j : ∀ j : Fin N,
        ρ j x.1 * |(I_int j)⁻¹ *
          (∫ y in Ω_u, ψ j y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0)) - u x α| ≤
          ρ j x.1 * (5 * (δ / 6)) := by
      intro j
      by_cases hρ0 : ρ j x.1 = 0
      · simp [hρ0]
      · have hψx_pos : 0 < ψ j x.1 := by
          by_contra hle
          have h0 : ψ j x.1 = 0 := le_antisymm (not_lt.mp hle) (hψ_nonneg j x.1)
          simp [ρ, h0] at hρ0
        have hdist_x : dist x.1 (x_cov j) < r / 2 := by
          have hsub : 0 < r / 2 - dist x.1 (x_cov j) := by
            by_contra hle
            have : ψ j x.1 = 0 := max_eq_left (not_lt.mp hle)
            linarith
          linarith
        have hconst : (I_int j)⁻¹ * ∫ y in Ω_u, ψ j y * u x α = u x α := by
          rw [MeasureTheory.integral_mul_const, inv_mul_cancel_left₀ (hI_pos j).ne']
        have hint1 : IntegrableOn (fun y ↦ ψ j y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0))
            Ω_u volume := by
          have hu_contOn : ContinuousOn (fun y ↦ if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0) Ω_u :=
            continuousOn_iff_continuous_domRestrict.mpr (by
              convert (continuous_apply α).comp u.continuous
              ext ⟨y, hy⟩; simp [hy])
          exact ((hψ_cont j).continuousOn.mul hu_contOn).integrableOn_compact hΩu_comp
        have hint2 : IntegrableOn (fun y ↦ ψ j y * u x α) Ω_u volume :=
          ((hψ_cont j).mul continuous_const).continuousOn.integrableOn_compact hΩu_comp
        have hint3 : IntegrableOn (fun y ↦ ψ j y * (5 * (δ / 6))) Ω_u volume :=
          ((hψ_cont j).mul continuous_const).continuousOn.integrableOn_compact hΩu_comp
        have hdiff : (I_int j)⁻¹ *
            (∫ y in Ω_u, ψ j y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0)) - u x α =
            (I_int j)⁻¹ * ∫ y in Ω_u,
              ψ j y * ((if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0) - u x α) := by
          conv_lhs => rw [← hconst, ← mul_sub, ← integral_sub hint1 hint2]
          congr 2; ext y; ring
        have habs_int : |∫ y in Ω_u,
            ψ j y * ((if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0) - u x α)| ≤
            ∫ y in Ω_u, ψ j y * (5 * (δ / 6)) := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hint_sub : IntegrableOn
              (fun y ↦ ψ j y * ((if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0) - u x α))
              Ω_u volume :=
            (hint1.sub hint2).congr_fun (fun y _ ↦ by dsimp; ring) hΩu_comp.measurableSet
          refine setIntegral_mono_on hint_sub.norm hint3 hΩu_comp.measurableSet ?_
          intro y hyΩ
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nonneg j y), dite_eq_left hyΩ]
          by_cases hψy0 : ψ j y = 0
          · simp [hψy0]
          · have hdist_y : dist y (x_cov j) < r / 2 := by
              have hsub : 0 < r / 2 - dist y (x_cov j) := by
                by_contra hle
                have : ψ j y = 0 := max_eq_left (not_lt.mp hle)
                exact hψy0 this
              linarith
            have hyx : dist (⟨y, hyΩ⟩ : Ω_u) x < r := by
              change dist y x.1 < r
              linarith [dist_triangle y (x_cov j) x.1, dist_comm x.1 (x_cov j)]
            exact mul_le_mul_of_nonneg_left (Real.dist_eq _ _ ▸ h_osc ⟨y, hyΩ⟩ hyx)
              (hψ_nonneg j y)
        have hbound_j : |(I_int j)⁻¹ *
            (∫ y in Ω_u, ψ j y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0)) - u x α| ≤
            5 * (δ / 6) := by
          rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (hI_pos j))]
          calc (I_int j)⁻¹ * |∫ y in Ω_u,
                ψ j y * ((if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0) - u x α)|
            _ ≤ (I_int j)⁻¹ * ∫ y in Ω_u, ψ j y * (5 * (δ / 6)) :=
              mul_le_mul_of_nonneg_left habs_int (inv_pos.mpr (hI_pos j)).le
            _ = 5 * (δ / 6) := by
              rw [MeasureTheory.integral_mul_const, inv_mul_cancel_left₀ (hI_pos j).ne']
        exact mul_le_mul_of_nonneg_left hbound_j (hρ_nonneg j x.1 x.2)
    have hsum_eq : D_rec (fun idx ↦ (I_int (eIdx.symm idx).1)⁻¹ *
          ∫ y in Ω_u, ψ (eIdx.symm idx).1 y *
            (if hy : y ∈ Ω_u then u ⟨y, hy⟩ (eIdx.symm idx).2 else 0)) x α - u x α =
        ∑ j : Fin N, ρ j x.1 * ((I_int j)⁻¹ *
          (∫ y in Ω_u, ψ j y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0)) - u x α) := by
      have h1 : u x α = ∑ j : Fin N, ρ j x.1 * u x α := by
        rw [← Finset.sum_mul, hρ_sum_one x.1 x.2, one_mul]
      conv_lhs => rw [h1]
      simp only [D_rec, eIdx.symm_apply_apply, ContinuousMap.coe_mk,
        ← Finset.sum_sub_distrib, mul_sub]
    calc dist (D_rec (fun idx ↦ (I_int (eIdx.symm idx).1)⁻¹ *
          ∫ y in Ω_u, ψ (eIdx.symm idx).1 y *
            (if hy : y ∈ Ω_u then u ⟨y, hy⟩ (eIdx.symm idx).2 else 0)) x α) (u x α)
      _ = |D_rec (fun idx ↦ (I_int (eIdx.symm idx).1)⁻¹ *
          ∫ y in Ω_u, ψ (eIdx.symm idx).1 y *
            (if hy : y ∈ Ω_u then u ⟨y, hy⟩ (eIdx.symm idx).2 else 0)) x α - u x α| :=
        Real.dist_eq _ _
      _ ≤ ∑ j : Fin N, ρ j x.1 * |(I_int j)⁻¹ *
            (∫ y in Ω_u, ψ j y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0)) - u x α| := by
        rw [hsum_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hρ_nonneg j x.1 x.2)]
      _ ≤ ∑ j : Fin N, ρ j x.1 * (5 * (δ / 6)) := Finset.sum_le_sum fun j _ ↦ hterm_j j
      _ = 5 * (δ / 6) := by rw [← Finset.sum_mul, hρ_sum_one x.1 x.2, one_mul]
      _ < δ := by linarith

private lemma isCompact_euclidean_box {m k : ℕ} {a b : ℝ}
    {Ω : Set (Fin k → ℝ)} (hΩ : IsCompact Ω) :
    IsCompact { w : EuclideanSpace ℝ (Fin (m + k)) |
      (∀ i : Fin m, w.ofLp (Fin.castAdd k i) ∈ Set.Icc a b) ∧
      w.ofLp ∘ Fin.natAdd m ∈ Ω } := by
  by_cases hΩ_empty : Ω = ∅
  · subst hΩ_empty
    convert isCompact_empty
    simp
  let R : ℝ := sSup ((fun z : Fin k → ℝ ↦ ‖z‖) '' Ω) + 1
  have hR_bound : ∀ z ∈ Ω, ∀ j : Fin k, |z j| ≤ R := by
    intro z hz j
    have hbdd : BddAbove ((fun w : Fin k → ℝ ↦ ‖w‖) '' Ω) :=
      (hΩ.image continuous_norm).bddAbove
    have h1 : ‖z‖ ≤ sSup ((fun w : Fin k → ℝ ↦ ‖w‖) '' Ω) :=
      le_csSup hbdd ⟨z, hz, rfl⟩
    exact ((Real.norm_eq_abs _ ▸ norm_le_pi_norm z j).trans h1).trans (by linarith)
  let M_box : ℝ := max (max |a| |b|) R
  let box : Set (Fin (m + k) → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.Icc (-M_box) M_box
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed { w : EuclideanSpace ℝ (Fin (m + k)) |
      (∀ i : Fin m, w.ofLp (Fin.castAdd k i) ∈ Set.Icc a b) ∧
      w.ofLp ∘ Fin.natAdd m ∈ Ω } := by
    have h1 : IsClosed { w : EuclideanSpace ℝ (Fin (m + k)) |
        ∀ i : Fin m, w.ofLp (Fin.castAdd k i) ∈ Set.Icc a b } := by
      have heq : { w : EuclideanSpace ℝ (Fin (m + k)) |
          ∀ i : Fin m, w.ofLp (Fin.castAdd k i) ∈ Set.Icc a b } =
          ⋂ i : Fin m, (fun w : EuclideanSpace ℝ (Fin (m + k)) ↦
            w.ofLp (Fin.castAdd k i)) ⁻¹' Set.Icc a b := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage
        ((continuous_apply (Fin.castAdd k i)).comp (PiLp.continuous_ofLp 2 _))
    have h2 : IsClosed { w : EuclideanSpace ℝ (Fin (m + k)) |
        w.ofLp ∘ Fin.natAdd m ∈ Ω } :=
      hΩ.isClosed.preimage (continuous_pi fun j ↦
        (continuous_apply (Fin.natAdd m j)).comp (PiLp.continuous_ofLp 2 _))
    exact h1.inter h2
  refine (hbox_comp.image (PiLp.continuous_toLp 2 _)).of_isClosed_subset hclosed ?_
  rintro w ⟨hw1, hw2⟩
  refine ⟨w.ofLp, fun idx _ ↦ ?_, rfl⟩
  have hcoord : |w.ofLp idx| ≤ M_box := by
    cases idx using Fin.addCases with
    | left i =>
      have hi : |w.ofLp (Fin.castAdd k i)| ≤ max |a| |b| :=
        abs_le.mpr ⟨(neg_le_of_abs_le (le_max_left _ _)).trans (hw1 i).1,
          (hw1 i).2.trans (le_of_abs_le (le_max_right _ _))⟩
      exact hi.trans (le_max_left _ _)
    | right j =>
      exact (hR_bound _ hw2 j).trans (le_max_right _ _)
  exact abs_le.mp hcoord

private lemma continuousOn_box_dec {d_u d_v d_c c v : ℕ}
    {Ω_u : Set (Fin d_u → ℝ)}
    {Ω_v : Set (Fin d_v → ℝ)} [CompactSpace Ω_v]
    {Ψ : C(Ω_u, Fin c → ℝ) → C(Ω_v, Fin v → ℝ)} (hΨ : Continuous Ψ)
    {D_rec : (Fin d_c → ℝ) → C(Ω_u, Fin c → ℝ)} (hD : Continuous D_rec)
    {s_lo s_hi : ℝ} (hs_lo : 0 < s_lo) (hs_hi : s_hi < 1) (α : Fin v) :
    ContinuousOn (fun w : EuclideanSpace ℝ (Fin (d_c + d_v)) ↦
      Function.extend Subtype.val
        (fun z : Ω_v ↦ Ψ (D_rec fun i ↦ sigmoidInv (w.ofLp (Fin.castAdd d_v i))) z α)
        0 (w.ofLp ∘ Fin.natAdd d_c))
      { w | (∀ i : Fin d_c, w.ofLp (Fin.castAdd d_v i) ∈ Set.Icc s_lo s_hi) ∧
            w.ofLp ∘ Fin.natAdd d_c ∈ Ω_v } := by
  let K_proj := { w : EuclideanSpace ℝ (Fin (d_c + d_v)) |
    (∀ i : Fin d_c, w.ofLp (Fin.castAdd d_v i) ∈ Set.Icc s_lo s_hi) ∧
    w.ofLp ∘ Fin.natAdd d_c ∈ Ω_v }
  rw [continuousOn_iff_continuous_domRestrict]
  let g_sub : K_proj → ℝ := fun w ↦
    Ψ (D_rec fun i ↦ sigmoidInv (w.1.ofLp (Fin.castAdd d_v i)))
      ⟨w.1.ofLp ∘ Fin.natAdd d_c, w.2.2⟩ α
  have hg_cont : Continuous g_sub := by
    have h1 : Continuous (fun w : K_proj ↦ fun i : Fin d_c ↦
        sigmoidInv (w.1.ofLp (Fin.castAdd d_v i))) := by
      refine continuous_pi fun i ↦ continuousOn_sigmoidInv.comp_continuous ?_ ?_
      · exact ((continuous_apply (Fin.castAdd d_v i)).comp (PiLp.continuous_ofLp 2 _)).comp
          continuous_subtype_val
      · intro w
        exact ⟨lt_of_lt_of_le hs_lo (w.2.1 i).1, lt_of_le_of_lt (w.2.1 i).2 hs_hi⟩
    have h2 : Continuous (fun w : K_proj ↦ (⟨w.1.ofLp ∘ Fin.natAdd d_c, w.2.2⟩ : Ω_v)) := by
      refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
      exact ((continuous_apply (Fin.natAdd d_c j)).comp (PiLp.continuous_ofLp 2 _)).comp
        continuous_subtype_val
    exact (continuous_apply α).comp
      (continuous_eval.comp ((hΨ.comp (hD.comp h1)).prodMk h2))
  convert hg_cont using 1
  ext w
  dsimp only [Set.domRestrict_apply, g_sub]
  exact Subtype.val_injective.extend_apply
    (fun z : Ω_v ↦ Ψ (D_rec fun i ↦ sigmoidInv (w.1.ofLp (Fin.castAdd d_v i))) z α)
    0 ⟨w.1.ofLp ∘ Fin.natAdd d_c, w.2.2⟩

/-- **Universal Approximation Theorem for Single-Hidden-Layer Averaging Neural Operators**
(Lanthaler--Li--Stuart 2024, Theorem 2.1): let `Ω_u ⊆ Fin d_u → ℝ` and `Ω_v ⊆ Fin d_v → ℝ` be
compact domains with `0 < volume.real Ω_u` and
`∀ x ∈ Ω_u, ∀ r > 0, 0 < volume (Metric.ball x r ∩ Ω_u)`,
let `Ψ : C(Ω_u, Fin c → ℝ) → C(Ω_v, Fin v → ℝ)` be a continuous operator, let
`K ⊆ C(Ω_u, Fin c → ℝ)` be compact, and let `ε > 0`. Then there exist a channel width `d_c : ℕ`
and a single-hidden-layer averaging neural operator `Ψ̂` with logistic sigmoid activation such that
`‖Ψ̂.realize Ω_u (Function.extend Subtype.val (⇑u) 0) z.1 - Ψ u z‖ < ε` for all
`u ∈ K` and `z ∈ Ω_v`. -/
theorem exists_singleHiddenLayerAveragingNO_approx_compact
    {d_u d_v c v : ℕ}
    {Ω_u : Set (Fin d_u → ℝ)} (hΩu_comp : IsCompact Ω_u)
    (hΩu_pos : 0 < volume.real Ω_u)
    (hΩu_pos_ball : ∀ x ∈ Ω_u, ∀ r > 0, 0 < volume (Metric.ball x r ∩ Ω_u))
    {Ω_v : Set (Fin d_v → ℝ)} (hΩv_comp : IsCompact Ω_v)
    {Ψ : C(Ω_u, Fin c → ℝ) → C(Ω_v, Fin v → ℝ)} (hΨ_cont : Continuous Ψ)
    {K : Set C(Ω_u, Fin c → ℝ)} (hK_comp : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d_c : ℕ) (Ψ_hat : SingleHiddenLayerAveragingNO d_u d_v c v d_c),
      Ψ_hat.act = Real.sigmoid ∧
      ∀ u ∈ K, ∀ z : Ω_v,
        ‖Ψ_hat.realize Ω_u (Function.extend Subtype.val (⇑u) 0) z.1 - Ψ u z‖ < ε := by
  classical
  have h_ext_pt : ∀ (u : C(Ω_u, Fin c → ℝ)) (y : Fin d_u → ℝ) (α : Fin c),
      Function.extend Subtype.val (⇑u) 0 y α = if hy : y ∈ Ω_u then u ⟨y, hy⟩ α else 0 := by
    intro u y α
    by_cases hy : y ∈ Ω_u
    · rw [dite_eq_left hy]
      exact congrFun (Subtype.val_injective.extend_apply (⇑u) 0 ⟨y, hy⟩) α
    · rw [dite_eq_right hy]
      exact congrFun (Function.extend_apply' (⇑u) (0 : (Fin d_u → ℝ) → (Fin c → ℝ)) y
        (by rintro ⟨⟨y', hy'⟩, rfl⟩; exact hy hy')) α
  have h_ext_fun : ∀ u : C(Ω_u, Fin c → ℝ),
      Function.extend Subtype.val (⇑u) 0 = fun y ↦ if hy : y ∈ Ω_u then u ⟨y, hy⟩ else 0 := by
    intro u; ext y
    by_cases hy : y ∈ Ω_u
    · rw [dite_eq_left hy]
      exact congrFun (Subtype.val_injective.extend_apply (⇑u) 0 ⟨y, hy⟩) _
    · rw [dite_eq_right hy]
      exact congrFun (Function.extend_apply' (⇑u) (0 : (Fin d_u → ℝ) → (Fin c → ℝ)) y
        (by rintro ⟨⟨y', hy'⟩, rfl⟩; exact hy hy')) _
  simp_rw [h_ext_fun]
  have : CompactSpace Ω_u := isCompact_iff_compactSpace.mp hΩu_comp
  have : CompactSpace Ω_v := isCompact_iff_compactSpace.mp hΩv_comp
  by_cases hK_empty : K = ∅
  · subst hK_empty
    refine ⟨1, {
      lift := ANN.single { weight := 0, bias := 0 }
      lift_inDim := rfl, lift_outDim := rfl
      proj := ANN.single { weight := 0, bias := 0 }
      proj_inDim := rfl, proj_outDim := rfl
      act := Real.sigmoid
    }, rfl, fun _ hu ↦ False.elim hu⟩
  by_cases hΩv_empty : Ω_v = ∅
  · refine ⟨1, {
      lift := ANN.single { weight := 0, bias := 0 }
      lift_inDim := rfl, lift_outDim := rfl
      proj := ANN.single { weight := 0, bias := 0 }
      proj_inDim := rfl, proj_outDim := rfl
      act := Real.sigmoid
    }, rfl, fun _ _ z ↦ ?_⟩
    have hz := z.2
    simp only [hΩv_empty, mem_empty_iff_false] at hz
  obtain ⟨R_K, hR_K⟩ := hK_comp.isBounded.subset_closedBall (0 : C(Ω_u, Fin c → ℝ))
  let B_K : ℝ := max R_K 1
  have hBK_pos : 0 < B_K := lt_of_lt_of_le zero_lt_one (le_max_right R_K 1)
  have hu_norm_le : ∀ u ∈ K, ∀ x : Ω_u, ‖u x‖ ≤ B_K := by
    intro u hu x
    have h1 : dist u 0 ≤ R_K := by simpa using hR_K hu
    rw [dist_zero_right] at h1
    exact ((ContinuousMap.norm_coe_le_norm u x).trans h1).trans (le_max_left R_K 1)
  let s_lo : ℝ := Real.sigmoid (-B_K - 1)
  let s_hi : ℝ := Real.sigmoid (B_K + 1)
  have hs_lo_pos : 0 < s_lo := Real.sigmoid_pos _
  have hs_hi_lt_one : s_hi < 1 := Real.sigmoid_lt_one _
  have hΨ_tube : ∃ δ > 0, ∀ u ∈ K, ∀ w : C(Ω_u, Fin c → ℝ),
      dist w u < δ → dist (Ψ w) (Ψ u) < ε / 3 := by
    have h_each : ∀ u : C(Ω_u, Fin c → ℝ), ∃ δ_u > 0, ∀ w : C(Ω_u, Fin c → ℝ),
        dist w u < δ_u → dist (Ψ w) (Ψ u) < ε / 6 :=
      fun u ↦ Metric.continuousAt_iff.mp (hΨ_cont.continuousAt (x := u)) (ε / 6) (by linarith)
    choose δ_u hδ_u_pos hδ_u using h_each
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK_comp.elim_finite_subcover_image
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun u hu ↦ Set.mem_iUnion₂.mpr ⟨u, hu, Metric.mem_ball_self (half_pos (hδ_u_pos u))⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hK_empty
      obtain ⟨u₁, hu₁t, _⟩ := Set.mem_iUnion₂.mp (ht_cov hu₀)
      exact ⟨u₁, hu₁t⟩
    let δ_min : ℝ := ht_fin.toFinset.inf' (ht_fin.toFinset_nonempty.mpr ht_ne)
      fun u ↦ δ_u u / 2
    refine ⟨δ_min, ?_, fun u hu w hwu ↦ ?_⟩
    · change 0 < ht_fin.toFinset.inf' (ht_fin.toFinset_nonempty.mpr ht_ne) fun u ↦ δ_u u / 2
      rw [Finset.lt_inf'_iff]
      exact fun u _ ↦ half_pos (hδ_u_pos u)
    · obtain ⟨u₁, hu₁t, hu_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hu)
      have hu₁_fin : u₁ ∈ ht_fin.toFinset := ht_fin.mem_toFinset.mpr hu₁t
      have hδ_le : δ_min ≤ δ_u u₁ / 2 := Finset.inf'_le (fun u ↦ δ_u u / 2) hu₁_fin
      rw [Metric.mem_ball] at hu_ball
      have hwu₁ : dist w u₁ < δ_u u₁ := by linarith [dist_triangle w u u₁]
      have h1 := hδ_u u₁ w hwu₁
      have h2 := hδ_u u₁ u (by linarith [hδ_u_pos u₁])
      linarith [dist_triangle (Ψ w) (Ψ u₁) (Ψ u), dist_comm (Ψ u) (Ψ u₁)]
  obtain ⟨δ, hδ_pos, hδ⟩ := hΨ_tube
  obtain ⟨d_c, φ, chan, D_rec, hφ_cont, hD_rec_cont, hE_enc_bound, h_rec_err⟩ :=
    exists_partition_encoder_decoder hΩu_comp hΩu_pos hΩu_pos_ball hK_comp hu_norm_le hδ_pos
  simp_rw [h_ext_pt] at hE_enc_bound h_rec_err
  let E_enc : C(Ω_u, Fin c → ℝ) → (Fin d_c → ℝ) := fun u idx ↦
    (volume.real Ω_u)⁻¹ *
      ∫ y in Ω_u, φ idx y * (if hy : y ∈ Ω_u then u ⟨y, hy⟩ (chan idx) else 0)
  let K_proj : Set (EuclideanSpace ℝ (Fin (d_c + d_v))) :=
    { w | (∀ i : Fin d_c, w.ofLp (Fin.castAdd d_v i) ∈ Set.Icc s_lo s_hi) ∧
          w.ofLp ∘ Fin.natAdd d_c ∈ Ω_v }
  have hK_proj_comp : IsCompact K_proj := isCompact_euclidean_box hΩv_comp
  let G_dec : EuclideanSpace ℝ (Fin (d_c + d_v)) → (Fin v → ℝ) := fun w ↦
    if hz : w.ofLp ∘ Fin.natAdd d_c ∈ Ω_v then
      Ψ (D_rec fun i ↦ sigmoidInv (w.ofLp (Fin.castAdd d_v i)))
        ⟨w.ofLp ∘ Fin.natAdd d_c, hz⟩
    else 0
  have hG_cont : ∀ α : Fin v, ContinuousOn (fun w ↦ G_dec w α) K_proj := by
    intro α
    convert continuousOn_box_dec hΨ_cont hD_rec_cont hs_lo_pos hs_hi_lt_one α using 1
    ext w
    dsimp only [G_dec]
    by_cases hz : w.ofLp ∘ Fin.natAdd d_c ∈ Ω_v
    · rw [dite_eq_left hz]
      symm
      exact Subtype.val_injective.extend_apply
        (fun z : Ω_v ↦ Ψ (D_rec fun i ↦ sigmoidInv (w.ofLp (Fin.castAdd d_v i))) z α)
        0 ⟨w.ofLp ∘ Fin.natAdd d_c, hz⟩
    · rw [dite_eq_right hz]
      symm
      refine Function.extend_apply'
        (fun z : Ω_v ↦ Ψ (D_rec fun i ↦ sigmoidInv (w.ofLp (Fin.castAdd d_v i))) z α)
        (0 : (Fin d_v → ℝ) → ℝ) (w.ofLp ∘ Fin.natAdd d_c) ?_
      rintro ⟨⟨y', hy'⟩, rfl⟩
      exact hz hy'
  obtain ⟨N_proj, W₁_proj, b₁_proj, W₂_proj, hQ_approx⟩ :=
    exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      continuous_sigmoid not_isPolynomialFun_sigmoid hK_proj_comp hG_cont (by linarith : 0 < ε / 3)
  let Q_net : ANN := ANN.singleHiddenLayerMulti W₁_proj b₁_proj W₂_proj
  have hG_unif : UniformContinuousOn G_dec K_proj :=
    hK_proj_comp.uniformContinuousOn_of_continuous (continuousOn_pi.mpr hG_cont)
  obtain ⟨η_G, hη_G_pos, hη_G⟩ := Metric.uniformContinuousOn_iff.mp hG_unif (ε / 3) (by linarith)
  let ε_lift : ℝ := min 1 (η_G / ((d_c : ℝ) + 1))
  have hε_lift_pos : 0 < ε_lift := lt_min zero_lt_one (div_pos hη_G_pos (by positivity))
  let K_lift : Set (EuclideanSpace ℝ (Fin (c + d_u))) :=
    { w | (∀ α : Fin c, w.ofLp (Fin.castAdd d_u α) ∈ Set.Icc (-B_K) B_K) ∧
          w.ofLp ∘ Fin.natAdd c ∈ Ω_u }
  have hK_lift_comp : IsCompact K_lift := isCompact_euclidean_box hΩu_comp
  let F_lift : EuclideanSpace ℝ (Fin (c + d_u)) → (Fin d_c → ℝ) := fun w idx ↦
    φ idx (w.ofLp ∘ Fin.natAdd c) * w.ofLp (Fin.castAdd d_u (chan idx))
  have hF_lift_cont : ∀ idx : Fin d_c, ContinuousOn (fun w ↦ F_lift w idx) K_lift := by
    intro idx
    have h1 : Continuous (fun w : EuclideanSpace ℝ (Fin (c + d_u)) ↦
        φ idx (w.ofLp ∘ Fin.natAdd c)) :=
      (hφ_cont idx).comp (continuous_pi fun j ↦
        (continuous_apply (Fin.natAdd c j)).comp (PiLp.continuous_ofLp 2 _))
    have h2 : Continuous (fun w : EuclideanSpace ℝ (Fin (c + d_u)) ↦
        w.ofLp (Fin.castAdd d_u (chan idx))) :=
      (continuous_apply (Fin.castAdd d_u (chan idx))).comp (PiLp.continuous_ofLp 2 _)
    exact (h1.mul h2).continuousOn
  obtain ⟨N_lift, W₁_lift, b₁_lift, W₂_lift, hR_approx⟩ :=
    exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      continuous_sigmoid not_isPolynomialFun_sigmoid hK_lift_comp hF_lift_cont hε_lift_pos
  let R_net : ANN := ANN.singleHiddenLayerMulti W₁_lift b₁_lift W₂_lift
  let Ψ_hat : SingleHiddenLayerAveragingNO d_u d_v c v d_c := {
    lift := R_net
    lift_inDim := rfl
    lift_outDim := rfl
    proj := Q_net
    proj_inDim := rfl
    proj_outDim := rfl
    act := Real.sigmoid
  }
  refine ⟨d_c, Ψ_hat, rfl, fun u hu z ↦ ?_⟩
  let u_ext : (Fin d_u → ℝ) → (Fin c → ℝ) := fun y ↦ if hy : y ∈ Ω_u then u ⟨y, hy⟩ else 0
  have hy_in_Klift : ∀ y ∈ Ω_u,
      (WithLp.toLp 2 (NeuralOperator.concatInput (u_ext y) y) :
        EuclideanSpace ℝ (Fin (c + d_u))) ∈ K_lift := by
    intro y hy
    refine ⟨fun α ↦ ?_, ?_⟩
    · simp only [NeuralOperator.concatInput_castAdd, u_ext, dite_eq_left hy, Set.mem_Icc]
      have hle : |u ⟨y, hy⟩ α| ≤ B_K :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (u ⟨y, hy⟩) α).trans (hu_norm_le u hu ⟨y, hy⟩)
      exact ⟨neg_le_of_abs_le hle, le_of_abs_le hle⟩
    · have heq : (WithLp.toLp 2 (NeuralOperator.concatInput (u_ext y) y) :
          EuclideanSpace ℝ (Fin (c + d_u))).ofLp ∘ Fin.natAdd c = y := by ext j; simp
      rw [heq]; exact hy
  have hpre_diff : ∀ idx : Fin d_c,
      |(volume.real Ω_u)⁻¹ *
        (∫ y in Ω_u, R_net.realizeAt Real.sigmoid rfl rfl
          (NeuralOperator.concatInput (u_ext y) y) idx) - E_enc u idx| ≤ ε_lift := by
    intro idx
    have hint_R : IntegrableOn (fun y ↦ R_net.realizeAt Real.sigmoid rfl rfl
        (NeuralOperator.concatInput (u_ext y) y) idx) Ω_u volume := by
      have hcont_y : ContinuousOn (fun y ↦ R_net.realizeAt Real.sigmoid rfl rfl
          (NeuralOperator.concatInput (u_ext y) y) idx) Ω_u := by
        have hcomp_y : ContinuousOn (fun y : Fin d_u → ℝ ↦
            NeuralOperator.concatInput (u_ext y) y) Ω_u := by
          rw [continuousOn_pi]
          intro k
          refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) k
          · have hu_c : ContinuousOn (fun y ↦ u_ext y α) Ω_u :=
              continuousOn_iff_continuous_domRestrict.mpr (by
                convert (continuous_apply α).comp u.continuous
                ext ⟨y, hy⟩; simp [u_ext, hy])
            simpa using hu_c
          · simpa using (continuous_apply j).continuousOn
        exact ((continuous_apply idx).comp
          (R_net.continuous_realizeAt continuous_sigmoid rfl rfl)).continuousOn.comp
          hcomp_y (fun _ _ ↦ Set.mem_univ _)
      exact hcont_y.integrableOn_compact hΩu_comp
    have hint_F : IntegrableOn (fun y ↦ φ idx y * u_ext y (chan idx)) Ω_u volume := by
      have hu_c : ContinuousOn (fun y ↦ u_ext y (chan idx)) Ω_u :=
        continuousOn_iff_continuous_domRestrict.mpr (by
          convert (continuous_apply (chan idx)).comp u.continuous
          ext ⟨y, hy⟩; simp [u_ext, hy])
      exact ((hφ_cont idx).continuousOn.mul hu_c).integrableOn_compact hΩu_comp
    have hE_rewrite : E_enc u idx = (volume.real Ω_u)⁻¹ *
        ∫ y in Ω_u, φ idx y * u_ext y (chan idx) := by
      dsimp only [E_enc, u_ext]
      congr 2; ext y; by_cases hy : y ∈ Ω_u <;> simp [hy]
    rw [hE_rewrite, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hΩu_pos),
      ← integral_sub hint_R hint_F]
    have habs_int : |∫ y in Ω_u, (R_net.realizeAt Real.sigmoid rfl rfl
        (NeuralOperator.concatInput (u_ext y) y) idx -
        φ idx y * u_ext y (chan idx))| ≤
        ε_lift * volume.real Ω_u := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on (hint_R.sub hint_F).norm
        (integrableOn_const (C := ε_lift) (hC := eNorm_ne_top) (hs := hΩu_comp.measure_lt_top.ne))
        hΩu_comp.measurableSet ?_).trans ?_
      · intro y hyΩ
        rw [Real.norm_eq_abs]
        let x_y : EuclideanSpace ℝ (Fin (c + d_u)) :=
          WithLp.toLp 2 (NeuralOperator.concatInput (u_ext y) y)
        have hr := (hR_approx x_y (hy_in_Klift y hyΩ)).2 idx
        have heq_f : F_lift x_y idx = φ idx y * u_ext y (chan idx) := by
          have hnat : x_y.ofLp ∘ Fin.natAdd c = y := by ext j; simp [x_y]
          simp [F_lift, hnat, x_y]
        have heq_r : R_net.realizeAt Real.sigmoid rfl rfl
            (NeuralOperator.concatInput (u_ext y) y) idx =
            (ANN.singleHiddenLayerMulti W₁_lift b₁_lift W₂_lift).realize Real.sigmoid
              x_y.ofLp idx := rfl
        dsimp only [Pi.sub_apply]
        rw [heq_r, ← heq_f]
        exact hr.le
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    calc (volume.real Ω_u)⁻¹ * |∫ y in Ω_u, (R_net.realizeAt Real.sigmoid rfl rfl
          (NeuralOperator.concatInput (u_ext y) y) idx -
          φ idx y * u_ext y (chan idx))|
      _ ≤ (volume.real Ω_u)⁻¹ * (ε_lift * volume.real Ω_u) :=
        mul_le_mul_of_nonneg_left habs_int (inv_pos.mpr hΩu_pos).le
      _ = ε_lift := by rw [mul_comm ε_lift (volume.real Ω_u), ← mul_assoc,
        inv_mul_cancel₀ hΩu_pos.ne', one_mul]
  let w_hat : EuclideanSpace ℝ (Fin (d_c + d_v)) :=
    WithLp.toLp 2 (NeuralOperator.concatInput (Ψ_hat.channelAvg Ω_u u_ext) z.1)
  let w_exact : EuclideanSpace ℝ (Fin (d_c + d_v)) :=
    WithLp.toLp 2 (NeuralOperator.concatInput (fun idx ↦ Real.sigmoid (E_enc u idx)) z.1)
  have hw_hat_mem : w_hat ∈ K_proj := by
    refine ⟨fun idx ↦ ?_, ?_⟩
    · have h1 : |E_enc u idx| ≤ B_K := hE_enc_bound u hu idx
      have h2 := hpre_diff idx
      have h_eps_le : ε_lift ≤ 1 := min_le_left _ _
      have h_abs := abs_le.mp h2
      have h_enc := abs_le.mp h1
      dsimp only [w_hat, SingleHiddenLayerAveragingNO.channelAvg, Ψ_hat]
      simp only [NeuralOperator.concatInput_castAdd, Set.mem_Icc]
      refine ⟨strictMono_sigmoid.monotone ?_, strictMono_sigmoid.monotone ?_⟩
      · change -B_K - 1 ≤ (volume.real Ω_u)⁻¹ * ∫ y in Ω_u,
          R_net.realizeAt Real.sigmoid rfl rfl (NeuralOperator.concatInput (u_ext y) y) idx
        linarith [h_abs.1, h_enc.1]
      · change (volume.real Ω_u)⁻¹ * ∫ y in Ω_u,
          R_net.realizeAt Real.sigmoid rfl rfl (NeuralOperator.concatInput (u_ext y) y) idx ≤
            B_K + 1
        linarith [h_abs.2, h_enc.2]
    · have heq : w_hat.ofLp ∘ Fin.natAdd d_c = z.1 := by ext j; simp [w_hat]
      rw [heq]; exact z.2
  have hw_exact_mem : w_exact ∈ K_proj := by
    refine ⟨fun idx ↦ ?_, ?_⟩
    · have h1 : |E_enc u idx| ≤ B_K := hE_enc_bound u hu idx
      have h_enc := abs_le.mp h1
      dsimp only [w_exact]
      simp only [NeuralOperator.concatInput_castAdd, Set.mem_Icc]
      refine ⟨strictMono_sigmoid.monotone ?_, strictMono_sigmoid.monotone ?_⟩
      · change -B_K - 1 ≤ E_enc u idx
        linarith [h_enc.1]
      · change E_enc u idx ≤ B_K + 1
        linarith [h_enc.2]
    · have heq : w_exact.ofLp ∘ Fin.natAdd d_c = z.1 := by ext j; simp [w_exact]
      rw [heq]; exact z.2
  have hw_dist : dist w_hat w_exact < η_G := by
    rw [EuclideanSpace.dist_eq]
    have hsq : ∑ k : Fin (d_c + d_v), dist (w_hat.ofLp k) (w_exact.ofLp k) ^ 2 ≤
        (d_c : ℝ) * ε_lift ^ 2 := by
      rw [Fin.sum_univ_add]
      have hright : ∑ j : Fin d_v,
          dist (w_hat.ofLp (Fin.natAdd d_c j)) (w_exact.ofLp (Fin.natAdd d_c j)) ^ 2 = 0 := by
        simp [w_hat, w_exact]
      rw [hright, add_zero]
      have hleft : ∀ idx : Fin d_c,
          dist (w_hat.ofLp (Fin.castAdd d_v idx)) (w_exact.ofLp (Fin.castAdd d_v idx)) ^ 2 ≤
            ε_lift ^ 2 := by
        intro idx
        dsimp only [w_hat, w_exact, SingleHiddenLayerAveragingNO.channelAvg, Ψ_hat]
        simp only [NeuralOperator.concatInput_castAdd, Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sigmoid_sub_le _ _).trans (hpre_diff idx)) 2
      calc ∑ idx : Fin d_c,
            dist (w_hat.ofLp (Fin.castAdd d_v idx)) (w_exact.ofLp (Fin.castAdd d_v idx)) ^ 2
        _ ≤ ∑ _idx : Fin d_c, ε_lift ^ 2 := Finset.sum_le_sum fun idx _ ↦ hleft idx
        _ = (d_c : ℝ) * ε_lift ^ 2 := by simp
    have hsqrt_le : Real.sqrt (∑ k : Fin (d_c + d_v), dist (w_hat.ofLp k) (w_exact.ofLp k) ^ 2) ≤
        (d_c : ℝ) * ε_lift := by
      calc Real.sqrt (∑ k : Fin (d_c + d_v), dist (w_hat.ofLp k) (w_exact.ofLp k) ^ 2)
        _ ≤ Real.sqrt ((d_c : ℝ) * ε_lift ^ 2) := Real.sqrt_le_sqrt hsq
        _ ≤ Real.sqrt (((d_c : ℝ) * ε_lift) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          nlinarith [show (0 : ℝ) ≤ d_c by positivity, sq_nonneg ε_lift,
            show (0 : ℝ) ≤ (d_c : ℝ) * ((d_c : ℝ) - 1) by
              rcases Nat.eq_zero_or_pos d_c with hdc0 | hdc
              · simp [hdc0]
              · have : (1 : ℝ) ≤ d_c := by exact_mod_cast hdc
                nlinarith]
        _ = (d_c : ℝ) * ε_lift := Real.sqrt_sq (by positivity)
    have h_dc_lt : (d_c : ℝ) * ε_lift < η_G := by
      have h1 : ε_lift ≤ η_G / ((d_c : ℝ) + 1) := min_le_right _ _
      have hpos : (0 : ℝ) < (d_c : ℝ) + 1 := by positivity
      calc (d_c : ℝ) * ε_lift
        _ ≤ (d_c : ℝ) * (η_G / ((d_c : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ < ((d_c : ℝ) + 1) * (η_G / ((d_c : ℝ) + 1)) := by nlinarith [div_pos hη_G_pos hpos]
        _ = η_G := mul_div_cancel₀ η_G hpos.ne'
    exact hsqrt_le.trans_lt h_dc_lt
  have hterm1 : ‖Ψ_hat.realize Ω_u u_ext z.1 - G_dec w_hat‖ < ε / 3 := by
    have hQ := (hQ_approx w_hat hw_hat_mem).2
    rw [pi_norm_lt_iff (by linarith)]
    intro α
    exact hQ α
  have hterm2 : ‖G_dec w_hat - G_dec w_exact‖ < ε / 3 :=
    hη_G w_hat hw_hat_mem w_exact hw_exact_mem hw_dist
  have hterm3 : ‖G_dec w_exact - Ψ u z‖ < ε / 3 := by
    have hG_eq : G_dec w_exact = Ψ (D_rec (E_enc u)) z := by
      have hz_eq : w_exact.ofLp ∘ Fin.natAdd d_c = z.1 := by ext j; simp [w_exact]
      dsimp only [G_dec]
      simp only [hz_eq, w_exact, NeuralOperator.concatInput_castAdd, sigmoidInv_sigmoid,
        dite_eq_left z.2]
    rw [hG_eq, ← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist z).trans_lt
      (hδ u hu (D_rec (E_enc u)) (h_rec_err u hu))
  calc ‖Ψ_hat.realize Ω_u u_ext z.1 - Ψ u z‖
    _ = ‖(Ψ_hat.realize Ω_u u_ext z.1 - G_dec w_hat) +
          (G_dec w_hat - G_dec w_exact) + (G_dec w_exact - Ψ u z)‖ := by
      congr 1; abel
    _ ≤ ‖Ψ_hat.realize Ω_u u_ext z.1 - G_dec w_hat‖ +
          ‖G_dec w_hat - G_dec w_exact‖ + ‖G_dec w_exact - Ψ u z‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hterm1 hterm2) hterm3
    _ = ε := by ring

end UniversalApproximation

/-! ### 4. Base-Case Constant Realization and Nonlocality Sharpness -/

section Witnesses

/-- **Constant Operator Base Case**: every constant operator `u ↦ (z ↦ c₀)` is realized
identically with zero error by a `SingleHiddenLayerAveragingNO` of width `1`. -/
theorem exists_singleHiddenLayerAveragingNO_const {d_u d_v c v : ℕ} (c₀ : Fin v → ℝ) :
    ∃ Ψ_hat : SingleHiddenLayerAveragingNO d_u d_v c v 1,
      ∀ (Ω_u : Set (Fin d_u → ℝ)) (u : (Fin d_u → ℝ) → (Fin c → ℝ)) (z : Fin d_v → ℝ),
        Ψ_hat.realize Ω_u u z = c₀ := by
  refine ⟨{
    lift := ANN.single { weight := 0, bias := 0 }
    lift_inDim := rfl, lift_outDim := rfl
    proj := ANN.single { weight := 0, bias := c₀ }
    proj_inDim := rfl, proj_outDim := rfl
    act := id
  }, fun Ω_u u z ↦ ?_⟩
  ext α
  simp [SingleHiddenLayerAveragingNO.realize]

/-- **Nonlocality Sharpness Counterexample**: a purely local neural operator whose hidden layers
all have vanishing integral kernel `K_l = 0` cannot uniformly approximate the nonlocal integral
functional `u ↦ (z ↦ ∫ y in [0, 1], u y 0)` within `1 / 32` on continuous functions on `[0, 1]`,
because two continuous functions agreeing at `x₀ = 1` with distinct integrals (`u₀ ≡ 0` and
`u₁(y) = max 0 (1 - 4 y)`) produce identical local outputs at `x₀ = 1`. -/
theorem not_exists_zeroKernelNO_approx_integral :
    ¬ ∃ (d_c : ℕ) (Ψ_hat : NeuralOperator 1 1 1 1 d_c),
      (∀ L ∈ Ψ_hat.layers, ∀ x y, L.kernel x y = 0) ∧
      ∀ (u : (Fin 1 → ℝ) → (Fin 1 → ℝ)), Continuous u →
        |Ψ_hat.realize (Set.Icc (0 : Fin 1 → ℝ) 1) (fun _ ↦ 1) u (fun _ ↦ 1) 0 -
          ∫ y in Set.Icc (0 : Fin 1 → ℝ) 1, u y 0| < 1 / 32 := by
  rintro ⟨d_c, Ψ_hat, hker0, happrox⟩
  let u₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let u₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y _ ↦ max 0 (1 - 4 * y 0)
  have hu₀_cont : Continuous u₀ := continuous_const
  have hu₁_cont : Continuous u₁ :=
    continuous_pi fun _ ↦ continuous_const.max (continuous_const.sub
      (continuous_const.mul (continuous_apply 0)))
  have hu_eq_one : u₀ (fun _ ↦ 1) = u₁ (fun _ ↦ 1) := by
    ext i; fin_cases i; norm_num [u₀, u₁]
  have hreal_eq :
      Ψ_hat.realize (Set.Icc (0 : Fin 1 → ℝ) 1) (fun _ ↦ 1) u₀ (fun _ ↦ 1) 0 =
      Ψ_hat.realize (Set.Icc (0 : Fin 1 → ℝ) 1) (fun _ ↦ 1) u₁ (fun _ ↦ 1) 0 := by
    simp only [NeuralOperator.realize_def]
    congr 3
    have hfold : ∀ (ls : List (NeuralOperatorLayer d_c 1))
        (f g : (Fin 1 → ℝ) → (Fin d_c → ℝ)),
        (∀ L ∈ ls, ∀ x y, L.kernel x y = 0) →
        f (fun _ ↦ 1) = g (fun _ ↦ 1) →
        (ls.foldl (fun acc L ↦ L.apply Ψ_hat.act (Set.Icc (0 : Fin 1 → ℝ) 1) acc) f)
          (fun _ ↦ 1) =
        (ls.foldl (fun acc L ↦ L.apply Ψ_hat.act (Set.Icc (0 : Fin 1 → ℝ) 1) acc) g)
          (fun _ ↦ 1) := by
      intro ls
      induction ls with
      | nil => intro f g _ hfg; exact hfg
      | cons L rest ih =>
        intro f g hls hfg
        simp only [List.foldl_cons]
        refine ih _ _ (fun L' hL' ↦ hls L' (List.mem_cons_of_mem L hL')) ?_
        ext i
        simp [NeuralOperatorLayer.apply, hls L List.mem_cons_self, hfg]
    refine hfold Ψ_hat.layers _ _ hker0 ?_
    simp [hu_eq_one]
  have hint₀ : ∫ y in Set.Icc (0 : Fin 1 → ℝ) 1, u₀ y 0 = 0 := by simp [u₀]
  have hint₁ : (1 / 16 : ℝ) ≤ ∫ y in Set.Icc (0 : Fin 1 → ℝ) 1, u₁ y 0 := by
    let box : Set (Fin 1 → ℝ) := Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 8)
    have hsub : box ⊆ Set.Icc (0 : Fin 1 → ℝ) 1 := Set.Icc_subset_Icc_right (fun _ ↦ by norm_num)
    have hint_u₁ : IntegrableOn (fun y : Fin 1 → ℝ ↦ u₁ y 0)
        (Set.Icc (0 : Fin 1 → ℝ) 1) volume :=
      ((continuous_apply 0).comp hu₁_cont).continuousOn.integrableOn_compact isCompact_Icc
    have hint_half : IntegrableOn (fun _ : Fin 1 → ℝ ↦ (1 / 2 : ℝ)) box volume :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hvol : volume.real box = 1 / 8 := by
      rw [Measure.real, Real.volume_Icc_pi, Fin.prod_univ_one]
      norm_num [box]
    have h1 : (1 / 16 : ℝ) = ∫ _y in box, (1 / 2 : ℝ) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol]
      norm_num
    rw [h1]
    refine (setIntegral_mono_on hint_half (hint_u₁.mono_set hsub) measurableSet_Icc ?_).trans
      (setIntegral_mono_set hint_u₁ (Eventually.of_forall fun y ↦ le_max_left _ _)
        (Eventually.of_forall hsub))
    intro y hy
    have hy0 : y 0 ≤ 1 / 8 := hy.2 0
    simp only [u₁]
    linarith [le_max_right (0 : ℝ) (1 - 4 * y 0)]
  have h0 := happrox u₀ hu₀_cont
  have h1 := happrox u₁ hu₁_cont
  rw [hint₀, sub_zero] at h0
  rw [← hreal_eq] at h1
  have habs0 := abs_lt.mp h0
  have habs1 := abs_lt.mp h1
  linarith

end Witnesses

end NeuralNetwork
