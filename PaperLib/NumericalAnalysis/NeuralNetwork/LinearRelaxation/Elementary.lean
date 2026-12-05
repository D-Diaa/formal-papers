module

public import PaperLib.NumericalAnalysis.CircularConvolution
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Elementary Neural Network Activations and Monotone Real Interval Extensions

This module develops standard scalar and two-dimensional neural network activation functions
together with generic monotone/antitone and activation-specific real interval extensions for linear
relaxation and interval bound propagation:

1. **Scalar and 2D neural network activation functions (`namespace PaperLib.NeuralNetwork`)**:
   - `monotone_relu`: monotonicity of `NeuralNetwork.relu` on `ℝ`.
   - `hardTanh`: hard hyperbolic tangent clipping `min 1 (max x (-1))`, its `[-1, 1]` range
     characterization, monotonicity, `1`-Lipschitz continuity, continuity, and exact ReLU
     decomposition `hardTanh x = relu (x + 1) - relu (x - 1) - 1`.
   - `logLog`: complementary log-log activation `1 - Real.exp (-Real.exp x)` valued in `(0, 1)`,
     with positivity, upper bound `< 1`, strict monotonicity, and continuity.
   - `swish` properties: continuity, nonnegativity and identity upper bound on `[0, ∞)`, and the
     global lower bound `-1 ≤ swish x` (building on `NeuralNetwork.swish`).
   - `gelu`: Hendrycks–Gimpel tanh-approximation Gaussian Error Linear Unit and its continuity.
   - `lstmProdAct` and `lstmLinearProdAct`: two-dimensional LSTM gate product activations
     `σ₁ x * σ₂ y` and `x * σ₁ y`, their uniform magnitude bounds, and joint continuity.
2. **Monotone & elementary real interval extensions
   (`namespace PaperLib.NumericalAnalysis.RealInterval`)**:
   - `ofMonotoneOn`, `ofAntitoneOn`, `ofMonotone`, `ofAntitone`: endpoint lifters for functions
     monotone/antitone on an interval `Set.Icc I.lo I.hi` (and globally on `ℝ`), with `@[simp,
     grind =]` endpoint formulas and enclosure soundness.
   - `max` and `min`: pointwise real interval extrema with soundness and width bounds.
   - `exp`, `sigmoid`, `tanh`, `relu`, `hardTanh`, `logLog`, `swish`, and `gelu`: sound real
     interval enclosures for all standard scalar activations and width non-expansion for `relu` and
     `hardTanh`.

## Main declarations

- Scalar & 2D activations (`namespace PaperLib.NeuralNetwork`):
  `PaperLib.NeuralNetwork.monotone_relu`, `PaperLib.NeuralNetwork.hardTanh`,
  `PaperLib.NeuralNetwork.hardTanh_def`, `PaperLib.NeuralNetwork.hardTanh_mem_Icc`,
  `PaperLib.NeuralNetwork.neg_one_le_hardTanh`, `PaperLib.NeuralNetwork.hardTanh_le_one`,
  `PaperLib.NeuralNetwork.abs_hardTanh_le_one`, `PaperLib.NeuralNetwork.monotone_hardTanh`,
  `PaperLib.NeuralNetwork.lipschitzWith_hardTanh`, `PaperLib.NeuralNetwork.continuous_hardTanh`,
  `PaperLib.NeuralNetwork.hardTanh_eq_relu`, `PaperLib.NeuralNetwork.logLog`,
  `PaperLib.NeuralNetwork.logLog_def`, `PaperLib.NeuralNetwork.logLog_pos`,
  `PaperLib.NeuralNetwork.logLog_lt_one`, `PaperLib.NeuralNetwork.logLog_mem_Icc`,
  `PaperLib.NeuralNetwork.strictMono_logLog`, `PaperLib.NeuralNetwork.monotone_logLog`,
  `PaperLib.NeuralNetwork.continuous_logLog`, `PaperLib.NeuralNetwork.continuous_swish`,
  `PaperLib.NeuralNetwork.swish_nonneg_of_nonneg`, `PaperLib.NeuralNetwork.swish_le_of_nonneg`,
  `PaperLib.NeuralNetwork.neg_one_le_swish`, `PaperLib.NeuralNetwork.gelu`,
  `PaperLib.NeuralNetwork.gelu_def`, `PaperLib.NeuralNetwork.continuous_gelu`,
  `PaperLib.NeuralNetwork.lstmProdAct`, `PaperLib.NeuralNetwork.lstmProdAct_def`,
  `PaperLib.NeuralNetwork.abs_lstmProdAct_le_one`, `PaperLib.NeuralNetwork.continuous_lstmProdAct`,
  `PaperLib.NeuralNetwork.lstmLinearProdAct`, `PaperLib.NeuralNetwork.lstmLinearProdAct_def`,
  `PaperLib.NeuralNetwork.abs_lstmLinearProdAct_le`,
  `PaperLib.NeuralNetwork.continuous_lstmLinearProdAct`.
- Real interval extensions (`namespace PaperLib.NumericalAnalysis.RealInterval`):
  `PaperLib.NumericalAnalysis.RealInterval.ofMonotoneOn`,
  `PaperLib.NumericalAnalysis.RealInterval.ofMonotoneOn_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.ofMonotoneOn_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_ofMonotoneOn`,
  `PaperLib.NumericalAnalysis.RealInterval.ofAntitoneOn`,
  `PaperLib.NumericalAnalysis.RealInterval.ofAntitoneOn_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.ofAntitoneOn_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_ofAntitoneOn`,
  `PaperLib.NumericalAnalysis.RealInterval.ofMonotone`,
  `PaperLib.NumericalAnalysis.RealInterval.ofMonotone_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.ofMonotone_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_ofMonotone`,
  `PaperLib.NumericalAnalysis.RealInterval.ofAntitone`,
  `PaperLib.NumericalAnalysis.RealInterval.ofAntitone_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.ofAntitone_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_ofAntitone`,
  `PaperLib.NumericalAnalysis.RealInterval.max`,
  `PaperLib.NumericalAnalysis.RealInterval.max_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.max_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_max`,
  `PaperLib.NumericalAnalysis.RealInterval.wid_max_le`,
  `PaperLib.NumericalAnalysis.RealInterval.min`,
  `PaperLib.NumericalAnalysis.RealInterval.min_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.min_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_min`,
  `PaperLib.NumericalAnalysis.RealInterval.wid_min_le`,
  `PaperLib.NumericalAnalysis.RealInterval.exp`,
  `PaperLib.NumericalAnalysis.RealInterval.exp_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.exp_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_exp`,
  `PaperLib.NumericalAnalysis.RealInterval.sigmoid`,
  `PaperLib.NumericalAnalysis.RealInterval.sigmoid_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.sigmoid_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_sigmoid`,
  `PaperLib.NumericalAnalysis.RealInterval.tanh`,
  `PaperLib.NumericalAnalysis.RealInterval.tanh_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.tanh_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_tanh`,
  `PaperLib.NumericalAnalysis.RealInterval.relu`,
  `PaperLib.NumericalAnalysis.RealInterval.relu_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.relu_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_relu`,
  `PaperLib.NumericalAnalysis.RealInterval.wid_relu_le`,
  `PaperLib.NumericalAnalysis.RealInterval.hardTanh`,
  `PaperLib.NumericalAnalysis.RealInterval.hardTanh_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.hardTanh_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_hardTanh`,
  `PaperLib.NumericalAnalysis.RealInterval.wid_hardTanh_le`,
  `PaperLib.NumericalAnalysis.RealInterval.logLog`,
  `PaperLib.NumericalAnalysis.RealInterval.logLog_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.logLog_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_logLog`,
  `PaperLib.NumericalAnalysis.RealInterval.swish`,
  `PaperLib.NumericalAnalysis.RealInterval.swish_def`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_swish`,
  `PaperLib.NumericalAnalysis.RealInterval.gelu`,
  `PaperLib.NumericalAnalysis.RealInterval.gelu_def`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_gelu`.

## References

- R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*,
  Society for Industrial and Applied Mathematics (SIAM), Philadelphia, PA, 2009
  (`doi:10.1137/1.9780898717716`).
- D. Hendrycks and K. Gimpel, *Gaussian Error Linear Units (GELUs)*, 2016
  (`doi:10.48550/arxiv.1606.08415`).
- H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh, and L. Daniel, *Efficient Neural Network
  Robustness Certification with General Activation Functions* (CROWN), Advances in Neural
  Information Processing Systems (NeurIPS), 2018 (`doi:10.48550/arxiv.1811.00866`).
-/

public section

namespace PaperLib.NeuralNetwork

open _root_.NeuralNetwork (relu relu_def swish swish_def contDiff_swish neg_half_le_swish)

noncomputable section

/-- Monotonicity of `NeuralNetwork.relu` on `ℝ`. -/
theorem monotone_relu : Monotone relu := by
  intro x y hxy
  rw [relu_def, relu_def]
  exact max_le_max_right 0 hxy

/-! ### Hard Hyperbolic Tangent (`hardTanh`) -/

section HardTanh

/-- Hard hyperbolic tangent activation `hardTanh x = min 1 (max x (-1))`, clipping real inputs
to `[-1, 1]`. -/
@[expose] def hardTanh (x : ℝ) : ℝ := min 1 (max x (-1))

/-- Definitional characterization of `hardTanh`. -/
lemma hardTanh_def (x : ℝ) : hardTanh x = min 1 (max x (-1)) := rfl

/-- Upper bound `hardTanh x ≤ 1`. -/
theorem hardTanh_le_one (x : ℝ) : hardTanh x ≤ 1 :=
  min_le_left 1 (max x (-1))

/-- Lower bound `-1 ≤ hardTanh x`. -/
theorem neg_one_le_hardTanh (x : ℝ) : -1 ≤ hardTanh x :=
  le_min (by norm_num) (le_max_right x (-1))

/-- Range enclosure `hardTanh x ∈ [-1, 1]`. -/
theorem hardTanh_mem_Icc (x : ℝ) : hardTanh x ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨neg_one_le_hardTanh x, hardTanh_le_one x⟩

/-- Magnitude bound `|hardTanh x| ≤ 1`. -/
theorem abs_hardTanh_le_one (x : ℝ) : |hardTanh x| ≤ 1 :=
  abs_le.mpr (hardTanh_mem_Icc x)

/-- Monotonicity of `hardTanh` on `ℝ`. -/
theorem monotone_hardTanh : Monotone hardTanh :=
  fun _ _ hxy ↦ min_le_min_left 1 (max_le_max_right (-1) hxy)

/-- `hardTanh` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_hardTanh : LipschitzWith 1 hardTanh := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, hardTanh_def]
  have hmax : |max x (-1) - max y (-1)| ≤ |x - y| := abs_max_sub_max_le_abs x y (-1)
  have hmin : |min 1 (max x (-1)) - min 1 (max y (-1))| ≤ |max x (-1) - max y (-1)| := by
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add]
      rcases le_total 1 (max y (-1)) with hy1 | hy1
      · rw [min_eq_left hy1]
        linarith [min_le_left 1 (max x (-1)), abs_nonneg (max x (-1) - max y (-1))]
      · rw [min_eq_right hy1]
        linarith [min_le_right 1 (max x (-1)), le_abs_self (max x (-1) - max y (-1))]
    · rw [sub_le_iff_le_add]
      rcases le_total 1 (max x (-1)) with hx1 | hx1
      · rw [min_eq_left hx1]
        linarith [min_le_left 1 (max y (-1)), abs_nonneg (max x (-1) - max y (-1))]
      · rw [min_eq_right hx1]
        linarith [min_le_right 1 (max y (-1)), neg_le_abs (max x (-1) - max y (-1))]
  exact le_trans hmin hmax

/-- Continuity of `hardTanh` on `ℝ`. -/
theorem continuous_hardTanh : Continuous hardTanh :=
  lipschitzWith_hardTanh.continuous

/-- Exact two-ReLU representation `hardTanh x = relu (x + 1) - relu (x - 1) - 1`. -/
theorem hardTanh_eq_relu (x : ℝ) : hardTanh x = relu (x + 1) - relu (x - 1) - 1 := by
  rw [hardTanh_def, relu_def, relu_def]
  rcases le_total x (-1) with hx1 | hx1
  · have hx2 : x - 1 ≤ 0 := by linarith
    have hx3 : x + 1 ≤ 0 := by linarith
    rw [max_eq_right hx1, min_eq_right (by norm_num), max_eq_right hx3, max_eq_right hx2]
    ring
  · rw [max_eq_left hx1, max_eq_left (by linarith : 0 ≤ x + 1)]
    rcases le_total x 1 with hx2 | hx2
    · rw [min_eq_right hx2, max_eq_right (by linarith : x - 1 ≤ 0)]
      ring
    · rw [min_eq_left hx2, max_eq_left (by linarith : 0 ≤ x - 1)]
      ring

end HardTanh

/-! ### Complementary Log-Log Activation (`logLog`) -/

section LogLog

/-- Complementary log-log activation `logLog x = 1 - Real.exp (-Real.exp x)` valued in `(0, 1)`. -/
@[expose] def logLog (x : ℝ) : ℝ := 1 - Real.exp (-Real.exp x)

/-- Definitional characterization of `logLog`. -/
lemma logLog_def (x : ℝ) : logLog x = 1 - Real.exp (-Real.exp x) := rfl

/-- Strict positivity `0 < logLog x`. -/
theorem logLog_pos (x : ℝ) : 0 < logLog x := by
  rw [logLog_def, sub_pos]
  calc Real.exp (-Real.exp x)
      < Real.exp 0 := Real.exp_lt_exp.mpr (neg_neg_of_pos (Real.exp_pos x))
    _ = 1 := Real.exp_zero

/-- Strict upper bound `logLog x < 1`. -/
theorem logLog_lt_one (x : ℝ) : logLog x < 1 := by
  rw [logLog_def, sub_lt_self_iff]
  exact Real.exp_pos (-Real.exp x)

/-- Range enclosure `logLog x ∈ [0, 1]`. -/
theorem logLog_mem_Icc (x : ℝ) : logLog x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(logLog_pos x).le, (logLog_lt_one x).le⟩

/-- Strict monotonicity of `logLog` on `ℝ`. -/
theorem strictMono_logLog : StrictMono logLog := by
  intro x y hxy
  rw [logLog_def, logLog_def]
  exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr hxy))) 1

/-- Monotonicity of `logLog` on `ℝ`. -/
theorem monotone_logLog : Monotone logLog :=
  strictMono_logLog.monotone

/-- Continuity of `logLog` on `ℝ`. -/
theorem continuous_logLog : Continuous logLog :=
  continuous_const.sub (Real.continuous_exp.comp Real.continuous_exp.neg)

end LogLog

/-! ### Swish / SiLU Activation (`swish`) -/

section Swish

/-- Continuity of `swish` on `ℝ`. -/
theorem continuous_swish : Continuous swish :=
  (contDiff_swish (k := 0)).continuous

/-- Nonnegativity of `swish x` for `0 ≤ x`. -/
theorem swish_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ swish x := by
  rw [swish_def]
  exact mul_nonneg hx (Real.sigmoid_nonneg x)

/-- Upper bound `swish x ≤ x` for `0 ≤ x`. -/
theorem swish_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : swish x ≤ x := by
  rw [swish_def]
  exact mul_le_of_le_one_right hx (Real.sigmoid_le_one x)

/-- Global lower bound `-1 ≤ swish x` on `ℝ`. -/
theorem neg_one_le_swish (x : ℝ) : -1 ≤ swish x :=
  le_trans (by norm_num) (neg_half_le_swish x)

end Swish

/-! ### Gaussian Error Linear Unit (`gelu`) -/

section GELU

/-- Hendrycks–Gimpel tanh approximation of the Gaussian Error Linear Unit (GELU):
`(1 / 2) * x * (1 + Real.tanh (Real.sqrt (2 / Real.pi) *`
`(x + (44715 / 1000000) * x ^ 3)))`. -/
@[expose] def gelu (x : ℝ) : ℝ :=
  (1 / 2) * x * (1 + Real.tanh (Real.sqrt (2 / Real.pi) * (x + (44715 / 1000000) * x ^ 3)))

/-- Definitional characterization of `gelu`. -/
lemma gelu_def (x : ℝ) :
    gelu x =
      (1 / 2) * x *
        (1 + Real.tanh (Real.sqrt (2 / Real.pi) * (x + (44715 / 1000000) * x ^ 3))) :=
  rfl

/-- Continuity of `gelu` on `ℝ`. -/
theorem continuous_gelu : Continuous gelu := by
  have htanh : Continuous Real.tanh := by
    have hfun : Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'
  have hpoly : Continuous fun x : ℝ ↦
      Real.sqrt (2 / Real.pi) * (x + (44715 / 1000000) * x ^ 3) :=
    continuous_const.mul (continuous_id.add (continuous_const.mul (continuous_id.pow 3)))
  exact (continuous_const.mul continuous_id).mul (continuous_const.add (htanh.comp hpoly))

end GELU

/-! ### Two-Dimensional LSTM Activation Patterns -/

section LstmActivations

/-- Two-dimensional product activation `(x, y) ↦ σ₁ x * σ₂ y` occurring in LSTM cell-state
updates (e.g. `sigmoid x * tanh y`). -/
@[expose] def lstmProdAct (σ₁ σ₂ : ℝ → ℝ) (x y : ℝ) : ℝ := σ₁ x * σ₂ y

/-- Definitional characterization of `lstmProdAct`. -/
lemma lstmProdAct_def (σ₁ σ₂ : ℝ → ℝ) (x y : ℝ) :
    lstmProdAct σ₁ σ₂ x y = σ₁ x * σ₂ y := rfl

/-- Uniform unit bound `|lstmProdAct σ₁ σ₂ x y| ≤ 1` when `σ₁` maps into `[0, 1]` and `σ₂` maps
into `[-1, 1]`. -/
theorem abs_lstmProdAct_le_one {σ₁ σ₂ : ℝ → ℝ}
    (h₁ : ∀ t, σ₁ t ∈ Set.Icc (0 : ℝ) 1) (h₂ : ∀ t, σ₂ t ∈ Set.Icc (-1 : ℝ) 1) (x y : ℝ) :
    |lstmProdAct σ₁ σ₂ x y| ≤ 1 := by
  rw [lstmProdAct_def, abs_mul]
  have ha : |σ₁ x| ≤ 1 := by
    rw [abs_of_nonneg (h₁ x).1]
    exact (h₁ x).2
  calc
    |σ₁ x| * |σ₂ y| ≤ 1 * |σ₂ y| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    _ = |σ₂ y| := one_mul _
    _ ≤ 1 := abs_le.mpr (h₂ y)

/-- Joint continuity of `(x, y) ↦ lstmProdAct σ₁ σ₂ x y` when `σ₁` and `σ₂` are continuous. -/
theorem continuous_lstmProdAct {σ₁ σ₂ : ℝ → ℝ} (h₁ : Continuous σ₁) (h₂ : Continuous σ₂) :
    Continuous (Function.uncurry (lstmProdAct σ₁ σ₂)) :=
  (h₁.comp continuous_fst).mul (h₂.comp continuous_snd)

/-- Two-dimensional linear-gated product activation `(x, y) ↦ x * σ₁ y` occurring in LSTM
forget-gate products `c_{t-1} * f_t`. -/
@[expose] def lstmLinearProdAct (σ₁ : ℝ → ℝ) (x y : ℝ) : ℝ := x * σ₁ y

/-- Definitional characterization of `lstmLinearProdAct`. -/
lemma lstmLinearProdAct_def (σ₁ : ℝ → ℝ) (x y : ℝ) :
    lstmLinearProdAct σ₁ x y = x * σ₁ y := rfl

/-- Linear magnitude bound `|lstmLinearProdAct σ₁ x y| ≤ |x|` when `σ₁` maps into `[0, 1]`. -/
theorem abs_lstmLinearProdAct_le {σ₁ : ℝ → ℝ}
    (h₁ : ∀ t, σ₁ t ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) :
    |lstmLinearProdAct σ₁ x y| ≤ |x| := by
  rw [lstmLinearProdAct_def, abs_mul, abs_of_nonneg (h₁ y).1]
  exact mul_le_of_le_one_right (abs_nonneg x) (h₁ y).2

/-- Joint continuity of `(x, y) ↦ lstmLinearProdAct σ₁ x y` when `σ₁` is continuous. -/
theorem continuous_lstmLinearProdAct {σ₁ : ℝ → ℝ} (h₁ : Continuous σ₁) :
    Continuous (Function.uncurry (lstmLinearProdAct σ₁)) :=
  continuous_fst.mul (h₁.comp continuous_snd)

end LstmActivations

end

end PaperLib.NeuralNetwork

/-! ### Monotone and Elementary Real Interval Extensions -/

namespace PaperLib.NumericalAnalysis.RealInterval

open _root_.NumericalAnalysis (RealInterval)
open _root_.NumericalAnalysis.RealInterval

noncomputable section

/-! #### Generic Monotone and Antitone Lifters -/

/-- Interval extension of a function `f : ℝ → ℝ` monotone on `Set.Icc I.lo I.hi`, mapping
`[I.lo, I.hi]` to `[f I.lo, f I.hi]`. -/
@[expose] def ofMonotoneOn (f : ℝ → ℝ) (I : RealInterval)
    (hf : MonotoneOn f (Set.Icc I.lo I.hi)) : RealInterval :=
  ⟨f I.lo, f I.hi, hf (Set.left_mem_Icc.mpr I.le) (Set.right_mem_Icc.mpr I.le) I.le⟩

@[simp, grind =] lemma ofMonotoneOn_lo (f : ℝ → ℝ) (I : RealInterval)
    (hf : MonotoneOn f (Set.Icc I.lo I.hi)) : (ofMonotoneOn f I hf).lo = f I.lo := rfl

@[simp, grind =] lemma ofMonotoneOn_hi (f : ℝ → ℝ) (I : RealInterval)
    (hf : MonotoneOn f (Set.Icc I.lo I.hi)) : (ofMonotoneOn f I hf).hi = f I.hi := rfl

/-- Soundness of the interval-local monotone lifter `ofMonotoneOn`. -/
theorem mem_ofMonotoneOn {f : ℝ → ℝ} {I : RealInterval}
    (hf : MonotoneOn f (Set.Icc I.lo I.hi)) {x : ℝ} (hx : I.mem x) :
    (ofMonotoneOn f I hf).mem (f x) := by
  rw [mem_def, ofMonotoneOn_lo, ofMonotoneOn_hi]
  have hxIcc : x ∈ Set.Icc I.lo I.hi := hx
  exact ⟨hf (Set.left_mem_Icc.mpr I.le) hxIcc hx.1,
    hf hxIcc (Set.right_mem_Icc.mpr I.le) hx.2⟩

/-- Interval extension of a function `f : ℝ → ℝ` antitone on `Set.Icc I.lo I.hi`, mapping
`[I.lo, I.hi]` to `[f I.hi, f I.lo]`. -/
@[expose] def ofAntitoneOn (f : ℝ → ℝ) (I : RealInterval)
    (hf : AntitoneOn f (Set.Icc I.lo I.hi)) : RealInterval :=
  ⟨f I.hi, f I.lo, hf (Set.left_mem_Icc.mpr I.le) (Set.right_mem_Icc.mpr I.le) I.le⟩

@[simp, grind =] lemma ofAntitoneOn_lo (f : ℝ → ℝ) (I : RealInterval)
    (hf : AntitoneOn f (Set.Icc I.lo I.hi)) : (ofAntitoneOn f I hf).lo = f I.hi := rfl

@[simp, grind =] lemma ofAntitoneOn_hi (f : ℝ → ℝ) (I : RealInterval)
    (hf : AntitoneOn f (Set.Icc I.lo I.hi)) : (ofAntitoneOn f I hf).hi = f I.lo := rfl

/-- Soundness of the interval-local antitone lifter `ofAntitoneOn`. -/
theorem mem_ofAntitoneOn {f : ℝ → ℝ} {I : RealInterval}
    (hf : AntitoneOn f (Set.Icc I.lo I.hi)) {x : ℝ} (hx : I.mem x) :
    (ofAntitoneOn f I hf).mem (f x) := by
  rw [mem_def, ofAntitoneOn_lo, ofAntitoneOn_hi]
  have hxIcc : x ∈ Set.Icc I.lo I.hi := hx
  exact ⟨hf hxIcc (Set.right_mem_Icc.mpr I.le) hx.2,
    hf (Set.left_mem_Icc.mpr I.le) hxIcc hx.1⟩

/-- Interval extension of a monotone function `f : ℝ → ℝ`, mapping `[a, b]` to `[f a, f b]`. -/
@[expose] def ofMonotone (f : ℝ → ℝ) (hf : Monotone f) (I : RealInterval) : RealInterval :=
  ofMonotoneOn f I (hf.monotoneOn (Set.Icc I.lo I.hi))

@[simp, grind =] lemma ofMonotone_lo (f : ℝ → ℝ) (hf : Monotone f) (I : RealInterval) :
    (ofMonotone f hf I).lo = f I.lo := rfl

@[simp, grind =] lemma ofMonotone_hi (f : ℝ → ℝ) (hf : Monotone f) (I : RealInterval) :
    (ofMonotone f hf I).hi = f I.hi := rfl

/-- Soundness of the monotone interval lifter `ofMonotone`. -/
theorem mem_ofMonotone {f : ℝ → ℝ} (hf : Monotone f) {I : RealInterval} {x : ℝ}
    (hx : I.mem x) : (ofMonotone f hf I).mem (f x) :=
  mem_ofMonotoneOn (hf.monotoneOn _) hx

/-- Interval extension of an antitone function `f : ℝ → ℝ`, mapping `[a, b]` to `[f b, f a]`. -/
@[expose] def ofAntitone (f : ℝ → ℝ) (hf : Antitone f) (I : RealInterval) : RealInterval :=
  ofAntitoneOn f I (hf.antitoneOn (Set.Icc I.lo I.hi))

@[simp, grind =] lemma ofAntitone_lo (f : ℝ → ℝ) (hf : Antitone f) (I : RealInterval) :
    (ofAntitone f hf I).lo = f I.hi := rfl

@[simp, grind =] lemma ofAntitone_hi (f : ℝ → ℝ) (hf : Antitone f) (I : RealInterval) :
    (ofAntitone f hf I).hi = f I.lo := rfl

/-- Soundness of the antitone interval lifter `ofAntitone`. -/
theorem mem_ofAntitone {f : ℝ → ℝ} (hf : Antitone f) {I : RealInterval} {x : ℝ}
    (hx : I.mem x) : (ofAntitone f hf I).mem (f x) :=
  mem_ofAntitoneOn (hf.antitoneOn _) hx

private lemma wid_ofMonotone_lipschitz_le {f : ℝ → ℝ} (hf : Monotone f)
    (hLip : LipschitzWith 1 f) (I : RealInterval) :
    (ofMonotone f hf I).wid ≤ I.wid := by
  rw [wid_def, wid_def, ofMonotone_lo, ofMonotone_hi]
  have h1 : f I.hi - f I.lo ≤ dist (f I.hi) (f I.lo) := by
    rw [Real.dist_eq]
    exact le_abs_self _
  have h2 : dist (f I.hi) (f I.lo) ≤ I.hi - I.lo := by
    have hd := lipschitzWith_iff_dist_le_mul.mp hLip I.hi I.lo
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr I.le)] at hd
    exact hd
  exact le_trans h1 h2

/-! #### Pointwise Interval Extrema (`max` and `min`) -/

/-- Pointwise maximum `[max I.lo J.lo, max I.hi J.hi]` of two real intervals. -/
@[expose] def max (I J : RealInterval) : RealInterval :=
  ⟨Max.max I.lo J.lo, Max.max I.hi J.hi, max_le_max I.le J.le⟩

@[simp, grind =] lemma max_lo (I J : RealInterval) : (max I J).lo = Max.max I.lo J.lo := rfl

@[simp, grind =] lemma max_hi (I J : RealInterval) : (max I J).hi = Max.max I.hi J.hi := rfl

/-- Soundness of real interval maximum. -/
theorem mem_max {I J : RealInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (max I J).mem (Max.max x y) := by
  rw [mem_def, max_lo, max_hi]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

/-- Width bound `(max I J).wid ≤ max I.wid J.wid` for real interval maximum. -/
theorem wid_max_le (I J : RealInterval) : (max I J).wid ≤ Max.max I.wid J.wid := by
  rw [wid_def, wid_def, wid_def, max_lo, max_hi, sub_le_iff_le_add, max_le_iff]
  constructor
  · linarith [le_max_left I.lo J.lo, le_max_left (I.hi - I.lo) (J.hi - J.lo)]
  · linarith [le_max_right I.lo J.lo, le_max_right (I.hi - I.lo) (J.hi - J.lo)]

/-- Pointwise minimum `[min I.lo J.lo, min I.hi J.hi]` of two real intervals. -/
@[expose] def min (I J : RealInterval) : RealInterval :=
  ⟨Min.min I.lo J.lo, Min.min I.hi J.hi, min_le_min I.le J.le⟩

@[simp, grind =] lemma min_lo (I J : RealInterval) : (min I J).lo = Min.min I.lo J.lo := rfl

@[simp, grind =] lemma min_hi (I J : RealInterval) : (min I J).hi = Min.min I.hi J.hi := rfl

/-- Soundness of real interval minimum. -/
theorem mem_min {I J : RealInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (min I J).mem (Min.min x y) := by
  rw [mem_def, min_lo, min_hi]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

/-- Width bound `(min I J).wid ≤ max I.wid J.wid` for real interval minimum. -/
theorem wid_min_le (I J : RealInterval) : (min I J).wid ≤ Max.max I.wid J.wid := by
  rw [wid_def, wid_def, wid_def, min_lo, min_hi, sub_le_iff_le_add, ← sub_le_iff_le_add',
    le_min_iff]
  constructor
  · linarith [min_le_left I.hi J.hi, le_max_left (I.hi - I.lo) (J.hi - J.lo)]
  · linarith [min_le_right I.hi J.hi, le_max_right (I.hi - I.lo) (J.hi - J.lo)]

/-! #### Monotone Activation Interval Extensions -/

/-- Interval extension of `Real.exp`. -/
@[expose] def exp (I : RealInterval) : RealInterval :=
  ofMonotone Real.exp Real.exp_monotone I

@[simp, grind =] lemma exp_lo (I : RealInterval) : (exp I).lo = Real.exp I.lo := rfl

@[simp, grind =] lemma exp_hi (I : RealInterval) : (exp I).hi = Real.exp I.hi := rfl

/-- Soundness of real interval exponential. -/
theorem mem_exp {I : RealInterval} {x : ℝ} (hx : I.mem x) : (exp I).mem (Real.exp x) :=
  mem_ofMonotone Real.exp_monotone hx

/-- Interval extension of `Real.sigmoid`. -/
@[expose] def sigmoid (I : RealInterval) : RealInterval :=
  ofMonotone Real.sigmoid Real.sigmoid_monotone I

@[simp, grind =] lemma sigmoid_lo (I : RealInterval) : (sigmoid I).lo = Real.sigmoid I.lo := rfl

@[simp, grind =] lemma sigmoid_hi (I : RealInterval) : (sigmoid I).hi = Real.sigmoid I.hi := rfl

/-- Soundness of real interval logistic sigmoid. -/
theorem mem_sigmoid {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (sigmoid I).mem (Real.sigmoid x) :=
  mem_ofMonotone Real.sigmoid_monotone hx

/-- Interval extension of `Real.tanh`. -/
@[expose] def tanh (I : RealInterval) : RealInterval :=
  ofMonotone Real.tanh (by exact Real.tanh_strictMono.monotone) I

@[simp, grind =] lemma tanh_lo (I : RealInterval) : (tanh I).lo = Real.tanh I.lo := rfl

@[simp, grind =] lemma tanh_hi (I : RealInterval) : (tanh I).hi = Real.tanh I.hi := rfl

/-- Soundness of real interval hyperbolic tangent. -/
theorem mem_tanh {I : RealInterval} {x : ℝ} (hx : I.mem x) : (tanh I).mem (Real.tanh x) :=
  mem_ofMonotone Real.tanh_strictMono.monotone hx

/-- Interval extension of `NeuralNetwork.relu`. -/
@[expose] def relu (I : RealInterval) : RealInterval :=
  ofMonotone _root_.NeuralNetwork.relu PaperLib.NeuralNetwork.monotone_relu I

@[simp, grind =] lemma relu_lo (I : RealInterval) :
    (relu I).lo = _root_.NeuralNetwork.relu I.lo := rfl

@[simp, grind =] lemma relu_hi (I : RealInterval) :
    (relu I).hi = _root_.NeuralNetwork.relu I.hi := rfl

/-- Soundness of real interval ReLU. -/
theorem mem_relu {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (relu I).mem (_root_.NeuralNetwork.relu x) :=
  mem_ofMonotone PaperLib.NeuralNetwork.monotone_relu hx

/-- Width non-expansion `(relu I).wid ≤ I.wid` for real interval ReLU. -/
theorem wid_relu_le (I : RealInterval) : (relu I).wid ≤ I.wid :=
  wid_ofMonotone_lipschitz_le PaperLib.NeuralNetwork.monotone_relu
    _root_.NeuralNetwork.lipschitzWith_relu I

/-- Interval extension of `PaperLib.NeuralNetwork.hardTanh`. -/
@[expose] def hardTanh (I : RealInterval) : RealInterval :=
  ofMonotone PaperLib.NeuralNetwork.hardTanh PaperLib.NeuralNetwork.monotone_hardTanh I

@[simp, grind =] lemma hardTanh_lo (I : RealInterval) :
    (hardTanh I).lo = PaperLib.NeuralNetwork.hardTanh I.lo := rfl

@[simp, grind =] lemma hardTanh_hi (I : RealInterval) :
    (hardTanh I).hi = PaperLib.NeuralNetwork.hardTanh I.hi := rfl

/-- Soundness of real interval hard-tanh. -/
theorem mem_hardTanh {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (hardTanh I).mem (PaperLib.NeuralNetwork.hardTanh x) :=
  mem_ofMonotone PaperLib.NeuralNetwork.monotone_hardTanh hx

/-- Width non-expansion `(hardTanh I).wid ≤ I.wid` for real interval hard-tanh. -/
theorem wid_hardTanh_le (I : RealInterval) : (hardTanh I).wid ≤ I.wid :=
  wid_ofMonotone_lipschitz_le PaperLib.NeuralNetwork.monotone_hardTanh
    PaperLib.NeuralNetwork.lipschitzWith_hardTanh I

/-- Interval extension of `PaperLib.NeuralNetwork.logLog`. -/
@[expose] def logLog (I : RealInterval) : RealInterval :=
  ofMonotone PaperLib.NeuralNetwork.logLog PaperLib.NeuralNetwork.monotone_logLog I

@[simp, grind =] lemma logLog_lo (I : RealInterval) :
    (logLog I).lo = PaperLib.NeuralNetwork.logLog I.lo := rfl

@[simp, grind =] lemma logLog_hi (I : RealInterval) :
    (logLog I).hi = PaperLib.NeuralNetwork.logLog I.hi := rfl

/-- Soundness of real interval complementary log-log. -/
theorem mem_logLog {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (logLog I).mem (PaperLib.NeuralNetwork.logLog x) :=
  mem_ofMonotone PaperLib.NeuralNetwork.monotone_logLog hx

/-! #### Composite Activation Interval Extensions (`swish` and `gelu`) -/

/-- Interval extension of `NeuralNetwork.swish` via interval multiplication `I * sigmoid(I)`. -/
@[expose] def swish (I : RealInterval) : RealInterval := I.mul (sigmoid I)

/-- Definitional characterization of `swish I`. -/
lemma swish_def (I : RealInterval) : swish I = I.mul (sigmoid I) := rfl

/-- Soundness of real interval Swish enclosure. -/
theorem mem_swish {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (swish I).mem (_root_.NeuralNetwork.swish x) := by
  rw [swish_def, _root_.NeuralNetwork.swish_def]
  exact mem_mul hx (mem_sigmoid hx)

/-- Interval extension of `PaperLib.NeuralNetwork.gelu` built compositionally from interval
arithmetic and `PaperLib.NumericalAnalysis.RealInterval.tanh`. -/
@[expose] def gelu (I : RealInterval) : RealInterval :=
  let poly := I.add (smul (44715 / 1000000) (I.mul I.sq))
  let inner := smul (Real.sqrt (2 / Real.pi)) poly
  (smul (1 / 2) I).mul ((singleton 1).add (tanh inner))

/-- Definitional characterization of `gelu I`. -/
lemma gelu_def (I : RealInterval) :
    gelu I =
      (smul (1 / 2) I).mul
        ((singleton 1).add (tanh (smul (Real.sqrt (2 / Real.pi))
          (I.add (smul (44715 / 1000000) (I.mul I.sq)))))) :=
  rfl

/-- Soundness of real interval GELU enclosure. -/
theorem mem_gelu {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (gelu I).mem (PaperLib.NeuralNetwork.gelu x) := by
  rw [gelu_def, PaperLib.NeuralNetwork.gelu_def]
  set poly := I.add (smul (44715 / 1000000) (I.mul I.sq))
  set inner := smul (Real.sqrt (2 / Real.pi)) poly
  have hcube : (I.mul I.sq).mem (x ^ 3) := by
    have hx3 : x ^ 3 = x * x ^ 2 := by ring
    rw [hx3]
    exact mem_mul hx (mem_sq hx)
  have hpoly : poly.mem (x + (44715 / 1000000) * x ^ 3) := mem_add hx (mem_smul hcube)
  have htanh : (tanh inner).mem
      (Real.tanh (Real.sqrt (2 / Real.pi) * (x + (44715 / 1000000) * x ^ 3))) :=
    mem_tanh (mem_smul hpoly)
  exact mem_mul (mem_smul hx) (mem_add ((mem_singleton 1 1).mpr rfl) htanh)

/-! #### Concrete Positive and Negative Enclosure Witnesses -/

private lemma not_mem_of_lt_lo {I : RealInterval} {x : ℝ} (h : x < I.lo) : ¬ I.mem x :=
  fun hx ↦ by linarith [hx.1]

private lemma not_mem_of_hi_lt {I : RealInterval} {x : ℝ} (h : I.hi < x) : ¬ I.mem x :=
  fun hx ↦ by linarith [hx.2]

/-- Concrete positive enclosures, local monotonicity on `[0, 2]` (where `x ↦ x ^ 2` is monotone
despite not being globally monotone on `ℝ`), and strict exclusions on `unitInterval = [-1, 1]`
across the elementary interval extensions. -/
private theorem exists_interval_enclosure_witnesses :
    (∃ (Ipos : RealInterval) (hsq : MonotoneOn (fun y : ℝ ↦ y ^ 2) (Set.Icc Ipos.lo Ipos.hi)),
      Ipos = ⟨0, 2, by norm_num⟩ ∧
      ¬ Monotone (fun y : ℝ ↦ y ^ 2) ∧
      (∀ y, Ipos.mem y → (ofMonotoneOn (fun t : ℝ ↦ t ^ 2) Ipos hsq).mem (y ^ 2)) ∧
      ofMonotoneOn (fun t : ℝ ↦ t ^ 2) Ipos hsq = ⟨0, 4, by norm_num⟩) ∧
    (∃ x : ℝ, unitInterval.mem x ∧
      (max unitInterval (singleton 0)).mem (Max.max x 0) ∧
      (min unitInterval (singleton 0)).mem (Min.min x 0) ∧
      (relu unitInterval).mem (_root_.NeuralNetwork.relu x) ∧
      (hardTanh unitInterval).mem (PaperLib.NeuralNetwork.hardTanh x) ∧
      (sigmoid unitInterval).mem (Real.sigmoid x) ∧
      (tanh unitInterval).mem (Real.tanh x) ∧
      (exp unitInterval).mem (Real.exp x) ∧
      (logLog unitInterval).mem (PaperLib.NeuralNetwork.logLog x) ∧
      (swish unitInterval).mem (_root_.NeuralNetwork.swish x) ∧
      (gelu unitInterval).mem (PaperLib.NeuralNetwork.gelu x)) ∧
      ¬ (max unitInterval (singleton 0)).mem (-1 / 2) ∧
      ¬ (min unitInterval (singleton 0)).mem (1 / 2) ∧
      (¬ (relu unitInterval).mem (-1) ∧ ¬ (relu unitInterval).mem 2) ∧
      (¬ (hardTanh unitInterval).mem (-2) ∧ ¬ (hardTanh unitInterval).mem 2) ∧
      (¬ (sigmoid unitInterval).mem 0 ∧
        ¬ (sigmoid unitInterval).mem 1) ∧
      (¬ (tanh unitInterval).mem (-1) ∧ ¬ (tanh unitInterval).mem 1) ∧
      ¬ (exp unitInterval).mem 0 ∧
      (¬ (logLog unitInterval).mem 0 ∧ ¬ (logLog unitInterval).mem 1) ∧
      (¬ (swish unitInterval).mem (-1) ∧ ¬ (swish unitInterval).mem 1) ∧
      (¬ (gelu unitInterval).mem (-1) ∧ ¬ (gelu unitInterval).mem 1) := by
  let Ipos : RealInterval := ⟨0, 2, by norm_num⟩
  have hsqMono : MonotoneOn (fun y : ℝ ↦ y ^ 2) (Set.Icc Ipos.lo Ipos.hi) := by
    intro a ha b _ hab
    have ha0 : 0 ≤ a := ha.1
    nlinarith
  have hsqNotGlobal : ¬ Monotone (fun y : ℝ ↦ y ^ 2) := by
    intro h
    have hle := h (by norm_num : (-1 : ℝ) ≤ 0)
    norm_num at hle
  have hsqEq : ofMonotoneOn (fun t : ℝ ↦ t ^ 2) Ipos hsqMono = ⟨0, 4, by norm_num⟩ := by
    ext <;> simp [ofMonotoneOn, Ipos]; norm_num
  have h0 : unitInterval.mem 0 := by rw [mem_unitInterval_iff]; norm_num
  have hs0 : (singleton 0).mem 0 := (mem_singleton 0 0).mpr rfl
  refine ⟨⟨Ipos, hsqMono, rfl, hsqNotGlobal, fun _ hy ↦ mem_ofMonotoneOn hsqMono hy, hsqEq⟩,
    ⟨0, h0, mem_max h0 hs0, mem_min h0 hs0, mem_relu h0, mem_hardTanh h0, mem_sigmoid h0,
    mem_tanh h0, mem_exp h0, mem_logLog h0, mem_swish h0, mem_gelu h0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_mem_of_lt_lo (by simp; norm_num)
  · exact not_mem_of_hi_lt (by simp)
  · exact ⟨not_mem_of_lt_lo (by simp [_root_.NeuralNetwork.relu_eq_zero_of_nonpos]),
      not_mem_of_hi_lt (by simp [_root_.NeuralNetwork.relu_eq_self_of_nonneg])⟩
  · exact ⟨not_mem_of_lt_lo (by simp [PaperLib.NeuralNetwork.hardTanh_def]),
      not_mem_of_hi_lt (by simp [PaperLib.NeuralNetwork.hardTanh_def])⟩
  · exact ⟨not_mem_of_lt_lo (by simpa using Real.sigmoid_pos (-1)),
      not_mem_of_hi_lt (by simpa using Real.sigmoid_lt_one 1)⟩
  · exact ⟨not_mem_of_lt_lo (by simpa using Real.neg_one_lt_tanh (-1)),
      not_mem_of_hi_lt (by simpa using Real.tanh_lt_one 1)⟩
  · exact not_mem_of_lt_lo (by simpa using Real.exp_pos (-1))
  · exact ⟨not_mem_of_lt_lo (by simpa using PaperLib.NeuralNetwork.logLog_pos (-1)),
      not_mem_of_hi_lt (by simpa using PaperLib.NeuralNetwork.logLog_lt_one 1)⟩
  · have hs1 : 0 < Real.sigmoid (-1) := Real.sigmoid_pos (-1)
    have hs12 : Real.sigmoid (-1) ≤ Real.sigmoid 1 := Real.sigmoid_monotone (by norm_num)
    have hs2 : Real.sigmoid 1 < 1 := Real.sigmoid_lt_one 1
    refine ⟨not_mem_of_lt_lo ?_, not_mem_of_hi_lt ?_⟩
    · rw [swish_def, mul_lo, sigmoid_lo, sigmoid_hi, unitInterval_lo, unitInterval_hi]
      have hlo : -Real.sigmoid 1 ≤
          Min.min (Min.min ((-1) * Real.sigmoid (-1)) ((-1) * Real.sigmoid 1))
            (Min.min (1 * Real.sigmoid (-1)) (1 * Real.sigmoid 1)) :=
        le_min (le_min (by nlinarith) (by nlinarith)) (le_min (by nlinarith) (by nlinarith))
      exact lt_of_lt_of_le (by linarith) hlo
    · rw [swish_def, mul_hi, sigmoid_lo, sigmoid_hi, unitInterval_lo, unitInterval_hi]
      have hhi :
          Max.max (Max.max ((-1) * Real.sigmoid (-1)) ((-1) * Real.sigmoid 1))
            (Max.max (1 * Real.sigmoid (-1)) (1 * Real.sigmoid 1)) ≤ Real.sigmoid 1 :=
        max_le (max_le (by nlinarith) (by nlinarith)) (max_le (by nlinarith) (by nlinarith))
      exact lt_of_le_of_lt hhi hs2
  · set inner := smul (Real.sqrt (2 / Real.pi))
      (unitInterval.add (smul (44715 / 1000000) (unitInterval.mul unitInterval.sq)))
    set F := (singleton 1).add (tanh inner)
    set H := smul (1 / 2) unitInterval
    have hFpos : 0 < F.lo := by
      rw [add_lo, singleton_lo, tanh_lo]; linarith [Real.neg_one_lt_tanh inner.lo]
    have hFle : F.lo ≤ F.hi := F.le
    have hFhi : F.hi < 2 := by
      rw [add_hi, singleton_hi, tanh_hi]; linarith [Real.tanh_lt_one inner.hi]
    have hHlo : H.lo = -1 / 2 := by
      rw [smul_lo_of_nonneg (by norm_num), unitInterval_lo]; norm_num
    have hHhi : H.hi = 1 / 2 := by
      rw [smul_hi_of_nonneg (by norm_num), unitInterval_hi]; norm_num
    refine ⟨not_mem_of_lt_lo ?_, not_mem_of_hi_lt ?_⟩
    · change -1 < (H.mul F).lo
      rw [mul_lo, hHlo, hHhi]
      have hlo : (-1 / 2 : ℝ) * F.hi ≤
          Min.min (Min.min ((-1 / 2 : ℝ) * F.lo) ((-1 / 2 : ℝ) * F.hi))
            (Min.min ((1 / 2 : ℝ) * F.lo) ((1 / 2 : ℝ) * F.hi)) :=
        le_min (le_min (by nlinarith) (by nlinarith)) (le_min (by nlinarith) (by nlinarith))
      exact lt_of_lt_of_le (by linarith) hlo
    · change (H.mul F).hi < 1
      rw [mul_hi, hHlo, hHhi]
      have hhi :
          Max.max (Max.max ((-1 / 2 : ℝ) * F.lo) ((-1 / 2 : ℝ) * F.hi))
            (Max.max ((1 / 2 : ℝ) * F.lo) ((1 / 2 : ℝ) * F.hi)) ≤ (1 / 2 : ℝ) * F.hi :=
        max_le (max_le (by nlinarith) (by nlinarith)) (max_le (by nlinarith) (by nlinarith))
      exact lt_of_le_of_lt hhi (by linarith)

end

end PaperLib.NumericalAnalysis.RealInterval
