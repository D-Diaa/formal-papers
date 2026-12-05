module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Tangent Calculus, Total Network Width, and Finite-Difference Gates

This module develops foundational calculus and architectural building blocks for smooth
`Real.tanh`-activated feedforward artificial neural networks (`NeuralNetwork.ANN`):

1. **Hyperbolic tangent higher-order calculus and Taylor remainder bounds (`namespace Real`)**:
   exponential quotient representation `Real.tanh_eq_exp_sub_div_exp_add`, Riccati first-derivative
   formula `1 - Real.tanh x ^ 2` and unit slope at `0`, second-derivative formula and strict
   negativity `iteratedDeriv 2 Real.tanh 1 < 0`, global bound `|iteratedDeriv 3 Real.tanh x| ≤ 2`,
   and quantitative cubic remainder bounds for first- and second-order finite differences.
2. **Total network width and bounded-architecture realization classes (`namespace NeuralNetwork`)**:
   `ANN.totalWidth`, structural bounds (`ANN.inDim_le_totalWidth`, `ANN.outDim_le_totalWidth`,
   `ANN.dimAt_le_totalWidth`, `ANN.maxHiddenWidth_le_totalWidth`, `ANN.totalWidth_single`,
   `ANN.totalWidth_cons`, `ANN.totalWidth_comp`), `tanhArchClass` and `tanhEuclidArchClass`,
   monotonicity, degeneracy, and sharp depth-one affine non-approximability of `x ↦ x ^ 2` in both
   supremum and `L^2([-1, 1])` norms.
3. **Depth-two identity and polarization multiplication gates and compact composition**:
   `idTanhANN` (`dims = [d, d, d]`, `totalWidth = d`) and `mulTanhANN` (`dims = [2, 4, 1]`,
   `totalWidth = 4`), their uniform convergence on compact cubes and closed balls as `h → 0+`, and
   the general compact-set uniform composition theorem `tendstoUniformlyOn_comp_of_closedBall`.

## Main declarations

- **Hyperbolic tangent calculus (`namespace Real` & `namespace NeuralNetwork`)**:
  `Real.tanh_eq_exp_sub_div_exp_add`, `NeuralNetwork.deriv_tanh_eq_one_sub_sq`,
  `Real.deriv_tanh_zero`, `Real.iteratedDeriv_two_tanh`,
  `Real.iteratedDeriv_two_tanh_one_lt_zero`, `Real.iteratedDeriv_two_tanh_one_ne_zero`,
  `Real.iteratedDeriv_three_tanh`, `Real.abs_iteratedDeriv_three_tanh_le_two`,
  `NeuralNetwork.abs_tanh_le_abs`, `Real.abs_tanh_sub_self_le_pow_three`,
  `Real.abs_tanh_symm_diff_sub_sq_le`.
- **Total width and architecture classes (`namespace NeuralNetwork`)**:
  `NeuralNetwork.ANNChain.totalWidth`, `NeuralNetwork.ANN.totalWidth`,
  `NeuralNetwork.ANN.inDim_le_totalWidth`, `NeuralNetwork.ANN.outDim_le_totalWidth`,
  `NeuralNetwork.ANN.dimAt_le_totalWidth`, `NeuralNetwork.ANN.maxHiddenWidth_le_totalWidth`,
  `NeuralNetwork.ANN.totalWidth_single`, `NeuralNetwork.ANN.totalWidth_cons`,
  `NeuralNetwork.ANN.totalWidth_comp`, `NeuralNetwork.tanhArchClass`,
  `NeuralNetwork.tanhEuclidArchClass`, `NeuralNetwork.tanhArchClass_mono`,
  `NeuralNetwork.tanhArchClass_zero_depth`, `NeuralNetwork.tanhArchClass_eq_empty_of_lt_max`,
  `NeuralNetwork.exists_norm_sub_sq_ge_half_of_mem_tanhArchClass_one`,
  `NeuralNetwork.not_approx_sq_of_mem_tanhArchClass_one`,
  `NeuralNetwork.integral_sq_sub_sq_ge_of_mem_tanhArchClass_one`,
  `NeuralNetwork.l2_error_sq_ge_of_mem_tanhArchClass_one`.
- **Finite-difference gates and uniform composition (`namespace NeuralNetwork`)**:
  `NeuralNetwork.tendstoUniformlyOn_tanh_div_id`, `NeuralNetwork.tanhSqDiff`,
  `NeuralNetwork.tendstoUniformlyOn_tanhSqDiff`, `NeuralNetwork.idTanhANN`,
  `NeuralNetwork.tendstoUniformlyOn_idTanhANN_pi`,
  `NeuralNetwork.tendstoUniformlyOn_idTanhANN_closedBall`, `NeuralNetwork.mulTanhANN`,
  `NeuralNetwork.tendstoUniformlyOn_mulTanhANN_pi`,
  `NeuralNetwork.tendstoUniformlyOn_mulTanhANN_closedBall`,
  `NeuralNetwork.tendstoUniformlyOn_comp_of_closedBall`,
  `NeuralNetwork.tendstoUniformlyOn_comp_closedBall`.
-/

public section

open scoped BigOperators Matrix Topology

/-! ### 1. Hyperbolic Tangent Higher-Order Calculus and Quantitative Taylor Bounds -/

namespace Real

/-- Exponential quotient representation of the real hyperbolic tangent:
`tanh x = (exp x - exp (-x)) / (exp x + exp (-x))`. -/
theorem tanh_eq_exp_sub_div_exp_add (x : ℝ) :
    Real.tanh x = (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
  Real.tanh_eq x

private theorem hasDerivAt_tanh_one_sub_sq (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x :=
  (Real.one_sub_tanh_sq x).symm ▸ Real.hasDerivAt_tanh x

private theorem deriv_tanh_eq_one_sub_sq (x : ℝ) :
    deriv Real.tanh x = 1 - Real.tanh x ^ 2 :=
  (hasDerivAt_tanh_one_sub_sq x).deriv

/-- At the origin, `Real.tanh` has unit derivative `deriv Real.tanh 0 = 1`. -/
theorem deriv_tanh_zero : deriv Real.tanh 0 = 1 := by
  rw [deriv_tanh_eq_one_sub_sq, tanh_zero]
  norm_num

private theorem hasDerivAt_deriv_tanh (x : ℝ) :
    HasDerivAt (deriv Real.tanh) (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
  have hfun : deriv Real.tanh = fun y ↦ 1 - Real.tanh y ^ 2 :=
    funext deriv_tanh_eq_one_sub_sq
  rw [hfun]
  convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_tanh_one_sub_sq x).pow 2) using 1
  ring

/-- Second derivative formula `iteratedDeriv 2 Real.tanh x = -2 * tanh x * (1 - tanh x ^ 2)`. -/
theorem iteratedDeriv_two_tanh (x : ℝ) :
    iteratedDeriv 2 Real.tanh x = -2 * Real.tanh x * (1 - Real.tanh x ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_tanh x).deriv

private lemma tanh_one_pos : 0 < Real.tanh 1 := by
  simpa using Real.tanh_strictMono zero_lt_one

/-- At `x = 1`, the second derivative `iteratedDeriv 2 Real.tanh 1` is strictly negative. -/
theorem iteratedDeriv_two_tanh_one_lt_zero : iteratedDeriv 2 Real.tanh 1 < 0 := by
  rw [iteratedDeriv_two_tanh]
  have h1 : 0 < Real.tanh 1 := tanh_one_pos
  have h2 : 0 < 1 - Real.tanh 1 ^ 2 := sub_pos.mpr (tanh_sq_lt_one 1)
  nlinarith

/-- Nonvanishing of the second derivative of `Real.tanh` at `x = 1`. -/
theorem iteratedDeriv_two_tanh_one_ne_zero : iteratedDeriv 2 Real.tanh 1 ≠ 0 :=
  iteratedDeriv_two_tanh_one_lt_zero.ne

private theorem hasDerivAt_iteratedDeriv_two_tanh (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 Real.tanh)
      ((-2 + 6 * Real.tanh x ^ 2) * (1 - Real.tanh x ^ 2)) x := by
  have hfun : iteratedDeriv 2 Real.tanh = fun y ↦ -2 * Real.tanh y + 2 * Real.tanh y ^ 3 := by
    ext y
    rw [iteratedDeriv_two_tanh]
    ring
  rw [hfun]
  have h1 := (hasDerivAt_tanh_one_sub_sq x).const_mul (-2 : ℝ)
  have h2 := ((hasDerivAt_tanh_one_sub_sq x).pow 3).const_mul (2 : ℝ)
  convert h1.add h2 using 1
  ring

/-- Third derivative formula
`iteratedDeriv 3 Real.tanh x = (-2 + 6 * tanh x ^ 2) * (1 - tanh x ^ 2)`. -/
theorem iteratedDeriv_three_tanh (x : ℝ) :
    iteratedDeriv 3 Real.tanh x = (-2 + 6 * Real.tanh x ^ 2) * (1 - Real.tanh x ^ 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_tanh x).deriv

/-- Global uniform bound `|iteratedDeriv 3 Real.tanh x| ≤ 2` on `ℝ`. -/
theorem abs_iteratedDeriv_three_tanh_le_two (x : ℝ) :
    |iteratedDeriv 3 Real.tanh x| ≤ 2 := by
  rw [iteratedDeriv_three_tanh, abs_le]
  set s : ℝ := Real.tanh x ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s < 1 := tanh_sq_lt_one x
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (3 * s - 2)]

private lemma abs_le_of_hasDerivAt_zero {g g' : ℝ → ℝ} {C t : ℝ} (h0 : g 0 = 0)
    (hd : ∀ s, HasDerivAt g (g' s) s) (hb : ∀ s, |s| ≤ |t| → |g' s| ≤ C) :
    |g t| ≤ C * |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
    have hbc : |g' c| ≤ C := hb c (abs_le.mpr
      ⟨by linarith [abs_of_neg ht, hc.1], by linarith [abs_of_neg ht, hc.2]⟩)
    rw [h0, zero_sub, eq_div_iff (by linarith : (0 : ℝ) - t ≠ 0)] at hslope
    calc |g t| = |-(g t)| := (abs_neg _).symm
      _ = |g' c| * |0 - t| := by rw [← hslope, abs_mul]
      _ ≤ C * |t| := by
          rw [zero_sub, abs_neg]
          exact mul_le_mul_of_nonneg_right hbc (abs_nonneg _)
  · simp [h0]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
    have hbc : |g' c| ≤ C := hb c (abs_le.mpr
      ⟨by linarith [abs_of_pos ht, hc.1], by linarith [abs_of_pos ht, hc.2]⟩)
    rw [h0, sub_zero, eq_div_iff (by linarith : t - 0 ≠ 0), sub_zero] at hslope
    rw [← hslope, abs_mul]
    exact mul_le_mul_of_nonneg_right hbc (abs_nonneg _)

private theorem abs_tanh_le_abs (t : ℝ) : |Real.tanh t| ≤ |t| := by
  simpa using abs_le_of_hasDerivAt_zero (C := 1) tanh_zero hasDerivAt_tanh_one_sub_sq
    fun s _ ↦ abs_le.mpr ⟨by linarith [tanh_sq_lt_one s], by nlinarith [sq_nonneg (Real.tanh s)]⟩

/-- Quantitative cubic remainder bound `|Real.tanh t - t| ≤ |t| ^ 3` around `0`. -/
theorem abs_tanh_sub_self_le_pow_three (t : ℝ) : |Real.tanh t - t| ≤ |t| ^ 3 := by
  have hd : ∀ s, HasDerivAt (fun u ↦ Real.tanh u - u) (-(Real.tanh s ^ 2)) s := fun s ↦ by
    convert (hasDerivAt_tanh_one_sub_sq s).fun_sub (hasDerivAt_id' s) using 1
    ring
  have hb : ∀ s, |s| ≤ |t| → |-(Real.tanh s ^ 2)| ≤ |t| ^ 2 := fun s hs ↦ by
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    have h1 : Real.tanh s ^ 2 ≤ |s| ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_abs s) 2
    exact h1.trans (pow_le_pow_left₀ (abs_nonneg _) hs 2)
  have h := abs_le_of_hasDerivAt_zero (C := |t| ^ 2) (by simp) hd hb
  simpa [pow_succ] using h

private lemma hasDerivAt_one_add {g : ℝ → ℝ} {d u : ℝ} (hg : HasDerivAt g d (1 + u)) :
    HasDerivAt (fun r ↦ g (1 + r)) d u := by
  have h := hg.comp u ((hasDerivAt_id u).const_add 1)
  simpa only [Function.comp_def, mul_one, id_eq] using h

private lemma hasDerivAt_one_sub {g : ℝ → ℝ} {d u : ℝ} (hg : HasDerivAt g d (1 - u)) :
    HasDerivAt (fun r ↦ g (1 - r)) (-d) u := by
  have h := hg.comp u ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u))
  simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using h

/-- Quantitative cubic Taylor remainder bound around `x = 1` for the symmetric second difference of
`Real.tanh`: the uniform third-derivative bound `|iteratedDeriv 3 Real.tanh x| ≤ 2` yields
`|tanh(1 + t) + tanh(1 - t) - 2 tanh 1 - tanh''(1) t^2| ≤ 4 |t|^3` for all `t : ℝ`. -/
theorem abs_tanh_symm_diff_sub_sq_le (t : ℝ) :
    |Real.tanh (1 + t) + Real.tanh (1 - t) - 2 * Real.tanh 1 -
      iteratedDeriv 2 Real.tanh 1 * t ^ 2| ≤ 4 * |t| ^ 3 := by
  set κ : ℝ := iteratedDeriv 2 Real.tanh 1
  let φ₀ : ℝ → ℝ := fun u ↦ Real.tanh (1 + u) + Real.tanh (1 - u) - 2 * Real.tanh 1 - κ * u ^ 2
  let φ₁ : ℝ → ℝ := fun u ↦ deriv Real.tanh (1 + u) - deriv Real.tanh (1 - u) - 2 * κ * u
  let φ₂ : ℝ → ℝ := fun u ↦
    iteratedDeriv 2 Real.tanh (1 + u) + iteratedDeriv 2 Real.tanh (1 - u) - 2 * κ
  let φ₃ : ℝ → ℝ := fun u ↦
    iteratedDeriv 3 Real.tanh (1 + u) - iteratedDeriv 3 Real.tanh (1 - u)
  have hd₀ : ∀ u, HasDerivAt φ₀ (φ₁ u) u := fun u ↦ by
    have ha : HasDerivAt (fun r ↦ Real.tanh (1 + r)) (deriv Real.tanh (1 + u)) u := by
      rw [deriv_tanh_eq_one_sub_sq]
      exact hasDerivAt_one_add (hasDerivAt_tanh_one_sub_sq (1 + u))
    have hb : HasDerivAt (fun r ↦ Real.tanh (1 - r)) (-deriv Real.tanh (1 - u)) u := by
      rw [deriv_tanh_eq_one_sub_sq]
      exact hasDerivAt_one_sub (hasDerivAt_tanh_one_sub_sq (1 - u))
    have hc : HasDerivAt (fun r ↦ κ * r ^ 2) (2 * κ * u) u := by
      convert ((hasDerivAt_id' u).pow 2).const_mul κ using 1
      ring
    rw [show φ₁ u = deriv Real.tanh (1 + u) + -deriv Real.tanh (1 - u) - 0 - 2 * κ * u by
      dsimp only [φ₁]; ring]
    exact ((ha.fun_add hb).fun_sub (hasDerivAt_const u (2 * Real.tanh 1))).fun_sub hc
  have hd₁ : ∀ u, HasDerivAt φ₁ (φ₂ u) u := fun u ↦ by
    have ha : HasDerivAt (fun r ↦ deriv Real.tanh (1 + r))
        (iteratedDeriv 2 Real.tanh (1 + u)) u := by
      rw [iteratedDeriv_two_tanh]
      exact hasDerivAt_one_add (hasDerivAt_deriv_tanh (1 + u))
    have hb : HasDerivAt (fun r ↦ deriv Real.tanh (1 - r))
        (-iteratedDeriv 2 Real.tanh (1 - u)) u := by
      rw [iteratedDeriv_two_tanh]
      exact hasDerivAt_one_sub (hasDerivAt_deriv_tanh (1 - u))
    have hc : HasDerivAt (fun r ↦ 2 * κ * r) (2 * κ) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (2 * κ)
    simpa only [φ₂, sub_neg_eq_add] using ((ha.fun_sub hb).fun_sub hc)
  have hd₂ : ∀ u, HasDerivAt φ₂ (φ₃ u) u := fun u ↦ by
    have ha : HasDerivAt (fun r ↦ iteratedDeriv 2 Real.tanh (1 + r))
        (iteratedDeriv 3 Real.tanh (1 + u)) u := by
      rw [iteratedDeriv_three_tanh]
      exact hasDerivAt_one_add (hasDerivAt_iteratedDeriv_two_tanh (1 + u))
    have hb : HasDerivAt (fun r ↦ iteratedDeriv 2 Real.tanh (1 - r))
        (-iteratedDeriv 3 Real.tanh (1 - u)) u := by
      rw [iteratedDeriv_three_tanh]
      exact hasDerivAt_one_sub (hasDerivAt_iteratedDeriv_two_tanh (1 - u))
    rw [show φ₃ u = iteratedDeriv 3 Real.tanh (1 + u) + -iteratedDeriv 3 Real.tanh (1 - u) - 0 by
      dsimp only [φ₃]; ring]
    exact (ha.fun_add hb).fun_sub (hasDerivAt_const u (2 * κ))
  have hb₃ : ∀ u, |φ₃ u| ≤ 4 := fun u ↦
    (abs_sub _ _).trans (by
      linarith [abs_iteratedDeriv_three_tanh_le_two (1 + u),
        abs_iteratedDeriv_three_tanh_le_two (1 - u)])
  have hb₂ : ∀ u, |φ₂ u| ≤ 4 * |u| := fun u ↦
    abs_le_of_hasDerivAt_zero (C := 4) (by simp only [φ₂, κ, add_zero, sub_zero]; ring) hd₂
      fun s _ ↦ hb₃ s
  have hb₁ : ∀ u, |φ₁ u| ≤ 4 * |u| ^ 2 := fun u ↦ by
    have h := abs_le_of_hasDerivAt_zero (C := 4 * |u|)
      (by simp only [φ₁, add_zero, sub_zero, mul_zero]; ring) hd₁
      fun s hs ↦ (hb₂ s).trans (by linarith)
    simpa [pow_two, mul_assoc] using h
  have hb₀ := abs_le_of_hasDerivAt_zero (C := 4 * |t| ^ 2)
    (by simp only [φ₀, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]; ring) hd₀
    fun s hs ↦ (hb₁ s).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs 2) (by norm_num))
  simpa [φ₀, pow_succ, mul_assoc] using hb₀

end Real

/-! ### 2. Total Network Width and Bounded-Architecture Realization Classes -/

namespace NeuralNetwork

/-- Riccati formula `deriv Real.tanh x = 1 - Real.tanh x ^ 2`. -/
theorem deriv_tanh_eq_one_sub_sq (x : ℝ) : deriv Real.tanh x = 1 - Real.tanh x ^ 2 :=
  Real.deriv_tanh_eq_one_sub_sq x

/-- Global 1-Lipschitz bound at the origin: `|Real.tanh t| ≤ |t|` for every `t : ℝ`. -/
theorem abs_tanh_le_abs (t : ℝ) : |Real.tanh t| ≤ |t| :=
  Real.abs_tanh_le_abs t

private lemma foldr_max_zero_le_iff (l : List ℕ) (w : ℕ) :
    l.foldr max 0 ≤ w ↔ ∀ d ∈ l, d ≤ w := by
  induction l with
  | nil => simp
  | cons a tail ih => simp [ih]

private lemma le_foldr_max_zero_of_mem {l : List ℕ} {d : ℕ} (hd : d ∈ l) :
    d ≤ l.foldr max 0 :=
  (foldr_max_zero_le_iff l (l.foldr max 0)).mp le_rfl d hd

namespace ANNChain

/-- Maximum layer width `c.dims.foldr max 0` across all input, hidden, and output layers of an
`ANNChain`. -/
@[expose] def totalWidth {m n : ℕ} (c : ANNChain m n) : ℕ :=
  c.dims.foldr max 0

lemma totalWidth_def {m n : ℕ} (c : ANNChain m n) :
    c.totalWidth = c.dims.foldr max 0 := rfl

@[simp, grind =]
lemma totalWidth_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).totalWidth = max m n := by
  simp [totalWidth]

@[simp, grind =]
lemma totalWidth_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).totalWidth = max m tail.totalWidth :=
  rfl

@[simp, grind =]
lemma totalWidth_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n) :
    (c.cast hm hn).totalWidth = c.totalWidth := by
  subst hm; subst hn; rfl

end ANNChain

namespace ANN

/-- Total width `Φ.dims.foldr max 0` of a bundled artificial neural network `Φ`, equal to the
maximum width across all input, hidden, and output layers. -/
@[expose] def totalWidth (Φ : ANN) : ℕ :=
  Φ.dims.foldr max 0

lemma totalWidth_def (Φ : ANN) : Φ.totalWidth = Φ.dims.foldr max 0 := rfl

@[simp, grind =]
lemma totalWidth_mk (m n : ℕ) (c : ANNChain m n) :
    (ANN.mk m n c).totalWidth = c.totalWidth := rfl

/-- Upper-bound characterization of `ANN.totalWidth` in terms of `Φ.dims`. -/
theorem totalWidth_le_iff (Φ : ANN) {w : ℕ} :
    Φ.totalWidth ≤ w ↔ ∀ d ∈ Φ.dims, d ≤ w :=
  foldr_max_zero_le_iff Φ.dims w

/-- Every entry of `Φ.dims` is bounded above by `Φ.totalWidth`. -/
theorem mem_dims_le_totalWidth {Φ : ANN} {d : ℕ} (hd : d ∈ Φ.dims) :
    d ≤ Φ.totalWidth :=
  le_foldr_max_zero_of_mem hd

/-- Every level-`k` dimension `Φ.dimAt k` is bounded above by `Φ.totalWidth`. -/
theorem dimAt_le_totalWidth (Φ : ANN) (k : ℕ) : Φ.dimAt k ≤ Φ.totalWidth := by
  by_cases hk : k ≤ Φ.length
  · refine mem_dims_le_totalWidth ?_
    rw [dims_eq_ofFn_dimAt, List.mem_ofFn]
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
  · rw [dimAt_eq_zero_of_gt Φ (not_le.mp hk)]
    exact Nat.zero_le _

/-- Upper-bound characterization of `ANN.totalWidth` in terms of `Φ.dimAt`. -/
theorem totalWidth_le_iff_dimAt (Φ : ANN) {w : ℕ} :
    Φ.totalWidth ≤ w ↔ ∀ k ≤ Φ.length, Φ.dimAt k ≤ w := by
  rw [totalWidth_le_iff, dims_eq_ofFn_dimAt]
  constructor
  · intro h k hk
    exact h (Φ.dimAt k) (List.mem_ofFn.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩)
  · intro h d hd
    rcases List.mem_ofFn.mp hd with ⟨⟨k, hk⟩, rfl⟩
    exact h k (Nat.le_of_lt_succ hk)

/-- The input dimension `Φ.inDim` is at most `Φ.totalWidth`. -/
theorem inDim_le_totalWidth (Φ : ANN) : Φ.inDim ≤ Φ.totalWidth := by
  rw [← Φ.dimAt_zero]
  exact Φ.dimAt_le_totalWidth 0

/-- The output dimension `Φ.outDim` is at most `Φ.totalWidth`. -/
theorem outDim_le_totalWidth (Φ : ANN) : Φ.outDim ≤ Φ.totalWidth := by
  rw [← Φ.dimAt_length]
  exact Φ.dimAt_le_totalWidth Φ.length

/-- The maximum hidden width `Φ.maxHiddenWidth` is at most `Φ.totalWidth`. -/
theorem maxHiddenWidth_le_totalWidth (Φ : ANN) : Φ.maxHiddenWidth ≤ Φ.totalWidth := by
  rw [maxHiddenWidth_le_iff]
  intro k _ _
  exact Φ.dimAt_le_totalWidth k

/-- Total width of a single-layer ANN `single L` equals `max m n`. -/
@[simp, grind =]
theorem totalWidth_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).totalWidth = max m n := by
  simp [totalWidth]

@[simp, grind =]
lemma totalWidth_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) :
    (affineANN W B).totalWidth = max n m :=
  totalWidth_single ⟨W, B⟩

@[simp, grind =]
lemma totalWidth_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).totalWidth = max n m :=
  totalWidth_single ⟨W, 0⟩

@[simp, grind =]
lemma totalWidth_vectorANN {n : ℕ} (B : Fin n → ℝ) :
    (vectorANN B).totalWidth = n := by
  rw [vectorANN_def, totalWidth_affineANN, max_self]

/-- Total width of a prepended chain `ANNChain.cons head tail`. -/
@[simp, grind =]
theorem totalWidth_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (ANN.mk m n (ANNChain.cons head tail)).totalWidth = max m (ANN.mk k n tail).totalWidth :=
  rfl

/-- Equal dimension tuples imply equal total widths. -/
theorem totalWidth_eq_of_dims_eq {Φ₁ Φ₂ : ANN} (h : Φ₁.dims = Φ₂.dims) :
    Φ₁.totalWidth = Φ₂.totalWidth := by
  rw [totalWidth_def, totalWidth_def, h]

/-- Total width of a serial composition `Φ₂.comp Φ₁ h` is at most
`max Φ₁.totalWidth Φ₂.totalWidth`. -/
theorem totalWidth_comp (Φ₂ Φ₁ : ANN) (h : Φ₂.inDim = Φ₁.outDim) :
    (Φ₂.comp Φ₁ h).totalWidth ≤ max Φ₁.totalWidth Φ₂.totalWidth := by
  rw [totalWidth_le_iff, dims_comp]
  intro d hd
  rcases List.mem_append.mp hd with hd₁ | hd₂
  · exact (mem_dims_le_totalWidth (List.dropLast_subset _ hd₁)).trans (le_max_left _ _)
  · exact (mem_dims_le_totalWidth (List.tail_subset _ hd₂)).trans (le_max_right _ _)

end ANN

/-! #### Bounded-Architecture `Real.tanh` Realization Classes and Depth-One Obstruction -/

/-- Class of maps `(Fin m → ℝ) → (Fin k → ℝ)` realized under `Real.tanh` by feedforward networks
`Φ : ANN` with `Φ.inDim = m`, `Φ.outDim = k`, `Φ.length ≤ D`, and `Φ.totalWidth ≤ H`. -/
@[expose] def tanhArchClass (D H m k : ℕ) : Set ((Fin m → ℝ) → (Fin k → ℝ)) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = k),
    Φ.length ≤ D ∧ Φ.totalWidth ≤ H ∧ f = Φ.realizeAt Real.tanh hin hout}

lemma tanhArchClass_def (D H m k : ℕ) :
    tanhArchClass D H m k =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = k),
        Φ.length ≤ D ∧ Φ.totalWidth ≤ H ∧ f = Φ.realizeAt Real.tanh hin hout} := rfl

/-- Membership characterization for `tanhArchClass`. -/
theorem mem_tanhArchClass_iff {D H m k : ℕ} {f : (Fin m → ℝ) → (Fin k → ℝ)} :
    f ∈ tanhArchClass D H m k ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = k),
        Φ.length ≤ D ∧ Φ.totalWidth ≤ H ∧ f = Φ.realizeAt Real.tanh hin hout := Iff.rfl

/-- Euclidean-space counterpart of `tanhArchClass` mapping `EuclideanSpace ℝ (Fin m)` to
`EuclideanSpace ℝ (Fin k)`. -/
@[expose] def tanhEuclidArchClass (D H m k : ℕ) :
    Set (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = k),
    Φ.length ≤ D ∧ Φ.totalWidth ≤ H ∧
    f = fun x ↦ WithLp.toLp 2 (Φ.realizeAt Real.tanh hin hout x.ofLp)}

lemma tanhEuclidArchClass_def (D H m k : ℕ) :
    tanhEuclidArchClass D H m k =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = k),
        Φ.length ≤ D ∧ Φ.totalWidth ≤ H ∧
        f = fun x ↦ WithLp.toLp 2 (Φ.realizeAt Real.tanh hin hout x.ofLp)} := rfl

/-- Membership characterization for `tanhEuclidArchClass`. -/
theorem mem_tanhEuclidArchClass_iff {D H m k : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)} :
    f ∈ tanhEuclidArchClass D H m k ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = k),
        Φ.length ≤ D ∧ Φ.totalWidth ≤ H ∧
        f = fun x ↦ WithLp.toLp 2 (Φ.realizeAt Real.tanh hin hout x.ofLp) := Iff.rfl

/-- Monotonicity of `tanhArchClass` in both maximum depth `D` and maximum total width `H`. -/
theorem tanhArchClass_mono {D₁ D₂ H₁ H₂ m k : ℕ} (hD : D₁ ≤ D₂) (hH : H₁ ≤ H₂) :
    tanhArchClass D₁ H₁ m k ⊆ tanhArchClass D₂ H₂ m k := by
  rintro f ⟨Φ, hin, hout, hlen, hw, rfl⟩
  exact ⟨Φ, hin, hout, hlen.trans hD, hw.trans hH, rfl⟩

/-- Monotonicity of `tanhEuclidArchClass` in both maximum depth `D` and maximum total width `H`. -/
theorem tanhEuclidArchClass_mono {D₁ D₂ H₁ H₂ m k : ℕ} (hD : D₁ ≤ D₂) (hH : H₁ ≤ H₂) :
    tanhEuclidArchClass D₁ H₁ m k ⊆ tanhEuclidArchClass D₂ H₂ m k := by
  rintro f ⟨Φ, hin, hout, hlen, hw, rfl⟩
  exact ⟨Φ, hin, hout, hlen.trans hD, hw.trans hH, rfl⟩

/-- Every `ANN` has depth `≥ 1`, so `tanhArchClass 0 H m k` is empty. -/
@[simp, grind =]
theorem tanhArchClass_zero_depth (H m k : ℕ) : tanhArchClass 0 H m k = ∅ := by
  ext f
  simp only [mem_tanhArchClass_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨Φ, -, -, hlen, -, -⟩
  exact Nat.not_lt.mpr hlen Φ.one_le_length

/-- Every `ANN` has depth `≥ 1`, so `tanhEuclidArchClass 0 H m k` is empty. -/
@[simp, grind =]
theorem tanhEuclidArchClass_zero_depth (H m k : ℕ) : tanhEuclidArchClass 0 H m k = ∅ := by
  ext f
  simp only [mem_tanhEuclidArchClass_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨Φ, -, -, hlen, -, -⟩
  exact Nat.not_lt.mpr hlen Φ.one_le_length

/-- When `H < max m k`, no network with input dimension `m` and output dimension `k` can have
`totalWidth ≤ H`, so `tanhArchClass D H m k = ∅`. -/
theorem tanhArchClass_eq_empty_of_lt_max {D H m k : ℕ} (hH : H < max m k) :
    tanhArchClass D H m k = ∅ := by
  ext f
  simp only [mem_tanhArchClass_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨Φ, hin, hout, -, hw, -⟩
  have hm : m ≤ H := (hin ▸ Φ.inDim_le_totalWidth).trans hw
  have hk : k ≤ H := (hout ▸ Φ.outDim_le_totalWidth).trans hw
  exact not_le_of_gt hH (max_le hm hk)

/-- When `H < max m k`, `tanhEuclidArchClass D H m k = ∅`. -/
theorem tanhEuclidArchClass_eq_empty_of_lt_max {D H m k : ℕ} (hH : H < max m k) :
    tanhEuclidArchClass D H m k = ∅ := by
  ext f
  simp only [mem_tanhEuclidArchClass_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨Φ, hin, hout, -, hw, -⟩
  have hm : m ≤ H := (hin ▸ Φ.inDim_le_totalWidth).trans hw
  have hk : k ≤ H := (hout ▸ Φ.outDim_le_totalWidth).trans hw
  exact not_le_of_gt hH (max_le hm hk)

/-- Every function in `tanhArchClass 1 H m k` is a pure affine transformation `L.eval` (with no
activation applied). -/
theorem exists_affineLayer_of_mem_tanhArchClass_one {H m k : ℕ} {f : (Fin m → ℝ) → (Fin k → ℝ)}
    (hf : f ∈ tanhArchClass 1 H m k) :
    ∃ L : AffineLayer m k, f = L.eval := by
  rcases hf with ⟨⟨m', k', c⟩, hin, hout, hlen, -, rfl⟩
  dsimp only at hin hout
  subst hin; subst hout
  cases c with
  | single L => exact ⟨L, rfl⟩
  | cons _ tail =>
    have := tail.one_le_length
    simp only [ANN.length_mk, ANNChain.length_cons] at hlen
    omega

/-- When `max m k ≤ H`, `tanhArchClass 1 H m k` is the exact set of affine maps `ℝ^m → ℝ^k`. -/
theorem tanhArchClass_one_eq_affine {H m k : ℕ} (hH : max m k ≤ H) :
    tanhArchClass 1 H m k = {f | ∃ L : AffineLayer m k, f = L.eval} := by
  ext f
  refine ⟨exists_affineLayer_of_mem_tanhArchClass_one, ?_⟩
  rintro ⟨L, rfl⟩
  exact ⟨ANN.single L, rfl, rfl, le_rfl, (ANN.totalWidth_single L).trans_le hH, rfl⟩

/-- **Depth-1 Uniform Non-Approximability of Squaring**: every `f ∈ tanhArchClass 1 H 1 1` is
purely affine and has uniform error at least `1 / 2` (in particular `≥ 1 / 16`) from
`x ↦ ![x 0 ^ 2]` on `[-1, 1]^1`. -/
theorem not_approx_sq_of_mem_tanhArchClass_one {H : ℕ} {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : f ∈ tanhArchClass 1 H 1 1) :
    ∃ x ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1),
      (1 / 16 : ℝ) ≤ ‖f x - ![x 0 ^ 2]‖ := by
  obtain ⟨L, rfl⟩ := exists_affineLayer_of_mem_tanhArchClass_one hf
  by_contra! h
  have evalPt : ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 → |L.weight 0 0 * t + L.bias 0 - t ^ 2| < 1 / 16 :=
    fun t ht ↦ by
      have hx := h ![t] (fun i _ ↦ by fin_cases i; exact ht)
      have hreal : |(L.eval ![t] - ![t ^ 2]) 0| < 1 / 16 :=
        (norm_le_pi_norm (L.eval ![t] - ![t ^ 2]) 0).trans_lt hx
      simpa [AffineLayer.eval_apply, Matrix.mulVec, dotProduct] using hreal
  have hm1 := abs_lt.mp (evalPt (-1) ⟨by norm_num, by norm_num⟩)
  have h0 := abs_lt.mp (evalPt 0 ⟨by norm_num, by norm_num⟩)
  have hp1 := abs_lt.mp (evalPt 1 ⟨by norm_num, by norm_num⟩)
  linarith

/-- **Depth-1 `L^2([-1, 1])` Non-Approximability of Squaring**: for every
`f ∈ tanhArchClass 1 H 1 1`, the squared `L^2([-1, 1])` error to `t ↦ t ^ 2` is at least `8 / 45`
(and the `L^2([-1, 1])` root-integral error is strictly bounded below by `1 / 16`). -/
theorem l2_error_sq_ge_of_mem_tanhArchClass_one {H : ℕ} {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : f ∈ tanhArchClass 1 H 1 1) :
    (8 / 45 : ℝ) ≤ ∫ t in (-1 : ℝ)..1, (f ![t] 0 - t ^ 2) ^ 2 ∧
      (1 / 16 : ℝ) ≤ Real.sqrt (∫ t in (-1 : ℝ)..1, (f ![t] 0 - t ^ 2) ^ 2) := by
  obtain ⟨L, rfl⟩ := exists_affineLayer_of_mem_tanhArchClass_one hf
  set a : ℝ := L.weight 0 0
  set b : ℝ := L.bias 0
  have hfun : (fun t : ℝ ↦ (L.eval ![t] 0 - t ^ 2) ^ 2) =
      fun t : ℝ ↦
        a ^ 2 * t ^ 2 + (2 * a * b) * t ^ 1 - (2 * a) * t ^ 3 +
          b ^ 2 - (2 * b) * t ^ 2 + t ^ 4 := by
    ext t
    simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.cons_val_zero, a, b]
    ring
  have hint : ∫ t in (-1 : ℝ)..1, (L.eval ![t] 0 - t ^ 2) ^ 2 =
      (2 / 3 : ℝ) * a ^ 2 + 2 * (b - 1 / 3) ^ 2 + 8 / 45 := by
    rw [hfun]
    have i2 : IntervalIntegrable (fun t : ℝ ↦ a ^ 2 * t ^ 2) MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have i1 : IntervalIntegrable (fun t : ℝ ↦ (2 * a * b) * t ^ 1) MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 1)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t : ℝ ↦ (2 * a) * t ^ 3) MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    have i0 : IntervalIntegrable (fun _ : ℝ ↦ b ^ 2) MeasureTheory.volume (-1) 1 :=
      continuous_const.intervalIntegrable _ _
    have i2b : IntervalIntegrable (fun t : ℝ ↦ (2 * b) * t ^ 2) MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun t : ℝ ↦ t ^ 4) MeasureTheory.volume (-1) 1 :=
      (continuous_pow 4).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((((i2.add i1).sub i3).add i0).sub i2b) i4,
      intervalIntegral.integral_sub (((i2.add i1).sub i3).add i0) i2b,
      intervalIntegral.integral_add ((i2.add i1).sub i3) i0,
      intervalIntegral.integral_sub (i2.add i1) i3,
      intervalIntegral.integral_add i2 i1]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow]
    ring
  have hge : (8 / 45 : ℝ) ≤ ∫ t in (-1 : ℝ)..1, (L.eval ![t] 0 - t ^ 2) ^ 2 := by
    rw [hint]
    nlinarith [sq_nonneg a, sq_nonneg (b - 1 / 3)]
  refine ⟨hge, ?_⟩
  calc (1 / 16 : ℝ) = Real.sqrt ((1 / 16 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (8 / 45) := Real.sqrt_le_sqrt (by norm_num)
    _ ≤ Real.sqrt (∫ t in (-1 : ℝ)..1, (L.eval ![t] 0 - t ^ 2) ^ 2) := Real.sqrt_le_sqrt hge

/-! ### 3. Uniform-on-Compact Finite-Difference Gates and Composition -/

/-- First-order `Real.tanh` finite difference `(Real.tanh (h * x)) / h → x` uniformly on `[-R, R]`
as `h → 0+`. -/
theorem tendstoUniformlyOn_tanh_div_id (R : ℝ) :
    TendstoUniformlyOn (fun h x ↦ Real.tanh (h * x) / h) id
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set M : ℝ := max R 0 + 1
  have hlim : Filter.Tendsto (fun h : ℝ ↦ M ^ 3 * h ^ 2)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    simpa using
      (((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul (M ^ 3)
  filter_upwards [hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with h hh hh_pos x hx
  rw [Set.mem_Ioi] at hh_pos
  have hx_abs : |x| ≤ M := by
    rw [abs_le]
    exact ⟨by linarith [hx.1, le_max_left R 0], by linarith [hx.2, le_max_left R 0]⟩
  rw [Real.dist_eq, id_eq, abs_sub_comm]
  have hdiv : Real.tanh (h * x) / h - x = (Real.tanh (h * x) - h * x) / h := by
    field_simp [hh_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hh_pos]
  calc |Real.tanh (h * x) - h * x| / h
      ≤ |h * x| ^ 3 / h :=
        div_le_div_of_nonneg_right (Real.abs_tanh_sub_self_le_pow_three (h * x)) hh_pos.le
    _ = |x| ^ 3 * h ^ 2 := by
        rw [abs_mul, abs_of_pos hh_pos, mul_pow]
        field_simp [hh_pos.ne']
    _ ≤ M ^ 3 * h ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx_abs 3) (sq_nonneg h)
    _ < ε := hh

/-- Second-order symmetric finite difference of `Real.tanh` around `x = 1`, approximating `z ↦ z^2`
as `h → 0+`. -/
@[expose] noncomputable def tanhSqDiff (h z : ℝ) : ℝ :=
  (Real.tanh (1 + h * z) + Real.tanh (1 - h * z) - 2 * Real.tanh 1) /
    (h ^ 2 * iteratedDeriv 2 Real.tanh 1)

lemma tanhSqDiff_def (h z : ℝ) :
    tanhSqDiff h z =
      (Real.tanh (1 + h * z) + Real.tanh (1 - h * z) - 2 * Real.tanh 1) /
        (h ^ 2 * iteratedDeriv 2 Real.tanh 1) := rfl

/-- Second-order `Real.tanh` finite difference `tanhSqDiff h z → z ^ 2` uniformly on `[-R, R]` as
`h → 0+`. -/
theorem tendstoUniformlyOn_tanhSqDiff (R : ℝ) :
    TendstoUniformlyOn tanhSqDiff (fun z ↦ z ^ 2)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set κ : ℝ := iteratedDeriv 2 Real.tanh 1
  have hκ : κ ≠ 0 := Real.iteratedDeriv_two_tanh_one_ne_zero
  have hκ_abs : 0 < |κ| := abs_pos.mpr hκ
  set M : ℝ := max R 0 + 1
  have hlim : Filter.Tendsto (fun h : ℝ ↦ (4 * M ^ 3 / |κ|) * h)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    simpa using
      ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul (4 * M ^ 3 / |κ|)
  filter_upwards [hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with h hh hh_pos z hz
  rw [Set.mem_Ioi] at hh_pos
  have hz_abs : |z| ≤ M := by
    rw [abs_le]
    exact ⟨by linarith [hz.1, le_max_left R 0], by linarith [hz.2, le_max_left R 0]⟩
  rw [Real.dist_eq, abs_sub_comm, tanhSqDiff_def]
  have hden : h ^ 2 * κ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hh_pos.ne') hκ
  have hsub : (Real.tanh (1 + h * z) + Real.tanh (1 - h * z) - 2 * Real.tanh 1) / (h ^ 2 * κ) -
      z ^ 2 =
      (Real.tanh (1 + h * z) + Real.tanh (1 - h * z) - 2 * Real.tanh 1 - κ * (h * z) ^ 2) /
        (h ^ 2 * κ) := by
    field_simp [hden]
  rw [hsub, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hh_pos)]
  calc |Real.tanh (1 + h * z) + Real.tanh (1 - h * z) - 2 * Real.tanh 1 - κ * (h * z) ^ 2| /
        (h ^ 2 * |κ|)
      ≤ (4 * |h * z| ^ 3) / (h ^ 2 * |κ|) :=
        div_le_div_of_nonneg_right (Real.abs_tanh_symm_diff_sub_sq_le (h * z)) (by positivity)
    _ = (4 * |z| ^ 3 / |κ|) * h := by
        rw [abs_mul, abs_of_pos hh_pos, mul_pow]
        field_simp [hh_pos.ne', hκ_abs.ne']
    _ ≤ (4 * M ^ 3 / |κ|) * h := by
        gcongr
    _ < ε := hh

/-! #### Depth-Two `idTanhANN` and `mulTanhANN` Networks -/

/-- First affine layer `x ↦ h • x` of the `d`-dimensional `Real.tanh` identity gate. -/
@[expose] def idTanhLayer₁ (d : ℕ) (h : ℝ) : AffineLayer d d where
  weight := h • (1 : Matrix (Fin d) (Fin d) ℝ)
  bias := 0

/-- Second affine layer `u ↦ h⁻¹ • u` of the `d`-dimensional `Real.tanh` identity gate. -/
@[expose] noncomputable def idTanhLayer₂ (d : ℕ) (h : ℝ) : AffineLayer d d where
  weight := h⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)
  bias := 0

/-- Depth-2 `Real.tanh` identity network `idTanhANN d h` with `inDim = d`, `outDim = d`,
`length = 2`, and `totalWidth = d`, realizing `x ↦ fun i ↦ Real.tanh (h * x i) / h`. -/
@[expose] noncomputable def idTanhANN (d : ℕ) (h : ℝ) : ANN :=
  ANN.mk d d (ANNChain.cons (idTanhLayer₁ d h) (ANNChain.single (idTanhLayer₂ d h)))

lemma idTanhANN_def (d : ℕ) (h : ℝ) :
    idTanhANN d h =
      ANN.mk d d (ANNChain.cons (idTanhLayer₁ d h) (ANNChain.single (idTanhLayer₂ d h))) := rfl

@[simp, grind =] lemma inDim_idTanhANN (d : ℕ) (h : ℝ) : (idTanhANN d h).inDim = d := rfl

@[simp, grind =] lemma outDim_idTanhANN (d : ℕ) (h : ℝ) : (idTanhANN d h).outDim = d := rfl

@[simp, grind =] lemma length_idTanhANN (d : ℕ) (h : ℝ) : (idTanhANN d h).length = 2 := rfl

@[simp, grind =] lemma dims_idTanhANN (d : ℕ) (h : ℝ) : (idTanhANN d h).dims = [d, d, d] := rfl

@[simp, grind =] lemma dimAt_idTanhANN_one (d : ℕ) (h : ℝ) : (idTanhANN d h).dimAt 1 = d := rfl

@[simp, grind =]
theorem totalWidth_idTanhANN (d : ℕ) (h : ℝ) : (idTanhANN d h).totalWidth = d := by
  simp [idTanhANN, ANN.totalWidth]

/-- Coordinatewise `Real.tanh` realization of `idTanhANN d h`. -/
@[simp, grind =]
theorem realize_idTanhANN_apply (d : ℕ) (h : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    (idTanhANN d h).realize Real.tanh x i = Real.tanh (h * x i) / h := by
  simp only [idTanhANN, ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
    idTanhLayer₁, idTanhLayer₂, AffineLayer.eval_def, Matrix.smul_mulVec, Matrix.one_mulVec,
    add_zero, multidimAct_apply, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]

/-- Dimension-cast `Real.tanh` realization of `idTanhANN d h`. -/
@[grind =]
theorem realizeAt_idTanhANN_apply (d : ℕ) (h : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    (idTanhANN d h).realizeAt Real.tanh (inDim_idTanhANN d h) (outDim_idTanhANN d h) x i =
      Real.tanh (h * x i) / h := by
  simp

/-- As `h → 0+`, `(idTanhANN d h).realizeAt Real.tanh` converges uniformly on `[-R, R]^d` to
`id`. -/
theorem tendstoUniformlyOn_idTanhANN_pi (d : ℕ) (R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (idTanhANN d h).realizeAt Real.tanh (inDim_idTanhANN d h) (outDim_idTanhANN d h))
      id (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-R) R)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1d := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tanh_div_id R) ε hε
  filter_upwards [h1d] with h hh x hx
  rw [dist_pi_lt_iff hε]
  intro i
  rw [realizeAt_idTanhANN_apply]
  exact hh (x i) (hx i (Set.mem_univ i))

/-- As `h → 0+`, `(idTanhANN d h).realizeAt Real.tanh` converges uniformly on every closed ball in
`Fin d → ℝ` to `id`. -/
theorem tendstoUniformlyOn_idTanhANN_closedBall (d : ℕ) (R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (idTanhANN d h).realizeAt Real.tanh (inDim_idTanhANN d h) (outDim_idTanhANN d h))
      id (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin d → ℝ) R) := by
  refine (tendstoUniformlyOn_idTanhANN_pi d (max R 0)).mono ?_
  intro x hx i _
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact abs_le.mp ((norm_le_pi_norm x i).trans (hx.trans (le_max_left R 0)))

/-- First affine layer of the 4-neuron `Real.tanh` polarization multiplication gate, computing
`(1 + h(u + v), 1 - h(u + v), 1 + h(u - v), 1 - h(u - v))`. -/
@[expose] def mulTanhLayer₁ (h : ℝ) : AffineLayer 2 4 where
  weight := Matrix.of fun i j ↦
    if i = (0 : Fin 4) then h
    else if i = 1 then -h
    else if i = 2 then (if j = (0 : Fin 2) then h else -h)
    else (if j = 0 then -h else h)
  bias := fun _ ↦ 1

/-- Second affine layer of `mulTanhANN h` with bias-canceled polarization weights
`±(4 * h ^ 2 * iteratedDeriv 2 Real.tanh 1)⁻¹`. -/
@[expose] noncomputable def mulTanhLayer₂ (h : ℝ) : AffineLayer 4 1 where
  weight :=
    let c := (4 * h ^ 2 * iteratedDeriv 2 Real.tanh 1)⁻¹
    Matrix.of fun _ j ↦ if j = (0 : Fin 4) ∨ j = 1 then c else -c
  bias := 0

/-- Depth-2 `Real.tanh` polarization multiplication network `mulTanhANN h` with `inDim = 2`,
`outDim = 1`, `length = 2`, and `totalWidth = 4`, whose realization converges uniformly on
`[-R, R]^2` to `fun x ↦ ![x 0 * x 1]` as `h → 0+`. -/
@[expose] noncomputable def mulTanhANN (h : ℝ) : ANN :=
  ANN.mk 2 1 (ANNChain.cons (mulTanhLayer₁ h) (ANNChain.single (mulTanhLayer₂ h)))

lemma mulTanhANN_def (h : ℝ) :
    mulTanhANN h =
      ANN.mk 2 1 (ANNChain.cons (mulTanhLayer₁ h) (ANNChain.single (mulTanhLayer₂ h))) := rfl

@[simp, grind =] lemma inDim_mulTanhANN (h : ℝ) : (mulTanhANN h).inDim = 2 := rfl

@[simp, grind =] lemma outDim_mulTanhANN (h : ℝ) : (mulTanhANN h).outDim = 1 := rfl

@[simp, grind =] lemma length_mulTanhANN (h : ℝ) : (mulTanhANN h).length = 2 := rfl

@[simp, grind =] lemma dims_mulTanhANN (h : ℝ) : (mulTanhANN h).dims = [2, 4, 1] := rfl

@[simp, grind =] lemma dimAt_mulTanhANN_one (h : ℝ) : (mulTanhANN h).dimAt 1 = 4 := rfl

@[simp, grind =]
theorem totalWidth_mulTanhANN (h : ℝ) : (mulTanhANN h).totalWidth = 4 := by
  simp [mulTanhANN, ANN.totalWidth]

/-- Exact polarization identity expressing `(mulTanhANN h).realizeAt Real.tanh ... x 0` as
`(tanhSqDiff h (x 0 + x 1) - tanhSqDiff h (x 0 - x 1)) / 4`. -/
theorem realizeAt_mulTanhANN_eq (h : ℝ) (x : Fin 2 → ℝ) :
    (mulTanhANN h).realizeAt Real.tanh (inDim_mulTanhANN h) (outDim_mulTanhANN h) x 0 =
      (tanhSqDiff h (x 0 + x 1) - tanhSqDiff h (x 0 - x 1)) / 4 := by
  simp only [mulTanhANN, ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_cons,
    ANNChain.realize_single, mulTanhLayer₁, mulTanhLayer₂, AffineLayer.eval_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply, Pi.zero_apply,
    multidimAct_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, true_or, or_true, or_self, add_zero,
    tanhSqDiff_def]
  have h1 : h * x 0 + h * x 1 + 1 = 1 + h * (x 0 + x 1) := by ring
  have h2 : -h * x 0 + -h * x 1 + 1 = 1 - h * (x 0 + x 1) := by ring
  have h3 : h * x 0 + -h * x 1 + 1 = 1 + h * (x 0 - x 1) := by ring
  have h4 : -h * x 0 + h * x 1 + 1 = 1 - h * (x 0 - x 1) := by ring
  rw [h1, h2, h3, h4]
  ring

/-- As `h → 0+`, `(mulTanhANN h).realizeAt Real.tanh` converges uniformly on `[-R, R]^2` to
`fun x ↦ ![x 0 * x 1]`. -/
theorem tendstoUniformlyOn_mulTanhANN_pi (R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (mulTanhANN h).realizeAt Real.tanh (inDim_mulTanhANN h) (outDim_mulTanhANN h))
      (fun x ↦ ![x 0 * x 1])
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-R) R)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set S : ℝ := 2 * max R 0
  have hsq := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tanhSqDiff S) (2 * ε)
    (by positivity)
  filter_upwards [hsq] with h hh x hx
  rw [dist_pi_lt_iff hε]
  intro i
  fin_cases i
  have hx0 := hx 0 (Set.mem_univ 0)
  have hx1 := hx 1 (Set.mem_univ 1)
  have hsum : x 0 + x 1 ∈ Set.Icc (-S) S :=
    ⟨by linarith [hx0.1, hx1.1, le_max_left R 0], by linarith [hx0.2, hx1.2, le_max_left R 0]⟩
  have hdiff : x 0 - x 1 ∈ Set.Icc (-S) S :=
    ⟨by linarith [hx0.1, hx1.2, le_max_left R 0], by linarith [hx0.2, hx1.1, le_max_left R 0]⟩
  have he1 : |(x 0 + x 1) ^ 2 - tanhSqDiff h (x 0 + x 1)| < 2 * ε := by
    simpa [Real.dist_eq] using hh (x 0 + x 1) hsum
  have he2 : |(x 0 - x 1) ^ 2 - tanhSqDiff h (x 0 - x 1)| < 2 * ε := by
    simpa [Real.dist_eq] using hh (x 0 - x 1) hdiff
  rw [Fin.zero_eta, Matrix.cons_val_zero, realizeAt_mulTanhANN_eq, Real.dist_eq]
  have hpol : x 0 * x 1 - (tanhSqDiff h (x 0 + x 1) - tanhSqDiff h (x 0 - x 1)) / 4 =
      (((x 0 + x 1) ^ 2 - tanhSqDiff h (x 0 + x 1)) -
        ((x 0 - x 1) ^ 2 - tanhSqDiff h (x 0 - x 1))) / 4 := by ring
  rw [hpol, abs_div, show |(4 : ℝ)| = 4 by norm_num]
  have htri := abs_sub ((x 0 + x 1) ^ 2 - tanhSqDiff h (x 0 + x 1))
    ((x 0 - x 1) ^ 2 - tanhSqDiff h (x 0 - x 1))
  linarith

/-- As `h → 0+`, `(mulTanhANN h).realizeAt Real.tanh` converges uniformly on every closed ball in
`Fin 2 → ℝ` to `fun x ↦ ![x 0 * x 1]`. -/
theorem tendstoUniformlyOn_mulTanhANN_closedBall (R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (mulTanhANN h).realizeAt Real.tanh (inDim_mulTanhANN h) (outDim_mulTanhANN h))
      (fun x ↦ ![x 0 * x 1])
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin 2 → ℝ) R) := by
  refine (tendstoUniformlyOn_mulTanhANN_pi (max R 0)).mono ?_
  intro x hx i _
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact abs_le.mp ((norm_le_pi_norm x i).trans (hx.trans (le_max_left R 0)))

/-! #### Uniform Composition Principle on Compact Sets and Closed Balls -/

/-- **Uniform Composition Lemma on Compact Sets**: for families `F h : E₂ → E₃` and
`G h : E₁ → E₂` indexed by `h ∈ Set.Ioi (0 : ℝ)` with `E₂` proper, if `F h → F₀` uniformly on
every closed ball `Metric.closedBall 0 R`, `G h → G₀` uniformly on every closed ball
`Metric.closedBall 0 R`, and `F₀, G₀` are continuous, then `(fun x ↦ F h (G h x)) →
(fun x ↦ F₀ (G₀ x))` uniformly on every compact set `K ⊆ E₁` as `h → 0+`. -/
theorem tendstoUniformlyOn_comp_of_closedBall
    {E₁ E₂ E₃ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [ProperSpace E₂]
    [SeminormedAddCommGroup E₃]
    {F : ℝ → E₂ → E₃} {F₀ : E₂ → E₃} {G : ℝ → E₁ → E₂} {G₀ : E₁ → E₂}
    (hF : ∀ R : ℝ,
      TendstoUniformlyOn F F₀ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall 0 R))
    (hG : ∀ R : ℝ,
      TendstoUniformlyOn G G₀ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall 0 R))
    (hF₀ : Continuous F₀) (hG₀ : Continuous G₀) {K : Set E₁} (hK : IsCompact K) :
    TendstoUniformlyOn (fun h x ↦ F h (G h x)) (fun x ↦ F₀ (G₀ x))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) K := by
  obtain ⟨R₁, hKR₁⟩ := hK.isBounded.subset_closedBall (0 : E₁)
  obtain ⟨R₂, hG₀K⟩ := (hK.image hG₀).isBounded.subset_closedBall (0 : E₂)
  set B : Set E₂ := Metric.closedBall (0 : E₂) (max R₂ 0 + 1)
  have hB_comp : IsCompact B := isCompact_closedBall (0 : E₂) (max R₂ 0 + 1)
  have hF₀_uc : UniformContinuousOn F₀ B :=
    hB_comp.uniformContinuousOn_of_continuous hF₀.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η₀, hη₀, huc⟩ := Metric.uniformContinuousOn_iff.mp hF₀_uc (ε / 2) (half_pos hε)
  set η : ℝ := min η₀ 1
  have hη : 0 < η := lt_min hη₀ zero_lt_one
  have hGK : TendstoUniformlyOn G G₀ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) K :=
    (hG R₁).mono hKR₁
  have evG := Metric.tendstoUniformlyOn_iff.mp hGK η hη
  have evF := Metric.tendstoUniformlyOn_iff.mp (hF (max R₂ 0 + 1)) (ε / 2) (half_pos hε)
  filter_upwards [evG, evF] with h hhG hhF x hx
  have hG₀_mem : G₀ x ∈ Metric.closedBall (0 : E₂) R₂ := hG₀K ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hG₀_mem
  have hG₀_B : G₀ x ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [le_max_left R₂ 0]
  have hdG : dist (G₀ x) (G h x) < η := hhG x hx
  have hGh_B : G h x ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖G h x‖ ≤ ‖G₀ x‖ + dist (G₀ x) (G h x) := by
      rw [dist_comm, dist_eq_norm]
      exact norm_le_insert' (G h x) (G₀ x)
    linarith [le_max_left R₂ 0, min_le_right η₀ 1]
  have hd1 : dist (F₀ (G₀ x)) (F₀ (G h x)) < ε / 2 :=
    huc (G₀ x) hG₀_B (G h x) hGh_B (hdG.trans_le (min_le_left η₀ 1))
  have hd2 : dist (F₀ (G h x)) (F h (G h x)) < ε / 2 := hhF (G h x) hGh_B
  calc dist (F₀ (G₀ x)) (F h (G h x))
      ≤ dist (F₀ (G₀ x)) (F₀ (G h x)) + dist (F₀ (G h x)) (F h (G h x)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
    _ = ε := add_halves ε

/-- Closed-ball specialization of `tendstoUniformlyOn_comp_of_closedBall` when `E₁` is also a
`ProperSpace`, enabling inductive chaining over arbitrary finite compositions. -/
theorem tendstoUniformlyOn_comp_closedBall
    {E₁ E₂ E₃ : Type*} [SeminormedAddCommGroup E₁] [ProperSpace E₁]
    [SeminormedAddCommGroup E₂] [ProperSpace E₂] [SeminormedAddCommGroup E₃]
    {F : ℝ → E₂ → E₃} {F₀ : E₂ → E₃} {G : ℝ → E₁ → E₂} {G₀ : E₁ → E₂}
    (hF : ∀ R : ℝ,
      TendstoUniformlyOn F F₀ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall 0 R))
    (hG : ∀ R : ℝ,
      TendstoUniformlyOn G G₀ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall 0 R))
    (hF₀ : Continuous F₀) (hG₀ : Continuous G₀) (R : ℝ) :
    TendstoUniformlyOn (fun h x ↦ F h (G h x)) (fun x ↦ F₀ (G₀ x))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall 0 R) :=
  tendstoUniformlyOn_comp_of_closedBall hF hG hF₀ hG₀ (isCompact_closedBall 0 R)

end NeuralNetwork
