/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.SpecialFunctions.SigmoidRegularity
public import PaperLib.MeasureTheory.Function.PseudoLipschitz
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Pseudo-Lipschitz Maps: Exponent Bridges, Calculus Criteria, and Smooth Activations

This module extends `MeasureTheory.IsPseudoLipschitzFiniteOrder` (from
`PaperLib.MeasureTheory.Function.PseudoLipschitz`) with:

1. **Exponent, norm-type, and real-valued characterizations**: positive-witness equivalence
   (`MeasureTheory.isPseudoLipschitzFiniteOrder_iff_pos`), real-exponent and coordinate-sum
   criteria on `ι → ℝ` and `EuclideanSpace ℝ ι`, and congruence.
2. **Additional closure and regularity API**: constant, identity, global `LipschitzWith`, continuous
   linear maps, local Lipschitz regularity (`LocallyLipschitz`), finite sums, pointwise product and
   natural powers in seminormed rings, arbitrary composition, norms, absolute values, binary
   products (`Prod.fst`, `Prod.snd`, pairing), and finite product spaces (`∀ i, F i`).
3. **Differentiability mean-value criteria**: global `HasFDerivAt` and `HasDerivAt` with
   polynomial-growth derivative (`ProbabilityTheory.HasPolynomialGrowth`) imply
   `MeasureTheory.IsPseudoLipschitzFiniteOrder`.
4. **Smooth activations and adaptive gradient-normalization maps**: global Lipschitz bounds and
   finite-order pseudo-Lipschitz regularity for smoothed inverse square-root norms
   $z \mapsto (\|z\|^2 + \varepsilon^2)^{-1/2}$, smoothed sign $x / \sqrt{x^2 + \varepsilon^2}$,
   Adam scalar and weighted adaptive ratios, `Real.softplus`, and `Real.sigmoid`.

## Main declarations

- **Bridges & characterizations**: `MeasureTheory.isPseudoLipschitzFiniteOrder_real_iff`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.congr`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_iff_pos`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_of_rpow`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_of_fin_sum_rpow`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_of_euclidean_sum_rpow`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_const`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_id`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_of_lipschitzWith`,
  `MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.locallyLipschitz`.
- **Closure**: `MeasureTheory.isPseudoLipschitzFiniteOrder_neg_iff`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.mul_const`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.finsetSum`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.mul_ring`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.pow`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.comp`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.norm`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.abs`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_fst`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_snd`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.prodMk`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_prod_iff`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_eval`,
  `MeasureTheory.IsPseudoLipschitzFiniteOrder.eval`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_pi`.
- **Mean-value criteria**:
  `MeasureTheory.hasFDerivAt_isPseudoLipschitzFiniteOrder_of_hasPolynomialGrowth`,
  `MeasureTheory.hasDerivAt_isPseudoLipschitzFiniteOrder_of_hasPolynomialGrowth`.
- **Smooth activations & adaptive updates**: `Analysis.lipschitzWith_inv_sqrt_sq_add_sq`,
  `Analysis.lipschitzWith_inv_sqrt_norm_sq_add_sq`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_inv_sqrt_norm_sq_add_sq`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_div_sqrt_norm_sq_add_sq`,
  `Analysis.lipschitzWith_signSmooth`, `MeasureTheory.isPseudoLipschitzFiniteOrder_signSmooth`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_adamRatio`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_adamWeightedRatio`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_softplus`,
  `MeasureTheory.isPseudoLipschitzFiniteOrder_sigmoid`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal

namespace MeasureTheory

/-! ### 1. Exponent Bridges and Core Characterizations -/

section Core

/-- Real-valued characterization $|f(x) - f(y)| \le L (1 + \|x\|^k + \|y\|^k) \|x - y\|$ of
`MeasureTheory.IsPseudoLipschitzFiniteOrder`. -/
theorem isPseudoLipschitzFiniteOrder_real_iff {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) :
    IsPseudoLipschitzFiniteOrder f ↔
      ∃ (k : ℕ) (L : ℝ), 0 ≤ L ∧
        ∀ x y : E, |f x - f y| ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := by
  simp only [isPseudoLipschitzFiniteOrder_iff, Real.norm_eq_abs]

/-- Extensional congruence for `MeasureTheory.IsPseudoLipschitzFiniteOrder`. -/
theorem IsPseudoLipschitzFiniteOrder.congr {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f g : E → F} (hfg : ∀ x, f x = g x)
    (hf : IsPseudoLipschitzFiniteOrder f) : IsPseudoLipschitzFiniteOrder g := by
  rwa [show g = f from funext fun x ↦ (hfg x).symm]

private lemma pow_le_one_add_pow_of_le {u : ℝ} (hu : 0 ≤ u) {a b : ℕ} (hab : a ≤ b) :
    u ^ a ≤ 1 + u ^ b := by
  by_cases hu1 : u ≤ 1
  · exact (pow_le_one₀ hu hu1).trans (by linarith [pow_nonneg hu b])
  · exact (pow_le_pow_right₀ (le_of_not_ge hu1) hab).trans (by linarith)

private lemma one_add_pow_add_pow_le_of_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {a b : ℕ} (hab : a ≤ b) :
    1 + u ^ a + v ^ a ≤ 3 * (1 + u ^ b + v ^ b) := by
  have hua := pow_le_one_add_pow_of_le hu hab
  have hva := pow_le_one_add_pow_of_le hv hab
  linarith [pow_nonneg hu b, pow_nonneg hv b]

private lemma prod_pow_le_pow_add_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℕ) :
    u ^ a * v ^ b ≤ u ^ (a + b) + v ^ (a + b) := by
  let M : ℝ := max u v
  have h1 : u ^ a * v ^ b ≤ M ^ (a + b) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hu (le_max_left u v) a)
      (pow_le_pow_left₀ hv (le_max_right u v) b) (pow_nonneg hv b)
      (pow_nonneg (le_trans hu (le_max_left u v)) a)
  rcases max_cases u v with ⟨hm, _⟩ | ⟨hm, _⟩
  · have hM : M ^ (a + b) = u ^ (a + b) := by simp [M, hm]
    linarith [pow_nonneg hv (a + b)]
  · have hM : M ^ (a + b) = v ^ (a + b) := by simp [M, hm]
    linarith [pow_nonneg hu (a + b)]

private lemma one_add_pair_mul_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℕ) :
    (1 + u ^ a + v ^ a) * (1 + u ^ b + v ^ b) ≤ 9 * (1 + u ^ (a + b) + v ^ (a + b)) := by
  have ha1 := pow_le_one_add_pow_of_le hu (Nat.le_add_right a b)
  have ha2 := pow_le_one_add_pow_of_le hv (Nat.le_add_right a b)
  have hb1 := pow_le_one_add_pow_of_le hu (Nat.le_add_left b a)
  have hb2 := pow_le_one_add_pow_of_le hv (Nat.le_add_left b a)
  have h11 : u ^ a * u ^ b = u ^ (a + b) := (pow_add u a b).symm
  have h22 : v ^ a * v ^ b = v ^ (a + b) := (pow_add v a b).symm
  have h12 := prod_pow_le_pow_add_pow hu hv a b
  have h21 := prod_pow_le_pow_add_pow hv hu a b
  have hub : 0 ≤ u ^ (a + b) := pow_nonneg hu (a + b)
  have hvb : 0 ≤ v ^ (a + b) := pow_nonneg hv (a + b)
  calc
    (1 + u ^ a + v ^ a) * (1 + u ^ b + v ^ b)
        = 1 + u ^ a + v ^ a + u ^ b + v ^ b + u ^ a * u ^ b + v ^ a * v ^ b
          + u ^ a * v ^ b + v ^ a * u ^ b := by ring
    _ ≤ 1 + (1 + u ^ (a + b)) + (1 + v ^ (a + b)) + (1 + u ^ (a + b)) + (1 + v ^ (a + b))
          + u ^ (a + b) + v ^ (a + b) + (u ^ (a + b) + v ^ (a + b))
          + (v ^ (a + b) + u ^ (a + b)) := by linarith
    _ ≤ 9 * (1 + u ^ (a + b) + v ^ (a + b)) := by linarith

/-- Equivalence between `MeasureTheory.IsPseudoLipschitzFiniteOrder` and strictly positive
constant and positive exponent witnesses ($C > 0$ and $k > 0$). -/
theorem isPseudoLipschitzFiniteOrder_iff_pos {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) :
    IsPseudoLipschitzFiniteOrder f ↔
      ∃ (C : ℝ) (k : ℕ), 0 < C ∧ 0 < k ∧
        ∀ x y : E, ‖f x - f y‖ ≤ C * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := by
  rw [isPseudoLipschitzFiniteOrder_iff]
  constructor
  · rintro ⟨k, L, hL, hb⟩
    refine ⟨3 * max L 1, max k 1, by positivity, by positivity, fun x y ↦ ?_⟩
    have hpow := one_add_pow_add_pow_le_of_le (norm_nonneg x) (norm_nonneg y) (le_max_left k 1)
    have h1 : 0 ≤ ‖x - y‖ := norm_nonneg _
    have h2 : 0 ≤ 1 + ‖x‖ ^ k + ‖y‖ ^ k := by positivity
    calc
      ‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := hb x y
      _ ≤ (max L 1) * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := by gcongr; exact le_max_left L 1
      _ ≤ (max L 1) * (3 * (1 + ‖x‖ ^ max k 1 + ‖y‖ ^ max k 1)) * ‖x - y‖ := by gcongr
      _ = (3 * max L 1) * (1 + ‖x‖ ^ max k 1 + ‖y‖ ^ max k 1) * ‖x - y‖ := by ring
  · rintro ⟨C, k, hC, _, hb⟩
    exact ⟨k, C, hC.le, hb⟩

/-- A real-exponent bound $\|f(x) - f(y)\| \le C \|x - y\| (1 + \|x\|^d + \|y\|^d)$ with
$d \ge 0$ implies `MeasureTheory.IsPseudoLipschitzFiniteOrder`. -/
theorem isPseudoLipschitzFiniteOrder_of_rpow {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hf : ∀ x y : E, ‖f x - f y‖ ≤ C * ‖x - y‖ * (1 + ‖x‖ ^ d + ‖y‖ ^ d)) :
    IsPseudoLipschitzFiniteOrder f := by
  rw [isPseudoLipschitzFiniteOrder_iff]
  refine ⟨⌈d⌉₊, 3 * C, by positivity, fun x y ↦ ?_⟩
  have hrpow : ∀ u : ℝ, 0 ≤ u → u ^ d ≤ 1 + u ^ ⌈d⌉₊ := fun u hu ↦ by
    by_cases hu1 : u ≤ 1
    · exact (Real.rpow_le_one hu hu1 hd).trans (by linarith [pow_nonneg hu ⌈d⌉₊])
    · have h1 : u ^ d ≤ u ^ (⌈d⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hu1) (Nat.le_ceil d)
      rw [Real.rpow_natCast] at h1
      exact h1.trans (by linarith)
  have hsum : 1 + ‖x‖ ^ d + ‖y‖ ^ d ≤ 3 * (1 + ‖x‖ ^ ⌈d⌉₊ + ‖y‖ ^ ⌈d⌉₊) := by
    have hx := hrpow ‖x‖ (norm_nonneg x)
    have hy := hrpow ‖y‖ (norm_nonneg y)
    linarith [pow_nonneg (norm_nonneg x) ⌈d⌉₊, pow_nonneg (norm_nonneg y) ⌈d⌉₊]
  have hnorm : 0 ≤ ‖x - y‖ := norm_nonneg _
  calc
    ‖f x - f y‖ ≤ C * ‖x - y‖ * (1 + ‖x‖ ^ d + ‖y‖ ^ d) := hf x y
    _ ≤ C * ‖x - y‖ * (3 * (1 + ‖x‖ ^ ⌈d⌉₊ + ‖y‖ ^ ⌈d⌉₊)) := by gcongr
    _ = (3 * C) * (1 + ‖x‖ ^ ⌈d⌉₊ + ‖y‖ ^ ⌈d⌉₊) * ‖x - y‖ := by ring

private lemma isPseudoLipschitzFiniteOrder_of_coord_sum_rpow {E F ι : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Fintype ι] (coord : E → ι → ℝ)
    (hcoord : ∀ x i, |coord x i| ≤ ‖x‖) {f : E → F} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hf : ∀ x y : E,
      ‖f x - f y‖ ≤ C * ‖x - y‖ * (1 + ∑ i : ι, (|coord x i| ^ d + |coord y i| ^ d))) :
    IsPseudoLipschitzFiniteOrder f := by
  refine isPseudoLipschitzFiniteOrder_of_rpow (C := C * (1 + (Fintype.card ι : ℝ))) (d := d)
    (by positivity) hd fun x y ↦ ?_
  have hsum : ∑ i : ι, (|coord x i| ^ d + |coord y i| ^ d) ≤
      (Fintype.card ι : ℝ) * (‖x‖ ^ d + ‖y‖ ^ d) := by
    calc
      ∑ i : ι, (|coord x i| ^ d + |coord y i| ^ d)
          ≤ ∑ _i : ι, (‖x‖ ^ d + ‖y‖ ^ d) :=
            Finset.sum_le_sum fun i _ ↦ add_le_add
              (Real.rpow_le_rpow (abs_nonneg _) (hcoord x i) hd)
              (Real.rpow_le_rpow (abs_nonneg _) (hcoord y i) hd)
      _ = (Fintype.card ι : ℝ) * (‖x‖ ^ d + ‖y‖ ^ d) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnx : 0 ≤ ‖x‖ ^ d := Real.rpow_nonneg (norm_nonneg x) d
  have hny : 0 ≤ ‖y‖ ^ d := Real.rpow_nonneg (norm_nonneg y) d
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have h1 : 1 + ∑ i : ι, (|coord x i| ^ d + |coord y i| ^ d) ≤
      (1 + (Fintype.card ι : ℝ)) * (1 + ‖x‖ ^ d + ‖y‖ ^ d) := by nlinarith
  have hnorm : 0 ≤ ‖x - y‖ := norm_nonneg _
  calc
    ‖f x - f y‖ ≤ C * ‖x - y‖ * (1 + ∑ i : ι, (|coord x i| ^ d + |coord y i| ^ d)) := hf x y
    _ ≤ C * ‖x - y‖ * ((1 + (Fintype.card ι : ℝ)) * (1 + ‖x‖ ^ d + ‖y‖ ^ d)) := by gcongr
    _ = C * (1 + (Fintype.card ι : ℝ)) * ‖x - y‖ * (1 + ‖x‖ ^ d + ‖y‖ ^ d) := by ring

/-- Coordinate-sum real-exponent criterion on finite product spaces $\iota \to \mathbb{R}$: a bound
with factor $1 + \sum_{i \in \iota} (|x_i|^d + |y_i|^d)$ ($d \ge 0$) implies
`MeasureTheory.IsPseudoLipschitzFiniteOrder`. -/
theorem isPseudoLipschitzFiniteOrder_of_fin_sum_rpow {ι F : Type*} [Fintype ι]
    [SeminormedAddCommGroup F] {f : (ι → ℝ) → F} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hf : ∀ x y : ι → ℝ,
      ‖f x - f y‖ ≤ C * ‖x - y‖ * (1 + ∑ i : ι, (|x i| ^ d + |y i| ^ d))) :
    IsPseudoLipschitzFiniteOrder f :=
  isPseudoLipschitzFiniteOrder_of_coord_sum_rpow id
    (fun x i ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) hC hd hf

/-- Coordinate-sum real-exponent criterion on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι`: a bound with factor $1 + \sum_{i \in \iota} (|x_i|^d + |y_i|^d)$
($d \ge 0$) implies `MeasureTheory.IsPseudoLipschitzFiniteOrder`. -/
theorem isPseudoLipschitzFiniteOrder_of_euclidean_sum_rpow {ι F : Type*} [Fintype ι]
    [SeminormedAddCommGroup F] {f : EuclideanSpace ℝ ι → F} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hf : ∀ x y : EuclideanSpace ℝ ι,
      ‖f x - f y‖ ≤ C * ‖x - y‖ * (1 + ∑ i : ι, (|x i| ^ d + |y i| ^ d))) :
    IsPseudoLipschitzFiniteOrder f :=
  isPseudoLipschitzFiniteOrder_of_coord_sum_rpow (E := EuclideanSpace ℝ ι) (F := F) (ι := ι)
    (fun x i ↦ x i)
    (fun x i ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) hC hd hf

end Core

/-! ### 2. Additional Bridges and Local Lipschitz Regularity -/

section Bridges

/-- Every constant map is pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_const {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (c : F) : IsPseudoLipschitzFiniteOrder (fun _ : E ↦ c) :=
  (isPseudoLipschitz_const 0 c).isPseudoLipschitzFiniteOrder

/-- The identity map on any seminormed additive commutative group is pseudo-Lipschitz of finite
order. -/
theorem isPseudoLipschitzFiniteOrder_id {E : Type*} [SeminormedAddCommGroup E] :
    IsPseudoLipschitzFiniteOrder (id : E → E) :=
  (isPseudoLipschitz_id 0).isPseudoLipschitzFiniteOrder

/-- Every globally Lipschitz map is pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_of_lipschitzWith {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) :
    IsPseudoLipschitzFiniteOrder f :=
  (isPseudoLipschitz_zero_of_lipschitzWith hf).isPseudoLipschitzFiniteOrder

/-- Every continuous linear map is pseudo-Lipschitz of finite order. -/
theorem ContinuousLinearMap.isPseudoLipschitzFiniteOrder {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    IsPseudoLipschitzFiniteOrder T :=
  isPseudoLipschitzFiniteOrder_of_lipschitzWith T.lipschitzWith

/-- Every finite-order pseudo-Lipschitz map is locally Lipschitz. -/
theorem IsPseudoLipschitzFiniteOrder.locallyLipschitz {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} (hf : IsPseudoLipschitzFiniteOrder f) :
    LocallyLipschitz f := by
  obtain ⟨k, hfk⟩ := (isPseudoLipschitzFiniteOrder_iff_exists f).mp hf
  intro x
  obtain ⟨K, hK⟩ := hfk.lipschitzOnWith_closedBall x zero_le_one
  exact ⟨K, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    hK.mono Metric.ball_subset_closedBall⟩

end Bridges

/-! ### 3. Additional Algebraic, Product, and Composition Closure -/

section Closure

/-- Pointwise negation preserves and reflects `MeasureTheory.IsPseudoLipschitzFiniteOrder`. -/
theorem isPseudoLipschitzFiniteOrder_neg_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ -f x) ↔ IsPseudoLipschitzFiniteOrder f :=
  ⟨fun h ↦ h.neg.congr (fun x ↦ neg_neg (f x)), fun h ↦ h.neg⟩

/-- Closure of `MeasureTheory.IsPseudoLipschitzFiniteOrder` under right scalar multiplication on
$\mathbb{R}$. -/
theorem IsPseudoLipschitzFiniteOrder.mul_const {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPseudoLipschitzFiniteOrder f) (c : ℝ) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ f x * c) := by
  simpa only [mul_comm] using hf.const_mul c

/-- Closure of `MeasureTheory.IsPseudoLipschitzFiniteOrder` under finite sums. -/
theorem IsPseudoLipschitzFiniteOrder.finsetSum {E F ι : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, IsPseudoLipschitzFiniteOrder (f i)) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isPseudoLipschitzFiniteOrder_const (0 : F)
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `MeasureTheory.IsPseudoLipschitzFiniteOrder` under pointwise multiplication in a
non-unital seminormed ring. -/
theorem IsPseudoLipschitzFiniteOrder.mul_ring {E F : Type*} [SeminormedAddCommGroup E]
    [NonUnitalSeminormedRing F] {f g : E → F} (hf : IsPseudoLipschitzFiniteOrder f)
    (hg : IsPseudoLipschitzFiniteOrder g) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ f x * g x) := by
  obtain ⟨D₁, m₁, hD₁, hd₁⟩ := hf.hasPolynomialGrowth
  obtain ⟨D₂, m₂, hD₂, hd₂⟩ := hg.hasPolynomialGrowth
  rw [isPseudoLipschitzFiniteOrder_iff] at hf hg ⊢
  obtain ⟨k₁, C₁, hC₁, hb₁⟩ := hf
  obtain ⟨k₂, C₂, hC₂, hb₂⟩ := hg
  let K : ℕ := max (k₁ + m₂) (k₂ + m₁)
  refine ⟨K, 27 * (C₁ * D₂ + C₂ * D₁), by positivity, fun x y ↦ ?_⟩
  have hnx : 0 ≤ ‖x‖ := norm_nonneg x
  have hny : 0 ≤ ‖y‖ := norm_nonneg y
  have hxy : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hprod₁ : (1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * (1 + ‖x‖ ^ m₂) ≤
      27 * (1 + ‖x‖ ^ K + ‖y‖ ^ K) := by
    calc
      (1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * (1 + ‖x‖ ^ m₂)
          ≤ (1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * (1 + ‖x‖ ^ m₂ + ‖y‖ ^ m₂) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hny m₂)) (by positivity)
      _ ≤ 9 * (1 + ‖x‖ ^ (k₁ + m₂) + ‖y‖ ^ (k₁ + m₂)) := one_add_pair_mul_le hnx hny k₁ m₂
      _ ≤ 9 * (3 * (1 + ‖x‖ ^ K + ‖y‖ ^ K)) := by
          gcongr; exact one_add_pow_add_pow_le_of_le hnx hny (le_max_left _ _)
      _ = 27 * (1 + ‖x‖ ^ K + ‖y‖ ^ K) := by ring
  have hprod₂ : (1 + ‖x‖ ^ k₂ + ‖y‖ ^ k₂) * (1 + ‖y‖ ^ m₁) ≤
      27 * (1 + ‖x‖ ^ K + ‖y‖ ^ K) := by
    calc
      (1 + ‖x‖ ^ k₂ + ‖y‖ ^ k₂) * (1 + ‖y‖ ^ m₁)
          ≤ (1 + ‖x‖ ^ k₂ + ‖y‖ ^ k₂) * (1 + ‖x‖ ^ m₁ + ‖y‖ ^ m₁) := by
            gcongr; linarith [pow_nonneg hnx m₁]
      _ ≤ 9 * (1 + ‖x‖ ^ (k₂ + m₁) + ‖y‖ ^ (k₂ + m₁)) := one_add_pair_mul_le hnx hny k₂ m₁
      _ ≤ 9 * (3 * (1 + ‖x‖ ^ K + ‖y‖ ^ K)) := by
          gcongr; exact one_add_pow_add_pow_le_of_le hnx hny (le_max_right _ _)
      _ = 27 * (1 + ‖x‖ ^ K + ‖y‖ ^ K) := by ring
  have hsplit : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
  calc
    ‖f x * g x - f y * g y‖ = ‖(f x - f y) * g x + f y * (g x - g y)‖ := by rw [hsplit]
    _ ≤ ‖(f x - f y) * g x‖ + ‖f y * (g x - g y)‖ := norm_add_le _ _
    _ ≤ ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (C₁ * (1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * ‖x - y‖) * (D₂ * (1 + ‖x‖ ^ m₂)) +
          (D₁ * (1 + ‖y‖ ^ m₁)) * (C₂ * (1 + ‖x‖ ^ k₂ + ‖y‖ ^ k₂) * ‖x - y‖) :=
        add_le_add (mul_le_mul (hb₁ x y) (hd₂ x) (norm_nonneg _) (by positivity))
          (mul_le_mul (hd₁ y) (hb₂ x y) (norm_nonneg _) (by positivity))
    _ = C₁ * D₂ * ((1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * (1 + ‖x‖ ^ m₂)) * ‖x - y‖ +
          C₂ * D₁ * ((1 + ‖x‖ ^ k₂ + ‖y‖ ^ k₂) * (1 + ‖y‖ ^ m₁)) * ‖x - y‖ := by ring
    _ ≤ C₁ * D₂ * (27 * (1 + ‖x‖ ^ K + ‖y‖ ^ K)) * ‖x - y‖ +
          C₂ * D₁ * (27 * (1 + ‖x‖ ^ K + ‖y‖ ^ K)) * ‖x - y‖ := by gcongr
    _ = 27 * (C₁ * D₂ + C₂ * D₁) * (1 + ‖x‖ ^ K + ‖y‖ ^ K) * ‖x - y‖ := by ring

/-- Closure of `MeasureTheory.IsPseudoLipschitzFiniteOrder` under natural-number powers in a
seminormed ring. -/
theorem IsPseudoLipschitzFiniteOrder.pow {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedRing F] {f : E → F} (hf : IsPseudoLipschitzFiniteOrder f) (n : ℕ) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isPseudoLipschitzFiniteOrder_const (1 : F)
  | succ n ih => simp only [pow_succ]; exact ih.mul_ring hf

/-- Closure of `MeasureTheory.IsPseudoLipschitzFiniteOrder` under composition. -/
theorem IsPseudoLipschitzFiniteOrder.comp {E F G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] {g : F → G} {f : E → F}
    (hg : IsPseudoLipschitzFiniteOrder g) (hf : IsPseudoLipschitzFiniteOrder f) :
    IsPseudoLipschitzFiniteOrder (g ∘ f) := by
  obtain ⟨k₁, hgk⟩ := (isPseudoLipschitzFiniteOrder_iff_exists g).mp hg
  obtain ⟨k₂, hfk⟩ := (isPseudoLipschitzFiniteOrder_iff_exists f).mp hf
  exact (hgk.comp hfk).isPseudoLipschitzFiniteOrder

/-- Postcomposing a finite-order pseudo-Lipschitz map with the norm preserves regularity. -/
theorem IsPseudoLipschitzFiniteOrder.norm {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} (hf : IsPseudoLipschitzFiniteOrder f) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ ‖f x‖) := by
  obtain ⟨k, hfk⟩ := (isPseudoLipschitzFiniteOrder_iff_exists f).mp hf
  exact hfk.norm.isPseudoLipschitzFiniteOrder

/-- Postcomposing a real-valued finite-order pseudo-Lipschitz map with `abs` preserves regularity.
-/
theorem IsPseudoLipschitzFiniteOrder.abs {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPseudoLipschitzFiniteOrder f) : IsPseudoLipschitzFiniteOrder (fun x ↦ |f x|) := by
  simpa only [Real.norm_eq_abs] using hf.norm

/-- The first product projection is pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_fst {F G : Type*} [SeminormedAddCommGroup F]
    [SeminormedAddCommGroup G] : IsPseudoLipschitzFiniteOrder (Prod.fst : F × G → F) :=
  isPseudoLipschitzFiniteOrder_of_lipschitzWith LipschitzWith.prod_fst

/-- The second product projection is pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_snd {F G : Type*} [SeminormedAddCommGroup F]
    [SeminormedAddCommGroup G] : IsPseudoLipschitzFiniteOrder (Prod.snd : F × G → G) :=
  isPseudoLipschitzFiniteOrder_of_lipschitzWith LipschitzWith.prod_snd

/-- Pairing two finite-order pseudo-Lipschitz maps yields a finite-order pseudo-Lipschitz map into
the product. -/
theorem IsPseudoLipschitzFiniteOrder.prodMk {E F G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] {f : E → F} {g : E → G}
    (hf : IsPseudoLipschitzFiniteOrder f) (hg : IsPseudoLipschitzFiniteOrder g) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ (f x, g x)) := by
  rw [isPseudoLipschitzFiniteOrder_iff] at hf hg ⊢
  obtain ⟨k₁, C₁, hC₁, hb₁⟩ := hf
  obtain ⟨k₂, C₂, hC₂, hb₂⟩ := hg
  refine ⟨max k₁ k₂, 3 * (C₁ + C₂), by positivity, fun x y ↦ ?_⟩
  have h1 := one_add_pow_add_pow_le_of_le (norm_nonneg x) (norm_nonneg y) (le_max_left k₁ k₂)
  have h2 := one_add_pow_add_pow_le_of_le (norm_nonneg x) (norm_nonneg y) (le_max_right k₁ k₂)
  have hnx : 0 ≤ ‖x - y‖ := norm_nonneg _
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  refine max_le ?_ ?_
  · calc
      ‖f x - f y‖ ≤ C₁ * (1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * ‖x - y‖ := hb₁ x y
      _ ≤ (C₁ + C₂) * (3 * (1 + ‖x‖ ^ max k₁ k₂ + ‖y‖ ^ max k₁ k₂)) * ‖x - y‖ := by
          gcongr; exact le_add_of_nonneg_right hC₂
      _ = 3 * (C₁ + C₂) * (1 + ‖x‖ ^ max k₁ k₂ + ‖y‖ ^ max k₁ k₂) * ‖x - y‖ := by ring
  · calc
      ‖g x - g y‖ ≤ C₂ * (1 + ‖x‖ ^ k₂ + ‖y‖ ^ k₂) * ‖x - y‖ := hb₂ x y
      _ ≤ (C₁ + C₂) * (3 * (1 + ‖x‖ ^ max k₁ k₂ + ‖y‖ ^ max k₁ k₂)) * ‖x - y‖ := by
          gcongr; exact le_add_of_nonneg_left hC₁
      _ = 3 * (C₁ + C₂) * (1 + ‖x‖ ^ max k₁ k₂ + ‖y‖ ^ max k₁ k₂) * ‖x - y‖ := by ring

/-- A map into a product space is pseudo-Lipschitz of finite order if and only if both components
are pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_prod_iff {E F G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] (f : E → F) (g : E → G) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ (f x, g x)) ↔
      IsPseudoLipschitzFiniteOrder f ∧ IsPseudoLipschitzFiniteOrder g :=
  ⟨fun h ↦ ⟨isPseudoLipschitzFiniteOrder_fst.comp h, isPseudoLipschitzFiniteOrder_snd.comp h⟩,
    fun ⟨hf, hg⟩ ↦ hf.prodMk hg⟩

/-- Coordinate evaluation on a finite product of seminormed additive commutative groups is
pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_eval {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] (i : ι) :
    IsPseudoLipschitzFiniteOrder (fun x : (∀ j, F j) ↦ x i) :=
  isPseudoLipschitzFiniteOrder_of_lipschitzWith (LipschitzWith.eval i)

/-- Every coordinate projection of a finite-order pseudo-Lipschitz map into a finite product is
pseudo-Lipschitz of finite order. -/
theorem IsPseudoLipschitzFiniteOrder.eval {E ι : Type*} [SeminormedAddCommGroup E] [Fintype ι]
    {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] {f : E → ∀ j, F j}
    (hf : IsPseudoLipschitzFiniteOrder f) (i : ι) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ f x i) :=
  (isPseudoLipschitzFiniteOrder_eval i).comp hf

/-- A map into a finite product of seminormed additive commutative groups is pseudo-Lipschitz of
finite order if and only if every coordinate component is pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_pi {E ι : Type*} [SeminormedAddCommGroup E] [Fintype ι]
    {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] (f : E → ∀ i, F i) :
    IsPseudoLipschitzFiniteOrder f ↔ ∀ i, IsPseudoLipschitzFiniteOrder (fun x ↦ f x i) := by
  classical
  refine ⟨fun h i ↦ h.eval i, fun h ↦ ?_⟩
  simp only [isPseudoLipschitzFiniteOrder_iff] at h ⊢
  choose k C hC hb using h
  let K : ℕ := Finset.univ.sup k
  have hCsum : 0 ≤ ∑ i : ι, C i := Finset.sum_nonneg fun i _ ↦ hC i
  refine ⟨K, 3 * ∑ i : ι, C i, by positivity, fun x y ↦ ?_⟩
  have hxy : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hrhs : 0 ≤ 3 * (∑ i : ι, C i) * (1 + ‖x‖ ^ K + ‖y‖ ^ K) * ‖x - y‖ := by positivity
  rw [pi_norm_le_iff_of_nonneg hrhs]
  intro i
  have hpow := one_add_pow_add_pow_le_of_le (norm_nonneg x) (norm_nonneg y)
    (Finset.le_sup (f := k) (Finset.mem_univ i))
  have hCi : C i ≤ ∑ j : ι, C j :=
    Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ i)
  calc
    ‖(f x - f y) i‖ = ‖f x i - f y i‖ := rfl
    _ ≤ C i * (1 + ‖x‖ ^ k i + ‖y‖ ^ k i) * ‖x - y‖ := hb i x y
    _ ≤ (∑ j : ι, C j) * (3 * (1 + ‖x‖ ^ K + ‖y‖ ^ K)) * ‖x - y‖ := by gcongr
    _ = 3 * (∑ j : ι, C j) * (1 + ‖x‖ ^ K + ‖y‖ ^ K) * ‖x - y‖ := by ring

end Closure

/-! ### 4. Differentiability Criterion via Polynomial-Growth Derivatives -/

section MeanValue

/-- If a map $f : E \to F$ between real normed spaces is Fréchet differentiable everywhere with
derivative of polynomial growth, then $f$ is pseudo-Lipschitz of finite order. -/
theorem hasFDerivAt_isPseudoLipschitzFiniteOrder_of_hasPolynomialGrowth
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E → E →L[ℝ] F}
    (hf : ∀ x : E, HasFDerivAt f (f' x) x)
    (hf' : ProbabilityTheory.HasPolynomialGrowth f') :
    IsPseudoLipschitzFiniteOrder f := by
  obtain ⟨C, k, hC, hb⟩ := hf'
  rw [isPseudoLipschitzFiniteOrder_iff]
  refine ⟨k, C, hC, fun x y ↦ ?_⟩
  have hseg : ∀ z ∈ segment ℝ x y, ‖f' z‖ ≤ C * (1 + ‖x‖ ^ k + ‖y‖ ^ k) := by
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hnorm : ‖(1 - t) • x + t • y‖ ≤ max ‖x‖ ‖y‖ := by
      calc
        ‖(1 - t) • x + t • y‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * max ‖x‖ ‖y‖ + t * max ‖x‖ ‖y‖ := by
            have h0 : 0 ≤ t := ht.1
            have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
            gcongr; exacts [le_max_left _ _, le_max_right _ _]
        _ = max ‖x‖ ‖y‖ := by ring
    have hpow : ‖(1 - t) • x + t • y‖ ^ k ≤ ‖x‖ ^ k + ‖y‖ ^ k := by
      have h1 : ‖(1 - t) • x + t • y‖ ^ k ≤ (max ‖x‖ ‖y‖) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm k
      rcases max_cases ‖x‖ ‖y‖ with ⟨hm, _⟩ | ⟨hm, _⟩
      · have h2 : (max ‖x‖ ‖y‖) ^ k = ‖x‖ ^ k := by simp [hm]
        linarith [pow_nonneg (norm_nonneg y) k]
      · have h2 : (max ‖x‖ ‖y‖) ^ k = ‖y‖ ^ k := by simp [hm]
        linarith [pow_nonneg (norm_nonneg x) k]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hf z).hasFDerivWithinAt) hseg (convex_segment x y)
    (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

/-- If a map $f : \mathbb{R} \to F$ into a real normed space is differentiable everywhere with
derivative of polynomial growth, then $f$ is pseudo-Lipschitz of finite order. -/
theorem hasDerivAt_isPseudoLipschitzFiniteOrder_of_hasPolynomialGrowth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} (hf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf' : ProbabilityTheory.HasPolynomialGrowth f') :
    IsPseudoLipschitzFiniteOrder f := by
  refine hasFDerivAt_isPseudoLipschitzFiniteOrder_of_hasPolynomialGrowth
    (f' := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' x))
    (fun x ↦ (hf x).hasFDerivAt) ?_
  obtain ⟨C, k, hC, hb⟩ := hf'
  exact ⟨C, k, hC, fun x ↦ by simpa [ContinuousLinearMap.norm_toSpanSingleton] using hb x⟩

end MeanValue

end MeasureTheory

/-! ### 5. Smooth Activations and Adaptive Gradient-Normalization Maps -/

namespace Analysis

private lemma sq_add_sq_pos {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) : 0 < x ^ 2 + ε ^ 2 := by
  linarith [sq_pos_of_ne_zero hε, sq_nonneg x]

private lemma hasDerivAt_sqrt_sq_add_sq {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε ^ 2))
      (x / Real.sqrt (x ^ 2 + ε ^ 2)) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (ε ^ 2))
  have hroot := (Real.hasDerivAt_sqrt (sq_add_sq_pos hε x).ne').comp x hsq
  rwa [show 1 / (2 * Real.sqrt (x ^ 2 + ε ^ 2)) * (2 * x) = x / Real.sqrt (x ^ 2 + ε ^ 2) by
    field_simp] at hroot

/-- For $\varepsilon \neq 0$, the smoothed inverse norm $r \mapsto (r^2 + \varepsilon^2)^{-1/2}$
on $\mathbb{R}$ is globally $\varepsilon^{-2}$-Lipschitz. -/
theorem lipschitzWith_inv_sqrt_sq_add_sq {ε : ℝ} (hε : ε ≠ 0) :
    LipschitzWith (NNReal.mk (ε ^ 2)⁻¹ (by positivity))
      (fun r : ℝ ↦ (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹) := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + ε ^ 2))⁻¹)
      (-(r / Real.sqrt (r ^ 2 + ε ^ 2)) / (r ^ 2 + ε ^ 2)) r := fun r ↦ by
    have hpos := sq_add_sq_pos hε r
    have hrt : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hpos
    have hinv := (hasDerivAt_inv hrt.ne').comp r (hasDerivAt_sqrt_sq_add_sq hε r)
    refine hinv.congr_deriv ?_
    rw [Real.sq_sqrt hpos.le]
    ring
  refine lipschitzWith_of_nnNorm_deriv_le (fun r ↦ (hderiv r).differentiableAt) fun r ↦ ?_
  rw [(hderiv r).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]
  have hpos := sq_add_sq_pos hε r
  have hrt : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hr_le : |r| ≤ Real.sqrt (r ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hratio : |r / Real.sqrt (r ^ 2 + ε ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hrt]; exact (div_le_one hrt).mpr hr_le
  have hinv_le : (r ^ 2 + ε ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ := by
    rw [inv_le_inv₀ hpos (sq_pos_of_ne_zero hε)]; linarith [sq_nonneg r]
  calc
    |-(r / Real.sqrt (r ^ 2 + ε ^ 2)) / (r ^ 2 + ε ^ 2)|
        = |r / Real.sqrt (r ^ 2 + ε ^ 2)| * (r ^ 2 + ε ^ 2)⁻¹ := by
          rw [abs_div, abs_neg, div_eq_mul_inv, abs_of_pos hpos]
    _ ≤ 1 * (ε ^ 2)⁻¹ := mul_le_mul hratio hinv_le (by positivity) zero_le_one
    _ = (ε ^ 2)⁻¹ := one_mul _

/-- For $\varepsilon \neq 0$, the smoothed inverse norm $z \mapsto (\|z\|^2 + \varepsilon^2)^{-1/2}$
on any seminormed additive commutative group is globally $\varepsilon^{-2}$-Lipschitz. -/
theorem lipschitzWith_inv_sqrt_norm_sq_add_sq {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε ≠ 0) :
    LipschitzWith (NNReal.mk (ε ^ 2)⁻¹ (by positivity))
      (fun z : E ↦ (Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹) := by
  simpa only [mul_one, Function.comp_def] using
    (lipschitzWith_inv_sqrt_sq_add_sq hε).comp (lipschitzWith_one_norm (E := E))

/-- For $\varepsilon \neq 0$, the smooth sign function $x \mapsto x / \sqrt{x^2 + \varepsilon^2}$
is globally $|\varepsilon|^{-1}$-Lipschitz. -/
theorem lipschitzWith_signSmooth {ε : ℝ} (hε : ε ≠ 0) :
    LipschitzWith (NNReal.mk |ε|⁻¹ (by positivity))
      (fun x : ℝ ↦ x / Real.sqrt (x ^ 2 + ε ^ 2)) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + ε ^ 2))
      (ε ^ 2 / ((x ^ 2 + ε ^ 2) * Real.sqrt (x ^ 2 + ε ^ 2))) x := fun x ↦ by
    have hpos := sq_add_sq_pos hε x
    have hrt : 0 < Real.sqrt (x ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hpos
    refine ((hasDerivAt_id x).div (hasDerivAt_sqrt_sq_add_sq hε x) hrt.ne').congr_deriv ?_
    have hsq : Real.sqrt (x ^ 2 + ε ^ 2) ^ 2 = x ^ 2 + ε ^ 2 := Real.sq_sqrt hpos.le
    simp only [id_eq, hsq]
    field_simp [hrt.ne']
    rw [hsq]
    ring
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_
  rw [(hderiv x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]
  have hpos := sq_add_sq_pos hε x
  have hrt : 0 < Real.sqrt (x ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hnonneg : 0 ≤ ε ^ 2 / ((x ^ 2 + ε ^ 2) * Real.sqrt (x ^ 2 + ε ^ 2)) := by positivity
  rw [abs_of_nonneg hnonneg]
  have heps_le_rt : |ε| ≤ Real.sqrt (x ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  have hdenom : ε ^ 2 * |ε| ≤ (x ^ 2 + ε ^ 2) * Real.sqrt (x ^ 2 + ε ^ 2) :=
    mul_le_mul (by linarith [sq_nonneg x]) heps_le_rt (abs_nonneg ε) hpos.le
  have heps_pos : 0 < ε ^ 2 * |ε| := mul_pos (sq_pos_of_ne_zero hε) (abs_pos.mpr hε)
  calc
    ε ^ 2 / ((x ^ 2 + ε ^ 2) * Real.sqrt (x ^ 2 + ε ^ 2))
        ≤ ε ^ 2 / (ε ^ 2 * |ε|) := div_le_div_of_nonneg_left (sq_nonneg ε) heps_pos hdenom
    _ = |ε|⁻¹ := by have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε; field_simp [hε2]

end Analysis

namespace MeasureTheory

/-- For $\varepsilon \neq 0$, the smoothed inverse norm $z \mapsto (\|z\|^2 + \varepsilon^2)^{-1/2}$
is pseudo-Lipschitz of finite order on any seminormed additive commutative group. -/
theorem isPseudoLipschitzFiniteOrder_inv_sqrt_norm_sq_add_sq {E : Type*}
    [SeminormedAddCommGroup E] {ε : ℝ} (hε : ε ≠ 0) :
    IsPseudoLipschitzFiniteOrder (fun z : E ↦ (Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹) :=
  isPseudoLipschitzFiniteOrder_of_lipschitzWith (Analysis.lipschitzWith_inv_sqrt_norm_sq_add_sq hε)

/-- Adaptive gradient-normalization closure: if $m : E \to \mathbb{R}$ and $v : E \to F$ are
pseudo-Lipschitz of finite order and $\varepsilon \neq 0$, then
$z \mapsto m(z) / \sqrt{\|v(z)\|^2 + \varepsilon^2}$ is pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_div_sqrt_norm_sq_add_sq {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {m : E → ℝ} {v : E → F} {ε : ℝ}
    (hm : IsPseudoLipschitzFiniteOrder m) (hv : IsPseudoLipschitzFiniteOrder v) (hε : ε ≠ 0) :
    IsPseudoLipschitzFiniteOrder (fun z ↦ m z / Real.sqrt (‖v z‖ ^ 2 + ε ^ 2)) := by
  simpa only [div_eq_mul_inv, Function.comp_apply] using
    hm.mul ((isPseudoLipschitzFiniteOrder_inv_sqrt_norm_sq_add_sq hε).comp hv)

/-- For $\varepsilon \neq 0$, the smooth sign function $x \mapsto x / \sqrt{x^2 + \varepsilon^2}$
is pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_signSmooth {ε : ℝ} (hε : ε ≠ 0) :
    IsPseudoLipschitzFiniteOrder (fun x : ℝ ↦ x / Real.sqrt (x ^ 2 + ε ^ 2)) :=
  isPseudoLipschitzFiniteOrder_of_lipschitzWith (Analysis.lipschitzWith_signSmooth hε)

/-- For $\varepsilon \neq 0$, the scalar adaptive ratio
$(m, v) \mapsto m / \sqrt{v^2 + \varepsilon^2}$ on $\mathbb{R} \times \mathbb{R}$ is
pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_adamRatio {ε : ℝ} (hε : ε ≠ 0) :
    IsPseudoLipschitzFiniteOrder (fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 ^ 2 + ε ^ 2)) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    isPseudoLipschitzFiniteOrder_div_sqrt_norm_sq_add_sq
      (isPseudoLipschitzFiniteOrder_fst (F := ℝ) (G := ℝ))
      (isPseudoLipschitzFiniteOrder_snd (F := ℝ) (G := ℝ)) hε

/-- For any finite history index type $\iota$, weights $\alpha, w : \iota \to \mathbb{R}$, and
$\varepsilon \neq 0$, the weighted adaptive ratio
$g \mapsto (\sum_{i \in \iota} \alpha_i g_i) / \sqrt{\sum_{i \in \iota} (w_i g_i)^2 +
\varepsilon^2}$ is pseudo-Lipschitz of finite order on $\iota \to \mathbb{R}$. -/
theorem isPseudoLipschitzFiniteOrder_adamWeightedRatio {ι : Type*} [Fintype ι] (α w : ι → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    IsPseudoLipschitzFiniteOrder (fun g : ι → ℝ ↦
      (∑ i : ι, α i * g i) / Real.sqrt (∑ i : ι, (w i * g i) ^ 2 + ε ^ 2)) := by
  let m : (ι → ℝ) → ℝ := fun g ↦ ∑ i : ι, α i * g i
  have hm : IsPseudoLipschitzFiniteOrder m :=
    IsPseudoLipschitzFiniteOrder.finsetSum Finset.univ fun i _ ↦
      (isPseudoLipschitzFiniteOrder_eval i).const_mul (α i)
  let v : (ι → ℝ) → EuclideanSpace ℝ ι :=
    fun g ↦ (WithLp.equiv 2 (ι → ℝ)).symm (fun i ↦ w i * g i)
  have hvlip :
      LipschitzWith (NNReal.mk (Real.sqrt (∑ i : ι, (w i) ^ 2)) (Real.sqrt_nonneg _)) v := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro g h
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
    have hv_sq : ‖v g - v h‖ ^ 2 = ∑ i : ι, (w i * (g i - h i)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, mul_sub, Real.norm_eq_abs, sq_abs]
    have hle_sq : ‖v g - v h‖ ^ 2 ≤ (∑ i : ι, (w i) ^ 2) * ‖g - h‖ ^ 2 := by
      rw [hv_sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow]
      have hi : (g i - h i) ^ 2 ≤ ‖g - h‖ ^ 2 := by
        have h1 : |g i - h i| ≤ ‖g - h‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (g - h) i
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact mul_le_mul_of_nonneg_left hi (sq_nonneg (w i))
    calc
      ‖v g - v h‖ = Real.sqrt (‖v g - v h‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((∑ i : ι, (w i) ^ 2) * ‖g - h‖ ^ 2) := Real.sqrt_le_sqrt hle_sq
      _ = Real.sqrt (∑ i : ι, (w i) ^ 2) * ‖g - h‖ := by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)),
            Real.sqrt_sq (norm_nonneg _)]
  have hv : IsPseudoLipschitzFiniteOrder v := isPseudoLipschitzFiniteOrder_of_lipschitzWith hvlip
  have hnorm_sq : ∀ g : ι → ℝ, ‖v g‖ ^ 2 = ∑ i : ι, (w i * g i) ^ 2 := fun g ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, Real.norm_eq_abs, mul_pow]
  simpa only [m, hnorm_sq] using isPseudoLipschitzFiniteOrder_div_sqrt_norm_sq_add_sq hm hv hε

/-- The smooth softplus activation `Real.softplus` is pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_softplus : IsPseudoLipschitzFiniteOrder Real.softplus :=
  isPseudoLipschitzFiniteOrder_of_lipschitzWith Real.lipschitzWith_softplus

/-- The logistic sigmoid `Real.sigmoid` is pseudo-Lipschitz of finite order. -/
theorem isPseudoLipschitzFiniteOrder_sigmoid : IsPseudoLipschitzFiniteOrder Real.sigmoid :=
  isPseudoLipschitzFiniteOrder_of_lipschitzWith Real.lipschitzWith_sigmoid

end MeasureTheory
