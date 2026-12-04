/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Basic

/-!
# Generalized Proximal Momentum Acceleration: Weighted Summability and Cubic Strongly Convex Rates

For composite convex optimization `min_{x ∈ H} g(x) + ψ(x)` on a complete real Hilbert space `H`
with `L`-smooth `g` and proper lower semicontinuous convex regularizer `ψ : H → EReal`, this module
develops the high-friction generalized Nesterov forward–backward proximal-gradient scheme with
momentum coefficient `(k - 1) / (k + r - 1)` (`r ≥ 3`, equivalent to
`TauCeti.chambolleDossalWeight (r - 1)`):

* **Generalized Nesterov rational weights (`Optimization.genNesterovWeight`)**: correspondence
  between `TauCeti.chambolleDossalWeight (r - 1)` and momentum ratio `m / (m + r)` (`k = m + 1`),
  admissibility characterization `3 ≤ r`, and $O(1 / k^2)$ suboptimality decay
  `Optimization.compositeObj_sub_le_of_chambolleDossal`.
* **Discrete Lyapunov energy drop, weighted summability, and dense-block $o(1 / k^2)$ decay**:
  strict friction `3 < r` yields summability of `(k + r - 1) (F(x_k) - F(x^\star))`
  (`Optimization.summable_mul_compositeObj_sub_of_three_lt`), the exact series bound
  `(r - 1)^2 ‖x_0 - x^\star‖^2 / (2 s (r - 3))`
  (`Optimization.tsum_mul_compositeObj_sub_le_of_three_lt`), and vanishing geometric block infima
  `Optimization.tendsto_inf_sq_mul_compositeObj_sub_zero`.
* **Composite strongly convex proximal-gradient inequality and $O(1 / k^3)$ rate (`9 / 2 ≤ r`)**:
  strengthened proximal-gradient descent
  `Optimization.compositeObj_proxGradStep_sub_le_strongConvex` and cubic Lyapunov potential
  `Optimization.cubicProxLyapunov` establishing condition-number-free
  $O(1 / (s^{3/2} \sqrt{\mu} k^3))$ suboptimality decay
  `Optimization.compositeObj_sub_le_cubic_of_strongConvexOn`.

## Main declarations

- `Optimization.genNesterovWeight`,
  `Optimization.compositeObj_sub_le_of_chambolleDossal`,
  `Optimization.summable_mul_compositeObj_sub_of_three_lt`,
  `Optimization.tsum_mul_compositeObj_sub_le_of_three_lt`,
  `Optimization.tendsto_inf_sq_mul_compositeObj_sub_zero`.
- `Optimization.cubicProxRateConst`, `Optimization.cubicProxLyapunov`,
  `Optimization.compositeObj_proxGradStep_sub_le_strongConvex`,
  `Optimization.compositeObj_sub_le_cubic_of_strongConvexOn`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### Generalized Nesterov momentum weights (`r ≥ 3`) -/

section Weights

/-- Generalized Nesterov rational weight sequence `t_m = (m + r - 1) / (r - 1)` parameterized by
the friction constant `r : ℝ`, coinciding with `TauCeti.chambolleDossalWeight (r - 1)`. -/
def genNesterovWeight (r : ℝ) (m : ℕ) : ℝ := TauCeti.chambolleDossalWeight (r - 1) m

/-- Defining formula for `Optimization.genNesterovWeight`. -/
theorem genNesterovWeight_def (r : ℝ) (m : ℕ) :
    genNesterovWeight r m = TauCeti.chambolleDossalWeight (r - 1) m := rfl

/-- Function-level equality `genNesterovWeight r = TauCeti.chambolleDossalWeight (r - 1)`. -/
theorem genNesterovWeight_eq_chambolleDossalWeight (r : ℝ) :
    genNesterovWeight r = TauCeti.chambolleDossalWeight (r - 1) := rfl

/-- Explicit rational formula `genNesterovWeight r m = (m + (r - 1)) / (r - 1)`. -/
theorem genNesterovWeight_apply (r : ℝ) (m : ℕ) :
    genNesterovWeight r m = ((m : ℝ) + (r - 1)) / (r - 1) := by
  rw [genNesterovWeight_def, TauCeti.chambolleDossalWeight_def]

/-- Initial generalized Nesterov weight `genNesterovWeight r 0 = 1` whenever `r ≠ 1`. -/
@[simp] theorem genNesterovWeight_zero_of_ne_one {r : ℝ} (hr : r ≠ 1) :
    genNesterovWeight r 0 = 1 := by
  rw [genNesterovWeight_def]
  exact TauCeti.chambolleDossalWeight_zero_of_ne_zero (sub_ne_zero.2 hr)

/-- At `r = 2`, `genNesterovWeight 2 m = m + 1`. -/
@[simp] theorem genNesterovWeight_two (m : ℕ) : genNesterovWeight 2 m = (m : ℝ) + 1 := by
  rw [genNesterovWeight_def, show (2 : ℝ) - 1 = 1 by norm_num, TauCeti.chambolleDossalWeight_one]

/-- Admissibility equivalence: `genNesterovWeight r` satisfies `TauCeti.IsNesterovWeightSeq` iff
`3 ≤ r`. -/
theorem isNesterovWeightSeq_genNesterovWeight_iff {r : ℝ} :
    TauCeti.IsNesterovWeightSeq (genNesterovWeight r) ↔ 3 ≤ r := by
  rw [genNesterovWeight_eq_chambolleDossalWeight,
    TauCeti.isNesterovWeightSeq_chambolleDossalWeight_iff]
  constructor <;> intro h <;> linarith

/-- Momentum coefficient identity: for `1 < r` and `m : ℕ` (`k = m + 1`),
`((t_m - 1) / t_{m + 1}) = m / (m + r) = (k - 1) / (k + r - 1)`. -/
theorem genNesterovWeight_momentum_ratio {r : ℝ} (hr : 1 < r) (m : ℕ) :
    (TauCeti.chambolleDossalWeight (r - 1) m - 1) /
        TauCeti.chambolleDossalWeight (r - 1) (m + 1) = (m : ℝ) / ((m : ℝ) + r) := by
  have hr1 : r - 1 ≠ 0 := by linarith
  have hmr : (m : ℝ) + r ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [TauCeti.chambolleDossalWeight_def, TauCeti.chambolleDossalWeight_def, Nat.cast_add,
    Nat.cast_one, show (m : ℝ) + 1 + (r - 1) = (m : ℝ) + r by ring]
  field_simp; ring

end Weights

/-! ### Generalized Chambolle–Dossal $O(1/k^2)$ rate, weighted summability, and $o(1/k^2)$ blocks -/

section HighFrictionRate

private lemma chambolleDossal_weight_slack_eq (r : ℝ) (hr : r ≠ 1) (m : ℕ) :
    TauCeti.chambolleDossalWeight (r - 1) m ^ 2 -
        (TauCeti.chambolleDossalWeight (r - 1) (m + 1) ^ 2 -
          TauCeti.chambolleDossalWeight (r - 1) (m + 1)) =
      ((r - 3) * ((m + 1 : ℝ) + r - 1) + 1) / (r - 1) ^ 2 := by
  rw [TauCeti.chambolleDossalWeight_def, TauCeti.chambolleDossalWeight_def, Nat.cast_add,
    Nat.cast_one]
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr
  field_simp; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {g : H → ℝ} {gradg : H → H} {ψ : H → EReal} {s : ℝ≥0} {L r ρ : ℝ} {x y : ℕ → H} {xStar : H}

/-- **Generalized Chambolle–Dossal $O(1 / k^2)$ composite proximal-gradient rate (`3 ≤ r`).**
For `3 ≤ r` and step size `0 < s` with `s * L ≤ 1`, every minimizer `xStar` (`ψ xStar ≠ ⊤`)
satisfies `F(x_k) - F(xStar) ≤ (r - 1)^2 ‖x_0 - xStar‖^2 / (2 s (k + r - 2)^2)` for all `1 ≤ k`. -/
theorem compositeObj_sub_le_of_chambolleDossal (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hg_conv : ConvexOn ℝ Set.univ g)
    (hsL : (s : ℝ) * L ≤ 1) (hr : 3 ≤ r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj g ψ (x k) - TauCeti.compositeObj g ψ xStar ≤
      (r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2 / (2 * (s : ℝ) * ((k : ℝ) + r - 2) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine (TauCeti.compositeObj_sub_le_chambolleDossalWeight_of_isMin hψ hlsc hconv hs
    (fun w v ↦ hsmooth.apply_le_add_inner_add_div_norm_sq v w)
    (fun v z ↦ hg_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt v) z)
    hsL (by linarith) htraj hxStar_dom hxStar_min m).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + r - 2 = (m : ℝ) + (r - 1) by ring]

/-- **One-step discrete Lyapunov energy drop (`3 ≤ r`).** Along any generalized Nesterov
proximal-gradient trajectory with `TauCeti.chambolleDossalWeight (r - 1)`,
`E(m + 2) + 2 s [((r - 3)(m + r) + 1) / (r - 1)^2] (F(x_{m + 1}) - F(xStar)) ≤ E(m + 1)`. -/
theorem nesterovLyapunov_succ_add_mul_le_of_chambolleDossal (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hg_conv : ConvexOn ℝ Set.univ g)
    (hsL : (s : ℝ) * L ≤ 1) (hr : 3 ≤ r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤) (m : ℕ) :
    TauCeti.nesterovLyapunov g ψ s x (TauCeti.chambolleDossalWeight (r - 1)) xStar (m + 2) +
        2 * (s : ℝ) * (((r - 3) * ((m + 1 : ℝ) + r - 1) + 1) / (r - 1) ^ 2) *
          (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar) ≤
      TauCeti.nesterovLyapunov g ψ s x (TauCeti.chambolleDossalWeight (r - 1)) xStar (m + 1) := by
  have hone := TauCeti.two_mul_compositeObj_add_norm_nesterovAnchor_sq_le hψ hlsc hconv hs
    (fun w v ↦ hsmooth.apply_le_add_inner_add_div_norm_sq v w)
    (fun v z ↦ hg_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt v) z)
    hsL htraj hxStar_dom m
  rw [TauCeti.nesterovLyapunov_succ, TauCeti.nesterovLyapunov_succ,
    ← chambolleDossal_weight_slack_eq r (by linarith) m]
  linarith

/-- **Finite partial-sum weighted suboptimality bound (`3 < r`).** For every horizon `N : ℕ`,
`∑ m ∈ Finset.range N, ((m + 1) + r - 1) (F(x_{m + 1}) - F(xStar)) ≤
  (r - 1)^2 ‖x_0 - xStar‖^2 / (2 s (r - 3))`. -/
theorem sum_range_mul_compositeObj_sub_le_of_three_lt (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hg_conv : ConvexOn ℝ Set.univ g)
    (hsL : (s : ℝ) * L ≤ 1) (hr : 3 < r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    (N : ℕ) :
    ∑ m ∈ Finset.range N, ((m + 1 : ℝ) + r - 1) *
        (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar) ≤
      (r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2 / (2 * (s : ℝ) * (r - 3)) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hr3 : 0 < r - 3 := sub_pos.2 hr
  have hr1_pos : 0 < r - 1 := by linarith
  have hr1_sq : 0 < (r - 1) ^ 2 := pow_pos hr1_pos 2
  set t := TauCeti.chambolleDossalWeight (r - 1)
  set E := TauCeti.nesterovLyapunov g ψ s x t xStar
  set c := 2 * (s : ℝ) * (r - 3) / (r - 1) ^ 2
  set S_N := ∑ m ∈ Finset.range N, ((m + 1 : ℝ) + r - 1) *
    (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar)
  have htele : E (N + 1) + c * S_N ≤ E 1 := by
    dsimp only [S_N]; induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hdrop := nesterovLyapunov_succ_add_mul_le_of_chambolleDossal hψ hlsc hconv hs hsmooth
        hg_conv hsL hr.le htraj hxStar_dom n
      have hgap : 0 ≤ TauCeti.compositeObj g ψ (x (n + 1)) - TauCeti.compositeObj g ψ xStar :=
        sub_nonneg.2 (hxStar_min (x (n + 1))
          (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hs htraj n))
      have hcoef : c * ((n + 1 : ℝ) + r - 1) ≤
          2 * (s : ℝ) * (((r - 3) * ((n + 1 : ℝ) + r - 1) + 1) / (r - 1) ^ 2) := by
        dsimp only [c]
        linarith [show (0 : ℝ) ≤ 2 * (s : ℝ) / (r - 1) ^ 2 by positivity,
          show 2 * (s : ℝ) * (((r - 3) * ((n + 1 : ℝ) + r - 1) + 1) / (r - 1) ^ 2) -
            2 * (s : ℝ) * (r - 3) / (r - 1) ^ 2 * ((n + 1 : ℝ) + r - 1) =
            2 * (s : ℝ) / (r - 1) ^ 2 by ring]
      linarith [mul_le_mul_of_nonneg_right hcoef hgap]
  have hE1 : E 1 ≤ ‖x 0 - xStar‖ ^ 2 := TauCeti.nesterovLyapunov_one_le hψ hlsc hconv hs
    (fun w v ↦ hsmooth.apply_le_add_inner_add_div_norm_sq v w)
    (fun v z ↦ hg_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt v) z) hsL htraj hxStar_dom
  have hEN_nonneg : 0 ≤ E (N + 1) := by
    dsimp only [E]; rw [TauCeti.nesterovLyapunov_succ]
    have hgap : 0 ≤ TauCeti.compositeObj g ψ (x (N + 1)) - TauCeti.compositeObj g ψ xStar :=
      sub_nonneg.2 (hxStar_min (x (N + 1))
        (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hs htraj N))
    nlinarith [mul_nonneg (show 0 ≤ 2 * (s : ℝ) * t N ^ 2 by positivity) hgap,
      sq_nonneg ‖TauCeti.nesterovAnchor x t (N + 1) - xStar‖]
  have hprod : c * S_N ≤ ‖x 0 - xStar‖ ^ 2 := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc S_N * (2 * (s : ℝ) * (r - 3))
      = (r - 1) ^ 2 * (c * S_N) := by dsimp only [c]; have hr1_ne := hr1_pos.ne'; field_simp
    _ ≤ (r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2 := mul_le_mul_of_nonneg_left hprod hr1_sq.le

/-- **Weighted summability of suboptimality gaps for `3 < r`.** For strict high friction `3 < r`,
`m ↦ ((m + 1) + r - 1) * (F(x_{m + 1}) - F(xStar))` is summable over `ℕ`. -/
theorem summable_mul_compositeObj_sub_of_three_lt (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hg_conv : ConvexOn ℝ Set.univ g)
    (hsL : (s : ℝ) * L ≤ 1) (hr : 3 < r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℝ) + r - 1) *
      (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar)) := by
  refine summable_of_sum_range_le (fun m ↦ ?_) (fun N ↦
    sum_range_mul_compositeObj_sub_le_of_three_lt hψ hlsc hconv hs hsmooth hg_conv hsL hr htraj
      hxStar_dom hxStar_min N)
  exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) (sub_nonneg.2 (hxStar_min (x (m + 1))
    (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hs htraj m)))

/-- **Exact `tsum` bound on weighted suboptimality gaps (`3 < r`).**
`∑' m : ℕ, ((m + 1) + r - 1) * (F(x_{m + 1}) - F(xStar)) ≤
  (r - 1)^2 ‖x_0 - xStar‖^2 / (2 s (r - 3))`. -/
theorem tsum_mul_compositeObj_sub_le_of_three_lt (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hg_conv : ConvexOn ℝ Set.univ g)
    (hsL : (s : ℝ) * L ≤ 1) (hr : 3 < r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w) :
    (∑' m : ℕ, ((m + 1 : ℝ) + r - 1) *
        (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar)) ≤
      (r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2 / (2 * (s : ℝ) * (r - 3)) :=
  (summable_mul_compositeObj_sub_of_three_lt hψ hlsc hconv hs hsmooth hg_conv hsL hr htraj
    hxStar_dom hxStar_min).tsum_le_of_sum_range_le fun N ↦
    sum_range_mul_compositeObj_sub_le_of_three_lt hψ hlsc hconv hs hsmooth hg_conv hsL hr htraj
      hxStar_dom hxStar_min N

/-- **Dense-block $o(1 / k^2)$ suboptimality refinement (`3 < r`, `1 < ρ`).**
Along every geometric block `[ℓ + 1, ⌊ρ (ℓ + 1)⌋]`, the scaled suboptimality infimum
`inf_{k ∈ [ℓ + 1, max(ℓ + 1, ⌊ρ (ℓ + 1)⌋)]} k^2 (F(x_k) - F(xStar))` converges to `0` as `ℓ → ∞`. -/
theorem tendsto_inf_sq_mul_compositeObj_sub_zero (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hg_conv : ConvexOn ℝ Set.univ g)
    (hsL : (s : ℝ) * L ≤ 1) (hr : 3 < r) (hρ : 1 < ρ)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w) :
    Tendsto (fun ℓ : ℕ ↦
      Finset.inf' (Finset.Icc (ℓ + 1) (max (ℓ + 1) ⌊ρ * ((ℓ : ℝ) + 1)⌋₊)) ⟨ℓ + 1, by simp⟩
        (fun k ↦ (k : ℝ) ^ 2 *
          (TauCeti.compositeObj g ψ (x k) - TauCeti.compositeObj g ψ xStar)))
      atTop (𝓝 0) := by
  have hρ1 : 0 < ρ - 1 := sub_pos.2 hρ
  have hρ_pos : 0 < ρ := by linarith
  set S : ℕ → ℝ := fun m ↦ ((m + 1 : ℝ) + r - 1) *
    (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar)
  have htend := (summable_mul_compositeObj_sub_of_three_lt hψ hlsc hconv hs hsmooth hg_conv hsL hr
    htraj hxStar_dom hxStar_min).hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  set δ := ε * (ρ - 1) / (2 * ρ)
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := htend (δ / 2) (half_pos hδ)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (2 / (ρ - 1))
  refine ⟨max N₀ N₁, fun ℓ hℓ ↦ ?_⟩
  have hℓ0 : N₀ ≤ ℓ := (le_max_left N₀ N₁).trans hℓ
  have hℓ1 : N₁ ≤ ℓ := (le_max_right N₀ N₁).trans hℓ
  set a := Finset.inf' (Finset.Icc (ℓ + 1) (max (ℓ + 1) ⌊ρ * ((ℓ : ℝ) + 1)⌋₊)) ⟨ℓ + 1, by simp⟩
    (fun k ↦ (k : ℝ) ^ 2 * (TauCeti.compositeObj g ψ (x k) - TauCeti.compositeObj g ψ xStar))
  have ha_nonneg : 0 ≤ a := by
    refine Finset.le_inf' _ _ fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le'
      ((Nat.succ_le_succ (Nat.zero_le ℓ)).trans (Finset.mem_Icc.1 hk).1)
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hxStar_min (x (m + 1))
      (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hs htraj m)))
  have hgap_ρ : 2 ≤ (ρ - 1) * ((ℓ : ℝ) + 1) := by
    have hle : 2 / (ρ - 1) ≤ (ℓ : ℝ) + 1 := by linarith [hN₁, Nat.cast_le (α := ℝ).2 hℓ1]
    linarith [(div_le_iff₀ hρ1).1 hle]
  set U := ⌊ρ * ((ℓ : ℝ) + 1)⌋₊
  have hU_ge : ℓ + 3 ≤ U := Nat.le_floor (by push_cast; linarith)
  have hℓU : ℓ ≤ U := by omega
  have hmaxU : max (ℓ + 1) U = U := max_eq_right (by omega)
  have htail : ∑ m ∈ Finset.Ico ℓ U, S m < δ := by
    rw [Finset.sum_Ico_eq_sub _ hℓU]
    have hdU := hN₀ U (hℓ0.trans hℓU); have hdℓ := hN₀ ℓ hℓ0
    rw [Real.dist_eq] at hdU hdℓ; linarith [abs_lt.1 hdU, abs_lt.1 hdℓ]
  have hcard : (ρ - 1) / 2 * ((ℓ : ℝ) + 1) ≤ ((U - ℓ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hℓU]; linarith [Nat.lt_floor_add_one (ρ * ((ℓ : ℝ) + 1))]
  have hU_le : (U : ℝ) ≤ ρ * ((ℓ : ℝ) + 1) := Nat.floor_le (by positivity)
  have hterm_le : ∀ m ∈ Finset.Ico ℓ U, a / (ρ * ((ℓ : ℝ) + 1)) ≤ S m := fun m hm ↦ by
    have hm_bounds := Finset.mem_Ico.1 hm
    have hk_mem : m + 1 ∈ Finset.Icc (ℓ + 1) (max (ℓ + 1) U) := by
      rw [hmaxU, Finset.mem_Icc]; omega
    have hinf_le : a ≤ ((m + 1 : ℕ) : ℝ) ^ 2 *
        (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar) :=
      Finset.inf'_le _ hk_mem
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiv1 : a / (ρ * ((ℓ : ℝ) + 1)) ≤ a / ((m + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left ha_nonneg hm1_pos ((Nat.cast_le.2 hm_bounds.2).trans hU_le)
    have hdiv2 : a / ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) *
        (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar) := by
      rw [div_le_iff₀ hm1_pos]
      linarith [show ((m + 1 : ℕ) : ℝ) *
          (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar) *
          ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 *
          (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar) by ring]
    have hgap : 0 ≤ TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar :=
      sub_nonneg.2 (hxStar_min (x (m + 1))
        (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hs htraj m))
    have hdiv3 : ((m + 1 : ℕ) : ℝ) *
        (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar) ≤ S m := by
      dsimp only [S]; rw [Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith) hgap
    exact (hdiv1.trans hdiv2).trans hdiv3
  have hsum_low : ((U - ℓ : ℕ) : ℝ) * (a / (ρ * ((ℓ : ℝ) + 1))) ≤ ∑ m ∈ Finset.Ico ℓ U, S m := by
    simpa [Nat.card_Ico] using Finset.sum_le_sum hterm_le
  have hℓ1_ne : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  have hmul_low : a * ((ρ - 1) / (2 * ρ)) ≤ ((U - ℓ : ℕ) : ℝ) * (a / (ρ * ((ℓ : ℝ) + 1))) := by
    have hstep := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ a / (ρ * ((ℓ : ℝ) + 1)))
    rwa [show (ρ - 1) / 2 * ((ℓ : ℝ) + 1) * (a / (ρ * ((ℓ : ℝ) + 1))) =
      a * ((ρ - 1) / (2 * ρ)) by field_simp] at hstep
  have ha_lt : a < ε := lt_of_mul_lt_mul_right
    ((hmul_low.trans hsum_low).trans_lt (by simpa [δ, mul_div_assoc] using htail)) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ha_nonneg]; exact ha_lt

end HighFrictionRate

/-! ### Composite strongly convex proximal-gradient inequality and cubic $O(1/k^3)$ Lyapunov rate -/

section CubicStronglyConvexRate

private lemma forall_erealCompositeObj_le_of_isMin {H : Type*} {g : H → ℝ} {ψ : H → EReal}
    (hψ : TauCeti.IsProper ψ) {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    (z : H) : TauCeti.erealCompositeObj g ψ xStar ≤ TauCeti.erealCompositeObj g ψ z := by
  by_cases hz : ψ z = ⊤
  · rw [TauCeti.erealCompositeObj_def g ψ z, hz, EReal.coe_add_top]; exact le_top
  · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xStar) hxStar_dom,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot z) hz, EReal.coe_le_coe_iff]
    exact hxStar_min z hz

private def cubicProxCoeffB (r : ℝ) (k : ℕ) : ℝ :=
  (2 * r - 3) * (2 * (k : ℝ) - 3 * r + 3) * ((k : ℝ) - 2) / (16 * ((k : ℝ) + r - 2))

private lemma cubicProxCoeffB_nonneg {r : ℝ} (hr : 9 / 2 ≤ r) {k : ℕ}
    (hk : (3 * r - 3) / 2 ≤ (k : ℝ)) : 0 ≤ cubicProxCoeffB r k :=
  div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)

private lemma cubicProxCoeffB_mono_succ {r : ℝ} (hr : 9 / 2 ≤ r) {k : ℕ}
    (hk : (3 * r - 3) / 2 ≤ (k : ℝ)) : cubicProxCoeffB r k ≤ cubicProxCoeffB r (k + 1) := by
  dsimp only [cubicProxCoeffB]; rw [Nat.cast_add, Nat.cast_one]
  have hd0 : 0 < (k : ℝ) + r - 2 := by linarith
  have hd1 : 0 < (k : ℝ) + 1 + r - 2 := by linarith
  have hd0_ne := hd0.ne'; have hd1_ne := hd1.ne'
  have hf2_le : ((k : ℝ) - 2) / ((k : ℝ) + r - 2) ≤
      (((k : ℝ) + 1) - 2) / ((k : ℝ) + 1 + r - 2) := by rw [div_le_div_iff₀ hd0 hd1]; nlinarith
  have hprod := mul_le_mul (show 2 * (k : ℝ) - 3 * r + 3 ≤ 2 * ((k : ℝ) + 1) - 3 * r + 3 by
    linarith) hf2_le (div_nonneg (by linarith) hd0.le) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (2 * r - 3) / 16 by linarith)
  have hid1 : (2 * r - 3) / 16 * ((2 * (k : ℝ) - 3 * r + 3) * (((k : ℝ) - 2) / ((k : ℝ) + r - 2))) =
      (2 * r - 3) * (2 * (k : ℝ) - 3 * r + 3) * ((k : ℝ) - 2) / (16 * ((k : ℝ) + r - 2)) := by
    field_simp
  have hid2 : (2 * r - 3) / 16 * ((2 * ((k : ℝ) + 1) - 3 * r + 3) *
      ((((k : ℝ) + 1) - 2) / ((k : ℝ) + 1 + r - 2))) =
      (2 * r - 3) * (2 * ((k : ℝ) + 1) - 3 * r + 3) * (((k : ℝ) + 1) - 2) /
        (16 * ((k : ℝ) + 1 + r - 2)) := by field_simp
  rwa [hid1, hid2] at hmul

private lemma rpow_three_halves_eq {a : ℝ} (ha : 0 < a) : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Explicit rate constant `C(r) = 7 * (r - 1) ^ 3` governing the $O(1 / k^3)$ suboptimality
bound of generalized Nesterov proximal-gradient methods for `9 / 2 ≤ r`. -/
def cubicProxRateConst (r : ℝ) : ℝ := 7 * (r - 1) ^ 3

/-- Defining formula for `Optimization.cubicProxRateConst`. -/
theorem cubicProxRateConst_def (r : ℝ) : cubicProxRateConst r = 7 * (r - 1) ^ 3 := rfl

/-- At `r = 1`, `cubicProxRateConst 1 = 0`. -/
@[simp] theorem cubicProxRateConst_one : cubicProxRateConst 1 = 0 := by
  rw [cubicProxRateConst_def]; norm_num

/-- Positivity `0 < cubicProxRateConst r` for every `1 < r`. -/
theorem cubicProxRateConst_pos {r : ℝ} (hr : 1 < r) : 0 < cubicProxRateConst r := by
  rw [cubicProxRateConst_def]; have hr1 : 0 < r - 1 := sub_pos.2 hr; positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cubic Lyapunov anchor vector `2(k + r - 1) y_k - (2k + 1) x_k - (2r - 3) xStar`
for generalized Nesterov proximal-gradient trajectories. -/
def cubicProxAnchor (r : ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) : H :=
  (2 * ((k : ℝ) + r - 1)) • y k - (2 * (k : ℝ) + 1) • x k - (2 * r - 3) • xStar

/-- Defining formula for `Optimization.cubicProxAnchor`. -/
theorem cubicProxAnchor_def (r : ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) :
    cubicProxAnchor r x y xStar k =
      (2 * ((k : ℝ) + r - 1)) • y k - (2 * (k : ℝ) + 1) • x k - (2 * r - 3) • xStar := rfl

/-- At a stationary constant sequence, `cubicProxAnchor` vanishes. -/
@[simp] theorem cubicProxAnchor_const_self (r : ℝ) (xStar : H) (k : ℕ) :
    cubicProxAnchor r (Function.const ℕ xStar) (Function.const ℕ xStar) xStar k = 0 := by
  rw [cubicProxAnchor_def]
  change (2 * ((k : ℝ) + r - 1)) • xStar - (2 * (k : ℝ) + 1) • xStar - (2 * r - 3) • xStar = 0
  module

/-- Centered representation `2(k + r - 1) • (y_k - xStar) - (2k + 1) • (x_k - xStar)`. -/
theorem cubicProxAnchor_eq_sub (r : ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) :
    cubicProxAnchor r x y xStar k =
      (2 * ((k : ℝ) + r - 1)) • (y k - xStar) - (2 * (k : ℝ) + 1) • (x k - xStar) := by
  rw [cubicProxAnchor_def]; module

/-- Norm-squared anchor potential `Δ_k = ((2k + 3r - 5) / 16) * ‖cubicProxAnchor r x y xStar k‖^2`
appearing in the cubic strongly convex proximal Lyapunov functional. -/
def cubicProxDelta (r : ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 3 * r - 5) / 16 * ‖cubicProxAnchor r x y xStar k‖ ^ 2

/-- Defining formula for `Optimization.cubicProxDelta`. -/
theorem cubicProxDelta_def (r : ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) :
    cubicProxDelta r x y xStar k =
      (2 * (k : ℝ) + 3 * r - 5) / 16 * ‖cubicProxAnchor r x y xStar k‖ ^ 2 := rfl

/-- At a stationary constant sequence, `cubicProxDelta` vanishes. -/
@[simp] theorem cubicProxDelta_const_self (r : ℝ) (xStar : H) (k : ℕ) :
    cubicProxDelta r (Function.const ℕ xStar) (Function.const ℕ xStar) xStar k = 0 := by
  rw [cubicProxDelta_def, cubicProxAnchor_const_self, norm_zero, sq, mul_zero, mul_zero]

/-- Discrete cubic Lyapunov energy functional for composite strongly convex generalized Nesterov
acceleration: `E_3(k) = (s (2k + 3r - 5) (2k + 2r - 5)^2 / 8) (F(x_k) - F(xStar)) + Δ_k`. -/
def cubicProxLyapunov (g : H → ℝ) (ψ : H → EReal) (s : ℝ≥0) (r : ℝ) (x y : ℕ → H) (xStar : H)
    (k : ℕ) : ℝ :=
  (s : ℝ) * (2 * (k : ℝ) + 3 * r - 5) * (2 * (k : ℝ) + 2 * r - 5) ^ 2 / 8 *
      (TauCeti.compositeObj g ψ (x k) - TauCeti.compositeObj g ψ xStar) +
    cubicProxDelta r x y xStar k

/-- Defining formula for `Optimization.cubicProxLyapunov`. -/
theorem cubicProxLyapunov_def (g : H → ℝ) (ψ : H → EReal) (s : ℝ≥0) (r : ℝ) (x y : ℕ → H)
    (xStar : H) (k : ℕ) :
    cubicProxLyapunov g ψ s r x y xStar k =
      (s : ℝ) * (2 * (k : ℝ) + 3 * r - 5) * (2 * (k : ℝ) + 2 * r - 5) ^ 2 / 8 *
          (TauCeti.compositeObj g ψ (x k) - TauCeti.compositeObj g ψ xStar) +
        cubicProxDelta r x y xStar k := rfl

/-- At a stationary constant sequence, `cubicProxLyapunov` vanishes. -/
@[simp] theorem cubicProxLyapunov_const_self (g : H → ℝ) (ψ : H → EReal) (s : ℝ≥0) (r : ℝ)
    (xStar : H) (k : ℕ) :
    cubicProxLyapunov g ψ s r (Function.const ℕ xStar) (Function.const ℕ xStar) xStar k = 0 := by
  rw [cubicProxLyapunov_def, Function.const_apply, sub_self, mul_zero, cubicProxDelta_const_self,
    add_zero]

private lemma convexOn_of_strongConvexOn {g : H → ℝ} {gradg : H → H} {L μ : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hstrong : StrongConvexOn Set.univ μ g)
    (hμ : 0 ≤ μ) : ConvexOn ℝ Set.univ g :=
  TauCeti.convexOn_univ_of_forall_add_inner_le fun u v ↦ by
    have hst := hstrong.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v
    linarith [mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg ‖v - u‖)]

private lemma cubicProxAnchor_step_diff_sq {gradg : H → H} {ψ : H → EReal} {s : ℝ≥0} {r : ℝ}
    {x y : ℕ → H} (hs : 0 < s) (hr : 1 < r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (xStar : H) (n : ℕ) :
    ‖cubicProxAnchor r x y xStar (n + 2)‖ ^ 2 - ‖cubicProxAnchor r x y xStar (n + 1)‖ ^ 2 =
      -((2 * ((n + 2 : ℕ) : ℝ) + 2 * r - 5) * (s : ℝ)) *
          ⟪TauCeti.gradMapping gradg ψ s (y (n + 1)),
            (2 : ℝ) • ((2 * r - 3) • (x (n + 1) - xStar) +
              (2 * ((n + 2 : ℕ) : ℝ) + 2 * r - 5) • (y (n + 1) - x (n + 1)))⟫ +
        (2 * ((n + 2 : ℕ) : ℝ) + 2 * r - 5) ^ 2 * (s : ℝ) ^ 2 *
          ‖TauCeti.gradMapping gradg ψ s (y (n + 1))‖ ^ 2 -
        ⟪y (n + 1) - x (n + 1),
          (2 : ℝ) • ((2 * r - 3) • (x (n + 1) - xStar) +
            (2 * ((n + 2 : ℕ) : ℝ) + 2 * r - 5) • (y (n + 1) - x (n + 1))) +
              (y (n + 1) - x (n + 1))⟫ := by
  set k : ℝ := ((n + 2 : ℕ) : ℝ)
  set X₁ : H := x (n + 1) - xStar; set D : H := y (n + 1) - x (n + 1)
  set G : H := TauCeti.gradMapping gradg ψ s (y (n + 1))
  set c : ℝ := 2 * k + 2 * r - 5; set A : H := (2 * r - 3) • X₁ + c • D
  have hv1 : cubicProxAnchor r x y xStar (n + 1) = A + D := by
    rw [cubicProxAnchor_eq_sub]; dsimp only [A, c, k, X₁, D]; push_cast; module
  have hv2 : cubicProxAnchor r x y xStar (n + 2) = A - (c * (s : ℝ)) • G := by
    rw [cubicProxAnchor_eq_sub]
    have hy2 : y (n + 2) = x (n + 2) +
        (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + r)) • (x (n + 2) - x (n + 1)) := by
      simpa only [genNesterovWeight_momentum_ratio hr (n + 1)] using htraj.y_succ (n + 1)
    have hnr_ne : ((n + 1 : ℕ) : ℝ) + r ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
    have hy2_smul : (2 * (((n + 2 : ℕ) : ℝ) + r - 1)) • (y (n + 2) - xStar) =
        (2 * (((n + 1 : ℕ) : ℝ) + r)) • (x (n + 2) - xStar) +
          (2 * ((n + 1 : ℕ) : ℝ)) • ((x (n + 2) - xStar) - X₁) := by
      have hcoef : 2 * (((n + 2 : ℕ) : ℝ) + r - 1) = 2 * (((n + 1 : ℕ) : ℝ) + r) := by
        push_cast; ring
      have hdiff : x (n + 2) - x (n + 1) = (x (n + 2) - xStar) - X₁ := by dsimp only [X₁]; abel
      have hmul_div : 2 * (((n + 1 : ℕ) : ℝ) + r) *
          (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + r)) = 2 * ((n + 1 : ℕ) : ℝ) := by field_simp
      rw [hcoef, hy2, hdiff, add_sub_right_comm, smul_add, smul_smul, hmul_div]
    have hx2 : x (n + 2) - xStar = X₁ + D - (s : ℝ) • G := by
      rw [htraj.x_succ (n + 1), TauCeti.proxGradStep_eq_sub_smul_gradMapping gradg ψ hs (y (n + 1))]
      dsimp only [X₁, D, G]; abel
    rw [hy2_smul, hx2]; dsimp only [A, c, k]; push_cast; module
  have hc_nn : 0 ≤ c * (s : ℝ) :=
    mul_nonneg (by dsimp only [c, k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
      (NNReal.coe_nonneg s)
  have h1 := norm_sub_sq_real A ((c * (s : ℝ)) • G); have h2 := norm_add_sq_real A D
  have hG_norm : ‖(c * (s : ℝ)) • G‖ ^ 2 = c ^ 2 * (s : ℝ) ^ 2 * ‖G‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc_nn, mul_pow, mul_pow]
  have hAG : 2 * ⟪A, (c * (s : ℝ)) • G⟫ = (c * (s : ℝ)) * ⟪G, (2 : ℝ) • A⟫ := by
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm A G]; ring
  have hAD : 2 * ⟪A, D⟫ + ‖D‖ ^ 2 = ⟪D, (2 : ℝ) • A + D⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm A D]
  rw [hv1, hv2]; linarith

private lemma pi_one_add_pi_two_le {r : ℝ} (hr : 9 / 2 ≤ r) (x y : ℕ → H) (xStar : H) (n : ℕ)
    (hy1 : y (n + 1) = x (n + 1) + ((n : ℝ) / ((n : ℝ) + r)) • (x (n + 1) - x n)) :
    -((2 * ((n + 2 : ℕ) : ℝ) + 3 * r - 5) / 16) *
        ⟪y (n + 1) - x (n + 1),
          (2 : ℝ) • ((2 * r - 3) • (x (n + 1) - xStar) +
            (2 * ((n + 2 : ℕ) : ℝ) + 2 * r - 5) • (y (n + 1) - x (n + 1))) +
              (y (n + 1) - x (n + 1))⟫ +
        1 / 8 * ‖cubicProxAnchor r x y xStar (n + 1)‖ ^ 2 ≤
      (2 * r - 3) ^ 2 / 8 * ‖y (n + 1) - xStar‖ ^ 2 +
        cubicProxCoeffB r (n + 2) * (‖x (n + 1) - xStar‖ ^ 2 - ‖x n - xStar‖ ^ 2) := by
  set k : ℝ := ((n + 2 : ℕ) : ℝ); set X₁ : H := x (n + 1) - xStar
  set D : H := y (n + 1) - x (n + 1); set A : H := (2 * r - 3) • X₁ + (2 * k + 2 * r - 5) • D
  set Y₁ : H := y (n + 1) - xStar; set X₀ : H := x n - xStar; set E : H := x (n + 1) - x n
  have hnr_pos : 0 < (n : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnr_ne : (n : ℝ) + r ≠ 0 := hnr_pos.ne'
  have hD_eq : D = ((n : ℝ) / ((n : ℝ) + r)) • E := by
    dsimp only [D, E]; rw [hy1, add_sub_cancel_left]
  have hY₁_eq : Y₁ = X₁ + D := by dsimp only [Y₁, X₁, D]; abel
  have hv1 : cubicProxAnchor r x y xStar (n + 1) = (2 * r - 3) • Y₁ + (2 * k - 1) • D := by
    rw [cubicProxAnchor_eq_sub, hY₁_eq]; dsimp only [X₁, D, k]; push_cast; module
  have h2AD : (2 : ℝ) • A + D = (4 * r - 6) • X₁ + (4 * k + 4 * r - 9) • D := by
    dsimp only [A]; module
  have hpi1 : ⟪D, (2 : ℝ) • A + D⟫ =
      (4 * r - 6) * ⟪X₁, D⟫ + (4 * k + 4 * r - 9) * ‖D‖ ^ 2 := by
    rw [h2AD, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm D X₁]
  have hpi2 : ‖cubicProxAnchor r x y xStar (n + 1)‖ ^ 2 =
      (2 * r - 3) ^ 2 * ‖Y₁‖ ^ 2 + 2 * (2 * r - 3) * (2 * k - 1) * ⟪X₁, D⟫ +
        (2 * k - 1) * (2 * k + 4 * r - 7) * ‖D‖ ^ 2 := by
    rw [hv1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by dsimp only [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]),
      mul_pow, mul_pow, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hYD : ⟪Y₁, D⟫ = ⟪X₁, D⟫ + ‖D‖ ^ 2 := by
      rw [hY₁_eq, inner_add_left, real_inner_self_eq_norm_sq]
    rw [hYD]; ring
  have hXD : 2 * ⟪X₁, D⟫ = ((n : ℝ) / ((n : ℝ) + r)) * (‖X₁‖ ^ 2 - ‖X₀‖ ^ 2 + ‖E‖ ^ 2) := by
    have hX₀ : X₀ = X₁ - E := by dsimp only [X₀, X₁, E]; abel
    have hns := norm_sub_sq_real X₁ E; rw [← hX₀] at hns
    have hXE : 2 * ⟪X₁, E⟫ = ‖X₁‖ ^ 2 - ‖X₀‖ ^ 2 + ‖E‖ ^ 2 := by linarith [hns]
    rw [hD_eq, real_inner_smul_right, show 2 * ((n : ℝ) / ((n : ℝ) + r) * ⟪X₁, E⟫) =
      ((n : ℝ) / ((n : ℝ) + r)) * (2 * ⟪X₁, E⟫) by ring, hXE]
  have hD_sq : ‖D‖ ^ 2 = ((n : ℝ) / ((n : ℝ) + r)) ^ 2 * ‖E‖ ^ 2 := by
    rw [hD_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  set u : ℝ := r - 9 / 2; have hu : 0 ≤ u := sub_nonneg.2 hr
  set Q : ℝ := (n : ℝ) * ((7 * u ^ 2 + 39 * u + 215 / 4) * (n : ℝ) +
    (3 * u ^ 3 + 29 * u ^ 2 + 357 / 4 * u + 351 / 4))
  have hQ_nonneg : 0 ≤ Q * ‖E‖ ^ 2 / (8 * ((n : ℝ) + r) ^ 2) := by positivity
  have hid : ((2 * r - 3) ^ 2 / 8 * ‖Y₁‖ ^ 2 +
      cubicProxCoeffB r (n + 2) * (‖X₁‖ ^ 2 - ‖X₀‖ ^ 2)) -
      (-((2 * k + 3 * r - 5) / 16) * ⟪D, (2 : ℝ) • A + D⟫ +
        1 / 8 * ‖cubicProxAnchor r x y xStar (n + 1)‖ ^ 2) =
      Q * ‖E‖ ^ 2 / (8 * ((n : ℝ) + r) ^ 2) := by
    rw [hpi1, hpi2, show ⟪X₁, D⟫ = (2 * ⟪X₁, D⟫) / 2 by ring, hXD, hD_sq]
    dsimp only [cubicProxCoeffB, Q, u, k]; push_cast
    rw [show (n : ℝ) + 2 + r - 2 = (n : ℝ) + r by ring]; field_simp; ring
  linarith

variable {g : H → ℝ} {gradg : H → H} {ψ : H → EReal} {s : ℝ≥0} {L μ r : ℝ}
  {x y : ℕ → H} {xStar : H}

/-- **Composite quadratic growth at a global minimizer.** When `g` is `μ`-strongly convex (`0 ≤ μ`)
and `L`-smooth, and `ψ` is proper convex, every minimizer `xStar` (`ψ xStar ≠ ⊤`) satisfies
`(μ / 2) ‖w - xStar‖^2 ≤ F(w) - F(xStar)` for all `w` with `ψ w ≠ ⊤`. -/
theorem half_mul_norm_sub_sq_le_compositeObj_sub (hψ : TauCeti.IsProper ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hsmooth : TauCeti.HasLipschitzGrad L g gradg)
    (hstrong : StrongConvexOn Set.univ μ g) (hμ : 0 ≤ μ) (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    {w : H} (hw : ψ w ≠ ⊤) :
    μ / 2 * ‖w - xStar‖ ^ 2 ≤ TauCeti.compositeObj g ψ w - TauCeti.compositeObj g ψ xStar := by
  have hg_conv := convexOn_of_strongConvexOn hsmooth hstrong hμ
  have hsub := (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hψ hconv hg_conv
    hsmooth.hasFDerivAt xStar).2 (forall_erealCompositeObj_le_of_isMin hψ hxStar_dom hxStar_min)
  have hψ_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hw
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm (gradg xStar) (w - xStar)] at hψ_le
  have hg_le := hstrong.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar) w
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]; linarith

variable [CompleteSpace H]

/-- **Strengthened strongly convex proximal-gradient descent inequality.**
For `μ`-strongly convex `L`-smooth `g`, proper lower semicontinuous convex `ψ`, `0 < s` with
`s * L ≤ 1`, and any `y x : H` with `ψ x ≠ ⊤`,
`F(proxGradStep gradg ψ s y) ≤ F(x) + ⟪G_s(y), y - x⟫ - (s / 2) ‖G_s(y)‖^2 - (μ / 2) ‖y - x‖^2`. -/
theorem compositeObj_proxGradStep_sub_le_strongConvex (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hstrong : StrongConvexOn Set.univ μ g)
    (hsL : (s : ℝ) * L ≤ 1) (y : H) {x : H} (hx : ψ x ≠ ⊤) :
    TauCeti.compositeObj g ψ (TauCeti.proxGradStep gradg ψ s y) ≤
      TauCeti.compositeObj g ψ x + ⟪TauCeti.gradMapping gradg ψ s y, y - x⟫ -
        (s : ℝ) / 2 * ‖TauCeti.gradMapping gradg ψ s y‖ ^ 2 - μ / 2 * ‖y - x‖ ^ 2 := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs; have hs_ne : (s : ℝ) ≠ 0 := hs'.ne'
  have hthree := TauCeti.compositeObj_proxGradStep_sub_le hψ hlsc hconv hs
    hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ hstrong.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v) y hx
  set G := TauCeti.gradMapping gradg ψ s y
  have hstep : TauCeti.proxGradStep gradg ψ s y - x = (y - x) - (s : ℝ) • G := by
    rw [TauCeti.proxGradStep_eq_sub_smul_gradMapping gradg ψ hs y]; abel
  have hnorm : ‖TauCeti.proxGradStep gradg ψ s y - x‖ ^ 2 =
      ‖y - x‖ ^ 2 - 2 * (s : ℝ) * ⟪G, y - x⟫ + (s : ℝ) ^ 2 * ‖G‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (y - x) G, norm_smul,
      Real.norm_of_nonneg hs'.le, mul_pow]; ring
  have hmul := mul_le_mul_of_nonneg_left hthree (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))
  have hrhs : 2 * (s : ℝ) * ((1 / (2 * (s : ℝ))) * ((1 - (s : ℝ) * μ) * ‖y - x‖ ^ 2 -
      ‖TauCeti.proxGradStep gradg ψ s y - x‖ ^ 2 -
      (1 - (s : ℝ) * L) * ‖TauCeti.proxGradStep gradg ψ s y - y‖ ^ 2)) =
      2 * (s : ℝ) * (⟪G, y - x⟫ - (s : ℝ) / 2 * ‖G‖ ^ 2 - μ / 2 * ‖y - x‖ ^ 2) -
        (1 - (s : ℝ) * L) * ‖TauCeti.proxGradStep gradg ψ s y - y‖ ^ 2 := by
    rw [hnorm]; field_simp; ring
  rw [hrhs] at hmul
  have hscaled : 2 * (s : ℝ) *
      (TauCeti.compositeObj g ψ (TauCeti.proxGradStep gradg ψ s y) - TauCeti.compositeObj g ψ x) ≤
      2 * (s : ℝ) * (⟪G, y - x⟫ - (s : ℝ) / 2 * ‖G‖ ^ 2 - μ / 2 * ‖y - x‖ ^ 2) := by
    linarith [mul_nonneg (sub_nonneg.2 hsL) (sq_nonneg ‖TauCeti.proxGradStep gradg ψ s y - y‖)]
  linarith [le_of_mul_le_mul_left hscaled (by positivity : (0 : ℝ) < 2 * (s : ℝ))]

private lemma cubicProxLyapunov_step_le (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hstrong : StrongConvexOn Set.univ μ g)
    (hμ : 0 < μ) (hsL : (s : ℝ) * L ≤ 1) (hr : 9 / 2 ≤ r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    {n : ℕ} (hk_mu : 2 * r - 3 ≤ 2 * (s : ℝ) * μ * ((n + 2 : ℕ) : ℝ) ^ 2) :
    cubicProxLyapunov g ψ s r x y xStar (n + 2) ≤ cubicProxLyapunov g ψ s r x y xStar (n + 1) +
      cubicProxCoeffB r (n + 2) * (‖x (n + 1) - xStar‖ ^ 2 - ‖x n - xStar‖ ^ 2) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  set k : ℝ := ((n + 2 : ℕ) : ℝ)
  have hk_ge2 : (2 : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx1_dom : ψ (x (n + 1)) ≠ ⊤ :=
    TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hs htraj n
  have hstr1 := compositeObj_proxGradStep_sub_le_strongConvex hψ hlsc hconv hs hsmooth hstrong
    hsL (y (n + 1)) hx1_dom
  have hstr0 := compositeObj_proxGradStep_sub_le_strongConvex hψ hlsc hconv hs hsmooth hstrong
    hsL (y (n + 1)) hxStar_dom
  rw [show TauCeti.proxGradStep gradg ψ s (y (n + 1)) = x (n + 2) from (htraj.x_succ (n + 1)).symm]
    at hstr1 hstr0
  set G := TauCeti.gradMapping gradg ψ s (y (n + 1)); set X₁ := x (n + 1) - xStar
  set D := y (n + 1) - x (n + 1); set c := 2 * k + 2 * r - 5
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  set A := (2 * r - 3) • X₁ + c • D
  have hcomb_vec : (4 * k - 4) • D + (4 * r - 6) • (y (n + 1) - xStar) = (2 : ℝ) • A := by
    dsimp only [A, c, X₁, D]; module
  have hinner_comb : (4 * k - 4) * ⟪G, D⟫ + (4 * r - 6) * ⟪G, y (n + 1) - xStar⟫ =
      ⟪G, (2 : ℝ) • A⟫ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb_vec]
  set F2 := TauCeti.compositeObj g ψ (x (n + 2)) - TauCeti.compositeObj g ψ xStar
  set F1 := TauCeti.compositeObj g ψ (x (n + 1)) - TauCeti.compositeObj g ψ xStar
  have hF_comb : 2 * c * F2 - (4 * k - 4) * F1 ≤
      ⟪G, (2 : ℝ) • A⟫ - (s : ℝ) * c * ‖G‖ ^ 2 - μ * (2 * r - 3) * ‖y (n + 1) - xStar‖ ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left hstr1 (show 0 ≤ 4 * k - 4 by linarith)
    have hm0 := mul_le_mul_of_nonneg_left hstr0 (show 0 ≤ 4 * r - 6 by linarith)
    have hd_nn : 0 ≤ μ * (2 * k - 2) * ‖D‖ ^ 2 :=
      mul_nonneg (mul_nonneg hμ.le (by linarith)) (sq_nonneg _)
    have h2c : (4 * k - 4) + (4 * r - 6) = 2 * c := by dsimp only [c]; ring
    dsimp only [F2, F1, D] at hm1 hd_nn hinner_comb ⊢; linarith [hinner_comb, h2c]
  set wt : ℝ := (2 * k + 3 * r - 5) / 16
  have hwt_pos : 0 < wt := by dsimp only [wt]; linarith
  have hF_scaled := mul_le_mul_of_nonneg_left hF_comb (by positivity : 0 ≤ (s : ℝ) * wt * c)
  have hdelta_id : cubicProxDelta r x y xStar (n + 2) - cubicProxDelta r x y xStar (n + 1) =
      wt * (‖cubicProxAnchor r x y xStar (n + 2)‖ ^ 2 -
        ‖cubicProxAnchor r x y xStar (n + 1)‖ ^ 2) +
        1 / 8 * ‖cubicProxAnchor r x y xStar (n + 1)‖ ^ 2 := by
    rw [cubicProxDelta_def, cubicProxDelta_def]; dsimp only [wt, k]; push_cast; ring
  have hv_diff : ‖cubicProxAnchor r x y xStar (n + 2)‖ ^ 2 -
      ‖cubicProxAnchor r x y xStar (n + 1)‖ ^ 2 =
      -(c * (s : ℝ)) * ⟪G, (2 : ℝ) • A⟫ + c ^ 2 * (s : ℝ) ^ 2 * ‖G‖ ^ 2 -
        ⟪D, (2 : ℝ) • A + D⟫ :=
    cubicProxAnchor_step_diff_sq hs (by linarith : 1 < r) htraj xStar n
  have hy1_eq : y (n + 1) = x (n + 1) + ((n : ℝ) / ((n : ℝ) + r)) • (x (n + 1) - x n) := by
    simpa only [genNesterovWeight_momentum_ratio (by linarith : 1 < r) n] using htraj.y_succ n
  have hpi : -wt * ⟪D, (2 : ℝ) • A + D⟫ + 1 / 8 * ‖cubicProxAnchor r x y xStar (n + 1)‖ ^ 2 ≤
      (2 * r - 3) ^ 2 / 8 * ‖y (n + 1) - xStar‖ ^ 2 +
        cubicProxCoeffB r (n + 2) * (‖X₁‖ ^ 2 - ‖x n - xStar‖ ^ 2) :=
    pi_one_add_pi_two_le hr x y xStar n hy1_eq
  rw [hv_diff] at hdelta_id
  have hcancel : wt * (-(c * (s : ℝ)) * ⟪G, (2 : ℝ) • A⟫ + c ^ 2 * (s : ℝ) ^ 2 * ‖G‖ ^ 2 -
      ⟪D, (2 : ℝ) • A + D⟫) + (s : ℝ) * wt * c * (⟪G, (2 : ℝ) • A⟫ - (s : ℝ) * c * ‖G‖ ^ 2 -
        μ * (2 * r - 3) * ‖y (n + 1) - xStar‖ ^ 2) =
      -wt * ⟪D, (2 : ℝ) • A + D⟫ -
        (s : ℝ) * wt * c * (μ * (2 * r - 3)) * ‖y (n + 1) - xStar‖ ^ 2 := by ring
  have hY_dom : (2 * r - 3) ^ 2 / 8 ≤ (s : ℝ) * wt * c * (μ * (2 * r - 3)) := by
    have h2k2 : 2 * k ^ 2 ≤ (2 * k + 3 * r - 5) / 2 * c := by dsimp only [c]; nlinarith
    have hsmu : 2 * r - 3 ≤ (s : ℝ) * μ * ((2 * k + 3 * r - 5) / 2 * c) :=
      hk_mu.trans (by linarith [mul_le_mul_of_nonneg_left h2k2 (by positivity : 0 ≤ (s : ℝ) * μ)])
    have hmul := mul_le_mul_of_nonneg_left hsmu (by linarith : 0 ≤ (2 * r - 3) / 8)
    dsimp only [wt]
    linarith [show (2 * r - 3) / 8 * ((s : ℝ) * μ * ((2 * k + 3 * r - 5) / 2 * c)) =
      (s : ℝ) * ((2 * k + 3 * r - 5) / 16) * c * (μ * (2 * r - 3)) by ring,
      show (2 * r - 3) / 8 * (2 * r - 3) = (2 * r - 3) ^ 2 / 8 by ring]
  have hY_le := mul_le_mul_of_nonneg_right hY_dom (sq_nonneg ‖y (n + 1) - xStar‖)
  set u : ℝ := r - 9 / 2; have hu : 0 ≤ u := sub_nonneg.2 hr
  set Ak : ℝ := (s : ℝ) / 8 * (8 * u * k ^ 2 + (20 * u ^ 2 + 54 * u + 42) * k +
    (12 * u ^ 3 + 62 * u ^ 2 + 122 * u + 94))
  have hF1_nn : 0 ≤ F1 := sub_nonneg.2 (hxStar_min (x (n + 1)) hx1_dom)
  have hAk_nn : 0 ≤ Ak * F1 := by positivity
  have hAk_id : (s : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 3 * r - 5) *
      (2 * ((n + 1 : ℕ) : ℝ) + 2 * r - 5) ^ 2 / 8 - (s : ℝ) * wt * c * (4 * k - 4) = Ak := by
    dsimp only [Ak, u, wt, c, k]; push_cast; ring
  have hlhs_expand : (s : ℝ) * wt * c * (2 * c * F2 - (4 * k - 4) * F1) =
      (s : ℝ) * (2 * k + 3 * r - 5) * c ^ 2 / 8 * F2 - (s : ℝ) * wt * c * (4 * k - 4) * F1 := by
    dsimp only [wt]; ring
  rw [cubicProxLyapunov_def, cubicProxLyapunov_def]
  change (s : ℝ) * (2 * k + 3 * r - 5) * c ^ 2 / 8 * F2 + cubicProxDelta r x y xStar (n + 2) ≤
    (s : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 3 * r - 5) *
      (2 * ((n + 1 : ℕ) : ℝ) + 2 * r - 5) ^ 2 / 8 * F1 +
      cubicProxDelta r x y xStar (n + 1) +
      cubicProxCoeffB r (n + 2) * (‖X₁‖ ^ 2 - ‖x n - xStar‖ ^ 2)
  linarith [hdelta_id, hcancel, hpi, hF_scaled, hlhs_expand, hY_le, hAk_nn,
    congr_arg (· * F1) hAk_id, show ((s : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 3 * r - 5) *
        (2 * ((n + 1 : ℕ) : ℝ) + 2 * r - 5) ^ 2 / 8 - (s : ℝ) * wt * c * (4 * k - 4)) * F1 =
      (s : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 3 * r - 5) *
        (2 * ((n + 1 : ℕ) : ℝ) + 2 * r - 5) ^ 2 / 8 * F1 -
        (s : ℝ) * wt * c * (4 * k - 4) * F1 by ring]

private lemma cubicProxLyapunov_le_at_threshold (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hstrong : StrongConvexOn Set.univ μ g)
    (hμ : 0 < μ) (hsL : (s : ℝ) * L ≤ 1) (hr : 9 / 2 ≤ r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    {kStar : ℕ} (hkStar_pos : 1 ≤ kStar)
    (hkStar_mu : 2 * r - 3 ≤ 2 * (s : ℝ) * μ * (kStar : ℝ) ^ 2) :
    cubicProxLyapunov g ψ s r x y xStar kStar ≤
      (r - 1) ^ 2 * (2 * (kStar : ℝ) + 3 * r - 5) * ‖x 0 - xStar‖ ^ 2 := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hr1_pos : 0 < r - 1 := by linarith
  have hr1_ne : r - 1 ≠ 0 := hr1_pos.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkStar_pos
  set k : ℝ := ((m + 1 : ℕ) : ℝ)
  have hk_ge1 : (1 : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hw_pos : 0 < 2 * k + 3 * r - 5 := by linarith
  have hg_conv := convexOn_of_strongConvexOn hsmooth hstrong hμ.le
  set t := TauCeti.chambolleDossalWeight (r - 1)
  have hlyap := TauCeti.nesterovLyapunov_le_norm_sub_sq_of_isMin hψ hlsc hconv hs
    (fun w v ↦ hsmooth.apply_le_add_inner_add_div_norm_sq v w)
    (fun v z ↦ hg_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt v) z)
    hsL htraj hxStar_dom hxStar_min (m + 1)
  rw [TauCeti.nesterovLyapunov_succ] at hlyap
  have hxm1_dom : ψ (x (m + 1)) ≠ ⊤ :=
    TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hs htraj m
  set Fk := TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ xStar
  have hFk_nn : 0 ≤ Fk := sub_nonneg.2 (hxStar_min (x (m + 1)) hxm1_dom)
  have hanchor_split : cubicProxAnchor r x y xStar (m + 1) =
      (2 * (r - 1)) • (TauCeti.nesterovAnchor x t (m + 1) - xStar) - (x (m + 1) - xStar) := by
    have hsmul := congr_arg ((2 * (r - 1)) • ·) (TauCeti.smul_y_succ_eq_add_nesterovAnchor htraj m)
    have ht_succ : t (m + 1) = k / (r - 1) + 1 := by
      dsimp only [t, k]; rw [TauCeti.chambolleDossalWeight_def]; push_cast; field_simp
    rw [smul_smul, smul_add, smul_smul, ht_succ,
      show 2 * (r - 1) * (k / (r - 1) + 1) = 2 * (k + r - 1) by field_simp; ring,
      show 2 * (r - 1) * (k / (r - 1) + 1 - 1) = 2 * k by
        rw [add_sub_cancel_right]; field_simp] at hsmul
    rw [cubicProxAnchor_def]
    change (2 * (k + r - 1)) • y (m + 1) - (2 * k + 1) • x (m + 1) - (2 * r - 3) • xStar = _
    rw [hsmul]; module
  have hpara : ‖cubicProxAnchor r x y xStar (m + 1)‖ ^ 2 ≤
      8 * (r - 1) ^ 2 * ‖TauCeti.nesterovAnchor x t (m + 1) - xStar‖ ^ 2 +
        2 * ‖x (m + 1) - xStar‖ ^ 2 := by
    rw [hanchor_split]
    set Uv := (2 * (r - 1)) • (TauCeti.nesterovAnchor x t (m + 1) - xStar)
    set Vv := x (m + 1) - xStar
    have hle : ‖Uv - Vv‖ ^ 2 ≤ 2 * ‖Uv‖ ^ 2 + 2 * ‖Vv‖ ^ 2 := by
      linarith [norm_sub_sq_real Uv Vv, norm_add_sq_real Uv Vv, sq_nonneg ‖Uv + Vv‖]
    have hUv : ‖Uv‖ ^ 2 = 4 * (r - 1) ^ 2 * ‖TauCeti.nesterovAnchor x t (m + 1) - xStar‖ ^ 2 := by
      dsimp only [Uv]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring
    linarith
  have ht_m : (r - 1) ^ 2 * t m ^ 2 = (k + r - 2) ^ 2 := by
    dsimp only [t, k]; rw [TauCeti.chambolleDossalWeight_def]; push_cast; field_simp; ring
  have hcoef_F : (s : ℝ) * (2 * k + 3 * r - 5) * (2 * k + 2 * r - 5) ^ 2 / 8 ≤
      (r - 1) ^ 2 * (2 * k + 3 * r - 5) / 2 * (2 * (s : ℝ) * t m ^ 2) := by
    have hsq : (2 * k + 2 * r - 5) ^ 2 ≤ 8 * (k + r - 2) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (s : ℝ) * (2 * k + 3 * r - 5) / 8)
    linarith [show (s : ℝ) * (2 * k + 3 * r - 5) / 8 * (8 * (k + r - 2) ^ 2) =
      (r - 1) ^ 2 * (2 * k + 3 * r - 5) / 2 * (2 * (s : ℝ) * t m ^ 2) by
        calc (s : ℝ) * (2 * k + 3 * r - 5) / 8 * (8 * (k + r - 2) ^ 2)
            = (s : ℝ) * (2 * k + 3 * r - 5) * ((r - 1) ^ 2 * t m ^ 2) := by rw [ht_m]; ring
          _ = (r - 1) ^ 2 * (2 * k + 3 * r - 5) / 2 * (2 * (s : ℝ) * t m ^ 2) := by ring]
  have hpart1 : (s : ℝ) * (2 * k + 3 * r - 5) * (2 * k + 2 * r - 5) ^ 2 / 8 * Fk +
      (2 * k + 3 * r - 5) / 16 *
        (8 * (r - 1) ^ 2 * ‖TauCeti.nesterovAnchor x t (m + 1) - xStar‖ ^ 2) ≤
      (r - 1) ^ 2 * (2 * k + 3 * r - 5) / 2 * ‖x 0 - xStar‖ ^ 2 := by
    have hF_le := mul_le_mul_of_nonneg_right hcoef_F hFk_nn
    have hlyap_mul := mul_le_mul_of_nonneg_left hlyap
      (by positivity : 0 ≤ (r - 1) ^ 2 * (2 * k + 3 * r - 5) / 2)
    linarith [show (r - 1) ^ 2 * (2 * k + 3 * r - 5) / 2 * (2 * (s : ℝ) * t m ^ 2) * Fk +
        (2 * k + 3 * r - 5) / 16 *
          (8 * (r - 1) ^ 2 * ‖TauCeti.nesterovAnchor x t (m + 1) - xStar‖ ^ 2) =
      (r - 1) ^ 2 * (2 * k + 3 * r - 5) / 2 *
        (2 * (s : ℝ) * t m ^ 2 * Fk + ‖TauCeti.nesterovAnchor x t (m + 1) - xStar‖ ^ 2) by ring]
  have hqg := half_mul_norm_sub_sq_le_compositeObj_sub hψ hconv hsmooth hstrong hμ.le
    hxStar_dom hxStar_min hxm1_dom
  have hrate := compositeObj_sub_le_of_chambolleDossal hψ hlsc hconv hs hsmooth hg_conv hsL
    (by linarith) htraj hxStar_dom hxStar_min hkStar_pos
  have hnorm_xm1 : ‖x (m + 1) - xStar‖ ^ 2 ≤ (r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2 / 3 := by
    have hden_ge : 3 ≤ (s : ℝ) * μ * (k + r - 2) ^ 2 := by
      have hk_le : k ^ 2 ≤ (k + r - 2) ^ 2 := by nlinarith
      linarith [hkStar_mu, mul_le_mul_of_nonneg_left hk_le (by positivity : 0 ≤ (s : ℝ) * μ)]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have hkr_pos : 0 < k + r - 2 := by linarith
    have hclear := (le_div_iff₀ (by positivity : 0 < 2 * (s : ℝ) * (k + r - 2) ^ 2)).1
      (hqg.trans hrate)
    nlinarith [sq_nonneg ‖x (m + 1) - xStar‖]
  rw [cubicProxLyapunov_def, cubicProxDelta_def]
  change (s : ℝ) * (2 * k + 3 * r - 5) * (2 * k + 2 * r - 5) ^ 2 / 8 * Fk +
      (2 * k + 3 * r - 5) / 16 * ‖cubicProxAnchor r x y xStar (m + 1)‖ ^ 2 ≤
    (r - 1) ^ 2 * (2 * k + 3 * r - 5) * ‖x 0 - xStar‖ ^ 2
  have hdelta_le := mul_le_mul_of_nonneg_left hpara (by positivity : 0 ≤ (2 * k + 3 * r - 5) / 16)
  have hpart2 := mul_le_mul_of_nonneg_left hnorm_xm1 (by positivity : 0 ≤ (2 * k + 3 * r - 5) / 8)
  linarith [mul_nonneg (by positivity : 0 ≤ (r - 1) ^ 2 * (2 * k + 3 * r - 5))
    (sq_nonneg ‖x 0 - xStar‖)]

private lemma stationary_of_x_zero_eq_isMin {t : ℕ → ℝ} (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hstrong : StrongConvexOn Set.univ μ g)
    (hμ : 0 ≤ μ) (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y t)
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    (hx0 : x 0 = xStar) (k : ℕ) : x k = xStar ∧ y k = xStar := by
  have hg_conv := convexOn_of_strongConvexOn hsmooth hstrong hμ
  have hfix : TauCeti.proxGradStep gradg ψ s xStar = xStar :=
    (TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le hψ hlsc hconv hs hg_conv
      hsmooth.hasFDerivAt xStar).2 (forall_erealCompositeObj_le_of_isMin hψ hxStar_dom hxStar_min)
  induction k with
  | zero => exact ⟨hx0, htraj.y_zero.trans hx0⟩
  | succ m ih =>
    have hxm1 : x (m + 1) = xStar := by rw [htraj.x_succ m, ih.2, hfix]
    exact ⟨hxm1, by rw [htraj.y_succ m, hxm1, ih.1, sub_self, smul_zero, add_zero]⟩

private lemma cubicProxLyapunov_telescope_le (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hstrong : StrongConvexOn Set.univ μ g)
    (hμ : 0 < μ) (hsL : (s : ℝ) * L ≤ 1) (hr : 9 / 2 ≤ r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    {kStar : ℕ} (hkStar_ge6 : 6 ≤ kStar) (hkStar_lin : (3 * r - 3) / 2 ≤ (kStar : ℝ))
    (hkStar_mu : 2 * r - 3 ≤ 2 * (s : ℝ) * μ * (kStar : ℝ) ^ 2) (j : ℕ) :
    cubicProxLyapunov g ψ s r x y xStar (kStar + j + 1) ≤
      cubicProxLyapunov g ψ s r x y xStar kStar +
        cubicProxCoeffB r (kStar + j + 1) * ‖x (kStar + j) - xStar‖ ^ 2 := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  induction j with
  | zero =>
    obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ kStar by omega)
    have hmu_step : 2 * r - 3 ≤ 2 * (s : ℝ) * μ * ((n₀ + 2 : ℕ) : ℝ) ^ 2 :=
      hkStar_mu.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (by omega)) 2) (by positivity))
    have hstep := cubicProxLyapunov_step_le hψ hlsc hconv hs hsmooth hstrong hμ hsL hr
      htraj hxStar_dom hxStar_min hmu_step
    have hB_pos : 0 ≤ cubicProxCoeffB r (n₀ + 2) :=
      cubicProxCoeffB_nonneg hr (hkStar_lin.trans (Nat.cast_le.2 (by omega)))
    rw [show n₀ + 1 + 0 + 1 = n₀ + 2 by omega, show n₀ + 1 + 0 = n₀ + 1 by omega]
    nlinarith [sq_nonneg ‖x n₀ - xStar‖]
  | succ j ih =>
    have hmu_step : 2 * r - 3 ≤ 2 * (s : ℝ) * μ * (((kStar + j) + 2 : ℕ) : ℝ) ^ 2 :=
      hkStar_mu.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (by omega)) 2) (by positivity))
    have hstep := cubicProxLyapunov_step_le hψ hlsc hconv hs hsmooth hstrong hμ hsL hr htraj
      hxStar_dom hxStar_min hmu_step
    have hB_mono : cubicProxCoeffB r (kStar + j + 1) ≤ cubicProxCoeffB r ((kStar + j) + 2) := by
      simpa only [show (kStar + j + 1) + 1 = (kStar + j) + 2 by omega] using
        cubicProxCoeffB_mono_succ hr (hkStar_lin.trans (Nat.cast_le.2 (by omega)))
    rw [show kStar + (j + 1) + 1 = (kStar + j) + 2 by omega,
      show kStar + (j + 1) = (kStar + j) + 1 by omega]
    nlinarith [sq_nonneg ‖x (kStar + j) - xStar‖]

private lemma cubicProxCoeffB_mul_norm_sub_sq_le (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hg_conv : ConvexOn ℝ Set.univ g)
    (hstrong : StrongConvexOn Set.univ μ g) (hμ : 0 < μ) (hsL : (s : ℝ) * L ≤ 1) (hr : 9 / 2 ≤ r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    {idx : ℕ} (hidx_ge6 : 6 ≤ idx) (hidx_lin : (3 * r - 3) / 2 ≤ (idx : ℝ))
    (hidx_sqrt : Real.sqrt ((2 * r - 3) / (2 * (s : ℝ) * μ)) ≤ (idx : ℝ)) :
    cubicProxCoeffB r (idx + 1) * ‖x idx - xStar‖ ^ 2 ≤
      (r - 1) ^ 3 / Real.sqrt ((s : ℝ) * μ) * ‖x 0 - xStar‖ ^ 2 := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs; have hr1_pos : 0 < r - 1 := by linarith
  have hsmu_pos : 0 < (s : ℝ) * μ := mul_pos hs' hμ
  set q := Real.sqrt ((s : ℝ) * μ); have hq_pos : 0 < q := Real.sqrt_pos.2 hsmu_pos
  have hden_pos : 0 < (idx : ℝ) + r - 2 := by linarith [Nat.cast_nonneg (α := ℝ) idx]
  have hden1_pos : 0 < (idx : ℝ) + 1 + r - 2 := by linarith
  have hidx_pos : 1 ≤ idx := by omega
  obtain ⟨n_idx, hn_idx⟩ := Nat.exists_eq_add_of_le' hidx_pos
  have hidx_dom : ψ (x idx) ≠ ⊤ := by
    rw [hn_idx]
    exact TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hs htraj n_idx
  have hqg := half_mul_norm_sub_sq_le_compositeObj_sub hψ hconv hsmooth hstrong hμ.le
    hxStar_dom hxStar_min hidx_dom
  have hcd := compositeObj_sub_le_of_chambolleDossal hψ hlsc hconv hs hsmooth hg_conv hsL
    (by linarith) htraj hxStar_dom hxStar_min hidx_pos
  have hnorm_le : ‖x idx - xStar‖ ^ 2 ≤
      (r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2 / ((s : ℝ) * μ * ((idx : ℝ) + r - 2) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * (s : ℝ) * ((idx : ℝ) + r - 2) ^ 2)).1
      (hqg.trans hcd)]
  have hB_ub : cubicProxCoeffB r (idx + 1) ≤ (2 * r - 3) * ((idx : ℝ) + r - 2) / 8 := by
    dsimp only [cubicProxCoeffB]; rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ (by positivity)]
    have h2_nn : 0 ≤ ((idx : ℝ) + 1) - 2 := by linarith [Nat.cast_le (α := ℝ).2 hidx_ge6]
    have hp := mul_le_mul
      (show 2 * ((idx : ℝ) + 1) - 3 * r + 3 ≤ 2 * ((idx : ℝ) + 1 + r - 2) by linarith)
      (show ((idx : ℝ) + 1) - 2 ≤ (idx : ℝ) + r - 2 by linarith) h2_nn (by linarith)
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * r - 3 by linarith)]
  have hprod1 := mul_le_mul hB_ub hnorm_le (sq_nonneg _)
    (div_nonneg (mul_nonneg (by linarith) hden_pos.le) (by norm_num))
  have hsimp : (2 * r - 3) * ((idx : ℝ) + r - 2) / 8 *
      ((r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2 / ((s : ℝ) * μ * ((idx : ℝ) + r - 2) ^ 2)) =
      ((2 * r - 3) / (8 * (s : ℝ) * μ * ((idx : ℝ) + r - 2))) *
        ((r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2) := by field_simp
  have hcoef_le : (2 * r - 3) / (8 * (s : ℝ) * μ * ((idx : ℝ) + r - 2)) ≤ (r - 1) / q := by
    rw [div_le_div_iff₀ (by positivity) hq_pos]
    have hsq_bound : (2 * r - 3) * q ≤
        8 * (r - 1) * ((s : ℝ) * μ) * Real.sqrt ((2 * r - 3) / (2 * (s : ℝ) * μ)) := by
      have hdiv_sqrt : Real.sqrt ((2 * r - 3) / (2 * (s : ℝ) * μ)) =
          Real.sqrt ((2 * r - 3) / 2) / q := by
        dsimp only [q]
        rw [show (2 * r - 3) / (2 * (s : ℝ) * μ) = ((2 * r - 3) / 2) / ((s : ℝ) * μ) by ring,
          Real.sqrt_div (by linarith)]
      rw [hdiv_sqrt]
      have hq_sq : (s : ℝ) * μ = q ^ 2 := (Real.sq_sqrt hsmu_pos.le).symm
      have hq_ne := hq_pos.ne'
      have h1_sqrt : 1 ≤ Real.sqrt ((2 * r - 3) / 2) :=
        (Real.le_sqrt zero_le_one (by linarith)).2 (by linarith)
      rw [hq_sq, show 8 * (r - 1) * q ^ 2 * (Real.sqrt ((2 * r - 3) / 2) / q) =
        8 * (r - 1) * Real.sqrt ((2 * r - 3) / 2) * q by field_simp]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hq_pos.le
    have hidx_r : Real.sqrt ((2 * r - 3) / (2 * (s : ℝ) * μ)) ≤ (idx : ℝ) + r - 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hidx_r (by positivity : 0 ≤ 8 * (r - 1) * ((s : ℝ) * μ))]
  refine hprod1.trans ?_; rw [hsimp]
  have hm := mul_le_mul_of_nonneg_right hcoef_le
    (by positivity : 0 ≤ (r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2)
  linarith [show (r - 1) / q * ((r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2) =
    (r - 1) ^ 3 / q * ‖x 0 - xStar‖ ^ 2 by ring]

private lemma compositeObj_sub_le_cubic_of_gt_threshold (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hg_conv : ConvexOn ℝ Set.univ g)
    (hstrong : StrongConvexOn Set.univ μ g) (hμ : 0 < μ) (hsL : (s : ℝ) * L ≤ 1) (hr : 9 / 2 ≤ r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    {kStar : ℕ} (hkStar_ge6 : 6 ≤ kStar) (hkStar_lin : (3 * r - 3) / 2 ≤ (kStar : ℝ))
    (hkStar_mu_sqrt : Real.sqrt ((2 * r - 3) / (2 * (s : ℝ) * μ)) ≤ (kStar : ℝ))
    (hkStar_mu : 2 * r - 3 ≤ 2 * (s : ℝ) * μ * (kStar : ℝ) ^ 2)
    (hone_le_inv : 1 ≤ 1 / Real.sqrt ((s : ℝ) * μ))
    (hkStar_ub : (kStar : ℝ) ≤ (3 * r - 1) / (2 * Real.sqrt ((s : ℝ) * μ))) (m : ℕ) :
    TauCeti.compositeObj g ψ (x (m + (kStar + 1))) - TauCeti.compositeObj g ψ xStar ≤
      cubicProxRateConst r * ‖x 0 - xStar‖ ^ 2 /
        ((s : ℝ) * Real.sqrt ((s : ℝ) * μ) * ((m + (kStar + 1) : ℕ) : ℝ) ^ 3) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hsqrt_smu_pos : 0 < Real.sqrt ((s : ℝ) * μ) := Real.sqrt_pos.2 (mul_pos hs' hμ)
  set idx := kStar + m
  have hEk_all := cubicProxLyapunov_telescope_le hψ hlsc hconv hs hsmooth hstrong hμ hsL hr htraj
    hxStar_dom hxStar_min hkStar_ge6 hkStar_lin hkStar_mu m
  have hEkStar_ub : cubicProxLyapunov g ψ s r x y xStar kStar ≤
      6 * (r - 1) ^ 3 / Real.sqrt ((s : ℝ) * μ) * ‖x 0 - xStar‖ ^ 2 := by
    have hlin : 2 * (kStar : ℝ) + 3 * r - 5 ≤ 6 * (r - 1) / Real.sqrt ((s : ℝ) * μ) := by
      have h3r5 := le_mul_of_one_le_right (show 0 ≤ 3 * r - 5 by linarith) hone_le_inv
      linarith [hkStar_ub, show 2 * ((3 * r - 1) / (2 * Real.sqrt ((s : ℝ) * μ))) +
          (3 * r - 5) * (1 / Real.sqrt ((s : ℝ) * μ)) =
        6 * (r - 1) / Real.sqrt ((s : ℝ) * μ) by ring]
    refine (cubicProxLyapunov_le_at_threshold hψ hlsc hconv hs hsmooth hstrong hμ hsL hr htraj
      hxStar_dom hxStar_min (by omega) hkStar_mu).trans ?_
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlin (sq_nonneg (r - 1))) (sq_nonneg ‖x 0 - xStar‖)
    linarith [show (r - 1) ^ 2 * (6 * (r - 1) / Real.sqrt ((s : ℝ) * μ)) * ‖x 0 - xStar‖ ^ 2 =
      6 * (r - 1) ^ 3 / Real.sqrt ((s : ℝ) * μ) * ‖x 0 - xStar‖ ^ 2 by ring]
  have hle_idx : kStar ≤ idx := Nat.le_add_right kStar m
  have hB_term_ub := cubicProxCoeffB_mul_norm_sub_sq_le hψ hlsc hconv hs hsmooth hg_conv
    hstrong hμ hsL hr htraj hxStar_dom hxStar_min (hkStar_ge6.trans hle_idx)
    (hkStar_lin.trans (Nat.cast_le.2 hle_idx)) (hkStar_mu_sqrt.trans (Nat.cast_le.2 hle_idx))
  have hE_tot : cubicProxLyapunov g ψ s r x y xStar (idx + 1) ≤
      cubicProxRateConst r / Real.sqrt ((s : ℝ) * μ) * ‖x 0 - xStar‖ ^ 2 := by
    rw [cubicProxRateConst_def]
    linarith [hEk_all, hEkStar_ub, hB_term_ub,
      show 6 * (r - 1) ^ 3 / Real.sqrt ((s : ℝ) * μ) * ‖x 0 - xStar‖ ^ 2 +
          (r - 1) ^ 3 / Real.sqrt ((s : ℝ) * μ) * ‖x 0 - xStar‖ ^ 2 =
        7 * (r - 1) ^ 3 / Real.sqrt ((s : ℝ) * μ) * ‖x 0 - xStar‖ ^ 2 by ring]
  rw [show m + (kStar + 1) = idx + 1 by omega]
  set k' : ℝ := ((idx + 1 : ℕ) : ℝ)
  have hk'_pos : 0 < k' := Nat.cast_pos.2 (by omega)
  have hFk_nn : 0 ≤ TauCeti.compositeObj g ψ (x (idx + 1)) - TauCeti.compositeObj g ψ xStar :=
    sub_nonneg.2 (hxStar_min (x (idx + 1))
      (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hs htraj idx))
  have hcub_low : (s : ℝ) * k' ^ 3 *
      (TauCeti.compositeObj g ψ (x (idx + 1)) - TauCeti.compositeObj g ψ xStar) ≤
      cubicProxLyapunov g ψ s r x y xStar (idx + 1) := by
    rw [cubicProxLyapunov_def, cubicProxDelta_def]
    have hp := mul_le_mul (show 2 * k' ≤ 2 * k' + 3 * r - 5 by linarith)
      (pow_le_pow_left₀ (by positivity) (show 2 * k' ≤ 2 * k' + 2 * r - 5 by linarith) 2)
      (by positivity) (by linarith)
    have hcoef : (s : ℝ) * k' ^ 3 ≤
        (s : ℝ) * (2 * k' + 3 * r - 5) * (2 * k' + 2 * r - 5) ^ 2 / 8 := by
      linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (s : ℝ) / 8)]
    nlinarith [mul_le_mul_of_nonneg_right hcoef hFk_nn,
      mul_nonneg (show 0 ≤ (2 * k' + 3 * r - 5) / 16 by linarith)
        (sq_nonneg ‖cubicProxAnchor r x y xStar (idx + 1)‖)]
  rw [le_div_iff₀ (by positivity)]
  have hm := mul_le_mul_of_nonneg_right (hcub_low.trans hE_tot) hsqrt_smu_pos.le
  have hid : cubicProxRateConst r / Real.sqrt ((s : ℝ) * μ) * ‖x 0 - xStar‖ ^ 2 *
      Real.sqrt ((s : ℝ) * μ) = cubicProxRateConst r * ‖x 0 - xStar‖ ^ 2 := by
    have hne : Real.sqrt ((s : ℝ) * μ) ≠ 0 := hsqrt_smu_pos.ne'; field_simp
  linarith [show (s : ℝ) * k' ^ 3 *
      (TauCeti.compositeObj g ψ (x (idx + 1)) - TauCeti.compositeObj g ψ xStar) *
      Real.sqrt ((s : ℝ) * μ) =
    (TauCeti.compositeObj g ψ (x (idx + 1)) - TauCeti.compositeObj g ψ xStar) *
      ((s : ℝ) * Real.sqrt ((s : ℝ) * μ) * k' ^ 3) by ring]

/-- **Condition-number-free $O(1 / k^3)$ composite strongly convex rate for `9 / 2 ≤ r`.**
For `μ`-strongly convex (`0 < μ`) and `L`-smooth `g`, proper lower semicontinuous convex `ψ`,
step size `0 < s` with `s * L ≤ 1`, and friction parameter `9 / 2 ≤ r`, every generalized Nesterov
trajectory `(x, y)` with `TauCeti.chambolleDossalWeight (r - 1)` satisfies
`F(x_k) - F(xStar) ≤ cubicProxRateConst r * ‖x_0 - xStar‖^2 / (s^{3/2} √μ k^3)` for all `1 ≤ k`. -/
theorem compositeObj_sub_le_cubic_of_strongConvexOn (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hstrong : StrongConvexOn Set.univ μ g)
    (hμ : 0 < μ) (hsL : (s : ℝ) * L ≤ 1) (hr : 9 / 2 ≤ r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj g ψ (x k) - TauCeti.compositeObj g ψ xStar ≤
      cubicProxRateConst r * ‖x 0 - xStar‖ ^ 2 /
        ((s : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt μ * (k : ℝ) ^ 3) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hr3_pos : 0 < 2 * r - 3 := by linarith
  by_cases hx0 : x 0 = xStar
  · have hstat := (stationary_of_x_zero_eq_isMin hψ hlsc hconv hs hsmooth hstrong hμ.le htraj
      hxStar_dom hxStar_min hx0 k).1
    rw [hstat, hx0, sub_self, sub_self, norm_zero]; simp
  · have hμL : μ ≤ L := by
      have hlow := hstrong.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar) (x 0)
      have hupp := hsmooth.apply_le_add_inner_add_div_norm_sq xStar (x 0)
      have hn2 : 0 < ‖x 0 - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx0))
      nlinarith
    have hsmu_le : (s : ℝ) * μ ≤ 1 := (mul_le_mul_of_nonneg_left hμL hs'.le).trans hsL
    have hsmu_pos : 0 < (s : ℝ) * μ := mul_pos hs' hμ
    have hsqrt_smu_pos : 0 < Real.sqrt ((s : ℝ) * μ) := Real.sqrt_pos.2 hsmu_pos
    have hone_le_inv : 1 ≤ 1 / Real.sqrt ((s : ℝ) * μ) :=
      (one_le_div hsqrt_smu_pos).2 (by simpa using Real.sqrt_le_sqrt hsmu_le)
    set K₀ : ℝ := max (Real.sqrt ((2 * r - 3) / (2 * (s : ℝ) * μ))) ((3 * r - 3) / 2)
    set kStar : ℕ := ⌈K₀⌉₊
    have hkStar_lin : (3 * r - 3) / 2 ≤ (kStar : ℝ) := (le_max_right _ _).trans (Nat.le_ceil K₀)
    have hkStar_ge6 : 6 ≤ kStar := by
      have hlt5 : ((5 : ℕ) : ℝ) < (kStar : ℝ) := by push_cast; linarith
      have h5 : 5 < kStar := Nat.cast_lt.1 hlt5
      omega
    have hkStar_mu_sqrt : Real.sqrt ((2 * r - 3) / (2 * (s : ℝ) * μ)) ≤ (kStar : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil K₀)
    have hkStar_mu : 2 * r - 3 ≤ 2 * (s : ℝ) * μ * (kStar : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hkStar_mu_sqrt 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (s : ℝ) * μ)
      linarith [show 2 * (s : ℝ) * μ * ((2 * r - 3) / (2 * (s : ℝ) * μ)) = 2 * r - 3 by field_simp]
    have hkStar_ub : (kStar : ℝ) ≤ (3 * r - 1) / (2 * Real.sqrt ((s : ℝ) * μ)) := by
      have hsqrt_le : Real.sqrt ((2 * r - 3) / 2) ≤ (3 * r - 3) / 2 :=
        Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      have hp1 : Real.sqrt ((2 * r - 3) / (2 * (s : ℝ) * μ)) ≤
          ((3 * r - 3) / 2) * (1 / Real.sqrt ((s : ℝ) * μ)) := by
        rw [show (2 * r - 3) / (2 * (s : ℝ) * μ) = ((2 * r - 3) / 2) / ((s : ℝ) * μ) by ring,
          Real.sqrt_div (by linarith), ← mul_one_div]
        exact mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      have hK₀_ub : K₀ ≤ ((3 * r - 3) / 2) * (1 / Real.sqrt ((s : ℝ) * μ)) :=
        max_le hp1 (le_mul_of_one_le_right (by linarith) hone_le_inv)
      have hK₀_nn : 0 ≤ K₀ := (show 0 ≤ (3 * r - 3) / 2 by linarith).trans (le_max_right _ _)
      have hceil_lt : (kStar : ℝ) ≤ K₀ + 1 := (Nat.ceil_lt_add_one hK₀_nn).le
      linarith [hone_le_inv, show ((3 * r - 3) / 2) * (1 / Real.sqrt ((s : ℝ) * μ)) +
          1 / Real.sqrt ((s : ℝ) * μ) = (3 * r - 1) / (2 * Real.sqrt ((s : ℝ) * μ)) by ring]
    have hg_conv := convexOn_of_strongConvexOn hsmooth hstrong hμ.le
    rw [show (s : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt μ * (k : ℝ) ^ 3 =
      (s : ℝ) * Real.sqrt ((s : ℝ) * μ) * (k : ℝ) ^ 3 by
        rw [rpow_three_halves_eq hs', Real.sqrt_mul hs'.le]; ring]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hkr_pos : 0 < (k : ℝ) + r - 2 := by linarith
    by_cases hcase : k ≤ kStar
    · refine (compositeObj_sub_le_of_chambolleDossal hψ hlsc hconv hs hsmooth hg_conv hsL
        (by linarith) htraj hxStar_dom hxStar_min hk).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hk_smu : Real.sqrt ((s : ℝ) * μ) * (k : ℝ) ≤ (3 * r - 1) / 2 := by
        have hm := mul_le_mul_of_nonneg_left ((Nat.cast_le.2 hcase).trans hkStar_ub)
          hsqrt_smu_pos.le
        have hne := hsqrt_smu_pos.ne'
        linarith [show Real.sqrt ((s : ℝ) * μ) * ((3 * r - 1) / (2 * Real.sqrt ((s : ℝ) * μ))) =
          (3 * r - 1) / 2 by field_simp]
      have hkr_sq : (k : ℝ) ^ 2 ≤ ((k : ℝ) + r - 2) ^ 2 := by nlinarith
      have hconst : (r - 1) ^ 2 * ((3 * r - 1) / 2) ≤ 2 * cubicProxRateConst r := by
        rw [cubicProxRateConst_def]; nlinarith [sq_nonneg (r - 1)]
      calc (r - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2 *
            ((s : ℝ) * Real.sqrt ((s : ℝ) * μ) * (k : ℝ) ^ 3)
          = ‖x 0 - xStar‖ ^ 2 * (s : ℝ) * (k : ℝ) ^ 2 *
              ((r - 1) ^ 2 * (Real.sqrt ((s : ℝ) * μ) * (k : ℝ))) := by ring
        _ ≤ ‖x 0 - xStar‖ ^ 2 * (s : ℝ) * ((k : ℝ) + r - 2) ^ 2 *
              (2 * cubicProxRateConst r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hkr_sq (by positivity))
              ((mul_le_mul_of_nonneg_left hk_smu (sq_nonneg _)).trans hconst)
              (by positivity) (by positivity)
        _ = cubicProxRateConst r * ‖x 0 - xStar‖ ^ 2 *
              (2 * (s : ℝ) * ((k : ℝ) + r - 2) ^ 2) := by ring
    · push Not at hcase
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hcase
      exact compositeObj_sub_le_cubic_of_gt_threshold hψ hlsc hconv hs hsmooth hg_conv hstrong
        hμ hsL hr htraj hxStar_dom hxStar_min hkStar_ge6 hkStar_lin hkStar_mu_sqrt hkStar_mu
        hone_le_inv hkStar_ub m

/-- **Canonical `s = 1 / L` condition-number-free $O(1 / k^3)$ corollary (`9 / 2 ≤ r`).**
At constant inverse-Lipschitz step size `(s : ℝ) = 1 / L` (`0 < L`, `0 < μ`),
`F(x_k) - F(xStar) ≤ (cubicProxRateConst r * L * ‖x_0 - xStar‖^2 / k^2) * (√(L / μ) / k)`. -/
theorem compositeObj_sub_le_cubic_of_strongConvexOn_inv_lipschitz (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hsmooth : TauCeti.HasLipschitzGrad L g gradg) (hL : 0 < L)
    (hstrong : StrongConvexOn Set.univ μ g) (hμ : 0 < μ) (hs_eq : (s : ℝ) = 1 / L) (hr : 9 / 2 ≤ r)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (r - 1)))
    (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ xStar ≤ TauCeti.compositeObj g ψ w)
    {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj g ψ (x k) - TauCeti.compositeObj g ψ xStar ≤
      cubicProxRateConst r * L * ‖x 0 - xStar‖ ^ 2 / (k : ℝ) ^ 2 *
        (Real.sqrt (L / μ) / (k : ℝ)) := by
  have hs_pos' : (0 : ℝ) < s := by rw [hs_eq]; positivity
  have hs_pos : 0 < s := NNReal.coe_pos.1 hs_pos'
  have hsL : (s : ℝ) * L ≤ 1 := by rw [hs_eq, one_div_mul_cancel hL.ne']
  refine (compositeObj_sub_le_cubic_of_strongConvexOn hψ hlsc hconv hs_pos hsmooth hstrong hμ hsL
    hr htraj hxStar_dom hxStar_min hk).trans_eq ?_
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega)).ne'
  have hL_ne := hL.ne'; have hμ_ne := (Real.sqrt_pos.2 hμ).ne'
  have hL_sqrt_ne := (Real.sqrt_pos.2 hL).ne'
  rw [rpow_three_halves_eq hs_pos', hs_eq, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_div hL.le]
  field_simp

end CubicStronglyConvexRate

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-tautology witness for `genNesterovWeight`: `genNesterovWeight 3` is an admissible Nesterov
weight sequence whereas `genNesterovWeight 2` starts at `1` yet violates admissibility. -/
theorem exists_isNesterovWeightSeq_genNesterovWeight_and_not :
    TauCeti.IsNesterovWeightSeq (genNesterovWeight 3) ∧
      genNesterovWeight 2 0 = 1 ∧ ¬ TauCeti.IsNesterovWeightSeq (genNesterovWeight 2) := by
  refine ⟨isNesterovWeightSeq_genNesterovWeight_iff.2 le_rfl,
    genNesterovWeight_zero_of_ne_one (by norm_num), ?_⟩
  rw [isNesterovWeightSeq_genNesterovWeight_iff]; norm_num

/-- Active non-vacuity witness on any nontrivial complete real Hilbert space `H`: instantiates a
strictly moving composite strongly convex generalized Nesterov trajectory (`r = 5 ≥ 9 / 2`)
simultaneously satisfying weighted summability (`3 < r`) and the cubic $O(1 / k^3)$ rate. -/
theorem exists_nontrivial_genNesterov_summable_and_cubic_rate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (g : H → ℝ) (gradg : H → H) (ψ : H → EReal) (s : ℝ≥0) (x y : ℕ → H),
      TauCeti.IsProper ψ ∧ LowerSemicontinuous ψ ∧ Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} ∧
        0 < s ∧ TauCeti.HasLipschitzGrad 1 g gradg ∧ StrongConvexOn Set.univ 1 g ∧
        TauCeti.IsAcceleratedProxGradSeq gradg ψ s x y (TauCeti.chambolleDossalWeight (5 - 1)) ∧
        x 1 ≠ x 0 ∧
        Summable (fun m : ℕ ↦ ((m + 1 : ℝ) + 5 - 1) *
          (TauCeti.compositeObj g ψ (x (m + 1)) - TauCeti.compositeObj g ψ 0)) ∧
        ∀ k : ℕ, 1 ≤ k →
          TauCeti.compositeObj g ψ (x k) - TauCeti.compositeObj g ψ 0 ≤
            cubicProxRateConst 5 * ‖x 0 - 0‖ ^ 2 /
              ((s : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt 1 * (k : ℝ) ^ 3) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let g : H → ℝ := fun u ↦ ‖u‖ ^ 2 / 2
  let ψ : H → EReal := fun u ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal)
  let s : ℝ≥0 := 1
  have hs : 0 < s := zero_lt_one
  have ht_adm : TauCeti.IsNesterovWeightSeq (TauCeti.chambolleDossalWeight (5 - 1)) := by
    rw [TauCeti.isNesterovWeightSeq_chambolleDossalWeight_iff]; norm_num
  let x := TauCeti.fistaX (id : H → H) ψ s (TauCeti.chambolleDossalWeight (5 - 1)) x₀
  let y := TauCeti.fistaY (id : H → H) ψ s (TauCeti.chambolleDossalWeight (5 - 1)) x₀
  have htraj : TauCeti.IsAcceleratedProxGradSeq id ψ s x y
      (TauCeti.chambolleDossalWeight (5 - 1)) :=
    TauCeti.isAcceleratedProxGradSeq_fista id ψ s ht_adm x₀
  have hsmooth : TauCeti.HasLipschitzGrad 1 g id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hstrong : StrongConvexOn Set.univ 1 g := by
    rw [strongConvexOn_iff_convex]; convert convexOn_const (0 : ℝ) convex_univ using 1
    ext u; dsimp only [g]; ring
  have hg_conv := convexOn_of_strongConvexOn hsmooth hstrong zero_le_one
  have hsL : (s : ℝ) * 1 ≤ 1 := by simp [s]
  have h0_dom : ψ 0 ≠ ⊤ := EReal.coe_ne_top _
  have h0_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj g ψ 0 ≤ TauCeti.compositeObj g ψ w := by
    intro w hw
    have h0_bot : ψ 0 ≠ ⊥ := TauCeti.isProper_half_norm_sq.ne_bot 0
    have hw_bot : ψ w ≠ ⊥ := TauCeti.isProper_half_norm_sq.ne_bot w
    have hle_ereal : TauCeti.erealCompositeObj g ψ 0 ≤ TauCeti.erealCompositeObj g ψ w := by
      rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
      dsimp only [g, ψ]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, norm_zero]
      linarith [sq_nonneg ‖w‖]
    rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (f := g) (ψ := ψ) h0_bot h0_dom,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (f := g) (ψ := ψ) hw_bot hw,
      EReal.coe_le_coe_iff] at hle_ereal
  refine ⟨g, id, ψ, s, x, y, TauCeti.isProper_half_norm_sq,
    TauCeti.lowerSemicontinuous_half_norm_sq, TauCeti.convex_epigraph_half_norm_sq, hs, hsmooth,
    hstrong, htraj, ?_,
    summable_mul_compositeObj_sub_of_three_lt TauCeti.isProper_half_norm_sq
      TauCeti.lowerSemicontinuous_half_norm_sq TauCeti.convex_epigraph_half_norm_sq hs hsmooth
      hg_conv hsL (by norm_num) htraj h0_dom h0_min,
    fun k hk ↦ compositeObj_sub_le_cubic_of_strongConvexOn TauCeti.isProper_half_norm_sq
      TauCeti.lowerSemicontinuous_half_norm_sq TauCeti.convex_epigraph_half_norm_sq hs hsmooth
      hstrong zero_lt_one hsL (by norm_num) htraj h0_dom h0_min hk⟩
  have hx1 : x 1 = 0 := by
    change TauCeti.proxGradStep id ψ s x₀ = 0
    rw [TauCeti.proxGradStep_def, show (s : ℝ) = 1 from rfl, one_smul, id_eq, sub_self,
      TauCeti.proximalMap_half_norm_sq, smul_zero]
  change x 1 ≠ x₀; rw [hx1]; exact hx₀.symm

end Witnesses

end Optimization

end
