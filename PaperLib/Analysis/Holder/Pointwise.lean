module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Topology.MetricSpace.Holder

/-!
# Pointwise Hölder Regularity and Pointwise Hölder Exponents

This module formalizes pointwise Hölder regularity `IsPointwiseHolderAt f h x₀` and the pointwise
Hölder exponent `pointwiseHolderExponent f x₀ : ℝ≥0∞` for scalar functions `f : ℝ → ℝ`:

- A function `f : ℝ → ℝ` satisfies `IsPointwiseHolderAt f h x₀` if `0 < h` and there exist
  `C > 0`, `δ > 0`, and a real polynomial `P` of degree `P.natDegree ≤ ⌊h⌋₊` such that
  `|f x - P.eval x| ≤ C * |x - x₀| ^ h` whenever `|x - x₀| < δ`.
- Monotonicity (antitonicity) in `h`, proved by truncating the Taylor expansion of `P` centered at
  `x₀` to degree `⌊h'⌋₊`.
- Continuity at `x₀` for any `h > 0`, and differentiability at `x₀` whenever `h > 1`.
- The pointwise Hölder exponent `pointwiseHolderExponent f x₀` as the `ℝ≥0∞`-supremum of
  `ENNReal.ofReal h` over `IsPointwiseHolderAt f h x₀`, with upper/lower characterization lemmas
  and downward witness extraction.
- Algebraic closure (`add`, `neg`, `sub`, `smul`) and invariance under equality on a neighborhood
  of `x₀`.
- Bridges from global/local Hölder continuity (`HolderWith`, `HolderOnWith`, `LipschitzWith`) and
  from local `C^n` smoothness (`ContDiffOn ℝ n f (Metric.ball x₀ δ)` for `1 ≤ n`) via Taylor's
  theorem with Lagrange remainder.
- Exact exponent computations and positive/negative witnesses for constants (`⊤`), `abs` at `0`
  (`1`), fractional cusps `x ↦ |x| ^ α` at `0` (`ENNReal.ofReal α` for `0 < α < 1`), and the
  singleton indicator `Set.indicator {0} (fun _ ↦ 1)` at `0` (`0`).

## Main declarations

- `IsPointwiseHolderAt`: pointwise Hölder regularity predicate at `(h, x₀)`.
- `isPointwiseHolderAt_def`, `isPointwiseHolderAt_iff`, `IsPointwiseHolderAt.pos`,
  `IsPointwiseHolderAt.antitone`, `IsPointwiseHolderAt.continuousAt`,
  `IsPointwiseHolderAt.differentiableAt`, `isPointwiseHolderAt_iff_of_lt_one`.
- `pointwiseHolderExponent`: extended-nonnegative-real pointwise Hölder exponent at `x₀`.
- `pointwiseHolderExponent_def`, `le_pointwiseHolderExponent`,
  `pointwiseHolderExponent_le_of_not`, `exists_isPointwiseHolderAt_of_lt_pointwiseHolderExponent`,
  `isPointwiseHolderAt_of_lt_pointwiseHolderExponent`.
- `IsPointwiseHolderAt.add`, `IsPointwiseHolderAt.neg`, `IsPointwiseHolderAt.sub`,
  `IsPointwiseHolderAt.smul`, `IsPointwiseHolderAt.congr`,
  `IsPointwiseHolderAt.congr_of_eventuallyEq`.
- `HolderWith.isPointwiseHolderAt`, `HolderWith.le_pointwiseHolderExponent`,
  `HolderOnWith.isPointwiseHolderAt`, `ContDiffOn.isPointwiseHolderAt`,
  `ContDiffOn.natCast_le_pointwiseHolderExponent`, `ContDiffOn.pointwiseHolderExponent_eq_top`.
- `pointwiseHolderExponent_const`, `pointwiseHolderExponent_abs_zero`,
  `pointwiseHolderExponent_abs_rpow_zero`, `pointwiseHolderExponent_indicator_singleton_zero`,
  `not_isPointwiseHolderAt_indicator_singleton_zero`.
-/

@[expose] public section

noncomputable section

open Filter Metric Polynomial Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-! ### Pointwise Hölder Regularity Predicate -/

section Predicate

/-- A function `f : ℝ → ℝ` satisfies the *pointwise Hölder condition* of exponent `h : ℝ` at
`x₀ : ℝ` (`IsPointwiseHolderAt f h x₀`) if `0 < h` and there exist `C > 0`, `δ > 0`, and a real
polynomial `P` with `P.natDegree ≤ ⌊h⌋₊` such that `|f x - P.eval x| ≤ C * |x - x₀| ^ h` for all
`x` with `|x - x₀| < δ`. -/
def IsPointwiseHolderAt (f : ℝ → ℝ) (h x₀ : ℝ) : Prop :=
  0 < h ∧ ∃ C > 0, ∃ δ > 0, ∃ P : Polynomial ℝ,
    P.natDegree ≤ Nat.floor h ∧ ∀ x : ℝ, |x - x₀| < δ → |f x - P.eval x| ≤ C * |x - x₀| ^ h

/-- Definitional unfolding of `IsPointwiseHolderAt`. -/
theorem isPointwiseHolderAt_def (f : ℝ → ℝ) (h x₀ : ℝ) :
    IsPointwiseHolderAt f h x₀ ↔
      0 < h ∧ ∃ C > 0, ∃ δ > 0, ∃ P : Polynomial ℝ,
        P.natDegree ≤ Nat.floor h ∧
          ∀ x : ℝ, |x - x₀| < δ → |f x - P.eval x| ≤ C * |x - x₀| ^ h :=
  Iff.rfl

/-- Characterization of `IsPointwiseHolderAt`. -/
@[simp, grind =]
theorem isPointwiseHolderAt_iff {f : ℝ → ℝ} {h x₀ : ℝ} :
    IsPointwiseHolderAt f h x₀ ↔
      0 < h ∧ ∃ C > 0, ∃ δ > 0, ∃ P : Polynomial ℝ,
        P.natDegree ≤ Nat.floor h ∧
          ∀ x : ℝ, |x - x₀| < δ → |f x - P.eval x| ≤ C * |x - x₀| ^ h :=
  Iff.rfl

namespace IsPointwiseHolderAt

/-- Every pointwise Hölder exponent witness is strictly positive. -/
theorem pos {f : ℝ → ℝ} {h x₀ : ℝ} (hf : IsPointwiseHolderAt f h x₀) : 0 < h :=
  hf.1

/-- Pointwise Hölder regularity fails for non-positive exponents. -/
theorem not_of_nonpos {f : ℝ → ℝ} {h x₀ : ℝ} (hh : h ≤ 0) : ¬ IsPointwiseHolderAt f h x₀ :=
  fun hf ↦ hh.not_gt hf.pos

/-- Constructor allowing a nonnegative (possibly zero) constant `C`. -/
theorem of_nonneg {f : ℝ → ℝ} {h x₀ C δ : ℝ} {P : Polynomial ℝ}
    (hh : 0 < h) (hC : 0 ≤ C) (hδ : 0 < δ) (hdeg : P.natDegree ≤ Nat.floor h)
    (hb : ∀ x : ℝ, |x - x₀| < δ → |f x - P.eval x| ≤ C * |x - x₀| ^ h) :
    IsPointwiseHolderAt f h x₀ := by
  refine ⟨hh, C + 1, by linarith, δ, hδ, P, hdeg, fun x hx ↦ ?_⟩
  refine (hb x hx).trans ?_
  have hr : 0 ≤ |x - x₀| ^ h := Real.rpow_nonneg (abs_nonneg _) h
  nlinarith

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℝ) (y : ℝ) :
    (∑ i ∈ s, g i).eval y = ∑ i ∈ s, (g i).eval y :=
  map_sum (Polynomial.evalRingHom y) g s

/-- Any witness polynomial `P` in `IsPointwiseHolderAt f h x₀` agrees with `f` at `x₀`. -/
private theorem eval_eq_of_bound {f : ℝ → ℝ} {h x₀ C δ : ℝ} {P : Polynomial ℝ}
    (hh : 0 < h) (hδ : 0 < δ)
    (hb : ∀ x : ℝ, |x - x₀| < δ → |f x - P.eval x| ≤ C * |x - x₀| ^ h) :
    P.eval x₀ = f x₀ := by
  have h0 := hb x₀ (by simpa using hδ)
  rw [sub_self, abs_zero, Real.zero_rpow hh.ne', mul_zero] at h0
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h0)).symm

/-- Pointwise Hölder regularity is antitone in the exponent `h > 0`, obtained by truncating the
Taylor expansion of the approximating polynomial at `x₀` to degree `⌊h'⌋₊`. -/
theorem antitone {f : ℝ → ℝ} {h h' x₀ : ℝ} (hh' : 0 < h') (hle : h' ≤ h)
    (hf : IsPointwiseHolderAt f h x₀) : IsPointwiseHolderAt f h' x₀ := by
  obtain ⟨_, C, hC, δ, hδ, P, _, hb⟩ := hf
  set m : ℕ := Nat.floor h'
  set T : Polynomial ℝ := Polynomial.taylor x₀ P
  set T_trunc : Polynomial ℝ :=
    ∑ i ∈ Finset.range (m + 1), Polynomial.C (T.coeff i) * Polynomial.X ^ i
  set Q : Polynomial ℝ := T_trunc.comp (Polynomial.X - Polynomial.C x₀)
  have hT_trunc_deg : T_trunc.natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_pow_le.trans (by simp)).trans hi_le)
  have hQ_deg : Q.natDegree ≤ m := by
    refine Polynomial.natDegree_comp_le.trans ?_
    calc
      T_trunc.natDegree * (Polynomial.X - Polynomial.C x₀).natDegree
          ≤ m * 1 := Nat.mul_le_mul hT_trunc_deg (Polynomial.natDegree_X_sub_C_le x₀)
      _ = m := mul_one m
  set N : ℕ := max T.natDegree m
  set R : ℝ := ∑ i ∈ Finset.Ico (m + 1) (N + 1), |T.coeff i|
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨hh', C + R, by linarith, min δ 1, lt_min hδ zero_lt_one, Q, hQ_deg, fun x hx ↦ ?_⟩
  have hxδ : |x - x₀| < δ := hx.trans_le (min_le_left _ _)
  have hx1 : |x - x₀| ≤ 1 := (hx.trans_le (min_le_right _ _)).le
  have hP_eval : P.eval x = ∑ i ∈ Finset.range (N + 1), T.coeff i * (x - x₀) ^ i := by
    rw [← Polynomial.taylor_eval_sub x₀ P x]
    exact T.eval_eq_sum_range' (by omega) (x - x₀)
  have hQ_eval : Q.eval x = ∑ i ∈ Finset.range (m + 1), T.coeff i * (x - x₀) ^ i := by
    simp only [Q, T_trunc, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [eval_finset_sum]
    simp
  have hPQ_diff : P.eval x - Q.eval x =
      ∑ i ∈ Finset.Ico (m + 1) (N + 1), T.coeff i * (x - x₀) ^ i := by
    rw [hP_eval, hQ_eval, ← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ N + 1)]
    ring
  have hPQ_bound : |P.eval x - Q.eval x| ≤ R * |x - x₀| ^ h' := by
    rw [hPQ_diff]
    calc
      |∑ i ∈ Finset.Ico (m + 1) (N + 1), T.coeff i * (x - x₀) ^ i|
          ≤ ∑ i ∈ Finset.Ico (m + 1) (N + 1), |T.coeff i * (x - x₀) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.Ico (m + 1) (N + 1), |T.coeff i| * |x - x₀| ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_pow]
      _ ≤ ∑ i ∈ Finset.Ico (m + 1) (N + 1), |T.coeff i| * |x - x₀| ^ h' := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hi_ge : m + 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hlt : h' < (i : ℝ) := by
          have hm : h' < (m : ℝ) + 1 := Nat.lt_floor_add_one h'
          have him : ((m + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi_ge
          push_cast at him
          linarith
        rw [← Real.rpow_natCast |x - x₀| i]
        exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx1 hh'.le hlt.le
      _ = R * |x - x₀| ^ h' := (Finset.sum_mul _ _ _).symm
  have hrpow_le : |x - x₀| ^ h ≤ |x - x₀| ^ h' :=
    Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx1 hh'.le hle
  calc
    |f x - Q.eval x| = |(f x - P.eval x) + (P.eval x - Q.eval x)| := by ring_nf
    _ ≤ |f x - P.eval x| + |P.eval x - Q.eval x| := abs_add_le _ _
    _ ≤ C * |x - x₀| ^ h + R * |x - x₀| ^ h' := add_le_add (hb x hxδ) hPQ_bound
    _ ≤ C * |x - x₀| ^ h' + R * |x - x₀| ^ h' := by gcongr
    _ = (C + R) * |x - x₀| ^ h' := by ring

/-- Any function satisfying `IsPointwiseHolderAt f h x₀` is continuous at `x₀`. -/
theorem continuousAt {f : ℝ → ℝ} {h x₀ : ℝ} (hf : IsPointwiseHolderAt f h x₀) :
    ContinuousAt f x₀ := by
  obtain ⟨hh, C, hC, δ, hδ, P, _, hb⟩ := hf
  have hPx₀ : P.eval x₀ = f x₀ := eval_eq_of_bound hh hδ hb
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hPcont : ContinuousAt (fun x ↦ P.eval x) x₀ := P.continuousAt
  obtain ⟨δ₁, hδ₁, hP_ball⟩ := Metric.continuousAt_iff.mp hPcont (ε / 2) (half_pos hε)
  have hrpow_tend : Tendsto (fun x : ℝ ↦ C * |x - x₀| ^ h) (𝓝 x₀) (𝓝 0) := by
    have hcont : Continuous fun x : ℝ ↦ C * |x - x₀| ^ h := by
      refine continuous_const.mul
        ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const ?_)
      intro x
      exact Or.inr hh.le
    simpa [Real.zero_rpow hh.ne'] using hcont.tendsto x₀
  obtain ⟨δ₂, hδ₂, hC_ball⟩ :=
    Metric.tendsto_nhds_nhds.mp hrpow_tend (ε / 2) (half_pos hε)
  refine ⟨min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂), fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hxδ : |x - x₀| < δ := hx.trans_le (min_le_left _ _)
  have hxδ₁ : dist x x₀ < δ₁ := by
    rw [Real.dist_eq]
    exact hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxδ₂ : dist x x₀ < δ₂ := by
    rw [Real.dist_eq]
    exact hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h1 : |f x - P.eval x| < ε / 2 := by
    have hle := hb x hxδ
    have h2 := hC_ball hxδ₂
    have hnonneg : 0 ≤ C * |x - x₀| ^ h := mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) h)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h2
    exact hle.trans_lt h2
  have h2 : |P.eval x - f x₀| < ε / 2 := by
    rw [← hPx₀, ← Real.dist_eq]
    exact hP_ball hxδ₁
  calc
    |f x - f x₀| = |(f x - P.eval x) + (P.eval x - f x₀)| := by ring_nf
    _ ≤ |f x - P.eval x| + |P.eval x - f x₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- If `IsPointwiseHolderAt f h x₀` holds with `h > 1`, then `f` has a derivative at `x₀` equal to
`P.derivative.eval x₀` for any witness polynomial `P`. -/
private theorem hasDerivAt_of_one_lt {f : ℝ → ℝ} {h x₀ C δ : ℝ} {P : Polynomial ℝ}
    (hh : 1 < h) (hδ : 0 < δ)
    (hb : ∀ x : ℝ, |x - x₀| < δ → |f x - P.eval x| ≤ C * |x - x₀| ^ h) :
    HasDerivAt f (P.derivative.eval x₀) x₀ := by
  have hh0 : 0 < h := zero_lt_one.trans hh
  have hPx₀ : P.eval x₀ = f x₀ := eval_eq_of_bound hh0 hδ hb
  have hzero : HasDerivAt (fun x ↦ f x - P.eval x) 0 x₀ := by
    rw [hasDerivAt_iff_tendsto]
    have htend : Tendsto (fun x : ℝ ↦ C * |x - x₀| ^ (h - 1)) (𝓝 x₀) (𝓝 0) := by
      have hcont : Continuous fun x : ℝ ↦ C * |x - x₀| ^ (h - 1) :=
        continuous_const.mul ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
          fun _ ↦ Or.inr (sub_pos.mpr hh).le)
      simpa [Real.zero_rpow (sub_pos.mpr hh).ne'] using hcont.tendsto x₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun x ↦ by positivity) ?_
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    simp only [sub_zero, Real.norm_eq_abs, hPx₀, sub_self, smul_zero]
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [(sub_pos.mpr hh).ne']
    · have hpos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      calc
        |x - x₀|⁻¹ * |f x - P.eval x| ≤ |x - x₀|⁻¹ * (C * |x - x₀| ^ h) := by
          gcongr
          exact hb x hx
        _ = C * (|x - x₀| ^ h * |x - x₀|⁻¹) := by ring
        _ = C * |x - x₀| ^ (h - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hpos, ← sub_eq_add_neg]
  have hsum : HasDerivAt (fun x ↦ (f x - P.eval x) + P.eval x)
      (0 + P.derivative.eval x₀) x₀ :=
    hzero.add (P.hasDerivAt x₀)
  rw [zero_add] at hsum
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (sub_add_cancel _ _).symm)

/-- Any function satisfying `IsPointwiseHolderAt f h x₀` with `1 < h` is differentiable at `x₀`. -/
theorem differentiableAt {f : ℝ → ℝ} {h x₀ : ℝ} (hf : IsPointwiseHolderAt f h x₀) (hh : 1 < h) :
    DifferentiableAt ℝ f x₀ := by
  obtain ⟨_, _, _, δ, hδ, P, _, hb⟩ := hf
  exact (hasDerivAt_of_one_lt hh hδ hb).differentiableAt

end IsPointwiseHolderAt

/-- For `0 < h < 1`, pointwise `h`-Hölder regularity at `x₀` is equivalent to the zero-degree
condition `|f x - f x₀| ≤ C * |x - x₀| ^ h` near `x₀`. -/
theorem isPointwiseHolderAt_iff_of_lt_one {f : ℝ → ℝ} {h x₀ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    IsPointwiseHolderAt f h x₀ ↔
      ∃ C > 0, ∃ δ > 0, ∀ x : ℝ, |x - x₀| < δ → |f x - f x₀| ≤ C * |x - x₀| ^ h := by
  have hfl : Nat.floor h = 0 := Nat.floor_eq_zero.mpr hh1
  constructor
  · rintro ⟨_, C, hC, δ, hδ, P, hdeg, hb⟩
    rw [hfl, Nat.le_zero] at hdeg
    have hPconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hPx₀ : P.eval x₀ = f x₀ := IsPointwiseHolderAt.eval_eq_of_bound hh0 hδ hb
    refine ⟨C, hC, δ, hδ, fun x hx ↦ ?_⟩
    have hPx : P.eval x = f x₀ := by
      calc
        P.eval x = (Polynomial.C (P.coeff 0)).eval x := by rw [← hPconst]
        _ = P.coeff 0 := Polynomial.eval_C
        _ = (Polynomial.C (P.coeff 0)).eval x₀ := Polynomial.eval_C.symm
        _ = P.eval x₀ := by rw [← hPconst]
        _ = f x₀ := hPx₀
    simpa [hPx] using hb x hx
  · rintro ⟨C, hC, δ, hδ, hb⟩
    refine ⟨hh0, C, hC, δ, hδ, Polynomial.C (f x₀), ?_, ?_⟩
    · simp [hfl]
    · simpa using hb

end Predicate

/-! ### Pointwise Hölder Exponent -/

section Exponent

/-- The pointwise Hölder exponent of `f : ℝ → ℝ` at `x₀ : ℝ`, defined as the supremum in
`ℝ≥0∞` of `ENNReal.ofReal h` over all exponents `h` for which `IsPointwiseHolderAt f h x₀`. -/
def pointwiseHolderExponent (f : ℝ → ℝ) (x₀ : ℝ) : ℝ≥0∞ :=
  ⨆ (h : ℝ) (_ : IsPointwiseHolderAt f h x₀), ENNReal.ofReal h

/-- Definitional unfolding of `pointwiseHolderExponent`. -/
theorem pointwiseHolderExponent_def (f : ℝ → ℝ) (x₀ : ℝ) :
    pointwiseHolderExponent f x₀ =
      ⨆ (h : ℝ) (_ : IsPointwiseHolderAt f h x₀), ENNReal.ofReal h :=
  rfl

/-- If `IsPointwiseHolderAt f h x₀` holds, then
`ENNReal.ofReal h ≤ pointwiseHolderExponent f x₀`. -/
theorem le_pointwiseHolderExponent {f : ℝ → ℝ} {h x₀ : ℝ} (hf : IsPointwiseHolderAt f h x₀) :
    ENNReal.ofReal h ≤ pointwiseHolderExponent f x₀ :=
  le_iSup₂_of_le h hf le_rfl

/-- If `IsPointwiseHolderAt f h' x₀` fails for every `h' > h`, then
`pointwiseHolderExponent f x₀ ≤ ENNReal.ofReal h`. -/
theorem pointwiseHolderExponent_le_of_not {f : ℝ → ℝ} {x₀ h : ℝ}
    (hnot : ∀ h', h < h' → ¬ IsPointwiseHolderAt f h' x₀) :
    pointwiseHolderExponent f x₀ ≤ ENNReal.ofReal h := by
  refine iSup₂_le fun h' hh' ↦ ENNReal.ofReal_le_ofReal ?_
  by_contra! hlt
  exact hnot h' hlt hh'

/-- If `α < pointwiseHolderExponent f x₀`, then there exists `h : ℝ` with
`α < ENNReal.ofReal h` and `IsPointwiseHolderAt f h x₀`. -/
theorem exists_isPointwiseHolderAt_of_lt_pointwiseHolderExponent {f : ℝ → ℝ} {x₀ : ℝ}
    {α : ℝ≥0∞} (hlt : α < pointwiseHolderExponent f x₀) :
    ∃ h : ℝ, α < ENNReal.ofReal h ∧ IsPointwiseHolderAt f h x₀ := by
  rw [pointwiseHolderExponent_def, lt_iSup_iff] at hlt
  obtain ⟨h, hh⟩ := hlt
  rw [lt_iSup_iff] at hh
  obtain ⟨hf, hα⟩ := hh
  exact ⟨h, hα, hf⟩

/-- Every `h > 0` strictly below `pointwiseHolderExponent f x₀` satisfies
`IsPointwiseHolderAt f h x₀`. -/
theorem isPointwiseHolderAt_of_lt_pointwiseHolderExponent {f : ℝ → ℝ} {h x₀ : ℝ} (hh : 0 < h)
    (hlt : ENNReal.ofReal h < pointwiseHolderExponent f x₀) :
    IsPointwiseHolderAt f h x₀ := by
  obtain ⟨h', hh', hf'⟩ := exists_isPointwiseHolderAt_of_lt_pointwiseHolderExponent hlt
  have hle : h ≤ h' := by
    by_contra! hgt
    exact hh'.not_ge (ENNReal.ofReal_le_ofReal hgt.le)
  exact hf'.antitone hh hle

/-- Characterization of strict lower bounds on `pointwiseHolderExponent`. -/
theorem lt_pointwiseHolderExponent_iff {f : ℝ → ℝ} {x₀ : ℝ} {α : ℝ≥0∞} :
    α < pointwiseHolderExponent f x₀ ↔
      ∃ h : ℝ, α < ENNReal.ofReal h ∧ IsPointwiseHolderAt f h x₀ :=
  ⟨exists_isPointwiseHolderAt_of_lt_pointwiseHolderExponent,
    fun ⟨_, hα, hf⟩ ↦ hα.trans_le (le_pointwiseHolderExponent hf)⟩

/-- If `f` is not pointwise `h`-Hölder at `x₀` for any `h > 0`, then its pointwise Hölder
exponent at `x₀` is `0`. -/
theorem pointwiseHolderExponent_eq_zero_of_not {f : ℝ → ℝ} {x₀ : ℝ}
    (hnot : ∀ h > 0, ¬ IsPointwiseHolderAt f h x₀) :
    pointwiseHolderExponent f x₀ = 0 := by
  refine le_antisymm ?_ bot_le
  simpa using pointwiseHolderExponent_le_of_not (h := 0) hnot

/-- If `f` is pointwise `h`-Hölder at `x₀` for all `h > 0`, then its pointwise Hölder exponent at
`x₀` is `⊤`. -/
theorem pointwiseHolderExponent_eq_top_of_forall {f : ℝ → ℝ} {x₀ : ℝ}
    (hall : ∀ h > 0, IsPointwiseHolderAt f h x₀) :
    pointwiseHolderExponent f x₀ = ⊤ := by
  by_contra hne
  set α := pointwiseHolderExponent f x₀
  have hlt : α < ENNReal.ofReal (α.toReal + 1) := by
    calc
      α = ENNReal.ofReal α.toReal := (ENNReal.ofReal_toReal hne).symm
      _ < ENNReal.ofReal (α.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := α)])).mpr
          (lt_add_one _)
  have hle : ENNReal.ofReal (α.toReal + 1) ≤ α :=
    le_pointwiseHolderExponent (hall (α.toReal + 1) (by linarith [ENNReal.toReal_nonneg (a := α)]))
  exact hlt.not_ge hle

/-- A function that is discontinuous at `x₀` has pointwise Hölder exponent `0` at `x₀`. -/
theorem pointwiseHolderExponent_eq_zero_of_not_continuousAt {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ¬ ContinuousAt f x₀) : pointwiseHolderExponent f x₀ = 0 :=
  pointwiseHolderExponent_eq_zero_of_not fun _ _ h ↦ hf h.continuousAt

/-- A function that is not differentiable at `x₀` has pointwise Hölder exponent at most `1` at
`x₀`. -/
theorem pointwiseHolderExponent_le_one_of_not_differentiableAt {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ¬ DifferentiableAt ℝ f x₀) : pointwiseHolderExponent f x₀ ≤ 1 := by
  simpa using pointwiseHolderExponent_le_of_not (h := 1) fun h' hh' hpt ↦
    hf (hpt.differentiableAt hh')

end Exponent

/-! ### Algebraic Closure and Neighborhood Congruence -/

section AlgebraAndCongr

namespace IsPointwiseHolderAt

/-- Pointwise Hölder regularity is closed under addition. -/
theorem add {f g : ℝ → ℝ} {h x₀ : ℝ} (hf : IsPointwiseHolderAt f h x₀)
    (hg : IsPointwiseHolderAt g h x₀) : IsPointwiseHolderAt (f + g) h x₀ := by
  obtain ⟨hh, C₁, hC₁, δ₁, hδ₁, P₁, hdeg₁, hb₁⟩ := hf
  obtain ⟨_, C₂, hC₂, δ₂, hδ₂, P₂, hdeg₂, hb₂⟩ := hg
  refine ⟨hh, C₁ + C₂, add_pos hC₁ hC₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, P₁ + P₂, ?_, fun x hx ↦ ?_⟩
  · exact (Polynomial.natDegree_add_le P₁ P₂).trans (max_le hdeg₁ hdeg₂)
  · have h1 := hb₁ x (hx.trans_le (min_le_left _ _))
    have h2 := hb₂ x (hx.trans_le (min_le_right _ _))
    calc
      |(f + g) x - (P₁ + P₂).eval x| = |(f x - P₁.eval x) + (g x - P₂.eval x)| := by
        simp only [Pi.add_apply, Polynomial.eval_add]
        ring_nf
      _ ≤ |f x - P₁.eval x| + |g x - P₂.eval x| := abs_add_le _ _
      _ ≤ C₁ * |x - x₀| ^ h + C₂ * |x - x₀| ^ h := add_le_add h1 h2
      _ = (C₁ + C₂) * |x - x₀| ^ h := by ring

/-- Pointwise Hölder regularity is closed under negation. -/
theorem neg {f : ℝ → ℝ} {h x₀ : ℝ} (hf : IsPointwiseHolderAt f h x₀) :
    IsPointwiseHolderAt (-f) h x₀ := by
  obtain ⟨hh, C, hC, δ, hδ, P, hdeg, hb⟩ := hf
  refine ⟨hh, C, hC, δ, hδ, -P, ?_, fun x hx ↦ ?_⟩
  · simpa using hdeg
  · calc
      |(-f) x - (-P).eval x| = |-(f x - P.eval x)| := by
        simp only [Pi.neg_apply, Polynomial.eval_neg]
        ring_nf
      _ = |f x - P.eval x| := abs_neg _
      _ ≤ C * |x - x₀| ^ h := hb x hx

/-- Pointwise Hölder regularity is closed under subtraction. -/
theorem sub {f g : ℝ → ℝ} {h x₀ : ℝ} (hf : IsPointwiseHolderAt f h x₀)
    (hg : IsPointwiseHolderAt g h x₀) : IsPointwiseHolderAt (f - g) h x₀ := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Pointwise Hölder regularity is closed under scalar multiplication. -/
theorem smul {f : ℝ → ℝ} {h x₀ : ℝ} (c : ℝ) (hf : IsPointwiseHolderAt f h x₀) :
    IsPointwiseHolderAt (c • f) h x₀ := by
  obtain ⟨hh, C, hC, δ, hδ, P, hdeg, hb⟩ := hf
  refine ⟨hh, (|c| + 1) * C, mul_pos (by positivity) hC, δ, hδ, c • P, ?_, fun x hx ↦ ?_⟩
  · exact (Polynomial.natDegree_smul_le c P).trans hdeg
  · have hr : 0 ≤ C * |x - x₀| ^ h := mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) h)
    calc
      |(c • f) x - (c • P).eval x| = |c * (f x - P.eval x)| := by
        simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_smul]
        ring_nf
      _ = |c| * |f x - P.eval x| := abs_mul _ _
      _ ≤ |c| * (C * |x - x₀| ^ h) := mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg c)
      _ ≤ (|c| + 1) * (C * |x - x₀| ^ h) := by nlinarith
      _ = (|c| + 1) * C * |x - x₀| ^ h := by ring

/-- Pointwise Hölder regularity is preserved when two functions agree on an open ball around
`x₀`. -/
theorem congr {f g : ℝ → ℝ} {h x₀ ε : ℝ} (hf : IsPointwiseHolderAt f h x₀) (hε : 0 < ε)
    (hfg : ∀ x : ℝ, |x - x₀| < ε → g x = f x) : IsPointwiseHolderAt g h x₀ := by
  obtain ⟨hh, C, hC, δ, hδ, P, hdeg, hb⟩ := hf
  refine ⟨hh, C, hC, min δ ε, lt_min hδ hε, P, hdeg, fun x hx ↦ ?_⟩
  rw [hfg x (hx.trans_le (min_le_right _ _))]
  exact hb x (hx.trans_le (min_le_left _ _))

/-- Pointwise Hölder regularity is preserved under eventual equality in a neighborhood of `x₀`. -/
theorem congr_of_eventuallyEq {f g : ℝ → ℝ} {h x₀ : ℝ} (hf : IsPointwiseHolderAt f h x₀)
    (hfg : g =ᶠ[𝓝 x₀] f) : IsPointwiseHolderAt g h x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hfg
  exact hf.congr hε fun x hx ↦ hball (by simpa [Real.dist_eq] using hx)

end IsPointwiseHolderAt

/-- Pointwise Hölder regularity is invariant under negation. -/
theorem isPointwiseHolderAt_neg_iff {f : ℝ → ℝ} {h x₀ : ℝ} :
    IsPointwiseHolderAt (-f) h x₀ ↔ IsPointwiseHolderAt f h x₀ :=
  ⟨fun hf ↦ by simpa using hf.neg, fun hf ↦ hf.neg⟩

/-- Scaling by a nonzero scalar preserves pointwise Hölder regularity. -/
theorem isPointwiseHolderAt_smul_iff {f : ℝ → ℝ} {h x₀ c : ℝ} (hc : c ≠ 0) :
    IsPointwiseHolderAt (c • f) h x₀ ↔ IsPointwiseHolderAt f h x₀ := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.smul c⟩
  have hinv : c⁻¹ • (c • f) = f := by
    ext x
    simp [inv_mul_cancel_left₀ hc]
  rw [← hinv]
  exact hf.smul c⁻¹

/-- Pointwise Hölder regularity depends only on the germ of `f` at `x₀`. -/
theorem isPointwiseHolderAt_congr {f g : ℝ → ℝ} {h x₀ : ℝ} (hfg : f =ᶠ[𝓝 x₀] g) :
    IsPointwiseHolderAt f h x₀ ↔ IsPointwiseHolderAt g h x₀ :=
  ⟨fun hf ↦ hf.congr_of_eventuallyEq hfg.symm, fun hg ↦ hg.congr_of_eventuallyEq hfg⟩

/-- The pointwise Hölder exponent of `f + g` is at least the minimum of the exponents of `f` and
`g`. -/
theorem min_le_pointwiseHolderExponent_add {f g : ℝ → ℝ} {x₀ : ℝ} :
    min (pointwiseHolderExponent f x₀) (pointwiseHolderExponent g x₀) ≤
      pointwiseHolderExponent (f + g) x₀ := by
  refine le_of_forall_lt fun α hα ↦ ?_
  obtain ⟨h₁, hh₁, hf⟩ :=
    exists_isPointwiseHolderAt_of_lt_pointwiseHolderExponent (hα.trans_le (min_le_left _ _))
  obtain ⟨h₂, hh₂, hg⟩ :=
    exists_isPointwiseHolderAt_of_lt_pointwiseHolderExponent (hα.trans_le (min_le_right _ _))
  have hm : 0 < min h₁ h₂ := lt_min hf.pos hg.pos
  have hfg : IsPointwiseHolderAt (f + g) (min h₁ h₂) x₀ :=
    (hf.antitone hm (min_le_left _ _)).add (hg.antitone hm (min_le_right _ _))
  have hmin_lt : α < ENNReal.ofReal (min h₁ h₂) := by
    rw [ENNReal.ofReal_min]
    exact lt_min hh₁ hh₂
  exact hmin_lt.trans_le (le_pointwiseHolderExponent hfg)

/-- Negation preserves the pointwise Hölder exponent. -/
@[simp]
theorem pointwiseHolderExponent_neg (f : ℝ → ℝ) (x₀ : ℝ) :
    pointwiseHolderExponent (-f) x₀ = pointwiseHolderExponent f x₀ := by
  simp only [pointwiseHolderExponent_def, isPointwiseHolderAt_neg_iff]

/-- The pointwise Hölder exponent of `f - g` is at least the minimum of the exponents of `f` and
`g`. -/
theorem min_le_pointwiseHolderExponent_sub {f g : ℝ → ℝ} {x₀ : ℝ} :
    min (pointwiseHolderExponent f x₀) (pointwiseHolderExponent g x₀) ≤
      pointwiseHolderExponent (f - g) x₀ := by
  rw [sub_eq_add_neg]
  simpa only [pointwiseHolderExponent_neg] using
    min_le_pointwiseHolderExponent_add (f := f) (g := -g)

/-- Scalar multiplication does not decrease the pointwise Hölder exponent. -/
theorem le_pointwiseHolderExponent_smul (c : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    pointwiseHolderExponent f x₀ ≤ pointwiseHolderExponent (c • f) x₀ :=
  iSup₂_le fun _ hf ↦ le_pointwiseHolderExponent (hf.smul c)

/-- Scaling by a nonzero scalar preserves the pointwise Hölder exponent. -/
@[simp]
theorem pointwiseHolderExponent_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (x₀ : ℝ) :
    pointwiseHolderExponent (c • f) x₀ = pointwiseHolderExponent f x₀ := by
  simp only [pointwiseHolderExponent_def, isPointwiseHolderAt_smul_iff hc]

/-- Functions agreeing on a neighborhood of `x₀` have the same pointwise Hölder exponent at `x₀`. -/
theorem pointwiseHolderExponent_congr {f g : ℝ → ℝ} {x₀ : ℝ} (hfg : f =ᶠ[𝓝 x₀] g) :
    pointwiseHolderExponent f x₀ = pointwiseHolderExponent g x₀ := by
  simp only [pointwiseHolderExponent_def, isPointwiseHolderAt_congr hfg]

/-- Functions agreeing on an open ball around `x₀` have the same pointwise Hölder exponent at
`x₀`. -/
theorem pointwiseHolderExponent_congr_of_ball {f g : ℝ → ℝ} {x₀ ε : ℝ} (hε : 0 < ε)
    (hfg : ∀ x : ℝ, |x - x₀| < ε → f x = g x) :
    pointwiseHolderExponent f x₀ = pointwiseHolderExponent g x₀ :=
  pointwiseHolderExponent_congr <| Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun {y} hy ↦
    hfg y (by simpa [Real.dist_eq] using hy)⟩

end AlgebraAndCongr

end MeasureTheory

/-! ### Bridges from Global/Local Hölder Continuity and Local `C^n` Regularity -/

section Bridges

open MeasureTheory

namespace HolderOnWith

/-- Local `α`-Hölder continuity on a ball around `x₀` (with `0 < α`) implies pointwise `α`-Hölder
regularity at `x₀`. -/
theorem isPointwiseHolderAt {C α : ℝ≥0} {f : ℝ → ℝ} {x₀ δ : ℝ}
    (hf : HolderOnWith C α f (Metric.ball x₀ δ)) (hδ : 0 < δ) (hα : 0 < α) :
    IsPointwiseHolderAt f α x₀ := by
  refine IsPointwiseHolderAt.of_nonneg (C := C) (P := Polynomial.C (f x₀)) hα C.coe_nonneg hδ
    (by simp) fun x hx ↦ ?_
  have hx_ball : x ∈ Metric.ball x₀ δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  have hdist := hf.dist_le hx_ball (Metric.mem_ball_self hδ)
  simpa [Real.dist_eq] using hdist

/-- Local `α`-Hölder continuity on a ball around `x₀` (with `0 < α`) gives
`ENNReal.ofReal α ≤ pointwiseHolderExponent f x₀`. -/
theorem le_pointwiseHolderExponent {C α : ℝ≥0} {f : ℝ → ℝ} {x₀ δ : ℝ}
    (hf : HolderOnWith C α f (Metric.ball x₀ δ)) (hδ : 0 < δ) (hα : 0 < α) :
    ENNReal.ofReal α ≤ pointwiseHolderExponent f x₀ :=
  MeasureTheory.le_pointwiseHolderExponent (hf.isPointwiseHolderAt hδ hα)

end HolderOnWith

namespace HolderWith

/-- Global `α`-Hölder continuity (`0 < α`) implies pointwise `α`-Hölder regularity at every point
`x₀`. -/
theorem isPointwiseHolderAt {C α : ℝ≥0} {f : ℝ → ℝ} (hf : HolderWith C α f) (hα : 0 < α)
    (x₀ : ℝ) : IsPointwiseHolderAt f α x₀ :=
  (hf.holderOnWith (Metric.ball x₀ 1)).isPointwiseHolderAt one_pos hα

/-- Global `α`-Hölder continuity (`0 < α`) gives `ENNReal.ofReal α ≤ pointwiseHolderExponent f x₀`
at every point `x₀`. -/
theorem le_pointwiseHolderExponent {C α : ℝ≥0} {f : ℝ → ℝ} (hf : HolderWith C α f) (hα : 0 < α)
    (x₀ : ℝ) : ENNReal.ofReal α ≤ pointwiseHolderExponent f x₀ :=
  MeasureTheory.le_pointwiseHolderExponent (hf.isPointwiseHolderAt hα x₀)

end HolderWith

namespace LipschitzWith

/-- Global Lipschitz continuity implies pointwise `1`-Hölder regularity at every point `x₀`. -/
theorem isPointwiseHolderAt {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (x₀ : ℝ) :
    IsPointwiseHolderAt f 1 x₀ := by
  simpa using hf.holderWith.isPointwiseHolderAt zero_lt_one x₀

/-- Global Lipschitz continuity implies `1 ≤ pointwiseHolderExponent f x₀` at every point
`x₀`. -/
theorem one_le_pointwiseHolderExponent {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (x₀ : ℝ) :
    1 ≤ pointwiseHolderExponent f x₀ := by
  simpa using MeasureTheory.le_pointwiseHolderExponent (hf.isPointwiseHolderAt x₀)

end LipschitzWith

/-- Local `C^n` smoothness on a ball around `x₀` (`1 ≤ n`) implies pointwise `n`-Hölder
regularity at `x₀` via Taylor's theorem with Lagrange remainder. -/
theorem ContDiffOn.isPointwiseHolderAt {f : ℝ → ℝ} {n : ℕ} {x₀ δ : ℝ}
    (hf : ContDiffOn ℝ n f (Metric.ball x₀ δ)) (hδ : 0 < δ) (hn : 1 ≤ n) :
    IsPointwiseHolderAt f n x₀ := by
  set m : ℕ := n - 1
  have hmn : m + 1 = n := Nat.sub_add_cancel hn
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hsub : Metric.closedBall x₀ δ' ⊆ Metric.ball x₀ δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ)
  have hcont_within : ContinuousOn (iteratedDerivWithin n f (Metric.ball x₀ δ))
      (Metric.ball x₀ δ) :=
    hf.continuousOn_iteratedDerivWithin le_rfl Metric.isOpen_ball.uniqueDiffOn
  have hcont : ContinuousOn (iteratedDeriv n f) (Metric.ball x₀ δ) := by
    refine hcont_within.congr fun y hy ↦ ?_
    exact (iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
      (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hy)) hy).symm
  have hcompact : IsCompact (Metric.closedBall x₀ δ') := isCompact_closedBall x₀ δ'
  have hne : (Metric.closedBall x₀ δ').Nonempty := Metric.nonempty_closedBall.mpr hδ'.le
  obtain ⟨y₀, _, hy₀⟩ := hcompact.exists_isMaxOn hne (hcont.mono hsub).norm
  set M : ℝ := |iteratedDeriv n f y₀|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hM_bound : ∀ y ∈ Metric.closedBall x₀ δ', |iteratedDeriv n f y| ≤ M :=
    fun y hy ↦ hy₀ hy
  set P : Polynomial ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      Polynomial.C ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f x₀) *
        (Polynomial.X - Polynomial.C x₀) ^ k
  have hP_deg : P.natDegree ≤ Nat.floor (n : ℝ) := by
    rw [Nat.floor_natCast]
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := m) fun k hk ↦ ?_).trans (by omega)
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_pow_le.trans (by simp)).trans hk_le)
  refine IsPointwiseHolderAt.of_nonneg (C := M / (Nat.factorial n : ℝ)) (P := P)
    (Nat.cast_pos.mpr hn) (by positivity) hδ' hP_deg fun x hx ↦ ?_
  rcases eq_or_ne x x₀ with hxeq | hxne
  · have hP_x₀ : P.eval x₀ = f x₀ := by
      simp only [P]
      rw [IsPointwiseHolderAt.eval_finset_sum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        simp [zero_pow hk0]
      · simp
    rw [hxeq, hP_x₀, sub_self, abs_zero]
    positivity
  · have huIcc_sub : Set.uIcc x₀ x ⊆ Metric.closedBall x₀ δ' := by
      rw [Real.closedBall_eq_Icc]
      refine Set.uIcc_subset_Icc ?_ ?_
      · rw [← Real.closedBall_eq_Icc]
        exact Metric.mem_closedBall_self hδ'.le
      · rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall, Real.dist_eq]
        exact hx.le
    have hf_uIcc : ContDiffOn ℝ (m + 1 : ℕ) f (Set.uIcc x₀ x) := by
      rw [hmn]
      exact hf.mono (huIcc_sub.trans hsub)
    have hf_uIcc' : ContDiffOn ℝ (↑m + 1) f (Set.uIcc x₀ x) := by
      simpa [Nat.cast_add, Nat.cast_one] using hf_uIcc
    obtain ⟨x', hx'mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxne.symm hf_uIcc'
    have hx'ball : x' ∈ Metric.closedBall x₀ δ' := huIcc_sub (Set.uIoo_subset_uIcc_self hx'mem)
    have hP_eq_taylor : P.eval x = taylorWithinEval f m (Set.uIcc x₀ x) x₀ x := by
      rw [taylor_within_apply]
      simp only [P]
      rw [IsPointwiseHolderAt.eval_finset_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (by omega)
      have hcd : ContDiffAt ℝ k f x₀ :=
        (hf.contDiffAt (Metric.ball_mem_nhds x₀ hδ)).of_le (mod_cast hk_le)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, smul_eq_mul]
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxne.symm) hcd Set.left_mem_uIcc]
      ring
    have hfac : |(Nat.factorial n : ℝ)| = (Nat.factorial n : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
    rw [hP_eq_taylor, hrem, hmn, Real.rpow_natCast]
    calc
      |iteratedDeriv n f x' * (x - x₀) ^ n / (Nat.factorial n : ℝ)|
          = |iteratedDeriv n f x'| / (Nat.factorial n : ℝ) * |x - x₀| ^ n := by
        rw [abs_div, abs_mul, abs_pow, hfac]
        ring
      _ ≤ M / (Nat.factorial n : ℝ) * |x - x₀| ^ n := by
        gcongr
        exact hM_bound x' hx'ball

/-- Local `C^n` smoothness on a ball around `x₀` (`1 ≤ n`) implies
`(n : ℝ≥0∞) ≤ pointwiseHolderExponent f x₀`. -/
theorem ContDiffOn.natCast_le_pointwiseHolderExponent {f : ℝ → ℝ} {n : ℕ} {x₀ δ : ℝ}
    (hf : ContDiffOn ℝ n f (Metric.ball x₀ δ)) (hδ : 0 < δ) (hn : 1 ≤ n) :
    (n : ℝ≥0∞) ≤ pointwiseHolderExponent f x₀ := by
  simpa [ENNReal.ofReal_natCast] using le_pointwiseHolderExponent (hf.isPointwiseHolderAt hδ hn)

/-- Any function that is `C^∞` on a ball around `x₀` has pointwise Hölder exponent `⊤` at
`x₀`. -/
theorem ContDiffOn.pointwiseHolderExponent_eq_top {f : ℝ → ℝ} {x₀ δ : ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Metric.ball x₀ δ)) (hδ : 0 < δ) :
    pointwiseHolderExponent f x₀ = ⊤ := by
  refine pointwiseHolderExponent_eq_top_of_forall fun h hh ↦ ?_
  set n : ℕ := Nat.floor h + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hle : h ≤ n := by
    push_cast [n]
    exact (Nat.lt_floor_add_one h).le
  have hfn : ContDiffOn ℝ n f (Metric.ball x₀ δ) := hf.of_le le_top
  exact (hfn.isPointwiseHolderAt hδ hn1).antitone hh hle

/-- Local `ContDiffAt ℝ n f x₀` (`1 ≤ n`) implies pointwise `n`-Hölder regularity at `x₀`. -/
theorem ContDiffAt.isPointwiseHolderAt {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ n f x₀) (hn : 1 ≤ n) : IsPointwiseHolderAt f n x₀ := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hu
  exact (hfu.mono hsub).isPointwiseHolderAt hδ hn

end Bridges

namespace MeasureTheory

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Every constant function satisfies `IsPointwiseHolderAt (fun _ ↦ c) h x₀` for all `h > 0`. -/
theorem isPointwiseHolderAt_const {c x₀ h : ℝ} (hh : 0 < h) :
    IsPointwiseHolderAt (fun _ : ℝ ↦ c) h x₀ :=
  IsPointwiseHolderAt.of_nonneg (C := 0) (P := Polynomial.C c) hh le_rfl one_pos (by simp)
    fun x _ ↦ by simp

/-- The pointwise Hölder exponent of a constant function is `⊤`. -/
@[simp]
theorem pointwiseHolderExponent_const (c x₀ : ℝ) :
    pointwiseHolderExponent (fun _ : ℝ ↦ c) x₀ = ⊤ :=
  pointwiseHolderExponent_eq_top_of_forall fun _ hh ↦ isPointwiseHolderAt_const hh

/-- The absolute value function satisfies `IsPointwiseHolderAt abs h 0` for every `0 < h ≤ 1`. -/
theorem isPointwiseHolderAt_abs_zero {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    IsPointwiseHolderAt abs h 0 := by
  have h1 : IsPointwiseHolderAt abs 1 0 := by
    refine ⟨zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, 0, by simp, fun x _ ↦ ?_⟩
    simp
  exact h1.antitone hh0 hh1

/-- The absolute value function fails `IsPointwiseHolderAt abs h 0` for every `h > 1` because it
is not differentiable at `0`. -/
theorem not_isPointwiseHolderAt_abs_zero {h : ℝ} (hh : 1 < h) :
    ¬ IsPointwiseHolderAt abs h 0 :=
  fun hpt ↦ not_differentiableAt_abs_zero (hpt.differentiableAt hh)

/-- The pointwise Hölder exponent of `abs` at `0` equals `1`. -/
@[simp]
theorem pointwiseHolderExponent_abs_zero : pointwiseHolderExponent abs 0 = 1 := by
  refine le_antisymm ?_ ?_
  · exact pointwiseHolderExponent_le_one_of_not_differentiableAt not_differentiableAt_abs_zero
  · simpa using le_pointwiseHolderExponent (isPointwiseHolderAt_abs_zero zero_lt_one le_rfl)

/-- For `0 < α ≤ 1`, the cusp `x ↦ |x| ^ α` satisfies `IsPointwiseHolderAt` at `0` for every
exponent `0 < h ≤ α`. -/
theorem isPointwiseHolderAt_abs_rpow_zero {α h : ℝ} (hα1 : α ≤ 1) (hh0 : 0 < h) (hhα : h ≤ α) :
    IsPointwiseHolderAt (fun x : ℝ ↦ |x| ^ α) h 0 := by
  have hα0 : 0 < α := hh0.trans_le hhα
  have hnn : α.toNNReal ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hα0.le]
    exact hα1
  have hholder := TauCeti.holderWith_norm_rpow (E := ℝ) hnn
  have hpt : IsPointwiseHolderAt (fun x : ℝ ↦ |x| ^ α) α 0 := by
    have hpos : (0 : ℝ≥0) < α.toNNReal := by
      rw [← NNReal.coe_pos, Real.coe_toNNReal _ hα0.le]
      exact hα0
    simpa [Real.norm_eq_abs, Real.coe_toNNReal _ hα0.le] using
      hholder.isPointwiseHolderAt hpos 0
  exact hpt.antitone hh0 hhα

/-- For `0 < α < 1`, the cusp `x ↦ |x| ^ α` fails `IsPointwiseHolderAt` at `0` for every
exponent `h > α`. -/
theorem not_isPointwiseHolderAt_abs_rpow_zero {α h : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hh : α < h) : ¬ IsPointwiseHolderAt (fun x : ℝ ↦ |x| ^ α) h 0 := by
  rintro ⟨_, C, hC, δ, hδ, P, _, hb⟩
  have hP0 : P.eval 0 = 0 := by
    have h0 := IsPointwiseHolderAt.eval_eq_of_bound (hα0.trans hh) hδ hb
    simpa [Real.zero_rpow hα0.ne'] using h0
  set d : ℝ := P.derivative.eval 0
  have hderiv : HasDerivAt (fun x ↦ P.eval x) d 0 := P.hasDerivAt 0
  rw [hasDerivAt_iff_tendsto] at hderiv
  obtain ⟨δ₁, hδ₁, hP_ball⟩ := Metric.tendsto_nhds_nhds.mp hderiv 1 zero_lt_one
  set M : ℝ := |d| + 1
  have hM : 0 ≤ M := by positivity
  have hP_lin : ∀ x : ℝ, |x| < δ₁ → |P.eval x| ≤ M * |x| := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hne
    · simp [hP0]
    · have hball : dist x 0 < δ₁ := by simpa [Real.dist_eq] using hx
      have h1 := hP_ball hball
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), sub_zero, hP0, sub_zero,
        Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at h1
      have hpos : 0 < |x| := abs_pos.mpr hne
      have hdiff : |P.eval x - x * d| ≤ 1 * |x| := by
        calc
          |P.eval x - x * d| = |x| * (|x|⁻¹ * |P.eval x - x * d|) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
          _ ≤ |x| * 1 := by gcongr
          _ = 1 * |x| := mul_comm _ _
      calc
        |P.eval x| = |(P.eval x - x * d) + x * d| := by ring_nf
        _ ≤ |P.eval x - x * d| + |x * d| := abs_add_le _ _
        _ ≤ 1 * |x| + |x| * |d| := by
          rw [abs_mul]
          exact add_le_add hdiff le_rfl
        _ = M * |x| := by simp only [M]; ring
  have htend : Tendsto (fun t : ℝ ↦ C * |t| ^ (h - α) + M * |t| ^ (1 - α)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ C * |t| ^ (h - α) + M * |t| ^ (1 - α) :=
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hh).le)).add
        (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hα1).le))
    simpa [Real.zero_rpow (sub_pos.mpr hh).ne', Real.zero_rpow (sub_pos.mpr hα1).ne'] using
      hcont.tendsto 0
  obtain ⟨δ₂, hδ₂, hsmall⟩ := Metric.tendsto_nhds_nhds.mp htend 1 zero_lt_one
  set x : ℝ := min (δ / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hx_pos : 0 < x := lt_min (half_pos hδ) (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have hxδ : |x - 0| < δ := by
    rw [sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hxδ₁ : |x| < δ₁ := by
    rw [abs_of_pos hx_pos]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁)
  have hxδ₂ : dist x 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂)
  have hlt1 : C * x ^ (h - α) + M * x ^ (1 - α) < 1 := by
    have hs := hsmall hxδ₂
    have hnonneg : 0 ≤ C * |x| ^ (h - α) + M * |x| ^ (1 - α) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, abs_of_pos hx_pos] at hs
    exact hs
  have hbound : x ^ α ≤ C * x ^ h + M * x := by
    have h1 := hb x hxδ
    dsimp only at h1
    have h2 := hP_lin x hxδ₁
    rw [sub_zero, abs_of_pos hx_pos] at h1
    rw [abs_of_pos hx_pos] at h2
    calc
      x ^ α = |(x ^ α - P.eval x) + P.eval x| := by
        rw [sub_add_cancel, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      _ ≤ |x ^ α - P.eval x| + |P.eval x| := abs_add_le _ _
      _ ≤ C * x ^ h + M * x := add_le_add h1 h2
  have hlt2 : C * x ^ h + M * x < x ^ α := by
    calc
      C * x ^ h + M * x = x ^ α * (C * x ^ (h - α) + M * x ^ (1 - α)) := by
        rw [mul_add]
        congr 1
        · rw [← mul_assoc, mul_comm (x ^ α) C, mul_assoc, ← Real.rpow_add hx_pos]
          ring_nf
        · rw [← mul_assoc, mul_comm (x ^ α) M, mul_assoc, ← Real.rpow_add hx_pos,
            add_sub_cancel, Real.rpow_one]
      _ < x ^ α * 1 := by gcongr
      _ = x ^ α := mul_one _
  exact (hbound.trans_lt hlt2).false

/-- For `0 < α < 1`, the pointwise Hölder exponent of `x ↦ |x| ^ α` at `0` equals
`ENNReal.ofReal α`. -/
theorem pointwiseHolderExponent_abs_rpow_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    pointwiseHolderExponent (fun x : ℝ ↦ |x| ^ α) 0 = ENNReal.ofReal α := by
  refine le_antisymm ?_ ?_
  · exact pointwiseHolderExponent_le_of_not fun h' hh' ↦
      not_isPointwiseHolderAt_abs_rpow_zero hα0 hα1 hh'
  · exact le_pointwiseHolderExponent (isPointwiseHolderAt_abs_rpow_zero hα1.le hα0 le_rfl)

/-- The singleton indicator `Set.indicator {0} (fun _ ↦ 1)` is discontinuous at `0`, hence fails
`IsPointwiseHolderAt` at `0` for every exponent `h`. -/
theorem not_isPointwiseHolderAt_indicator_singleton_zero (h : ℝ) :
    ¬ IsPointwiseHolderAt (Set.indicator {0} (fun _ ↦ (1 : ℝ))) h 0 := by
  intro hf
  have hc := hf.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hlt := hball hmem
  have hne : δ / 2 ≠ 0 := (half_pos hδ).ne'
  rw [Real.dist_eq] at hlt
  simp [Set.indicator_of_mem, Set.indicator_of_notMem, hne] at hlt
  norm_num at hlt

/-- The pointwise Hölder exponent of `Set.indicator {0} (fun _ ↦ 1)` at `0` equals `0`. -/
theorem pointwiseHolderExponent_indicator_singleton_zero :
    pointwiseHolderExponent (Set.indicator {0} (fun _ ↦ (1 : ℝ))) 0 = 0 :=
  pointwiseHolderExponent_eq_zero_of_not fun h _ ↦
    not_isPointwiseHolderAt_indicator_singleton_zero h

end Witnesses

end MeasureTheory
