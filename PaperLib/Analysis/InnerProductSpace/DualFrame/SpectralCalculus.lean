module

public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame
public import PaperLib.Analysis.Spectral.CompactInvariance
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar Norm Rigidity, Operator Gelfand Radii, and Power-Mean Rigidity

Foundational scalar, operator-theoretic, and convex-analytic toolkit over `𝕜` (`[RCLike 𝕜]`):

* Sum-norm rigidity for finite families in `RCLike` fields (`RCLike.eq_ofReal_norm_of_re_eq_norm`,
  `RCLike.eq_ofReal_norm_of_sum_re_eq_sum_norm`,
  `RCLike.im_eq_zero_and_re_nonneg_of_sum_re_eq_sum_norm`).
* Similarity/isometry invariance of `ContinuousLinearMap.gelfandRadius` and the C*-norm identity
  `IsSelfAdjoint.gelfandRadius_eq_norm` for self-adjoint bounded operators.
* Strict Bernoulli and weighted/uniform power-mean inequalities with equality characterizations
  across `p > 1`, `0 < p < 1`, and `p < 0`.

## Main declarations

* `RCLike.eq_ofReal_norm_of_re_eq_norm`, `RCLike.eq_ofReal_norm_of_sum_re_eq_sum_norm`,
  `RCLike.im_eq_zero_and_re_nonneg_of_sum_re_eq_sum_norm`.
* `ContinuousLinearMap.gelfandRadius_conj_continuousLinearEquiv`,
  `ContinuousLinearMap.gelfandRadius_conj_linearIsometryEquiv`,
  `IsSelfAdjoint.gelfandRadius_eq_norm`.
* `Real.rpow_sub_one_gt_mul_sub_one`, `Real.rpow_sub_one_lt_mul_sub_one`,
  `Real.strictConvexOn_rpow_Ioi_of_neg`, `Real.rpow_weighted_mean_le`,
  `Real.rpow_weighted_mean_eq_iff`, `Real.weighted_mean_rpow_le`,
  `Real.weighted_mean_rpow_eq_iff_of_lt_one`, `Real.rpow_weighted_mean_le_of_neg`,
  `Real.rpow_weighted_mean_eq_iff_of_neg`, `Real.rpow_arithMean_le`, `Real.rpow_arithMean_eq_iff`,
  `Real.arithMean_le_rpow_mean`, `Real.arithMean_eq_rpow_mean_iff`,
  `Real.eq_div_card_of_sum_eq_of_sum_rpow_eq`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProduct InnerProductSpace NNReal

/-! ### Scalar Sum-Norm Rigidity over `RCLike` -/

namespace RCLike

section ScalarNormRigidity

variable {𝕜 : Type*} [RCLike 𝕜]

/-- An `RCLike` scalar whose real part equals its norm coincides with `(‖z‖ : 𝕜)`. -/
theorem eq_ofReal_norm_of_re_eq_norm {z : 𝕜} (h : RCLike.re z = ‖z‖) : z = (‖z‖ : 𝕜) := by
  have him_sq : RCLike.im z * RCLike.im z = 0 := by
    have hnsq := RCLike.norm_sq_eq_def (z := z)
    rw [h] at hnsq
    linarith
  have him : RCLike.im z = 0 := mul_self_eq_zero.mp him_sq
  apply RCLike.ext
  · simpa using h
  · simp [him]

/-- **Sum-norm rigidity over `RCLike`.** If `∑ i ∈ s, RCLike.re (z i) = ∑ i ∈ s, ‖z i‖`, then
every term satisfies `z i = (‖z i‖ : 𝕜)`. -/
theorem eq_ofReal_norm_of_sum_re_eq_sum_norm {ι : Type*} {s : Finset ι} {z : ι → 𝕜}
    (h : ∑ i ∈ s, RCLike.re (z i) = ∑ i ∈ s, ‖z i‖) :
    ∀ i ∈ s, z i = (‖z i‖ : 𝕜) := by
  have hdiff : ∑ i ∈ s, (‖z i‖ - RCLike.re (z i)) = 0 := by
    rw [Finset.sum_sub_distrib, h, sub_self]
  have hterm : ∀ i ∈ s, ‖z i‖ - RCLike.re (z i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      sub_nonneg.mpr ((le_abs_self _).trans (RCLike.abs_re_le_norm (z i)))).mp hdiff
  exact fun i hi ↦ eq_ofReal_norm_of_re_eq_norm (sub_eq_zero.mp (hterm i hi)).symm

/-- Real-and-imaginary consequence of sum-norm rigidity: if
`∑ i ∈ s, RCLike.re (z i) = ∑ i ∈ s, ‖z i‖`, then `RCLike.im (z i) = 0` and `0 ≤ RCLike.re (z i)`
for all `i ∈ s`. -/
theorem im_eq_zero_and_re_nonneg_of_sum_re_eq_sum_norm {ι : Type*} {s : Finset ι} {z : ι → 𝕜}
    (h : ∑ i ∈ s, RCLike.re (z i) = ∑ i ∈ s, ‖z i‖) {i : ι} (hi : i ∈ s) :
    RCLike.im (z i) = 0 ∧ 0 ≤ RCLike.re (z i) := by
  have hz := eq_ofReal_norm_of_sum_re_eq_sum_norm h i hi
  refine ⟨?_, ?_⟩
  · rw [hz, RCLike.ofReal_im]
  · rw [hz, RCLike.ofReal_re]
    exact norm_nonneg _

end ScalarNormRigidity

end RCLike

/-! ### Similarity Invariance and Self-Adjoint Gelfand Spectral Radius -/

namespace ContinuousLinearMap

section NormedSpaceGelfand

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Similarity invariance of `gelfandRadius`.** Conjugating `T : E →L[𝕜] E` by a continuous
linear equivalence `e : E ≃L[𝕜] F` preserves `gelfandRadius`. -/
theorem gelfandRadius_conj_continuousLinearEquiv (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    gelfandRadius ((e : E →L[𝕜] F).comp (T.comp (e.symm : F →L[𝕜] E))) = gelfandRadius T := by
  rw [gelfandRadius_comp_comm (e : E →L[𝕜] F) (T.comp (e.symm : F →L[𝕜] E))]
  have hid : (T.comp (e.symm : F →L[𝕜] E)).comp (e : E →L[𝕜] F) = T := by
    ext x
    simp
  rw [hid]

/-- **Isometric conjugation invariance of `gelfandRadius`.** Conjugating `T : E →L[𝕜] E` by a
linear isometric equivalence `e : E ≃ₗᵢ[𝕜] F` preserves `gelfandRadius`. -/
theorem gelfandRadius_conj_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    gelfandRadius
        (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)) =
      gelfandRadius T :=
  gelfandRadius_conj_continuousLinearEquiv e.toContinuousLinearEquiv T

end NormedSpaceGelfand

end ContinuousLinearMap

section SelfAdjointGelfand

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma norm_pow_two_pow_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) (m : ℕ) : ‖T ^ (2 ^ m)‖ = ‖T‖ ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow_sa : IsSelfAdjoint (T ^ (2 ^ m)) := hT.pow (2 ^ m)
    have hsq : ‖(T ^ (2 ^ m)) ^ 2‖ = ‖T ^ (2 ^ m)‖ ^ 2 := by
      rw [pow_two]
      nth_rw 1 [← hpow_sa.star_eq]
      rw [CStarRing.norm_star_mul_self (x := T ^ (2 ^ m)), pow_two]
    rw [pow_succ, pow_mul, hsq, ih, ← pow_mul]

/-- **Gelfand spectral radius of a self-adjoint operator.** On a complete inner product space over
`𝕜` (`[RCLike 𝕜]`), every self-adjoint continuous linear operator satisfies
`gelfandRadius T = ‖T‖`. -/
theorem IsSelfAdjoint.gelfandRadius_eq_norm [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) : gelfandRadius T = ‖T‖ := by
  have htend := (tendsto_gelfandRadius T).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hconst : (fun m : ℕ ↦ ‖T ^ (2 ^ m)‖ ^ ((2 ^ m : ℕ) : ℝ)⁻¹) = fun _ ↦ ‖T‖ := by
    ext m
    rw [norm_pow_two_pow_of_isSelfAdjoint hT m, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg T)]
    have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_inv_cancel₀ hne, Real.rpow_one]
  rw [Function.comp_def, hconst] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

end SelfAdjointGelfand

/-! ### Strict Power-Mean Rigidity -/

namespace Real

section PowerMeanRigidity

/-- **Strict Bernoulli inequality (`p < 0` or `1 < p`).** For `0 < a` with `a ≠ 1` and
`p < 0 ∨ 1 < p`, `p * (a - 1) < a ^ p - 1`. -/
theorem rpow_sub_one_gt_mul_sub_one {a p : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hp : p < 0 ∨ 1 < p) :
    p * (a - 1) < a ^ p - 1 := by
  rcases hp with hpneg | hp1
  · have hlog : Real.log a < a - 1 := Real.log_lt_sub_one_of_pos ha ha1
    have h1 : p * (a - 1) < p * Real.log a := mul_lt_mul_of_neg_left hlog hpneg
    have h2 : p * Real.log a ≤ Real.exp (p * Real.log a) - 1 := by
      linarith [Real.add_one_le_exp (p * Real.log a)]
    have hexp : Real.exp (p * Real.log a) = a ^ p := by
      rw [Real.rpow_def_of_pos ha, mul_comm]
    linarith
  · have hs : -1 ≤ a - 1 := by linarith
    have hs' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    have h := _root_.one_add_mul_self_lt_rpow_one_add hs hs' hp1
    have hadd : 1 + (a - 1) = a := by ring
    rw [hadd] at h
    linarith

/-- **Strict Bernoulli inequality (`0 < p < 1`).** For `0 < a` with `a ≠ 1` and `0 < p < 1`,
`a ^ p - 1 < p * (a - 1)`. -/
theorem rpow_sub_one_lt_mul_sub_one {a p : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hp0 : 0 < p)
    (hp1 : p < 1) : a ^ p - 1 < p * (a - 1) := by
  have hs : -1 ≤ a - 1 := by linarith
  have hs' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have h := _root_.rpow_one_add_lt_one_add_mul_self hs hs' hp0 hp1
  have hadd : 1 + (a - 1) = a := by ring
  rw [hadd] at h
  linarith

/-- Strict convexity of `x ↦ x ^ p` on `(0, ∞)` when `p < 0`. -/
theorem strictConvexOn_rpow_Ioi_of_neg {p : ℝ} (hp : p < 0) :
    StrictConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x ^ p) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have huxy : 0 < u * x + v * y := add_pos (mul_pos hu hx) (mul_pos hv hy)
  have hlog : u * Real.log x + v * Real.log y < Real.log (u * x + v * y) := by
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.2 hx hy hxy hu hv huv
  have hp_log : p * Real.log (u * x + v * y) < u * (p * Real.log x) + v * (p * Real.log y) := by
    have := mul_lt_mul_of_neg_left hlog hp
    linarith
  have hexp_lt :
      Real.exp (p * Real.log (u * x + v * y)) <
        Real.exp (u * (p * Real.log x) + v * (p * Real.log y)) :=
    Real.exp_lt_exp.mpr hp_log
  have hexp_le :
      Real.exp (u * (p * Real.log x) + v * (p * Real.log y)) ≤
        u * Real.exp (p * Real.log x) + v * Real.exp (p * Real.log y) := by
    simpa [smul_eq_mul] using strictConvexOn_exp.convexOn.2 trivial trivial hu.le hv.le huv
  simpa only [smul_eq_mul, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy,
    Real.rpow_def_of_pos huxy, mul_comm p] using hexp_lt.trans_le hexp_le

private lemma normalizedWeights_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) : ∀ i ∈ s, 0 < w i / ∑ j ∈ s, w j :=
  fun i hi ↦ div_pos (hw i hi) (Finset.sum_pos hw hs)

private lemma sum_normalizedWeights {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) : ∑ i ∈ s, w i / ∑ j ∈ s, w j = 1 := by
  rw [← Finset.sum_div, div_self (Finset.sum_pos hw hs).ne']

/-- **Weighted power-mean inequality (`1 < p`).** -/
theorem rpow_weighted_mean_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w a : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 < p) :
    ((∑ i ∈ s, w i * a i) / ∑ i ∈ s, w i) ^ p ≤
      (∑ i ∈ s, w i * a i ^ p) / ∑ i ∈ s, w i := by
  simpa only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] using
    (strictConvexOn_rpow hp).convexOn.map_sum_le
      (fun i hi ↦ (normalizedWeights_pos hs hw i hi).le) (sum_normalizedWeights hs hw) ha

/-- **Equality case of the weighted power-mean inequality (`1 < p`).** -/
theorem rpow_weighted_mean_eq_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w a : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 < p) :
    ((∑ i ∈ s, w i * a i) / ∑ i ∈ s, w i) ^ p =
        (∑ i ∈ s, w i * a i ^ p) / ∑ i ∈ s, w i ↔
      ∀ i ∈ s, ∀ j ∈ s, a i = a j := by
  simpa only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] using
    (strictConvexOn_rpow hp).map_sum_eq_iff_of_pos
      (normalizedWeights_pos hs hw) (sum_normalizedWeights hs hw) ha

/-- **Weighted concave power-mean inequality (`0 < p < 1`).** -/
theorem weighted_mean_rpow_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w a : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ i ∈ s, w i * a i ^ p) / ∑ i ∈ s, w i ≤
      ((∑ i ∈ s, w i * a i) / ∑ i ∈ s, w i) ^ p := by
  simpa only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] using
    (Real.strictConcaveOn_rpow hp0 hp1).concaveOn.le_map_sum
      (fun i hi ↦ (normalizedWeights_pos hs hw i hi).le) (sum_normalizedWeights hs hw) ha

/-- **Equality case of the weighted concave power-mean inequality (`0 < p < 1`).** -/
theorem weighted_mean_rpow_eq_iff_of_lt_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w a : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ i ∈ s, w i * a i ^ p) / ∑ i ∈ s, w i =
        ((∑ i ∈ s, w i * a i) / ∑ i ∈ s, w i) ^ p ↔
      ∀ i ∈ s, ∀ j ∈ s, a i = a j := by
  rw [eq_comm]
  simpa only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] using
    (Real.strictConcaveOn_rpow hp0 hp1).map_sum_eq_iff_of_pos
      (normalizedWeights_pos hs hw) (sum_normalizedWeights hs hw) ha

/-- **Weighted negative power-mean inequality (`p < 0`).** -/
theorem rpow_weighted_mean_le_of_neg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w a : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (ha : ∀ i ∈ s, 0 < a i) {p : ℝ} (hp : p < 0) :
    ((∑ i ∈ s, w i * a i) / ∑ i ∈ s, w i) ^ p ≤
      (∑ i ∈ s, w i * a i ^ p) / ∑ i ∈ s, w i := by
  simpa only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] using
    (strictConvexOn_rpow_Ioi_of_neg hp).convexOn.map_sum_le
      (fun i hi ↦ (normalizedWeights_pos hs hw i hi).le) (sum_normalizedWeights hs hw) ha

/-- **Equality case of the weighted negative power-mean inequality (`p < 0`).** -/
theorem rpow_weighted_mean_eq_iff_of_neg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w a : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (ha : ∀ i ∈ s, 0 < a i) {p : ℝ} (hp : p < 0) :
    ((∑ i ∈ s, w i * a i) / ∑ i ∈ s, w i) ^ p =
        (∑ i ∈ s, w i * a i ^ p) / ∑ i ∈ s, w i ↔
      ∀ i ∈ s, ∀ j ∈ s, a i = a j := by
  simpa only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] using
    (strictConvexOn_rpow_Ioi_of_neg hp).map_sum_eq_iff_of_pos
      (normalizedWeights_pos hs hw) (sum_normalizedWeights hs hw) ha

/-- **Uniform power-mean inequality (`1 < p`).** -/
theorem rpow_arithMean_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 < p) :
    ((∑ i ∈ s, a i) / s.card) ^ p ≤ (∑ i ∈ s, a i ^ p) / s.card := by
  simpa using rpow_weighted_mean_le hs (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos) ha hp

/-- **Equality case of the uniform power-mean inequality (`1 < p`).** -/
theorem rpow_arithMean_eq_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 < p) :
    ((∑ i ∈ s, a i) / s.card) ^ p = (∑ i ∈ s, a i ^ p) / s.card ↔
      ∀ i ∈ s, ∀ j ∈ s, a i = a j := by
  simpa using rpow_weighted_mean_eq_iff hs (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos) ha hp

/-- Normalized `1 / p`-root form of the uniform power-mean inequality (`1 < p`):
`(∑ i ∈ s, a i) / s.card ≤ ((∑ i ∈ s, a i ^ p) / s.card) ^ (1 / p)`. -/
theorem arithMean_le_rpow_mean {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 < p) :
    (∑ i ∈ s, a i) / s.card ≤ ((∑ i ∈ s, a i ^ p) / s.card) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm0 : 0 ≤ (∑ i ∈ s, a i) / s.card :=
    div_nonneg (Finset.sum_nonneg ha) (Nat.cast_nonneg _)
  have hpow := rpow_arithMean_le hs ha hp
  calc (∑ i ∈ s, a i) / s.card
      = (((∑ i ∈ s, a i) / s.card) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hm0, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ ((∑ i ∈ s, a i ^ p) / s.card) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hm0 p) hpow (by positivity)

/-- Equality characterization for `arithMean_le_rpow_mean` (`1 < p`). -/
theorem arithMean_eq_rpow_mean_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 < p) :
    ((∑ i ∈ s, a i ^ p) / s.card) ^ (1 / p) = (∑ i ∈ s, a i) / s.card ↔
      ∀ i ∈ s, ∀ j ∈ s, a i = a j := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm0 : 0 ≤ (∑ i ∈ s, a i) / s.card :=
    div_nonneg (Finset.sum_nonneg ha) (Nat.cast_nonneg _)
  have hr0 : 0 ≤ (∑ i ∈ s, a i ^ p) / s.card :=
    div_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) p) (Nat.cast_nonneg _)
  rw [← rpow_arithMean_eq_iff hs ha hp]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc ((∑ i ∈ s, a i) / s.card) ^ p
        = ((((∑ i ∈ s, a i ^ p) / s.card) ^ (1 / p)) ^ p) := by rw [h]
      _ = (∑ i ∈ s, a i ^ p) / s.card := by
          rw [← Real.rpow_mul hr0, one_div_mul_cancel hp0.ne', Real.rpow_one]
  · rw [← h, ← Real.rpow_mul hm0, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- **Fixed-sum power-mean rigidity.** If `a : ι → ℝ` is nonnegative on nonempty `s` with
`∑ i ∈ s, a i = t` and `∑ i ∈ s, a i ^ p = s.card * (t / s.card) ^ p` for some `1 < p`, then
`a i = t / s.card` for every `i ∈ s`. -/
theorem eq_div_card_of_sum_eq_of_sum_rpow_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {t p : ℝ} (hp : 1 < p)
    (hsum : ∑ i ∈ s, a i = t)
    (hrpow : ∑ i ∈ s, a i ^ p = s.card * (t / s.card) ^ p) :
    ∀ i ∈ s, a i = t / s.card := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have heq_mean : ((∑ i ∈ s, a i) / s.card) ^ p = (∑ i ∈ s, a i ^ p) / s.card := by
    rw [hsum, hrpow, mul_div_cancel_left₀ _ hcard]
  have hall := (rpow_arithMean_eq_iff hs ha hp).mp heq_mean
  intro i hi
  have hconst : ∑ j ∈ s, a j = s.card * a i := by
    calc ∑ j ∈ s, a j = ∑ _j ∈ s, a i := Finset.sum_congr rfl fun j hj ↦ hall j hj i hi
      _ = s.card * a i := by simp
  rw [hsum] at hconst
  exact eq_div_iff hcard |>.mpr (mul_comm (a i) (s.card : ℝ) ▸ hconst.symm)

end PowerMeanRigidity

end Real
