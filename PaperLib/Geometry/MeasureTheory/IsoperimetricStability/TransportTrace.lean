/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Convolution
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Monotone.Extension
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.MongeAmpere.Decomposition
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Brenier Optimal-Transport Trace-Variation and Alexandrov Hessian Bounds

This module establishes the spectral trace-variation inequality for positive-definite
unit-determinant operators, smooth convex-mollification positivity and Hessian comparison lemmas,
and the `L¹` Alexandrov Hessian deficit bound for Brenier optimal transport maps on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `PaperLib.Geometry.MeasureTheory.sum_abs_sub_one_le_sqrt_of_prod_eq_one`: arithmetic-geometric
  mean deficit bound on `∑ i, |λ i - 1|` for positive real tuples of unit product.
* `PaperLib.Geometry.MeasureTheory.opNorm_le_trace_of_isPositive`: operator-norm bound by trace
  for symmetric positive operators.
* `PaperLib.Geometry.MeasureTheory.opNorm_sub_id_le_sqrt_of_isPositive_det_eq_one`: operator-norm
  and trace deviation bounds for symmetric positive unit-determinant operators on
  `EuclideanSpace ℝ (Fin n)`.
* `PaperLib.Geometry.MeasureTheory.mollify_gradient_eq_and_pos`: smoothness, unit-ball bound, and
  positivity of the derivative of a mollified `1`-Lipschitz convex gradient.
* `PaperLib.Geometry.MeasureTheory.mollify_fderiv_sub_conv_hessian_isPositive`: positivity
  comparison between the derivative of the mollified Brenier map and the mollified Alexandrov
  Hessian.
* `PaperLib.Geometry.MeasureTheory.exists_brenier_alexandrov_hessian_bound`: `L¹` Alexandrov
  Hessian deficit bound on a bounded open set of unit-ball volume and finite perimeter.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Convolution Gradient RealInnerProductSpace

namespace PaperLib.Geometry.MeasureTheory

/-! ### 1. Positive-definite unit-determinant operator trace-norm inequality -/

section SpectralDeficit

/-- Sharp second-order upper bound for the natural logarithm on `(0, ∞)`:
`log t ≤ (t - 1) - (t - 1) ^ 2 / (2 * max 1 t)`. -/
private lemma log_le_sub_one_sub_sq_div_two_max {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ (t - 1) - (t - 1) ^ 2 / (2 * max 1 t) := by
  rcases le_total t 1 with ht1 | h1t
  · rw [max_eq_left ht1, mul_one]; rcases eq_or_lt_of_le ht1 with rfl | _; · simp
    let g : ℝ → ℝ := fun s ↦ (s - 1) - (s - 1) ^ 2 / 2 - Real.log s
    have hderiv : ∀ s ∈ Ioo 0 1, HasDerivAt g (-(s - 1) ^ 2 / s) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have h2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2 / 2) (s - 1) s := by
        convert (h1.pow 2).div_const 2 using 1; ring
      convert (h1.sub h2).sub (Real.hasDerivAt_log hs.1.ne') using 1; field_simp [hs.1.ne']; ring
    have hanti : AntitoneOn g (Icc t 1) := antitoneOn_of_deriv_nonpos (convex_Icc t 1)
      (((continuousOn_id.sub continuousOn_const).sub
        (((continuousOn_id.sub continuousOn_const).pow 2).div_const 2)).sub
        (Real.continuousOn_log.mono fun x hx ↦ (ht.trans_le hx.1).ne'))
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hderiv x ⟨ht.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hderiv x ⟨ht.trans hx.1, hx.2⟩).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (ht.trans hx.1).le)
    have hle := hanti (left_mem_Icc.2 ht1) (right_mem_Icc.2 ht1) ht1
    dsimp [g] at hle; norm_num at hle; linarith
  · rw [max_eq_right h1t]; rcases eq_or_lt_of_le h1t with rfl | _; · simp
    let g : ℝ → ℝ := fun s ↦ (s - 1) - (s - 1) ^ 2 / (2 * s) - Real.log s
    have hderiv : ∀ s ∈ Ioi (1 : ℝ), HasDerivAt g ((s - 1) ^ 2 / (2 * s ^ 2)) s := fun s hs ↦ by
      have hs0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
      have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have h2s : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      have h2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2 / (2 * x))
          ((2 * (s - 1) * (2 * s) - (s - 1) ^ 2 * 2) / (2 * s) ^ 2) s :=
        ((h1.pow 2).div h2s (mul_ne_zero two_ne_zero hs0)).congr_deriv (by simp)
      convert (h1.sub h2).sub (Real.hasDerivAt_log hs0) using 1; field_simp [hs0]; ring
    have hmono : MonotoneOn g (Icc 1 t) := monotoneOn_of_deriv_nonneg (convex_Icc 1 t)
      (((continuousOn_id.sub continuousOn_const).sub
        (((continuousOn_id.sub continuousOn_const).pow 2).div
          (continuousOn_const.mul continuousOn_id) fun x (hx : x ∈ Icc 1 t) ↦
            mul_ne_zero two_ne_zero (zero_lt_one.trans_le hx.1).ne')).sub
        (Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'))
      (fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hderiv x hx.1).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hderiv x hx.1).deriv]
        have : 0 < x := zero_lt_one.trans hx.1; positivity)
    have hle := hmono (left_mem_Icc.2 h1t) (right_mem_Icc.2 h1t) h1t
    dsimp [g] at hle; norm_num at hle; linarith

/-- **Quadratic deficit bound for positive tuples of unit product.** For `n : ℕ` and
`lam : Fin n → ℝ` with `∀ i, 0 < lam i` and `∏ i, lam i = 1`, setting `S = (∑ i, lam i) - n`,
one has `0 ≤ S`, `(∑ i, |lam i - 1|) ^ 2 ≤ S * (4 * n + 2 * S)`, and
`∑ i, |lam i - 1| ≤ √(S * (4 * n + 2 * S))`. -/
theorem sum_abs_sub_one_le_sqrt_of_prod_eq_one {n : ℕ} {lam : Fin n → ℝ}
    (hpos : ∀ i, 0 < lam i) (hprod : ∏ i, lam i = 1) :
    0 ≤ (∑ i, lam i) - (n : ℝ) ∧
      (∑ i, |lam i - 1|) ^ 2 ≤
        ((∑ i, lam i) - (n : ℝ)) * (4 * (n : ℝ) + 2 * ((∑ i, lam i) - (n : ℝ))) ∧
      ∑ i, |lam i - 1| ≤
        Real.sqrt (((∑ i, lam i) - (n : ℝ)) *
          (4 * (n : ℝ) + 2 * ((∑ i, lam i) - (n : ℝ)))) := by
  set S : ℝ := (∑ i, lam i) - (n : ℝ)
  have hlog_sum : ∑ i, Real.log (lam i) = 0 := by
    rw [← Real.log_prod fun i _ ↦ (hpos i).ne', hprod, Real.log_one]
  have hmax_pos : ∀ i, 0 < max 1 (lam i) := fun i ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsum_sq : ∑ i, (lam i - 1) ^ 2 / max 1 (lam i) ≤ 2 * S := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      show (lam i - 1) ^ 2 / (2 * max 1 (lam i)) ≤ lam i - 1 - Real.log (lam i) by
        linarith [log_le_sub_one_sub_sq_div_two_max (hpos i)]
    have h1 : ∑ i, (lam i - 1 - Real.log (lam i)) = S := by
      simp [S, Finset.sum_sub_distrib, hlog_sum]
    have h2 : ∑ i, (lam i - 1) ^ 2 / (2 * max 1 (lam i)) =
        (∑ i, (lam i - 1) ^ 2 / max 1 (lam i)) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hS_nonneg : 0 ≤ S := by
    have : 0 ≤ ∑ i, (lam i - 1) ^ 2 / max 1 (lam i) :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hmax_pos i).le
    linarith
  have hmax_sum : ∑ i : Fin n, max 1 (lam i) ≤ 2 * (n : ℝ) + S := by
    refine (Finset.sum_le_sum fun i _ ↦ max_le (le_add_of_nonneg_right (hpos i).le)
      (le_add_of_nonneg_left zero_le_one)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    dsimp [S]; ring
  have hcs : (∑ i : Fin n, |lam i - 1|) ^ 2 ≤
      (∑ i : Fin n, (lam i - 1) ^ 2 / max 1 (lam i)) * ∑ i : Fin n, max 1 (lam i) := calc
    (∑ i : Fin n, |lam i - 1|) ^ 2
        = (∑ i : Fin n, (|lam i - 1| / Real.sqrt (max 1 (lam i))) *
            Real.sqrt (max 1 (lam i))) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦
            (div_mul_cancel₀ _ (Real.sqrt_pos.2 (hmax_pos i)).ne').symm
      _ ≤ (∑ i : Fin n, (|lam i - 1| / Real.sqrt (max 1 (lam i))) ^ 2) *
            ∑ i : Fin n, Real.sqrt (max 1 (lam i)) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i : Fin n, (lam i - 1) ^ 2 / max 1 (lam i)) * ∑ i : Fin n, max 1 (lam i) := by
          congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by
            simp [div_pow, sq_abs, Real.sq_sqrt (hmax_pos i).le]
  have hsq : (∑ i : Fin n, |lam i - 1|) ^ 2 ≤ S * (4 * (n : ℝ) + 2 * S) :=
    hcs.trans <| (mul_le_mul hsum_sq hmax_sum
      (Finset.sum_nonneg fun i _ ↦ (hmax_pos i).le) (by positivity)).trans_eq (by ring)
  exact ⟨hS_nonneg, hsq, Real.le_sqrt_of_sq_le hsq⟩

private lemma opNorm_le_of_diagonal {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {μ : Fin n → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hμ : ∀ i, |μ i| ≤ M) (hAv : ∀ v i, b.repr (A v) i = μ i * b.repr v i) :
    ‖A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound A hM fun v ↦ ?_
  have hsq : ‖A v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 := by
    rw [← b.repr.norm_map (A v), ← b.repr.norm_map v, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hAv v i, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hμ i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (A v), norm_nonneg v, sq_nonneg (M * ‖v‖ - ‖A v‖),
    mul_nonneg hM (norm_nonneg v)]

/-- Operator norm of a symmetric positive endomorphism is bounded by its trace. -/
theorem opNorm_le_trace_of_isPositive {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive) :
    ‖A‖ ≤ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hsymm := hpos.isSymmetric; let lam := hsymm.eigenvalues hn
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A = ∑ i, lam i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hsymm.trace_eq_sum_eigenvalues hn
  have hlam0 : ∀ i, 0 ≤ lam i := hpos.nonneg_eigenvalues hn
  exact opNorm_le_of_diagonal (hsymm.eigenvectorBasis hn)
    (htr ▸ Finset.sum_nonneg fun i _ ↦ hlam0 i)
    (fun i ↦ by rw [abs_of_nonneg (hlam0 i), htr]
                exact Finset.single_le_sum (fun j _ ↦ hlam0 j) (Finset.mem_univ i))
    (fun v i ↦ by simpa only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] using
      hsymm.eigenvectorBasis_apply_self_apply hn v i)

/-- **Operator-norm and trace deviation bounds for symmetric positive unit-determinant operators.**
For any symmetric positive operator `H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)`
with `det H = 1`, its trace satisfies `0 ≤ tr H - n`, and both `‖H - id‖` and `|tr H - n|` are at
most `√((tr H - n) * (4 * n + 2 * (tr H - n)))`. -/
theorem opNorm_sub_id_le_sqrt_of_isPositive_det_eq_one {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive)
    (hdet : LinearMap.det (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1) :
    0 ≤ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) H - (n : ℝ) ∧
      ‖H - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤
        Real.sqrt ((LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) H - (n : ℝ)) *
          (4 * (n : ℝ) + 2 * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) H - (n : ℝ)))) ∧
      |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) H - (n : ℝ)| ≤
        Real.sqrt ((LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) H - (n : ℝ)) *
          (4 * (n : ℝ) + 2 * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) H - (n : ℝ)))) := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hsymm := hpos.isSymmetric; let lam := hsymm.eigenvalues hn
  have hprod : ∏ i, lam i = 1 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (hsymm.det_eq_prod_eigenvalues hn).symm.trans hdet
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ lt_of_le_of_ne (hpos.nonneg_eigenvalues hn i) fun h0 ↦
    by linarith [Finset.prod_eq_zero (Finset.mem_univ i) h0.symm]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) H = ∑ i, lam i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hsymm.trace_eq_sum_eigenvalues hn
  obtain ⟨hS, -, hsum_sqrt⟩ := sum_abs_sub_one_le_sqrt_of_prod_eq_one hlam_pos hprod
  rw [← htr] at hS hsum_sqrt
  have htr_abs : |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) H - (n : ℝ)| ≤ _ :=
    (le_of_eq_of_le (by rw [htr, Finset.sum_sub_distrib]; simp)
      (Finset.abs_sum_le_sum_abs _ _)).trans hsum_sqrt
  refine ⟨hS, (opNorm_le_of_diagonal (hsymm.eigenvectorBasis hn)
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    (fun i ↦ Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j - 1)) (Finset.mem_univ i))
    (fun v i ↦ by
      change ((hsymm.eigenvectorBasis hn).repr (H v - v)).ofLp i = _
      rw [map_sub, PiLp.sub_apply]
      have h := hsymm.eigenvectorBasis_apply_self_apply hn v i
      simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] at h
      rw [h]; ring)).trans hsum_sqrt, htr_abs⟩

end SpectralDeficit

/-! ### 2. Smooth convex-mollified Brenier approximation on a bounded open set -/

section BrenierApprox

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma measurable_inner_of_measurable {n : ℕ} {f : Euc n → Euc n} (hf : Measurable f)
    (e : Euc n) : Measurable fun z : Euc n ↦ ⟪f z, e⟫ := by
  rw [show (fun z ↦ ⟪f z, e⟫) = fun z ↦ innerSL ℝ e (f z) from funext fun _ ↦ real_inner_comm _ _]
  exact (innerSL ℝ e).continuous.measurable.comp hf

private lemma integrable_neg_fderiv_inner {n : ℕ} {T : Euc n → Euc n} (hTm : Measurable T)
    (hTn : ∀ z, ‖T z‖ ≤ 1) {ψ : Euc n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_cpt : HasCompactSupport ψ) (e : Euc n) (he : ‖e‖ = 1) :
    Integrable (fun z ↦ (-fderiv ℝ ψ z e) * ⟪T z, e⟫) volume := by
  have h1 : Continuous fun z : Euc n ↦ -fderiv ℝ ψ z e :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hψ_cd.continuous_fderiv (by simp))).neg
  have h1_cpt : HasCompactSupport fun z : Euc n ↦ -fderiv ℝ ψ z e :=
    HasCompactSupport.intro hψ_cpt.isCompact fun z hz ↦ by
      have h0 : ψ =ᶠ[𝓝 z] 0 := Filter.Eventually.mono
        ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hz)
        fun _ hw ↦ image_eq_zero_of_notMem_tsupport hw
      simp [h0.fderiv_eq]
  refine ((h1.integrable_of_hasCompactSupport h1_cpt).bdd_mul
    (measurable_inner_of_measurable hTm e).aestronglyMeasurable (c := 1)
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (T z) e).trans (by rw [he, mul_one]; exact hTn z))).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma locallyIntegrable_of_norm_le_one {n : ℕ} {T : Euc n → Euc n} (hTm : Measurable T)
    (hTn : ∀ z, ‖T z‖ ≤ 1) : LocallyIntegrable T volume := fun x ↦
  ⟨Metric.ball x 1, isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos),
    (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
      hTm.aestronglyMeasurable.restrict (Eventually.of_forall hTn)⟩

private lemma bump_normed_zero_of_notMem {n : ℕ} (ρ : ContDiffBump (0 : Euc n)) {y : Euc n}
    (hy : y ∉ Metric.closedBall (0 : Euc n) ρ.rOut) : ρ.normed volume y = 0 :=
  Function.notMem_support.1 (by
    rw [ρ.support_normed_eq (μ := volume)]; exact fun h ↦ hy (ball_subset_closedBall h))

/-- Along every unit direction `e`, pairing `⟪H z e, e⟫` of an almost-everywhere Alexandrov Hessian
`H` of a globally `1`-Lipschitz convex potential `v` against a nonnegative smooth compactly
supported weight `ψ` is bounded above by `∫ z, (-fderiv ℝ ψ z e) * ⟪T z, e⟫`. -/
private lemma lintegral_mul_inner_alexandrov_le {n : ℕ} {v : Euc n → EReal} {T : Euc n → Euc n}
    (hT_meas : Measurable T) (hT_norm : ∀ z, ‖T z‖ ≤ 1) {S : Set (Euc n)}
    (hS_ae : (univ : Set (Euc n)) =ᵐ[volume] S) {H : Euc n → Euc n →L[ℝ] Euc n}
    (hHm : Measurable H) (hS_prop : ∀ z ∈ S, subdifferential (innerₗ (Euc n)) v z = {T z} ∧
      ∀ α > 0, ∀ᶠ z' in 𝓝 z, ∀ y' ∈ subdifferential (innerₗ (Euc n)) v z',
        ‖y' - T z - H z (z' - z)‖ ≤ α * ‖z' - z‖)
    {ψ : Euc n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) {e : Euc n} (he : ‖e‖ = 1) :
    ∫⁻ z, ENNReal.ofReal (ψ z * ⟪H z e, e⟫) ≤
      ENNReal.ofReal (∫ z, (-fderiv ℝ ψ z e) * ⟪T z, e⟫) ∧
    0 ≤ ∫ z, (-fderiv ℝ ψ z e) * ⟪T z, e⟫ := by
  have hF_meas : Measurable fun z : Euc n ↦ ENNReal.ofReal (ψ z * ⟪H z e, e⟫) :=
    ENNReal.measurable_ofReal.comp (hψ_cd.continuous.measurable.mul (measurable_inner_of_measurable
      ((ContinuousLinearMap.apply ℝ (Euc n) e).continuous.measurable.comp hHm) e))
  rw [lintegral_eq_lintegral_lintegral_line e he hF_meas.aemeasurable]
  have hRHS_int := integrable_neg_fderiv_inner hT_meas hT_norm hψ_cd hψ_cpt e he
  have hslice_ae : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      ∫⁻ t : ℝ, ENNReal.ofReal (ψ ((y : Euc n) + t • e) * ⟪H ((y : Euc n) + t • e) e, e⟫) ≤
        ENNReal.ofReal
          (∫ t : ℝ, (-fderiv ℝ ψ ((y : Euc n) + t • e) e) * ⟪T ((y : Euc n) + t • e), e⟫) ∧
      0 ≤ ∫ t : ℝ, (-fderiv ℝ ψ ((y : Euc n) + t • e) e) * ⟪T ((y : Euc n) + t • e), e⟫ := by
    filter_upwards [ae_lineSection_eq e he hS_ae.symm] with y hy_ae
    set D : Set ℝ := {t : ℝ | (y : Euc n) + t • e ∈ S}
    have hDc_null : volume Dᶜ = 0 := ae_eq_univ.1 hy_ae
    let g_y : ℝ → ℝ := fun t ↦ ⟪T ((y : Euc n) + t • e), e⟫
    have hg_bdd : ∀ t, |g_y t| ≤ 1 := fun t ↦
      (abs_real_inner_le_norm _ _).trans (by rw [he, mul_one]; exact hT_norm _)
    have hg_mono : MonotoneOn g_y D := fun t₁ ht₁ t₂ ht₂ hle ↦ by
      rcases eq_or_lt_of_le hle with rfl | hlt; · exact le_rfl
      have hm := apply_le_apply_of_mem_subdifferential (innerₗ (Euc n))
        ((hS_prop _ ht₁).1 ▸ mem_singleton _) ((hS_prop _ ht₂).1 ▸ mem_singleton _)
      rw [show ((y : Euc n) + t₂ • e) - ((y : Euc n) + t₁ • e) = (t₂ - t₁) • e by
          rw [add_sub_add_left_eq_sub, ← sub_smul], innerₗ_apply_apply, innerₗ_apply_apply,
        real_inner_smul_left, real_inner_smul_left, real_inner_comm _ e, real_inner_comm _ e] at hm
      exact le_of_mul_le_mul_left hm (sub_pos.2 hlt)
    obtain ⟨Φ₀, hΦ₀_mono, hΦ₀_eq⟩ := hg_mono.exists_monotone_extension
      ⟨-1, by rintro _ ⟨t, -, rfl⟩; exact (abs_le.1 (hg_bdd t)).1⟩
      ⟨1, by rintro _ ⟨t, -, rfl⟩; exact (abs_le.1 (hg_bdd t)).2⟩
    let Φ : ℝ → ℝ := fun t ↦ max (-1) (min 1 (Φ₀ t))
    have hΦ_mono : Monotone Φ := fun _ _ hab ↦ max_le_max le_rfl (min_le_min le_rfl (hΦ₀_mono hab))
    have hΦ_bdd : ∀ t, |Φ t| ≤ 1 := fun t ↦
      abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hΦ_eq : EqOn g_y Φ D := fun t ht ↦ by
      have hb := abs_le.1 (hg_bdd t); dsimp [Φ]
      rw [← hΦ₀_eq ht, min_eq_right hb.2, max_eq_right hb.1]
    have hderiv_ae : ∀ᵐ t : ℝ ∂volume, HasDerivAt Φ ⟪H ((y : Euc n) + t • e) e, e⟫ t := by
      filter_upwards [hΦ_mono.ae_differentiableAt, mem_ae_iff.2 hDc_null] with t hdiff htD
      suffices h : deriv Φ t = ⟪H ((y : Euc n) + t • e) e, e⟫ from h ▸ hdiff.hasDerivAt
      have hex : ∀ k : ℕ, ∃ s ∈ D, t < s ∧ s < t + 1 / ((k : ℝ) + 1) := fun k ↦ by
        by_contra! hno
        have hpos : (0 : ℝ≥0∞) < volume (Ioo t (t + 1 / ((k : ℝ) + 1))) := by
          rw [Real.volume_Ioo, add_sub_cancel_left]; exact ENNReal.ofReal_pos.2 (by positivity)
        have hsub : Ioo t (t + 1 / ((k : ℝ) + 1)) ⊆ Dᶜ :=
          fun s hs htD' ↦ not_lt_of_ge (hno s htD' hs.1) hs.2
        exact (hpos.trans_le (measure_mono hsub)).ne' hDc_null
      choose seq hseqD hseq_gt hseq_lt using hex
      have hseq_lim : Tendsto seq atTop (𝓝 t) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          (fun k ↦ (hseq_gt k).le) (fun k ↦ (hseq_lt k).le)
      refine tendsto_nhds_unique (hdiff.hasDerivAt.tendsto_slope.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
          (Eventually.of_forall fun k ↦ (hseq_gt k).ne'))) (Metric.tendsto_atTop.2 fun α hα ↦ ?_)
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_const_nhds.add
        (hseq_lim.smul_const e)).eventually ((hS_prop _ htD).2 (α / 2) (half_pos hα)))
      refine ⟨N, fun k hk ↦ ?_⟩
      have hbd := hN k hk _ ((hS_prop _ (hseqD k)).1 ▸ mem_singleton _)
      have hd_pos : 0 < seq k - t := sub_pos.2 (hseq_gt k)
      rw [show ((y : Euc n) + seq k • e) - ((y : Euc n) + t • e) = (seq k - t) • e by
          rw [add_sub_add_left_eq_sub, ← sub_smul],
        map_smul, norm_smul, he, mul_one, Real.norm_of_nonneg hd_pos.le] at hbd
      have hinner : |g_y (seq k) - g_y t - (seq k - t) * ⟪H ((y : Euc n) + t • e) e, e⟫| ≤
          α / 2 * (seq k - t) := by
        rw [show g_y (seq k) - g_y t - (seq k - t) * ⟪H ((y : Euc n) + t • e) e, e⟫ =
            ⟪T ((y : Euc n) + seq k • e) - T ((y : Euc n) + t • e) -
              (seq k - t) • H ((y : Euc n) + t • e) e, e⟫ by
          dsimp [g_y]; rw [inner_sub_left, inner_sub_left, real_inner_smul_left]]
        exact (abs_real_inner_le_norm _ _).trans (by rw [he, mul_one]; exact hbd)
      have hdiv : |(g_y (seq k) - g_y t) / (seq k - t) - ⟪H ((y : Euc n) + t • e) e, e⟫| =
          |g_y (seq k) - g_y t - (seq k - t) * ⟪H ((y : Euc n) + t • e) e, e⟫| / (seq k - t) := by
        rw [show (g_y (seq k) - g_y t) / (seq k - t) - ⟪H ((y : Euc n) + t • e) e, e⟫ =
            (g_y (seq k) - g_y t - (seq k - t) * ⟪H ((y : Euc n) + t • e) e, e⟫) / (seq k - t) by
          field_simp [hd_pos.ne'], abs_div, abs_of_pos hd_pos]
      rw [Function.comp_apply, slope_def_field, ← hΦ_eq (hseqD k), ← hΦ_eq htD, Real.dist_eq, hdiv]
      exact ((div_le_iff₀ hd_pos).2 hinner).trans_lt (half_lt_self hα)
    let ψ_y : ℝ → ℝ := fun t ↦ ψ ((y : Euc n) + t • e)
    have hψy_cd : ContDiff ℝ ∞ ψ_y :=
      hψ_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hψy_deriv : ∀ t, HasDerivAt ψ_y (fderiv ℝ ψ ((y : Euc n) + t • e) e) t := fun t ↦
      (hψ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const e).const_add (y : Euc n))
    obtain ⟨R₀, hψ_supp⟩ := hψ_cpt.isCompact.isBounded.subset_closedBall (0 : Euc n)
    set M : ℝ := max (|R₀| + ‖(y : Euc n)‖ + 1) 1
    have hψy_zero : ∀ t : ℝ, M < |t| → ψ_y t = 0 := fun t ht ↦
      Function.notMem_support.1 fun hmem ↦ by
        have hcb := mem_closedBall_zero_iff.1 (hψ_supp (subset_tsupport ψ hmem))
        have htri : |t| - ‖(y : Euc n)‖ ≤ ‖(y : Euc n) + t • e‖ := by
          simpa [norm_smul, he, sub_neg_eq_add, add_comm] using
            norm_sub_norm_le (t • e) (-(y : Euc n))
        linarith [le_abs_self R₀, le_max_left (|R₀| + ‖(y : Euc n)‖ + 1) 1]
    have hψy_int : Integrable ψ_y volume := hψy_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -M) (b := M)) fun t ht ↦ hψy_zero t (by
        rw [mem_Icc, not_and_or] at ht
        exact lt_abs.2 (ht.symm.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith))))
    obtain ⟨L_ψ, hL_ψ⟩ := (isCompact_Icc (a := -(M + 2)) (b := M + 2)).exists_bound_of_continuousOn
      ((hψy_cd.continuous_deriv (by simp)).continuousOn)
    have hψy_lip : ∀ t (h : ℝ), |h| ≤ 1 → |ψ_y (t - h) - ψ_y t| ≤ max L_ψ 0 * |h| ∧
        (M + 1 < |t| → ψ_y (t - h) - ψ_y t = 0) := fun t h hh ↦ by
      rcases lt_or_ge (M + 1) |t| with htM | htM
      · have := norm_sub_norm_le t h; simp only [Real.norm_eq_abs] at this
        rw [hψy_zero (t - h) (by linarith), hψy_zero t (by linarith), sub_self, abs_zero]
        exact ⟨by positivity, fun _ ↦ rfl⟩
      · refine ⟨?_, fun hlt ↦ absurd hlt (not_lt.2 htM)⟩
        have hsub : uIcc (t - h) t ⊆ Icc (-(M + 2)) (M + 2) := fun s hs ↦ by
          have habs := abs_le.1 htM; have hh' := abs_le.1 hh
          rcases le_total (t - h) t with hle | hge <;>
            [rw [uIcc_of_le hle] at hs; rw [uIcc_of_ge hge] at hs] <;>
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simpa [Real.norm_eq_abs, sub_sub_cancel] using Convex.norm_image_sub_le_of_norm_deriv_le
          (s := Icc (-(M + 2)) (M + 2)) (fun s _ ↦ hψy_cd.differentiable (by simp) s)
          (fun s hs ↦ (hL_ψ s hs).trans (le_max_left L_ψ 0)) (convex_Icc _ _)
          (hsub right_mem_uIcc) (hsub left_mem_uIcc)
    let hm_step : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let dq : ℕ → ℝ → ℝ := fun k t ↦ ((k : ℝ) + 1) * (Φ (t + hm_step k) - Φ t)
    have hdq_nonneg : ∀ k t, 0 ≤ ψ_y t * dq k t := fun k t ↦ mul_nonneg (hψ0 _)
      (mul_nonneg (by positivity) (sub_nonneg.2 (hΦ_mono (le_add_of_nonneg_right (by positivity)))))
    have hdq_int : ∀ k, Integrable (fun t ↦ ψ_y t * dq k t) volume := fun k ↦
      (hψy_int.const_mul (2 * ((k : ℝ) + 1))).mono'
        (hψy_cd.continuous.measurable.mul (measurable_const.mul
          ((hΦ_mono.measurable.comp (measurable_id.add_const _)).sub
            hΦ_mono.measurable))).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hdq_nonneg k t), mul_comm (2 * _)]
          refine mul_le_mul_of_nonneg_left ?_ (hψ0 _)
          have : |Φ (t + hm_step k) - Φ t| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [hΦ_bdd (t + hm_step k), hΦ_bdd t])
          dsimp [dq]; nlinarith [le_abs_self (Φ (t + hm_step k) - Φ t)])
    have hibp : ∀ k, ∫ t, ψ_y t * dq k t =
        ∫ t, (((k : ℝ) + 1) * (ψ_y (t - hm_step k) - ψ_y t)) * Φ t := fun k ↦ by
      have hA : Integrable (fun t ↦ ψ_y t * ((k : ℝ) + 1) * Φ (t + hm_step k)) volume :=
        ((hψy_int.mul_const _).bdd_mul
          (hΦ_mono.measurable.comp (measurable_id.add_const (hm_step k))).aestronglyMeasurable
          (c := 1) (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd _)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hB : Integrable (fun t ↦ ψ_y t * ((k : ℝ) + 1) * Φ t) volume :=
        ((hψy_int.mul_const _).bdd_mul hΦ_mono.measurable.aestronglyMeasurable (c := 1)
          (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd _)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hA_shift : ∫ t, ψ_y t * ((k : ℝ) + 1) * Φ (t + hm_step k) =
          ∫ t, ψ_y (t - hm_step k) * ((k : ℝ) + 1) * Φ t := by
        simpa [sub_add_cancel] using (integral_sub_right_eq_self (μ := volume)
          (fun t : ℝ ↦ ψ_y t * ((k : ℝ) + 1) * Φ (t + hm_step k)) (hm_step k)).symm
      have hA_shift_int : Integrable (fun t ↦ ψ_y (t - hm_step k) * ((k : ℝ) + 1) * Φ t) volume :=
        by simpa [sub_add_cancel] using hA.comp_sub_right (hm_step k)
      calc ∫ t, ψ_y t * dq k t
          = ∫ t, (ψ_y t * ((k : ℝ) + 1) * Φ (t + hm_step k) - ψ_y t * ((k : ℝ) + 1) * Φ t) :=
            integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp [dq]; ring)
        _ = (∫ t, ψ_y (t - hm_step k) * ((k : ℝ) + 1) * Φ t) -
              ∫ t, ψ_y t * ((k : ℝ) + 1) * Φ t := by rw [integral_sub hA hB, hA_shift]
        _ = ∫ t, (((k : ℝ) + 1) * (ψ_y (t - hm_step k) - ψ_y t)) * Φ t := by
            rw [← integral_sub hA_shift_int hB]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hlim_ibp : Tendsto (fun k ↦ ∫ t, ψ_y t * dq k t) atTop
        (𝓝 (∫ t : ℝ, (-fderiv ℝ ψ ((y : Euc n) + t • e) e) * ⟪T ((y : Euc n) + t • e), e⟫)) := by
      simp_rw [hibp]; let dom : ℝ → ℝ := (Icc (-(M + 1)) (M + 1)).indicator fun _ ↦ max L_ψ 0
      have hconv_pt : ∀ᵐ t : ℝ ∂volume,
          Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) * (ψ_y (t - hm_step k) - ψ_y t)) * Φ t) atTop
            (𝓝 ((-fderiv ℝ ψ ((y : Euc n) + t • e) e) * ⟪T ((y : Euc n) + t • e), e⟫)) := by
        filter_upwards [mem_ae_iff.2 hDc_null] with t htD
        rw [← hΦ_eq htD]; refine Tendsto.mul ?_ tendsto_const_nhds
        have hstep_lim : Tendsto (fun k : ℕ ↦ t - hm_step k) atTop (𝓝[<] t) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
            simpa [hm_step, one_div] using tendsto_const_nhds.sub
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
            (Eventually.of_forall fun k ↦ sub_lt_self t (by dsimp [hm_step]; positivity))
        refine ((hψy_deriv t).tendsto_slope.comp
          (hstep_lim.mono_right (nhdsLT_le_nhdsNE t))).neg.congr fun k ↦ ?_
        dsimp only [Function.comp_apply, hm_step]
        rw [slope_def_field, sub_sub_cancel_left, div_neg, neg_neg, div_inv_eq_mul, mul_comm]
      refine tendsto_integral_of_dominated_convergence dom
        (fun k ↦ ((measurable_const.mul ((hψy_cd.continuous.comp
          (continuous_id.sub continuous_const)).measurable.sub hψy_cd.continuous.measurable)).mul
            hΦ_mono.measurable).aestronglyMeasurable)
        ((by simp : IntegrableOn (fun _ : ℝ ↦ max L_ψ 0) (Icc (-(M + 1)) (M + 1))
          volume).integrable_indicator measurableSet_Icc)
        (fun k ↦ Eventually.of_forall fun t ↦ ?_) hconv_pt
      obtain ⟨hlip1, hlip2⟩ := hψy_lip t (hm_step k) (by
        dsimp [hm_step]; rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by linarith))
      rw [Real.norm_eq_abs, abs_mul]
      by_cases htM : t ∈ Icc (-(M + 1)) (M + 1)
      · simp only [dom, indicator_of_mem htM]
        have h1 : |((k : ℝ) + 1) * (ψ_y (t - hm_step k) - ψ_y t)| ≤ max L_ψ 0 := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          refine (mul_le_mul_of_nonneg_left hlip1 (by positivity)).trans_eq ?_
          dsimp [hm_step]; rw [abs_of_pos (by positivity)]; field_simp
        exact (mul_le_mul h1 (hΦ_bdd t) (abs_nonneg _) (le_max_right L_ψ 0)).trans_eq (mul_one _)
      · simp only [dom, indicator_of_notMem htM]; rw [mem_Icc, not_and_or] at htM
        rw [hlip2 (lt_abs.2 (htM.symm.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith))),
          mul_zero, abs_zero, zero_mul]
    have hI_nonneg :
        0 ≤ ∫ t : ℝ, (-fderiv ℝ ψ ((y : Euc n) + t • e) e) * ⟪T ((y : Euc n) + t • e), e⟫ :=
      ge_of_tendsto hlim_ibp (Eventually.of_forall fun k ↦ integral_nonneg (hdq_nonneg k))
    have hfatou : ∫⁻ t : ℝ, ENNReal.ofReal (ψ_y t * ⟪H ((y : Euc n) + t • e) e, e⟫) ≤
        ENNReal.ofReal
          (∫ t : ℝ, (-fderiv ℝ ψ ((y : Euc n) + t • e) e) * ⟪T ((y : Euc n) + t • e), e⟫) := by
      have hae_lim : ∀ᵐ t : ℝ ∂volume, ENNReal.ofReal (ψ_y t * ⟪H ((y : Euc n) + t • e) e, e⟫) ≤
          liminf (fun k ↦ ENNReal.ofReal (ψ_y t * dq k t)) atTop := by
        filter_upwards [hderiv_ae] with t hdt
        have hstep_lim : Tendsto (fun k : ℕ ↦ t + hm_step k) atTop (𝓝[>] t) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
            simpa [hm_step, one_div] using tendsto_const_nhds.add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
            (Eventually.of_forall fun k ↦ lt_add_of_pos_right t (by dsimp [hm_step]; positivity))
        have hlim : Tendsto (fun k ↦ ENNReal.ofReal (ψ_y t * dq k t)) atTop
            (𝓝 (ENNReal.ofReal (ψ_y t * ⟪H ((y : Euc n) + t • e) e, e⟫))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| Tendsto.mul tendsto_const_nhds <|
            (hdt.tendsto_slope.comp (hstep_lim.mono_right (nhdsGT_le_nhdsNE t))).congr fun k ↦ by
              dsimp only [Function.comp_apply, dq, hm_step]
              rw [slope_def_field, add_sub_cancel_left, div_inv_eq_mul, mul_comm]
        exact hlim.liminf_eq.ge
      calc ∫⁻ t : ℝ, ENNReal.ofReal (ψ_y t * ⟪H ((y : Euc n) + t • e) e, e⟫)
          ≤ ∫⁻ t : ℝ, liminf (fun k ↦ ENNReal.ofReal (ψ_y t * dq k t)) atTop :=
            lintegral_mono_ae hae_lim
        _ ≤ liminf (fun k ↦ ∫⁻ t : ℝ, ENNReal.ofReal (ψ_y t * dq k t)) atTop :=
            lintegral_liminf_le fun k ↦ ENNReal.measurable_ofReal.comp
              (hψy_cd.continuous.measurable.mul (measurable_const.mul
                ((hΦ_mono.measurable.comp (measurable_id.add_const _)).sub hΦ_mono.measurable)))
        _ = ENNReal.ofReal
              (∫ t : ℝ, (-fderiv ℝ ψ ((y : Euc n) + t • e) e) * ⟪T ((y : Euc n) + t • e), e⟫) := by
            rw [show (fun k ↦ ∫⁻ t : ℝ, ENNReal.ofReal (ψ_y t * dq k t)) =
                fun k ↦ ENNReal.ofReal (∫ t : ℝ, ψ_y t * dq k t) from funext fun k ↦
              (ofReal_integral_eq_lintegral_ofReal (hdq_int k)
                (Eventually.of_forall (hdq_nonneg k))).symm]
            exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_ibp).liminf_eq
    exact ⟨hfatou, hI_nonneg⟩
  have hprod_int : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      (-fderiv ℝ ψ (orthogonalLineEquiv e he p) e) * ⟪T (orthogonalLineEquiv e he p), e⟫)
      (volume.prod volume) :=
    (measurePreserving_orthogonalLineEquiv e he).integrable_comp_of_integrable hRHS_int
  have hsec_int : Integrable (fun y : (ℝ ∙ e)ᗮ ↦
      ∫ t : ℝ, (-fderiv ℝ ψ ((y : Euc n) + t • e) e) * ⟪T ((y : Euc n) + t • e), e⟫) volume := by
    simpa only [orthogonalLineEquiv_apply] using hprod_int.integral_prod_left
  have hfub : ∫ z : Euc n, (-fderiv ℝ ψ z e) * ⟪T z, e⟫ =
      ∫ y : (ℝ ∙ e)ᗮ,
        ∫ t : ℝ, (-fderiv ℝ ψ ((y : Euc n) + t • e) e) * ⟪T ((y : Euc n) + t • e), e⟫ := by
    rw [← (measurePreserving_orthogonalLineEquiv e he).integral_comp
      (orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding, integral_prod _ hprod_int]
    simp only [orthogonalLineEquiv_apply]
  rw [hfub]; refine ⟨?_, integral_nonneg_of_ae (hslice_ae.mono fun y hy ↦ hy.2)⟩
  rw [ofReal_integral_eq_lintegral_ofReal hsec_int (hslice_ae.mono fun y hy ↦ hy.2)]
  exact lintegral_mono_ae (hslice_ae.mono fun y hy ↦ hy.1)

/-- Elementary integral Cauchy–Schwarz inequality `∫_F √(a * b) ≤ √((∫_F a) * (∫_F b))` for
nonnegative integrable functions `a, b` on `F`, proved directly via AM–GM. -/
private lemma setIntegral_sqrt_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {a b : α → ℝ} (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha : IntegrableOn a s μ) (hb : IntegrableOn b s μ) :
    IntegrableOn (fun x ↦ Real.sqrt (a x * b x)) s μ ∧
      ∫ x in s, Real.sqrt (a x * b x) ∂μ ≤
        Real.sqrt ((∫ x in s, a x ∂μ) * ∫ x in s, b x ∂μ) := by
  have h_amgm : ∀ {c : ℝ}, 0 < c → ∀ x, Real.sqrt (a x * b x) ≤ (c * a x + c⁻¹ * b x) / 2 :=
      fun {c} hc x ↦ by
    have hsq := sq_nonneg (Real.sqrt c * Real.sqrt (a x) - Real.sqrt c⁻¹ * Real.sqrt (b x))
    have hprod : Real.sqrt c * Real.sqrt (a x) * (Real.sqrt c⁻¹ * Real.sqrt (b x)) =
        Real.sqrt (a x * b x) := by
      rw [Real.sqrt_inv, Real.sqrt_mul (ha0 x)]; field_simp [(Real.sqrt_pos.2 hc).ne']
    nlinarith [Real.sq_sqrt hc.le, Real.sq_sqrt (inv_nonneg.2 hc.le),
      Real.sq_sqrt (ha0 x), Real.sq_sqrt (hb0 x)]
  have hint : IntegrableOn (fun x ↦ Real.sqrt (a x * b x)) s μ :=
    ((ha.add hb).div_const 2).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; simpa using h_amgm one_pos x)
  refine ⟨hint, ?_⟩; set A := ∫ x in s, a x ∂μ; set B := ∫ x in s, b x ∂μ
  rcases eq_or_lt_of_le (integral_nonneg ha0 : 0 ≤ A) with hA_eq | hA_pos
  · rw [integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg ha0 ha).1 hA_eq.symm).mono
      fun _ hx ↦ by simp [hx]), show A = 0 from hA_eq.symm, zero_mul, Real.sqrt_zero]
  rcases eq_or_lt_of_le (integral_nonneg hb0 : 0 ≤ B) with hB_eq | hB_pos
  · rw [integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg hb0 hb).1 hB_eq.symm).mono
      fun _ hx ↦ by simp [hx]), show B = 0 from hB_eq.symm, mul_zero, Real.sqrt_zero]
  set c := Real.sqrt (B / A)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (div_pos hB_pos hA_pos)
  have hc_sq : c ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB_pos.le hA_pos.le)
  calc ∫ x in s, Real.sqrt (a x * b x) ∂μ
      ≤ ∫ x in s, (c * a x + c⁻¹ * b x) / 2 ∂μ :=
        integral_mono hint (((ha.const_mul c).add (hb.const_mul c⁻¹)).div_const 2) (h_amgm hc_pos)
    _ = (c * A + c⁻¹ * B) / 2 := by
        rw [integral_div, integral_add (ha.const_mul c) (hb.const_mul c⁻¹),
          integral_const_mul, integral_const_mul]
    _ = Real.sqrt (A * B) := by
        have hBA : Real.sqrt (A * B) = c * A := by
          rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hc_sq]
          field_simp [hA_pos.ne']
        have hAB : c⁻¹ * B = c * A := mul_left_cancel₀ hc_pos.ne' <| by
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, ← mul_assoc, ← sq, hc_sq,
            div_mul_cancel₀ _ hA_pos.ne']
        linarith

private lemma exists_brenier_potential_unit_ball {n : ℕ} (hn : 1 ≤ n)
    {F : Set (Euc n)} (hF_meas : MeasurableSet F) (hF_bdd : Bornology.IsBounded F)
    (hF_vol : volume F = volume (Metric.ball (0 : Euc n) 1)) :
    ∃ v : Euc n → EReal,
      Convex ℝ {p : Euc n × ℝ | v p.1 ≤ p.2} ∧ (∀ x, v x ≠ ⊥) ∧ (∀ x, v x ≠ ⊤) ∧
      (∀ x y : Euc n, (v x).toReal - (v y).toReal ≤ ‖x - y‖) ∧
      (∀ x, subdifferential (innerₗ (Euc n)) v x ⊆ Metric.closedBall 0 1) ∧
      mongeAmpereMeasure volume v = volume.restrict F := by
  classical
  have hE_nontriv : Nontrivial (Euc n) :=
    Module.finrank_pos_iff.1 (by rw [finrank_euclideanSpace_fin]; exact hn)
  set ω_enn : ℝ≥0∞ := volume (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ω_enn := Metric.measure_ball_pos volume 0 zero_lt_one
  have hω_top : ω_enn < ⊤ := measure_ball_lt_top
  set μ : Measure (Euc n) := ω_enn⁻¹ • volume.restrict F
  set ν : Measure (Euc n) := ω_enn⁻¹ • volume.restrict (Metric.ball (0 : Euc n) 1)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by simp [μ, hF_vol, ω_enn, ENNReal.inv_mul_cancel hω_pos.ne' hω_top.ne]⟩
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, ω_enn, ENNReal.inv_mul_cancel hω_pos.ne' hω_top.ne]⟩
  have hμ_ac : μ ≪ volume :=
    Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous _
  obtain ⟨R, hR⟩ := hF_bdd.subset_ball (0 : Euc n)
  have hμ_supp : ∀ᵐ x ∂μ, x ∈ F := by
    rw [ae_iff, smul_apply, Measure.restrict_apply₀' hF_meas.nullMeasurableSet]
    simp [show {a | a ∉ F} ∩ F = ∅ by ext; simp]
  have hν_supp : ∀ᵐ x ∂ν, x ∈ Metric.ball (0 : Euc n) 1 := by
    rw [ae_iff, smul_apply, Measure.restrict_apply' measurableSet_ball]
    simp [show {a | 1 ≤ ‖a‖} ∩ Metric.ball (0 : Euc n) 1 = ∅ by ext; simp]
  have hfin :
      transportCost (fun z : Euc n × Euc n ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ⊤ := by
    have hμ2 : MemLp id 2 μ := MemLp.of_bound aestronglyMeasurable_id (max R 0)
      (hμ_supp.mono fun x hx ↦ (mem_ball_zero_iff.1 (hR hx)).le.trans (le_max_left R 0))
    have hν2 : MemLp id 2 ν := MemLp.of_bound aestronglyMeasurable_id 1
      (hν_supp.mono fun x hx ↦ (mem_ball_zero_iff.1 hx).le)
    have hπ : IsCoupling (μ.prod ν) μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
    refine ne_top_of_le_ne_top ?_ (transportCost_le_lintegral hπ _)
    rw [hπ.lintegral_norm_sub_sq_div_two hμ2 hν2]; exact ENNReal.ofReal_ne_top
  obtain ⟨u, hconv_u, -, hubot, hdiff_u, hT_u, -⟩ :=
    exists_isKantorovichOptimalTransportMap_gradient hμ_ac hfin
  set T_u := ∇ fun x ↦ (u x).toReal
  set φ : Euc n → EReal := fun y ↦
    if y ∈ Metric.closedBall (0 : Euc n) 1 then fenchelConjugate (innerₗ (Euc n)) u y else ⊤
  set v : Euc n → EReal := fenchelConjugate (innerₗ (Euc n)) φ
  have hK_sub : ∀ x, subdifferential (innerₗ (Euc n)) v x ⊆ Metric.closedBall 0 1 :=
    subdifferential_fenchelConjugate_subset_of_eq_top (convex_closedBall 0 1)
      isClosed_closedBall fun y hy ↦ by dsimp only [φ]; exact ite_eq_right hy
  have hkeep : ∀ x, subdifferential (innerₗ (Euc n)) u x ∩ Metric.closedBall 0 1 ⊆
      subdifferential (innerₗ (Euc n)) v x := fun x y hy ↦ by
    have hφ_ge : fenchelConjugate (innerₗ (Euc n)) u ≤ φ := fun z ↦ by
      dsimp only [φ]; split_ifs <;> simp
    have hle : φ y ≤ fenchelConjugate (innerₗ (Euc n)) u y := by
      dsimp only [φ]; rw [ite_eq_left hy.2]
    simpa only [flip_innerₗ] using
      mem_subdifferential_fenchelConjugate_flip_of_le (innerₗ (Euc n)) hφ_ge hle hy.1
  have hTu_ball : ∀ᵐ x ∂μ, T_u x ∈ Metric.closedBall (0 : Euc n) 1 := by
    refine ae_of_ae_map hT_u.toHasLaw.aemeasurable ?_
    rw [hT_u.toHasLaw.map_eq]; exact hν_supp.mono fun _ hy ↦ ball_subset_closedBall hy
  have hsub_u_v : ∀ᵐ x ∂μ, T_u x ∈ subdifferential (innerₗ (Euc n)) v x := by
    filter_upwards [hdiff_u, hTu_ball] with x hx hxK
    exact hkeep x ⟨gradient_toReal_mem_subdifferential hconv_u hubot hx.1.self_of_nhds hx.2, hxK⟩
  obtain ⟨x₀, hx₀⟩ := hsub_u_v.exists
  have hvbot : ∀ x, v x ≠ ⊥ := apply_ne_bot_of_mem_subdifferential (innerₗ (Euc n)) hx₀
  have hv_x₀_top : v x₀ ≠ ⊤ := ne_top_of_mem_subdifferential (innerₗ (Euc n)) hx₀
  have hφ_bot : ∀ y, φ y ≠ ⊥ := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : Euc n) 1
    · obtain ⟨xu, hxu⟩ := hdiff_u.exists; simp only [φ, ite_eq_left hy]
      exact fenchelConjugate_ne_bot (innerₗ (Euc n)) hxu.1.self_of_nhds y
    · dsimp only [φ]; rw [ite_eq_right hy]; simp
  have hv_lip_ereal : ∀ x y : Euc n, v x ≤ v y + ((‖x - y‖ : ℝ) : EReal) := fun x y ↦
    fenchelConjugate_le (innerₗ (Euc n)) fun z ↦ by
      rw [innerₗ_apply_apply]
      by_cases hz : z ∈ Metric.closedBall (0 : Euc n) 1
      · have h1 : ⟪z, x - y⟫ ≤ ‖x - y‖ := (real_inner_le_norm z (x - y)).trans <| by
          simpa using mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hz) (norm_nonneg _)
        rw [inner_sub_right] at h1
        have hy_le : ((⟪z, y⟫ : ℝ) : EReal) - φ z ≤ v y := by
          simpa [innerₗ_apply_apply] using sub_le_fenchelConjugate (innerₗ (Euc n)) φ z y
        rcases eq_or_ne (φ z) ⊤ with hφt | hφt
        · simp [hφt]
        · obtain ⟨r, hr⟩ : ∃ r : ℝ, φ z = r :=
            ⟨(φ z).toReal, (EReal.coe_toReal hφt (hφ_bot z)).symm⟩
          rw [hr, ← EReal.coe_sub] at hy_le ⊢
          calc ((⟪z, x⟫ - r : ℝ) : EReal)
              ≤ ((⟪z, y⟫ - r + ‖x - y‖ : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
            _ = ((⟪z, y⟫ - r : ℝ) : EReal) + ((‖x - y‖ : ℝ) : EReal) := EReal.coe_add _ _
            _ ≤ v y + ((‖x - y‖ : ℝ) : EReal) := add_le_add_left hy_le _
      · dsimp only [φ]; rw [ite_eq_right hz]; exact le_of_eq_of_le (by simp) bot_le
  have hvtop : ∀ x, v x ≠ ⊤ := fun x ↦
    (lt_of_le_of_lt (hv_lip_ereal x x₀) (EReal.add_lt_top hv_x₀_top (EReal.coe_ne_top _))).ne
  have hconv : Convex ℝ {p : Euc n × ℝ | v p.1 ≤ p.2} :=
    convex_epigraph_fenchelConjugate (innerₗ (Euc n)) φ
  have hgrad : (∇ fun x' ↦ (v x').toReal) =ᵐ[μ] T_u := by
    filter_upwards [hμ_ac.ae_le (ae_eventually_ne_top_and_differentiableAt_toReal hconv hvbot),
      hsub_u_v] with x hx hxs
    exact gradient_toReal_eq_of_mem_subdifferential hxs
      (Eventually.of_forall fun _ ↦ hvtop _) (hx (hvtop x)).2
  have hsub' : ∀ᵐ x ∂μ, (∇ fun x' ↦ (v x').toReal) x ∈ subdifferential (innerₗ (Euc n)) v x := by
    filter_upwards [hsub_u_v, hgrad] with x hx hx'; rwa [hx']
  let g : Euc n → ℝ≥0∞ := (Metric.closedBall (0 : Euc n) 1).indicator fun _ ↦ ω_enn⁻¹
  have hνg : ν = volume.withDensity g := by
    have hcongr : volume.restrict (Metric.closedBall (0 : Euc n) 1) =
        volume.restrict (Metric.ball (0 : Euc n) 1) :=
      Measure.restrict_congr_set (ae_eq_set.2 ⟨by
        rw [Metric.closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume 0 1,
        by rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]⟩)
    ext s hs
    rw [smul_apply, withDensity_apply _ hs, setLIntegral_indicator measurableSet_closedBall,
      setLIntegral_const, smul_eq_mul, ← hcongr, Measure.restrict_apply' measurableSet_closedBall,
      Set.inter_comm, mul_comm]
  have hMA_w : mongeAmpereMeasure volume v =
      μ.withDensity fun x ↦ (g ((∇ fun x' ↦ (v x').toReal) x))⁻¹ :=
    mongeAmpereMeasure_eq_withDensity_inv_of_convex hconv hvbot
      (measurable_const.indicator measurableSet_closedBall) (Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ Metric.closedBall (0 : Euc n) 1 <;> simp [hy, hω_pos.ne'])
      (hνg ▸ hT_u.toHasLaw.congr hgrad) (Eventually.of_forall fun x ↦ by simp [hvtop]) hsub'
      (convex_closedBall 0 1) (fun y hy ↦ by
        obtain ⟨x, -, hxy⟩ := (mem_subgradientImage_iff _).1 hy
        exact subset_closure (hK_sub x hxy))
      (Eventually.of_forall fun y hy ↦ by simp [hy, hω_top.ne])
  refine ⟨v, hconv, hvbot, hvtop, fun x y ↦ ?_, hK_sub, ?_⟩
  · have hle := hv_lip_ereal x y
    rw [← EReal.coe_toReal (hvtop x) (hvbot x), ← EReal.coe_toReal (hvtop y) (hvbot y),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  · rw [hMA_w]; ext s hs; rw [withDensity_apply _ hs, Measure.restrict_apply hs]
    have hae_g : (fun x ↦ (g ((∇ fun x' ↦ (v x').toReal) x))⁻¹) =ᵐ[μ] fun _ ↦ ω_enn := by
      filter_upwards [hTu_ball, hgrad] with x hx hx'; rw [hx']; simp [g, hx]
    rw [lintegral_congr_ae (ae_restrict_of_ae hae_g), setLIntegral_const, smul_apply,
      Measure.restrict_apply' hF_meas, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hω_pos.ne' hω_top.ne, one_mul]

private lemma lintegral_trace_alexandrov_le_perimeter {n : ℕ} {v : Euc n → EReal}
    {T : Euc n → Euc n} (hT_meas : Measurable T) (hT_norm : ∀ z, ‖T z‖ ≤ 1) {S : Set (Euc n)}
    (hS_ae : (univ : Set (Euc n)) =ᵐ[volume] S) {H : Euc n → Euc n →L[ℝ] Euc n}
    (hHm : Measurable H) (hS_prop : ∀ z ∈ S, subdifferential (innerₗ (Euc n)) v z = {T z} ∧
      (H z).IsPositive ∧ ∀ α > 0, ∀ᶠ z' in 𝓝 z, ∀ y' ∈ subdifferential (innerₗ (Euc n)) v z',
        ‖y' - T z - H z (z' - z)‖ ≤ α * ‖z' - z‖)
    {F : Set (Euc n)} (hF_open : IsOpen F) (hF_bdd : Bornology.IsBounded F) :
    ∫⁻ x in F, ENNReal.ofReal (LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n)) ≤
      perimeter volume ⊤ F := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have htrace_le : ∀ {ψ : Euc n → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∫⁻ z, ENNReal.ofReal (ψ z * LinearMap.trace ℝ (Euc n) (H z : Euc n →ₗ[ℝ] Euc n)) ≤
        ∫⁻ z, ‖fderiv ℝ ψ z‖ₑ := fun {ψ} hψ_cd hψ_cpt hψ0 ↦ by
    have hcomp : ∀ i : Fin n,
        ∫⁻ z, ENNReal.ofReal (ψ z * ⟪H z (b i), b i⟫) ≤
          ENNReal.ofReal (∫ z, (-fderiv ℝ ψ z (b i)) * ⟪T z, b i⟫) ∧
        0 ≤ ∫ z, (-fderiv ℝ ψ z (b i)) * ⟪T z, b i⟫ := fun i ↦
      lintegral_mul_inner_alexandrov_le hT_meas hT_norm hS_ae hHm
        (fun z hz ↦ ⟨(hS_prop z hz).1, (hS_prop z hz).2.2⟩) hψ_cd hψ_cpt hψ0 (b.orthonormal.1 i)
    have hlhs : ∫⁻ z,
        ENNReal.ofReal (ψ z * LinearMap.trace ℝ (Euc n) (H z : Euc n →ₗ[ℝ] Euc n)) =
        ∑ i : Fin n, ∫⁻ z, ENNReal.ofReal (ψ z * ⟪H z (b i), b i⟫) := by
      have hmeas : ∀ i : Fin n, Measurable fun z ↦ ENNReal.ofReal (ψ z * ⟪H z (b i), b i⟫) :=
        fun i ↦ ENNReal.measurable_ofReal.comp (hψ_cd.continuous.measurable.mul
          (measurable_inner_of_measurable
            ((ContinuousLinearMap.apply ℝ (Euc n) (b i)).continuous.measurable.comp hHm) (b i)))
      rw [← lintegral_finsetSum' _ fun i _ ↦ (hmeas i).aemeasurable]
      refine lintegral_congr_ae (hS_ae.mono fun z hz ↦ ?_)
      have hz' : z ∈ S := by simpa using hz
      dsimp only
      rw [LinearMap.trace_eq_sum_inner (H z : Euc n →ₗ[ℝ] Euc n) b, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hψ0 z)
          (by rw [real_inner_comm]; exact (hS_prop z hz').2.1.2 (b i))]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]; rfl
    have hint_i : ∀ i : Fin n, Integrable (fun z ↦ (-fderiv ℝ ψ z (b i)) * ⟪T z, b i⟫) volume :=
      fun i ↦ integrable_neg_fderiv_inner hT_meas hT_norm hψ_cd hψ_cpt (b i) (b.orthonormal.1 i)
    have hsum_eq : ∀ z : Euc n, ∑ i : Fin n, (-fderiv ℝ ψ z (b i)) * ⟪T z, b i⟫ =
        -fderiv ℝ ψ z (T z) := fun z ↦ by
      have h1 : ∑ i : Fin n, (-fderiv ℝ ψ z (b i)) * ⟪T z, b i⟫ =
          -fderiv ℝ ψ z (∑ i : Fin n, ⟪b i, T z⟫ • b i) := by
        simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]; ring
      rw [h1, b.sum_repr' (T z)]
    have hnorm_int : Integrable (fun z : Euc n ↦ ‖fderiv ℝ ψ z‖) volume :=
      (hψ_cd.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
        (hψ_cpt.fderiv ℝ).norm
    have hrhs_int : Integrable (fun z : Euc n ↦ -fderiv ℝ ψ z (T z)) volume :=
      (integrable_finsetSum _ fun i _ ↦ hint_i i).congr (Eventually.of_forall hsum_eq)
    rw [hlhs]
    calc ∑ i : Fin n, ∫⁻ z, ENNReal.ofReal (ψ z * ⟪H z (b i), b i⟫)
        ≤ ∑ i : Fin n, ENNReal.ofReal (∫ z, (-fderiv ℝ ψ z (b i)) * ⟪T z, b i⟫) :=
          Finset.sum_le_sum fun i _ ↦ (hcomp i).1
      _ = ENNReal.ofReal (∑ i : Fin n, ∫ z, (-fderiv ℝ ψ z (b i)) * ⟪T z, b i⟫) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hcomp i).2).symm
      _ = ENNReal.ofReal (∫ z, -fderiv ℝ ψ z (T z)) := by
          rw [← integral_finsetSum _ fun i _ ↦ hint_i i]; congr 1
          exact integral_congr_ae (Eventually.of_forall hsum_eq)
      _ ≤ ∫⁻ z, ‖fderiv ℝ ψ z‖ₑ := by
          simp_rw [← ofReal_norm]
          rw [← ofReal_integral_eq_lintegral_ofReal hnorm_int
            (Eventually.of_forall fun _ ↦ norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (integral_mono hrhs_int hnorm_int fun z ↦ ?_)
          exact (neg_le_abs _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
            ((fderiv ℝ ψ z).le_opNorm (T z)).trans <|
              (mul_le_mul_of_nonneg_left (hT_norm z) (norm_nonneg _)).trans_eq (mul_one _)
  let φ : ℕ → ContDiffBump (0 : Euc n) := fun k ↦
    ⟨1 / ((k : ℝ) + 2), 1 / ((k : ℝ) + 1), by positivity, by gcongr; norm_num⟩
  let uF : Euc n → ℝ := F.indicator 1
  have huF_int : LocallyIntegrable uF volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hF_open.measurableSet
  let ψ : ℕ → Euc n → ℝ := fun k ↦ (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uF
  have hψ_cd : ∀ k, ContDiff ℝ ∞ (ψ k) := fun k ↦
    (φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed huF_int
  have hψ_cpt : ∀ k, HasCompactSupport (ψ k) := fun k ↦ by
    obtain ⟨R, hR⟩ := hF_bdd.subset_ball (0 : Euc n)
    have huF_cpt : HasCompactSupport uF :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc n) R) fun x hx ↦
        ball_subset_closedBall (hR (by
          by_contra hx'; exact Function.mem_support.1 hx (indicator_of_notMem hx' _)))
    exact (φ k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) huF_cpt
  have hψ_nonneg : ∀ k z, 0 ≤ ψ k z := fun k z ↦ integral_nonneg fun y ↦
    mul_nonneg ((φ k).nonneg_normed y) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hψ_one : ∀ x ∈ F, ∀ᶠ k in atTop, ψ k x = 1 := fun x hx ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hF_open x hx
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)]
      with k hk
    have hsub : Metric.closedBall (0 : Euc n) (φ k).rOut ⊆ {y | uF (x - y) = 1} := fun y hy ↦ by
      have hxy : x - y ∈ Metric.ball x r := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (mem_closedBall_zero_iff.1 hy).trans_lt hk
      simp [uF, hball hxy]
    calc ψ k x = ∫ y, (φ k).normed volume y * uF (x - y) := rfl
      _ = ∫ y, (φ k).normed volume y := integral_congr_ae (Eventually.of_forall fun y ↦ by
          by_cases hy : y ∈ Metric.closedBall (0 : Euc n) (φ k).rOut
          · dsimp only; rw [hsub hy, mul_one]
          · dsimp only; rw [bump_normed_zero_of_notMem (φ k) hy, zero_mul])
      _ = 1 := (φ k).integral_normed
  have hlim_le : ∀ᵐ x ∂volume.restrict F,
      ENNReal.ofReal (LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n)) ≤
      liminf (fun k ↦ ENNReal.ofReal
        (ψ k x * LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n))) atTop := by
    filter_upwards [ae_restrict_mem hF_open.measurableSet] with x hx
    have hev : ∀ᶠ k in atTop, ENNReal.ofReal
        (ψ k x * LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n)) =
        ENNReal.ofReal (LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n)) :=
      (hψ_one x hx).mono fun k hk ↦ by rw [hk, one_mul]
    exact (tendsto_const_nhds.congr' (hev.mono fun k hk ↦ hk.symm)).liminf_eq.ge
  have htr_meas : Measurable fun x : Euc n ↦
      LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n) := by
    rw [show (fun x : Euc n ↦ LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n)) =
        fun x ↦ TauCeti.traceCLM ℝ (Euc n) (H x) from
      funext fun x ↦ by simp [TauCeti.traceCLM_apply]]
    exact (TauCeti.traceCLM ℝ (Euc n)).continuous.measurable.comp hHm
  calc ∫⁻ x in F, ENNReal.ofReal (LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n))
      ≤ ∫⁻ x in F, liminf (fun k ↦ ENNReal.ofReal (ψ k x *
          LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n))) atTop :=
        lintegral_mono_ae hlim_le
    _ ≤ liminf (fun k ↦ ∫⁻ x in F, ENNReal.ofReal (ψ k x *
          LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n))) atTop :=
        lintegral_liminf_le fun k ↦ ENNReal.measurable_ofReal.comp
          ((hψ_cd k).continuous.measurable.mul htr_meas)
    _ ≤ liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (ψ k z *
          LinearMap.trace ℝ (Euc n) (H z : Euc n →ₗ[ℝ] Euc n))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k ↦
          lintegral_mono' Measure.restrict_le_self le_rfl)
    _ ≤ liminf (fun k ↦ ∫⁻ z, ‖fderiv ℝ (ψ k) z‖ₑ) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k ↦
          htrace_le (hψ_cd k) (hψ_cpt k) (hψ_nonneg k))
    _ = totalVariationOn volume ⊤ uF := (tendsto_lintegral_enorm_fderiv_normed_convolution
          (μ := volume) (l := atTop) (φ := φ) tendsto_one_div_add_atTop_nhds_zero_nat
          huF_int).liminf_eq
    _ = perimeter volume ⊤ F := by rw [perimeter_def]


/-- **Smooth convex mollification of a `1`-Lipschitz convex gradient.** Mollifying an a.e.
gradient `T` (`‖T‖ ≤ 1`) of a `1`-Lipschitz convex function `v_real` yields a smooth map `T_ε`
with `‖T_ε x‖ ≤ 1` and symmetric positive derivative everywhere. -/
theorem mollify_gradient_eq_and_pos {n : ℕ} {v_real : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v_real) (hv_lip : ∀ x y, v_real x - v_real y ≤ ‖x - y‖)
    (hv_conv : ConvexOn ℝ univ v_real)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT_meas : Measurable T)
    (hT_norm : ∀ z, ‖T z‖ ≤ 1) (hT_grad : ∀ᵐ z ∂volume, HasGradientAt v_real (T z) z)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    let T_ε := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T
    ContDiff ℝ ∞ T_ε ∧ (∀ x, ‖T_ε x‖ ≤ 1) ∧
      ∀ x, (fderiv ℝ T_ε x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive := by
  let φ : Euc n → ℝ := ρ.normed volume
  let T_ε : Euc n → Euc n := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T
  let V_ε : Euc n → ℝ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v_real
  have hφ_c : Continuous φ := ρ.continuous_normed
  have hφ_supp : HasCompactSupport φ := ρ.hasCompactSupport_normed
  have hT_loc : LocallyIntegrable T volume := locallyIntegrable_of_norm_le_one hT_meas hT_norm
  have hv_loc : LocallyIntegrable v_real volume := hv_cont.locallyIntegrable
  have hT_cd : ContDiff ℝ ∞ T_ε := hφ_supp.contDiff_convolution_left _ ρ.contDiff_normed hT_loc
  have hT_bd : ∀ x, ‖T_ε x‖ ≤ 1 := fun x ↦ (norm_integral_le_integral_norm _).trans <| by
    have hi : Integrable (fun y ↦ ‖φ y • T (x - y)‖) volume :=
      (hφ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c hT_loc x).norm
    refine (integral_mono hi ρ.integrable_normed fun y ↦ ?_).trans_eq ρ.integral_normed
    rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed y)]
    exact mul_le_of_le_one_right (ρ.nonneg_normed y) (hT_norm _)
  have hV_cd : ContDiff ℝ ∞ V_ε := hφ_supp.contDiff_convolution_left _ ρ.contDiff_normed hv_loc
  have hV_conv : ConvexOn ℝ univ V_ε := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hex1 := hφ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c hv_loc x
    have hex2 := hφ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c hv_loc y
    have hex3 := hφ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c hv_loc
      (a • x + b • y)
    simp only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hex1 hex2 hex3
    simp only [V_ε, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_const_mul a, ← integral_const_mul b,
      ← integral_add (hex1.const_mul a) (hex2.const_mul b)]
    refine integral_mono hex3 ((hex1.const_mul a).add (hex2.const_mul b)) fun z ↦ ?_
    have hpt : a • x + b • y - z = a • (x - z) + b • (y - z) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    have hcv := hv_conv.2 (mem_univ (x - z)) (mem_univ (y - z)) ha hb hab
    simp only [smul_eq_mul] at hcv
    rw [hpt]; nlinarith [ρ.nonneg_normed (μ := volume) z]⟩
  have hV_grad : ∇ V_ε = T_ε := funext fun x ↦ HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hV_cd.differentiable (by simp) x).hasFDerivAt using 1
    ext w; rw [InnerProductSpace.toDual_apply_apply]
    let d : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hlim_d : Tendsto d atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun m ↦ ne_of_gt (by dsimp [d]; positivity))
    have hd_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * (V_ε (x + d m • w) - V_ε x)) atTop
        (𝓝 (fderiv ℝ V_ε x w)) := by
      have hfd : HasFDerivAt V_ε (fderiv ℝ V_ε x) (x + (0 : ℝ) • w) := by
        simpa using (hV_cd.differentiable (by simp) x).hasFDerivAt
      have hder := hfd.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
      rw [one_smul] at hder
      exact (hder.tendsto_slope.comp hlim_d).congr fun m ↦ by simp [slope_def_field, d, mul_comm]
    have hpt : ∀ᵐ y ∂volume, Tendsto (fun m : ℕ ↦
        φ y * (((m : ℝ) + 1) * (v_real (x - y + d m • w) - v_real (x - y)))) atTop
        (𝓝 (φ y * ⟪T (x - y), w⟫)) := by
      filter_upwards
        [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hT_grad]
        with y hy
      refine Tendsto.mul tendsto_const_nhds ?_
      have hfd : HasFDerivAt v_real (InnerProductSpace.toDual ℝ (Euc n) (T (x - y)))
          ((x - y) + (0 : ℝ) • w) := by simpa using hy.hasFDerivAt
      have hder := hfd.comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (x - y))
      rw [one_smul, InnerProductSpace.toDual_apply_apply] at hder
      exact (hder.tendsto_slope.comp hlim_d).congr fun m ↦ by simp [slope_def_field, d, mul_comm]
    let F_m : ℕ → Euc n → ℝ := fun m y ↦
      φ y * (((m : ℝ) + 1) * (v_real (x - y + d m • w) - v_real (x - y)))
    have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F_m m) volume := fun m ↦
      (hφ_c.measurable.mul (measurable_const.mul
        ((hv_cont.comp ((continuous_const.sub continuous_id).add continuous_const)).measurable.sub
          (hv_cont.comp (continuous_const.sub continuous_id)).measurable))).aestronglyMeasurable
    have hF_bd : ∀ m : ℕ, ∀ᵐ y ∂volume, ‖F_m m y‖ ≤ φ y * ‖w‖ := fun m ↦
      Eventually.of_forall fun y ↦ by
        dsimp only [F_m]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ.nonneg_normed y)]
        refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed y)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        have hbd : |v_real (x - y + d m • w) - v_real (x - y)| ≤ d m * ‖w‖ := abs_le.2
          ⟨by linarith [hv_lip (x - y) (x - y + d m • w),
              show ‖(x - y) - (x - y + d m • w)‖ = d m * ‖w‖ by
                rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]],
           by linarith [hv_lip (x - y + d m • w) (x - y),
              show ‖(x - y + d m • w) - (x - y)‖ = d m * ‖w‖ by
                rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]]⟩
        calc ((m : ℝ) + 1) * |v_real (x - y + d m • w) - v_real (x - y)|
            ≤ ((m : ℝ) + 1) * (d m * ‖w‖) := mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = ‖w‖ := by dsimp [d]; field_simp
    have hdom_lim := tendsto_integral_of_dominated_convergence (fun y ↦ φ y * ‖w‖) hF_meas
      (ρ.integrable_normed.mul_const _) hF_bd hpt
    have heq : ∀ m : ℕ, ∫ y, F_m m y = ((m : ℝ) + 1) * (V_ε (x + d m • w) - V_ε x) := fun m ↦ by
      have hex1 := hφ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c hv_loc
        (x + d m • w)
      have hex2 := hφ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c hv_loc x
      simp only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hex1 hex2
      simp only [V_ε, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub hex1 hex2, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only [F_m]; rw [show x + d m • w - y = x - y + d m • w by abel]; ring)
    simp_rw [heq] at hdom_lim
    have hin : ∫ y, φ y * ⟪T (x - y), w⟫ = ⟪T_ε x, w⟫ := by
      have h1 := ((innerSL ℝ w).integral_comp_comm
        (hφ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c hT_loc x)).symm
      simp only [innerSL_apply_apply, ContinuousLinearMap.lsmul_apply, real_inner_smul_right] at h1
      simpa only [T_ε, convolution_def, ContinuousLinearMap.lsmul_apply, real_inner_comm w] using
        h1.symm
    exact ((tendsto_nhds_unique hd_lim hdom_lim).trans hin).symm
  refine ⟨hT_cd, hT_bd, fun x ↦ hV_conv.isPositive_of_hasFDerivAt_gradient (x := x) Filter.univ_mem
    (Eventually.of_forall fun _ ↦ hV_cd.differentiable (by simp) _) ?_⟩
  rw [hV_grad]; exact (hT_cd.differentiable (by simp) x).hasFDerivAt

/-- **Mollified Hessian positivity comparison.** Where the truncated Alexandrov Hessian
`H_trunc` agrees with `H` on `x - closedBall 0 ρ.rOut`, the derivative of the mollified Brenier
map dominates the mollified Hessian in the Loewner (positive-semidefinite) order. -/
theorem mollify_fderiv_sub_conv_hessian_isPositive {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EReal}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT_meas : Measurable T)
    (hT_norm : ∀ z, ‖T z‖ ≤ 1)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ae : (univ : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] S)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hHm : Measurable H)
    (hS_prop : ∀ z ∈ S, subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) v z = {T z} ∧
      (H z).IsPositive ∧
      ∀ α > 0, ∀ᶠ z' in 𝓝 z, ∀ y' ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) v z',
        ‖y' - T z - H z (z' - z)‖ ≤ α * ‖z' - z‖)
    {H_trunc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH_int : Integrable H_trunc volume) (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (hT_pos : ∀ x, (fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T) x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive)
    {x : EuclideanSpace ℝ (Fin n)}
    (hH_eq : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ.rOut,
      H_trunc (x - y) = H (x - y))
    (hH_symm : ∀ᵐ z ∂volume,
      ((H_trunc z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric) :
    (fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T) x -
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H_trunc) x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive := by
  let φ : Euc n → ℝ := ρ.normed volume
  let T_ε : Euc n → Euc n := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T
  let B_ε : Euc n → (Euc n →L[ℝ] Euc n) := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H_trunc
  have hφ_c : Continuous φ := ρ.continuous_normed
  have hφ_supp : HasCompactSupport φ := ρ.hasCompactSupport_normed
  have hT_loc : LocallyIntegrable T volume := locallyIntegrable_of_norm_le_one hT_meas hT_norm
  have hexB := hφ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c
    hH_int.locallyIntegrable x
  have hB_inner : ∀ u w, ⟪B_ε x u, w⟫ = ∫ y, φ y * ⟪H_trunc (x - y) u, w⟫ := fun u w ↦ calc
    ⟪B_ε x u, w⟫ = ⟪w, B_ε x u⟫ := real_inner_comm _ _
    _ = ⟪w, ∫ y, (φ y • H_trunc (x - y)) u⟫ := by
          have h1 := ((ContinuousLinearMap.apply ℝ (Euc n) u).integral_comp_comm hexB).symm
          simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.lsmul_apply] at h1
          dsimp only [B_ε, convolution_def]
          simp only [ContinuousLinearMap.lsmul_apply]
          rw [h1]
    _ = ∫ y, ⟪w, (φ y • H_trunc (x - y)) u⟫ :=
          ((innerSL ℝ w).integral_comp_comm
            ((ContinuousLinearMap.apply ℝ (Euc n) u).integrable_comp hexB)).symm
    _ = ∫ y, φ y * ⟪H_trunc (x - y) u, w⟫ :=
          integral_congr_ae <| Eventually.of_forall fun y ↦ by
            simp [real_inner_smul_right, real_inner_comm]
  have hB_symm : ((B_ε x : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n).IsSymmetric := fun u w ↦ calc
    ⟪B_ε x u, w⟫ = ∫ y, φ y * ⟪H_trunc (x - y) u, w⟫ := hB_inner u w
    _ = ∫ y, φ y * ⟪H_trunc (x - y) w, u⟫ := integral_congr_ae <|
          (((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
            hH_symm).mono fun y hy ↦ by
              dsimp only; congr 1; exact (hy u w).trans (real_inner_comm _ _))
    _ = ⟪B_ε x w, u⟫ := (hB_inner w u).symm
    _ = ⟪u, B_ε x w⟫ := real_inner_comm _ _
  refine ⟨(hT_pos x).isSymmetric.sub hB_symm, fun v ↦ ?_⟩
  change 0 ≤ ⟪(fderiv ℝ T_ε x - B_ε x) v, v⟫
  rw [sub_apply, inner_sub_left, sub_nonneg]
  by_cases hv0 : v = 0; · simp [hv0]
  set e : Euc n := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0)]
  suffices hle : ⟪B_ε x e, e⟫ ≤ ⟪fderiv ℝ T_ε x e, e⟫ by
    calc ⟪B_ε x v, v⟫ = ‖v‖ ^ 2 * ⟪B_ε x e, e⟫ := by
          conv_lhs => rw [hv_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
      _ ≤ ‖v‖ ^ 2 * ⟪fderiv ℝ T_ε x e, e⟫ := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = ⟪fderiv ℝ T_ε x v, v⟫ := by
          conv_rhs => rw [hv_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
  let ψ : Euc n → ℝ := fun z ↦ φ (x - z)
  have hψ_cd : ContDiff ℝ ∞ ψ := ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ρ.rOut) fun z hz ↦ by
      have hnz : x - z ∈ Function.support φ := by simpa [ψ] using hz
      rw [ρ.support_normed_eq (μ := volume), mem_ball, dist_zero_right] at hnz
      rw [mem_closedBall, dist_comm, dist_eq_norm]; exact hnz.le
  have hfd_eq : ⟪fderiv ℝ T_ε x e, e⟫ = ∫ z, (-fderiv ℝ ψ z e) * ⟪T z, e⟫ := by
    have hfd := hφ_supp.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ.contDiff_normed (n := 1)) hT_loc x
    have hex_fd := (hφ_supp.fderiv ℝ).convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Euc n))
      ((ρ.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero) hT_loc x
    have hint_e := (ContinuousLinearMap.apply ℝ (Euc n) e).integrable_comp hex_fd
    have hint_sub : Integrable (fun z ↦ fderiv ℝ φ (x - z) e • T z) volume :=
      ((Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hint_e).congr
        (Eventually.of_forall fun z ↦ by
          simp only [Function.comp_def, ContinuousLinearMap.apply_apply,
            ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, sub_sub_cancel])
    have hfe : fderiv ℝ T_ε x e = ∫ y, fderiv ℝ φ y e • T (x - y) := by
      rw [hfd.fderiv]
      exact ((ContinuousLinearMap.apply ℝ (Euc n) e).integral_comp_comm hex_fd).symm
    rw [hfe, ← integral_sub_left_eq_self (fun z ↦ fderiv ℝ φ z e • T (x - z)) volume x]
    simp_rw [sub_sub_cancel]
    rw [real_inner_comm]
    change innerSL ℝ e (∫ z, fderiv ℝ φ (x - z) e • T z) = _
    rw [← (innerSL ℝ e).integral_comp_comm hint_sub]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hψ_fd : HasFDerivAt ψ (-(fderiv ℝ φ (x - z))) z := by
      refine (((ρ.contDiff_normed (n := 1)).differentiable one_ne_zero
        (x - z)).hasFDerivAt.comp z ((hasFDerivAt_const x z).sub
          (hasFDerivAt_id z))).congr_fderiv ?_
      ext w; simp [φ]
    simp [hψ_fd.fderiv, real_inner_comm]
  have hB_eq : ⟪B_ε x e, e⟫ = ∫ z, ψ z * ⟪H z e, e⟫ := by
    rw [hB_inner e e, show (fun y ↦ φ y * ⟪H_trunc (x - y) e, e⟫) =
        fun y ↦ φ y * ⟪H (x - y) e, e⟫ from funext fun y ↦ by
      by_cases hy : y ∈ Metric.closedBall (0 : Euc n) ρ.rOut
      · rw [hH_eq y hy]
      · simp only [φ, bump_normed_zero_of_notMem ρ hy, zero_mul]]
    exact (integral_sub_left_eq_self (fun z ↦ φ z * ⟪H (x - z) e, e⟫) volume x).symm.trans <|
      integral_congr_ae (Eventually.of_forall fun z ↦ by simp [ψ])
  have hB_int_z : Integrable (fun z ↦ ψ z * ⟪H z e, e⟫) volume := by
    have h1 : Integrable (fun y ↦ φ y * ⟪H_trunc (x - y) e, e⟫) volume :=
      ((innerSL ℝ e).integrable_comp
        ((ContinuousLinearMap.apply ℝ (Euc n) e).integrable_comp hexB)).congr
        (Eventually.of_forall fun y ↦ by simp [real_inner_comm])
    refine ((Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable h1).congr
      (Eventually.of_forall fun z ↦ ?_)
    simp only [Function.comp_def, ψ]
    by_cases hz : x - z ∈ Metric.closedBall (0 : Euc n) ρ.rOut
    · rw [hH_eq (x - z) hz, sub_sub_cancel]
    · simp only [φ, bump_normed_zero_of_notMem ρ hz, zero_mul]
  have hB_nn : ∀ᵐ z ∂volume, 0 ≤ ψ z * ⟪H z e, e⟫ :=
    hS_ae.mono fun z hz ↦ mul_nonneg (ρ.nonneg_normed _) ((hS_prop z (by simpa using hz)).2.1.2 e)
  obtain ⟨halex, hrhs_nn⟩ := lintegral_mul_inner_alexandrov_le hT_meas hT_norm hS_ae hHm
    (fun z hz ↦ ⟨(hS_prop z hz).1, (hS_prop z hz).2.2⟩) hψ_cd hψ_cpt (fun _ ↦ ρ.nonneg_normed _) he
  rw [← ofReal_integral_eq_lintegral_ofReal hB_int_z hB_nn, ← hB_eq, ← hfd_eq,
    ENNReal.ofReal_le_ofReal_iff (hfd_eq ▸ hrhs_nn)] at halex
  exact halex

/-- **Brenier potential and Alexandrov Hessian deficit bound.** For a bounded open set `F` of
unit-ball volume and finite perimeter in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), there exists a
globally `1`-Lipschitz convex Brenier potential `v` (with continuous real restriction `v_real`),
a `1`-bounded measurable gradient `T`, and a measurable positive-semidefinite Alexandrov Hessian
`H` with `det (H x) = 1` a.e. on `F`, satisfying `0 ≤ D := (perimeter volume ⊤ F).toReal - n * ωₙ`
and `∫ x in F, ‖H x - id‖ ≤ √(D * (4 * n * ωₙ + 2 * D))`. -/
theorem exists_brenier_alexandrov_hessian_bound {n : ℕ} (hn : 1 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_open : IsOpen F) (hF_bdd : Bornology.IsBounded F)
    (hF_vol : volume F = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hF_perim : perimeter volume ⊤ F < ⊤) :
    let ωₙ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let D : ℝ := (perimeter volume ⊤ F).toReal - (n : ℝ) * ωₙ
    0 ≤ D ∧
      ∃ (v_real : EuclideanSpace ℝ (Fin n) → ℝ)
        (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (S₀ : Set (EuclideanSpace ℝ (Fin n)))
        (H : EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (v : EuclideanSpace ℝ (Fin n) → EReal),
        Continuous v_real ∧ (∀ x y, v_real x - v_real y ≤ ‖x - y‖) ∧ ConvexOn ℝ univ v_real ∧
        Measurable T ∧ (∀ z, ‖T z‖ ≤ 1) ∧ (∀ᵐ z ∂volume, HasGradientAt v_real (T z) z) ∧
        (univ =ᵐ[volume] S₀) ∧ Measurable H ∧
        (∀ z ∈ S₀, subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) v z = {T z} ∧
          (H z).IsPositive ∧
          ∀ α > 0, ∀ᶠ z' in 𝓝 z,
            ∀ y' ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) v z',
              ‖y' - T z - H z (z' - z)‖ ≤ α * ‖z' - z‖) ∧
        (∀ᵐ x ∂volume, x ∈ F → (H x).det = 1) ∧ IntegrableOn H F volume ∧
        IntegrableOn (fun x ↦
          ‖H x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖) F volume ∧
        ∫ x in F, ‖H x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤
          Real.sqrt (D * (4 * (n : ℝ) * ωₙ + 2 * D)) := by
  classical
  have hE_nontriv : Nontrivial (Euc n) :=
    Module.finrank_pos_iff.1 (by rw [finrank_euclideanSpace_fin]; exact hn)
  dsimp only
  set ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  set D : ℝ := (perimeter volume ⊤ F).toReal - (n : ℝ) * ωₙ
  have hF_meas : MeasurableSet F := hF_open.measurableSet
  have hF_vol_lt : volume F < ⊤ := hF_vol ▸ measure_ball_lt_top
  have hF_real : volume.real F = ωₙ := by simp [measureReal_def, hF_vol, ωₙ]
  obtain ⟨v, hconv, hvbot, hvtop, hv_lip, hK_sub, hMA⟩ :=
    exists_brenier_potential_unit_ball hn hF_meas hF_bdd hF_vol
  let v_real : Euc n → ℝ := fun x ↦ (v x).toReal
  have hv_cont : Continuous v_real := continuous_iff_continuousAt.2 fun x ↦
    Metric.continuousAt_iff.2 fun α hα ↦ ⟨α, hα, fun {y} hy ↦ by
      rw [Real.dist_eq, abs_lt]; rw [dist_eq_norm] at hy
      exact ⟨by linarith [hv_lip x y, norm_sub_rev x y], by linarith [hv_lip y x]⟩⟩
  have hv_conv : ConvexOn ℝ univ v_real := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 := hconv
      (show (x, v_real x) ∈ {p : Euc n × ℝ | v p.1 ≤ p.2} by
        simp [v_real, EReal.coe_toReal (hvtop x) (hvbot x)])
      (show (y, v_real y) ∈ {p : Euc n × ℝ | v p.1 ≤ p.2} by
        simp [v_real, EReal.coe_toReal (hvtop y) (hvbot y)]) ha hb hab
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, Set.mem_ofPred_eq,
      ← EReal.coe_toReal (hvtop _) (hvbot _), EReal.coe_le_coe_iff] at h1
    simpa [v_real, smul_eq_mul] using h1⟩
  have hgrad_meas : Measurable (∇ v_real) := (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous
    |>.measurable.comp (measurable_fderiv ℝ v_real)
  let T : Euc n → Euc n := fun z ↦ if ‖∇ v_real z‖ ≤ 1 then ∇ v_real z else 0
  have hT_meas : Measurable T :=
    Measurable.ite (measurableSet_le hgrad_meas.norm measurable_const) hgrad_meas measurable_const
  have hT_norm : ∀ z, ‖T z‖ ≤ 1 := fun z ↦ by dsimp [T]; split_ifs with h <;> [exact h; simp]
  obtain ⟨H₀, hH₀_ae, -⟩ :=
    exists_mongeAmpereMeasure_eq_singularPart_add_withDensity volume hconv hvbot
  have hD_univ : interior {x | v x ≠ ⊤} = univ := by simp [hvtop]
  obtain ⟨S₀, -, -, hS₀_ae, hS₀_prop, H, hHm, hH_eq⟩ :=
    exists_measurableSet_ae_eq_interior_subdifferential_eq_gradient volume hconv hvbot
      (hH₀_ae.mono fun x hx _ ↦ ⟨_, (hx (hvtop x)).2⟩)
  rw [hD_univ] at hS₀_ae
  have hS_prop : ∀ z ∈ S₀, subdifferential (innerₗ (Euc n)) v z = {T z} ∧ (H z).IsPositive ∧
      ∀ α > 0, ∀ᶠ z' in 𝓝 z, ∀ y' ∈ subdifferential (innerₗ (Euc n)) v z',
        ‖y' - T z - H z (z' - z)‖ ≤ α * ‖z' - z‖ := fun z hz ↦ by
    obtain ⟨hsub, hpos, hexp⟩ := hS₀_prop z hz
    have hgn : ‖∇ v_real z‖ ≤ 1 := mem_closedBall_zero_iff.1 <| hK_sub z <| hsub ▸ mem_singleton _
    rw [show T z = ∇ v_real z from ite_eq_left hgn, ← hH_eq z hz]; exact ⟨hsub, hpos, hexp⟩
  have hT_grad_ae : ∀ᵐ z ∂volume, HasGradientAt v_real (T z) z := by
    filter_upwards [ae_eventually_ne_top_and_differentiableAt_toReal hconv hvbot, hS₀_ae]
      with z hz hzS
    have hgn : ‖∇ v_real z‖ ≤ 1 := mem_closedBall_zero_iff.1 <| hK_sub z <|
      (hS₀_prop z (by simpa using hzS)).1 ▸ mem_singleton _
    simpa [T, ite_eq_left hgn] using (hz (hvtop z)).2.hasGradientAt
  have hMA_wd :
      mongeAmpereMeasure volume v = volume.withDensity (F.indicator (1 : Euc n → ℝ≥0∞)) := by
    rw [hMA]; ext s hs
    simp [withDensity_apply _ hs, setLIntegral_indicator hF_meas, Measure.restrict_apply' hF_meas,
      Set.inter_comm]
  have hdet_ae : (F.indicator (1 : Euc n → ℝ≥0∞)) =ᵐ[volume]
      (univ : Set (Euc n)).indicator fun x ↦ ENNReal.ofReal (H x).det := by
    have h := ae_eq_indicator_ofReal_det_of_mongeAmpereMeasure_eq_withDensity (μ := volume)
      hconv hvbot (H := H) (hS₀_ae.mono fun z hz _ ↦ ⟨T z, (hS_prop z (by simpa using hz)).2.2⟩)
      (measurable_const.indicator hF_meas).aemeasurable hMA_wd
    rwa [hD_univ] at h
  have hdet_vol : ∀ᵐ x ∂volume, x ∈ F → (H x).det = 1 := hdet_ae.mono fun x hx hxF ↦ by
    simp only [indicator_of_mem hxF, indicator_of_mem (mem_univ x)] at hx
    exact ENNReal.ofReal_eq_one.1 hx.symm
  have hS_F : ∀ᵐ x ∂volume.restrict F, x ∈ S₀ :=
    (ae_restrict_of_ae hS₀_ae).mono fun x hx ↦ by simpa using hx
  let trH : Euc n → ℝ := fun x ↦ LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n)
  have htrH_meas : Measurable trH := by
    rw [show trH = fun x ↦ TauCeti.traceCLM ℝ (Euc n) (H x) from
      funext fun x ↦ (TauCeti.traceCLM_apply (H x)).symm]
    exact (TauCeti.traceCLM ℝ (Euc n)).continuous.measurable.comp hHm
  have hlint_trH : ∫⁻ x in F, ENNReal.ofReal (trH x) ≤ perimeter volume ⊤ F :=
    lintegral_trace_alexandrov_le_perimeter hT_meas hT_norm hS₀_ae hHm hS_prop hF_open hF_bdd
  have htrH_ge : ∀ᵐ x ∂volume.restrict F, (n : ℝ) ≤ trH x ∧
      ‖H x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤
        Real.sqrt ((trH x - (n : ℝ)) * (4 * (n : ℝ) + 2 * (trH x - (n : ℝ)))) := by
    filter_upwards [hS_F, (ae_restrict_iff' hF_meas).2 hdet_vol] with x hxS hxd
    obtain ⟨hsub, hnorm, -⟩ :=
      opNorm_sub_id_le_sqrt_of_isPositive_det_eq_one (hS_prop x hxS).2.1 hxd
    exact ⟨by linarith, hnorm⟩
  have htrH_nn : ∀ᵐ x ∂volume.restrict F, 0 ≤ trH x :=
    htrH_ge.mono fun x hx ↦ (Nat.cast_nonneg n).trans hx.1
  have htrH_int : IntegrableOn trH F volume := ⟨htrH_meas.aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono_ae (htrH_nn.mono fun x hx ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg hx])) (hlint_trH.trans_lt hF_perim)⟩
  have htr_le_perim : ∫ x in F, trH x ≤ (perimeter volume ⊤ F).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ofReal_integral_eq_lintegral_ofReal htrH_int htrH_nn, ENNReal.ofReal_toReal hF_perim.ne]
    exact hlint_trH
  have hD_nonneg : 0 ≤ D := by
    have hconst : ∫ _ in F, (n : ℝ) ≤ ∫ x in F, trH x :=
      integral_mono_ae (integrableOn_const (C := (n : ℝ)) hF_vol_lt.ne) htrH_int
        (htrH_ge.mono fun _ hx ↦ hx.1)
    rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real F), hF_real] at hconst
    dsimp [D]; linarith [htr_le_perim]
  have hH_err_int : IntegrableOn (fun x ↦ H x - ContinuousLinearMap.id ℝ (Euc n)) F volume := by
    refine (htrH_int.add (integrableOn_const (C := (1 : ℝ)) hF_vol_lt.ne)).mono'
      (hHm.sub measurable_const).aestronglyMeasurable.restrict ?_
    filter_upwards [hS_F] with x hxS
    exact (norm_sub_le _ _).trans (add_le_add (opNorm_le_trace_of_isPositive (hS_prop x hxS).2.1)
      ContinuousLinearMap.norm_id_le)
  have hH_int_F : IntegrableOn H F volume :=
    (hH_err_int.add (integrableOn_const (C := ContinuousLinearMap.id ℝ (Euc n))
      hF_vol_lt.ne)).congr_fun (fun _ _ ↦ by simp) hF_meas
  have hH_err_bound : ∫ x in F, ‖H x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤
      Real.sqrt (D * (4 * (n : ℝ) * ωₙ + 2 * D)) := by
    let τ : Euc n → ℝ := fun x ↦ max (trH x - (n : ℝ)) 0
    have hτ_int : IntegrableOn τ F volume :=
      (htrH_int.sub (integrableOn_const (C := (n : ℝ)) hF_vol_lt.ne)).sup
        (integrableOn_const (C := (0 : ℝ)) hF_vol_lt.ne)
    have hτ_le_D : ∫ x in F, τ x ≤ D := by
      rw [integral_congr_ae (htrH_ge.mono fun x hx ↦ max_eq_left (sub_nonneg.2 hx.1)),
        integral_sub htrH_int (integrableOn_const (C := (n : ℝ)) hF_vol_lt.ne), setIntegral_const,
        smul_eq_mul, mul_comm (volume.real F), hF_real]
      dsimp [D]; linarith [htr_le_perim]
    obtain ⟨hcs_int, hcs⟩ := setIntegral_sqrt_mul_le (b := fun x ↦ 4 * (n : ℝ) + 2 * τ x)
      (fun x ↦ le_max_right _ _)
      (fun x ↦ add_nonneg (by positivity) (mul_nonneg two_pos.le (le_max_right _ _)))
      hτ_int ((integrableOn_const (C := 4 * (n : ℝ)) hF_vol_lt.ne).add (hτ_int.const_mul 2))
    have h1 : ∫ x in F, ‖H x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤
        ∫ x in F, Real.sqrt (τ x * (4 * (n : ℝ) + 2 * τ x)) :=
      integral_mono_ae hH_err_int.norm hcs_int
        (htrH_ge.mono fun x hx ↦ by simpa [τ, max_eq_left (sub_nonneg.2 hx.1)] using hx.2)
    have hb_le : ∫ x in F, (4 * (n : ℝ) + 2 * τ x) ≤ 4 * (n : ℝ) * ωₙ + 2 * D := by
      rw [integral_add (integrableOn_const (C := 4 * (n : ℝ)) hF_vol_lt.ne)
          (hτ_int.const_mul 2),
        setIntegral_const, smul_eq_mul, mul_comm (volume.real F), hF_real, integral_const_mul]
      linarith
    exact h1.trans <| hcs.trans <| Real.sqrt_le_sqrt <| mul_le_mul hτ_le_D hb_le
      (integral_nonneg fun x ↦ add_nonneg (by positivity)
        (mul_nonneg two_pos.le (le_max_right _ _))) hD_nonneg
  exact ⟨hD_nonneg, v_real, T, S₀, H, v, hv_cont, hv_lip, hv_conv, hT_meas, hT_norm, hT_grad_ae,
    hS₀_ae, hHm, hS_prop, hdet_vol, hH_int_F, hH_err_int.norm, hH_err_bound⟩

end BrenierApprox

end PaperLib.Geometry.MeasureTheory
