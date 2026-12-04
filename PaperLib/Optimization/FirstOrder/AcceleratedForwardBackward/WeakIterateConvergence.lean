/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AcceleratedForwardBackward.InexactLyapunovEnergy
public import PaperLib.Optimization.FirstOrder.AcceleratedForwardBackward.QuasiFejerOpial

import PaperLib.Optimization.FirstOrder.AcceleratedForwardBackward.FastValueVelocity

/-!
# Anchor-Norm Convergence and Weak Iterate Convergence for Accelerated Forward-Backward

Building on `PaperLib.Optimization.FirstOrder.AcceleratedForwardBackward.FastValueVelocity`, this
module establishes existence of anchor and iterate distance limits (`lim_{k → ∞} ‖z_k - xStar‖ =
lim_{k → ∞} ‖x_k - xStar‖`) and proves Opial weak iterate convergence (`x_k ⇀ xInf ∈ argmin Θ`,
upgrading to norm convergence on finite-dimensional spaces) for exact and inexact accelerated
forward-backward splitting whenever `α > 3` and `∑ k * ‖e_k‖ < ∞`:

1. **Automatic continuity of smooth convex functions and anchor-norm expansion**:
   `PaperLib.Optimization.continuous_of_smooth_convex`,
   `PaperLib.Optimization.afbAnchor_norm_sub_sq_eq`, and uniform iterate boundedness
   `PaperLib.Optimization.bdd_norm_sub_of_isInexactAFBSeq`.
2. **Damped second-difference summability and iterate distance convergence**:
   `PaperLib.Optimization.exists_tendsto_anchor_and_iter_norm_sub`.
3. **Weak and finite-dimensional norm convergence to a composite minimizer**:
   `PaperLib.Optimization.tendsto_toWeakSpace_isInexactAFBSeq`,
   `PaperLib.Optimization.tendsto_toWeakSpace_afb_exact`, and
   `PaperLib.Optimization.tendsto_norm_isInexactAFBSeq_finiteDimensional`.

## Main results

* `PaperLib.Optimization.continuous_of_smooth_convex`,
  `PaperLib.Optimization.afbAnchor_norm_sub_sq_eq`,
  `PaperLib.Optimization.bdd_norm_sub_of_isInexactAFBSeq`.
* `PaperLib.Optimization.exists_tendsto_anchor_and_iter_norm_sub`.
* `PaperLib.Optimization.tendsto_toWeakSpace_isInexactAFBSeq`,
  `PaperLib.Optimization.tendsto_toWeakSpace_afb_exact`,
  `PaperLib.Optimization.tendsto_norm_isInexactAFBSeq_finiteDimensional`.

## References

* A. Chambolle and Ch. Dossal, *On the convergence of the iterates of the "Fast Iterative
  Shrinkage/Thresholding Algorithm"*, J. Optim. Theory Appl. 166 (2015), 968–982,
  DOI `10.1007/s10957-015-0746-4`.
* H. Attouch and J. Peypouquet, *The rate of convergence of Nesterov's accelerated
  forward-backward method is actually faster than `1/k^2`*, SIAM J. Optim. 26 (2016), 1824–1834,
  DOI `10.1137/15M1046095`.
* Z. Opial, *Weak convergence of the sequence of successive approximations for nonexpansive
  mappings*, Bull. Amer. Math. Soc. 73 (1967), 591–597, DOI `10.1090/s0002-9904-1967-11761-0`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, DOI `10.1007/978-3-319-48311-5`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### 1. Continuity from Tangent Bounds, Anchor Expansion, and Iterate Boundedness -/

section AnchorAndBoundedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any function `f : H → ℝ` admitting upper quadratic and lower linear tangent bounds at each
point is continuous on `H`. -/
theorem continuous_of_smooth_convex {f : H → ℝ} {g : H → H} {L : ℝ}
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set C₁ := ‖g x₀‖ + 1
  set C₂ := |L| / 2 + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  set δ := min (ε / (2 * C₁)) (Real.sqrt (ε / (2 * C₂)))
  have hδ : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw
  rw [Real.dist_eq]
  have hup : f w - f x₀ ≤ C₁ * ‖w - x₀‖ + C₂ * ‖w - x₀‖ ^ 2 := by
    have hsm := hsmooth x₀ w
    have hcs := real_inner_le_norm (g x₀) (w - x₀)
    have hL : L / 2 * ‖w - x₀‖ ^ 2 ≤ C₂ * ‖w - x₀‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      dsimp only [C₂]; linarith [le_abs_self L]
    have hg : ‖g x₀‖ * ‖w - x₀‖ ≤ C₁ * ‖w - x₀‖ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) (norm_nonneg _)
    linarith
  have hlow : f x₀ - f w ≤ C₁ * ‖w - x₀‖ := by
    have hcv := hf_conv x₀ w
    have hcs : -⟪g x₀, w - x₀⟫_ℝ ≤ ‖g x₀‖ * ‖w - x₀‖ := by
      have h1 := abs_real_inner_le_norm (g x₀) (w - x₀)
      linarith [(abs_le.1 h1).1]
    have hg : ‖g x₀‖ * ‖w - x₀‖ ≤ C₁ * ‖w - x₀‖ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) (norm_nonneg _)
    linarith
  have habs : |f w - f x₀| ≤ C₁ * ‖w - x₀‖ + C₂ * ‖w - x₀‖ ^ 2 :=
    abs_le.2 ⟨by linarith [ mul_nonneg hC₂.le (sq_nonneg ‖w - x₀‖) ], hup⟩
  have hd1 : ‖w - x₀‖ < ε / (2 * C₁) := lt_of_lt_of_le hw (min_le_left _ _)
  have hd2 : ‖w - x₀‖ < Real.sqrt (ε / (2 * C₂)) := lt_of_lt_of_le hw (min_le_right _ _)
  have hterm1 : C₁ * ‖w - x₀‖ < ε / 2 := by
    have hm := (lt_div_iff₀ (by positivity : 0 < 2 * C₁)).1 hd1
    linarith
  have hterm2 : C₂ * ‖w - x₀‖ ^ 2 < ε / 2 := by
    have hsq : ‖w - x₀‖ ^ 2 < ε / (2 * C₂) := by
      have hp := pow_lt_pow_left₀ hd2 (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hp
    have hm := (lt_div_iff₀ (by positivity : 0 < 2 * C₂)).1 hsq
    linarith
  linarith

/-- **Exact anchor squared-norm expansion**: for `1 < α` and `m : ℕ`,
`(α - 1) * ‖afbAnchor α x (m + 1) - xStar‖^2 =
  dampedNormDiffSeq α (fun k ↦ ‖x k - xStar‖^2) m +
    (m^2 / (α - 1) + m) * ‖x (m + 1) - x m‖^2`. -/
theorem afbAnchor_norm_sub_sq_eq {α : ℝ} (hα : 1 < α) (x : ℕ → H) (xStar : H) (m : ℕ) :
    (α - 1) * ‖afbAnchor α x (m + 1) - xStar‖ ^ 2 =
      dampedNormDiffSeq α (fun k ↦ ‖x k - xStar‖ ^ 2) m +
        ((m : ℝ) ^ 2 / (α - 1) + (m : ℝ)) * ‖x (m + 1) - x m‖ ^ 2 := by
  have hα_pos : 0 < α - 1 := by linarith
  have hα_ne : α - 1 ≠ 0 := hα_pos.ne'
  have hsub : afbAnchor α x (m + 1) - xStar =
      (x (m + 1) - xStar) + ((m : ℝ) / (α - 1)) • (x (m + 1) - x m) := by
    rw [afbAnchor_succ]; abel
  have hpol : 2 * ⟪x (m + 1) - xStar, x (m + 1) - x m⟫_ℝ =
      ‖x (m + 1) - xStar‖ ^ 2 - ‖x m - xStar‖ ^ 2 + ‖x (m + 1) - x m‖ ^ 2 := by
    have hdiff : x m - xStar = (x (m + 1) - xStar) - (x (m + 1) - x m) := by abel
    have hexp := norm_sub_sq_real (x (m + 1) - xStar) (x (m + 1) - x m)
    rw [← hdiff] at hexp
    linarith
  rw [hsub, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg m) hα_pos.le), mul_pow,
    dampedNormDiffSeq_def]
  have hid : (α - 1) * (‖x (m + 1) - xStar‖ ^ 2 +
      2 * (((m : ℝ) / (α - 1)) * ⟪x (m + 1) - xStar, x (m + 1) - x m⟫_ℝ) +
      ((m : ℝ) / (α - 1)) ^ 2 * ‖x (m + 1) - x m‖ ^ 2) =
      (m : ℝ) * (2 * ⟪x (m + 1) - xStar, x (m + 1) - x m⟫_ℝ) +
        (α - 1) * ‖x (m + 1) - xStar‖ ^ 2 +
        ((m : ℝ) ^ 2 / (α - 1)) * ‖x (m + 1) - x m‖ ^ 2 := by
    field_simp [hα_ne]; ring
  rw [hid, hpol]
  ring

variable [CompleteSpace H]

/-- Uniform norm boundedness of `x k - xStar` for `3 < α` and `∑ k * ‖e_k‖ < ∞`. -/
theorem bdd_norm_sub_of_isInexactAFBSeq {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    ∃ Mx : ℝ, 0 ≤ Mx ∧ ∀ k : ℕ, ‖x k - xStar‖ ≤ Mx := by
  have hα1 : 0 < α - 1 := by linarith
  set Bz := ‖x 0 - xStar‖ + ∑' j : ℕ, (2 * (s : ℝ) / (α - 1)) * ((j : ℝ) + α - 1) * ‖e j‖
  have hBz : ∀ k : ℕ, ‖afbAnchor α x k - xStar‖ ≤ Bz :=
    norm_afbAnchor_sub_le_tsum hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL htraj hxStar
      hxStar_min herr
  have hBz_nn : 0 ≤ Bz := (norm_nonneg _).trans (hBz 0)
  obtain ⟨⟨Mv, hMv_nn, hMv⟩, _⟩ := bdd_and_summable_vel_sq_inexact hψ hlsc hconv hs hα hsmooth
    hf_conv hsL htraj hxStar hxStar_min herr
  refine ⟨Bz + Mv / (α - 1), add_nonneg hBz_nn (div_nonneg hMv_nn hα1.le), fun k ↦ ?_⟩
  cases k with
  | zero =>
    have hz0 := hBz 0
    rw [afbAnchor_zero] at hz0
    linarith [div_nonneg hMv_nn hα1.le]
  | succ m =>
    have hrel : x (m + 1) - xStar =
        (afbAnchor α x (m + 1) - xStar) - ((m : ℝ) / (α - 1)) • (x (m + 1) - x m) := by
      rw [afbAnchor_succ]; abel
    have htri : ‖x (m + 1) - xStar‖ ≤
        ‖afbAnchor α x (m + 1) - xStar‖ + ‖((m : ℝ) / (α - 1)) • (x (m + 1) - x m)‖ := by
      conv_lhs => rw [hrel]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg m) hα1.le), div_mul_eq_mul_div]
      at htri
    have hv_div : ((m : ℝ) * ‖x (m + 1) - x m‖) / (α - 1) ≤ Mv / (α - 1) :=
      div_le_div_of_nonneg_right (hMv m) hα1.le
    linarith [hBz (m + 1)]

end AnchorAndBoundedness

/-! ### 2. Anchor and Iterate Distance Limits and Opial Weak Convergence -/

section WeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise damped second-difference inequality for squared iterate distances `‖x k - xStar‖^2`.
-/
private lemma damped_second_diff_norm_sq_le {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α Mx : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 1 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (hMx : ∀ k : ℕ, ‖x k - xStar‖ ≤ Mx) (m : ℕ) :
    ((m : ℝ) + α) * (‖x (m + 2) - xStar‖ ^ 2 - ‖x (m + 1) - xStar‖ ^ 2) -
        (m : ℝ) * (‖x (m + 1) - xStar‖ ^ 2 - ‖x m - xStar‖ ^ 2) ≤
      2 * ((m : ℝ) + α) * ‖x (m + 1) - x m‖ ^ 2 +
        2 * (s : ℝ) * Mx * ((((m + 1 : ℕ) : ℝ) + α - 1) * ‖e (m + 1)‖) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  let h : ℕ → ℝ := fun k ↦ ‖x k - xStar‖ ^ 2
  have hstep := two_mul_compositeObj_inexactProxGradStep_sub_le hψ hlsc hconv hs hsmooth hf_conv
    hsL (y (m + 1)) (e (m + 1)) hxStar
  rw [← htraj.x_succ (m + 1)] at hstep
  have hθ_nn : 0 ≤ 2 * (s : ℝ) *
      (TauCeti.compositeObj f ψ (x (m + 2)) - TauCeti.compositeObj f ψ xStar) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (hxStar_min (x (m + 2))
      (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj (m + 1))))
  have he_cs : ⟪e (m + 1), x (m + 2) - xStar⟫_ℝ ≤ ‖e (m + 1)‖ * Mx :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hMx (m + 2)) (norm_nonneg _))
  set β : ℝ := (m : ℝ) / ((m : ℝ) + α)
  have hmα_pos : 0 < (m : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hβ_nn : 0 ≤ β := div_nonneg (Nat.cast_nonneg m) hmα_pos.le
  have hβ_le1 : β ≤ 1 := (div_le_one hmα_pos).2 (by linarith)
  have hy_sub : y (m + 1) - xStar = (x (m + 1) - xStar) + β • (x (m + 1) - x m) := by
    rw [htraj.y_succ m]; abel
  have hpol : 2 * ⟪x (m + 1) - xStar, x (m + 1) - x m⟫_ℝ =
      h (m + 1) - h m + ‖x (m + 1) - x m‖ ^ 2 := by
    dsimp only [h]
    have h1 : x m - xStar = (x (m + 1) - xStar) - (x (m + 1) - x m) := by abel
    have hexp := norm_sub_sq_real (x (m + 1) - xStar) (x (m + 1) - x m)
    rw [← h1] at hexp; linarith
  have hy_sq : ‖y (m + 1) - xStar‖ ^ 2 ≤
      h (m + 1) + β * (h (m + 1) - h m) + 2 * ‖x (m + 1) - x m‖ ^ 2 := by
    rw [hy_sub, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hβ_nn, mul_pow]
    have h2inner : 2 * (β * ⟪x (m + 1) - xStar, x (m + 1) - x m⟫_ℝ) =
        β * (2 * ⟪x (m + 1) - xStar, x (m + 1) - x m⟫_ℝ) := by ring
    rw [h2inner, hpol]
    have hβ2 : β + β ^ 2 ≤ 2 := by nlinarith
    dsimp only [h]
    nlinarith [sq_nonneg ‖x (m + 1) - x m‖]
  have hh2 : h (m + 2) - h (m + 1) ≤
      β * (h (m + 1) - h m) + 2 * ‖x (m + 1) - x m‖ ^ 2 +
        2 * (s : ℝ) * (‖e (m + 1)‖ * Mx) := by
    dsimp only [h] at hy_sq ⊢
    linarith [mul_le_mul_of_nonneg_left he_cs (by positivity : (0 : ℝ) ≤ 2 * s)]
  have hmul := mul_le_mul_of_nonneg_left hh2 hmα_pos.le
  have hβ_mul : ((m : ℝ) + α) * (β * (h (m + 1) - h m)) = (m : ℝ) * (h (m + 1) - h m) := by
    dsimp only [β]; field_simp [hmα_pos.ne']
  have he_mul : ((m : ℝ) + α) * (2 * (s : ℝ) * (‖e (m + 1)‖ * Mx)) =
      2 * (s : ℝ) * Mx * ((((m + 1 : ℕ) : ℝ) + α - 1) * ‖e (m + 1)‖) := by
    push_cast; ring
  dsimp only [h] at hmul hβ_mul
  linarith

/-- **Existence and equality of anchor and iterate distance limits**: for `3 < α`, `0 < s`,
`s * L ≤ 1`, `∑ k * ‖e_k‖ < ∞`, and every minimizer `xStar ∈ argmin Θ`, both
`‖afbAnchor α x k - xStar‖` and `‖x k - xStar‖` converge to a common nonnegative limit `ℓ`. -/
theorem exists_tendsto_anchor_and_iter_norm_sub {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      Tendsto (fun k ↦ ‖afbAnchor α x k - xStar‖) atTop (𝓝 ℓ) ∧
      Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 ℓ) := by
  have hα1 : 0 < α - 1 := by linarith
  obtain ⟨Mx, hMx_nn, hMx⟩ := bdd_norm_sub_of_isInexactAFBSeq hψ hlsc hconv hs hα hsmooth
    hf_conv hsL htraj hxStar hxStar_min herr
  obtain ⟨⟨Mv, hMv_nn, hMv⟩, hvel_sum⟩ := bdd_and_summable_vel_sq_inexact hψ hlsc hconv hs hα
    hsmooth hf_conv hsL htraj hxStar hxStar_min herr
  have hvel_tend := tendsto_mul_norm_sub_succ_zero hψ hlsc hconv hs hα hsmooth hf_conv hsL htraj
    hxStar hxStar_min herr
  let h : ℕ → ℝ := fun k ↦ ‖x k - xStar‖ ^ 2
  let rem : ℕ → ℝ := fun m ↦ ((m : ℝ) ^ 2 / (α - 1) + (m : ℝ)) * ‖x (m + 1) - x m‖ ^ 2
  have hrem_le : ∀ m : ℕ, rem m ≤
      (1 / (α - 1) + 1) * ((m : ℝ) * ‖x (m + 1) - x m‖) ^ 2 := fun m ↦ by
    dsimp only [rem]
    have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      cases m with
      | zero => simp
      | succ j =>
        have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        nlinarith
    have hc : (m : ℝ) ^ 2 / (α - 1) + (m : ℝ) ≤ (1 / (α - 1) + 1) * (m : ℝ) ^ 2 := by
      have h1 : (1 / (α - 1) + 1) * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 / (α - 1) + (m : ℝ) ^ 2 := by ring
      linarith
    calc ((m : ℝ) ^ 2 / (α - 1) + (m : ℝ)) * ‖x (m + 1) - x m‖ ^ 2
        ≤ ((1 / (α - 1) + 1) * (m : ℝ) ^ 2) * ‖x (m + 1) - x m‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = (1 / (α - 1) + 1) * ((m : ℝ) * ‖x (m + 1) - x m‖) ^ 2 := by ring
  have hδ_bdd : ∀ m : ℕ,
      -((1 / (α - 1) + 1) * Mv ^ 2) ≤ dampedNormDiffSeq α h m := fun m ↦ by
    have hexp := afbAnchor_norm_sub_sq_eq (by linarith : 1 < α) x xStar m
    have hz_nn : 0 ≤ (α - 1) * ‖afbAnchor α x (m + 1) - xStar‖ ^ 2 :=
      mul_nonneg hα1.le (sq_nonneg _)
    have hr_mv : rem m ≤ (1 / (α - 1) + 1) * Mv ^ 2 :=
      (hrem_le m).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (hMv m) 2) (by positivity))
    dsimp only [h, rem] at hexp hr_mv ⊢
    linarith
  let ξ : ℕ → ℝ := fun m ↦
    2 * ((m : ℝ) + α) * ‖x (m + 1) - x m‖ ^ 2 +
      2 * (s : ℝ) * Mx * ((((m + 1 : ℕ) : ℝ) + α - 1) * ‖e (m + 1)‖)
  have hξ_nn : ∀ m : ℕ, 0 ≤ ξ m := fun m ↦ by
    dsimp only [ξ]
    have hm1 : 0 ≤ ((m + 1 : ℕ) : ℝ) + α - 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
    have hm0 : 0 ≤ (m : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) m]
    positivity
  have hξ_sum : Summable ξ := by
    have hv_part : Summable fun m : ℕ ↦ 2 * ((m : ℝ) + α) * ‖x (m + 1) - x m‖ ^ 2 := by
      have hsh : Summable fun j : ℕ ↦
          2 * (((j + 1 : ℕ) : ℝ) + α) * ‖x (j + 2) - x (j + 1)‖ ^ 2 := by
        refine Summable.of_nonneg_of_le
          (fun j ↦ mul_nonneg (mul_nonneg zero_le_two (by positivity)) (sq_nonneg _))
          (fun j ↦ ?_) (((summable_nat_add_iff 1).2 hvel_sum).mul_left (2 * (1 + α)))
        have hle : ((j + 1 : ℕ) : ℝ) + α ≤ (1 + α) * ((j + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        calc 2 * (((j + 1 : ℕ) : ℝ) + α) * ‖x (j + 2) - x (j + 1)‖ ^ 2
            ≤ 2 * ((1 + α) * ((j + 1 : ℕ) : ℝ)) * ‖x (j + 2) - x (j + 1)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two) (sq_nonneg _)
          _ = (2 * (1 + α)) * (((j + 1 : ℕ) : ℝ) * ‖x (j + 2) - x (j + 1)‖ ^ 2) := by ring
      exact (summable_nat_add_iff 1).1 hsh
    have he_part : Summable fun m : ℕ ↦
        2 * (s : ℝ) * Mx * ((((m + 1 : ℕ) : ℝ) + α - 1) * ‖e (m + 1)‖) :=
      ((summable_nat_add_iff 1).2
        ((summable_add_sub_one_mul_norm_iff (by linarith : 1 < α)).2 herr)).mul_left
        (2 * (s : ℝ) * Mx)
    exact hv_part.add he_part
  have hdiff_le : ∀ m : ℕ,
      ((m : ℝ) + α) * (h (m + 2) - h (m + 1)) - (m : ℝ) * (h (m + 1) - h m) ≤ ξ m := fun m ↦
    damped_second_diff_norm_sq_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL htraj
      hxStar hxStar_min hMx m
  obtain ⟨L_δ, _, hδ_tend⟩ := exists_tendsto_dampedNormDiffSeq hδ_bdd hξ_nn hξ_sum hdiff_le
  have hrem_tend : Tendsto rem atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ mul_nonneg (by positivity) (sq_nonneg _)) hrem_le ?_
    have hsq0 := hvel_tend.pow 2
    have hm := hsq0.const_mul (1 / (α - 1) + 1)
    simpa using hm
  have hz_sq_succ : Tendsto (fun m : ℕ ↦ ‖afbAnchor α x (m + 1) - xStar‖ ^ 2)
      atTop (𝓝 (L_δ / (α - 1))) := by
    have hsum := hδ_tend.add hrem_tend
    rw [add_zero] at hsum
    have hdiv := hsum.div_const (α - 1)
    refine hdiv.congr fun m ↦ ?_
    have hexp := afbAnchor_norm_sub_sq_eq (by linarith : 1 < α) x xStar m
    dsimp only [h, rem] at hexp ⊢
    rw [div_eq_iff hα1.ne', ← hexp]
    ring
  have hL_nn : 0 ≤ L_δ / (α - 1) :=
    ge_of_tendsto' hz_sq_succ fun _ ↦ sq_nonneg _
  set ℓ := Real.sqrt (L_δ / (α - 1))
  have hz_norm_succ : Tendsto (fun m : ℕ ↦ ‖afbAnchor α x (m + 1) - xStar‖) atTop (𝓝 ℓ) := by
    have hsq := (Real.continuous_sqrt.tendsto (L_δ / (α - 1))).comp hz_sq_succ
    exact hsq.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)
  have hz_norm : Tendsto (fun k : ℕ ↦ ‖afbAnchor α x k - xStar‖) atTop (𝓝 ℓ) :=
    (tendsto_add_atTop_iff_nat 1).1 hz_norm_succ
  have hzx_diff : Tendsto (fun m : ℕ ↦
      ‖x (m + 1) - xStar‖ - ‖afbAnchor α x (m + 1) - xStar‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ ↦ ((m : ℝ) * ‖x (m + 1) - x m‖) / (α - 1))
      (fun m ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have hsub : (x (m + 1) - xStar) - (afbAnchor α x (m + 1) - xStar) =
          -(((m : ℝ) / (α - 1)) • (x (m + 1) - x m)) := by
        rw [afbAnchor_succ]; module
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg m) hα1.le),
        div_mul_eq_mul_div]
    · simpa only [zero_div] using hvel_tend.div_const (α - 1)
  have hx_norm_succ : Tendsto (fun m : ℕ ↦ ‖x (m + 1) - xStar‖) atTop (𝓝 ℓ) := by
    simpa only [sub_add_cancel, zero_add] using hzx_diff.add hz_norm_succ
  exact ⟨ℓ, Real.sqrt_nonneg _, hz_norm, (tendsto_add_atTop_iff_nat 1).1 hx_norm_succ⟩

/-- **Weak iterate convergence of inexact accelerated forward-backward splitting**: if `3 < α`,
`0 < s`, `s * L ≤ 1`, `∑ k * ‖e_k‖ < ∞`, and the composite minimizer set
`S = {z | ψ z ≠ ⊤ ∧ ∀ w, ψ w ≠ ⊤ → Θ z ≤ Θ w}` is nonempty, then `(x_k)` converges weakly in `H`
to a unique minimizer `xInf ∈ S`, while `k^2 * (Θ(x_k) - Θ(xInf)) → 0` and
`k * ‖x_{k+1} - x_k‖ → 0`. -/
theorem tendsto_toWeakSpace_isInexactAFBSeq {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e)
    (hS : {z : H | ψ z ≠ ⊤ ∧
      ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ z ≤ TauCeti.compositeObj f ψ w}.Nonempty)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    ∃ xInf : H, (ψ xInf ≠ ⊤ ∧
        ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xInf ≤ TauCeti.compositeObj f ψ w) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xInf)) ∧
      (∀ z : H, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) →
        z = xInf) ∧
      Tendsto (fun k : ℕ ↦
        (k : ℝ) ^ 2 * (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xInf))
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  set S : Set H := {z : H | ψ z ≠ ⊤ ∧
    ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ z ≤ TauCeti.compositeObj f ψ w}
  obtain ⟨z₀, hz₀_dom, hz₀_min⟩ := hS
  have hf_cont : Continuous f := continuous_of_smooth_convex hsmooth hf_conv
  have hf_cvx : ConvexOn ℝ univ f := TauCeti.convexOn_univ_of_forall_add_inner_le hf_conv
  have hval_tend : Tendsto (fun n : ℕ ↦ TauCeti.compositeObj f ψ (x n)) atTop
      (𝓝 (TauCeti.compositeObj f ψ z₀)) := by
    have hfast := tendsto_mul_sq_compositeObj_sub_zero hψ hlsc hconv hs hα hsmooth hf_conv hsL
      htraj hz₀_dom hz₀_min herr
    have hsub0 : Tendsto (fun m : ℕ ↦
        TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ z₀) atTop (𝓝 0) := by
      refine squeeze_zero (fun m ↦ sub_nonneg.2 (hz₀_min (x (m + 1))
          (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m)))
        (fun m ↦ ?_) (hfast.comp (tendsto_add_atTop_nat 1))
      have hm1 : 1 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      exact le_mul_of_one_le_left (sub_nonneg.2 (hz₀_min (x (m + 1))
        (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m))) hm1
    have hsucc : Tendsto (fun m : ℕ ↦ TauCeti.compositeObj f ψ (x (m + 1))) atTop
        (𝓝 (TauCeti.compositeObj f ψ z₀)) := by
      simpa only [sub_add_cancel, zero_add] using
        hsub0.add (tendsto_const_nhds (x := TauCeti.compositeObj f ψ z₀))
    exact (tendsto_add_atTop_iff_nat 1).1 hsucc
  have hnorm : ∀ z ∈ S, ∃ ℓ : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 ℓ) := by
    rintro z ⟨hz_dom, hz_min⟩
    obtain ⟨ℓ, _, _, hℓ⟩ := exists_tendsto_anchor_and_iter_norm_sub hψ hlsc hconv hs hα hsmooth
      hf_conv hsL htraj hz_dom hz_min herr
    exact ⟨ℓ, hℓ⟩
  have hcluster : ∀ (φ : ℕ → ℕ) (xBar : H), StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H xBar)) →
        xBar ∈ S := by
    intro φ xBar hφ_mono hweak
    let φ' : ℕ → ℕ := fun n ↦ φ (n + 1)
    have hdom_seq : ∀ n : ℕ, ψ (x (φ' n)) ≠ ⊤ := fun n ↦ by
      have hpos : 1 ≤ φ (n + 1) := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
        (hφ_mono (Nat.zero_lt_succ n)))
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
      dsimp only [φ']
      rw [hm]
      exact apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m
    have hval_sub : Tendsto (fun n ↦ TauCeti.compositeObj f ψ (x (φ' n))) atTop
        (𝓝 (TauCeti.compositeObj f ψ z₀)) :=
      hval_tend.comp (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
    have hweak_sub : Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ' n))) atTop
        (𝓝 (toWeakSpace ℝ H xBar)) := hweak.comp (tendsto_add_atTop_nat 1)
    obtain ⟨hxBar_dom, _, _, hxBar_min⟩ :=
      mem_minimizers_compositeObj_of_tendsto_toWeakSpace hf_cont hf_cvx hψ hlsc hconv hz₀_dom
        hz₀_min hdom_seq hval_sub hweak_sub
    exact ⟨hxBar_dom, hxBar_min⟩
  obtain ⟨xInf, hxInf_S, hw, huniq⟩ :=
    exists_unique_tendsto_toWeakSpace_hilbert (S := S) ⟨z₀, hz₀_dom, hz₀_min⟩ hnorm hcluster
  have hval_rate := tendsto_mul_sq_compositeObj_sub_zero hψ hlsc hconv hs hα hsmooth hf_conv hsL
    htraj hxInf_S.1 hxInf_S.2 herr
  have hvel_rate := tendsto_mul_norm_sub_succ_zero hψ hlsc hconv hs hα hsmooth hf_conv hsL htraj
    hxInf_S.1 hxInf_S.2 herr
  exact ⟨xInf, hxInf_S, hw, huniq, hval_rate, hvel_rate⟩

/-- **Exact accelerated forward-backward weak convergence and little-`o` rates** (`e = 0`, `3 < α`).
-/
theorem tendsto_toWeakSpace_afb_exact {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y 0)
    (hS : {z : H | ψ z ≠ ⊤ ∧
      ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ z ≤ TauCeti.compositeObj f ψ w}.Nonempty) :
    ∃ xInf : H, (ψ xInf ≠ ⊤ ∧
        ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xInf ≤ TauCeti.compositeObj f ψ w) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xInf)) ∧
      (∀ z : H, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) →
        z = xInf) ∧
      Tendsto (fun k : ℕ ↦
        (k : ℝ) ^ 2 * (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xInf))
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
  tendsto_toWeakSpace_isInexactAFBSeq hψ hlsc hconv hs hα hsmooth hf_conv hsL htraj hS (by simp)

end WeakConvergence

/-- **Finite-dimensional norm convergence of inexact accelerated forward-backward splitting**
(`3 < α`, `∑ k * ‖e_k‖ < ∞`). -/
theorem tendsto_norm_isInexactAFBSeq_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} {g : H → H} {ψ : H → EReal} {s : ℝ≥0} {L α : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e)
    (hS : {z : H | ψ z ≠ ⊤ ∧
      ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ z ≤ TauCeti.compositeObj f ψ w}.Nonempty)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    ∃ xInf : H, (ψ xInf ≠ ⊤ ∧
        ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xInf ≤ TauCeti.compositeObj f ψ w) ∧
      Tendsto x atTop (𝓝 xInf) ∧
      Tendsto (fun k : ℕ ↦
        (k : ℝ) ^ 2 * (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xInf))
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  obtain ⟨xInf, hxInf_S, hw, _, hval, hvel⟩ :=
    tendsto_toWeakSpace_isInexactAFBSeq hψ hlsc hconv hs hα hsmooth hf_conv hsL htraj hS herr
  exact ⟨xInf, hxInf_S, tendsto_norm_of_tendsto_toWeakSpace_finiteDimensional hw, hval, hvel⟩

end PaperLib.Optimization

end
