/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AcceleratedForwardBackward.InexactLyapunovEnergy
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Optimization.FirstOrder.AcceleratedForwardBackward.QuasiFejerOpial
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Velocity Energy Dissipation and Faster-Than-Inverse-Square Convergence Rates

Building on `PaperLib.Optimization.FirstOrder.AcceleratedForwardBackward.InexactLyapunovEnergy`,
this module establishes the weighted squared-velocity summability, the `o(1 / k^2)` objective
value rate, the `o(1 / k)` velocity rate, and the logarithmic `liminf` refinements for exact and
inexact accelerated forward-backward splitting above the critical damping threshold `α > 3`:

1. **Kinetic-potential recurrence and weighted velocity summability**:
   `PaperLib.Optimization.compositeObj_add_vel_sq_le`, exact velocity series bound
   `PaperLib.Optimization.tsum_mul_norm_sub_sq_le_afb_exact` (with blow-up as `α → 3⁺` in
   `PaperLib.Optimization.tendsto_vel_prefactor_nhdsGT_three`), and inexact velocity boundedness
   and summability `PaperLib.Optimization.bdd_and_summable_vel_sq_inexact`.
2. **Combined kinetic-potential vanishing and little-`o` convergence rates**:
   `PaperLib.Optimization.tendsto_combined_kinetic_potential_zero`,
   `PaperLib.Optimization.tendsto_mul_sq_compositeObj_sub_zero`,
   `PaperLib.Optimization.isLittleO_compositeObj_sub_inv_sq`,
   `PaperLib.Optimization.tendsto_mul_norm_sub_succ_zero`, and
   `PaperLib.Optimization.isLittleO_sub_succ_inv`.
3. **Logarithmic `liminf` refinements**:
   `PaperLib.Optimization.liminf_mul_sq_log_compositeObj_sub_eq_zero`,
   `PaperLib.Optimization.liminf_mul_sq_log_norm_sub_sq_eq_zero`, and
   `PaperLib.Optimization.liminf_mul_sqrt_log_norm_sub_eq_zero`.

## Main results

* `PaperLib.Optimization.compositeObj_add_vel_sq_le`,
  `PaperLib.Optimization.tsum_mul_norm_sub_sq_le_afb_exact`,
  `PaperLib.Optimization.tendsto_vel_prefactor_nhdsGT_three`,
  `PaperLib.Optimization.bdd_and_summable_vel_sq_inexact`.
* `PaperLib.Optimization.tendsto_combined_kinetic_potential_zero`,
  `PaperLib.Optimization.tendsto_mul_sq_compositeObj_sub_zero`,
  `PaperLib.Optimization.isLittleO_compositeObj_sub_inv_sq`,
  `PaperLib.Optimization.tendsto_mul_norm_sub_succ_zero`,
  `PaperLib.Optimization.isLittleO_sub_succ_inv`.
* `PaperLib.Optimization.liminf_mul_sq_log_compositeObj_sub_eq_zero`,
  `PaperLib.Optimization.liminf_mul_sq_log_norm_sub_sq_eq_zero`,
  `PaperLib.Optimization.liminf_mul_sqrt_log_norm_sub_eq_zero`.

## References

* H. Attouch and J. Peypouquet, *The rate of convergence of Nesterov's accelerated
  forward-backward method is actually faster than `1/k^2`*, SIAM J. Optim. 26 (2016), 1824–1834,
  DOI `10.1137/15M1046095`.
* A. Chambolle and Ch. Dossal, *On the convergence of the iterates of the "Fast Iterative
  Shrinkage/Thresholding Algorithm"*, J. Optim. Theory Appl. 166 (2015), 968–982,
  DOI `10.1007/s10957-015-0746-4`.
* A. Beck and M. Teboulle, *A Fast Iterative Shrinkage-Thresholding Algorithm for Linear Inverse
  Problems*, SIAM J. Imaging Sci. 2 (2009), 183–202, DOI `10.1137/080716542`.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017, DOI `10.1137/1.9781611974997`.
-/

public section

noncomputable section

open Asymptotics Filter Function Metric Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### 1. Kinetic-Potential Recurrence and Weighted Squared-Velocity Summability -/

section VelocitySummability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-step perturbed kinetic-potential recurrence**: for `0 < s`, `s * L ≤ 1`, `1 < α`, and
`m : ℕ` (representing `k = m + 1 ≥ 1`),
`(Θ(x_{m+2}) - Θ(xStar)) + ‖x_{m+2} - x_{m+1}‖^2 / (2 * s) ≤
  (Θ(x_{m+1}) - Θ(xStar)) + (m / (m + α))^2 * (‖x_{m+1} - x_m‖^2 / (2 * s)) +
    ‖e_{m+1}‖ * ‖x_{m+2} - x_{m+1}‖`. -/
theorem compositeObj_add_vel_sq_le {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 1 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) (xStar : H) (m : ℕ) :
    (TauCeti.compositeObj f ψ (x (m + 2)) - TauCeti.compositeObj f ψ xStar) +
        ‖x (m + 2) - x (m + 1)‖ ^ 2 / (2 * (s : ℝ)) ≤
      (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) +
        ((m : ℝ) / ((m : ℝ) + α)) ^ 2 * (‖x (m + 1) - x m‖ ^ 2 / (2 * (s : ℝ))) +
        ‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖ := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have h2s : 0 < 2 * (s : ℝ) := by positivity
  have hmα : 0 ≤ (m : ℝ) / ((m : ℝ) + α) :=
    div_nonneg (Nat.cast_nonneg m) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hdom : ψ (x (m + 1)) ≠ ⊤ :=
    apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m
  have hstep := two_mul_compositeObj_inexactProxGradStep_sub_le hψ hlsc hconv hs hsmooth hf_conv
    hsL (y (m + 1)) (e (m + 1)) hdom
  rw [← htraj.x_succ (m + 1)] at hstep
  have hy_diff : y (m + 1) - x (m + 1) = ((m : ℝ) / ((m : ℝ) + α)) • (x (m + 1) - x m) := by
    rw [htraj.y_succ m]; abel
  have hy_norm : ‖y (m + 1) - x (m + 1)‖ ^ 2 =
      ((m : ℝ) / ((m : ℝ) + α)) ^ 2 * ‖x (m + 1) - x m‖ ^ 2 := by
    rw [hy_diff, norm_smul, Real.norm_of_nonneg hmα, mul_pow]
  rw [hy_norm] at hstep
  have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (e (m + 1)) (x (m + 2) - x (m + 1)))
    h2s.le
  have hdiv := (div_le_div_iff_of_pos_right h2s).2 (by linarith :
    2 * (s : ℝ) * (TauCeti.compositeObj f ψ (x (m + 2)) - TauCeti.compositeObj f ψ xStar) +
        ‖x (m + 2) - x (m + 1)‖ ^ 2 ≤
      2 * (s : ℝ) * (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) +
        ((m : ℝ) / ((m : ℝ) + α)) ^ 2 * ‖x (m + 1) - x m‖ ^ 2 +
        2 * (s : ℝ) * (‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖))
  have hl : (2 * (s : ℝ) * (TauCeti.compositeObj f ψ (x (m + 2)) -
        TauCeti.compositeObj f ψ xStar) + ‖x (m + 2) - x (m + 1)‖ ^ 2) / (2 * (s : ℝ)) =
      (TauCeti.compositeObj f ψ (x (m + 2)) - TauCeti.compositeObj f ψ xStar) +
        ‖x (m + 2) - x (m + 1)‖ ^ 2 / (2 * (s : ℝ)) := by field_simp [hs'.ne']
  have hr : (2 * (s : ℝ) * (TauCeti.compositeObj f ψ (x (m + 1)) -
        TauCeti.compositeObj f ψ xStar) +
        ((m : ℝ) / ((m : ℝ) + α)) ^ 2 * ‖x (m + 1) - x m‖ ^ 2 +
        2 * (s : ℝ) * (‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖)) / (2 * (s : ℝ)) =
      (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) +
        ((m : ℝ) / ((m : ℝ) + α)) ^ 2 * (‖x (m + 1) - x m‖ ^ 2 / (2 * (s : ℝ))) +
        ‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖ := by field_simp [hs'.ne']
  rwa [hl, hr] at hdiv

/-- Finite-horizon telescoped velocity inequality (`K : ℕ`, `2 ≤ α`):
`K^2 * d_K + 2 * ∑_{m < K} (m + 1) * d_{m + 1} ≤
  θ_1 + 3 * ∑_{m < K} (m + 1) * θ_{m + 1} +
    ∑_{m < K} (m + 2)^2 * ‖e_{m + 1}‖ * ‖x_{m+2} - x_{m+1}‖`. -/
private lemma vel_sq_sum_range_le {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 2 ≤ α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H}
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (K : ℕ) :
    (K : ℝ) ^ 2 * (‖x (K + 1) - x K‖ ^ 2 / (2 * (s : ℝ))) +
        2 * ∑ m ∈ Finset.range K,
          ((m + 1 : ℕ) : ℝ) * (‖x (m + 2) - x (m + 1)‖ ^ 2 / (2 * (s : ℝ))) ≤
      (TauCeti.compositeObj f ψ (x 1) - TauCeti.compositeObj f ψ xStar) +
        3 * ∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) *
          (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) +
        ∑ m ∈ Finset.range K,
          (((m + 2 : ℕ) : ℝ) ^ 2 * ‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  let θ : ℕ → ℝ := fun k ↦ TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖ ^ 2 / (2 * (s : ℝ))
  have hθ_nn : ∀ m : ℕ, 0 ≤ θ (m + 1) := fun m ↦
    sub_nonneg.2 (hxStar_min (x (m + 1))
      (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m))
  have hd_nn : ∀ k : ℕ, 0 ≤ d k := fun _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  suffices hstrong :
      (K : ℝ) ^ 2 * d K + ((K + 1 : ℕ) : ℝ) ^ 2 * θ (K + 1) +
          2 * ∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) * d (m + 1) ≤
        θ 1 + 3 * ∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) * θ (m + 1) +
          ∑ m ∈ Finset.range K,
            (((m + 2 : ℕ) : ℝ) ^ 2 * ‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖) by
    have hdrop : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * θ (K + 1) :=
      mul_nonneg (sq_nonneg _) (hθ_nn K)
    dsimp only [θ, d] at hstrong hdrop ⊢
    linarith
  induction K with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
    have hrec := compositeObj_add_vel_sq_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
      htraj xStar m
    change θ (m + 2) + d (m + 1) ≤
      θ (m + 1) + ((m : ℝ) / ((m : ℝ) + α)) ^ 2 * d m + ‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖
      at hrec
    set m2 : ℝ := ((m + 2 : ℕ) : ℝ)
    have hm2_eq : m2 = (m : ℝ) + 2 := by dsimp only [m2]; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_left hrec (sq_nonneg m2)
    have hrat_le : m2 ^ 2 * (((m : ℝ) / ((m : ℝ) + α)) ^ 2 * d m) ≤ (m : ℝ) ^ 2 * d m := by
      have hden_pos : 0 < (m : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hfrac_le : m2 / ((m : ℝ) + α) ≤ 1 := by
        rw [div_le_one hden_pos, hm2_eq]; linarith
      have hsq_le : (m2 / ((m : ℝ) + α)) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ m2 / ((m : ℝ) + α) := div_nonneg (by positivity) hden_pos.le
        nlinarith
      have hid : m2 ^ 2 * (((m : ℝ) / ((m : ℝ) + α)) ^ 2 * d m) =
          (m2 / ((m : ℝ) + α)) ^ 2 * ((m : ℝ) ^ 2 * d m) := by
        field_simp [hden_pos.ne']
      rw [hid]
      exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (hd_nn m)) hsq_le
    have hd_expand : ((m + 1 : ℕ) : ℝ) ^ 2 * d (m + 1) +
        2 * (((m + 1 : ℕ) : ℝ) * d (m + 1)) ≤ m2 ^ 2 * d (m + 1) := by
      have h1 : m2 ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2 - 2 * ((m + 1 : ℕ) : ℝ) = 1 := by
        rw [hm2_eq]; push_cast; ring
      nlinarith [hd_nn (m + 1)]
    have hθ_expand : m2 ^ 2 * θ (m + 1) - ((m + 1 : ℕ) : ℝ) ^ 2 * θ (m + 1) ≤
        3 * (((m + 1 : ℕ) : ℝ) * θ (m + 1)) := by
      have h1 : 3 * ((m + 1 : ℕ) : ℝ) - (m2 ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) = (m : ℝ) := by
        rw [hm2_eq]; push_cast; ring
      nlinarith [hθ_nn m, Nat.cast_nonneg (α := ℝ) m]
    linarith

/-- **Exact weighted squared-velocity summability**: for `e = 0` and `3 < α`,
`∑_{k=0}^∞ k * ‖x_{k+1} - x_k‖^2 ≤ α * (3 * α - 5) * 𝓔_α(1) / (2 * (α - 1) * (α - 3)) ≤
  α * (3 * α - 5) * ‖x 0 - xStar‖^2 / (2 * (α - 3))`. -/
theorem tsum_mul_norm_sub_sq_le_afb_exact {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y 0) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w) :
    Summable (fun k : ℕ ↦ (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2) ∧
      (∑' k : ℕ, (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2) ≤
        (α * (3 * α - 5) * afbLyapunovEnergy f ψ s α x xStar 1) /
          (2 * (α - 1) * (α - 3)) ∧
      (α * (3 * α - 5) * afbLyapunovEnergy f ψ s α x xStar 1) /
          (2 * (α - 1) * (α - 3)) ≤
        (α * (3 * α - 5) * ‖x 0 - xStar‖ ^ 2) / (2 * (α - 3)) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hα1 : 0 < α - 1 := by linarith
  have hα3 : 0 < α - 3 := by linarith
  have h3α5 : 0 < 3 * α - 5 := by linarith
  set E1 := afbLyapunovEnergy f ψ s α x xStar 1
  have hE1_nn : 0 ≤ E1 := afbLyapunovEnergy_nonneg hψ hlsc hconv hs (by linarith) htraj
    hxStar_min le_rfl
  have hθ1 : TauCeti.compositeObj f ψ (x 1) - TauCeti.compositeObj f ψ xStar ≤
      E1 / (2 * (s : ℝ) * (α - 1)) := by
    have h1 := (compositeObj_sub_le_afb_exact hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
      htraj hxStar hxStar_min (k := 1) le_rfl).1
    have hid : ((α - 1) * E1) / (2 * (s : ℝ) * ((1 : ℝ) + α - 2) ^ 2) =
        E1 / (2 * (s : ℝ) * (α - 1)) := by
      rw [show (1 : ℝ) + α - 2 = α - 1 by ring]
      field_simp [hs'.ne', hα1.ne']
    rwa [Nat.cast_one, hid] at h1
  obtain ⟨hθ_sum, hθ_tsum, _⟩ := tsum_mul_compositeObj_sub_le_afb_exact hψ hlsc hconv hs hα
    hsmooth hf_conv hsL htraj hxStar hxStar_min
  set term : ℕ → ℝ := fun k ↦ (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2
  have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  set B := (α * (3 * α - 5) * E1) / (2 * (α - 1) * (α - 3))
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, term k ≤ B := fun N ↦ by
    cases N with
    | zero =>
      rw [Finset.sum_range_zero]
      exact div_nonneg (mul_nonneg (by positivity) hE1_nn) (by positivity)
    | succ K =>
      rw [Finset.sum_range_succ']
      have ht0 : term 0 = 0 := by simp [term]
      rw [ht0, add_zero]
      have hv := vel_sq_sum_range_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL htraj
        hxStar_min K
      simp only [Pi.zero_apply, norm_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        at hv
      have hθ_fin : ∑ m ∈ Finset.range K,
          ((m + 1 : ℕ) : ℝ) *
            (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) ≤
          ((α - 1) * E1) / (2 * (s : ℝ) * (α - 3)) := by
        have hsh : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) *
            (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
          (summable_nat_add_iff 1).2 hθ_sum
        have hle1 := hsh.sum_le_tsum (Finset.range K) fun m _ ↦
          mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hxStar_min (x (m + 1))
            (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m)))
        have hsplit := hθ_sum.sum_add_tsum_nat_add 1
        rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add] at hsplit
        exact (hle1.trans_eq hsplit).trans hθ_tsum
      have hdrop_K : 0 ≤ (K : ℝ) ^ 2 * (‖x (K + 1) - x K‖ ^ 2 / (2 * (s : ℝ))) :=
        mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (by positivity))
      have hlhs : 2 * ∑ m ∈ Finset.range K,
          ((m + 1 : ℕ) : ℝ) * (‖x (m + 2) - x (m + 1)‖ ^ 2 / (2 * (s : ℝ))) =
          (∑ m ∈ Finset.range K, term (m + 1)) / (s : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [term]
        field_simp [hs'.ne']
      have hrhs_bound : (∑ m ∈ Finset.range K, term (m + 1)) / (s : ℝ) ≤
          E1 / (2 * (s : ℝ) * (α - 1)) + 3 * (((α - 1) * E1) / (2 * (s : ℝ) * (α - 3))) := by
        linarith
      have hmul_s := (div_le_iff₀ hs').1 hrhs_bound
      have halg : (E1 / (2 * (s : ℝ) * (α - 1)) +
          3 * (((α - 1) * E1) / (2 * (s : ℝ) * (α - 3)))) * (s : ℝ) = B := by
        dsimp only [B]
        field_simp [hs'.ne', hα1.ne', hα3.ne']; ring
      rwa [halg] at hmul_s
  have hsum : Summable term := summable_of_sum_range_le hterm_nn hpart
  have hE1_le : E1 ≤ (α - 1) * ‖x 0 - xStar‖ ^ 2 := by
    simpa [E1] using afbLyapunovEnergy_one_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
      htraj hxStar
  refine ⟨hsum, hsum.tsum_le_of_sum_range_le hpart, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hE1_le (by positivity : 0 ≤ α * (3 * α - 5))
  nlinarith

/-- Divergence of the velocity series prefactor `α * (3 * α - 5) / (2 * (α - 3))` to `+∞` as
`α → 3⁺`. -/
theorem tendsto_vel_prefactor_nhdsGT_three :
    Tendsto (fun α : ℝ ↦ α * (3 * α - 5) / (2 * (α - 3))) (𝓝[>] 3) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right 3 (by positivity : 0 < 6 / max M 1))]
    with α hα
  have hα3 : 0 < α - 3 := sub_pos.2 hα.1
  have hnum : 12 ≤ α * (3 * α - 5) := by nlinarith [hα.1]
  have hden : 2 * (α - 3) ≤ 12 / max M 1 := by
    have hlt := hα.2
    linarith [show 2 * (3 + 6 / max M 1 - 3) = 12 / max M 1 by ring]
  have h1 : max M 1 ≤ 12 / (2 * (α - 3)) := by
    rw [le_div_iff₀ (by positivity)]
    have hm := (le_div_iff₀ hpos).1 hden
    linarith
  have h2 : 12 / (2 * (α - 3)) ≤ α * (3 * α - 5) / (2 * (α - 3)) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  exact (le_max_left M 1).trans (h1.trans h2)

/-- **Inexact velocity boundedness and weighted squared-velocity summability**: for `3 < α` and
`∑ k * ‖e_k‖ < ∞`, `sup_k k * ‖x_{k+1} - x_k‖ < ∞` and `Summable (fun k ↦ k * ‖x_{k+1} - x_k‖^2)`.
-/
theorem bdd_and_summable_vel_sq_inexact {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    (∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ k : ℕ, (k : ℝ) * ‖x (k + 1) - x k‖ ≤ Mv) ∧
      Summable fun k : ℕ ↦ (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2 := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have h2s_pos : 0 < 2 * (s : ℝ) := by positivity
  have hsq2s_pos : 0 < Real.sqrt (2 * (s : ℝ)) := Real.sqrt_pos.2 h2s_pos
  have hθ_sum := summable_mul_compositeObj_sub_inexact hψ hlsc hconv hs hα hsmooth hf_conv hsL
    htraj hxStar hxStar_min herr
  have hθ_nn : ∀ k : ℕ, 0 ≤ (k : ℝ) *
      (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) := fun k ↦ by
    cases k with
    | zero => simp
    | succ m =>
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hxStar_min (x (m + 1))
        (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m)))
  have hθ1_nn : 0 ≤ TauCeti.compositeObj f ψ (x 1) - TauCeti.compositeObj f ψ xStar :=
    sub_nonneg.2 (hxStar_min (x 1)
      (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj 0))
  set C₀ := (TauCeti.compositeObj f ψ (x 1) - TauCeti.compositeObj f ψ xStar) +
    3 * ∑' k : ℕ, (k : ℝ) * (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar)
  have hC₀_nn : 0 ≤ C₀ := add_nonneg hθ1_nn (mul_nonneg (by norm_num) (tsum_nonneg hθ_nn))
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * ‖x (k + 1) - x k‖ / Real.sqrt (2 * (s : ℝ))
  let lam : ℕ → ℝ := fun j ↦ 4 * Real.sqrt (2 * (s : ℝ)) * ((j : ℝ) * ‖e j‖)
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun _ ↦ div_nonneg (by positivity) hsq2s_pos.le
  have hlam_nn : ∀ j : ℕ, 0 ≤ lam j := fun _ ↦ by dsimp only [lam]; positivity
  have hlam_sum : Summable lam := herr.mul_left (4 * Real.sqrt (2 * (s : ℝ)))
  have herr_term_le : ∀ m : ℕ,
      ((m + 2 : ℕ) : ℝ) ^ 2 * ‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖ ≤
        lam (m + 1) * a (m + 1) := fun m ↦ by
    have hm_sq : ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm_sq (norm_nonneg (e (m + 1))))
      (norm_nonneg (x (m + 2) - x (m + 1)))
    have hid : 4 * ((m + 1 : ℕ) : ℝ) ^ 2 * ‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖ =
        lam (m + 1) * a (m + 1) := by
      dsimp only [lam, a]
      field_simp [hsq2s_pos.ne']
    rwa [hid] at hmul
  have hbase : ∀ K : ℕ, a K ^ 2 +
      2 * ∑ m ∈ Finset.range K,
        ((m + 1 : ℕ) : ℝ) * (‖x (m + 2) - x (m + 1)‖ ^ 2 / (2 * (s : ℝ))) ≤
      C₀ + ∑ j ∈ Finset.Icc 1 K, lam j * a j := fun K ↦ by
    have hv := vel_sq_sum_range_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL htraj
      hxStar_min K
    have ha_sq : a K ^ 2 = (K : ℝ) ^ 2 * (‖x (K + 1) - x K‖ ^ 2 / (2 * (s : ℝ))) := by
      dsimp only [a]
      rw [div_pow, mul_pow, Real.sq_sqrt h2s_pos.le, mul_div_assoc]
    have hθ_part : ∑ m ∈ Finset.range K,
        ((m + 1 : ℕ) : ℝ) *
          (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) ≤
        ∑' k : ℕ, (k : ℝ) *
          (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) := by
      have hsh : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) *
          (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
        (summable_nat_add_iff 1).2 hθ_sum
      have h1 := hsh.sum_le_tsum (Finset.range K) fun m _ ↦ hθ_nn (m + 1)
      have hsplit := hθ_sum.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add] at hsplit
      exact h1.trans_eq hsplit
    have herr_part : ∑ m ∈ Finset.range K,
        (((m + 2 : ℕ) : ℝ) ^ 2 * ‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖) ≤
        ∑ j ∈ Finset.Icc 1 K, lam j * a j := by
      have hIco : Finset.Icc 1 K = Finset.Ico (0 + 1) (K + 1) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco, ← Finset.sum_Ico_add' (fun j ↦ lam j * a j) 0 K 1, ← Finset.range_eq_Ico]
      exact Finset.sum_le_sum fun m _ ↦ herr_term_le m
    rw [ha_sq]
    dsimp only [C₀]
    linarith
  have ha_gron : ∀ k : ℕ, a k ≤ Real.sqrt C₀ + ∑' j : ℕ, lam j := by
    refine quad_gronwall_le_tsum_of_sq_le_add_sum (Real.sqrt_nonneg C₀) ha_nn hlam_nn hlam_sum
      (by simp [a, Real.sqrt_nonneg]) fun K _ ↦ ?_
    have hb := hbase K
    have hnn_sum : 0 ≤ 2 * ∑ m ∈ Finset.range K,
        ((m + 1 : ℕ) : ℝ) * (‖x (m + 2) - x (m + 1)‖ ^ 2 / (2 * (s : ℝ))) :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) h2s_pos.le))
    rw [Real.sq_sqrt hC₀_nn]
    linarith
  set A_inf := Real.sqrt C₀ + ∑' j : ℕ, lam j
  have hA_nn : 0 ≤ A_inf := (ha_nn 0).trans (ha_gron 0)
  refine ⟨⟨Real.sqrt (2 * (s : ℝ)) * A_inf, mul_nonneg hsq2s_pos.le hA_nn, fun k ↦ ?_⟩, ?_⟩
  · have hk := ha_gron k
    dsimp only [a] at hk
    have hm := (div_le_iff₀ hsq2s_pos).1 hk
    linarith
  · set term : ℕ → ℝ := fun k ↦ (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2
    have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    refine summable_of_sum_range_le hterm_nn
      (c := (s : ℝ) * (C₀ + A_inf * ∑' j : ℕ, lam j)) fun N ↦ ?_
    cases N with
    | zero =>
      rw [Finset.sum_range_zero]
      exact mul_nonneg hs'.le (add_nonneg hC₀_nn (mul_nonneg hA_nn (tsum_nonneg hlam_nn)))
    | succ K =>
      rw [Finset.sum_range_succ']
      have ht0 : term 0 = 0 := by simp [term]
      rw [ht0, add_zero]
      have hb := hbase K
      have hsum_lam : ∑ j ∈ Finset.Icc 1 K, lam j * a j ≤ A_inf * ∑' j : ℕ, lam j := by
        calc ∑ j ∈ Finset.Icc 1 K, lam j * a j
            ≤ ∑ j ∈ Finset.Icc 1 K, lam j * A_inf :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ha_gron j) (hlam_nn j)
          _ = (∑ j ∈ Finset.Icc 1 K, lam j) * A_inf := (Finset.sum_mul _ _ A_inf).symm
          _ ≤ (∑' j : ℕ, lam j) * A_inf :=
              mul_le_mul_of_nonneg_right (hlam_sum.sum_le_tsum _ fun j _ ↦ hlam_nn j) hA_nn
          _ = A_inf * ∑' j : ℕ, lam j := mul_comm _ _
      have hlhs : 2 * ∑ m ∈ Finset.range K,
          ((m + 1 : ℕ) : ℝ) * (‖x (m + 2) - x (m + 1)‖ ^ 2 / (2 * (s : ℝ))) =
          (∑ m ∈ Finset.range K, term (m + 1)) / (s : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [term]
        field_simp [hs'.ne']
      have hdiv_le : (∑ m ∈ Finset.range K, term (m + 1)) / (s : ℝ) ≤
          C₀ + A_inf * ∑' j : ℕ, lam j := by
        linarith [sq_nonneg (a K)]
      have hm := (div_le_iff₀ hs').1 hdiv_le
      linarith

end VelocitySummability

/-! ### 2. Combined Kinetic-Potential Vanishing, Little-`o` Rates, and Logarithmic Liminf -/

section LittleORates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Combined kinetic-potential vanishing**: for `3 < α` and `∑ k * ‖e_k‖ < ∞`, both
`(k^2 / (2 * s)) * ‖x_{k+1} - x_k‖^2 + (k + 1)^2 * (Θ(x_{k+1}) - Θ(xStar))`
and `k^2 * ‖x_{k+1} - x_k‖^2 + (k + 1)^2 * (Θ(x_{k+1}) - Θ(xStar))` converge to `0` as `k → ∞`. -/
theorem tendsto_combined_kinetic_potential_zero {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    Tendsto (fun k : ℕ ↦
        (k : ℝ) ^ 2 * (‖x (k + 1) - x k‖ ^ 2 / (2 * (s : ℝ))) +
          ((k : ℝ) + 1) ^ 2 *
            (TauCeti.compositeObj f ψ (x (k + 1)) - TauCeti.compositeObj f ψ xStar))
      atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦
          (k : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 +
            ((k : ℝ) + 1) ^ 2 *
              (TauCeti.compositeObj f ψ (x (k + 1)) - TauCeti.compositeObj f ψ xStar))
        atTop (𝓝 0) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hθ_sum := summable_mul_compositeObj_sub_inexact hψ hlsc hconv hs hα hsmooth hf_conv hsL
    htraj hxStar hxStar_min herr
  obtain ⟨⟨Mv, hMv_nn, hMv⟩, hvel_sum⟩ := bdd_and_summable_vel_sq_inexact hψ hlsc hconv hs hα
    hsmooth hf_conv hsL htraj hxStar hxStar_min herr
  let θ : ℕ → ℝ := fun k ↦ TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖ ^ 2 / (2 * (s : ℝ))
  have hθ_nn : ∀ m : ℕ, 0 ≤ θ (m + 1) := fun m ↦
    sub_nonneg.2 (hxStar_min (x (m + 1))
      (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m))
  have hd_nn : ∀ k : ℕ, 0 ≤ d k := fun _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  let W : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 * d k + ((k : ℝ) + 1) ^ 2 * θ (k + 1)
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := fun k ↦
    add_nonneg (mul_nonneg (sq_nonneg _) (hd_nn k)) (mul_nonneg (sq_nonneg _) (hθ_nn k))
  let η : ℕ → ℝ := fun m ↦
    2 * (((m + 2 : ℕ) : ℝ) * θ (m + 2)) + Mv * (((m + 1 : ℕ) : ℝ) * ‖e (m + 1)‖)
  have hη_nn : ∀ m : ℕ, 0 ≤ η m := fun m ↦
    add_nonneg (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (hθ_nn (m + 1))))
      (mul_nonneg hMv_nn (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
  have hη_sum : Summable η :=
    (((summable_nat_add_iff 2).2 hθ_sum).mul_left 2).add
      (((summable_nat_add_iff 1).2 herr).mul_left Mv)
  have hW_step : ∀ m : ℕ, W (m + 1) - W m ≤ η m := fun m ↦ by
    have hrec := compositeObj_add_vel_sq_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
      htraj xStar m
    change θ (m + 2) + d (m + 1) ≤
      θ (m + 1) + ((m : ℝ) / ((m : ℝ) + α)) ^ 2 * d m + ‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖
      at hrec
    set m1 : ℝ := ((m + 1 : ℕ) : ℝ)
    have hm1_eq : m1 = (m : ℝ) + 1 := by dsimp only [m1]; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_left hrec (sq_nonneg m1)
    have hrat_le : m1 ^ 2 * (((m : ℝ) / ((m : ℝ) + α)) ^ 2 * d m) ≤ (m : ℝ) ^ 2 * d m := by
      have hden_pos : 0 < (m : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hfrac_le : m1 / ((m : ℝ) + α) ≤ 1 := by
        rw [div_le_one hden_pos, hm1_eq]; linarith
      have hsq_le : (m1 / ((m : ℝ) + α)) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ m1 / ((m : ℝ) + α) := div_nonneg (by positivity) hden_pos.le
        nlinarith
      have hid : m1 ^ 2 * (((m : ℝ) / ((m : ℝ) + α)) ^ 2 * d m) =
          (m1 / ((m : ℝ) + α)) ^ 2 * ((m : ℝ) ^ 2 * d m) := by
        field_simp [hden_pos.ne']
      rw [hid]
      exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (hd_nn m)) hsq_le
    have herr_le : m1 ^ 2 * (‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖) ≤
        Mv * (m1 * ‖e (m + 1)‖) := by
      have hv := hMv (m + 1)
      have hm_e := mul_le_mul_of_nonneg_left hv (mul_nonneg (Nat.cast_nonneg (m + 1))
        (norm_nonneg (e (m + 1))))
      dsimp only [m1] at hm_e ⊢
      have hid1 : ((m + 1 : ℕ) : ℝ) * ‖e (m + 1)‖ *
          (((m + 1 : ℕ) : ℝ) * ‖x (m + 2) - x (m + 1)‖) =
          ((m + 1 : ℕ) : ℝ) ^ 2 * (‖e (m + 1)‖ * ‖x (m + 2) - x (m + 1)‖) := by ring
      have hid2 : ((m + 1 : ℕ) : ℝ) * ‖e (m + 1)‖ * Mv =
          Mv * (((m + 1 : ℕ) : ℝ) * ‖e (m + 1)‖) := by ring
      linarith
    have hθ_inc : (m1 + 1) ^ 2 * θ (m + 2) - m1 ^ 2 * θ (m + 2) ≤
        2 * (((m + 2 : ℕ) : ℝ) * θ (m + 2)) := by
      have hm2_eq : ((m + 2 : ℕ) : ℝ) = m1 + 1 := by dsimp only [m1]; push_cast; ring
      rw [hm2_eq]
      nlinarith [hθ_nn (m + 1)]
    rw [mul_add, mul_add, mul_add] at hmul
    have hW_eq : W (m + 1) - W m =
        m1 ^ 2 * d (m + 1) + (m1 + 1) ^ 2 * θ (m + 2) -
          ((m : ℝ) ^ 2 * d m + m1 ^ 2 * θ (m + 1)) := by
      dsimp only [W, m1]; push_cast; ring
    have hη_eq : η m = 2 * (((m + 2 : ℕ) : ℝ) * θ (m + 2)) + Mv * (m1 * ‖e (m + 1)‖) := rfl
    rw [hW_eq, hη_eq]
    linarith
  obtain ⟨_, L_lim, _, hW_tend⟩ := exists_tendsto_of_succ_sub_le_summable hW_nn hη_nn hη_sum hW_step
  have hW_div_sum : Summable fun k : ℕ ↦ W k / (k : ℝ) := by
    have hshift : Summable fun m : ℕ ↦ W (m + 1) / ((m + 1 : ℕ) : ℝ) := by
      have hmaj : Summable fun m : ℕ ↦
          (1 / (2 * (s : ℝ))) * (((m + 1 : ℕ) : ℝ) * ‖x (m + 2) - x (m + 1)‖ ^ 2) +
            4 * (((m + 2 : ℕ) : ℝ) * θ (m + 2)) :=
        (((summable_nat_add_iff 1).2 hvel_sum).mul_left (1 / (2 * (s : ℝ)))).add
          (((summable_nat_add_iff 2).2 hθ_sum).mul_left 4)
      refine Summable.of_nonneg_of_le (fun m ↦ div_nonneg (hW_nn (m + 1)) (Nat.cast_nonneg _))
        (fun m ↦ ?_) hmaj
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      dsimp only [W, d]
      rw [add_div]
      have h1 : ((m + 1 : ℕ) : ℝ) ^ 2 * (‖x (m + 2) - x (m + 1)‖ ^ 2 / (2 * (s : ℝ))) /
          ((m + 1 : ℕ) : ℝ) =
          (1 / (2 * (s : ℝ))) * (((m + 1 : ℕ) : ℝ) * ‖x (m + 2) - x (m + 1)‖ ^ 2) := by
        field_simp [hs'.ne', hm1_pos.ne']
      have h2 : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * θ (m + 2) / ((m + 1 : ℕ) : ℝ) ≤
          4 * (((m + 2 : ℕ) : ℝ) * θ (m + 2)) := by
        rw [div_le_iff₀ hm1_pos]
        have hle_sq : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            4 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hm_θ := mul_le_mul_of_nonneg_right hle_sq (hθ_nn (m + 1))
        linarith [show 4 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * θ (m + 2) =
          4 * (((m + 2 : ℕ) : ℝ) * θ (m + 2)) * ((m + 1 : ℕ) : ℝ) by ring]
      rw [h1]
      linarith
    exact (summable_nat_add_iff 1).1 hshift
  have hW_zero : Tendsto W atTop (𝓝 0) :=
    (tendsto_zero_of_tendsto_of_summable_div_nat hW_nn hW_tend hW_div_sum).2
  have hd_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * d k) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ mul_nonneg (sq_nonneg _) (hd_nn k))
      (fun k ↦ le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hθ_nn k))) hW_zero
  have hθ_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * θ (k + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ mul_nonneg (sq_nonneg _) (hθ_nn k))
      (fun k ↦ le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (hd_nn k))) hW_zero
  have hv_unscaled : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) := by
    have hm := hd_zero.const_mul (2 * (s : ℝ))
    rw [mul_zero] at hm
    refine hm.congr fun k ↦ ?_
    dsimp only [d]; field_simp [hs'.ne']
  exact ⟨hW_zero, by simpa only [add_zero] using hv_unscaled.add hθ_zero⟩

/-- **Faster-than-inverse-square objective value rate (`k^2 * (Θ(x_k) - Θ(xStar)) → 0`)**: holds
for all `3 < α` and `∑ k * ‖e_k‖ < ∞`. -/
theorem tendsto_mul_sq_compositeObj_sub_zero {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    Tendsto (fun k : ℕ ↦
        (k : ℝ) ^ 2 * (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar))
      atTop (𝓝 0) := by
  have hcomb := (tendsto_combined_kinetic_potential_zero hψ hlsc hconv hs hα hsmooth hf_conv hsL
    htraj hxStar hxStar_min herr).2
  have hsucc : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 *
      (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hxStar_min (x (m + 1))
        (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m)))) (fun m ↦ ?_) hcomb
    simp only [Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (tendsto_add_atTop_iff_nat 1).1 hsucc

/-- Little-`o` asymptotic formulation `(Θ(x_k) - Θ(xStar)) =o[atTop] (1 / k^2)` (`3 < α`). -/
theorem isLittleO_compositeObj_sub_inv_sq {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    (fun k : ℕ ↦ TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) =o[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  have htend := tendsto_mul_sq_compositeObj_sub_zero hψ hlsc hconv hs hα hsmooth hf_conv hsL
    htraj hxStar hxStar_min herr
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (Iio_mem_nhds hc))
  refine eventually_atTop.2 ⟨max N 1, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hθ_nn : 0 ≤ TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar :=
    sub_nonneg.2 (hxStar_min (x (m + 1))
      (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m))
  have hk_sq_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hθ_nn, Real.norm_of_nonneg (by positivity)]
  have hlt : ((m + 1 : ℕ) : ℝ) ^ 2 *
      (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) < c :=
    hN (m + 1) hkN
  have hdiv := (lt_div_iff₀ hk_sq_pos).2 (by linarith :
    (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) *
      ((m + 1 : ℕ) : ℝ) ^ 2 < c)
  linarith [show c / ((m + 1 : ℕ) : ℝ) ^ 2 = c * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) by ring]

/-- **Faster-than-inverse-linear velocity rate (`k * ‖x_{k+1} - x_k‖ → 0`)**: holds for all
`3 < α` and `∑ k * ‖e_k‖ < ∞`. -/
theorem tendsto_mul_norm_sub_succ_zero {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hcomb := (tendsto_combined_kinetic_potential_zero hψ hlsc hconv hs hα hsmooth hf_conv hsL
    htraj hxStar hxStar_min herr).2
  have hsq : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k ↦ le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
        (sub_nonneg.2 (hxStar_min (x (k + 1))
          (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj k))))) hcomb
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _))]

/-- Little-`o` asymptotic formulation `(x_{k+1} - x_k) =o[atTop] (1 / k)` (`3 < α`). -/
theorem isLittleO_sub_succ_inv {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    (fun k : ℕ ↦ x (k + 1) - x k) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  have htend := tendsto_mul_norm_sub_succ_zero hψ hlsc hconv hs hα hsmooth hf_conv hsL htraj
    hxStar hxStar_min herr
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (Iio_mem_nhds hc))
  refine eventually_atTop.2 ⟨max N 1, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  rw [Real.norm_of_nonneg (by positivity)]
  have hlt : (k : ℝ) * ‖x (k + 1) - x k‖ < c := hN k hkN
  have hdiv := (lt_div_iff₀ hk_pos).2 (by linarith : ‖x (k + 1) - x k‖ * (k : ℝ) < c)
  linarith [show c / (k : ℝ) = c * (1 / (k : ℝ)) by ring]

/-- **Logarithmic `liminf` objective refinement**:
`liminf_{k → ∞} k^2 * log k * (Θ(x_k) - Θ(xStar)) = 0` (`3 < α`, `∑ k * ‖e_k‖ < ∞`). -/
theorem liminf_mul_sq_log_compositeObj_sub_eq_zero {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    Filter.liminf (fun k : ℕ ↦ (k : ℝ) ^ 2 * Real.log (k : ℝ) *
        (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar)) atTop = 0 := by
  have hθ_sum := summable_mul_compositeObj_sub_inexact hψ hlsc hconv hs hα hsmooth hf_conv hsL
    htraj hxStar hxStar_min herr
  let β : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 *
    (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar)
  have hβ_nn : ∀ k : ℕ, 0 ≤ β k := fun k ↦ by
    cases k with
    | zero => simp [β]
    | succ m =>
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hxStar_min (x (m + 1))
        (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m)))
  have hβ_div : Summable fun k : ℕ ↦ β k / (k : ℝ) := by
    refine hθ_sum.congr fun k ↦ ?_
    cases k with
    | zero => simp [β]
    | succ m =>
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [β]
      field_simp [hm_ne]
  have hlim := liminf_mul_log_eq_zero_of_summable_div hβ_nn hβ_div
  have heq : (fun k : ℕ ↦ (k : ℝ) ^ 2 * Real.log (k : ℝ) *
      (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar)) =
      (fun k : ℕ ↦ β k * Real.log (k : ℝ)) := by ext k; dsimp only [β]; ring
  rwa [heq]

/-- **Logarithmic `liminf` squared-velocity refinement**:
`liminf_{k → ∞} k^2 * log k * ‖x_{k+1} - x_k‖^2 = 0` (`3 < α`, `∑ k * ‖e_k‖ < ∞`). -/
theorem liminf_mul_sq_log_norm_sub_sq_eq_zero {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    Filter.liminf (fun k : ℕ ↦ (k : ℝ) ^ 2 * Real.log (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2)
      atTop = 0 := by
  have hv_sum := (bdd_and_summable_vel_sq_inexact hψ hlsc hconv hs hα hsmooth hf_conv hsL
    htraj hxStar hxStar_min herr).2
  let β : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2
  have hβ_nn : ∀ k : ℕ, 0 ≤ β k := fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hβ_div : Summable fun k : ℕ ↦ β k / (k : ℝ) := by
    refine hv_sum.congr fun k ↦ ?_
    cases k with
    | zero => simp [β]
    | succ m =>
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [β]
      field_simp [hm_ne]
  have hlim := liminf_mul_log_eq_zero_of_summable_div hβ_nn hβ_div
  have heq : (fun k : ℕ ↦ (k : ℝ) ^ 2 * Real.log (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2) =
      (fun k : ℕ ↦ β k * Real.log (k : ℝ)) := by ext k; dsimp only [β]; ring
  rwa [heq]

/-- **Logarithmic `liminf` velocity refinement**:
`liminf_{k → ∞} k * √(log k) * ‖x_{k+1} - x_k‖ = 0` (`3 < α`, `∑ k * ‖e_k‖ < ∞`). -/
theorem liminf_mul_sqrt_log_norm_sub_eq_zero {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    Filter.liminf (fun k : ℕ ↦ (k : ℝ) * Real.sqrt (Real.log (k : ℝ)) * ‖x (k + 1) - x k‖)
      atTop = 0 := by
  have hv_sum := (bdd_and_summable_vel_sq_inexact hψ hlsc hconv hs hα hsmooth hf_conv hsL
    htraj hxStar hxStar_min herr).2
  let β : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2
  have hβ_div : Summable fun k : ℕ ↦ β k / (k : ℝ) := by
    refine hv_sum.congr fun k ↦ ?_
    cases k with
    | zero => simp [β]
    | succ m =>
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [β]
      field_simp [hm_ne]
  rw [Filter.liminf_eq]
  set S : Set ℝ :=
    {a : ℝ | ∀ᶠ k : ℕ in atTop, a ≤ (k : ℝ) * Real.sqrt (Real.log (k : ℝ)) * ‖x (k + 1) - x k‖}
  have h0_mem : (0 : ℝ) ∈ S :=
    eventually_atTop.2 ⟨0, fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)) (norm_nonneg _)⟩
  have hle_zero : ∀ a ∈ S, a ≤ 0 := fun a ha ↦ by
    by_contra! ha_pos
    obtain ⟨N, hN⟩ := eventually_atTop.1 ha
    obtain ⟨k, hk_max, hlt⟩ := exists_ge_mul_log_lt_of_summable_div hβ_div
      (pow_pos ha_pos 2) (max N 1)
    have hkN : N ≤ k := le_trans (le_max_left N 1) hk_max
    have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk_max
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    have ha_le : a ≤ (k : ℝ) * Real.sqrt (Real.log (k : ℝ)) * ‖x (k + 1) - x k‖ := hN k hkN
    have hsq_ge : a ^ 2 ≤ β k * Real.log (k : ℝ) := by
      have hpow := pow_le_pow_left₀ ha_pos.le ha_le 2
      have hid : ((k : ℝ) * Real.sqrt (Real.log (k : ℝ)) * ‖x (k + 1) - x k‖) ^ 2 =
          β k * Real.log (k : ℝ) := by
        dsimp only [β]
        rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn]
        ring
      rwa [hid] at hpow
    linarith
  exact le_antisymm (csSup_le ⟨0, h0_mem⟩ hle_zero) (le_csSup ⟨0, hle_zero⟩ h0_mem)

end LittleORates

/-- Existence of a nonzero initial point on any nontrivial complete real Hilbert space whose
accelerated forward-backward iterates achieve `o(1 / k^2)` value decay and `o(1 / k)` velocity
decay. -/
theorem exists_ne_zero_tendsto_mul_sq_norm_sq_inexactAFBX {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (x₀ : H) (x y : ℕ → H), x₀ ≠ 0 ∧
      IsInexactAFBSeq (fun u ↦ u) 0 (1 / 2) 4 x y 0 ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (‖x k‖ ^ 2 / 2)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let x := inexactAFBX (fun u : H ↦ u) 0 (1 / 2) 4 0 x₀
  let y := inexactAFBY (fun u : H ↦ u) 0 (1 / 2) 4 0 x₀
  have htraj : IsInexactAFBSeq (fun u ↦ u) 0 (1 / 2) 4 x y 0 :=
    isInexactAFBSeq_inexactAFB (fun u ↦ u) 0 (1 / 2) 4 0 x₀
  let f : H → ℝ := fun u ↦ ‖u‖ ^ 2 / 2
  have hψ : TauCeti.IsProper (0 : H → EReal) :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩
  have hlsc : LowerSemicontinuous (0 : H → EReal) := lowerSemicontinuous_const
  have hconv : Convex ℝ {p : H × ℝ | (0 : EReal) ≤ p.2} := by
    have heq : {p : H × ℝ | (0 : EReal) ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by
      ext ⟨u, r⟩; simp
    rw [heq]; exact convex_univ.prod (convex_Ici 0)
  have hsmooth : ∀ u w : H, f w ≤ f u + ⟪u, w - u⟫_ℝ + (1 : ℝ) / 2 * ‖w - u‖ ^ 2 := fun u w ↦ by
    dsimp only [f]
    have hw_eq : w = u + (w - u) := by abel
    have hexp : ‖w‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, w - u⟫_ℝ + ‖w - u‖ ^ 2 := by
      conv_lhs => rw [hw_eq]
      exact norm_add_sq_real u (w - u)
    linarith
  have hf_conv : ∀ u z : H, f u + ⟪u, z - u⟫_ℝ ≤ f z := fun u z ↦ by
    dsimp only [f]
    have hz_eq : z = u + (z - u) := by abel
    have hexp : ‖z‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, z - u⟫_ℝ + ‖z - u‖ ^ 2 := by
      conv_lhs => rw [hz_eq]
      exact norm_add_sq_real u (z - u)
    linarith [sq_nonneg ‖z - u‖]
  have hs_pos : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hsL : ((1 / 2 : ℝ≥0) : ℝ) * 1 ≤ 1 := by norm_num
  have hmin : ∀ w : H, (0 : H → EReal) w ≠ ⊤ →
      TauCeti.compositeObj f 0 (0 : H) ≤ TauCeti.compositeObj f 0 w := fun w _ ↦ by
    simp only [TauCeti.compositeObj_zero_right, f, norm_zero, zero_pow two_ne_zero, zero_div]
    exact div_nonneg (sq_nonneg ‖w‖) zero_le_two
  have herr0 : Summable fun k : ℕ ↦ (k : ℝ) * ‖(0 : ℕ → H) k‖ := by simp
  have hval := tendsto_mul_sq_compositeObj_sub_zero (xStar := (0 : H)) hψ hlsc hconv hs_pos
    (by norm_num) hsmooth hf_conv hsL htraj EReal.zero_ne_top hmin herr0
  have hvel := tendsto_mul_norm_sub_succ_zero (xStar := (0 : H)) hψ hlsc hconv hs_pos
    (by norm_num) hsmooth hf_conv hsL htraj EReal.zero_ne_top hmin herr0
  simp only [TauCeti.compositeObj_zero_right, f, norm_zero, zero_pow two_ne_zero, zero_div,
    sub_zero] at hval
  exact ⟨x₀, x, y, hx₀, htraj, hval, hvel⟩

end PaperLib.Optimization

end
