/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.Complex.InnerFunction.Radial

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Stolz-Cone Limits and $C^1$ Angular Lifts on the Unit Circle

This module establishes the analytical preliminaries for the boundary rigidity step in
Sullivan's no-wandering-domains theorem:

1. A Montel-normality Stolz-cone (non-tangential) limit lemma for bounded holomorphic functions
   on the open unit disk $\mathbb{D}$: if $u$ has radial limit $w$ at $\xi \in \partial \mathbb{D}$
   and $z_n \to \xi$ inside a Stolz cone $\|z_n - \xi\| \le C(1 - \|z_n\|)$, then $u(z_n) \to w$.
2. Boundary derivative analysis for a $C^1$ orientation-preserving self-map $\varphi$ of
   $\overline{\mathbb{D}}$ mapping $\mathbb{D}$ into $\mathbb{D}$ and $\partial \mathbb{D}$
   bijectively onto $\partial \mathbb{D}$: strictly positive inward radial derivative (implying
   Stolz-cone approach of $\varphi(r\zeta)$ to $\varphi(\zeta)$) and strictly positive angular
   speed.
3. Existence of a strictly increasing, globally bi-Lipschitz $C^1$ angular lift
   $\Phi \colon \mathbb{R} \to \mathbb{R}$ satisfying
   $\varphi(e^{i\theta}) = e^{i\Phi(\theta)}$ and $\Phi(\theta + 2\pi) = \Phi(\theta) + 2\pi$,
   together with Lebesgue-null preservation under bi-Lipschitz preimages and periodic sets.

## Main declarations

* `PaperLib.Dynamics.tendsto_of_tendsto_radial_of_stolz`
* `PaperLib.Dynamics.exists_stolz_of_deriv_sphere`
* `PaperLib.Dynamics.exists_angular_lift`
* `PaperLib.Dynamics.volume_preimage_eq_zero_of_biLip`
* `PaperLib.Dynamics.volume_eq_zero_of_periodic_of_Ioc`
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace PaperLib.Dynamics

section StolzLift

/-! ### Step 1: Montel Stolz-cone lemma -/

/-- For `w ∈ ball 0 1` and `r ∈ (-1, 1)`, the Blaschke identity
`‖1 - r * w‖ ^ 2 - ‖w - r‖ ^ 2 = (1 - r ^ 2) * (1 - ‖w‖ ^ 2)`. -/
private lemma blaschke_norm_sq_sub {w : ℂ} {r : ℝ} :
    ‖(1 : ℂ) - (r : ℂ) * w‖ ^ 2 - ‖w - (r : ℂ)‖ ^ 2 = (1 - r ^ 2) * (1 - ‖w‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For `r ∈ [0, 1)` and `v ∈ ball 0 1`, `‖(v + r) / (1 + r * v)‖ < 1`. -/
private lemma diskAut_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {v : ℂ}
    (hv : v ∈ ball (0 : ℂ) 1) :
    (v + (r : ℂ)) / (1 + (r : ℂ) * v) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hv ⊢
  have hden_pos : 0 < ‖(1 : ℂ) + (r : ℂ) * v‖ := by
    have hrv : ‖(r : ℂ) * v‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      nlinarith [norm_nonneg v]
    have htri := norm_sub_norm_le (1 : ℂ) (-((r : ℂ) * v))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith
  have hdiff : ‖(1 : ℂ) + (r : ℂ) * v‖ ^ 2 - ‖v + (r : ℂ)‖ ^ 2 = (1 - r ^ 2) * (1 - ‖v‖ ^ 2) := by
    have h := blaschke_norm_sq_sub (w := v) (r := -r)
    simpa [neg_mul, sub_neg_eq_add] using h
  have hpos : 0 < (1 - r ^ 2) * (1 - ‖v‖ ^ 2) :=
    mul_pos (by nlinarith) (by nlinarith [norm_nonneg v])
  rw [norm_div, div_lt_one hden_pos]
  nlinarith [norm_nonneg (v + (r : ℂ)), norm_nonneg ((1 : ℂ) + (r : ℂ) * v)]

/-- **Stolz-cone (non-tangential) limit lemma via Montel's theorem**: if `u` is bounded holomorphic
on `ball 0 1`, has radial limit `w` at `ξ ∈ sphere 0 1`, and `z : ℕ → ℂ` approaches `ξ` inside a
Stolz cone `‖z n - ξ‖ ≤ C * (1 - ‖z n‖)`, then `u (z n) → w`. -/
theorem tendsto_of_tendsto_radial_of_stolz {u : ℂ → ℂ}
    (hu : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) u) {ξ w : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1)
    (hrad : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w))
    {C : ℝ} (hC : 0 ≤ C) {z : ℕ → ℂ} (hz_ball : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (hz_lim : Tendsto z atTop (𝓝 ξ))
    (hz_stolz : ∀ n, ‖z n - ξ‖ ≤ C * (1 - ‖z n‖)) :
    Tendsto (fun n ↦ u (z n)) atTop (𝓝 w) := by
  have hξ_norm : ‖ξ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hξ
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ_norm]; exact one_ne_zero)
  rcases hu with ⟨hu_diff, M, hM0, hM⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex_sub : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ε ≤ dist (u (z (σ k))) w := by
    have hrec : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (u (z n)) w := hfreq
    let σ : ℕ → ℕ := Nat.rec (hrec 0).choose fun _ prev ↦ (hrec (prev + 1)).choose
    have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
      change σ k < (hrec (σ k + 1)).choose
      exact Nat.lt_of_succ_le (hrec (σ k + 1)).choose_spec.1
    refine ⟨σ, hσ_mono, fun k ↦ ?_⟩
    cases k with
    | zero => exact (hrec 0).choose_spec.2
    | succ k => exact (hrec (σ k + 1)).choose_spec.2
  obtain ⟨σ, hσ_mono, hσ_far⟩ := hex_sub
  let y : ℕ → ℂ := fun k ↦ z (σ k)
  have hy_ball : ∀ k, y k ∈ ball (0 : ℂ) 1 := fun k ↦ hz_ball (σ k)
  have hy_lim : Tendsto y atTop (𝓝 ξ) := hz_lim.comp hσ_mono.tendsto_atTop
  have hy_stolz : ∀ k, ‖y k - ξ‖ ≤ C * (1 - ‖y k‖) := fun k ↦ hz_stolz (σ k)
  let r : ℕ → ℝ := fun k ↦ ‖y k‖
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k ↦ norm_nonneg _
  have hr_lt1 : ∀ k, r k < 1 := fun k ↦ by simpa [mem_ball_zero_iff] using hy_ball k
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    simpa [r, hξ_norm] using hy_lim.norm
  -- Möbius rescalings `T k v = ξ * (v + r k) / (1 + r k * v)` and preimages `v k`.
  let T : ℕ → ℂ → ℂ := fun k v ↦ ξ * ((v + (r k : ℂ)) / (1 + (r k : ℂ) * v))
  let v : ℕ → ℂ := fun k ↦ (y k / ξ - (r k : ℂ)) / (1 - (r k : ℂ) * (y k / ξ))
  have hT_ball : ∀ k, ∀ w' ∈ ball (0 : ℂ) 1, T k w' ∈ ball (0 : ℂ) 1 := by
    intro k w' hw'
    have h1 := diskAut_mem_ball (hr_nonneg k) (hr_lt1 k) hw'
    rw [mem_ball_zero_iff] at h1 ⊢
    rw [norm_mul, hξ_norm, one_mul]
    exact h1
  have hv_bound : ∃ ρ : ℝ, ρ < 1 ∧ ∀ k, ‖v k‖ ≤ ρ := by
    let ρ : ℝ := Real.sqrt (1 - 1 / (1 + C) ^ 2)
    have h1C : 1 ≤ 1 + C := by linarith
    have hinv_le1 : 1 / (1 + C) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hinv_pos : 0 < 1 / (1 + C) ^ 2 := by positivity
    have hρ_lt1 : ρ < 1 := by
      dsimp only [ρ]
      rw [Real.sqrt_lt' one_pos]
      linarith
    refine ⟨ρ, hρ_lt1, fun k ↦ ?_⟩
    set w0 : ℂ := y k / ξ
    have hw0_norm : ‖w0‖ = r k := by
      rw [norm_div, hξ_norm, div_one]
    have hden_le : ‖(1 : ℂ) - (r k : ℂ) * w0‖ ≤ (1 + C) * (1 - r k) := by
      have heq : (1 : ℂ) - (r k : ℂ) * w0 = (1 - (r k : ℂ)) + (r k : ℂ) * (1 - w0) := by ring
      rw [heq]
      have h1w : ‖(1 : ℂ) - w0‖ = ‖y k - ξ‖ := by
        have hsub : (1 : ℂ) - w0 = (ξ - y k) / ξ := by
          dsimp only [w0]; field_simp [hξ_ne]
        rw [hsub, norm_div, hξ_norm, div_one, norm_sub_rev]
      have h1r : ‖(1 : ℂ) - (r k : ℂ)‖ = 1 - r k := by
        rw [show (1 : ℂ) - (r k : ℂ) = ((1 - r k : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith [hr_lt1 k])]
      calc ‖(1 - (r k : ℂ)) + (r k : ℂ) * (1 - w0)‖
          ≤ ‖(1 : ℂ) - (r k : ℂ)‖ + ‖(r k : ℂ) * (1 - w0)‖ := norm_add_le _ _
        _ = (1 - r k) + r k * ‖y k - ξ‖ := by
            rw [h1r, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg k), h1w]
        _ ≤ (1 - r k) + 1 * (C * (1 - r k)) := by
            refine add_le_add (le_refl _) ?_
            have hle1 : r k * ‖y k - ξ‖ ≤ 1 * ‖y k - ξ‖ :=
              mul_le_mul_of_nonneg_right (hr_lt1 k).le (norm_nonneg _)
            exact hle1.trans (by simpa using hy_stolz k)
        _ = (1 + C) * (1 - r k) := by ring
    have hden_pos : 0 < ‖(1 : ℂ) - (r k : ℂ) * w0‖ := by
      have hrw : ‖(r k : ℂ) * w0‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg k), hw0_norm]
        nlinarith [hr_nonneg k, hr_lt1 k]
      have htri := norm_sub_norm_le (1 : ℂ) ((r k : ℂ) * w0)
      rw [norm_one] at htri
      linarith
    have hsq_diff : 1 - ‖v k‖ ^ 2 = (1 - r k ^ 2) ^ 2 / ‖(1 : ℂ) - (r k : ℂ) * w0‖ ^ 2 := by
      have hbl := blaschke_norm_sq_sub (w := w0) (r := r k)
      rw [hw0_norm] at hbl
      dsimp only [v]
      rw [norm_div, div_pow]
      have hdn2 : ‖(1 : ℂ) - (r k : ℂ) * w0‖ ^ 2 ≠ 0 := (pow_pos hden_pos 2).ne'
      rw [one_sub_div hdn2, hbl]
      ring
    have hlower : 1 / (1 + C) ^ 2 ≤ 1 - ‖v k‖ ^ 2 := by
      rw [hsq_diff, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1r_pos : 0 < 1 - r k := by linarith [hr_lt1 k]
      have h1r2_ge : 1 - r k ≤ 1 - r k ^ 2 := by nlinarith [hr_nonneg k, hr_lt1 k]
      have hden_sq : ‖(1 : ℂ) - (r k : ℂ) * w0‖ ^ 2 ≤ ((1 + C) * (1 - r k)) ^ 2 :=
        pow_le_pow_left₀ hden_pos.le hden_le 2
      have hnum_sq : (1 - r k) ^ 2 ≤ (1 - r k ^ 2) ^ 2 :=
        pow_le_pow_left₀ h1r_pos.le h1r2_ge 2
      nlinarith
    have hv_sq : ‖v k‖ ^ 2 ≤ 1 - 1 / (1 + C) ^ 2 := by linarith
    exact Real.le_sqrt_of_sq_le hv_sq
  obtain ⟨ρ, hρ_lt1, hv_le⟩ := hv_bound
  have hTv : ∀ k, T k (v k) = y k := by
    intro k
    set w0 : ℂ := y k / ξ
    have hw0_mul : ξ * w0 = y k := mul_div_cancel₀ (y k) hξ_ne
    have hden1 : (1 : ℂ) - (r k : ℂ) * w0 ≠ 0 := by
      intro h0
      have h1 : ‖(r k : ℂ) * w0‖ = 1 := by
        have heq : (r k : ℂ) * w0 = 1 := by linear_combination -h0
        rw [heq, norm_one]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg k),
        norm_div, hξ_norm, div_one] at h1
      nlinarith [hr_nonneg k, hr_lt1 k]
    have hden2 : (1 : ℂ) - (r k : ℂ) ^ 2 ≠ 0 := by
      have : (1 : ℂ) - (r k : ℂ) ^ 2 = ((1 - r k ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact Complex.ofReal_ne_zero.mpr (by nlinarith [hr_nonneg k, hr_lt1 k])
    have hden3 : (1 : ℂ) + (r k : ℂ) * v k ≠ 0 := by
      have hv_ball : ‖v k‖ < 1 := (hv_le k).trans_lt hρ_lt1
      have hlt : ‖(r k : ℂ) * v k‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg k)]
        nlinarith [norm_nonneg (v k), hr_nonneg k, hr_lt1 k]
      intro h0
      have heq : (r k : ℂ) * v k = -1 := by linear_combination h0
      have : ‖(r k : ℂ) * v k‖ = 1 := by rw [heq, norm_neg, norm_one]
      linarith
    have hfrac : (v k + (r k : ℂ)) / (1 + (r k : ℂ) * v k) = w0 := by
      rw [div_eq_iff hden3]
      apply mul_right_cancel₀ hden1
      dsimp only [v]
      rw [add_mul, div_mul_cancel₀ _ hden1, mul_assoc, add_mul, one_mul, mul_assoc,
        div_mul_cancel₀ _ hden1]
      ring
    change ξ * ((v k + (r k : ℂ)) / (1 + (r k : ℂ) * v k)) = y k
    rw [hfrac, hw0_mul]
  -- Apply Montel's theorem to `F k := u ∘ T k` on `ball 0 1`.
  let F : ℕ → ℂ → ℂ := fun k w' ↦ u (T k w')
  have hF_diff : ∀ k, DifferentiableOn ℂ (F k) (ball (0 : ℂ) 1) := by
    intro k
    have hT_diff : DifferentiableOn ℂ (T k) (ball (0 : ℂ) 1) := by
      intro w' hw'
      have hden : (1 : ℂ) + (r k : ℂ) * w' ≠ 0 := by
        rw [mem_ball_zero_iff] at hw'
        have hlt : ‖(r k : ℂ) * w'‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg k)]
          nlinarith [norm_nonneg w', hr_nonneg k, hr_lt1 k]
        intro h0
        have heq : (r k : ℂ) * w' = -1 := by linear_combination h0
        have : ‖(r k : ℂ) * w'‖ = 1 := by rw [heq, norm_neg, norm_one]
        linarith
      have hnum : DifferentiableAt ℂ (fun x : ℂ ↦ x + (r k : ℂ)) w' :=
        differentiableAt_id.add (differentiableAt_const _)
      have hden_d : DifferentiableAt ℂ (fun x : ℂ ↦ (1 : ℂ) + (r k : ℂ) * x) w' :=
        (differentiableAt_const (1 : ℂ)).add
          ((differentiableAt_const (r k : ℂ)).mul differentiableAt_id)
      exact ((differentiableAt_const ξ).mul (hnum.div hden_d hden)).differentiableWithinAt
    exact hu_diff.comp hT_diff fun w' hw' ↦ hT_ball k w' hw'
  have hF_bdd : TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_def.mpr fun K hK _ ↦
      ⟨M, fun k w' hw' ↦ hM (T k w') (hT_ball k w' (hK hw'))⟩
  obtain ⟨φ, g, hφ_mono, hg_diff, hg_unif⟩ := TauCeti.montel isOpen_ball hF_diff hF_bdd
  -- Extract convergent subsequence of `v (φ m)` in `closedBall 0 ρ`.
  have hv_cpt : IsCompact (closedBall (0 : ℂ) ρ) := isCompact_closedBall 0 ρ
  obtain ⟨v₀, hv₀_mem, ψ, hψ_mono, hv_lim⟩ :=
    hv_cpt.tendsto_subseq (x := fun m ↦ v (φ m)) fun m ↦ by
      simpa [mem_closedBall_zero_iff] using hv_le (φ m)
  have hv₀_ball : v₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hv₀_mem
    rw [mem_ball_zero_iff]
    exact hv₀_mem.trans_lt hρ_lt1
  -- On real `t ∈ (0, 1)`, `g t = w` because `T (φ m) t` approaches `ξ` radially.
  have hg_real : ∀ t : ℝ, 0 < t → t < 1 → g (t : ℂ) = w := by
    intro t ht0 ht1
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le] using ht1
    have h1 : Tendsto (fun m ↦ F (φ m) (t : ℂ)) atTop (𝓝 (g (t : ℂ))) :=
      hg_unif.tendsto_at ht_ball
    let s : ℕ → ℝ := fun m ↦ (t + r (φ m)) / (1 + r (φ m) * t)
    have hs_lt1 : ∀ m, s m < 1 := by
      intro m
      have hpos : 0 < 1 + r (φ m) * t := by nlinarith [hr_nonneg (φ m)]
      rw [div_lt_one hpos]
      nlinarith [hr_lt1 (φ m)]
    have hs_lim : Tendsto s atTop (𝓝[<] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hs_lt1⟩
      have hnum : Tendsto (fun m ↦ t + r (φ m)) atTop (𝓝 (t + 1)) :=
        tendsto_const_nhds.add (hr_lim.comp hφ_mono.tendsto_atTop)
      have hden : Tendsto (fun m ↦ 1 + r (φ m) * t) atTop (𝓝 (1 + 1 * t)) :=
        tendsto_const_nhds.add ((hr_lim.comp hφ_mono.tendsto_atTop).mul tendsto_const_nhds)
      have hne : (1 : ℝ) + 1 * t ≠ 0 := by linarith
      have hdiv := hnum.div hden hne
      have heq : (t + 1) / (1 + 1 * t) = 1 := by field_simp [hne]; ring
      rwa [heq] at hdiv
    have h2 : Tendsto (fun m ↦ F (φ m) (t : ℂ)) atTop (𝓝 w) := by
      have hEq : (fun m ↦ F (φ m) (t : ℂ)) = fun m ↦ u ((s m : ℂ) * ξ) := by
        ext m
        dsimp only [F, T, s]
        congr 1
        push_cast
        ring
      rw [hEq]
      exact hrad.comp hs_lim
    exact tendsto_nhds_unique h1 h2
  -- By the identity theorem on `ball 0 1`, `g` is identically `w`.
  have hg_const : ∀ z' ∈ ball (0 : ℂ) 1, g z' = w := by
    have hg_ana : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := hg_diff.analyticOnNhd isOpen_ball
    have hw_ana : AnalyticOnNhd ℂ (fun _ : ℂ ↦ w) (ball (0 : ℂ) 1) := analyticOnNhd_const
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hfreq0 : ∃ᶠ z' in 𝓝[≠] (0 : ℂ), g z' = w := by
      rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
      intro U hU
      obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
      let t : ℝ := min (δ / 2) (1 / 2)
      have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
      have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
      refine ⟨(t : ℂ), hδU ?_, hg_real t ht0 ht1, Complex.ofReal_ne_zero.mpr ht0.ne'⟩
      simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le] using htδ
    exact fun z' hz' ↦ hg_ana.eqOn_of_preconnected_of_frequently_eq hw_ana
      (convex_ball (0 : ℂ) 1).isPreconnected h0_mem hfreq0 hz'
  -- Passing to the limit along `v (φ (ψ k)) → v₀` contradicts `ε ≤ dist (u (y _)) w`.
  have hlim_sub : Tendsto (fun k ↦ F (φ (ψ k)) (v (φ (ψ k)))) atTop (𝓝 (g v₀)) := by
    have hsub_unif : TendstoLocallyUniformlyOn (fun k ↦ F (φ (ψ k))) g atTop (ball (0 : ℂ) 1) :=
      fun U hU x hx ↦
        let ⟨t, ht, h⟩ := hg_unif U hU x hx
        ⟨t, ht, hψ_mono.tendsto_atTop.eventually h⟩
    rw [Metric.tendsto_nhds]
    intro ε' hε'
    obtain ⟨t, ht, htu⟩ := hsub_unif {p : ℂ × ℂ | dist p.1 p.2 < ε' / 2}
      (Metric.dist_mem_uniformity (half_pos hε')) v₀ hv₀_ball
    have ht_nhds : t ∈ 𝓝 v₀ := by
      rwa [isOpen_ball.nhdsWithin_eq hv₀_ball] at ht
    have hg_cont : ContinuousAt g v₀ :=
      hg_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hv₀_ball)
    filter_upwards [htu, hv_lim.eventually ht_nhds,
      (hg_cont.tendsto.comp hv_lim).eventually (Metric.ball_mem_nhds _ (half_pos hε'))] with
      k hk hkt hkg
    have h1 : dist (F (φ (ψ k)) (v (φ (ψ k)))) (g (v (φ (ψ k)))) < ε' / 2 := by
      simpa [dist_comm] using hk _ hkt
    have h2 : dist (g (v (φ (ψ k)))) (g v₀) < ε' / 2 := Metric.mem_ball.mp hkg
    exact (dist_triangle (F (φ (ψ k)) (v (φ (ψ k)))) (g (v (φ (ψ k)))) (g v₀)).trans_lt
      (by linarith)
  rw [hg_const v₀ hv₀_ball] at hlim_sub
  have hEq_y : (fun k ↦ F (φ (ψ k)) (v (φ (ψ k)))) = fun k ↦ u (y (φ (ψ k))) := by
    ext k; dsimp only [F]; rw [hTv]
  rw [hEq_y] at hlim_sub
  have hdist_lim : Tendsto (fun k ↦ dist (u (y (φ (ψ k)))) w) atTop (𝓝 0) := by
    simpa using tendsto_iff_dist_tendsto_zero.mp hlim_sub
  have hlt_ev : ∀ᶠ k in atTop, dist (u (y (φ (ψ k)))) w < ε :=
    hdist_lim.eventually (Iio_mem_nhds hε)
  obtain ⟨k, hk⟩ := hlt_ev.exists
  linarith [hσ_far (φ (ψ k))]

/-! ### Step 2: Derivative analysis on `sphere 0 1` and `C¹` angular lift -/

/-- Helper: Fréchet derivative of `Complex.exp` as an `ℝ`-linear map. -/
private lemma hasFDerivAt_cexp_real (z : ℂ) :
    HasFDerivAt Complex.exp (Complex.exp z • ContinuousLinearMap.id ℝ ℂ) z := by
  convert (Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ using 1
  ext v
  simp [smul_eq_mul, mul_comm]

/-- Helper: derivative of `t ↦ Complex.exp (g t)` for `g : ℝ → ℂ`. -/
private lemma hasDerivAt_cexp_comp {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ Complex.exp (g s)) (Complex.exp (g t) * g') t := by
  have hc := (hasFDerivAt_cexp_real (g t)).comp_hasDerivAt t hg
  have hfn : (Complex.exp ∘ g) = fun s ↦ Complex.exp (g s) := rfl
  rw [hfn] at hc
  simpa [smul_eq_mul] using hc

/-- Real determinant of `L : ℂ →L[ℝ] ℂ` computed in the basis `(1, I)`. -/
private lemma det_clm_eq_re_im (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L I).im - (L 1).im * (L I).re := by
  have hmat : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) =
      (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (L : ℂ →ₗ[ℝ] ℂ)).det :=
    (LinearMap.det_toMatrix Complex.basisOneI (L : ℂ →ₗ[ℝ] ℂ)).symm
  change LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = _
  rw [hmat, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  ring

/-- Real determinant of multiplication by `c : ℂ` equals `‖c‖ ^ 2`. -/
private lemma det_mulLeft_real (c : ℂ) :
    LinearMap.det ((ContinuousLinearMap.mulLeftRight ℝ ℂ c 1 : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      ‖c‖ ^ 2 := by
  have h := det_clm_eq_re_im (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1)
  change LinearMap.det _ = _ at h
  rw [h]
  simp only [ContinuousLinearMap.mulLeftRight_apply, mul_one, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- At every `ζ ∈ sphere 0 1`, a `C¹` map `φ` sending `ball 0 1` into `ball 0 1` and `sphere 0 1`
into `sphere 0 1` with `0 < (fderiv ℝ φ ζ).det` has strictly positive inward radial component
`α > 0` and strictly positive angular speed `λ > 0`. -/
private lemma deriv_sphere_pos_radial_angular {φ : ℂ → ℂ} {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hφ_cd : ContDiffAt ℝ 1 φ ζ)
    (hφ_det : 0 < (fderiv ℝ φ ζ).det)
    (hφ_ball : ∀ z ∈ ball (0 : ℂ) 1, φ z ∈ ball (0 : ℂ) 1)
    (hφ_sphere : ∀ z ∈ sphere (0 : ℂ) 1, φ z ∈ sphere (0 : ℂ) 1) :
    let w := φ ζ
    let L := fderiv ℝ φ ζ
    let α := (conj w * L ζ).re
    let β := (conj w * L ζ).im
    let lam := (conj w * L (I * ζ)).im
    0 < α ∧ 0 < lam ∧ L ζ = ((α : ℂ) + (β : ℂ) * I) * w ∧ L (I * ζ) = (lam : ℂ) * (I * w) := by
  have hζ_norm : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  have hw_sphere : φ ζ ∈ sphere (0 : ℂ) 1 := hφ_sphere ζ hζ
  have hw_norm : ‖φ ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hw_sphere
  have hφ_diff : DifferentiableAt ℝ φ ζ := hφ_cd.differentiableAt one_ne_zero
  let w : ℂ := φ ζ
  let L : ℂ →L[ℝ] ℂ := fderiv ℝ φ ζ
  have hw_mul : conj w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm, one_pow, Complex.ofReal_one]
  -- Tangent direction `t ↦ ‖φ (ζ * exp (I * t))‖ ^ 2 = 1` has derivative `0` at `t = 0`.
  have htang_re : (conj w * L (I * ζ)).re = 0 := by
    let γ : ℝ → ℂ := fun t ↦ ζ * Complex.exp (I * (t : ℂ))
    have hγ0 : γ 0 = ζ := by simp [γ]
    have hγ_deriv : HasDerivAt γ (I * ζ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul I
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (I * (t : ℂ)))
          (Complex.exp (I * (0 : ℂ)) * I) 0 :=
        hasDerivAt_cexp_comp h1
      have h3 := h2.const_mul ζ
      convert h3 using 1
      simp; ring
    have hφγ_deriv : HasDerivAt (fun t : ℝ ↦ φ (γ t)) (L (I * ζ)) 0 := by
      have hfd : HasFDerivAt φ L (γ 0) := by rw [hγ0]; exact hφ_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ_deriv
    have hnsq : HasDerivAt (fun t : ℝ ↦ Complex.normSq (φ (γ t)))
        (2 * (conj w * L (I * ζ)).re) 0 := by
      have hre : HasDerivAt (fun t : ℝ ↦ (φ (γ t)).re) (L (I * ζ)).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hφγ_deriv
      have him : HasDerivAt (fun t : ℝ ↦ (φ (γ t)).im) (L (I * ζ)).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hφγ_deriv
      have hsq : HasDerivAt (fun t : ℝ ↦ (φ (γ t)).re ^ 2 + (φ (γ t)).im ^ 2)
          (2 * (φ (γ 0)).re * (L (I * ζ)).re + 2 * (φ (γ 0)).im * (L (I * ζ)).im) 0 := by
        have h1 := hre.pow 2
        have h2 := him.pow 2
        convert h1.add h2 using 1
        ring
      have hfun : (fun t : ℝ ↦ Complex.normSq (φ (γ t))) =
          fun t ↦ (φ (γ t)).re ^ 2 + (φ (γ t)).im ^ 2 := by
        ext t; rw [Complex.normSq_apply]; ring
      rw [hfun]
      convert hsq using 1
      rw [hγ0]
      simp [w, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hconst : (fun t : ℝ ↦ Complex.normSq (φ (γ t))) = fun _ ↦ (1 : ℝ) := by
      ext t
      have hmem : γ t ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        dsimp only [γ]
        rw [norm_mul, hζ_norm, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
      have h1 : ‖φ (γ t)‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hφ_sphere (γ t) hmem
      rw [Complex.normSq_eq_norm_sq, h1, one_pow]
    rw [hconst] at hnsq
    have h0 := hnsq.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    linarith
  -- Radial direction `r ↦ ‖φ (r * ζ)‖ ^ 2 ≤ 1` for `r ≤ 1` with value `1` at `r = 1` gives `α ≥ 0`.
  have hrad_nonneg : 0 ≤ (conj w * L ζ).re := by
    let ρ : ℝ → ℂ := fun r ↦ (r : ℂ) * ζ
    have hρ1 : ρ 1 = ζ := by simp [ρ]
    have hρ_deriv : HasDerivAt ρ ζ 1 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const ζ
    have hφρ_deriv : HasDerivAt (fun r : ℝ ↦ φ (ρ r)) (L ζ) 1 := by
      have hfd : HasFDerivAt φ L (ρ 1) := by rw [hρ1]; exact hφ_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 1 hρ_deriv
    have hnsq : HasDerivAt (fun r : ℝ ↦ Complex.normSq (φ (ρ r)))
        (2 * (conj w * L ζ).re) 1 := by
      have hre : HasDerivAt (fun r : ℝ ↦ (φ (ρ r)).re) (L ζ).re 1 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1 hφρ_deriv
      have him : HasDerivAt (fun r : ℝ ↦ (φ (ρ r)).im) (L ζ).im 1 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 1 hφρ_deriv
      have hsq : HasDerivAt (fun r : ℝ ↦ (φ (ρ r)).re ^ 2 + (φ (ρ r)).im ^ 2)
          (2 * (φ (ρ 1)).re * (L ζ).re + 2 * (φ (ρ 1)).im * (L ζ).im) 1 := by
        have h1 := hre.pow 2
        have h2 := him.pow 2
        convert h1.add h2 using 1
        ring
      have hfun : (fun r : ℝ ↦ Complex.normSq (φ (ρ r))) =
          fun r ↦ (φ (ρ r)).re ^ 2 + (φ (ρ r)).im ^ 2 := by
        ext r; rw [Complex.normSq_apply]; ring
      rw [hfun]
      convert hsq using 1
      rw [hρ1]
      simp [w, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    -- Left derivative is nonnegative since `f r ≤ f 1` on `(0, 1)`.
    have hslope := hnsq.tendsto_slope_zero_left
    have hnonneg_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 ≤ t⁻¹ •
        (Complex.normSq (φ (ρ (1 + t))) - Complex.normSq (φ (ρ 1))) := by
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
      have hmem : ρ (1 + t) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        dsimp only [ρ]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hζ_norm, mul_one]
        linarith [ht.2]
      have hlt1 : ‖φ (ρ (1 + t))‖ < 1 := by simpa [mem_ball_zero_iff] using hφ_ball _ hmem
      have hval1 : Complex.normSq (φ (ρ 1)) = 1 := by
        rw [hρ1, Complex.normSq_eq_norm_sq, hw_norm, one_pow]
      have hle1 : Complex.normSq (φ (ρ (1 + t))) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (φ (ρ (1 + t)))]
      rw [smul_eq_mul, hval1]
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le) (by linarith)
    have h2α_nn : 0 ≤ 2 * (conj w * L ζ).re :=
      ge_of_tendsto hslope hnonneg_ev
    linarith
  -- Express `L ζ` and `L (I * ζ)` in terms of `w` and `I * w`, and compute `L.det = α * lam`.
  set α := (conj w * L ζ).re
  set β := (conj w * L ζ).im
  set lam := (conj w * L (I * ζ)).im
  have hLζ : L ζ = ((α : ℂ) + (β : ℂ) * I) * w := by
    have h1 : conj w * L ζ = (α : ℂ) + (β : ℂ) * I := (Complex.re_add_im _).symm
    calc L ζ = (conj w * w) * L ζ := by rw [hw_mul, one_mul]
      _ = (conj w * L ζ) * w := by ring
      _ = ((α : ℂ) + (β : ℂ) * I) * w := by rw [h1]
  have hLIζ : L (I * ζ) = (lam : ℂ) * (I * w) := by
    have h1 : conj w * L (I * ζ) = (lam : ℂ) * I := by
      have := (Complex.re_add_im (conj w * L (I * ζ))).symm
      rw [htang_re, Complex.ofReal_zero, zero_add] at this
      exact this
    calc L (I * ζ) = (conj w * w) * L (I * ζ) := by rw [hw_mul, one_mul]
      _ = (conj w * L (I * ζ)) * w := by ring
      _ = (lam : ℂ) * (I * w) := by rw [h1]; ring
  -- Determinant formula: `L.det = α * lam`.
  have hdet : L.det = α * lam := by
    let Rw : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ (conj w) 1
    let Rζ : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ ζ 1
    let M : ℂ →L[ℝ] ℂ := (Rw.comp L).comp Rζ
    have hdet_M : M.det = L.det := by
      change LinearMap.det ((Rw : ℂ →ₗ[ℝ] ℂ).comp ((L : ℂ →ₗ[ℝ] ℂ).comp (Rζ : ℂ →ₗ[ℝ] ℂ))) =
        LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)
      rw [LinearMap.det_comp, LinearMap.det_comp]
      have h1 : LinearMap.det (Rw : ℂ →ₗ[ℝ] ℂ) = 1 := by
        rw [det_mulLeft_real, Complex.norm_conj, hw_norm, one_pow]
      have h2 : LinearMap.det (Rζ : ℂ →ₗ[ℝ] ℂ) = 1 := by
        rw [det_mulLeft_real, hζ_norm, one_pow]
      rw [h1, h2, one_mul, mul_one]
    have hM1 : M 1 = (α : ℂ) + (β : ℂ) * I := by
      simp only [M, Rw, Rζ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
        mul_one]
      rw [hLζ]
      calc conj w * (((α : ℂ) + (β : ℂ) * I) * w) =
            ((α : ℂ) + (β : ℂ) * I) * (conj w * w) := by ring
        _ = (α : ℂ) + (β : ℂ) * I := by rw [hw_mul, mul_one]
    have hMI : M I = (lam : ℂ) * I := by
      simp only [M, Rw, Rζ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
        mul_one]
      rw [show ζ * I = I * ζ by ring, hLIζ]
      calc conj w * ((lam : ℂ) * (I * w)) = (lam : ℂ) * I * (conj w * w) := by ring
        _ = (lam : ℂ) * I := by rw [hw_mul, mul_one]
    rw [← hdet_M, det_clm_eq_re_im, hM1, hMI]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hα_pos : 0 < α := by
    by_contra hle
    have hα0 : α = 0 := le_antisymm (not_lt.mp hle) hrad_nonneg
    rw [hα0, zero_mul] at hdet
    linarith
  have hlam_pos : 0 < lam := by nlinarith
  exact ⟨hα_pos, hlam_pos, hLζ, hLIζ⟩

/-- From `0 < α` in `deriv_sphere_pos_radial_angular`, the image of a radius `r ↦ φ (r * ζ)`
approaches `φ ζ` inside a Stolz cone as `r → 1⁻`. -/
theorem exists_stolz_of_deriv_sphere {φ : ℂ → ℂ} {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hφ_cd : ContDiffAt ℝ 1 φ ζ)
    (hφ_det : 0 < (fderiv ℝ φ ζ).det)
    (hφ_ball : ∀ z ∈ ball (0 : ℂ) 1, φ z ∈ ball (0 : ℂ) 1)
    (hφ_sphere : ∀ z ∈ sphere (0 : ℂ) 1, φ z ∈ sphere (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      ‖φ ((r : ℂ) * ζ) - φ ζ‖ ≤ C * (1 - ‖φ ((r : ℂ) * ζ)‖) := by
  have hζ_norm : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  have hw_norm : ‖φ ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hφ_sphere ζ hζ
  obtain ⟨hα, _, hLζ, _⟩ := deriv_sphere_pos_radial_angular hζ hφ_cd hφ_det hφ_ball hφ_sphere
  set w := φ ζ
  set L := fderiv ℝ φ ζ
  set α := (conj w * L ζ).re
  set β := (conj w * L ζ).im
  have hφ_diff : DifferentiableAt ℝ φ ζ := hφ_cd.differentiableAt one_ne_zero
  let ρ : ℝ → ℂ := fun r ↦ (r : ℂ) * ζ
  have hρ1 : ρ 1 = ζ := by simp [ρ]
  have hφρ : HasDerivAt (fun r : ℝ ↦ φ (ρ r)) (L ζ) 1 := by
    have hρd : HasDerivAt ρ ζ 1 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const ζ
    have hfd : HasFDerivAt φ L (ρ 1) := by rw [hρ1]; exact hφ_diff.hasFDerivAt
    exact hfd.comp_hasDerivAt 1 hρd
  have hnsq : HasDerivAt (fun r : ℝ ↦ Complex.normSq (φ (ρ r))) (2 * α) 1 := by
    have hre : HasDerivAt (fun r : ℝ ↦ (φ (ρ r)).re) (L ζ).re 1 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1 hφρ
    have him : HasDerivAt (fun r : ℝ ↦ (φ (ρ r)).im) (L ζ).im 1 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 1 hφρ
    have hsq : HasDerivAt (fun r : ℝ ↦ (φ (ρ r)).re ^ 2 + (φ (ρ r)).im ^ 2)
        (2 * (φ (ρ 1)).re * (L ζ).re + 2 * (φ (ρ 1)).im * (L ζ).im) 1 := by
      have h1 := hre.pow 2
      have h2 := him.pow 2
      convert h1.add h2 using 1
      ring
    have hfun : (fun r : ℝ ↦ Complex.normSq (φ (ρ r))) =
        fun r ↦ (φ (ρ r)).re ^ 2 + (φ (ρ r)).im ^ 2 := by
      ext r; rw [Complex.normSq_apply]; ring
    rw [hfun]
    convert hsq using 1
    rw [hρ1]
    simp [α, w, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  -- Upper bound on `‖φ (r * ζ) - φ ζ‖ ≤ (‖L ζ‖ + 1) * (1 - r)` for `r → 1⁻`.
  have hup : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ‖φ (ρ r) - w‖ ≤ (‖L ζ‖ + 1) * (1 - r) := by
    have hlo := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hφρ) one_pos
    filter_upwards [nhdsWithin_le_nhds hlo, Ioo_mem_nhdsLT zero_lt_one] with r hr hrI
    rw [hρ1, Real.norm_eq_abs, abs_of_neg (by linarith [hrI.2]), one_mul] at hr
    have htri := norm_add_le (φ (ρ r) - w - (r - 1 : ℝ) • L ζ) ((r - 1 : ℝ) • L ζ)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith [hrI.2])] at htri
    linarith
  -- Lower bound on `1 - ‖φ (r * ζ)‖ ≥ (α / 2) * (1 - r)` for `r → 1⁻`.
  have hlow : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (α / 2) * (1 - r) ≤ 1 - ‖φ (ρ r)‖ := by
    have hlo := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hnsq)
      (show (0 : ℝ) < α by exact hα)
    filter_upwards [nhdsWithin_le_nhds hlo, Ioo_mem_nhdsLT zero_lt_one] with r hr hrI
    have hr_abs : |r - 1| = 1 - r := by rw [abs_of_neg (by linarith [hrI.2])]; ring
    rw [hρ1, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hw_norm, one_pow,
      smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, hr_abs] at hr
    have hsub : 1 - ‖φ (ρ r)‖ ^ 2 ≥ α * (1 - r) := by
      have h1 := (abs_le.mp hr).2
      linarith
    have hmem : ρ r ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      dsimp only [ρ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrI.1.le, hζ_norm, mul_one]
      exact hrI.2
    have hlt1 : ‖φ (ρ r)‖ < 1 := by simpa [mem_ball_zero_iff] using hφ_ball _ hmem
    have hfac : 1 - ‖φ (ρ r)‖ ^ 2 = (1 - ‖φ (ρ r)‖) * (1 + ‖φ (ρ r)‖) := by ring
    have hsum : 1 + ‖φ (ρ r)‖ ≤ 2 := by linarith
    have hnn : 0 ≤ 1 - ‖φ (ρ r)‖ := by linarith
    nlinarith
  let C : ℝ := (‖L ζ‖ + 1) / (α / 2)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hup, hlow] with r h1 h2
  have hα2 : 0 < α / 2 := by positivity
  have hC_mul : C * ((α / 2) * (1 - r)) = (‖L ζ‖ + 1) * (1 - r) := by
    dsimp only [C]; field_simp [hα2.ne']
  calc ‖φ (ρ r) - w‖ ≤ (‖L ζ‖ + 1) * (1 - r) := h1
    _ = C * ((α / 2) * (1 - r)) := hC_mul.symm
    _ ≤ C * (1 - ‖φ (ρ r)‖) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Existence of a strictly increasing, globally bi-Lipschitz `C¹` angular lift `Φ : ℝ → ℝ`
of `φ` on `sphere 0 1` satisfying `φ (unitCircleParam θ) = unitCircleParam (Φ θ)` and
`Φ (θ + 2 * π) = Φ θ + 2 * π`. -/
theorem exists_angular_lift {φ : ℂ → ℂ}
    (hφ_cd : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 φ z)
    (hφ_det : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (fderiv ℝ φ z).det)
    (hφ_ball : ∀ z ∈ ball (0 : ℂ) 1, φ z ∈ ball (0 : ℂ) 1)
    (hφ_sphere : Set.BijOn φ (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1)) :
    ∃ (Φ : ℝ → ℝ) (m_lam M_lam : ℝ),
      0 < m_lam ∧ 0 < M_lam ∧
      Continuous Φ ∧ StrictMono Φ ∧
      (∀ θ : ℝ, φ (unitCircleParam θ) = unitCircleParam (Φ θ)) ∧
      (∀ θ : ℝ, Φ (θ + 2 * π) = Φ θ + 2 * π) ∧
      (∀ θ₁ θ₂ : ℝ, m_lam * |θ₁ - θ₂| ≤ |Φ θ₁ - Φ θ₂| ∧
        |Φ θ₁ - Φ θ₂| ≤ M_lam * |θ₁ - θ₂|) := by
  have hsph_mem : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 := fun z hz ↦
    sphere_subset_closedBall hz
  let lam : ℝ → ℝ := fun θ ↦
    (conj (φ (unitCircleParam θ)) *
      fderiv ℝ φ (unitCircleParam θ) (I * unitCircleParam θ)).im
  have hlam_pos : ∀ θ : ℝ, 0 < lam θ := fun θ ↦ by
    have hz := unitCircleParam_mem_unitCircleSet θ
    exact (deriv_sphere_pos_radial_angular hz (hφ_cd _ (hsph_mem _ hz))
      (hφ_det _ (hsph_mem _ hz)) hφ_ball hφ_sphere.mapsTo).2.1
  have hlam_eq : ∀ θ : ℝ, fderiv ℝ φ (unitCircleParam θ) (I * unitCircleParam θ) =
      (lam θ : ℂ) * (I * φ (unitCircleParam θ)) := fun θ ↦ by
    have hz := unitCircleParam_mem_unitCircleSet θ
    exact (deriv_sphere_pos_radial_angular hz (hφ_cd _ (hsph_mem _ hz))
      (hφ_det _ (hsph_mem _ hz)) hφ_ball hφ_sphere.mapsTo).2.2.2
  have hparam_cont : Continuous unitCircleParam := by
    change Continuous (fun θ : ℝ ↦ Complex.exp (I * (θ : ℂ)))
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hφ_cont_sph : Continuous (fun θ : ℝ ↦ φ (unitCircleParam θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      (hφ_cd _ (hsph_mem _ (unitCircleParam_mem_unitCircleSet θ))).continuousAt.comp
        hparam_cont.continuousAt
  have hfd_cont_sph : Continuous (fun θ : ℝ ↦ fderiv ℝ φ (unitCircleParam θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      ((hφ_cd _ (hsph_mem _ (unitCircleParam_mem_unitCircleSet θ))).continuousAt_fderiv
        one_ne_zero).comp hparam_cont.continuousAt
  have hlam_cont : Continuous lam := by
    dsimp only [lam]
    exact Complex.continuous_im.comp
      ((Complex.continuous_conj.comp hφ_cont_sph).mul
        (hfd_cont_sph.clm_apply (continuous_const.mul hparam_cont)))
  have hparam_per : ∀ θ : ℝ, unitCircleParam (θ + 2 * π) = unitCircleParam θ := fun θ ↦ by
    simp only [unitCircleParam_def, Complex.ofReal_add, mul_add, Complex.exp_add]
    have h2pi : Complex.exp (I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show I * ((2 * π : ℝ) : ℂ) = 2 * (π : ℂ) * I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
    rw [h2pi, mul_one]
  have hlam_per : ∀ θ : ℝ, lam (θ + 2 * π) = lam θ := fun θ ↦ by
    dsimp only [lam]; rw [hparam_per]
  -- Define `Φ θ := arg (φ 1) + ∫ t in 0..θ, lam t`.
  let θ₀ : ℝ := Complex.arg (φ 1)
  have hφ1_norm : ‖φ 1‖ = 1 := by
    simpa [mem_sphere_zero_iff_norm] using hφ_sphere.mapsTo (by simp)
  have hθ₀_exp : unitCircleParam θ₀ = φ 1 := by
    have h := Complex.norm_mul_exp_arg_mul_I (φ 1)
    rw [hφ1_norm, Complex.ofReal_one, one_mul] at h
    simpa [unitCircleParam_def, θ₀, mul_comm] using h
  let Φ : ℝ → ℝ := fun θ ↦ θ₀ + ∫ t in (0 : ℝ)..θ, lam t
  have hΦ_deriv : ∀ θ : ℝ, HasDerivAt Φ (lam θ) θ := fun θ ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hlam_cont.intervalIntegrable 0 θ)
      (hlam_cont.stronglyMeasurableAtFilter volume (𝓝 θ))
      hlam_cont.continuousAt
    simpa [Φ] using h1.const_add θ₀
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun θ ↦
    (hΦ_deriv θ).continuousAt
  have hΦ_mono : StrictMono Φ := strictMono_of_deriv_pos fun θ ↦ by
    rw [(hΦ_deriv θ).deriv]; exact hlam_pos θ
  -- Show `φ (unitCircleParam θ) * exp (-I * Φ θ) = 1` for all `θ` by vanishing derivative.
  have hlift : ∀ θ : ℝ, φ (unitCircleParam θ) = unitCircleParam (Φ θ) := by
    let H : ℝ → ℂ := fun θ ↦ φ (unitCircleParam θ) * Complex.exp (-(I * (Φ θ : ℂ)))
    have hH_deriv : ∀ θ : ℝ, HasDerivAt H 0 θ := by
      intro θ
      have h1 : HasDerivAt unitCircleParam (I * unitCircleParam θ) θ := by
        have ha : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul I
        have hc := hasDerivAt_cexp_comp ha
        have hfn : unitCircleParam = fun s : ℝ ↦ Complex.exp (I * (s : ℂ)) := by
          funext s; simp [unitCircleParam_def]
        rw [hfn]
        simpa [unitCircleParam_def, mul_comm] using hc
      have hφ_d : HasDerivAt (fun t : ℝ ↦ φ (unitCircleParam t))
          (fderiv ℝ φ (unitCircleParam θ) (I * unitCircleParam θ)) θ :=
        ((hφ_cd _ (hsph_mem _ (unitCircleParam_mem_unitCircleSet θ))).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt θ h1
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(I * (Φ t : ℂ))))
          (-(I * (lam θ : ℂ)) * Complex.exp (-(I * (Φ θ : ℂ)))) θ := by
        have hΦc : HasDerivAt (fun t : ℝ ↦ -(I * (Φ t : ℂ))) (-(I * (lam θ : ℂ))) θ := by
          have ha : HasDerivAt (fun t : ℝ ↦ (Φ t : ℂ)) (lam θ : ℂ) θ :=
            Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hΦ_deriv θ)
          exact (ha.const_mul I).neg
        have hc := hasDerivAt_cexp_comp hΦc
        simpa [mul_comm] using hc
      have hprod := hφ_d.mul h2
      convert hprod using 1
      rw [hlam_eq θ]
      ring
    have hH_const : ∀ θ : ℝ, H θ = H 0 := fun θ ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hH_deriv t).differentiableAt)
        (fun t ↦ (hH_deriv t).deriv) θ 0
    have hH0 : H 0 = 1 := by
      dsimp only [H, Φ]
      simp only [intervalIntegral.integral_same, add_zero, unitCircleParam_def, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero]
      rw [← hθ₀_exp, unitCircleParam_def, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    intro θ
    have h1 : φ (unitCircleParam θ) * Complex.exp (-(I * (Φ θ : ℂ))) = 1 := by
      rw [← hH0]; exact hH_const θ
    calc φ (unitCircleParam θ)
        = (φ (unitCircleParam θ) * Complex.exp (-(I * (Φ θ : ℂ)))) *
            Complex.exp (I * (Φ θ : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = unitCircleParam (Φ θ) := by rw [h1, one_mul, unitCircleParam_def]
  -- Compute `Φ (2 * π) - Φ 0 = 2 * π` using injectivity of `φ` on `sphere 0 1`.
  have hΦ_2pi : Φ (2 * π) = Φ 0 + 2 * π := by
    have hexp : Complex.exp (((Φ (2 * π) - Φ 0 : ℝ) : ℂ) * I) = 1 := by
      have h1 : unitCircleParam (Φ (2 * π)) = unitCircleParam (Φ 0) := by
        rw [← hlift (2 * π), ← hlift 0]
        have := hparam_per 0
        rw [zero_add] at this
        rw [this]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      simpa [unitCircleParam_def, mul_comm] using h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    have hdiff : Φ (2 * π) - Φ 0 = (k : ℝ) * (2 * π) := by
      have h1 : (((Φ (2 * π) - Φ 0 : ℝ) : ℂ) * I) = (((k : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, mul_left_comm, mul_comm]
          using hk
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
    have hpos : 0 < Φ (2 * π) - Φ 0 := sub_pos.mpr (hΦ_mono Real.two_pi_pos)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos]
    have hk_ge1 : (1 : ℤ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast hk_pos
      omega
    have hk_le1 : k ≤ 1 := by
      by_contra hgt
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
        have : (2 : ℤ) ≤ k := by omega
        exact_mod_cast this
      have hmem : Φ 0 + 2 * π ∈ Icc (Φ 0) (Φ (2 * π)) :=
        ⟨by linarith [Real.two_pi_pos], by nlinarith [Real.two_pi_pos]⟩
      obtain ⟨t, ht_mem, ht_eq⟩ :=
        intermediate_value_Icc Real.two_pi_pos.le hΦ_cont.continuousOn hmem
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht_mem.1 with h0 | hpos'
        · rw [← h0] at ht_eq; linarith [Real.two_pi_pos]
        · exact hpos'
      have ht_lt : t < 2 * π := by
        rcases eq_or_lt_of_le ht_mem.2 with h2 | hlt'
        · rw [h2] at ht_eq; nlinarith [Real.two_pi_pos]
        · exact hlt'
      have hφ_eq : φ (unitCircleParam t) = φ (unitCircleParam 0) := by
        rw [hlift t, hlift 0, ht_eq, hparam_per]
      have hpar_eq : unitCircleParam t = unitCircleParam 0 :=
        hφ_sphere.injOn (unitCircleParam_mem_unitCircleSet t)
          (unitCircleParam_mem_unitCircleSet 0) hφ_eq
      have hexp_t : Complex.exp ((t : ℂ) * I) = 1 := by
        simpa [unitCircleParam_def, mul_comm] using hpar_eq
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_t
      have ht_m : t = (m : ℝ) * (2 * π) := by
        have h1 : ((t : ℝ) : ℂ) * I = (((m : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, mul_left_comm, mul_comm]
            using hm
        exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.two_pi_pos]
      have hm_lt1 : (m : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
      have hm_i1 : (0 : ℤ) < m := by exact_mod_cast hm_pos
      have hm_i2 : m < 1 := by exact_mod_cast hm_lt1
      omega
    have hk1 : k = 1 := le_antisymm hk_le1 hk_ge1
    rw [hk1, Int.cast_one, one_mul] at hdiff
    linarith
  -- Periodicity `Φ (θ + 2 * π) = Φ θ + 2 * π` follows from `deriv (Φ (· + 2π) - Φ ·) = 0`.
  have hΦ_per : ∀ θ : ℝ, Φ (θ + 2 * π) = Φ θ + 2 * π := by
    let D : ℝ → ℝ := fun θ ↦ Φ (θ + 2 * π) - Φ θ
    have hD_deriv : ∀ θ : ℝ, HasDerivAt D 0 θ := fun θ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Φ (t + 2 * π)) (lam (θ + 2 * π)) θ := by
        simpa [Function.comp_def, mul_one] using
          (hΦ_deriv (θ + 2 * π)).comp θ ((hasDerivAt_id θ).add_const (2 * π))
      have h2 := h1.sub (hΦ_deriv θ)
      rwa [hlam_per θ, sub_self] at h2
    have hD_const : ∀ θ : ℝ, D θ = D 0 := fun θ ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hD_deriv t).differentiableAt)
        (fun t ↦ (hD_deriv t).deriv) θ 0
    intro θ
    have h0 : D 0 = 2 * π := by dsimp only [D]; rw [zero_add, hΦ_2pi]; ring
    have hθ := hD_const θ
    dsimp only [D] at hθ
    linarith
  -- Uniform positive lower and upper bounds on `lam` via compactness of `[0, 2π]`.
  have hIcc_ne : (Icc (0 : ℝ) (2 * π)).Nonempty := ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩
  obtain ⟨t_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hlam_cont.continuousOn
  obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hlam_cont.continuousOn
  let m_lam : ℝ := lam t_min
  let M_lam : ℝ := lam t_max
  have hm_pos : 0 < m_lam := hlam_pos t_min
  have hM_pos : 0 < M_lam := hlam_pos t_max
  have hlam_bounds : ∀ θ : ℝ, m_lam ≤ lam θ ∧ lam θ ≤ M_lam := by
    intro θ
    let k : ℤ := ⌊θ / (2 * π)⌋
    let θ' : ℝ := θ - (k : ℝ) * (2 * π)
    have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * π) := by
      have h1 : (k : ℝ) ≤ θ / (2 * π) := Int.floor_le _
      have h2 : θ / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      exact ⟨by linarith, by linarith⟩
    have hlam_eq' : lam θ = lam θ' := by
      have hshift : ∀ n : ℤ, ∀ x : ℝ, lam (x + (n : ℝ) * (2 * π)) = lam x := by
        intro n
        refine Int.induction_on n (by intro x; simp) ?_ ?_
        · intro m ih x
          have heq : x + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * π) =
              (x + ((m : ℤ) : ℝ) * (2 * π)) + 2 * π := by push_cast; ring
          rw [heq, hlam_per, ih]
        · intro m ih x
          have heq : x + ((-(m : ℤ) : ℤ) : ℝ) * (2 * π) =
              (x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) + 2 * π := by push_cast; ring
          have h1 := hlam_per (x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
          rw [← heq] at h1
          rw [← h1, ih]
      have : θ = θ' + (k : ℝ) * (2 * π) := by dsimp only [θ']; ring
      rw [this, hshift k θ']
    rw [hlam_eq']
    exact ⟨hmin hθ'_mem, hmax hθ'_mem⟩
  -- Bi-Lipschitz inequality from the Mean Value Theorem on `Φ`.
  have hbiLip : ∀ θ₁ θ₂ : ℝ,
      m_lam * |θ₁ - θ₂| ≤ |Φ θ₁ - Φ θ₂| ∧ |Φ θ₁ - Φ θ₂| ≤ M_lam * |θ₁ - θ₂| := by
    have haux : ∀ a b : ℝ, a ≤ b →
        m_lam * (b - a) ≤ Φ b - Φ a ∧ Φ b - Φ a ≤ M_lam * (b - a) := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope Φ hlt hΦ_cont.continuousOn
          (fun x _ ↦ (hΦ_deriv x).differentiableAt.differentiableWithinAt)
        rw [(hΦ_deriv c).deriv] at hc
        have hba : 0 < b - a := sub_pos.mpr hlt
        have hsub : Φ b - Φ a = lam c * (b - a) := by
          have := (eq_div_iff hba.ne').mp hc
          linarith
        rw [hsub]
        exact ⟨mul_le_mul_of_nonneg_right (hlam_bounds c).1 hba.le,
          mul_le_mul_of_nonneg_right (hlam_bounds c).2 hba.le⟩
    intro θ₁ θ₂
    rcases le_total θ₁ θ₂ with hle | hle
    · obtain ⟨h1, h2⟩ := haux θ₁ θ₂ hle
      rw [abs_sub_comm θ₁ θ₂, abs_of_nonneg (sub_nonneg.mpr hle),
        abs_sub_comm (Φ θ₁) (Φ θ₂), abs_of_nonneg (sub_nonneg.mpr (hΦ_mono.monotone hle))]
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := haux θ₂ θ₁ hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg (sub_nonneg.mpr (hΦ_mono.monotone hle))]
      exact ⟨h1, h2⟩
  exact ⟨Φ, m_lam, M_lam, hm_pos, hM_pos, hΦ_cont, hΦ_mono, hlift, hΦ_per, hbiLip⟩

/-- Any globally bi-Lipschitz map `Φ : ℝ → ℝ` preserves Lebesgue-null sets in preimages:
if `volume A = 0` then `volume (Φ ⁻¹' A) = 0`. -/
theorem volume_preimage_eq_zero_of_biLip {Φ : ℝ → ℝ} {m_lam : ℝ} (hm : 0 < m_lam)
    (hsurj : Function.Surjective Φ)
    (hlow : ∀ x y : ℝ, m_lam * |x - y| ≤ |Φ x - Φ y|) {A : Set ℝ} (hA : volume A = 0) :
    volume (Φ ⁻¹' A) = 0 := by
  have hinj : Function.Injective Φ := fun x y hxy ↦ by
    have h1 := hlow x y
    rw [hxy, sub_self, abs_zero] at h1
    have h2 : |x - y| = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h2)
  let e : ℝ ≃ ℝ := Equiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hlip : LipschitzWith ⟨m_lam⁻¹, by positivity⟩ e.symm := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := hlow (e.symm u) (e.symm v)
    have heu : Φ (e.symm u) = u := e.apply_symm_apply u
    have hev : Φ (e.symm v) = v := e.apply_symm_apply v
    rw [heu, hev] at h1
    have h2 : |e.symm u - e.symm v| ≤ m_lam⁻¹ * |u - v| := by
      rw [inv_mul_eq_div, le_div_iff₀ hm]
      linarith
    exact h2
  have himg : Φ ⁻¹' A = e.symm '' A := by
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · intro hx; exact ⟨Φ x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      have he : Φ (e.symm y) = y := e.apply_symm_apply y
      rwa [he]
  rw [himg]
  have hle := hlip.hausdorffMeasure_image_le zero_le_one A
  rw [MeasureTheory.hausdorffMeasure_real, hA, mul_zero] at hle
  exact le_bot_iff.mp hle

/-- A `2π`-periodic set `B ⊆ ℝ` with `volume (B ∩ Ioc 0 (2 * π)) = 0` has `volume B = 0`. -/
theorem volume_eq_zero_of_periodic_of_Ioc {B : Set ℝ}
    (hper : ∀ θ : ℝ, θ + 2 * π ∈ B ↔ θ ∈ B)
    (h0 : volume (B ∩ Ioc (0 : ℝ) (2 * π)) = 0) :
    volume B = 0 := by
  have hshift : ∀ k : ℤ, ∀ θ : ℝ, θ + (k : ℝ) * (2 * π) ∈ B ↔ θ ∈ B := by
    intro k
    refine Int.induction_on k (by intro θ; simp) ?_ ?_
    · intro m ih θ
      have heq : θ + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * π) =
          (θ + ((m : ℤ) : ℝ) * (2 * π)) + 2 * π := by push_cast; ring
      rw [heq, hper, ih]
    · intro m ih θ
      have heq : θ + ((-(m : ℤ) : ℤ) : ℝ) * (2 * π) =
          (θ + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) + 2 * π := by push_cast; ring
      have h1 := hper (θ + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
      rw [← heq] at h1
      exact h1.symm.trans (ih θ)
  have hcov : B ⊆ ⋃ k : ℤ, ((fun x : ℝ ↦ x + (k : ℝ) * (2 * π)) '' (B ∩ Ioc (0 : ℝ) (2 * π))) := by
    intro θ hθ
    let k : ℤ := ⌈θ / (2 * π)⌉ - 1
    refine mem_iUnion.mpr ⟨k, θ - (k : ℝ) * (2 * π), ⟨?_, ?_⟩, by ring⟩
    · have h1 : θ = (θ - (k : ℝ) * (2 * π)) + (k : ℝ) * (2 * π) := by ring
      rw [h1] at hθ
      exact (hshift k _).mp hθ
    · have h1 : θ / (2 * π) ≤ (⌈θ / (2 * π)⌉ : ℝ) := Int.le_ceil _
      have h2 : (⌈θ / (2 * π)⌉ : ℝ) - 1 < θ / (2 * π) := by
        linarith [Int.ceil_lt_add_one (θ / (2 * π))]
      have hk_eq : (k : ℝ) = (⌈θ / (2 * π)⌉ : ℝ) - 1 := by push_cast [k]; ring
      rw [div_le_iff₀ Real.two_pi_pos] at h1
      rw [lt_div_iff₀ Real.two_pi_pos] at h2
      rw [hk_eq]
      exact ⟨by linarith, by linarith⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
  have himg : (fun x : ℝ ↦ x + (k : ℝ) * (2 * π)) '' (B ∩ Ioc (0 : ℝ) (2 * π)) =
      (fun x : ℝ ↦ x + -((k : ℝ) * (2 * π))) ⁻¹' (B ∩ Ioc (0 : ℝ) (2 * π)) := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      convert hy using 1; ring
    · intro hx
      exact ⟨x + -((k : ℝ) * (2 * π)), hx, by ring⟩
  rw [himg, measure_preimage_add_right]
  exact h0

end StolzLift

end PaperLib.Dynamics
