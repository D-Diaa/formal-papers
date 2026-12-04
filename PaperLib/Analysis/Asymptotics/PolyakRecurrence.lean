/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polyak's Harmonic Contractive Recurrence

This module formalizes Polyak's harmonic contraction recurrence lemma (Polyak, 1987) together with
shifted (`γ ≥ 0`, `γ = 1`) and asymptotically perturbed (`η_k → 0`) variants, `O((k + γ)^{-p})`,
convergence, and `\mathrm{limsup}` rate corollaries, an active positive witness, and a critical
boundary sharpness counterexample at `c = p = 1`:

1. **General shifted and perturbed harmonic recurrence**
   (`PaperLib.Real.tendsto_mul_rpow_sub_of_rec_harmonic`,
   `PaperLib.Real.exists_nonneg_mul_rpow_le_of_rec_harmonic`,
   `PaperLib.Real.exists_nonneg_abs_mul_rpow_le_of_rec_harmonic`,
   `PaperLib.Real.limsup_mul_rpow_le_of_rec_harmonic`,
   `PaperLib.Real.tendsto_zero_of_rec_harmonic`): for a real sequence `u : ℕ → ℝ` satisfying
   eventually `u (k + 1) ≤ (1 - c / (k + γ)) * u k + (d + η k) / (k + γ) ^ (p + 1)` with `0 ≤ γ`,
   `0 < p < c`, `0 ≤ d`, and `η k → 0`, applying the Mean Value Theorem to `t ↦ t ^ (-p)` on
   `[x, x + 1]` yields `(x + 1) ^ (-p) ≥ (1 - p / x) * x ^ (-p)`, reducing the excess
   `w k = max (u k - (d / (c - p)) * (k + γ) ^ (-p)) 0` to
   `ProbabilityTheory.chung_rate_harmonic_littleO` (after a unit index shift when `γ = 0`). This
   yields `u k ≤ d / (c - p) / (k + γ) ^ p + β k` with `(k + γ) ^ p * β k → 0` and uniform
   upper boundedness `((k + γ) ^ p * u k) ≤ M` without requiring a priori nonnegativity of `u`;
   when `u ≥ 0`, it also yields two-sided `O((k + γ)^{-p})` bounds, `u_k → 0`, and
   `\mathrm{limsup}_{k → ∞} (k + γ) ^ p * u k ≤ d / (c - p)`.
2. **Polyak's classical and unit-shifted recurrences**
   (`PaperLib.Real.polyak_harmonic_recurrence`,
   `PaperLib.Real.polyak_shifted_harmonic_recurrence`,
   `PaperLib.Real.polyak_shifted_harmonic_recurrence_eventually`):
   exact `γ = 0, η = 0, d > 0` form on `k ≥ 1` (`u k ≤ d * (c - p)⁻¹ * k ^ (-p) + o(k ^ (-p))`)
   and `γ = 1` shifted form on `ℕ` with denominator `1 + k`.
3. **Witnesses and critical boundary sharpness**
   (`PaperLib.Real.exists_not_polyak_bound_of_eq`, together with a private active positive witness):
   an active nonnegative `c = 2, p = 1, d = 1` trajectory satisfying `(1 + k) * u k ≤ 1` for `k ≠ 1`
   (and `≤ 2` globally) alongside Polyak's `o((1 + k)⁻¹)` bound, contrasted with the critical
   nonnegative `c = p = 1, d = 1` trajectory where `(1 + k) * u k` diverges to `+∞` via partial
   sums of the harmonic series.

## Main declarations

* `PaperLib.Real.tendsto_mul_rpow_sub_of_rec_harmonic`: general shifted and perturbed Polyak
  harmonic contraction recurrence theorem.
* `PaperLib.Real.exists_nonneg_mul_rpow_le_of_rec_harmonic`,
  `PaperLib.Real.exists_nonneg_abs_mul_rpow_le_of_rec_harmonic`: uniform `O((k + γ)^{-p})` rate
  bounds.
* `PaperLib.Real.limsup_mul_rpow_le_of_rec_harmonic`: sharp `\mathrm{limsup}` bound
  `d / (c - p)`.
* `PaperLib.Real.tendsto_zero_of_rec_harmonic`: asymptotic convergence `u k → 0` for nonnegative
  sequences.
* `PaperLib.Real.polyak_harmonic_recurrence`: Polyak's classical harmonic contraction recurrence
  on `k ≥ 1`.
* `PaperLib.Real.polyak_shifted_harmonic_recurrence`,
  `PaperLib.Real.polyak_shifted_harmonic_recurrence_eventually`: `γ = 1` shifted and perturbed
  variants.
* `PaperLib.Real.exists_not_polyak_bound_of_eq`: sharpness counterexample at the critical boundary
  `c = p = 1, d = 1`.
-/

public section

open Filter Finset Real Topology

namespace PaperLib.Real

/-! ### Negative-power convexity bound and general shifted/perturbed harmonic recurrence -/

private lemma rpow_neg_add_one_ge_sub {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    (1 - p / x) * x ^ (-p) ≤ (x + 1) ^ (-p) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-p)
  have hxa : x < x + 1 := lt_add_one x
  have hcont : ContinuousOn f (Set.Icc x (x + 1)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
    exact (continuousAt_rpow_const t (-p) (Or.inl ht_pos.ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt f ((-p) * t ^ (-p - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := hx.trans ht.1
    exact Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f _ hxa hcont hderiv
  have hξ_pos : 0 < ξ := hx.trans hξ_mem.1
  have hdiff_eq : (x + 1) ^ (-p) - x ^ (-p) = (-p) * ξ ^ (-p - 1) := by
    have hsub1 : (x + 1) - x = 1 := by ring
    dsimp only [f] at hξ_eq
    rw [hsub1, div_one] at hξ_eq
    exact hξ_eq.symm
  have hrpow_le : ξ ^ (-p - 1) ≤ x ^ (-p - 1) := by
    have hp1 : 0 ≤ p + 1 := by positivity
    have hpow_le : x ^ (p + 1) ≤ ξ ^ (p + 1) :=
      Real.rpow_le_rpow hx.le hξ_mem.1.le hp1
    have hpow_pos : 0 < x ^ (p + 1) := Real.rpow_pos_of_pos hx (p + 1)
    have hinv_le : (ξ ^ (p + 1))⁻¹ ≤ (x ^ (p + 1))⁻¹ := inv_anti₀ hpow_pos hpow_le
    have hexp : -p - 1 = -(p + 1) := by ring
    rw [hexp, Real.rpow_neg hξ_pos.le, Real.rpow_neg hx.le]
    exact hinv_le
  have hmul_le : p * ξ ^ (-p - 1) ≤ p * x ^ (-p - 1) :=
    mul_le_mul_of_nonneg_left hrpow_le hp.le
  have hsub_le : x ^ (-p) - p * x ^ (-p - 1) ≤ (x + 1) ^ (-p) := by
    linarith [hdiff_eq, hmul_le]
  have hfactor : x ^ (-p) - p * x ^ (-p - 1) = (1 - p / x) * x ^ (-p) := by
    have hexp : -p - 1 = -p + (-1 : ℝ) := by ring
    rw [hexp, Real.rpow_add hx, Real.rpow_neg_one, div_eq_mul_inv]
    ring
  linarith

private lemma tendsto_mul_rpow_sub_of_rec_harmonic_pos {u η : ℕ → ℝ}
    {γ p c d : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hpc : p < c) (hd : 0 ≤ d)
    (hη : Tendsto η atTop (𝓝 0))
    (hrec : ∀ᶠ k in atTop,
      u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)) :
    ∃ β : ℕ → ℝ,
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ p * β k) atTop (𝓝 0) ∧
        ∀ k : ℕ, u k ≤ d / (c - p) / ((k : ℝ) + γ) ^ p + β k := by
  let C : ℝ := d / (c - p)
  have hcp : 0 < c - p := sub_pos.mpr hpc
  have hC : 0 ≤ C := div_nonneg hd hcp.le
  let w : ℕ → ℝ := fun k ↦ max (u k - C * ((k : ℝ) + γ) ^ (-p)) 0
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ le_max_right _ _
  have hc_ev : ∀ᶠ k : ℕ in atTop, c ≤ (k : ℝ) + γ := by
    have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) + γ) atTop atTop :=
      tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop
    exact htop.eventually (eventually_ge_atTop c)
  have hw_rec : ∀ᶠ k in atTop,
      w (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * w k + |η k| / ((k : ℝ) + γ) ^ (1 + p) := by
    filter_upwards [hrec, hc_ev] with k hk_rec hk_c
    let x : ℝ := (k : ℝ) + γ
    have hx : 0 < x := by positivity
    have h1cx : 0 ≤ 1 - c / x := sub_nonneg.mpr ((div_le_one hx).mpr hk_c)
    have huw : u k ≤ w k + C * x ^ (-p) := by
      linarith [le_max_left (u k - C * x ^ (-p)) 0]
    have hconv : (1 - p / x) * x ^ (-p) ≤ (x + 1) ^ (-p) := rpow_neg_add_one_ge_sub hx hp
    have hx1_eq : ((k + 1 : ℕ) : ℝ) + γ = x + 1 := by
      dsimp only [x]
      push_cast
      ring
    have hxp1 : x ^ (-p) / x = 1 / x ^ (p + 1) := by
      rw [Real.rpow_add hx p 1, Real.rpow_one, Real.rpow_neg hx.le p]
      field_simp [hx.ne', (Real.rpow_pos_of_pos hx p).ne']
    have hstep : u (k + 1) - C * (((k + 1 : ℕ) : ℝ) + γ) ^ (-p) ≤
        (1 - c / x) * w k + |η k| / x ^ (1 + p) := by
      rw [hx1_eq]
      have h1 : (1 - c / x) * u k ≤ (1 - c / x) * (w k + C * x ^ (-p)) :=
        mul_le_mul_of_nonneg_left huw h1cx
      have h2 : C * ((1 - p / x) * x ^ (-p)) ≤ C * (x + 1) ^ (-p) :=
        mul_le_mul_of_nonneg_left hconv hC
      have hcancel : (1 - c / x) * C * x ^ (-p) - C * ((1 - p / x) * x ^ (-p)) =
          -(d / x ^ (p + 1)) := by
        have hCc : C * (c - p) = d := div_mul_cancel₀ d hcp.ne'
        calc
          (1 - c / x) * C * x ^ (-p) - C * ((1 - p / x) * x ^ (-p))
            = -(C * (c - p) * (x ^ (-p) / x)) := by ring
          _ = -(d * (1 / x ^ (p + 1))) := by rw [hCc, hxp1]
          _ = -(d / x ^ (p + 1)) := by ring
      have hη_le : η k / x ^ (p + 1) ≤ |η k| / x ^ (p + 1) :=
        div_le_div_of_nonneg_right (le_abs_self (η k)) (Real.rpow_nonneg hx.le (p + 1))
      have hsplit_rhs : (d + η k) / x ^ (p + 1) = d / x ^ (p + 1) + η k / x ^ (p + 1) := by
        ring
      rw [add_comm 1 p]
      linarith [hk_rec]
    have hrhs_nonneg : 0 ≤ (1 - c / x) * w k + |η k| / x ^ (1 + p) :=
      add_nonneg (mul_nonneg h1cx (hw_nonneg k))
        (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hx.le (1 + p)))
    exact max_le hstep hrhs_nonneg
  have habs_η : Tendsto (fun k ↦ |η k|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hη.abs
  have hw_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ p * w k) atTop (𝓝 0) :=
    ProbabilityTheory.chung_rate_harmonic_littleO hw_nonneg hγ hp hpc habs_η hw_rec
  refine ⟨w, hw_lim, fun k ↦ ?_⟩
  have hx : 0 < (k : ℝ) + γ := by positivity
  have hle : u k - C * ((k : ℝ) + γ) ^ (-p) ≤ w k := le_max_left _ _
  have hrpow : ((k : ℝ) + γ) ^ (-p) = (((k : ℝ) + γ) ^ p)⁻¹ := Real.rpow_neg hx.le p
  have hterm : C * ((k : ℝ) + γ) ^ (-p) = d / (c - p) / ((k : ℝ) + γ) ^ p := by
    dsimp only [C]
    rw [hrpow, ← div_eq_mul_inv]
  linarith

/-- Shifted and perturbed Polyak harmonic contraction recurrence: if `u : ℕ → ℝ` satisfies
eventually
`u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)` with
`0 ≤ γ`, `0 < p`, `p < c`, `0 ≤ d`, and `Tendsto η atTop (𝓝 0)`, then there exists `β : ℕ → ℝ`
with `Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ p * β k) atTop (𝓝 0)` such that
`u k ≤ d / (c - p) / ((k : ℝ) + γ) ^ p + β k` whenever `0 < (k : ℝ) + γ`. -/
theorem tendsto_mul_rpow_sub_of_rec_harmonic {u η : ℕ → ℝ}
    {γ p c d : ℝ} (hγ : 0 ≤ γ) (hp : 0 < p) (hpc : p < c) (hd : 0 ≤ d)
    (hη : Tendsto η atTop (𝓝 0))
    (hrec : ∀ᶠ k in atTop,
      u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)) :
    ∃ β : ℕ → ℝ,
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ p * β k) atTop (𝓝 0) ∧
        ∀ k : ℕ, 0 < (k : ℝ) + γ → u k ≤ d / (c - p) / ((k : ℝ) + γ) ^ p + β k := by
  rcases lt_or_eq_of_le hγ with hγ_pos | rfl
  · obtain ⟨β, hβ_lim, hβ_le⟩ :=
      tendsto_mul_rpow_sub_of_rec_harmonic_pos hγ_pos hp hpc hd hη hrec
    exact ⟨β, hβ_lim, fun k _ ↦ hβ_le k⟩
  · let u' : ℕ → ℝ := fun m ↦ u (m + 1)
    let η' : ℕ → ℝ := fun m ↦ η (m + 1)
    have hη' : Tendsto η' atTop (𝓝 0) := hη.comp (tendsto_add_atTop_nat 1)
    have hrec' : ∀ᶠ m in atTop,
        u' (m + 1) ≤ (1 - c / ((m : ℝ) + 1)) * u' m + (d + η' m) / ((m : ℝ) + 1) ^ (p + 1) := by
      have hshift := (tendsto_add_atTop_nat 1).eventually hrec
      refine hshift.mono fun m hm ↦ ?_
      have hcast : ((m + 1 : ℕ) : ℝ) + 0 = (m : ℝ) + 1 := by
        push_cast
        ring
      simpa only [u', η', hcast] using hm
    obtain ⟨β', hβ'_lim, hβ'_le⟩ :=
      tendsto_mul_rpow_sub_of_rec_harmonic_pos one_pos hp hpc hd hη' hrec'
    let β : ℕ → ℝ := Nat.rec 0 (fun m _ ↦ β' m)
    refine ⟨β, ?_, ?_⟩
    · rw [← tendsto_add_atTop_iff_nat 1]
      refine hβ'_lim.congr fun m ↦ ?_
      have hcast : ((m + 1 : ℕ) : ℝ) + 0 = (m : ℝ) + 1 := by
        push_cast
        ring
      simp only [β, hcast]
    · intro k hk
      cases k with
      | zero =>
        simp at hk
      | succ m =>
        have hcast : ((m + 1 : ℕ) : ℝ) + 0 = (m : ℝ) + 1 := by
          push_cast
          ring
        simpa only [β, hcast] using hβ'_le m

private lemma exists_littleO_weighted_le {u η : ℕ → ℝ}
    {γ p c d : ℝ} (hγ : 0 ≤ γ) (hp : 0 < p) (hpc : p < c) (hd : 0 ≤ d)
    (hη : Tendsto η atTop (𝓝 0))
    (hrec : ∀ᶠ k in atTop,
      u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)) :
    ∃ r : ℕ → ℝ,
      Tendsto r atTop (𝓝 0) ∧ ∀ k : ℕ, ((k : ℝ) + γ) ^ p * u k ≤ d / (c - p) + r k := by
  obtain ⟨β, hβ_lim, hβ_le⟩ :=
    tendsto_mul_rpow_sub_of_rec_harmonic hγ hp hpc hd hη hrec
  let r : ℕ → ℝ := fun k ↦ ((k : ℝ) + γ) ^ p * β k
  refine ⟨r, hβ_lim, fun k ↦ ?_⟩
  have hkg_nn : 0 ≤ (k : ℝ) + γ := add_nonneg (Nat.cast_nonneg k) hγ
  rcases lt_or_eq_of_le hkg_nn with hkg_pos | hkg_zero
  · have hrpow_pos : 0 < ((k : ℝ) + γ) ^ p := Real.rpow_pos_of_pos hkg_pos p
    have hmul := mul_le_mul_of_nonneg_left (hβ_le k hkg_pos) hrpow_pos.le
    have hcancel : ((k : ℝ) + γ) ^ p * (d / (c - p) / ((k : ℝ) + γ) ^ p) = d / (c - p) :=
      mul_div_cancel₀ (d / (c - p)) hrpow_pos.ne'
    dsimp only [r]
    linarith [hmul, hcancel]
  · have hcp : 0 < c - p := sub_pos.mpr hpc
    have hdcp : 0 ≤ d / (c - p) := div_nonneg hd hcp.le
    have hzero_pow : ((k : ℝ) + γ) ^ p = 0 := by
      rw [← hkg_zero, Real.zero_rpow hp.ne']
    dsimp only [r]
    rw [hzero_pow, zero_mul, zero_mul, add_zero]
    exact hdcp

/-- Uniform weighted upper bound for shifted and perturbed Polyak harmonic recurrences: if
`0 ≤ γ`, `0 < p`, `p < c`, `0 ≤ d`, `Tendsto η atTop (𝓝 0)`, and eventually
`u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)`, then there
exists `M ≥ 0` such that `((k : ℝ) + γ) ^ p * u k ≤ M` for all `k : ℕ`. -/
theorem exists_nonneg_mul_rpow_le_of_rec_harmonic {u η : ℕ → ℝ}
    {γ p c d : ℝ} (hγ : 0 ≤ γ) (hp : 0 < p) (hpc : p < c) (hd : 0 ≤ d)
    (hη : Tendsto η atTop (𝓝 0))
    (hrec : ∀ᶠ k in atTop,
      u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)) :
    ∃ M ≥ 0, ∀ k : ℕ, ((k : ℝ) + γ) ^ p * u k ≤ M := by
  obtain ⟨r, hr_lim, hr_le⟩ := exists_littleO_weighted_le hγ hp hpc hd hη hrec
  obtain ⟨B₀, hB₀⟩ := hr_lim.bddAbove_range
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hcp : 0 < c - p := sub_pos.mpr hpc
  refine ⟨d / (c - p) + B, add_nonneg (div_nonneg hd hcp.le) hB_nn, fun k ↦ ?_⟩
  have hrk : r k ≤ B := (hB₀ (Set.mem_range_self k)).trans (le_max_left B₀ 0)
  linarith [hr_le k]

/-- Two-sided `O((k + γ)^{-p})` rate bound for nonnegative sequences satisfying a shifted and
perturbed Polyak harmonic recurrence: if `∀ k, 0 ≤ u k`, `0 ≤ γ`, `0 < p`, `p < c`, `0 ≤ d`,
`Tendsto η atTop (𝓝 0)`, and eventually
`u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)`, then there
exists `M ≥ 0` such that `|((k : ℝ) + γ) ^ p * u k| ≤ M` for all `k : ℕ`. -/
theorem exists_nonneg_abs_mul_rpow_le_of_rec_harmonic {u η : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    {γ p c d : ℝ} (hγ : 0 ≤ γ) (hp : 0 < p) (hpc : p < c) (hd : 0 ≤ d)
    (hη : Tendsto η atTop (𝓝 0))
    (hrec : ∀ᶠ k in atTop,
      u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)) :
    ∃ M ≥ 0, ∀ k : ℕ, |((k : ℝ) + γ) ^ p * u k| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_mul_rpow_le_of_rec_harmonic hγ hp hpc hd hη hrec
  refine ⟨M, hM0, fun k ↦ ?_⟩
  have hnn : 0 ≤ ((k : ℝ) + γ) ^ p * u k :=
    mul_nonneg (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg k) hγ) p) (hu k)
  rw [abs_of_nonneg hnn]
  exact hM k

/-- Limit-superior bound for shifted and perturbed Polyak harmonic recurrences: if `u : ℕ → ℝ`
is nonnegative, `0 ≤ γ`, `0 < p`, `p < c`, `0 ≤ d`, `Tendsto η atTop (𝓝 0)`, and eventually
`u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)`, then
`Filter.limsup (fun k : ℕ ↦ ((k : ℝ) + γ) ^ p * u k) atTop ≤ d / (c - p)`. -/
theorem limsup_mul_rpow_le_of_rec_harmonic {u η : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    {γ p c d : ℝ} (hγ : 0 ≤ γ) (hp : 0 < p) (hpc : p < c) (hd : 0 ≤ d)
    (hη : Tendsto η atTop (𝓝 0))
    (hrec : ∀ᶠ k in atTop,
      u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)) :
    Filter.limsup (fun k : ℕ ↦ ((k : ℝ) + γ) ^ p * u k) atTop ≤ d / (c - p) := by
  obtain ⟨r, hr_lim, hr_le⟩ := exists_littleO_weighted_le hγ hp hpc hd hη hrec
  let f : ℕ → ℝ := fun k ↦ ((k : ℝ) + γ) ^ p * u k
  have hf_cobdd : IsCoboundedUnder (· ≤ ·) atTop f := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Eventually.of_forall fun k ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg k) hγ) p) (hu k)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ k in atTop, f k ≤ d / (c - p) + ε := by
    filter_upwards [hr_lim.eventually (gt_mem_nhds hε)] with k hk
    linarith [hr_le k]
  exact Filter.limsup_le_of_le hf_cobdd hev

/-- Asymptotic convergence `u k → 0` for nonnegative sequences satisfying a shifted and
perturbed Polyak harmonic contraction recurrence. -/
theorem tendsto_zero_of_rec_harmonic {u η : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    {γ p c d : ℝ} (hγ : 0 ≤ γ) (hp : 0 < p) (hpc : p < c) (hd : 0 ≤ d)
    (hη : Tendsto η atTop (𝓝 0))
    (hrec : ∀ᶠ k in atTop,
      u (k + 1) ≤ (1 - c / ((k : ℝ) + γ)) * u k + (d + η k) / ((k : ℝ) + γ) ^ (p + 1)) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_mul_rpow_le_of_rec_harmonic hγ hp hpc hd hη hrec
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) + γ) atTop atTop :=
    tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop
  have hrpow_zero : Tendsto (fun k : ℕ ↦ M * ((k : ℝ) + γ) ^ (-p)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hp).comp htop).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_zero
    (Eventually.of_forall hu) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkg_pos : 0 < (k : ℝ) + γ := by positivity
  have hrpow_pos : 0 < ((k : ℝ) + γ) ^ p := Real.rpow_pos_of_pos hkg_pos p
  have hdiv : u k ≤ M * ((k : ℝ) + γ) ^ (-p) := by
    rw [Real.rpow_neg hkg_pos.le, ← div_eq_mul_inv, le_div_iff₀' hrpow_pos]
    exact hM k
  exact hdiv

/-! ### Classical and unit-shifted Polyak harmonic contraction recurrences -/

/-- Polyak's harmonic contraction recurrence lemma: if `0 < p`, `p < c`, `0 < d`, and
`u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (p + 1)` for all `k ≥ 1`, then there
exists `β : ℕ → ℝ` with `Tendsto (fun k : ℕ ↦ (k : ℝ) ^ p * β k) atTop (𝓝 0)` such that
`u k ≤ d * (c - p)⁻¹ * (k : ℝ) ^ (-p) + β k` for all `k ≥ 1`. -/
theorem polyak_harmonic_recurrence {u : ℕ → ℝ}
    {p c d : ℝ} (hp : 0 < p) (hpc : p < c) (hd : 0 < d)
    (hrec : ∀ k ≥ 1, u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (p + 1)) :
    ∃ β : ℕ → ℝ,
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ p * β k) atTop (𝓝 0) ∧
        ∀ k ≥ 1, u k ≤ d * (c - p)⁻¹ * (k : ℝ) ^ (-p) + β k := by
  have hrec_ev : ∀ᶠ k in atTop,
      u (k + 1) ≤
        (1 - c / ((k : ℝ) + 0)) * u k + (d + (0 : ℝ)) / ((k : ℝ) + 0) ^ (p + 1) := by
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    simpa only [add_zero] using hrec k hk
  obtain ⟨β, hβ_lim, hβ_le⟩ :=
    tendsto_mul_rpow_sub_of_rec_harmonic le_rfl hp hpc hd.le tendsto_const_nhds hrec_ev
  refine ⟨β, ?_, fun k hk ↦ ?_⟩
  · simpa only [add_zero] using hβ_lim
  · have hk_pos : (0 : ℝ) < (k : ℝ) + 0 := by positivity
    have hle := hβ_le k hk_pos
    have hrpow : ((k : ℝ) ^ p)⁻¹ = (k : ℝ) ^ (-p) :=
      (Real.rpow_neg (Nat.cast_nonneg k) p).symm
    simpa only [add_zero, div_eq_mul_inv, mul_assoc, hrpow] using hle

/-- Shifted and perturbed Polyak harmonic contraction recurrence (`γ = 1`, eventual form): if
`0 < p`, `p < c`, `0 ≤ d`, `Tendsto η atTop (𝓝 0)`, and eventually
`u (k + 1) ≤ (1 - c / (1 + (k : ℝ))) * u k + (d + η k) / (1 + (k : ℝ)) ^ (p + 1)`, then there
exists `β : ℕ → ℝ` with `Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)) ^ p * β k) atTop (𝓝 0)` such that
`u k ≤ d / (c - p) / (1 + (k : ℝ)) ^ p + β k` for all `k : ℕ`. -/
theorem polyak_shifted_harmonic_recurrence_eventually {u η : ℕ → ℝ}
    {p c d : ℝ} (hp : 0 < p) (hpc : p < c) (hd : 0 ≤ d)
    (hη : Tendsto η atTop (𝓝 0))
    (hrec : ∀ᶠ k in atTop,
      u (k + 1) ≤
        (1 - c / (1 + (k : ℝ))) * u k + (d + η k) / (1 + (k : ℝ)) ^ (p + 1)) :
    ∃ β : ℕ → ℝ,
      Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)) ^ p * β k) atTop (𝓝 0) ∧
        ∀ k : ℕ, u k ≤ d / (c - p) / (1 + (k : ℝ)) ^ p + β k := by
  have hrec' : ∀ᶠ k in atTop,
      u (k + 1) ≤
        (1 - c / ((k : ℝ) + 1)) * u k + (d + η k) / ((k : ℝ) + 1) ^ (p + 1) := by
    refine hrec.mono fun k hk ↦ ?_
    simpa only [add_comm (k : ℝ) 1] using hk
  obtain ⟨β, hβ_lim, hβ_le⟩ :=
    tendsto_mul_rpow_sub_of_rec_harmonic zero_le_one hp hpc hd hη hrec'
  refine ⟨β, ?_, fun k ↦ ?_⟩
  · refine hβ_lim.congr fun k ↦ ?_
    rw [add_comm (k : ℝ) 1]
  · have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simpa only [add_comm (k : ℝ) 1] using hβ_le k hk_pos

/-- Shifted and perturbed Polyak harmonic contraction recurrence (`γ = 1`): if `0 < p`, `p < c`,
`0 ≤ d`, `Tendsto η atTop (𝓝 0)`, and
`u (k + 1) ≤ (1 - c / (1 + (k : ℝ))) * u k + (d + η k) / (1 + (k : ℝ)) ^ (p + 1)` for all
`k : ℕ`, then there exists `β : ℕ → ℝ` with
`Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)) ^ p * β k) atTop (𝓝 0)` such that
`u k ≤ d / (c - p) / (1 + (k : ℝ)) ^ p + β k` for all `k : ℕ`. -/
theorem polyak_shifted_harmonic_recurrence {u η : ℕ → ℝ}
    {p c d : ℝ} (hp : 0 < p) (hpc : p < c) (hd : 0 ≤ d)
    (hη : Tendsto η atTop (𝓝 0))
    (hrec : ∀ k : ℕ,
      u (k + 1) ≤
        (1 - c / (1 + (k : ℝ))) * u k + (d + η k) / (1 + (k : ℝ)) ^ (p + 1)) :
    ∃ β : ℕ → ℝ,
      Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)) ^ p * β k) atTop (𝓝 0) ∧
        ∀ k : ℕ, u k ≤ d / (c - p) / (1 + (k : ℝ)) ^ p + β k :=
  polyak_shifted_harmonic_recurrence_eventually hp hpc hd hη (Eventually.of_forall hrec)

/-! ### Active positive witness and critical boundary sharpness counterexample -/

private noncomputable def polyakShiftedWitnessSeq : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    (1 - 2 / (1 + (k : ℝ))) * polyakShiftedWitnessSeq k + 1 / (1 + (k : ℝ)) ^ 2

private noncomputable def polyakCriticalSeq : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    (1 - 1 / (1 + (k : ℝ))) * polyakCriticalSeq k + 1 / (1 + (k : ℝ)) ^ 2

/-- Positive non-vacuity witness for shifted Polyak harmonic contraction (`c = 2`, `p = 1`,
`d = 1`, `η = 0`): the sequence defined by `u 0 = 0` and
`u (k + 1) = (1 - 2 / (1 + (k : ℝ))) * u k + 1 / (1 + (k : ℝ)) ^ 2` is nonnegative, satisfies
`(1 + (k : ℝ)) * u k ≤ 1` for all `k ≠ 1` (with `(1 + (1 : ℝ)) * u 1 = 2`, hence
`(1 + (k : ℝ)) * u k ≤ 2` for all `k : ℕ`), and obeys Polyak's `o((1 + k)⁻¹)` bound with leading
constant `d / (c - p) = 1`. -/
private theorem polyak_shifted_witness :
    ∃ u : ℕ → ℝ,
      u 0 = 0 ∧
      (∀ k : ℕ, u (k + 1) = (1 - 2 / (1 + (k : ℝ))) * u k + 1 / (1 + (k : ℝ)) ^ 2) ∧
      (∀ k : ℕ, 0 ≤ u k) ∧
      (∀ k : ℕ, k ≠ 1 → (1 + (k : ℝ)) * u k ≤ 1) ∧
      (∀ k : ℕ, (1 + (k : ℝ)) * u k ≤ 2) ∧
      (∃ β : ℕ → ℝ,
        Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)) * β k) atTop (𝓝 0) ∧
          ∀ k : ℕ, u k ≤ 1 / (1 + (k : ℝ)) + β k) := by
  let u : ℕ → ℝ := polyakShiftedWitnessSeq
  have hu0 : u 0 = 0 := rfl
  have hrec : ∀ k : ℕ,
      u (k + 1) = (1 - 2 / (1 + (k : ℝ))) * u k + 1 / (1 + (k : ℝ)) ^ 2 := fun _ ↦ rfl
  have hu1 : u 1 = 1 := by
    rw [hrec 0, hu0]
    norm_num
  have hu2 : u 2 = 1 / 4 := by
    rw [hrec 1, hu1]
    norm_num
  have hu_ge2_nonneg : ∀ k : ℕ, 2 ≤ k → 0 ≤ u k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [hu2]
      norm_num
    | succ m hm ih =>
      rw [hrec m]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by linarith
      have hcoeff : 0 ≤ 1 - 2 / (1 + (m : ℝ)) := by
        rw [sub_nonneg, div_le_one h1m_pos]
        linarith
      positivity
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := by
    intro k
    rcases lt_trichotomy k 1 with hk0 | rfl | hk2
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      rw [hu0]
    · rw [hu1]
      norm_num
    · exact hu_ge2_nonneg k hk2
  have hbound_ge2 : ∀ k : ℕ, 2 ≤ k → (1 + (k : ℝ)) * u k ≤ 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [hu2]
      norm_num
    | succ m hm ih =>
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by linarith
      have hcoeff : 0 ≤ 1 - 2 / (1 + (m : ℝ)) := by
        rw [sub_nonneg, div_le_one h1m_pos]
        linarith
      have hum_le : u m ≤ 1 / (1 + (m : ℝ)) := (le_div_iff₀' h1m_pos).mpr ih
      have hstep : u (m + 1) ≤ (m : ℝ) / (1 + (m : ℝ)) ^ 2 := by
        calc
          u (m + 1)
            = (1 - 2 / (1 + (m : ℝ))) * u m + 1 / (1 + (m : ℝ)) ^ 2 := hrec m
          _ ≤ (1 - 2 / (1 + (m : ℝ))) * (1 / (1 + (m : ℝ))) + 1 / (1 + (m : ℝ)) ^ 2 := by
              gcongr
          _ = (m : ℝ) / (1 + (m : ℝ)) ^ 2 := by
              field_simp [h1m_pos.ne']
              ring
      have hcast : (1 + ((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 2 := by
        push_cast
        ring
      rw [hcast]
      calc
        ((m : ℝ) + 2) * u (m + 1)
          ≤ ((m : ℝ) + 2) * ((m : ℝ) / (1 + (m : ℝ)) ^ 2) := by
              gcongr
        _ = ((1 + (m : ℝ)) ^ 2 - 1) / (1 + (m : ℝ)) ^ 2 := by
              field_simp [h1m_pos.ne']
              ring
        _ ≤ 1 := by
              rw [div_le_one (sq_pos_of_pos h1m_pos)]
              linarith
  have hbound_ne1 : ∀ k : ℕ, k ≠ 1 → (1 + (k : ℝ)) * u k ≤ 1 := by
    intro k hk
    rcases lt_trichotomy k 1 with hk0 | rfl | hk2
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      rw [hu0, mul_zero]
      exact zero_le_one
    · exact absurd rfl hk
    · exact hbound_ge2 k hk2
  have hbound_all : ∀ k : ℕ, (1 + (k : ℝ)) * u k ≤ 2 := by
    intro k
    by_cases hk : k = 1
    · subst hk
      rw [hu1]
      norm_num
    · exact (hbound_ne1 k hk).trans one_le_two
  have hrec_ineq : ∀ k : ℕ,
      u (k + 1) ≤
        (1 - (2 : ℝ) / (1 + (k : ℝ))) * u k +
          ((1 : ℝ) + (0 : ℝ)) / (1 + (k : ℝ)) ^ ((1 : ℝ) + 1) := by
    intro k
    have hpow : (1 + (k : ℝ)) ^ ((1 : ℝ) + 1) = (1 + (k : ℝ)) ^ 2 := by
      norm_num
    rw [hrec k, add_zero, hpow]
  obtain ⟨β, hβ_lim, hβ_le⟩ :=
    polyak_shifted_harmonic_recurrence one_pos one_lt_two zero_le_one
      tendsto_const_nhds hrec_ineq
  refine ⟨u, hu0, hrec, hu_nonneg, hbound_ne1, hbound_all, β, ?_, ?_⟩
  · simpa only [Real.rpow_one] using hβ_lim
  · intro k
    have hdcp : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
    simpa only [Real.rpow_one, hdcp] using hβ_le k

/-- Critical boundary sharpness counterexample (`c = p = 1`, `d = 1`, `η = 0`): the sequence
defined by `u 0 = 0` and
`u (k + 1) = (1 - 1 / (1 + (k : ℝ))) * u k + 1 / (1 + (k : ℝ)) ^ 2` is nonnegative and satisfies
the exact recurrence with `c = p = 1` and `d = 1`, yet `(1 + (k : ℝ)) * u k` is unbounded above
because `(k : ℝ) * u k = ∑ j ∈ Finset.range k, 1 / (1 + (j : ℝ))` diverges to `+∞`, showing that
`p < c` cannot be relaxed to `p = c`. -/
theorem exists_not_polyak_bound_of_eq :
    ∃ u : ℕ → ℝ,
      u 0 = 0 ∧
      (∀ k : ℕ, u (k + 1) = (1 - 1 / (1 + (k : ℝ))) * u k + 1 / (1 + (k : ℝ)) ^ 2) ∧
      (∀ k : ℕ, 0 ≤ u k) ∧
      (¬ ∃ M : ℝ, ∀ k : ℕ, (1 + (k : ℝ)) * u k ≤ M) := by
  let u : ℕ → ℝ := polyakCriticalSeq
  have hu0 : u 0 = 0 := rfl
  have hrec : ∀ k : ℕ,
      u (k + 1) = (1 - 1 / (1 + (k : ℝ))) * u k + 1 / (1 + (k : ℝ)) ^ 2 := fun _ ↦ rfl
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := by
    intro k
    induction k with
    | zero =>
      rw [hu0]
    | succ m ih =>
      rw [hrec m]
      have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
      have h1m_ge1 : (1 : ℝ) ≤ 1 + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hcoeff : 0 ≤ 1 - 1 / (1 + (m : ℝ)) := sub_nonneg.mpr ((div_le_one h1m_pos).mpr h1m_ge1)
      positivity
  have hmul_eq : ∀ k : ℕ, (k : ℝ) * u k = ∑ j ∈ Finset.range k, 1 / (1 + (j : ℝ)) := by
    intro k
    induction k with
    | zero =>
      simp [hu0]
    | succ m ih =>
      have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
      have hcast : ((m + 1 : ℕ) : ℝ) = 1 + (m : ℝ) := by
        push_cast
        ring
      calc
        ((m + 1 : ℕ) : ℝ) * u (m + 1)
          = (1 + (m : ℝ)) * ((1 - 1 / (1 + (m : ℝ))) * u m + 1 / (1 + (m : ℝ)) ^ 2) := by
              rw [hcast, hrec m]
        _ = (m : ℝ) * u m + 1 / (1 + (m : ℝ)) := by
              field_simp [h1m_pos.ne']
              ring
        _ = (∑ j ∈ Finset.range m, 1 / (1 + (j : ℝ))) + 1 / (1 + (m : ℝ)) := by
              rw [ih]
        _ = ∑ j ∈ Finset.range (m + 1), 1 / (1 + (j : ℝ)) := by
              rw [Finset.sum_range_succ]
  have hnot_sum : ¬ Summable (fun j : ℕ ↦ 1 / (1 + (j : ℝ))) := by
    have hshift : (fun j : ℕ ↦ 1 / (1 + (j : ℝ))) = fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) := by
      ext j
      push_cast
      rw [add_comm]
    rw [hshift]
    exact (summable_nat_add_iff 1).not.mpr Real.not_summable_one_div_natCast
  have hdiv : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, 1 / (1 + (j : ℝ))) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ by positivity) |>.mp hnot_sum
  refine ⟨u, hu0, hrec, hu_nonneg, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := (hdiv.eventually (eventually_gt_atTop M)).exists
  have hle1 : ∑ j ∈ Finset.range k, 1 / (1 + (j : ℝ)) ≤ (1 + (k : ℝ)) * u k := by
    rw [← hmul_eq k]
    linarith [hu_nonneg k]
  linarith [hM k]

end PaperLib.Real
