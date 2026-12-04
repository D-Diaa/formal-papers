/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Normed.Affine.Isometry.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Cone-Bridge Slobodeckij Bounds and 1D Lower-Lipschitz Change of Variables

Measure-theoretic and geometric primitives for Savar\'e's (1998) `H^{1+r}` regularity proof on
bounded Lipschitz domains (`0 < r < 1 / 2`):

* A 1D lower-Lipschitz change-of-variables inequality on `(0, 1)` used to push surface-integral
  estimates into the boundary strip `\Sigma_h`.
* Dyadic-shell integrability of `‖h‖^{1 - n - 2r}` on `ball 0 R` for `0 < r < 1 / 2`.
* Far-pair Slobodeckij bounds on finite-measure sets.
* Interior all-directions shift-to-Slobodeckij bounds.
* The two-step cone-bridge lemma converting inward-cone shift bounds
  `∫_V ‖g(x + h) - g(x)‖^2 ≤ C ‖h‖` into full near-diagonal Slobodeckij `H^r` seminorm bounds on
  `V × V` via ball averaging.

## Main declarations
* `TauCeti.lintegral_Ioo_comp_le_of_mul_sub_le`: 1D lower-Lipschitz change-of-variables bound on
  `Ioo 0 1`.
* `TauCeti.lintegral_ball_norm_div_rpow_lt_top`: dyadic-shell convergence of
  `∫⁻ h in ball 0 R, ENNReal.ofReal (‖h‖ / ‖h‖^(n + 2r))` for `0 < r < 1/2`.
* `TauCeti.lintegral_slobodeckij_far_le`: far-pair Slobodeckij bound for `ρ ≤ ‖x - y‖`.
* `TauCeti.lintegral_slobodeckij_interior_le`: near-diagonal Slobodeckij bound from all-direction
  `O(‖h‖)` shift bounds.
* `TauCeti.inwardCone`: inward Lipschitz cone associated to an affine isometry chart `e` and
  Lipschitz constant `L`.
* `TauCeti.exists_slobodeckij_cone_bridge_const`: two-step cone-bridge near-diagonal Slobodeckij
  bound from inward-cone `O(‖h‖)` shift bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### 1D lower-Lipschitz change-of-variables inequality -/

/-- If `g : ℝ → ℝ` is measurable and expands distances from below on `(0, 1)` by a factor `c > 0`,
then the pushforward of `volume.restrict (Ioo 0 1)` by `g` is bounded by `c⁻¹ • volume`, so
`∫⁻ s in Ioo 0 1, H (g s) ≤ ENNReal.ofReal c⁻¹ * ∫⁻ t, H t` for every measurable `H`. -/
theorem lintegral_Ioo_comp_le_of_mul_sub_le {g : ℝ → ℝ} (hg : Measurable g)
    {c : ℝ} (hc : 0 < c)
    (hmono : ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1, s₁ ≤ s₂ → c * (s₂ - s₁) ≤ g s₂ - g s₁)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ s in Ioo (0 : ℝ) 1, H (g s) ≤ ENNReal.ofReal c⁻¹ * ∫⁻ t, H t := by
  have hdist : ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1,
      dist s₁ s₂ ≤ c⁻¹ * dist (g s₁) (g s₂) := by
    intro s₁ hs₁ s₂ hs₂
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s₁ s₂ with hle | hle
    · have h1 := hmono s₁ hs₁ s₂ hs₂ hle
      have h2 : c * |s₁ - s₂| ≤ |g s₁ - g s₂| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle),
          abs_sub_comm (g s₁), abs_of_nonneg (by nlinarith)]
        exact h1
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact h2
    · have h1 := hmono s₂ hs₂ s₁ hs₁ hle
      have h2 : c * |s₁ - s₂| ≤ |g s₁ - g s₂| := by
        rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg (by nlinarith)]
        exact h1
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact h2
  have hinj : InjOn g (Ioo (0 : ℝ) 1) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hd := hdist s₁ hs₁ s₂ hs₂
    rw [heq, dist_self, mul_zero] at hd
    exact dist_le_zero.1 hd
  let invg : ℝ → ℝ := Function.invFunOn g (Ioo (0 : ℝ) 1)
  have hleft : ∀ s ∈ Ioo (0 : ℝ) 1, invg (g s) = s := fun s hs ↦ by
    have hmem : g s ∈ g '' Ioo (0 : ℝ) 1 := ⟨s, hs, rfl⟩
    exact hinj (Function.invFunOn_mem hmem) hs (Function.invFunOn_eq hmem)
  let K : ℝ≥0 := ⟨c⁻¹, inv_nonneg.2 hc.le⟩
  have hLip : LipschitzOnWith K invg (g '' Ioo (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rcases ht₁ with ⟨s₁, hs₁, rfl⟩
    rcases ht₂ with ⟨s₂, hs₂, rfl⟩
    rw [hleft s₁ hs₁, hleft s₂ hs₂]
    exact hdist s₁ hs₁ s₂ hs₂
  have hvol1 : (μHE[1] : Measure ℝ) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)
    simpa [Module.finrank_self] using h
  have hmeas : (volume.restrict (Ioo (0 : ℝ) 1)).map g ≤ ENNReal.ofReal c⁻¹ • volume := by
    refine Measure.le_iff.2 fun S hS ↦ ?_
    rw [Measure.map_apply hg hS, Measure.restrict_apply (hg hS), smul_apply, smul_eq_mul]
    have hsub : g ⁻¹' S ∩ Ioo (0 : ℝ) 1 ⊆ invg '' (S ∩ g '' Ioo (0 : ℝ) 1) := by
      rintro s ⟨hsS, hsI⟩
      exact ⟨g s, ⟨hsS, ⟨s, hsI, rfl⟩⟩, hleft s hsI⟩
    calc
      volume (g ⁻¹' S ∩ Ioo (0 : ℝ) 1)
          ≤ volume (invg '' (S ∩ g '' Ioo (0 : ℝ) 1)) := measure_mono hsub
      _ = μHE[1] (invg '' (S ∩ g '' Ioo (0 : ℝ) 1)) := by rw [hvol1]
      _ ≤ (K : ℝ≥0∞) ^ 1 * μHE[1] (S ∩ g '' Ioo (0 : ℝ) 1) :=
          (hLip.mono inter_subset_right).euclideanHausdorffMeasure_image_le 1
      _ = ENNReal.ofReal c⁻¹ * volume (S ∩ g '' Ioo (0 : ℝ) 1) := by
          rw [pow_one, hvol1, ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.2 hc.le)]; rfl
      _ ≤ ENNReal.ofReal c⁻¹ * volume S :=
          mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) zero_le
  calc
    ∫⁻ s in Ioo (0 : ℝ) 1, H (g s)
        = ∫⁻ t, H t ∂((volume.restrict (Ioo (0 : ℝ) 1)).map g) := (lintegral_map hH hg).symm
    _ ≤ ∫⁻ t, H t ∂(ENNReal.ofReal c⁻¹ • volume) := lintegral_mono' hmeas le_rfl
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ t, H t := by rw [lintegral_smul_measure, smul_eq_mul]

/-! ### Dyadic-shell integrability and far-pair Slobodeckij bound -/

section GenericSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- Dyadic-shell integrability of `‖h‖ / ‖h‖^(n + 2r)` on `ball 0 R` for `0 < r < 1 / 2`. -/
theorem lintegral_ball_norm_div_rpow_lt_top {R r : ℝ} (hR : 0 < R) (hr0 : 0 < r)
    (hrhalf : r < 1 / 2) :
    (∫⁻ h in ball (0 : X) R,
      ENNReal.ofReal (‖h‖ / ‖h‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r))) < ⊤ := by
  let n : ℕ := Module.finrank ℝ X
  let α : ℝ := (n : ℝ) + 2 * r
  have hα_pos : 0 < α := by positivity
  let f : X → ℝ≥0∞ := fun h ↦ ENNReal.ofReal (‖h‖ / ‖h‖ ^ α)
  have hf0 : f 0 = 0 := by
    simp [f, Real.zero_rpow hα_pos.ne']
  -- Decompose `ball 0 R \ {0}` into dyadic shells `R * 2^{-(k+1)} ≤ ‖h‖ < R * 2^{-k}`.
  let A : ℕ → Set X := fun k ↦
    ball (0 : X) (R * (2 : ℝ)⁻¹ ^ k) \ ball (0 : X) (R * (2 : ℝ)⁻¹ ^ (k + 1))
  have hcover : ball (0 : X) R \ ({0} : Set X) ⊆ ⋃ k : ℕ, A k := by
    intro h hh
    have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.2 hh.2
    have hnorm_lt : ‖h‖ < R := by simpa [mem_ball_zero_iff] using hh.1
    have htend : Tendsto (fun k : ℕ ↦ R * (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := (h1.comp (tendsto_add_atTop_nat 1)).const_mul R
      simpa using h2
    have hex : ∃ k : ℕ, R * (2 : ℝ)⁻¹ ^ (k + 1) ≤ ‖h‖ := by
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hnorm_pos)).exists
      exact ⟨k, hk.le⟩
    classical
    set k := Nat.find hex with hk_def
    have hk_le : R * (2 : ℝ)⁻¹ ^ (k + 1) ≤ ‖h‖ := Nat.find_spec hex
    have hk_lt : ‖h‖ < R * (2 : ℝ)⁻¹ ^ k := by
      cases hk : k with
      | zero => simpa using hnorm_lt
      | succ m =>
        have hnot : ¬ (R * (2 : ℝ)⁻¹ ^ (m + 1) ≤ ‖h‖) :=
          Nat.find_min hex (by rw [← hk_def, hk]; exact Nat.lt_succ_self m)
        exact lt_of_not_ge hnot
    refine mem_iUnion.2 ⟨k, ?_⟩
    exact ⟨by simpa [mem_ball_zero_iff] using hk_lt, by simpa [mem_ball_zero_iff] using hk_le⟩
  have hdrop0 : ∫⁻ h in ball (0 : X) R, f h ≤ ∫⁻ h in ball (0 : X) R \ ({0} : Set X), f h := by
    rw [← lintegral_indicator measurableSet_ball,
      ← lintegral_indicator (measurableSet_ball.diff (measurableSet_singleton 0))]
    refine lintegral_mono fun h ↦ ?_
    by_cases h0 : h = 0
    · subst h0; by_cases hmem : (0 : X) ∈ ball (0 : X) R <;> simp [hmem, hf0]
    · by_cases hmem : h ∈ ball (0 : X) R <;> simp [hmem, h0]
  have hshell : ∀ k : ℕ, ∫⁻ h in A k, f h ≤
      ENNReal.ofReal ((2 : ℝ) ^ α * R ^ (1 - 2 * r)) * volume (ball (0 : X) 1) *
        (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (1 - 2 * r))) ^ k := by
    intro k
    let ρ : ℝ := R * (2 : ℝ)⁻¹ ^ k
    have hρ_pos : 0 < ρ := mul_pos hR (pow_pos (by norm_num) k)
    have hρ2_pos : 0 < ρ / 2 := half_pos hρ_pos
    have hbound : ∀ h ∈ A k, f h ≤ ENNReal.ofReal (ρ / (ρ / 2) ^ α) := by
      intro h hh
      simp only [A, Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hh
      have hρ2_le : ρ / 2 ≤ ‖h‖ := by
        simpa [ρ, pow_succ, mul_assoc, div_eq_mul_inv] using hh.2
      refine ENNReal.ofReal_le_ofReal ?_
      exact div_le_div₀ hρ_pos.le hh.1.le (Real.rpow_pos_of_pos hρ2_pos α)
        (Real.rpow_le_rpow hρ2_pos.le hρ2_le hα_pos.le)
    have hvol : volume (A k) ≤ ENNReal.ofReal (ρ ^ n) * volume (ball (0 : X) 1) := by
      calc
        volume (A k) ≤ volume (ball (0 : X) ρ) := measure_mono sdiff_subset
        _ = ENNReal.ofReal (ρ ^ n) * volume (ball (0 : X) 1) :=
            volume.addHaar_ball_of_pos (0 : X) hρ_pos
    have hstep1 : ∫⁻ h in A k, f h ≤
        ENNReal.ofReal (ρ / (ρ / 2) ^ α) * (ENNReal.ofReal (ρ ^ n) * volume (ball (0 : X) 1)) := by
      calc
        ∫⁻ h in A k, f h ≤ ∫⁻ _ in A k, ENNReal.ofReal (ρ / (ρ / 2) ^ α) :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hbound
        _ = ENNReal.ofReal (ρ / (ρ / 2) ^ α) * volume (A k) := by rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (ρ / (ρ / 2) ^ α) *
              (ENNReal.ofReal (ρ ^ n) * volume (ball (0 : X) 1)) :=
            mul_le_mul_of_nonneg_left hvol zero_le
    have halg : ρ / (ρ / 2) ^ α * ρ ^ n =
        (2 : ℝ) ^ α * R ^ (1 - 2 * r) * ((2 : ℝ)⁻¹ ^ (1 - 2 * r)) ^ k := by
      have hpow2 : (ρ / 2) ^ α = ρ ^ α / (2 : ℝ) ^ α :=
        Real.div_rpow hρ_pos.le (by norm_num) α
      have hrpow_n : ρ ^ n = ρ ^ (n : ℝ) := (Real.rpow_natCast ρ n).symm
      have hcomb : ρ / (ρ / 2) ^ α * ρ ^ n = (2 : ℝ) ^ α * ρ ^ (1 - 2 * r) := by
        rw [hpow2, hrpow_n, div_div_eq_mul_div, mul_comm ρ ((2 : ℝ) ^ α), mul_div_assoc, mul_assoc]
        congr 1
        have h1 : ρ / ρ ^ α * ρ ^ (n : ℝ) = ρ ^ (1 : ℝ) * ρ ^ (n : ℝ) / ρ ^ α := by
          rw [Real.rpow_one]; ring
        rw [h1, ← Real.rpow_add hρ_pos, ← Real.rpow_sub hρ_pos]
        congr 1; simp only [α]; ring
      rw [hcomb, mul_assoc]
      congr 1
      have hρ_split : ρ ^ (1 - 2 * r) = R ^ (1 - 2 * r) * ((2 : ℝ)⁻¹ ^ k) ^ (1 - 2 * r) :=
        Real.mul_rpow hR.le (pow_nonneg (by norm_num) k)
      rw [hρ_split]
      congr 1
      rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) k, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    calc
      ∫⁻ h in A k, f h
          ≤ ENNReal.ofReal (ρ / (ρ / 2) ^ α) *
              (ENNReal.ofReal (ρ ^ n) * volume (ball (0 : X) 1)) := hstep1
      _ = ENNReal.ofReal (ρ / (ρ / 2) ^ α * ρ ^ n) * volume (ball (0 : X) 1) := by
          rw [← mul_assoc, ENNReal.ofReal_mul (div_nonneg hρ_pos.le
            (Real.rpow_nonneg hρ2_pos.le α))]
      _ = ENNReal.ofReal ((2 : ℝ) ^ α * R ^ (1 - 2 * r) * ((2 : ℝ)⁻¹ ^ (1 - 2 * r)) ^ k) *
            volume (ball (0 : X) 1) := by rw [halg]
      _ = ENNReal.ofReal ((2 : ℝ) ^ α * R ^ (1 - 2 * r)) * volume (ball (0 : X) 1) *
            (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (1 - 2 * r))) ^ k := by
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) α)
                (Real.rpow_nonneg hR.le _)),
              ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
          ring
  let q : ℝ := (2 : ℝ)⁻¹ ^ (1 - 2 * r)
  have hq_lt_one : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hq_enn : ENNReal.ofReal q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hq_lt_one
  have hsum_lt_top : (∑' k : ℕ, (ENNReal.ofReal q) ^ k) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt hq_enn)
  calc
    ∫⁻ h in ball (0 : X) R, f h
        ≤ ∫⁻ h in ball (0 : X) R \ ({0} : Set X), f h := hdrop0
    _ ≤ ∫⁻ h in ⋃ k : ℕ, A k, f h := lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ h in A k, f h := lintegral_iUnion_le A f
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ α * R ^ (1 - 2 * r)) *
          volume (ball (0 : X) 1) * (ENNReal.ofReal q) ^ k) := tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ α * R ^ (1 - 2 * r)) *
          volume (ball (0 : X) 1) * ∑' k : ℕ, (ENNReal.ofReal q) ^ k := ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) hsum_lt_top

/-- Far-pair Slobodeckij bound: for `ρ > 0` and `r > 0`, the pairs `(x, y) ∈ Ω × Ω` with
`ρ ≤ ‖x - y‖` contribute at most `(4 / ρ^(n + 2r)) * vol(Ω) * ∫_Ω ‖g‖^2`. -/
theorem lintegral_slobodeckij_far_le {Ω : Set X} {ρ r : ℝ} (hρ : 0 < ρ) (hr0 : 0 < r)
    {g : X → X} (hg : Measurable g) :
    ∫⁻ x in Ω, ∫⁻ y in Ω,
      ({p : X × X | ρ ≤ ‖p.1 - p.2‖}.indicator
        (fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 /
          ‖p.1 - p.2‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r))) (x, y)) ≤
      ENNReal.ofReal (4 / ρ ^ ((Module.finrank ℝ X : ℝ) + 2 * r)) *
        volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2) := by
  let α : ℝ := (Module.finrank ℝ X : ℝ) + 2 * r
  have hα_pos : 0 < α := by positivity
  have hρa_pos : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ α
  have hpt : ∀ x y : X,
      ({p : X × X | ρ ≤ ‖p.1 - p.2‖}.indicator
        (fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α)) (x, y)) ≤
      ENNReal.ofReal (2 / ρ ^ α) *
        (ENNReal.ofReal (‖g x‖ ^ 2) + ENNReal.ofReal (‖g y‖ ^ 2)) := by
    intro x y
    by_cases hxy : ρ ≤ ‖x - y‖
    · simp only [mem_ofPred_eq, hxy, indicator_of_mem]
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_mul (div_nonneg (by norm_num) hρa_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ‖g x - g y‖ ^ 2 ≤ 2 * (‖g x‖ ^ 2 + ‖g y‖ ^ 2) := by
        have htri : ‖g x - g y‖ ≤ ‖g x‖ + ‖g y‖ := norm_sub_le (g x) (g y)
        nlinarith [sq_nonneg (‖g x‖ - ‖g y‖), norm_nonneg (g x - g y)]
      calc
        ‖g x - g y‖ ^ 2 / ‖x - y‖ ^ α
            ≤ (2 * (‖g x‖ ^ 2 + ‖g y‖ ^ 2)) / ρ ^ α :=
              div_le_div₀ (by positivity) hsq hρa_pos (Real.rpow_le_rpow hρ.le hxy hα_pos.le)
        _ = 2 / ρ ^ α * (‖g x‖ ^ 2 + ‖g y‖ ^ 2) := by ring
    · simp only [mem_ofPred_eq, hxy, indicator_of_notMem, not_false_eq_true, zero_le]
  have hmeas_g : Measurable fun x : X ↦ ENNReal.ofReal (‖g x‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hg.norm).pow_const 2)
  have hinner_add : ∀ x : X,
      ∫⁻ y in Ω, (ENNReal.ofReal (‖g x‖ ^ 2) + ENNReal.ofReal (‖g y‖ ^ 2)) =
        ENNReal.ofReal (‖g x‖ ^ 2) * volume Ω + ∫⁻ y in Ω, ENNReal.ofReal (‖g y‖ ^ 2) :=
    fun x ↦ by rw [lintegral_add_left measurable_const, setLIntegral_const]
  calc
    ∫⁻ x in Ω, ∫⁻ y in Ω,
        ({p : X × X | ρ ≤ ‖p.1 - p.2‖}.indicator
          (fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α)) (x, y))
        ≤ ∫⁻ x in Ω, ∫⁻ y in Ω,
            ENNReal.ofReal (2 / ρ ^ α) *
              (ENNReal.ofReal (‖g x‖ ^ 2) + ENNReal.ofReal (‖g y‖ ^ 2)) :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ENNReal.ofReal (2 / ρ ^ α) *
          ∫⁻ x in Ω, (ENNReal.ofReal (‖g x‖ ^ 2) * volume Ω +
            ∫⁻ y in Ω, ENNReal.ofReal (‖g y‖ ^ 2)) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hinner_add]
    _ = ENNReal.ofReal (2 / ρ ^ α) *
          (volume Ω * (∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2)) +
            volume Ω * (∫⁻ y in Ω, ENNReal.ofReal (‖g y‖ ^ 2))) := by
          congr 1
          rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ hmeas_g,
            setLIntegral_const, mul_comm (∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2)) (volume Ω)]
    _ = ENNReal.ofReal (4 / ρ ^ α) * volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2) := by
          rw [← two_mul, ← mul_assoc, ← mul_assoc,
            show ENNReal.ofReal (2 / ρ ^ α) * 2 = ENNReal.ofReal (4 / ρ ^ α) by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul (div_nonneg (by norm_num) hρa_pos.le)]
              congr 1; ring]

/-- Interior all-directions shift-to-Slobodeckij bound: if `∫⁻_{V} ‖g(x + h) - g(x)‖^2 ≤ C ‖h‖`
for all `h ∈ ball 0 ρ`, then the near-diagonal Slobodeckij integral on `V × V` is bounded by
`(∫⁻_{ball 0 ρ} ‖h‖ / ‖h‖^(n + 2r)) * C`. -/
theorem lintegral_slobodeckij_interior_le {V : Set X} {ρ r C : ℝ} (hr0 : 0 < r)
    {g : X → X} (hg : Measurable g)
    (hshift : ∀ h ∈ ball (0 : X) ρ,
      ∫⁻ x in V, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) ≤ ENNReal.ofReal (C * ‖h‖)) :
    ∫⁻ x in V, ∫⁻ y in V,
      ({p : X × X | ‖p.1 - p.2‖ < ρ}.indicator
        (fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 /
          ‖p.1 - p.2‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r))) (x, y)) ≤
      (∫⁻ h in ball (0 : X) ρ,
        ENNReal.ofReal (‖h‖ / ‖h‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r))) *
        ENNReal.ofReal C := by
  let α : ℝ := (Module.finrank ℝ X : ℝ) + 2 * r
  have hα_pos : 0 < α := by positivity
  have hmeas_F : Measurable fun p : X × X ↦
      ENNReal.ofReal (‖g (p.1 + p.2) - g p.1‖ ^ 2 / ‖p.2‖ ^ α) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · exact (((hg.comp measurable_add).sub (hg.comp measurable_fst)).norm).pow_const 2
    · exact (measurable_snd.norm).pow_const α
  calc
    ∫⁻ x in V, ∫⁻ y in V,
        ({p : X × X | ‖p.1 - p.2‖ < ρ}.indicator
          (fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α)) (x, y))
        ≤ ∫⁻ x in V, ∫⁻ y,
            ({p : X × X | ‖p.1 - p.2‖ < ρ}.indicator
              (fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α)) (x, y)) :=
          lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in V, ∫⁻ h in ball (0 : X) ρ,
          ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2 / ‖h‖ ^ α) := by
          refine lintegral_congr fun x ↦ ?_
          rw [← lintegral_add_left_eq_self _ x, ← lintegral_indicator measurableSet_ball]
          refine lintegral_congr fun h ↦ ?_
          have hnorm : ‖x - (x + h)‖ = ‖h‖ := by
            rw [sub_add_cancel_left, norm_neg]
          have hgdiff : ‖g x - g (x + h)‖ = ‖g (x + h) - g x‖ := norm_sub_rev _ _
          by_cases hh : h ∈ ball (0 : X) ρ
          · have hlt : (x, x + h) ∈ {p : X × X | ‖p.1 - p.2‖ < ρ} := by
              rw [mem_ofPred_eq, hnorm]; simpa [mem_ball_zero_iff] using hh
            rw [indicator_of_mem hlt, indicator_of_mem hh, hnorm, hgdiff]
          · have hlt : (x, x + h) ∉ {p : X × X | ‖p.1 - p.2‖ < ρ} := by
              rw [mem_ofPred_eq, hnorm]; simpa [mem_ball_zero_iff] using hh
            rw [indicator_of_notMem hlt, indicator_of_notMem hh]
    _ = ∫⁻ h in ball (0 : X) ρ, ∫⁻ x in V,
          ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2 / ‖h‖ ^ α) :=
          lintegral_lintegral_swap hmeas_F.aemeasurable
    _ ≤ ∫⁻ h in ball (0 : X) ρ,
          ENNReal.ofReal (‖h‖ / ‖h‖ ^ α) * ENNReal.ofReal C := by
          refine setLIntegral_mono' measurableSet_ball fun h hh ↦ ?_
          have hsplit : ∀ x, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2 / ‖h‖ ^ α) =
              ENNReal.ofReal (1 / ‖h‖ ^ α) * ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) := fun x ↦ by
            rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg h) α)),
              one_div_mul_eq_div]
          simp_rw [hsplit]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          calc
            ENNReal.ofReal (1 / ‖h‖ ^ α) *
                ∫⁻ x in V, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2)
                ≤ ENNReal.ofReal (1 / ‖h‖ ^ α) * ENNReal.ofReal (C * ‖h‖) :=
                  mul_le_mul_of_nonneg_left (hshift h hh) zero_le
            _ = ENNReal.ofReal (‖h‖ / ‖h‖ ^ α) * ENNReal.ofReal C := by
                  rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one
                        (Real.rpow_nonneg (norm_nonneg h) α)),
                    ← ENNReal.ofReal_mul (div_nonneg (norm_nonneg h)
                        (Real.rpow_nonneg (norm_nonneg h) α))]
                  congr 1; ring
    _ = (∫⁻ h in ball (0 : X) ρ, ENNReal.ofReal (‖h‖ / ‖h‖ ^ α)) * ENNReal.ofReal C :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

end GenericSpace

/-! ### Two-step cone-bridge Slobodeckij bound -/

section ConeBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Inward Lipschitz cone associated to a boundary chart affine isometry `e` and Lipschitz constant
`L`: vectors `h` whose chart-normal component dominates `(L + 1)` times their tangential norm. -/
def inwardCone (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (L : ℝ≥0) :
    Set (WithLp 2 (ℝ × E)) :=
  {h | ((L : ℝ) + 1) * ‖(e.linearIsometryEquiv h).snd‖ ≤ (e.linearIsometryEquiv h).fst}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Membership in `inwardCone`. -/
@[simp]
theorem mem_inwardCone {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {L : ℝ≥0}
    {h : WithLp 2 (ℝ × E)} :
    h ∈ inwardCone e L ↔
      ((L : ℝ) + 1) * ‖(e.linearIsometryEquiv h).snd‖ ≤ (e.linearIsometryEquiv h).fst := Iff.rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `inwardCone e L` is closed, hence Borel measurable. -/
theorem isClosed_inwardCone (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (L : ℝ≥0) :
    IsClosed (inwardCone e L) := by
  refine isClosed_le ?_ ?_
  · exact continuous_const.mul
      (((WithLp.continuous_snd 2 ℝ E).comp e.linearIsometryEquiv.continuous).norm)
  · exact (WithLp.continuous_fst 2 ℝ E).comp e.linearIsometryEquiv.continuous

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Auxiliary geometric bridge: for any `x, y` with `d = ‖x - y‖ > 0` and any `z` in the shifted
midpoint ball `ball ((1/2)•(x+y) + ((L+2)d)•v) (d/4)`, the displacement `z - x` lies in
`inwardCone e L` and satisfies `d < ‖z - x‖ < (L + 3) d`. -/
private lemma cone_bridge_ball_geom (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (L : ℝ≥0)
    {x y z : WithLp 2 (ℝ × E)} (hxy : 0 < ‖x - y‖)
    (hz : z ∈ ball ((1 / 2 : ℝ) • (x + y) +
      (((L : ℝ) + 2) * ‖x - y‖) • e.linearIsometryEquiv.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E))))
      (‖x - y‖ / 4)) :
    z - x ∈ inwardCone e L ∧ ‖x - y‖ < ‖z - x‖ ∧ ‖z - x‖ < ((L : ℝ) + 3) * ‖x - y‖ := by
  let d : ℝ := ‖x - y‖
  let v : WithLp 2 (ℝ × E) := e.linearIsometryEquiv.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
  let c : WithLp 2 (ℝ × E) := (1 / 2 : ℝ) • (x + y) + (((L : ℝ) + 2) * d) • v
  let w : WithLp 2 (ℝ × E) := z - c
  have hw : ‖w‖ < d / 4 := by
    simpa [w, c, d, v, mem_ball, dist_eq_norm] using hz
  let u : WithLp 2 (ℝ × E) := (1 / 2 : ℝ) • (y - x) + w
  have hzx_eq : z - x = u + (((L : ℝ) + 2) * d) • v := by
    have hmid : (1 / 2 : ℝ) • (x + y) - x = (1 / 2 : ℝ) • (y - x) := by
      rw [smul_add, smul_sub]
      module
    calc
      z - x = (z - c) + (c - x) := by abel
      _ = w + (((1 / 2 : ℝ) • (x + y) - x) + (((L : ℝ) + 2) * d) • v) := by
          simp only [w, c]; abel
      _ = u + (((L : ℝ) + 2) * d) • v := by rw [hmid]; simp only [u]; abel
  have hu : ‖u‖ < (3 / 4 : ℝ) * d := by
    have h1 : ‖(1 / 2 : ℝ) • (y - x)‖ = (1 / 2 : ℝ) * d := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_sub_rev]
    calc
      ‖u‖ ≤ ‖(1 / 2 : ℝ) • (y - x)‖ + ‖w‖ := norm_add_le _ _
      _ < (1 / 2 : ℝ) * d + d / 4 := by linarith
      _ = (3 / 4 : ℝ) * d := by ring
  let T := e.linearIsometryEquiv
  have hTu : ‖T u‖ < (3 / 4 : ℝ) * d := by simpa [T] using hu
  have hTv : T v = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by simp [T, v]
  have hTzx : T (z - x) = T u + (((L : ℝ) + 2) * d) • WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by
    rw [hzx_eq, map_add, map_smul, hTv]
  have hfst_le : ∀ q : WithLp 2 (ℝ × E), |q.fst| ≤ ‖q‖ := fun q ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg q)
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    linarith [sq_nonneg ‖q.snd‖]
  have hsnd_le : ∀ q : WithLp 2 (ℝ × E), ‖q.snd‖ ≤ ‖q‖ := fun q ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg q)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖q.fst‖]
  have hfst_u : |(T u).fst| ≤ ‖T u‖ := hfst_le (T u)
  have hsnd_u : ‖(T u).snd‖ ≤ ‖T u‖ := hsnd_le (T u)
  have hfst_zx : (T (z - x)).fst = (T u).fst + ((L : ℝ) + 2) * d := by
    simp [hTzx]
  have hsnd_zx : (T (z - x)).snd = (T u).snd := by
    simp [hTzx]
  have hfst_gt : ((L : ℝ) + 5 / 4) * d < (T (z - x)).fst := by
    have hlow : -((3 / 4 : ℝ) * d) < (T u).fst := by
      linarith [(abs_le.1 hfst_u).1, hTu]
    linarith
  have hsnd_lt : ‖(T (z - x)).snd‖ < (3 / 4 : ℝ) * d := by
    rw [hsnd_zx]; exact hsnd_u.trans_lt hTu
  have hcone : z - x ∈ inwardCone e L := by
    rw [mem_inwardCone]
    have hL : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
    nlinarith
  have hlow_norm : d < ‖z - x‖ := by
    have h1 : |(T (z - x)).fst| ≤ ‖T (z - x)‖ := hfst_le (T (z - x))
    have h2 : ‖T (z - x)‖ = ‖z - x‖ := T.norm_map (z - x)
    have hL : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
    have hpos : 0 < (T (z - x)).fst := by nlinarith
    rw [abs_of_pos hpos, h2] at h1
    nlinarith
  have hhigh_norm : ‖z - x‖ < ((L : ℝ) + 3) * d := by
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
        rw [← T.norm_map v, hTv, WithLp.prod_norm_sq_eq_of_L2]
        simp
      exact (sq_eq_sq₀ (norm_nonneg v) zero_le_one).1 hsq
    have hL : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
    calc
      ‖z - x‖ ≤ ‖u‖ + ‖(((L : ℝ) + 2) * d) • v‖ := by rw [hzx_eq]; exact norm_add_le _ _
      _ = ‖u‖ + ((L : ℝ) + 2) * d := by
          rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
      _ < (3 / 4 : ℝ) * d + ((L : ℝ) + 2) * d := by linarith
      _ < ((L : ℝ) + 3) * d := by nlinarith
  exact ⟨hcone, hlow_norm, hhigh_norm⟩

/-- **Two-step cone-bridge Slobodeckij bound**: there is a finite constant `K` depending only on
`E`, `L`, `ρ > 0`, and `r ∈ (0, 1 / 2)` such that for ANY chart affine isometry `e`, measurable set
`V`, measurable `g`, and constant `C ≥ 0`, if `∫⁻_{V} ‖g(x + h) - g(x)‖^2 ≤ C ‖h‖` holds for all
inward-cone shifts `h ∈ inwardCone e L ∩ ball 0 ((L + 3) * ρ)`, then the near-diagonal Slobodeckij
integral of `g` on `V × V` (`‖x - y‖ < ρ`) is bounded by `K * ENNReal.ofReal C`. -/
theorem exists_slobodeckij_cone_bridge_const (L : ℝ≥0) {ρ r : ℝ} (hρ : 0 < ρ) (hr0 : 0 < r)
    (hrhalf : r < 1 / 2) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (V : Set (WithLp 2 (ℝ × E)))
        (g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) (_hg : Measurable g) {C : ℝ} (_hC : 0 ≤ C),
        (∀ h ∈ inwardCone e L ∩ ball (0 : WithLp 2 (ℝ × E)) (((L : ℝ) + 3) * ρ),
          ∫⁻ x in V, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) ≤ ENNReal.ofReal (C * ‖h‖)) →
        ∫⁻ x in V, ∫⁻ y in V,
          ({p : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) | ‖p.1 - p.2‖ < ρ}.indicator
            (fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 /
              ‖p.1 - p.2‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r))) (x, y)) ≤
          K * ENNReal.ofReal C := by
  let X := WithLp 2 (ℝ × E)
  let n : ℕ := Module.finrank ℝ X
  let R : ℝ := ((L : ℝ) + 3) * ρ
  have hR_pos : 0 < R := mul_pos (by positivity) hρ
  let I_shell : ℝ≥0∞ :=
    ∫⁻ h in ball (0 : X) R, ENNReal.ofReal (‖h‖ / ‖h‖ ^ ((n : ℝ) + 2 * r))
  have hI_lt_top : I_shell < ⊤ := lintegral_ball_norm_div_rpow_lt_top hR_pos hr0 hrhalf
  let c_const : ℝ := 4 * (4 : ℝ) ^ n * ((L : ℝ) + 3) ^ (2 * (n : ℝ) + 2 * r)
  refine ⟨ENNReal.ofReal c_const * I_shell,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_lt_top, ?_⟩
  intro e V g hg C hC hshift
  let α : ℝ := (n : ℝ) + 2 * r
  let β : ℝ := 2 * (n : ℝ) + 2 * r
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  let v : X := e.linearIsometryEquiv.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
  let center : X → X → X := fun x y ↦ (1 / 2 : ℝ) • (x + y) + (((L : ℝ) + 2) * ‖x - y‖) • v
  have hcenter_symm : ∀ x y : X, center y x = center x y := fun x y ↦ by
    simp only [center, add_comm y x, norm_sub_rev]
  let ω : ℝ≥0∞ := volume (ball (0 : X) 1)
  have hω_pos : ω ≠ 0 := (measure_ball_pos volume (0 : X) zero_lt_one).ne'
  have hω_top : ω ≠ ⊤ := measure_ball_lt_top.ne
  -- Open indicator predicate `A(x, y, z) ↔ 0 < ‖x - y‖ < ρ ∧ z ∈ ball (center x y) (‖x - y‖ / 4)`.
  let S_open : Set ((X × X) × X) :=
    {t | 0 < ‖t.1.1 - t.1.2‖ ∧ ‖t.1.1 - t.1.2‖ < ρ ∧
      dist t.2 (center t.1.1 t.1.2) < ‖t.1.1 - t.1.2‖ / 4}
  have hS_open : IsOpen S_open := by
    have hcont_norm : Continuous fun t : (X × X) × X ↦ ‖t.1.1 - t.1.2‖ :=
      ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).norm
    have hcont_center : Continuous fun t : (X × X) × X ↦ center t.1.1 t.1.2 := by
      dsimp only [center]; fun_prop
    have hcont_dist : Continuous fun t : (X × X) × X ↦ dist t.2 (center t.1.1 t.1.2) :=
      continuous_snd.dist hcont_center
    exact (isOpen_lt continuous_const hcont_norm).inter
      ((isOpen_lt hcont_norm continuous_const).inter
        (isOpen_lt hcont_dist (hcont_norm.div_const 4)))
  let Φ₁ : (X × X) × X → ℝ≥0∞ :=
    S_open.indicator fun t ↦ ENNReal.ofReal (‖g t.2 - g t.1.1‖ ^ 2 / ‖t.1.1 - t.1.2‖ ^ β)
  let Φ₂ : (X × X) × X → ℝ≥0∞ :=
    S_open.indicator fun t ↦ ENNReal.ofReal (‖g t.2 - g t.1.2‖ ^ 2 / ‖t.1.1 - t.1.2‖ ^ β)
  have hΦ₁_meas : Measurable Φ₁ := by
    refine Measurable.indicator ?_ hS_open.measurableSet
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · exact (((hg.comp measurable_snd).sub
        (hg.comp (measurable_fst.comp measurable_fst))).norm).pow_const 2
    · exact (((measurable_fst.comp measurable_fst).sub
        (measurable_snd.comp measurable_fst)).norm).pow_const β
  have hΦ₂_meas : Measurable Φ₂ := by
    refine Measurable.indicator ?_ hS_open.measurableSet
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · exact (((hg.comp measurable_snd).sub
        (hg.comp (measurable_snd.comp measurable_fst))).norm).pow_const 2
    · exact (((measurable_fst.comp measurable_fst).sub
        (measurable_snd.comp measurable_fst)).norm).pow_const β
  -- Step 1: Pointwise averaging over `B_{x,y}` for every `(x, y)`.
  have hpt : ∀ x y : X,
      ({p : X × X | ‖p.1 - p.2‖ < ρ}.indicator
        (fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α)) (x, y)) ≤
      ω⁻¹ * ENNReal.ofReal (2 * (4 : ℝ) ^ n) *
        ((∫⁻ z, Φ₁ ((x, y), z)) + (∫⁻ z, Φ₂ ((x, y), z))) := by
    intro x y
    by_cases hlt : ‖x - y‖ < ρ
    · simp only [mem_ofPred_eq, hlt, indicator_of_mem]
      rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hd0 | hd_pos
      · have hxy : x = y := sub_eq_zero.1 (norm_eq_zero.1 hd0.symm)
        subst hxy
        simp [Real.zero_rpow hα_pos.ne']
      · let d : ℝ := ‖x - y‖
        let B : Set X := ball (center x y) (d / 4)
        have hvolB : volume B = ENNReal.ofReal ((d / 4) ^ n) * ω :=
          volume.addHaar_ball_of_pos (center x y) (by positivity)
        have hscale :
            ω⁻¹ * ENNReal.ofReal ((4 : ℝ) ^ n / d ^ β) * volume B =
              ENNReal.ofReal (1 / d ^ α) := by
          rw [hvolB, mul_assoc (ω⁻¹), mul_comm (ENNReal.ofReal ((4 : ℝ) ^ n / d ^ β)),
            ← mul_assoc (ω⁻¹), mul_comm (ω⁻¹) (ENNReal.ofReal ((d / 4) ^ n) * ω),
            mul_assoc (ENNReal.ofReal ((d / 4) ^ n)), ENNReal.mul_inv_cancel hω_pos hω_top,
            mul_one, ← ENNReal.ofReal_mul (pow_nonneg (by positivity) n)]
          congr 1
          have h1 : (d / 4) ^ n * ((4 : ℝ) ^ n / d ^ β) = d ^ (n : ℝ) / d ^ β := by
            rw [div_pow, Real.rpow_natCast]
            have h4 : ((4 : ℝ) ^ n) ≠ 0 := by positivity
            field_simp [h4]
          rw [h1, ← Real.rpow_sub hd_pos, show (n : ℝ) - β = -α by simp only [α, β]; ring,
            Real.rpow_neg hd_pos.le, one_div]
        have havg : volume B * ENNReal.ofReal (‖g x - g y‖ ^ 2) ≤
            ∫⁻ z in B, (ENNReal.ofReal (2 * ‖g z - g x‖ ^ 2) +
              ENNReal.ofReal (2 * ‖g z - g y‖ ^ 2)) := by
          rw [mul_comm, ← setLIntegral_const]
          refine setLIntegral_mono' measurableSet_ball fun z _ ↦ ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have htri : ‖g x - g y‖ ≤ ‖g z - g x‖ + ‖g z - g y‖ := by
            calc
              ‖g x - g y‖ = ‖(g z - g y) - (g z - g x)‖ := by congr 1; abel
              _ ≤ ‖g z - g y‖ + ‖g z - g x‖ := norm_sub_le _ _
              _ = ‖g z - g x‖ + ‖g z - g y‖ := add_comm _ _
          nlinarith [sq_nonneg (‖g z - g x‖ - ‖g z - g y‖), norm_nonneg (g x - g y)]
        have hsplit_B :
            ENNReal.ofReal (1 / d ^ α) * ENNReal.ofReal (‖g x - g y‖ ^ 2) =
              ENNReal.ofReal (‖g x - g y‖ ^ 2 / d ^ α) := by
          rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one (Real.rpow_nonneg hd_pos.le α)),
            one_div_mul_eq_div]
        rw [← hsplit_B, ← hscale, mul_assoc]
        calc
          ω⁻¹ * ENNReal.ofReal ((4 : ℝ) ^ n / d ^ β) *
              (volume B * ENNReal.ofReal (‖g x - g y‖ ^ 2))
              ≤ ω⁻¹ * ENNReal.ofReal ((4 : ℝ) ^ n / d ^ β) *
                  ∫⁻ z in B, (ENNReal.ofReal (2 * ‖g z - g x‖ ^ 2) +
                    ENNReal.ofReal (2 * ‖g z - g y‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left havg zero_le
          _ = ω⁻¹ * ENNReal.ofReal (2 * (4 : ℝ) ^ n) *
                ((∫⁻ z in B, ENNReal.ofReal (‖g z - g x‖ ^ 2 / d ^ β)) +
                  (∫⁻ z in B, ENNReal.ofReal (‖g z - g y‖ ^ 2 / d ^ β))) := by
                have hmeas1 : Measurable fun z : X ↦ ENNReal.ofReal (2 * ‖g z - g x‖ ^ 2) :=
                  ENNReal.measurable_ofReal.comp
                    (measurable_const.mul (((hg.sub measurable_const).norm).pow_const 2))
                rw [lintegral_add_left hmeas1,
                  show ENNReal.ofReal ((4 : ℝ) ^ n / d ^ β) =
                      ENNReal.ofReal ((4 : ℝ) ^ n) * ENNReal.ofReal (1 / d ^ β) by
                    rw [← ENNReal.ofReal_mul (by positivity), mul_one_div]]
                have htwo : ∀ u : ℝ, 0 ≤ u →
                    ENNReal.ofReal (1 / d ^ β) * ENNReal.ofReal (2 * u) =
                      ENNReal.ofReal 2 * ENNReal.ofReal (u / d ^ β) := fun u hu ↦ by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
                  congr 1; ring
                have hA : ENNReal.ofReal (1 / d ^ β) *
                      ∫⁻ z in B, ENNReal.ofReal (2 * ‖g z - g x‖ ^ 2) =
                      ENNReal.ofReal 2 *
                        ∫⁻ z in B, ENNReal.ofReal (‖g z - g x‖ ^ 2 / d ^ β) := by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  exact lintegral_congr fun z ↦ htwo _ (sq_nonneg _)
                have hB : ENNReal.ofReal (1 / d ^ β) *
                      ∫⁻ z in B, ENNReal.ofReal (2 * ‖g z - g y‖ ^ 2) =
                      ENNReal.ofReal 2 *
                        ∫⁻ z in B, ENNReal.ofReal (‖g z - g y‖ ^ 2 / d ^ β) := by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  exact lintegral_congr fun z ↦ htwo _ (sq_nonneg _)
                rw [mul_assoc (ω⁻¹), mul_assoc (ENNReal.ofReal ((4 : ℝ) ^ n)), mul_add,
                  hA, hB, ← mul_add, ← mul_assoc (ENNReal.ofReal ((4 : ℝ) ^ n)),
                  mul_comm (ENNReal.ofReal ((4 : ℝ) ^ n)) (ENNReal.ofReal 2),
                  ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
          _ = ω⁻¹ * ENNReal.ofReal (2 * (4 : ℝ) ^ n) *
                ((∫⁻ z, Φ₁ ((x, y), z)) + (∫⁻ z, Φ₂ ((x, y), z))) := by
                congr 1; congr 1
                · rw [← lintegral_indicator measurableSet_ball]
                  refine lintegral_congr fun z ↦ ?_
                  by_cases hz : z ∈ B
                  · have hmem : ((x, y), z) ∈ S_open := ⟨hd_pos, hlt, hz⟩
                    dsimp only [Φ₁]; rw [indicator_of_mem hz, indicator_of_mem hmem]
                  · have hmem : ((x, y), z) ∉ S_open := fun h ↦ hz h.2.2
                    dsimp only [Φ₁]; rw [indicator_of_notMem hz, indicator_of_notMem hmem]
                · rw [← lintegral_indicator measurableSet_ball]
                  refine lintegral_congr fun z ↦ ?_
                  by_cases hz : z ∈ B
                  · have hmem : ((x, y), z) ∈ S_open := ⟨hd_pos, hlt, hz⟩
                    dsimp only [Φ₂]; rw [indicator_of_mem hz, indicator_of_mem hmem]
                  · have hmem : ((x, y), z) ∉ S_open := fun h ↦ hz h.2.2
                    dsimp only [Φ₂]; rw [indicator_of_notMem hz, indicator_of_notMem hmem]
    · simp only [mem_ofPred_eq, hlt, not_false_eq_true, indicator_of_notMem, zero_le]
  -- Step 2: Symmetry between `Φ₁` and `Φ₂` under swapping `x` and `y`.
  have hsymm_eq :
      (∫⁻ x in V, ∫⁻ y in V, ∫⁻ z, Φ₂ ((x, y), z)) =
        ∫⁻ x in V, ∫⁻ y in V, ∫⁻ z, Φ₁ ((x, y), z) := by
    have hswap : Measurable fun p : X × X ↦ ∫⁻ z, Φ₂ (p, z) :=
      hΦ₂_meas.lintegral_prod_right'
    rw [lintegral_lintegral_swap hswap.aemeasurable]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ lintegral_congr fun z ↦ ?_
    have hS_symm : ((y, x), z) ∈ S_open ↔ ((x, y), z) ∈ S_open := by
      dsimp only [S_open]
      change (0 < ‖y - x‖ ∧ ‖y - x‖ < ρ ∧ dist z (center y x) < ‖y - x‖ / 4) ↔
        (0 < ‖x - y‖ ∧ ‖x - y‖ < ρ ∧ dist z (center x y) < ‖x - y‖ / 4)
      rw [norm_sub_rev y x, hcenter_symm y x]
    by_cases h : ((x, y), z) ∈ S_open
    · have h' : ((y, x), z) ∈ S_open := hS_symm.2 h
      simp only [Φ₁, Φ₂, h, h', indicator_of_mem, norm_sub_rev y x]
    · have h' : ((y, x), z) ∉ S_open := mt hS_symm.1 h
      simp only [Φ₁, Φ₂, h, h', not_false_eq_true, indicator_of_notMem]
  -- Step 3: Bound the triple integral of `Φ₁` by swapping `y` and `z` and translating `z = x + h`.
  let U_cone : Set X := inwardCone e L ∩ ball (0 : X) R
  have hU_meas : MeasurableSet U_cone :=
    (isClosed_inwardCone e L).measurableSet.inter measurableSet_ball
  let T_ball : Set (X × X × X) := {t | dist t.2.1 t.1 < ‖t.2.2 - t.1‖}
  have hT_open : IsOpen T_ball :=
    isOpen_lt ((continuous_fst.comp continuous_snd).dist continuous_fst)
      ((continuous_snd.comp continuous_snd).sub continuous_fst).norm
  let Ψ : X × X × X → ℝ≥0∞ :=
    T_ball.indicator fun t ↦
      U_cone.indicator
        (fun h ↦ ENNReal.ofReal (‖g (t.1 + h) - g t.1‖ ^ 2 / ‖h‖ ^ β)) (t.2.2 - t.1)
  have hΨ_meas : Measurable Ψ := by
    refine Measurable.indicator ?_ hT_open.measurableSet
    have hsub : Measurable fun t : X × X × X ↦ t.2.2 - t.1 :=
      (measurable_snd.comp measurable_snd).sub measurable_fst
    refine Measurable.ite (hsub hU_meas) ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · exact (((hg.comp (measurable_fst.add hsub)).sub (hg.comp measurable_fst)).norm).pow_const 2
    · exact (hsub.norm).pow_const β
  have hΦ₁_le_Ψ : ∀ x y z : X,
      Φ₁ ((x, y), z) ≤ ENNReal.ofReal (((L : ℝ) + 3) ^ β) * Ψ (x, y, z) := by
    intro x y z
    by_cases hmem : ((x, y), z) ∈ S_open
    · rcases hmem with ⟨hd_pos, hd_lt, hzB⟩
      have hgeom := cone_bridge_ball_geom e L hd_pos hzB
      have hzx_cone : z - x ∈ U_cone := by
        refine ⟨hgeom.1, ?_⟩
        rw [mem_ball_zero_iff]
        exact hgeom.2.2.trans (mul_lt_mul_of_pos_left hd_lt (by positivity))
      have hy_ball : (x, y, z) ∈ T_ball := by
        change dist y x < ‖z - x‖
        rw [dist_eq_norm, norm_sub_rev]
        exact hgeom.2.1
      have hzx_pos : 0 < ‖z - x‖ := hd_pos.trans hgeom.2.1
      simp only [Φ₁, Ψ, S_open, mem_ofPred_eq, hd_pos, hd_lt, hzB, and_self, indicator_of_mem,
        hy_ball, hzx_cone, add_sub_cancel]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) β)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : ‖z - x‖ ^ β ≤ ((L : ℝ) + 3) ^ β * ‖x - y‖ ^ β := by
        rw [← Real.mul_rpow (by positivity) hd_pos.le]
        exact Real.rpow_le_rpow hzx_pos.le hgeom.2.2.le hβ_pos.le
      have hdiv : 1 / ‖x - y‖ ^ β ≤ ((L : ℝ) + 3) ^ β / ‖z - x‖ ^ β := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hd_pos β) (Real.rpow_pos_of_pos hzx_pos β),
          one_mul]
        exact hpow
      calc
        ‖g z - g x‖ ^ 2 / ‖x - y‖ ^ β
            = ‖g z - g x‖ ^ 2 * (1 / ‖x - y‖ ^ β) := by ring
        _ ≤ ‖g z - g x‖ ^ 2 * (((L : ℝ) + 3) ^ β / ‖z - x‖ ^ β) :=
              mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
        _ = ((L : ℝ) + 3) ^ β * (‖g z - g x‖ ^ 2 / ‖z - x‖ ^ β) := by ring
    · simp only [Φ₁, hmem, not_false_eq_true, indicator_of_notMem, zero_le]
  have htriple :
      (∫⁻ x in V, ∫⁻ y in V, ∫⁻ z, Φ₁ ((x, y), z)) ≤
        ω * ENNReal.ofReal (((L : ℝ) + 3) ^ β) * (I_shell * ENNReal.ofReal C) := by
    have hstepA :
        (∫⁻ x in V, ∫⁻ y in V, ∫⁻ z, Φ₁ ((x, y), z)) ≤
          ENNReal.ofReal (((L : ℝ) + 3) ^ β) *
            ∫⁻ x in V, ∫⁻ y, ∫⁻ z, Ψ (x, y, z) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      calc
        ∫⁻ y in V, ∫⁻ z, Φ₁ ((x, y), z)
            ≤ ∫⁻ y, ∫⁻ z, Φ₁ ((x, y), z) := setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ y, ∫⁻ z, ENNReal.ofReal (((L : ℝ) + 3) ^ β) * Ψ (x, y, z) :=
              lintegral_mono fun y ↦ lintegral_mono fun z ↦ hΦ₁_le_Ψ x y z
        _ = ENNReal.ofReal (((L : ℝ) + 3) ^ β) * ∫⁻ y, ∫⁻ z, Ψ (x, y, z) := by
              simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hinner : ∀ x : X,
        (∫⁻ y, ∫⁻ z, Ψ (x, y, z)) =
          ω * ∫⁻ h in U_cone, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2 / ‖h‖ ^ α) := by
      intro x
      have hmeas_x : Measurable fun p : X × X ↦ Ψ (x, p.1, p.2) :=
        hΨ_meas.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_lintegral_swap hmeas_x.aemeasurable]
      have hslice : ∀ z : X,
          (∫⁻ y, Ψ (x, y, z)) =
            ω * U_cone.indicator
              (fun h ↦ ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2 / ‖h‖ ^ α)) (z - x) := by
        intro z
        have hby : ∀ y : X, Ψ (x, y, z) =
            (ball x ‖z - x‖).indicator
              (fun _ ↦ U_cone.indicator
                (fun h ↦ ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2 / ‖h‖ ^ β)) (z - x)) y := by
          intro y
          by_cases hy : y ∈ ball x ‖z - x‖
          · have hT : (x, y, z) ∈ T_ball := hy
            simp only [Ψ, hy, hT, indicator_of_mem]
          · have hT : (x, y, z) ∉ T_ball := hy
            simp only [Ψ, hy, hT, not_false_eq_true, indicator_of_notMem]
        simp_rw [hby]
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
        rcases eq_or_lt_of_le (norm_nonneg (z - x)) with h0 | hpos
        · have hzx0 : z - x = 0 := norm_eq_zero.1 h0.symm
          have hball0 : ball x ‖z - x‖ = ∅ := by rw [← h0, ball_zero]
          rw [hball0, measure_empty, mul_zero]
          by_cases hU : z - x ∈ U_cone
          · rw [indicator_of_mem hU]
            simp [hzx0, Real.zero_rpow hα_pos.ne']
          · simp [hU]
        · rw [volume.addHaar_ball_of_pos x hpos]
          by_cases hU : z - x ∈ U_cone
          · simp only [hU, indicator_of_mem]
            rw [mul_comm (ENNReal.ofReal (‖z - x‖ ^ n)) ω, ← mul_assoc, mul_comm _ ω, mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _)
                  (Real.rpow_nonneg hpos.le β))]
            congr 1
            rw [← Real.rpow_natCast ‖z - x‖ n, div_mul_eq_mul_div,
              show ‖g (x + (z - x)) - g x‖ ^ 2 * ‖z - x‖ ^ (n : ℝ) / ‖z - x‖ ^ β =
                  ‖g (x + (z - x)) - g x‖ ^ 2 / ‖z - x‖ ^ α by
                rw [div_eq_div_iff (Real.rpow_pos_of_pos hpos β).ne'
                  (Real.rpow_pos_of_pos hpos α).ne', mul_assoc, ← Real.rpow_add hpos]
                congr 2; simp only [α, β]; ring]
          · simp [hU]
      simp_rw [hslice]
      rw [lintegral_const_mul' _ _ hω_top]
      congr 1
      rw [← lintegral_add_left_eq_self _ x, ← lintegral_indicator hU_meas]
      refine lintegral_congr fun h ↦ by simp only [add_sub_cancel_left]
    have hmeas_F : Measurable fun p : X × X ↦
        ENNReal.ofReal (‖g (p.1 + p.2) - g p.1‖ ^ 2 / ‖p.2‖ ^ α) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
      · exact (((hg.comp measurable_add).sub (hg.comp measurable_fst)).norm).pow_const 2
      · exact (measurable_snd.norm).pow_const α
    have hstepB :
        (∫⁻ x in V, ∫⁻ h in U_cone, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2 / ‖h‖ ^ α)) ≤
          I_shell * ENNReal.ofReal C := by
      rw [lintegral_lintegral_swap hmeas_F.aemeasurable]
      calc
        ∫⁻ h in U_cone, ∫⁻ x in V, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2 / ‖h‖ ^ α)
            ≤ ∫⁻ h in U_cone, ENNReal.ofReal (‖h‖ / ‖h‖ ^ α) * ENNReal.ofReal C := by
              refine setLIntegral_mono' hU_meas fun h hh ↦ ?_
              have hsplit : ∀ x, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2 / ‖h‖ ^ α) =
                  ENNReal.ofReal (1 / ‖h‖ ^ α) *
                    ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) := fun x ↦ by
                rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one
                  (Real.rpow_nonneg (norm_nonneg h) α)), one_div_mul_eq_div]
              simp_rw [hsplit]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              calc
                ENNReal.ofReal (1 / ‖h‖ ^ α) *
                    ∫⁻ x in V, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2)
                    ≤ ENNReal.ofReal (1 / ‖h‖ ^ α) * ENNReal.ofReal (C * ‖h‖) :=
                      mul_le_mul_of_nonneg_left (hshift h hh) zero_le
                _ = ENNReal.ofReal (‖h‖ / ‖h‖ ^ α) * ENNReal.ofReal C := by
                      rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one
                            (Real.rpow_nonneg (norm_nonneg h) α)),
                        ← ENNReal.ofReal_mul (div_nonneg (norm_nonneg h)
                            (Real.rpow_nonneg (norm_nonneg h) α))]
                      congr 1; ring
        _ ≤ ∫⁻ h in ball (0 : X) R, ENNReal.ofReal (‖h‖ / ‖h‖ ^ α) * ENNReal.ofReal C :=
              lintegral_mono_set inter_subset_right
        _ = I_shell * ENNReal.ofReal C := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    calc
      ∫⁻ x in V, ∫⁻ y in V, ∫⁻ z, Φ₁ ((x, y), z)
          ≤ ENNReal.ofReal (((L : ℝ) + 3) ^ β) *
              ∫⁻ x in V, ∫⁻ y, ∫⁻ z, Ψ (x, y, z) := hstepA
      _ = ENNReal.ofReal (((L : ℝ) + 3) ^ β) *
            (ω * ∫⁻ x in V, ∫⁻ h in U_cone,
              ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2 / ‖h‖ ^ α)) := by
            simp_rw [hinner]
            rw [lintegral_const_mul' _ _ hω_top]
      _ ≤ ENNReal.ofReal (((L : ℝ) + 3) ^ β) * (ω * (I_shell * ENNReal.ofReal C)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstepB zero_le) zero_le
      _ = ω * ENNReal.ofReal (((L : ℝ) + 3) ^ β) * (I_shell * ENNReal.ofReal C) := by ring
  -- Step 4: Assemble pointwise bound, symmetry, and `htriple`, cancelling `ω⁻¹ * ω = 1`.
  have hmeas_Φ₁_y : ∀ x : X, Measurable fun y : X ↦ ∫⁻ z, Φ₁ ((x, y), z) := fun x ↦
    (hΦ₁_meas.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have hmeas_Φ₁_x : Measurable fun x : X ↦ ∫⁻ y in V, ∫⁻ z, Φ₁ ((x, y), z) :=
    (hΦ₁_meas.lintegral_prod_right').lintegral_prod_right'
  have hconst_ne_top : ω⁻¹ * ENNReal.ofReal (2 * (4 : ℝ) ^ n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hω_pos) ENNReal.ofReal_ne_top
  calc
    ∫⁻ x in V, ∫⁻ y in V,
        ({p : X × X | ‖p.1 - p.2‖ < ρ}.indicator
          (fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α)) (x, y))
        ≤ ∫⁻ x in V, ∫⁻ y in V,
            ω⁻¹ * ENNReal.ofReal (2 * (4 : ℝ) ^ n) *
              ((∫⁻ z, Φ₁ ((x, y), z)) + (∫⁻ z, Φ₂ ((x, y), z))) :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ω⁻¹ * ENNReal.ofReal (2 * (4 : ℝ) ^ n) *
          ((∫⁻ x in V, ∫⁻ y in V, ∫⁻ z, Φ₁ ((x, y), z)) +
            (∫⁻ x in V, ∫⁻ y in V, ∫⁻ z, Φ₂ ((x, y), z))) := by
          simp_rw [lintegral_const_mul' _ _ hconst_ne_top]
          congr 1
          have hadd_y : ∀ x : X,
              ∫⁻ y in V, ((∫⁻ z, Φ₁ ((x, y), z)) + (∫⁻ z, Φ₂ ((x, y), z))) =
                (∫⁻ y in V, ∫⁻ z, Φ₁ ((x, y), z)) + (∫⁻ y in V, ∫⁻ z, Φ₂ ((x, y), z)) :=
            fun x ↦ lintegral_add_left (hmeas_Φ₁_y x) _
          simp_rw [hadd_y]
          exact lintegral_add_left hmeas_Φ₁_x _
    _ = ω⁻¹ * ENNReal.ofReal (2 * (4 : ℝ) ^ n) *
          (2 * ∫⁻ x in V, ∫⁻ y in V, ∫⁻ z, Φ₁ ((x, y), z)) := by
          rw [hsymm_eq, ← two_mul]
    _ ≤ ω⁻¹ * ENNReal.ofReal (2 * (4 : ℝ) ^ n) *
          (2 * (ω * ENNReal.ofReal (((L : ℝ) + 3) ^ β) * (I_shell * ENNReal.ofReal C))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htriple zero_le) zero_le
    _ = ENNReal.ofReal c_const * I_shell * ENNReal.ofReal C := by
          have hcoeff : ENNReal.ofReal (2 * (4 : ℝ) ^ n) * 2 *
              ENNReal.ofReal (((L : ℝ) + 3) ^ β) = ENNReal.ofReal c_const := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; simp only [c_const, β]; ring
          calc
            ω⁻¹ * ENNReal.ofReal (2 * (4 : ℝ) ^ n) *
                (2 * (ω * ENNReal.ofReal (((L : ℝ) + 3) ^ β) * (I_shell * ENNReal.ofReal C)))
                = (ω⁻¹ * ω) *
                    (ENNReal.ofReal (2 * (4 : ℝ) ^ n) * 2 *
                      ENNReal.ofReal (((L : ℝ) + 3) ^ β)) * I_shell * ENNReal.ofReal C := by ring
            _ = ENNReal.ofReal c_const * I_shell * ENNReal.ofReal C := by
                  rw [ENNReal.inv_mul_cancel hω_pos hω_top, one_mul, hcoeff]

end ConeBridge

end TauCeti
