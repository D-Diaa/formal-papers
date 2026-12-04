/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockLocalShift

import Mathlib.Analysis.Calculus.MeanValue

/-!
# First-Order Path Expansion for the Local Shift Pushforward Log-Density

Establishes the deterministic first-order Fundamental Theorem of Calculus expansion of
`log (localShiftDensity (blockDiagMap Φ u))` for the short-range log-cutoff shift
`Φ(t) = t + δ₁ * logCutoff E₀ d₁ d₂ t` under the general admissibility assumptions
`0 < d₁ < d₂` and `3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁`.

## Main results

* `ProbabilityTheory.shiftPotentialPath`: linear interpolation path
  `h(s) = V(u + s φ(u)) - ∑ j, log (1 + s φ'(u j))` with `h(1) - h(0) = log (q (T_Φ u))`
  and `h'(0) = -blockDiv0 y φ φ' u`.
* `ProbabilityTheory.shiftPotentialPath_zero`, `ProbabilityTheory.shiftPotentialPath_one`:
  endpoint identities for `shiftPotentialPath`.
* `ProbabilityTheory.abs_log_localShiftDensity_add_blockDiv0_le`: pointwise deterministic
  bound on `|log (q (T_Φ u)) - (-blockDiv0 y φ φ' u)|` by a sum of four quadratic functionals
  of `φ` and `φ'`.
-/

public section
noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal Topology BigOperators

namespace ProbabilityTheory

/-! ### First-order FTC path for `log (localShiftDensity (Φ u))` -/

/-- Interpolation path `h(s) = V(u + s φ(u)) - ∑ log(1 + s φ'(u_j))` used for 1st-order FTC
around `s = 0`, where `h'(0) = -blockDiv0 y φ φ' u`. -/
@[expose] def shiftPotentialPath {N a K : ℕ} (h : a + K ≤ N) (y : BlockExt N a K → ℝ)
    (E₀ d₁ d₂ δ₁ : ℝ) (u : Fin K → ℝ) (s : ℝ) : ℝ :=
  condBlockPotential h y (fun j ↦ u j + s * (δ₁ * logCutoff E₀ d₁ d₂ (u j))) -
    ∑ j : Fin K, Real.log (1 + s * (δ₁ * logCutoffDeriv E₀ d₁ d₂ (u j)))

theorem shiftPotentialPath_def {N a K : ℕ} (h : a + K ≤ N) (y : BlockExt N a K → ℝ)
    (E₀ d₁ d₂ δ₁ : ℝ) (u : Fin K → ℝ) (s : ℝ) :
    shiftPotentialPath h y E₀ d₁ d₂ δ₁ u s =
      condBlockPotential h y (fun j ↦ u j + s * (δ₁ * logCutoff E₀ d₁ d₂ (u j))) -
        ∑ j : Fin K, Real.log (1 + s * (δ₁ * logCutoffDeriv E₀ d₁ d₂ (u j))) := rfl

/-- At `s = 0`, the interpolation path evaluates to the unshifted conditional block potential. -/
@[simp] theorem shiftPotentialPath_zero {N a K : ℕ} (h : a + K ≤ N) (y : BlockExt N a K → ℝ)
    (E₀ d₁ d₂ δ₁ : ℝ) (u : Fin K → ℝ) :
    shiftPotentialPath h y E₀ d₁ d₂ δ₁ u 0 = condBlockPotential h y u := by
  simp [shiftPotentialPath_def]

/-- At `s = 1`, the interpolation path evaluates to the shifted potential minus the
log-Jacobian sum. -/
theorem shiftPotentialPath_one {N a K : ℕ} (h : a + K ≤ N) (y : BlockExt N a K → ℝ)
    (E₀ d₁ d₂ δ₁ : ℝ) (u : Fin K → ℝ) :
    shiftPotentialPath h y E₀ d₁ d₂ δ₁ u 1 =
      condBlockPotential h y (blockDiagMap (localShiftMap E₀ d₁ d₂ δ₁) u) -
        ∑ j : Fin K, Real.log (localShiftDeriv E₀ d₁ d₂ δ₁ (u j)) := by
  simp only [shiftPotentialPath_def, one_mul]
  rw [show (fun j ↦ u j + δ₁ * logCutoff E₀ d₁ d₂ (u j)) =
      blockDiagMap (localShiftMap E₀ d₁ d₂ δ₁) u from
    funext fun j ↦ by rw [blockDiagMap_apply, localShiftMap_def]]
  rfl

private lemma chamber_ext_gap_pos {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {w : Fin K → ℝ}
    (hw : w ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    (j : Fin K) (r : BlockExt N a K) :
    0 < if r.1.val < a then w j - y r else y r - w j := by
  have hw' := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hw
  have hext := extWeylChamber_def N a K ▸ hy
  split_ifs with hr
  · have hle : y r ≤ y (blockLeftIdx ha hN) := by
      rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with h | h
      · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact h
        rw [this]
      · exact (hext r (blockLeftIdx ha hN) (by rw [Fin.lt_def, blockLeftIdx_def]; exact h)).le
    linarith [(hw'.2 j).1]
  · have hge : a + K ≤ r.1.val := r.2.resolve_left hr
    have hle : y (blockRightIdx hN) ≤ y r := by
      rcases eq_or_lt_of_le hge with h | h
      · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact h
        rw [this]
      · exact (hext (blockRightIdx hN) r (by rw [Fin.lt_def, blockRightIdx_def]; exact h)).le
    linarith [(hw'.2 j).2]

private lemma log_localShiftDensity_comp_eq_sub {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN))
    {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :
    Real.log (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd
        (blockDiagMap (localShiftMap E₀ d₁ d₂ δ₁) u)) =
      shiftPotentialPath (le_of_lt hN) y E₀ d₁ d₂ δ₁ u 1 -
        shiftPotentialPath (le_of_lt hN) y E₀ d₁ d₂ δ₁ u 0 := by
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set Φ := localShiftMap E₀ d₁ d₂ δ₁
  set Φ' := localShiftDeriv E₀ d₁ d₂ δ₁
  set Ψ := localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd
  set v := blockDiagMap Φ u
  have hv_mem : v ∈ blockChamber K yL yR := by
    have hΦ_mono := strictMono_localShiftMap (E₀ := E₀) hd₁ hd hsmall
    have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_localShiftMap hd₁ hd δ₁ t).continuousAt
    have himg := blockDiagMap_image_blockChamber (K := K) hΦ_mono hΦ_cont
      (localShiftMap_eq_self (t := yL) hd₁ hd (le_abs.mpr (Or.inr (by linarith))))
      (localShiftMap_eq_self (t := yR) hd₁ hd (le_abs.mpr (Or.inl (by linarith))))
    rw [← himg]
    exact ⟨u, hu, rfl⟩
  have hΨv : blockDiagMap Ψ v = u := by
    funext j; exact localShiftInv_localShiftMap hd₁ hd hsmall (u j)
  have hΨv_j : ∀ j : Fin K, Ψ (v j) = u j := fun j ↦
    localShiftInv_localShiftMap hd₁ hd hsmall (u j)
  have hwu_pos := condBlockWeightReal_pos ha hN hy hu
  have hwv_pos := condBlockWeightReal_pos ha hN hy hv_mem
  have hprod_pos : 0 < ∏ j : Fin K, Φ' (u j) := Finset.prod_pos fun j _ ↦
    by linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := u j) hd₁ hd hsmall).1]
  have hdens_eq : localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v =
      condBlockWeightReal ha hN y u /
        (condBlockWeightReal ha hN y v * ∏ j : Fin K, Φ' (u j)) := by
    rw [localShiftDensity_def, Set.indicator_of_mem hv_mem,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hv_mem), add_zero]
    rw [show localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd = Ψ from rfl,
      show localShiftDeriv E₀ d₁ d₂ δ₁ = Φ' from rfl, hΨv]
    congr 2
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hΨv_j j]
  rw [hdens_eq, Real.log_div hwu_pos.ne' (mul_pos hwv_pos hprod_pos).ne',
    Real.log_mul hwv_pos.ne' hprod_pos.ne',
    condBlockWeightReal_eq_exp_neg_potential ha hN hy hu,
    condBlockWeightReal_eq_exp_neg_potential ha hN hy hv_mem,
    Real.log_exp, Real.log_exp,
    Real.log_prod fun j _ ↦ (by linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := u j)
      hd₁ hd hsmall).1] : Φ' (u j) ≠ 0),
    shiftPotentialPath_one, shiftPotentialPath_zero]
  ring

private lemma sum_pairwise_sub_div_eq_sum_erase {K : ℕ} (φ u : Fin K → ℝ) :
    ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (φ p.1.2 - φ p.1.1) / (u p.1.2 - u p.1.1) =
      ∑ j : Fin K, φ j * ∑ i ∈ Finset.univ.erase j, 1 / (u j - u i) := by
  have hrhs : (∑ j : Fin K, φ j * ∑ i ∈ Finset.univ.erase j, 1 / (u j - u i)) =
      (∑ j : Fin K, ∑ i : Fin K, if i < j then φ j / (u j - u i) else 0) +
      (∑ i : Fin K, ∑ j : Fin K, if i < j then φ i / (u i - u j) else 0) := by
    have hsplit : ∀ j : Fin K, (φ j * ∑ i ∈ Finset.univ.erase j, 1 / (u j - u i)) =
        (∑ i : Fin K, if i < j then φ j / (u j - u i) else 0) +
        (∑ i : Fin K, if j < i then φ j / (u j - u i) else 0) := fun j ↦ by
      rw [Finset.mul_sum, ← Finset.filter_ne' Finset.univ j, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt.ne, hlt, not_lt.mpr hlt.le, ← div_eq_mul_inv]
      · simp
      · simp [hgt.ne', hgt, not_lt.mpr hgt.le, ← div_eq_mul_inv]
    calc ∑ j : Fin K, φ j * ∑ i ∈ Finset.univ.erase j, 1 / (u j - u i)
        = ∑ j : Fin K, ((∑ i : Fin K, if i < j then φ j / (u j - u i) else 0) +
            (∑ i : Fin K, if j < i then φ j / (u j - u i) else 0)) :=
          Finset.sum_congr rfl fun j _ ↦ hsplit j
      _ = (∑ j : Fin K, ∑ i : Fin K, if i < j then φ j / (u j - u i) else 0) +
            (∑ i : Fin K, ∑ j : Fin K, if i < j then φ i / (u i - u j) else 0) :=
          Finset.sum_add_distrib
  rw [hrhs]
  have h1 : (∑ j : Fin K, ∑ i : Fin K, if i < j then φ j / (u j - u i) else 0) =
      ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, φ p.1.2 / (u p.1.2 - u p.1.1) := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    rw [← Fintype.sum_subtype_add_sum_subtype (fun ij : Fin K × Fin K ↦ ij.1 < ij.2)
      (fun ij ↦ if ij.1 < ij.2 then φ ij.2 / (u ij.2 - u ij.1) else 0)]
    have hzero : ∑ p : {ij : Fin K × Fin K // ¬ ij.1 < ij.2},
        (if p.1.1 < p.1.2 then φ p.1.2 / (u p.1.2 - u p.1.1) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [p.2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ by simp [p.2]
  have h2 : (∑ i : Fin K, ∑ j : Fin K, if i < j then φ i / (u i - u j) else 0) =
      ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, -(φ p.1.1 / (u p.1.2 - u p.1.1)) := by
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_subtype_add_sum_subtype (fun ij : Fin K × Fin K ↦ ij.1 < ij.2)
      (fun ij ↦ if ij.1 < ij.2 then φ ij.1 / (u ij.1 - u ij.2) else 0)]
    have hzero : ∑ p : {ij : Fin K × Fin K // ¬ ij.1 < ij.2},
        (if p.1.1 < p.1.2 then φ p.1.1 / (u p.1.1 - u p.1.2) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [p.2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [p.2, ↓reduceIte]
    rw [← neg_sub (u p.1.2) (u p.1.1), div_neg]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Pointwise deterministic first-order remainder bound for the pushforward log-density
`log (localShiftDensity (blockDiagMap Φ u))` around `-blockDiv0 y φ φ' u`, valid for arbitrary
admissible parameters `0 < d₁ < d₂` and `3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁`. -/
theorem abs_log_localShiftDensity_add_blockDiv0_le {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN))
    {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :
    |Real.log (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd
          (blockDiagMap (localShiftMap E₀ d₁ d₂ δ₁) u)) -
        (-blockDiv0 y (fun t ↦ δ₁ * logCutoff E₀ d₁ d₂ t)
          (fun t ↦ δ₁ * logCutoffDeriv E₀ d₁ d₂ t) u)| ≤
      (N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 +
        2 * ∑ j : Fin K, (δ₁ * logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2 +
        2 * ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (δ₁ * logCutoff E₀ d₁ d₂ (u p.1.2) -
            δ₁ * logCutoff E₀ d₁ d₂ (u p.1.1)) ^ 2 /
            (u p.1.2 - u p.1.1) ^ 2 +
        2 * ∑ j : Fin K, ∑ r : BlockExt N a K,
          (δ₁ * logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 := by
  set φ : ℝ → ℝ := fun t ↦ δ₁ * logCutoff E₀ d₁ d₂ t
  set φ' : ℝ → ℝ := fun t ↦ δ₁ * logCutoffDeriv E₀ d₁ d₂ t
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set u_s : ℝ → Fin K → ℝ := fun s j ↦ u j + s * φ (u j)
  set D : ℝ → ℝ := fun s ↦
    (N : ℝ) / 2 * ∑ j : Fin K, u_s s j * φ (u j) -
      ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        (φ (u p.1.2) - φ (u p.1.1)) / (u_s s p.1.2 - u_s s p.1.1) -
      ∑ j : Fin K, ∑ r : BlockExt N a K,
        (if r.1.val < a then φ (u j) / (u_s s j - y r) else -φ (u j) / (y r - u_s s j)) -
      ∑ j : Fin K, φ' (u j) / (1 + s * φ' (u j))
  have hs_small : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      3 * |s * δ₁| ≤ Real.log (d₂ / d₁) * d₁ := fun {s} hs ↦ by
    rw [abs_mul, abs_of_nonneg hs.1]
    calc 3 * (s * |δ₁|) ≤ 3 * (1 * |δ₁|) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _))
            (by norm_num)
      _ = 3 * |δ₁| := by ring
      _ ≤ Real.log (d₂ / d₁) * d₁ := hsmall
  have hus_eq : ∀ s j, u_s s j = localShiftMap E₀ d₁ d₂ (s * δ₁) (u j) := fun s j ↦ by
    dsimp only [u_s, φ]; rw [localShiftMap_def]; ring
  have hus_mem : ∀ {s : ℝ},
      s ∈ Icc (0 : ℝ) 1 → u_s s ∈ blockChamber K yL yR := fun {s} hs ↦ by
    have hΦ_mono :=
      strictMono_localShiftMap (E₀ := E₀) (δ₁ := s * δ₁) hd₁ hd (hs_small hs)
    have hΦ_cont : Continuous (localShiftMap E₀ d₁ d₂ (s * δ₁)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_localShiftMap hd₁ hd (s * δ₁) t).continuousAt
    have himg := blockDiagMap_image_blockChamber (K := K) hΦ_mono hΦ_cont
      (localShiftMap_eq_self (t := yL) hd₁ hd (le_abs.mpr (Or.inr (by linarith))))
      (localShiftMap_eq_self (t := yR) hd₁ hd (le_abs.mpr (Or.inl (by linarith))))
    have hdiag : u_s s = blockDiagMap (localShiftMap E₀ d₁ d₂ (s * δ₁)) u := by
      funext j; exact hus_eq s j
    rw [hdiag, ← himg]
    exact ⟨u, hu, rfl⟩
  have hus_pair_ge : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      ∀ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        (1 / 2 : ℝ) * (u p.1.2 - u p.1.1) ≤ u_s s p.1.2 - u_s s p.1.1 := fun {s} hs p ↦ by
    rw [hus_eq, hus_eq]
    exact localShiftMap_sub_ge hd₁ hd (hs_small hs)
      ((blockChamber_def K yL yR ▸ hu).1 p.2).le
  have hus_ext_ge : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      ∀ (j : Fin K) (r : BlockExt N a K),
        (1 / 2 : ℝ) * (if r.1.val < a then u j - y r else y r - u j) ≤
          (if r.1.val < a then u_s s j - y r else y r - u_s s j) := fun {s} hs j r ↦ by
    have hpos := chamber_ext_gap_pos ha hN hy hu j r
    have hΦy := localShiftMap_eq_self (E₀ := E₀) (δ₁ := s * δ₁) hd₁ hd (t := y r) (by
      rw [extWeylChamber_def] at hy
      rcases r.2 with hrL | hrR
      · have hle : y r ≤ yL := by
          rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with h | h
          · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact h
            rw [this]
          · exact (hy r (blockLeftIdx ha hN) (by rw [Fin.lt_def, blockLeftIdx_def]; exact h)).le
        exact le_abs.mpr (Or.inr (by linarith))
      · have hle : yR ≤ y r := by
          rcases eq_or_lt_of_le hrR with h | h
          · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact h
            dsimp only [yR]; rw [this]
          · exact (hy (blockRightIdx hN) r (by rw [Fin.lt_def, blockRightIdx_def]; exact h)).le
        exact le_abs.mpr (Or.inl (by linarith)))
    by_cases hr : r.1.val < a
    · simp only [hr, ↓reduceIte] at hpos ⊢
      rw [hus_eq]; conv_rhs => rw [← hΦy]
      exact localShiftMap_sub_ge hd₁ hd (hs_small hs) (show y r ≤ u j by linarith)
    · simp only [hr, ↓reduceIte] at hpos ⊢
      rw [hus_eq]; conv_rhs => rw [← hΦy]
      exact localShiftMap_sub_ge hd₁ hd (hs_small hs) (show u j ≤ y r by linarith)
  have hjac_ge : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ j : Fin K,
      (1 / 2 : ℝ) ≤ 1 + s * φ' (u j) := fun {s} hs j ↦ by
    have heq : 1 + s * φ' (u j) = localShiftDeriv E₀ d₁ d₂ (s * δ₁) (u j) := by
      dsimp only [φ']; rw [localShiftDeriv_def]; ring
    rw [heq]
    exact (localShiftDeriv_bounds (E₀ := E₀) (t := u j) hd₁ hd (hs_small hs)).1
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (shiftPotentialPath (le_of_lt hN) y E₀ d₁ d₂ δ₁ u) (D s) s := by
    intro s hs
    have hline : ∀ j : Fin K, HasDerivAt (fun t ↦ u_s t j) (φ (u j)) s := fun j ↦ by
      have h1 := ((hasDerivAt_id' s).mul_const (φ (u j))).const_add (u j)
      exact h1.congr_deriv (one_mul _)
    have hd1 : HasDerivAt (fun t ↦ (N : ℝ) / 4 * ∑ j : Fin K, (u_s t j) ^ 2)
        ((N : ℝ) / 2 * ∑ j : Fin K, u_s s j * φ (u j)) s := by
      have hsum : HasDerivAt (fun t ↦ ∑ j : Fin K, (u_s t j) ^ 2)
          (∑ j : Fin K, 2 * u_s s j * φ (u j)) s := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        exact ((hline j).pow 2).congr_deriv (by ring)
      refine (hsum.const_mul ((N : ℝ) / 4)).congr_deriv ?_
      rw [Finset.mul_sum, show (N : ℝ) / 2 * ∑ j : Fin K, u_s s j * φ (u j) =
          ∑ j : Fin K, (N : ℝ) / 2 * (u_s s j * φ (u j)) by rw [Finset.mul_sum]]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hd2 : HasDerivAt
        (fun t ↦ ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          Real.log (u_s t p.1.2 - u_s t p.1.1))
        (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) / (u_s s p.1.2 - u_s s p.1.1)) s := by
      refine HasDerivAt.fun_sum fun p _ ↦ ?_
      have hpos : 0 < u_s s p.1.2 - u_s s p.1.1 :=
        sub_pos.mpr ((blockChamber_def K yL yR ▸ hus_mem hs).1 p.2)
      have hsub : HasDerivAt (fun t ↦ u_s t p.1.2 - u_s t p.1.1)
          (φ (u p.1.2) - φ (u p.1.1)) s := (hline p.1.2).sub (hline p.1.1)
      exact (hsub.log hpos.ne').congr_deriv (by ring)
    have hd3 : HasDerivAt
        (fun t ↦ ∑ j : Fin K, ∑ r : BlockExt N a K,
          Real.log (if r.1.val < a then u_s t j - y r else y r - u_s t j))
        (∑ j : Fin K, ∑ r : BlockExt N a K,
          (if r.1.val < a then φ (u j) / (u_s s j - y r) else -φ (u j) / (y r - u_s s j))) s := by
      refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun r _ ↦ ?_
      have hpos := chamber_ext_gap_pos ha hN hy (hus_mem hs) j r
      by_cases hr : r.1.val < a
      · simp only [hr, ↓reduceIte] at hpos ⊢
        exact (((hline j).sub_const (y r)).log hpos.ne').congr_deriv (by ring)
      · simp only [hr, ↓reduceIte] at hpos ⊢
        exact (((hline j).const_sub (y r)).log hpos.ne').congr_deriv (by ring)
    have hd4 : HasDerivAt
        (fun t ↦ ∑ j : Fin K, Real.log (1 + t * φ' (u j)))
        (∑ j : Fin K, φ' (u j) / (1 + s * φ' (u j))) s := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hpos : 0 < 1 + s * φ' (u j) := by linarith [hjac_ge hs j]
      have hl : HasDerivAt (fun t ↦ 1 + t * φ' (u j)) (φ' (u j)) s :=
        (((hasDerivAt_id' s).mul_const (φ' (u j))).const_add 1).congr_deriv (one_mul _)
      exact (hl.log hpos.ne').congr_deriv (by ring)
    have htot := ((hd1.sub hd2).sub hd3).sub hd4
    have heq_fn : (((fun t ↦ (N : ℝ) / 4 * ∑ j : Fin K, (u_s t j) ^ 2) -
          (fun t ↦ ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
            Real.log (u_s t p.1.2 - u_s t p.1.1))) -
          (fun t ↦ ∑ j : Fin K, ∑ r : BlockExt N a K,
            Real.log (if r.1.val < a then u_s t j - y r else y r - u_s t j))) -
          (fun t ↦ ∑ j : Fin K, Real.log (1 + t * φ' (u j))) =
        shiftPotentialPath (le_of_lt hN) y E₀ d₁ d₂ δ₁ u := by
      funext t
      dsimp only [Pi.sub_apply]
      rw [shiftPotentialPath_def, condBlockPotential_def]
    rw [heq_fn] at htot
    exact htot.congr_deriv rfl
  have hD0 : D 0 = -blockDiv0 y φ φ' u := by
    have hus0 : ∀ j, u_s 0 j = u j := fun j ↦ by simp [u_s]
    dsimp only [D]
    simp_rw [hus0, zero_mul, add_zero, div_one]
    have hpair := sum_pairwise_sub_div_eq_sum_erase (fun j ↦ φ (u j)) u
    have hext : (∑ j : Fin K, ∑ r : BlockExt N a K,
          if r.1.val < a then φ (u j) / (u j - y r) else -φ (u j) / (y r - u j)) =
        ∑ j : Fin K, φ (u j) * ∑ r : BlockExt N a K, 1 / (u j - y r) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs
      · ring
      · have : y r - u j = -(u j - y r) := by ring
        rw [this, neg_div_neg_eq]; ring
    have hconf : (N : ℝ) / 2 * ∑ j : Fin K, u j * φ (u j) =
        -(∑ j : Fin K, φ (u j) * (-(N : ℝ) / 2 * u j)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpair, hext, blockDiv0_def]
    simp_rw [blockScore0_def, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [hconf]
  have hD_cont : ContinuousOn D (Icc (0 : ℝ) 1) := by
    have hlin : ∀ j : Fin K, Continuous (fun s ↦ u_s s j) := fun j ↦
      continuous_const.add (continuous_id.mul continuous_const)
    refine (((continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
      (hlin j).continuousOn.mul continuousOn_const)).sub
      (continuousOn_finsetSum _ fun p _ ↦ continuousOn_const.div
        (((hlin p.1.2).sub (hlin p.1.1)).continuousOn) fun s hs ↦
          (sub_pos.mpr ((blockChamber_def K yL yR ▸ hus_mem hs).1 p.2)).ne')).sub
      (continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun r _ ↦ by
        have hpos : ∀ s ∈ Icc (0 : ℝ) 1,
            0 < if r.1.val < a then u_s s j - y r else y r - u_s s j :=
          fun s hs ↦ chamber_ext_gap_pos ha hN hy (hus_mem hs) j r
        by_cases hr : r.1.val < a
        · simp only [hr, ↓reduceIte] at hpos ⊢
          exact continuousOn_const.div ((hlin j).continuousOn.sub continuousOn_const)
            fun s hs ↦ (hpos s hs).ne'
        · simp only [hr, ↓reduceIte] at hpos ⊢
          exact continuousOn_const.div (continuousOn_const.sub (hlin j).continuousOn)
            fun s hs ↦ (hpos s hs).ne')).sub
      (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.div
        ((continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
        fun s hs ↦ (by linarith [hjac_ge hs j] : 1 + s * φ' (u j) ≠ 0))
  have hint_sub : shiftPotentialPath (le_of_lt hN) y E₀ d₁ d₂ δ₁ u 1 -
      shiftPotentialPath (le_of_lt hN) y E₀ d₁ d₂ δ₁ u 0 = ∫ s in (0 : ℝ)..1, D s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
        exact hderiv s hs)
      (hD_cont.intervalIntegrable_of_Icc zero_le_one)).symm
  have hD_diff_bd : ∀ s ∈ Icc (0 : ℝ) 1, |D s - D 0| ≤
      (N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 +
        2 * ∑ j : Fin K, φ' (u j) ^ 2 +
        2 * ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) ^ 2 / (u p.1.2 - u p.1.1) ^ 2 +
        2 * ∑ j : Fin K, ∑ r : BlockExt N a K, φ (u j) ^ 2 / (u j - y r) ^ 2 := by
    intro s hs
    have hconf_bd : |(N : ℝ) / 2 * ∑ j : Fin K, u_s s j * φ (u j) -
        (N : ℝ) / 2 * ∑ j : Fin K, u j * φ (u j)| ≤
        (N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 := by
      have hid : (N : ℝ) / 2 * ∑ j : Fin K, u_s s j * φ (u j) -
          (N : ℝ) / 2 * ∑ j : Fin K, u j * φ (u j) =
          (N : ℝ) / 2 * (s * ∑ j : Fin K, φ (u j) ^ 2) := by
        calc (N : ℝ) / 2 * ∑ j : Fin K, u_s s j * φ (u j) -
              (N : ℝ) / 2 * ∑ j : Fin K, u j * φ (u j)
            = (N : ℝ) / 2 * ∑ j : Fin K, (u_s s j * φ (u j) - u j * φ (u j)) := by
              rw [← mul_sub, ← Finset.sum_sub_distrib]
          _ = (N : ℝ) / 2 * ∑ j : Fin K, (s * φ (u j) ^ 2) := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [u_s]; ring
          _ = (N : ℝ) / 2 * (s * ∑ j : Fin K, φ (u j) ^ 2) := by
              rw [← Finset.mul_sum]
      rw [hid, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hs.1]
      have hsum_phi : |∑ j : Fin K, φ (u j) ^ 2| ≤ (K : ℝ) * δ₁ ^ 2 := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc ∑ j : Fin K, φ (u j) ^ 2
            ≤ ∑ _j : Fin K, δ₁ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              have hle : |φ (u j)| ≤ |δ₁| := by
                dsimp only [φ]; rw [abs_mul, abs_of_nonneg (logCutoff_nonneg _ _ _ _)]
                exact mul_le_of_le_one_right (abs_nonneg _) (logCutoff_le_one _ _ _ _)
              calc φ (u j) ^ 2 = |φ (u j)| ^ 2 := (sq_abs _).symm
                _ ≤ |δ₁| ^ 2 := sq_le_sq' (by linarith [abs_nonneg (φ (u j))]) hle
                _ = δ₁ ^ 2 := sq_abs _
          _ = (K : ℝ) * δ₁ ^ 2 := by simp
      calc (N : ℝ) / 2 * (s * |∑ j : Fin K, φ (u j) ^ 2|)
          ≤ (N : ℝ) / 2 * (1 * ((K : ℝ) * δ₁ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hs.2 hsum_phi (abs_nonneg _) zero_le_one)
              (by positivity)
        _ = (N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 := by ring
    have hpair_bd : |∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) / (u_s s p.1.2 - u_s s p.1.1) -
          ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) / (u p.1.2 - u p.1.1)| ≤
        2 * ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) ^ 2 / (u p.1.2 - u p.1.1) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      set A := u p.1.2 - u p.1.1
      set Δ := φ (u p.1.2) - φ (u p.1.1)
      have hA_pos : 0 < A := sub_pos.mpr ((blockChamber_def K yL yR ▸ hu).1 p.2)
      have hAs_ge : (1 / 2 : ℝ) * A ≤ A + s * Δ := by
        have := hus_pair_ge hs p
        have heq : u_s s p.1.2 - u_s s p.1.1 = A + s * Δ := by dsimp only [u_s, A, Δ]; ring
        linarith
      have hAs_pos : 0 < A + s * Δ := by linarith
      have hid : Δ / (u_s s p.1.2 - u_s s p.1.1) - Δ / A =
          -(s * Δ ^ 2 / (A * (A + s * Δ))) := by
        have heq : u_s s p.1.2 - u_s s p.1.1 = A + s * Δ := by dsimp only [u_s, A, Δ]; ring
        rw [heq, div_sub_div _ _ hAs_pos.ne' hA_pos.ne']
        rw [neg_div', div_eq_div_iff (mul_pos hAs_pos hA_pos).ne' (mul_pos hA_pos hAs_pos).ne']
        ring
      rw [hid, abs_neg, abs_div, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sq_nonneg Δ),
        abs_of_pos (mul_pos hA_pos hAs_pos)]
      calc s * Δ ^ 2 / (A * (A + s * Δ))
          ≤ 1 * Δ ^ 2 / (A * (A + s * Δ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _))
              (by positivity)
        _ ≤ 1 * Δ ^ 2 / (A * ((1 / 2 : ℝ) * A)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hAs_ge hA_pos.le)
        _ = 2 * (Δ ^ 2 / A ^ 2) := by field_simp [hA_pos.ne']
    have hext_bd : |∑ j : Fin K, ∑ r : BlockExt N a K,
          (if r.1.val < a then φ (u j) / (u_s s j - y r) else -φ (u j) / (y r - u_s s j)) -
          ∑ j : Fin K, ∑ r : BlockExt N a K,
          (if r.1.val < a then φ (u j) / (u j - y r) else -φ (u j) / (y r - u j))| ≤
        2 * ∑ j : Fin K, ∑ r : BlockExt N a K, φ (u j) ^ 2 / (u j - y r) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      have hpos0 := chamber_ext_gap_pos ha hN hy hu j r
      have hge := hus_ext_ge hs j r
      by_cases hr : r.1.val < a
      · simp only [hr, ↓reduceIte] at hpos0 hge ⊢
        set A := u j - y r
        set Δ := φ (u j)
        have hAs_eq : u_s s j - y r = A + s * Δ := by dsimp only [u_s, A, Δ]; ring
        have hAs_pos : 0 < A + s * Δ := by linarith
        rw [hAs_eq] at hge
        have hid : Δ / (u_s s j - y r) - Δ / A = -(s * Δ ^ 2 / (A * (A + s * Δ))) := by
          rw [hAs_eq, div_sub_div _ _ hAs_pos.ne' hpos0.ne']
          rw [neg_div', div_eq_div_iff (mul_pos hAs_pos hpos0).ne' (mul_pos hpos0 hAs_pos).ne']
          ring
        rw [hid, abs_neg, abs_div, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sq_nonneg Δ),
          abs_of_pos (mul_pos hpos0 hAs_pos)]
        calc s * Δ ^ 2 / (A * (A + s * Δ))
            ≤ 1 * Δ ^ 2 / (A * (A + s * Δ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _))
                (by positivity)
          _ ≤ 1 * Δ ^ 2 / (A * ((1 / 2 : ℝ) * A)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hge hpos0.le)
          _ = 2 * (Δ ^ 2 / A ^ 2) := by field_simp [hpos0.ne']
      · simp only [hr, ↓reduceIte] at hpos0 hge ⊢
        set A := y r - u j
        set Δ := φ (u j)
        have hAs_eq : y r - u_s s j = A - s * Δ := by dsimp only [u_s, A, Δ]; ring
        have hAs_pos : 0 < A - s * Δ := by linarith
        rw [hAs_eq] at hge
        have hid : -Δ / (y r - u_s s j) - (-Δ / A) = -(s * Δ ^ 2 / (A * (A - s * Δ))) := by
          rw [hAs_eq, div_sub_div _ _ hAs_pos.ne' hpos0.ne', ← neg_div, mul_comm (A - s * Δ) A]
          congr 1; ring
        have hsqA : (u j - y r) ^ 2 = A ^ 2 := by dsimp only [A]; ring
        rw [hid, hsqA, abs_neg, abs_div, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sq_nonneg Δ),
          abs_of_pos (mul_pos hpos0 hAs_pos)]
        calc s * Δ ^ 2 / (A * (A - s * Δ))
            ≤ 1 * Δ ^ 2 / (A * (A - s * Δ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _))
                (by positivity)
          _ ≤ 1 * Δ ^ 2 / (A * ((1 / 2 : ℝ) * A)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hge hpos0.le)
          _ = 2 * (Δ ^ 2 / A ^ 2) := by field_simp [hpos0.ne']
    have hjac_bd : |∑ j : Fin K, φ' (u j) / (1 + s * φ' (u j)) - ∑ j : Fin K, φ' (u j)| ≤
        2 * ∑ j : Fin K, φ' (u j) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hden_ge := hjac_ge hs j
      have hden_pos : 0 < 1 + s * φ' (u j) := by linarith
      have hid : φ' (u j) / (1 + s * φ' (u j)) - φ' (u j) =
          -(s * φ' (u j) ^ 2 / (1 + s * φ' (u j))) := by
        calc φ' (u j) / (1 + s * φ' (u j)) - φ' (u j)
            = (φ' (u j) - φ' (u j) * (1 + s * φ' (u j))) / (1 + s * φ' (u j)) := by
                rw [sub_div, mul_div_cancel_right₀ _ hden_pos.ne']
          _ = -(s * φ' (u j) ^ 2 / (1 + s * φ' (u j))) := by
                rw [← neg_div]; congr 1; ring
      rw [hid, abs_neg, abs_div, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sq_nonneg _),
        abs_of_pos hden_pos]
      calc s * φ' (u j) ^ 2 / (1 + s * φ' (u j))
          ≤ 1 * φ' (u j) ^ 2 / (1 + s * φ' (u j)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _))
              (by positivity)
        _ ≤ 1 * φ' (u j) ^ 2 / (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 2 * φ' (u j) ^ 2 := by ring
    have hD0_unfold : D 0 = (N : ℝ) / 2 * ∑ j : Fin K, u j * φ (u j) -
        ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) / (u p.1.2 - u p.1.1) -
        ∑ j : Fin K, ∑ r : BlockExt N a K,
          (if r.1.val < a then φ (u j) / (u j - y r) else -φ (u j) / (y r - u j)) -
        ∑ j : Fin K, φ' (u j) := by
      dsimp only [D]; simp [u_s]
    have hsplit : D s - D 0 =
        ((N : ℝ) / 2 * ∑ j : Fin K, u_s s j * φ (u j) -
          (N : ℝ) / 2 * ∑ j : Fin K, u j * φ (u j)) -
        (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) / (u_s s p.1.2 - u_s s p.1.1) -
          ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) / (u p.1.2 - u p.1.1)) -
        (∑ j : Fin K, ∑ r : BlockExt N a K,
          (if r.1.val < a then φ (u j) / (u_s s j - y r) else -φ (u j) / (y r - u_s s j)) -
          ∑ j : Fin K, ∑ r : BlockExt N a K,
          (if r.1.val < a then φ (u j) / (u j - y r) else -φ (u j) / (y r - u j))) -
        (∑ j : Fin K, φ' (u j) / (1 + s * φ' (u j)) - ∑ j : Fin K, φ' (u j)) := by
      rw [hD0_unfold]; dsimp only [D]; ring
    rw [hsplit]
    linarith [abs_sub ((N : ℝ) / 2 * ∑ j : Fin K, u_s s j * φ (u j) -
        (N : ℝ) / 2 * ∑ j : Fin K, u j * φ (u j))
      (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        (φ (u p.1.2) - φ (u p.1.1)) / (u_s s p.1.2 - u_s s p.1.1) -
        ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        (φ (u p.1.2) - φ (u p.1.1)) / (u p.1.2 - u p.1.1)),
      abs_sub (((N : ℝ) / 2 * ∑ j : Fin K, u_s s j * φ (u j) -
          (N : ℝ) / 2 * ∑ j : Fin K, u j * φ (u j)) -
        (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) / (u_s s p.1.2 - u_s s p.1.1) -
          ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) / (u p.1.2 - u p.1.1)))
        (∑ j : Fin K, ∑ r : BlockExt N a K,
          (if r.1.val < a then φ (u j) / (u_s s j - y r) else -φ (u j) / (y r - u_s s j)) -
          ∑ j : Fin K, ∑ r : BlockExt N a K,
          (if r.1.val < a then φ (u j) / (u j - y r) else -φ (u j) / (y r - u j))),
      abs_sub (((N : ℝ) / 2 * ∑ j : Fin K, u_s s j * φ (u j) -
          (N : ℝ) / 2 * ∑ j : Fin K, u j * φ (u j)) -
        (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) / (u_s s p.1.2 - u_s s p.1.1) -
          ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) / (u p.1.2 - u p.1.1)) -
        (∑ j : Fin K, ∑ r : BlockExt N a K,
          (if r.1.val < a then φ (u j) / (u_s s j - y r) else -φ (u j) / (y r - u_s s j)) -
          ∑ j : Fin K, ∑ r : BlockExt N a K,
          (if r.1.val < a then φ (u j) / (u j - y r) else -φ (u j) / (y r - u j))))
        (∑ j : Fin K, φ' (u j) / (1 + s * φ' (u j)) - ∑ j : Fin K, φ' (u j))]
  rw [log_localShiftDensity_comp_eq_sub ha hN hy hd₁ hd hsmall hL hR hu, hint_sub, ← hD0]
  have hint_const : ∫ _s in (0 : ℝ)..1, D 0 = D 0 := by simp
  rw [← hint_const, ← intervalIntegral.integral_sub
    (hD_cont.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const, ← Real.norm_eq_abs]
  have hC_eq :
      ((N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 +
        2 * ∑ j : Fin K, φ' (u j) ^ 2 +
        2 * ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) ^ 2 / (u p.1.2 - u p.1.1) ^ 2 +
        2 * ∑ j : Fin K, ∑ r : BlockExt N a K, φ (u j) ^ 2 / (u j - y r) ^ 2) *
        |(1 : ℝ) - 0| =
      (N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 +
        2 * ∑ j : Fin K, (δ₁ * logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2 +
        2 * ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (δ₁ * logCutoff E₀ d₁ d₂ (u p.1.2) -
            δ₁ * logCutoff E₀ d₁ d₂ (u p.1.1)) ^ 2 /
            (u p.1.2 - u p.1.1) ^ 2 +
        2 * ∑ j : Fin K, ∑ r : BlockExt N a K,
          (δ₁ * logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 := by
    simp [φ, φ']
  have hbound : ‖∫ x in (0 : ℝ)..1, D x - D 0‖ ≤
      ((N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 +
        2 * ∑ j : Fin K, φ' (u j) ^ 2 +
        2 * ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          (φ (u p.1.2) - φ (u p.1.1)) ^ 2 / (u p.1.2 - u p.1.1) ^ 2 +
        2 * ∑ j : Fin K, ∑ r : BlockExt N a K, φ (u j) ^ 2 / (u j - y r) ^ 2) *
        |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs]
      exact hD_diff_bd s (Set.Ioc_subset_Icc_self hs)
  exact hbound.trans_eq hC_eq

end ProbabilityTheory
