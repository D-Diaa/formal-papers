/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LanglandsTrace.SelbergGammaFactor
public import PaperLib.NumberTheory.LanglandsTrace.SpectralSequence
public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor

import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Selberg Zeta Construction and Master Proof for Congruence One-Cusp Groups

This module combines the congruence level/volume/scattering results, the Barnes double-gamma
Selberg gamma factor `selbergGammaFactor`, and the zero-integral midpoint spectral sequence from
`SpectralSequence` to construct the complete Selberg zeta function
$Z(s) = H_{\varphi}(s) \cdot H_{\mathcal{C}}(s) \cdot S(s)$ and prove every analytic, spectral,
Dirichlet-series, contour, and remainder clause required for
`AutomorphicForm.selberg_iwaniec_hejhal_congruence_oneCusp`.

## Main Definitions
- `AutomorphicForm.spectralFactor`, `AutomorphicForm.spectralProduct`,
  `AutomorphicForm.selbergZeta`.

## Main Results
- `AutomorphicForm.selberg_iwaniec_hejhal_congruence_oneCusp_core`
-/

@[expose] public section

namespace AutomorphicForm

open PaperLib.AutomorphicForm

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open scoped Interval MatrixGroups

/-! ### Genus-one spectral canonical product -/

/-- Individual genus-one Weierstrass factor for a spectral parameter $r > 0$, vanishing simply at
$s = 1/2 \pm i r$ and invariant under $s \mapsto 1 - s$. -/
noncomputable def spectralFactor (r : ℝ) (s : ℂ) : ℂ :=
  Complex.weierstrassFactor 1 (-((s - 1 / 2) ^ 2) / ((r : ℂ) ^ 2))

/-- Defining formula for `AutomorphicForm.spectralFactor`. -/
lemma spectralFactor_def (r : ℝ) (s : ℂ) :
    spectralFactor r s = Complex.weierstrassFactor 1 (-((s - 1 / 2) ^ 2) / ((r : ℂ) ^ 2)) := rfl

/-- Full entire spectral product $S(s) = s (s - 1) \prod_{k \ge 0} E_1(-(s - 1/2)^2 / t_{k+1}^2)$
with simple zeros at $0, 1$, and $1/2 \pm i t_{k+1}$. -/
noncomputable def spectralProduct (t : ℕ → ℝ) (s : ℂ) : ℂ :=
  s * (s - 1) * ∏' k : ℕ, spectralFactor (t (k + 1)) s

/-- Defining formula for `AutomorphicForm.spectralProduct`. -/
lemma spectralProduct_def (t : ℕ → ℝ) (s : ℂ) :
    spectralProduct t s = s * (s - 1) * ∏' k : ℕ, spectralFactor (t (k + 1)) s := rfl

/-- `spectralProduct t` vanishes at $s = 0$. -/
@[simp] theorem spectralProduct_zero (t : ℕ → ℝ) : spectralProduct t 0 = 0 := by
  rw [spectralProduct_def, zero_mul, zero_mul]

/-- `spectralProduct t` vanishes at $s = 1$. -/
@[simp] theorem spectralProduct_one (t : ℕ → ℝ) : spectralProduct t 1 = 0 := by
  rw [spectralProduct_def, sub_self, mul_zero, zero_mul]

/-- Full Selberg zeta function $Z(s) = H_\varphi(s) H_{\mathcal{C}}(s) S(s)$. -/
noncomputable def selbergZeta (h Q : ℕ) (ell : List ℕ) (t : ℕ → ℝ) (s : ℂ) : ℂ :=
  scatteringHalfFactor h Q s * PaperLib.AutomorphicForm.selbergGammaFactor 0 1 ell s *
    spectralProduct t s

/-- Defining formula for `AutomorphicForm.selbergZeta`. -/
lemma selbergZeta_def (h Q : ℕ) (ell : List ℕ) (t : ℕ → ℝ) (s : ℂ) :
    selbergZeta h Q ell t s =
      scatteringHalfFactor h Q s * PaperLib.AutomorphicForm.selbergGammaFactor 0 1 ell s *
        spectralProduct t s := rfl

private lemma differentiable_spectralFactor (r : ℝ) : Differentiable ℂ (spectralFactor r) := by
  have heq : spectralFactor r = fun s : ℂ ↦
      Complex.weierstrassFactor 1 (-((s - 1 / 2) ^ 2) / ((r : ℂ) ^ 2)) :=
    funext (spectralFactor_def r)
  rw [heq]
  exact (Complex.differentiable_weierstrassFactor 1).comp
    ((((differentiable_id.sub_const (1 / 2 : ℂ)).pow 2).neg).div_const ((r : ℂ) ^ 2))

private lemma spectralFactor_one_sub (r : ℝ) (s : ℂ) :
    spectralFactor r (1 - s) = spectralFactor r s := by
  rw [spectralFactor_def, spectralFactor_def]
  congr 1; ring

private lemma spectralFactor_conj (r : ℝ) (s : ℂ) :
    spectralFactor r (conj s) = conj (spectralFactor r s) := by
  rw [spectralFactor_def, spectralFactor_def, Complex.weierstrassFactor_one_left,
    Complex.weierstrassFactor_one_left]
  simp only [map_mul, map_sub, map_one, map_div₀, map_neg, map_pow, map_ofNat,
    Complex.conj_ofReal, ← Complex.exp_conj]

private lemma spectralFactor_eq_zero_iff {r : ℝ} (hr : 0 < r) (s : ℂ) :
    spectralFactor r s = 0 ↔ s = 1 / 2 + (r : ℂ) * I ∨ s = 1 / 2 - (r : ℂ) * I := by
  rw [spectralFactor_def, Complex.weierstrassFactor_eq_zero_iff]
  have hrC : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [div_eq_one_iff_eq hrC]
  have hfac : (s - 1 / 2 - (r : ℂ) * I) * (s - 1 / 2 + (r : ℂ) * I) =
      (s - 1 / 2) ^ 2 + (r : ℂ) ^ 2 := by
    linear_combination -(r : ℂ) ^ 2 * Complex.I_sq
  constructor
  · intro h
    have h0 : (s - 1 / 2 - (r : ℂ) * I) * (s - 1 / 2 + (r : ℂ) * I) = 0 := by
      rw [hfac]; linear_combination -h
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  · rintro (rfl | rfl) <;> linear_combination -((r : ℂ) ^ 2 * Complex.I_sq)

private lemma spectralFactor_locally_summable {t : ℕ → ℝ} (ht_tendsto : Tendsto t atTop atTop)
    (hsum : Summable (fun k : ℕ ↦ 1 / (t (k + 1)) ^ 4)) :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ k in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖spectralFactor (t (k + 1)) z - 1‖ ≤ u k := by
  intro R hR
  refine ⟨fun k ↦ (R + 1 / 2) ^ 4 * (1 / (t (k + 1)) ^ 4),
    hsum.mul_left ((R + 1 / 2) ^ 4), ?_⟩
  have hev : ∀ᶠ k : ℕ in atTop, R + 1 / 2 ≤ t (k + 1) := by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp ht_tendsto) (R + 1 / 2)
    rw [Filter.eventually_atTop]
    exact ⟨N, fun k hk ↦ hN (k + 1) (by omega)⟩
  filter_upwards [hev] with k hk z hz
  simp only [Metric.mem_closedBall, dist_zero_right] at hz
  have ht_pos : 0 < t (k + 1) := by linarith
  have hzm : ‖z - 1 / 2‖ ≤ R + 1 / 2 := by
    have h1 := norm_sub_le z (1 / 2 : ℂ)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  set w : ℂ := -((z - 1 / 2) ^ 2) / ((t (k + 1) : ℂ) ^ 2)
  have hw_norm : ‖w‖ ≤ (R + 1 / 2) ^ 2 / (t (k + 1)) ^ 2 := by
    dsimp only [w]
    rw [norm_div, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht_pos]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzm 2) (by positivity)
  have hw_le1 : ‖w‖ ≤ 1 := by
    refine hw_norm.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  rw [spectralFactor_def]
  calc ‖Complex.weierstrassFactor 1 w - 1‖ ≤ ‖w‖ ^ 2 :=
        Complex.norm_weierstrassFactor_sub_one_le 1 hw_le1
    _ ≤ ((R + 1 / 2) ^ 2 / (t (k + 1)) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
    _ = (R + 1 / 2) ^ 4 * (1 / (t (k + 1)) ^ 4) := by ring

private lemma differentiable_spectralProduct {t : ℕ → ℝ} (ht_tendsto : Tendsto t atTop atTop)
    (hsum : Summable (fun k : ℕ ↦ 1 / (t (k + 1)) ^ 4)) :
    Differentiable ℂ (spectralProduct t) := by
  have heq : spectralProduct t =
      fun s : ℂ ↦ s * (s - 1) * ∏' k : ℕ, spectralFactor (t (k + 1)) s :=
    funext (spectralProduct_def t)
  rw [heq]
  exact (differentiable_id.mul (differentiable_id.sub_const 1)).mul
    (differentiable_tprod_of_locally_summable (fun k ↦ differentiable_spectralFactor (t (k + 1)))
      (spectralFactor_locally_summable ht_tendsto hsum))

private lemma spectralProduct_one_sub (t : ℕ → ℝ) (s : ℂ) :
    spectralProduct t (1 - s) = spectralProduct t s := by
  rw [spectralProduct_def, spectralProduct_def]
  have h1 : (1 - s) * ((1 - s) - 1) = s * (s - 1) := by ring
  have h2 : (fun k : ℕ ↦ spectralFactor (t (k + 1)) (1 - s)) =
      fun k : ℕ ↦ spectralFactor (t (k + 1)) s :=
    funext fun k ↦ spectralFactor_one_sub (t (k + 1)) s
  rw [h1, h2]

private lemma spectralProduct_conj {t : ℕ → ℝ} (ht_tendsto : Tendsto t atTop atTop)
    (hsum : Summable (fun k : ℕ ↦ 1 / (t (k + 1)) ^ 4)) (s : ℂ) :
    spectralProduct t (conj s) = conj (spectralProduct t s) := by
  rw [spectralProduct_def, spectralProduct_def,
    tprod_conj_of_locally_summable (spectralFactor_locally_summable ht_tendsto hsum)
      (fun k ↦ spectralFactor_conj (t (k + 1))) s]
  simp only [map_mul, map_sub, map_one]

private lemma spectralProduct_eq_zero_iff {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht_mono : StrictMono t)
    (ht_tendsto : Tendsto t atTop atTop)
    (hsum : Summable (fun k : ℕ ↦ 1 / (t (k + 1)) ^ 4)) (s : ℂ) :
    spectralProduct t s = 0 ↔
      s = 0 ∨ s = 1 ∨ ∃ k : ℕ, s = 1 / 2 + (t (k + 1) : ℂ) * I ∨
        s = 1 / 2 - (t (k + 1) : ℂ) * I := by
  rw [spectralProduct_def, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    tprod_eq_zero_iff_of_locally_summable (spectralFactor_locally_summable ht_tendsto hsum) s,
    or_assoc]
  refine or_congr_right (or_congr_right (exists_congr fun k ↦ ?_))
  have hpos : 0 < t (k + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos k)
  exact spectralFactor_eq_zero_iff hpos s

private lemma meromorphicOrderAt_spectralFactor_zero {r : ℝ} (hr : 0 < r) {s : ℂ}
    (hs : s = 1 / 2 + (r : ℂ) * I ∨ s = 1 / 2 - (r : ℂ) * I) :
    meromorphicOrderAt (spectralFactor r) s = (1 : ℤ) := by
  have han : AnalyticAt ℂ (spectralFactor r) s :=
    (analyticOnNhd_univ_iff_differentiable.mpr (differentiable_spectralFactor r)) s trivial
  have hzero : spectralFactor r s = 0 := (spectralFactor_eq_zero_iff hr s).mpr hs
  have harg_eq : -((s - 1 / 2) ^ 2) / ((r : ℂ) ^ 2) = 1 := by
    have hrC : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')
    rw [div_eq_one_iff_eq hrC]
    rcases hs with rfl | rfl <;> linear_combination -((r : ℂ) ^ 2 * Complex.I_sq)
  have hderiv_arg : HasDerivAt (fun w : ℂ ↦ -((w - 1 / 2) ^ 2) / ((r : ℂ) ^ 2))
      (-(2 * (s - 1 / 2)) / ((r : ℂ) ^ 2)) s := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w - 1 / 2) 1 s := (hasDerivAt_id s).sub_const (1 / 2 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ (w - 1 / 2) ^ 2) (2 * (s - 1 / 2)) s := by
      simpa using h1.fun_pow 2
    exact h2.neg.div_const ((r : ℂ) ^ 2)
  have hderiv_sf : HasDerivAt (spectralFactor r)
      ((-1 ^ 1 * Complex.exp (-Complex.logTaylor (1 + 1) (-1))) *
        (-(2 * (s - 1 / 2)) / ((r : ℂ) ^ 2))) s := by
    have hcomp := (Complex.hasDerivAt_weierstrassFactor 1
      (-((s - 1 / 2) ^ 2) / ((r : ℂ) ^ 2))).comp s hderiv_arg
    rw [harg_eq] at hcomp
    exact hcomp
  have hderiv_ne : deriv (spectralFactor r) s ≠ 0 := by
    rw [hderiv_sf.deriv]
    have hs_half : s - 1 / 2 ≠ 0 := by
      rcases hs with rfl | rfl
      · simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.I_ne_zero]
      · simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.I_ne_zero]
    have hrC : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
      (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hs_half)) hrC)
  have haord : analyticOrderAt (spectralFactor r) s = 1 :=
    han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hderiv_ne
  rw [han.meromorphicOrderAt_eq, haord]; rfl

private lemma meromorphicOrderAt_spectralProduct_eq_one {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) (ht_tendsto : Tendsto t atTop atTop)
    (hsum : Summable (fun k : ℕ ↦ 1 / (t (k + 1)) ^ 4)) {s : ℂ}
    (hzero : s = 0 ∨ s = 1 ∨ ∃ k : ℕ, s = 1 / 2 + (t (k + 1) : ℂ) * I ∨
      s = 1 / 2 - (t (k + 1) : ℂ) * I) :
    meromorphicOrderAt (spectralProduct t) s = (1 : ℤ) := by
  have hprod_diff : Differentiable ℂ (fun w : ℂ ↦ ∏' k : ℕ, spectralFactor (t (k + 1)) w) :=
    differentiable_tprod_of_locally_summable (fun k ↦ differentiable_spectralFactor (t (k + 1)))
      (spectralFactor_locally_summable ht_tendsto hsum)
  have hprod_an : AnalyticAt ℂ (fun w : ℂ ↦ ∏' k : ℕ, spectralFactor (t (k + 1)) w) s :=
    (analyticOnNhd_univ_iff_differentiable.mpr hprod_diff) s trivial
  have hsplit : spectralProduct t =
      (fun w : ℂ ↦ w) * ((fun w : ℂ ↦ w - 1) *
        (fun w : ℂ ↦ ∏' k : ℕ, spectralFactor (t (k + 1)) w)) :=
    funext fun w ↦ by rw [spectralProduct_def]; dsimp; ring
  have hord_id (a : ℂ) : meromorphicOrderAt (fun w : ℂ ↦ w - a) s =
      if s = a then (1 : ℤ) else 0 := by
    by_cases hsa : s = a
    · subst hsa; simp only [↓reduceIte]
      have hm_sub : MeromorphicAt (fun w : ℂ ↦ w - s) s :=
        (analyticAt_id.sub analyticAt_const).meromorphicAt
      rw [meromorphicOrderAt_eq_int_iff hm_sub]
      exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
        Filter.Eventually.of_forall fun w ↦ by simp⟩
    · simp only [hsa, ↓reduceIte]
      have han : AnalyticAt ℂ (fun w : ℂ ↦ w - a) s := analyticAt_id.sub analyticAt_const
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hsa)]; rfl
  have hprod_ne_of_re_ne {u : ℂ} (hu : u.re ≠ 1 / 2) :
      (∏' j : ℕ, spectralFactor (t (j + 1)) u) ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := (tprod_eq_zero_iff_of_locally_summable
      (spectralFactor_locally_summable ht_tendsto hsum) u).mp h0
    have hpos : 0 < t (j + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos j)
    rcases (spectralFactor_eq_zero_iff hpos u).mp hj with h1 | h1 <;>
      exact hu (by rw [h1]; simp)
  have hm0 : MeromorphicAt (fun w : ℂ ↦ w) s := analyticAt_id.meromorphicAt
  have hm1 : MeromorphicAt (fun w : ℂ ↦ w - 1) s :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  rw [hsplit, meromorphicOrderAt_mul hm0 (hm1.mul hprod_an.meromorphicAt),
    meromorphicOrderAt_mul hm1 hprod_an.meromorphicAt]
  have h0_ord : meromorphicOrderAt (fun w : ℂ ↦ w) s = if s = 0 then (1 : ℤ) else 0 := by
    simpa using hord_id 0
  rw [h0_ord, hord_id 1]
  rcases hzero with rfl | rfl | ⟨k, hk⟩
  · have hp0 : meromorphicOrderAt (fun w : ℂ ↦ ∏' j : ℕ, spectralFactor (t (j + 1)) w) 0 = 0 := by
      rw [hprod_an.meromorphicOrderAt_eq,
        hprod_an.analyticOrderAt_eq_zero.mpr (hprod_ne_of_re_ne (by norm_num))]; rfl
    simp [hp0]
  · have hp0 : meromorphicOrderAt (fun w : ℂ ↦ ∏' j : ℕ, spectralFactor (t (j + 1)) w) 1 = 0 := by
      rw [hprod_an.meromorphicOrderAt_eq,
        hprod_an.analyticOrderAt_eq_zero.mpr (hprod_ne_of_re_ne (by norm_num))]; rfl
    simp [hp0]
  · have hs0 : s ≠ 0 := by
      rcases hk with rfl | rfl <;> intro h0 <;>
        (have := congr_arg Complex.re h0; norm_num at this)
    have hs1 : s ≠ 1 := by
      rcases hk with rfl | rfl <;> intro h0 <;>
        (have := congr_arg Complex.re h0; norm_num at this)
    simp only [hs0, hs1, ↓reduceIte]
    have hfac_ne : ∀ j : ℕ, j ≠ k → spectralFactor (t (j + 1)) s ≠ 0 := by
      intro j hjk h0
      have hpos : 0 < t (j + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos j)
      have hj := (spectralFactor_eq_zero_iff hpos s).mp h0
      have habs_im : |s.im| = t (k + 1) := by
        have hkpos : 0 < t (k + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos k)
        rcases hk with rfl | rfl <;> simp [abs_of_pos hkpos]
      have habs_j : |s.im| = t (j + 1) := by
        rcases hj with h1 | h1 <;> rw [h1] <;> simp [abs_of_pos hpos]
      exact hjk (Nat.succ.inj (ht_mono.injective (habs_j.symm.trans habs_im)))
    rw [meromorphicOrderAt_tprod_of_locally_summable
      (fun j ↦ differentiable_spectralFactor (t (j + 1)))
      (spectralFactor_locally_summable ht_tendsto hsum)
      (N := k + 1) (fun j hj ↦ hfac_ne j (by omega))]
    have hfin_split : (fun w : ℂ ↦ ∏ j ∈ Finset.range (k + 1), spectralFactor (t (j + 1)) w) =
        (fun w : ℂ ↦ ∏ j ∈ Finset.range k, spectralFactor (t (j + 1)) w) *
          spectralFactor (t (k + 1)) :=
      funext fun w ↦ Finset.prod_range_succ (fun j ↦ spectralFactor (t (j + 1)) w) k
    have hpre_an : AnalyticAt ℂ
        (fun w : ℂ ↦ ∏ j ∈ Finset.range k, spectralFactor (t (j + 1)) w) s := by
      have hdiff_pre : ∀ n : ℕ, Differentiable ℂ
          (fun w : ℂ ↦ ∏ j ∈ Finset.range n, spectralFactor (t (j + 1)) w) := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          have heq : (fun w : ℂ ↦ ∏ j ∈ Finset.range (m + 1), spectralFactor (t (j + 1)) w) =
              fun w ↦ (∏ j ∈ Finset.range m, spectralFactor (t (j + 1)) w) *
                spectralFactor (t (m + 1)) w :=
            funext fun w ↦ Finset.prod_range_succ _ m
          rw [heq]; exact ih.mul (differentiable_spectralFactor (t (m + 1)))
      exact (analyticOnNhd_univ_iff_differentiable.mpr (hdiff_pre k)) s trivial
    have hpre_ne : (∏ j ∈ Finset.range k, spectralFactor (t (j + 1)) s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hfac_ne j (by rw [Finset.mem_range] at hj; omega)
    have hpre_ord : meromorphicOrderAt
        (fun w : ℂ ↦ ∏ j ∈ Finset.range k, spectralFactor (t (j + 1)) w) s = 0 := by
      rw [hpre_an.meromorphicOrderAt_eq, hpre_an.analyticOrderAt_eq_zero.mpr hpre_ne]; rfl
    have hkpos : 0 < t (k + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos k)
    have hsf_mer : MeromorphicAt (spectralFactor (t (k + 1))) s :=
      ((analyticOnNhd_univ_iff_differentiable.mpr (differentiable_spectralFactor (t (k + 1))))
        s trivial).meromorphicAt
    rw [hfin_split, meromorphicOrderAt_mul hpre_an.meromorphicAt hsf_mer, hpre_ord, zero_add,
      meromorphicOrderAt_spectralFactor_zero hkpos hk]
    rfl

private lemma meromorphicOrderAt_spectralProduct_eq_zero {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) (ht_tendsto : Tendsto t atTop atTop)
    (hsum : Summable (fun k : ℕ ↦ 1 / (t (k + 1)) ^ 4)) {s : ℂ}
    (hnot : ¬ (s = 0 ∨ s = 1 ∨ ∃ k : ℕ, s = 1 / 2 + (t (k + 1) : ℂ) * I ∨
      s = 1 / 2 - (t (k + 1) : ℂ) * I)) :
    meromorphicOrderAt (spectralProduct t) s = 0 := by
  have hS_an : AnalyticAt ℂ (spectralProduct t) s :=
    (analyticOnNhd_univ_iff_differentiable.mpr (differentiable_spectralProduct ht_tendsto hsum))
      s trivial
  have hne : spectralProduct t s ≠ 0 := fun h0 ↦
    hnot ((spectralProduct_eq_zero_iff ht0 ht_mono ht_tendsto hsum s).mp h0)
  rw [hS_an.meromorphicOrderAt_eq, hS_an.analyticOrderAt_eq_zero.mpr hne]; rfl

/-! ### Symmetric rectangle contour identity -/

private lemma integral_rectBoundary_symmRect {f : ℂ → ℂ} {A T : ℝ} (hA : 1 / 2 ≤ A) (hT : 0 ≤ T)
    (hf : ContinuousOn f (symmRectBoundary A T)) :
    (∫ t in (0 : ℝ)..4,
      deriv (Complex.rectBoundary (((1 - A : ℝ) : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I)) t •
        f (Complex.rectBoundary (((1 - A : ℝ) : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I) t)) =
      polygonalContourIntegral f A T - polygonalContourIntegral (fun w ↦ f (1 - w)) A T := by
  rw [Complex.integral_rectBoundary (by rw [frontier_rectangle_symmRect hA hT]; exact hf)]
  have hzre : (((1 - A : ℝ) : ℂ) - (T : ℂ) * I).re = 1 - A := by simp
  have hzim : (((1 - A : ℝ) : ℂ) - (T : ℂ) * I).im = -T := by simp
  have hwre : ((A : ℂ) + (T : ℂ) * I).re = A := by simp
  have hwim : ((A : ℂ) + (T : ℂ) * I).im = T := by simp
  rw [hzre, hzim, hwre, hwim]
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, smul_eq_mul]
  have h1A_le : 1 - A ≤ 1 / 2 := by linarith
  have hbot_int1 :
      IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) - (T : ℂ) * I)) volume (1 - A) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc h1A_le ?_
    refine hf.comp (Complex.continuous_ofReal.sub continuous_const).continuousOn fun x hx ↦ ?_
    rw [mem_symmRectBoundary_iff]; left
    exact ⟨⟨by simp [hx.1], by simp [hx.2.trans hA]⟩, Or.inl (by simp)⟩
  have hbot_int2 :
      IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) - (T : ℂ) * I)) volume (1 / 2) A := by
    refine ContinuousOn.intervalIntegrable_of_Icc hA ?_
    refine hf.comp (Complex.continuous_ofReal.sub continuous_const).continuousOn fun x hx ↦ ?_
    rw [mem_symmRectBoundary_iff]; left
    exact ⟨⟨by simp [h1A_le.trans hx.1], by simp [hx.2]⟩, Or.inl (by simp)⟩
  have htop_int1 :
      IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (T : ℂ) * I)) volume (1 - A) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc h1A_le ?_
    refine hf.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ ?_
    rw [mem_symmRectBoundary_iff]; left
    exact ⟨⟨by simp [hx.1], by simp [hx.2.trans hA]⟩, Or.inr (by simp)⟩
  have htop_int2 :
      IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (T : ℂ) * I)) volume (1 / 2) A := by
    refine ContinuousOn.intervalIntegrable_of_Icc hA ?_
    refine hf.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ ?_
    rw [mem_symmRectBoundary_iff]; left
    exact ⟨⟨by simp [h1A_le.trans hx.1], by simp [hx.2]⟩, Or.inr (by simp)⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hbot_int1 hbot_int2,
    ← intervalIntegral.integral_add_adjacent_intervals htop_int1 htop_int2]
  have hbot_ref : (∫ x : ℝ in (1 - A)..(1 / 2 : ℝ), f ((x : ℂ) - (T : ℂ) * I)) =
      ∫ σ : ℝ in (1 / 2 : ℝ)..A, f (1 - ((σ : ℂ) + (T : ℂ) * I)) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ f ((x : ℂ) - (T : ℂ) * I)) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := A)
    have heq1 : (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 := by ring
    rw [heq1] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    congr 1; push_cast; ring
  have htop_ref : (∫ x : ℝ in (1 - A)..(1 / 2 : ℝ), f ((x : ℂ) + (T : ℂ) * I)) =
      ∫ σ : ℝ in (1 / 2 : ℝ)..A, f (1 - ((σ : ℂ) - (T : ℂ) * I)) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ f ((x : ℂ) + (T : ℂ) * I)) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := A)
    have heq1 : (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 := by ring
    rw [heq1] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    congr 1; push_cast; ring
  have hleft_ref : (∫ y : ℝ in (-T)..T, f (((1 - A : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ t : ℝ in (-T)..T, f (1 - ((A : ℂ) + (t : ℂ) * I)) := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun y : ℝ ↦ f (((1 - A : ℝ) : ℂ) + (y : ℂ) * I)) (a := -T) (b := T)
    rw [neg_neg] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1; push_cast; ring
  rw [hbot_ref, htop_ref, hleft_ref, polygonalContourIntegral_def, polygonalContourIntegral_def]
  ring

private lemma meromorphicOrderAt_one_sub {f : ℂ → ℂ} (hf : Meromorphic f) {s : ℂ}
    (hnt : meromorphicOrderAt f (1 - s) ≠ ⊤) :
    meromorphicOrderAt (fun w : ℂ ↦ f (1 - w)) s = meromorphicOrderAt f (1 - s) := by
  have hm : MeromorphicAt (fun w : ℂ ↦ f (1 - w)) s :=
    (hf (1 - s)).comp_analyticAt (analyticAt_const.sub analyticAt_id)
  set n : ℤ := (meromorphicOrderAt f (1 - s)).untop₀
  have hord : meromorphicOrderAt f (1 - s) = (n : ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hnt).symm
  rw [hord, meromorphicOrderAt_eq_int_iff hm]
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := (meromorphicOrderAt_eq_int_iff (hf (1 - s))).mp hord
  have hg_at : AnalyticAt ℂ g ((fun w : ℂ ↦ (1 : ℂ) - w) s) := hg_an
  have hg1_an : AnalyticAt ℂ (fun w : ℂ ↦ (-1 : ℂ) ^ n * g (1 - w)) s :=
    analyticAt_const.mul (hg_at.comp (analyticAt_const.sub analyticAt_id))
  have hg1_ne : (-1 : ℂ) ^ n * g (1 - s) ≠ 0 := mul_ne_zero (zpow_ne_zero n (by norm_num)) hg_ne
  have htend : Tendsto (fun w : ℂ ↦ (1 : ℂ) - w) (𝓝[≠] s) (𝓝[≠] (1 - s)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w hw ↦ by
        simp only [mem_compl_iff, mem_singleton_iff] at hw ⊢
        intro h; exact hw (by linear_combination -h))
  refine ⟨fun w ↦ (-1 : ℂ) ^ n * g (1 - w), hg1_an, hg1_ne, ?_⟩
  filter_upwards [htend.eventually hfg] with w hw
  have hsub : (1 : ℂ) - w - (1 - s) = (-1 : ℂ) * (w - s) := by ring
  rw [hw, hsub, mul_zpow, smul_eq_mul, smul_eq_mul]; ring

private lemma logDeriv_comp_one_sub {f : ℂ → ℂ} {u : ℂ} (hf : DifferentiableAt ℂ f (1 - u)) :
    logDeriv (fun w : ℂ ↦ f (1 - w)) u = -logDeriv f (1 - u) := by
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ (1 : ℂ) - w) u :=
    (differentiableAt_const (1 : ℂ)).sub differentiableAt_fun_id
  rw [logDeriv_fun_comp (f := f) (g := fun w : ℂ ↦ (1 : ℂ) - w) hf hsub]
  have hd : deriv (fun w : ℂ ↦ (1 : ℂ) - w) u = -1 :=
    ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id u)).deriv.trans (by ring)
  rw [hd]; ring

private lemma finite_support_indicator_untop₀ {f : ℂ → ℂ} {z w : ℂ} (hf : Meromorphic f) :
    (Function.support (Set.indicator (Complex.Rectangle z w)
      (fun u ↦ ((meromorphicOrderAt f u).untop₀ : ℂ)))).Finite := by
  have hK : IsCompact (Complex.Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hfin : (Complex.Rectangle z w ∩
      Function.support (MeromorphicOn.divisor f Set.univ)).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact hK (subset_univ _) subset_rfl
  refine hfin.subset fun s hs ↦ ?_
  simp only [Function.mem_support, ne_eq] at hs
  by_cases hsR : s ∈ Complex.Rectangle z w
  · refine ⟨hsR, ?_⟩
    rw [Function.mem_support,
      MeromorphicOn.divisor_apply (meromorphicOn_univ.mpr hf) (mem_univ s)]
    simpa [Set.indicator_of_mem hsR] using hs
  · simp [Set.indicator_of_notMem hsR] at hs

private lemma mem_symmRect_iff {A T : ℝ} (hA : 1 / 2 ≤ A) (hT : 0 ≤ T) (u : ℂ) :
    u ∈ Complex.Rectangle (((1 - A : ℝ) : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I) ↔
      (1 - A ≤ u.re ∧ u.re ≤ A) ∧ (-T ≤ u.im ∧ u.im ≤ T) := by
  simp only [Complex.Rectangle, mem_reProdIm,
    show (((1 - A : ℝ) : ℂ) - (T : ℂ) * I).re = 1 - A by simp,
    show ((A : ℂ) + (T : ℂ) * I).re = A by simp,
    show (((1 - A : ℝ) : ℂ) - (T : ℂ) * I).im = -T by simp,
    show ((A : ℂ) + (T : ℂ) * I).im = T by simp,
    uIcc_of_le (by linarith : 1 - A ≤ A), uIcc_of_le (by linarith : -T ≤ T), mem_Icc]

private lemma mem_halfRect_iff {A T : ℝ} (hA : 1 / 2 ≤ A) (hT : 0 ≤ T) (u : ℂ) :
    u ∈ Complex.Rectangle ((1 / 2 : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I) ↔
      (1 / 2 ≤ u.re ∧ u.re ≤ A) ∧ (-T ≤ u.im ∧ u.im ≤ T) := by
  simp only [Complex.Rectangle, mem_reProdIm,
    show ((1 / 2 : ℂ) - (T : ℂ) * I).re = 1 / 2 by simp,
    show ((A : ℂ) + (T : ℂ) * I).re = A by simp,
    show ((1 / 2 : ℂ) - (T : ℂ) * I).im = -T by simp,
    show ((A : ℂ) + (T : ℂ) * I).im = T by simp,
    uIcc_of_le hA, uIcc_of_le (by linarith : -T ≤ T), mem_Icc]

private lemma regularNonvanishing_scatteringDet_of_selbergZeta {h Q : ℕ} {ell : List ℕ}
    {t : ℕ → ℝ} (hh_pos : 0 < h) {A T : ℝ} (hA1 : 1 < A) (hT : 0 < T)
    (hZreg : IsRegularNonvanishingOn (selbergZeta h Q ell t) (symmRectBoundary A T)) :
    IsRegularNonvanishingOn (scatteringDet h Q) (halfRectBoundary A T) := by
  rw [isRegularNonvanishingOn_iff]
  intro s hs
  have hs' := hs
  rw [mem_halfRectBoundary_iff] at hs'
  have hre_ge : 1 / 2 ≤ s.re := by rcases hs' with ⟨⟨h1, _⟩, _⟩ | ⟨h1 | h1, _⟩ <;> linarith
  have hs1 : s ≠ 1 := by
    intro h1
    rcases hs' with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
    · rw [h1, one_im] at him; linarith
    · rw [h1, one_im] at him; linarith
    · rw [h1, one_re] at hre; linarith
    · rw [h1, one_re] at hre; linarith
  refine ⟨analyticAt_scatteringDet_of_half_le_re hh_pos hre_ge hs1, ?_⟩
  rcases hs' with ⟨⟨hre1, hre2⟩, him⟩ | ⟨hre | hre, _⟩
  · have h1s_mem : 1 - s ∈ symmRectBoundary A T := by
      rw [mem_symmRectBoundary_iff]; left
      refine ⟨⟨by simp; linarith, by simp; linarith⟩, ?_⟩
      rcases him with h | h
      · exact Or.inr (by simp [h])
      · exact Or.inl (by simp [h])
    have hZ_ne : selbergZeta h Q ell t (1 - s) ≠ 0 :=
      ((isRegularNonvanishingOn_iff _ _).mp hZreg (1 - s) h1s_mem).2
    have hHφ1s_ne : scatteringHalfFactor h Q (1 - s) ≠ 0 := fun h0 ↦
      hZ_ne (by simp [selbergZeta_def, h0])
    have hs_half : s ≠ 1 / 2 := fun h2 ↦ by
      rcases him with h | h <;> (rw [h2, div_ofNat_im, one_im] at h; linarith)
    have hHφs_ne : scatteringHalfFactor h Q s ≠ 0 :=
      scatteringHalfFactor_ne_zero_of_half_le_re hh_pos hre_ge hs_half
    rw [scatteringDet_eq_halfFactor_ratio hh_pos hs_half hs1]
    exact div_ne_zero hHφ1s_ne hHφs_ne
  · have hseq : s = (1 / 2 : ℂ) + (s.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
    rw [hseq]
    intro h0
    have hnorm : ‖scatteringDet h Q ((1 / 2 : ℂ) + (s.im : ℂ) * I)‖ = 1 :=
      norm_scatteringDet_criticalLine (Q := Q) hh_pos s.im
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  · exact scatteringDet_ne_zero_of_one_lt_re hh_pos (by linarith)

private lemma finsum_indicator_spectralProduct {t lam : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) (ht_tendsto : Tendsto t atTop atTop)
    (hlam_eq : ∀ k : ℕ, lam k = if k = 0 then 0 else 1 / 4 + (t k) ^ 2)
    (hlam_seq : IsLaplaceEigenvalueSeq lam)
    (hsum_t4 : Summable (fun k : ℕ ↦ 1 / (t (k + 1)) ^ 4))
    {A T : ℝ} (hA1 : 1 < A) (hT : 0 < T) :
    (∑ᶠ u : ℂ, Set.indicator
        (Complex.Rectangle (((1 - A : ℝ) : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I))
        (fun u ↦ ((meromorphicOrderAt (spectralProduct t) u).untop₀ : ℂ)) u) =
      2 * (spectralCount lam T : ℂ) + 2 := by
  classical
  let z : ℂ := ((1 - A : ℝ) : ℂ) - (T : ℂ) * I
  let w : ℂ := (A : ℂ) + (T : ℂ) * I
  let gS : ℂ → ℂ := Set.indicator (Complex.Rectangle z w)
    (fun u ↦ ((meromorphicOrderAt (spectralProduct t) u).untop₀ : ℂ))
  have hmem_R (u : ℂ) := mem_symmRect_iff (by linarith : (1 / 2 : ℝ) ≤ A) hT.le u
  have hJ_fin : {j : ℕ | t (j + 1) ≤ T}.Finite := by
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp ht_tendsto) (T + 1)
    exact (Finset.range M).finite_toSet.subset fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; push Not at hge
      have := hM (j + 1) (by omega); linarith [hj.out]
  let J : Finset ℕ := hJ_fin.toFinset
  have hJ_card : J.card = spectralCount lam T := by
    rw [spectralCount_eq_card_Ioc lam hT]
    have hset_fin : {k : ℕ | 1 / 4 < lam k ∧ lam k ≤ 1 / 4 + T ^ 2}.Finite :=
      (hlam_seq.finite_le (1 / 4 + T ^ 2)).subset fun _ hk ↦ hk.2
    have heq_card : J.card = hset_fin.toFinset.card := by
      refine Finset.card_bij (fun j _ ↦ j + 1) ?_ (fun _ _ _ _ h ↦ Nat.succ.inj h) ?_
      · intro j hj
        have htj : t (j + 1) ≤ T := hJ_fin.mem_toFinset.mp hj
        have hpos : 0 < t (j + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos j)
        refine hset_fin.mem_toFinset.mpr ?_
        have hlamj : lam (j + 1) = 1 / 4 + (t (j + 1)) ^ 2 := by simp [hlam_eq]
        change 1 / 4 < lam (j + 1) ∧ lam (j + 1) ≤ 1 / 4 + T ^ 2
        rw [hlamj]; exact ⟨by nlinarith, by nlinarith⟩
      · intro k hk
        have hk' : 1 / 4 < lam k ∧ lam k ≤ 1 / 4 + T ^ 2 := hset_fin.mem_toFinset.mp hk
        have hk0 : k ≠ 0 := by
          rintro rfl
          have h0 : lam 0 = 0 := by simp [hlam_eq]
          linarith [hk'.1]
        refine ⟨k - 1, hJ_fin.mem_toFinset.mpr ?_, by omega⟩
        have hlamk : lam k = 1 / 4 + (t k) ^ 2 := by simp [hlam_eq, hk0]
        have hpos : 0 < t k := by rw [← ht0]; exact ht_mono (Nat.pos_of_ne_zero hk0)
        change t (k - 1 + 1) ≤ T
        rw [show k - 1 + 1 = k by omega]
        nlinarith [hk'.2, hlamk]
    rw [heq_card, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun k ↦ hset_fin.mem_toFinset)
  let P01 : Finset ℂ := {0, 1}
  let Ppos : Finset ℂ := J.image (fun j ↦ (1 / 2 : ℂ) + (t (j + 1) : ℂ) * I)
  let Pneg : Finset ℂ := J.image (fun j ↦ (1 / 2 : ℂ) - (t (j + 1) : ℂ) * I)
  have hsupp_sub : Function.support gS ⊆ ↑(P01 ∪ Ppos ∪ Pneg) := by
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu
    have huR : u ∈ Complex.Rectangle z w := by
      by_contra hnot; exact hu (Set.indicator_of_notMem hnot _)
    have hord_ne : meromorphicOrderAt (spectralProduct t) u ≠ 0 := by
      intro h0; exact hu (by simp [gS, Set.indicator_of_mem huR, h0])
    have hzero : u = 0 ∨ u = 1 ∨ ∃ j : ℕ, u = 1 / 2 + (t (j + 1) : ℂ) * I ∨
        u = 1 / 2 - (t (j + 1) : ℂ) * I := by
      by_contra hnot
      exact hord_ne (meromorphicOrderAt_spectralProduct_eq_zero ht0 ht_mono ht_tendsto hsum_t4 hnot)
    simp only [Finset.coe_union, mem_union, Finset.mem_coe, P01, Ppos, Pneg, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image]
    rcases hzero with rfl | rfl | ⟨j, rfl | rfl⟩
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · have hjT : t (j + 1) ≤ T := by have := ((hmem_R _).mp huR).2.2; simpa using this
      exact Or.inl (Or.inr ⟨j, hJ_fin.mem_toFinset.mpr hjT, rfl⟩)
    · have hjT : t (j + 1) ≤ T := by have := ((hmem_R _).mp huR).2.1; simp at this; linarith
      exact Or.inr ⟨j, hJ_fin.mem_toFinset.mpr hjT, rfl⟩
  have hd1 : Disjoint P01 Ppos := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [P01, Finset.mem_insert, Finset.mem_singleton, Ppos, Finset.mem_image] at h1 h2
    rcases h2 with ⟨j, _, rfl⟩
    have hpos : 0 < t (j + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos j)
    rcases h1 with h | h <;> (have := congr_arg Complex.im h; simp at this; linarith)
  have hd2 : Disjoint (P01 ∪ Ppos) Pneg := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [Finset.mem_union, P01, Finset.mem_insert, Finset.mem_singleton, Ppos, Pneg,
      Finset.mem_image] at h1 h2
    rcases h2 with ⟨j, _, rfl⟩
    have hpos : 0 < t (j + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos j)
    rcases h1 with (h | h) | ⟨k, _, h⟩
    · have := congr_arg Complex.im h; simp at this; linarith
    · have := congr_arg Complex.im h; simp at this; linarith
    · have hkpos : 0 < t (k + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos k)
      have := congr_arg Complex.im h; simp at this; linarith
  have hgS_one : ∀ u ∈ P01 ∪ Ppos ∪ Pneg, gS u = 1 := by
    intro u hu
    simp only [Finset.mem_union, P01, Finset.mem_insert, Finset.mem_singleton, Ppos, Pneg,
      Finset.mem_image] at hu
    have huR : u ∈ Complex.Rectangle z w := by
      rw [hmem_R]
      rcases hu with ((rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      · exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      · have hjT : t (j + 1) ≤ T := hJ_fin.mem_toFinset.mp hj
        have hpos : 0 < t (j + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos j)
        exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      · have hjT : t (j + 1) ≤ T := hJ_fin.mem_toFinset.mp hj
        have hpos : 0 < t (j + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos j)
        exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    have hcond : u = 0 ∨ u = 1 ∨ ∃ j : ℕ, u = 1 / 2 + (t (j + 1) : ℂ) * I ∨
        u = 1 / 2 - (t (j + 1) : ℂ) * I := by
      rcases hu with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨j, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨j, Or.inr rfl⟩)
    rw [show gS u = ((meromorphicOrderAt (spectralProduct t) u).untop₀ : ℂ) from
        Set.indicator_of_mem huR _,
      meromorphicOrderAt_spectralProduct_eq_one ht0 ht_mono ht_tendsto hsum_t4 hcond]
    simp
  have hcard_pos : Ppos.card = J.card := Finset.card_image_of_injective J fun a b hab ↦ by
    have h : t (a + 1) = t (b + 1) := by simpa using congr_arg Complex.im hab
    exact Nat.succ.inj (ht_mono.injective h)
  have hcard_neg : Pneg.card = J.card := Finset.card_image_of_injective J fun a b hab ↦ by
    have h : -t (a + 1) = -t (b + 1) := by simpa using congr_arg Complex.im hab
    exact Nat.succ.inj (ht_mono.injective (neg_inj.mp h))
  have hcard_01 : P01.card = 2 := by simp [P01]
  change (∑ᶠ u : ℂ, gS u) = _
  rw [finsum_eq_sum_of_support_subset gS hsupp_sub,
    Finset.sum_congr rfl hgS_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    hcard_01, hcard_pos, hcard_neg, hJ_card]
  push_cast; ring

private lemma finsum_indicator_scatteringDet {h Q : ℕ} (hh_pos : 0 < h)
    {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hφreg : IsRegularNonvanishingOn (scatteringDet h Q) (halfRectBoundary A T)) :
    (∑ᶠ s : ℂ, Set.indicator
        (Complex.Rectangle ((1 / 2 : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I))
        (fun u ↦ ((meromorphicOrderAt (scatteringDet h Q) u).untop₀ : ℂ)) s) =
      2 * (scatteringZeroCountInStrip (scatteringDet h Q) A T : ℂ) - 1 := by
  let φ : ℂ → ℂ := scatteringDet h Q
  let z_h : ℂ := (1 / 2 : ℂ) - (T : ℂ) * I
  let w : ℂ := (A : ℂ) + (T : ℂ) * I
  have hre_h : z_h.re ≤ w.re := by simp [z_h, w]; linarith
  have him_h : z_h.im ≤ w.im := by simp [z_h, w]; linarith
  have hfr_h_eq : frontier (Complex.Rectangle z_h w) = halfRectBoundary A T :=
    frontier_rectangle_halfRect (by linarith) hT.le
  have hmem_Rh (u : ℂ) := mem_halfRect_iff (by linarith : (1 / 2 : ℝ) ≤ A) hT.le u
  have hcont_ldφ : ContinuousOn (logDeriv φ) (halfRectBoundary A T) := by
    intro u hu
    have hreg := (isRegularNonvanishingOn_iff _ _).mp hφreg u hu
    exact ((hreg.1.deriv.continuousAt.div hreg.1.continuousAt hreg.2).congr
      (Filter.Eventually.of_forall fun v ↦ (logDeriv_apply φ v).symm)).continuousWithinAt
  have hφ_clean : ∀ x ∈ Complex.Rectangle z_h w, x ∉ (∅ : Finset ℂ) →
      meromorphicOrderAt φ x = 0 → AnalyticAt ℂ φ x ∧ φ x ≠ 0 := by
    intro x hx _ hord
    have hx_re : 1 / 2 ≤ x.re := ((hmem_Rh x).mp hx).1.1
    have hx1 : x ≠ 1 := by
      rintro rfl; rw [meromorphicOrderAt_scatteringDet_one hh_pos] at hord; simp at hord
    have han := analyticAt_scatteringDet_of_half_le_re (Q := Q) hh_pos hx_re hx1
    refine ⟨han, fun h0 ↦ ?_⟩
    have hpos : 0 < analyticOrderAt φ x := (han.analyticOrderAt_ne_zero.mpr h0).bot_lt
    rw [han.meromorphicOrderAt_eq] at hord
    cases ho : analyticOrderAt φ x with
    | top => rw [ho] at hord; simp at hord
    | coe n =>
      rw [ho] at hord
      simp only [ENat.map_natCast, WithTop.coe_eq_zero, Nat.cast_eq_zero] at hord
      subst hord; rw [ho] at hpos; exact lt_irrefl 0 hpos
  have hap_φ := argumentPrinciple_rectBoundary_of_meromorphic (f := φ) hre_h him_h
    (meromorphic_scatteringDet hh_pos) (meromorphicOrderAt_scatteringDet_ne_top hh_pos)
    (by rw [hfr_h_eq]; exact hφreg) ∅ (by simp) hφ_clean
  rw [integral_rectBoundary_halfRect (by linarith) hT.le hcont_ldφ] at hap_φ
  have hφap := scatteringDet_argumentPrinciple (Q := Q) hh_pos A T hA1 hA32 hT hφreg
  rw [realScatteringDivisor_scatteringDet hh_pos A] at hφap
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpiC) Complex.I_ne_zero
  have h4pi : 4 * (Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpiC
  have h4piI : 4 * (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero h4pi Complex.I_ne_zero
  have hLHS_eq : polygonalContourIntegral (logDeriv φ) A T -
      I * (∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I * (2 * (scatteringZeroCountInStrip φ A T : ℂ) - 1) := by
    have hmul := congr_arg (fun x : ℂ ↦ 4 * (Real.pi : ℂ) * I * x) hφap
    have h1 : 4 * (Real.pi : ℂ) * I *
        ((1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T) =
        polygonalContourIntegral (logDeriv φ) A T := by
      rw [← mul_assoc, mul_one_div_cancel h4piI, one_mul]
    have h2 : 4 * (Real.pi : ℂ) * I *
        ((1 / (4 * (Real.pi : ℂ))) *
          ∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        I * ∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
      calc 4 * (Real.pi : ℂ) * I * ((1 / (4 * (Real.pi : ℂ))) * _)
          = (4 * (Real.pi : ℂ) * (1 / (4 * (Real.pi : ℂ)))) *
              (I * ∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by ring
        _ = _ := by rw [mul_one_div_cancel h4pi, one_mul]
    simp only [Int.cast_zero, zero_div, add_zero] at hmul
    linear_combination hmul - h1 + h2
  exact mul_left_cancel₀ h2piI (hap_φ.symm.trans hLHS_eq)

private lemma finsum_indicator_scatteringHalfFactor {h Q : ℕ} (hh_pos : 0 < h)
    {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hφreg : IsRegularNonvanishingOn (scatteringDet h Q) (halfRectBoundary A T)) :
    (∑ᶠ u : ℂ, Set.indicator
        (Complex.Rectangle (((1 - A : ℝ) : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I))
        (fun u ↦ ((meromorphicOrderAt (scatteringHalfFactor h Q) u).untop₀ : ℂ)) u) =
      2 * (scatteringZeroCountInStrip (scatteringDet h Q) A T : ℂ) - 2 := by
  let φ : ℂ → ℂ := scatteringDet h Q
  let Hφ : ℂ → ℂ := scatteringHalfFactor h Q
  let z : ℂ := ((1 - A : ℝ) : ℂ) - (T : ℂ) * I
  let w : ℂ := (A : ℂ) + (T : ℂ) * I
  let z_h : ℂ := (1 / 2 : ℂ) - (T : ℂ) * I
  let gHφ : ℂ → ℂ := Set.indicator (Complex.Rectangle z w)
    (fun u ↦ ((meromorphicOrderAt Hφ u).untop₀ : ℂ))
  let fφ : ℂ → ℂ := Set.indicator (Complex.Rectangle z_h w)
    (fun u ↦ ((meromorphicOrderAt φ u).untop₀ : ℂ))
  have hmem_R (u : ℂ) := mem_symmRect_iff (by linarith : (1 / 2 : ℝ) ≤ A) hT.le u
  have hmem_Rh (u : ℂ) := mem_halfRect_iff (by linarith : (1 / 2 : ℝ) ≤ A) hT.le u
  have hsum_fφ : (∑ᶠ s : ℂ, fφ s) = 2 * (scatteringZeroCountInStrip φ A T : ℂ) - 1 :=
    finsum_indicator_scatteringDet hh_pos hA1 hA32 hT hφreg
  have hpt : ∀ u : ℂ, gHφ u = fφ (1 - u) + if u = 1 / 2 then (-1 : ℂ) else 0 := by
    intro u
    by_cases huh : u = 1 / 2
    · subst huh
      have h12R : (1 / 2 : ℂ) ∈ Complex.Rectangle z w :=
        (hmem_R (1 / 2)).mpr ⟨⟨by norm_num; linarith, by norm_num; linarith⟩,
          ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      have h12_fr : (1 : ℂ) - 1 / 2 ∈ halfRectBoundary A T := by
        rw [mem_halfRectBoundary_iff]; right; refine ⟨Or.inl (by norm_num), ?_⟩
        simp [hT.le]
      have hφ_ord0 : meromorphicOrderAt φ (1 - 1 / 2) = 0 := by
        have hreg := (isRegularNonvanishingOn_iff _ _).mp hφreg _ h12_fr
        rw [hreg.1.meromorphicOrderAt_eq, hreg.1.analyticOrderAt_eq_zero.mpr hreg.2]; rfl
      have hf0 : fφ (1 - 1 / 2) = 0 := by
        by_cases hmem : (1 : ℂ) - 1 / 2 ∈ Complex.Rectangle z_h w
        · rw [show fφ (1 - 1 / 2) = ((meromorphicOrderAt φ (1 - 1 / 2)).untop₀ : ℂ) from
            Set.indicator_of_mem hmem _, hφ_ord0]; simp
        · exact Set.indicator_of_notMem hmem _
      rw [show gHφ (1 / 2) = ((meromorphicOrderAt Hφ (1 / 2)).untop₀ : ℂ) from
        Set.indicator_of_mem h12R _, meromorphicOrderAt_scatteringHalfFactor_half hh_pos, hf0]
      simp
    · simp only [huh, ↓reduceIte, add_zero]
      by_cases huR : u ∈ Complex.Rectangle z w
      · by_cases hu0 : u = 0
        · subst hu0
          have h1Rh : (1 : ℂ) - 0 ∈ Complex.Rectangle z_h w :=
            (hmem_Rh (1 - 0)).mpr ⟨⟨by norm_num, by simp [hA1.le]⟩,
              ⟨by simp [hT.le], by simp [hT.le]⟩⟩
          rw [show gHφ 0 = ((meromorphicOrderAt Hφ 0).untop₀ : ℂ) from
            Set.indicator_of_mem huR _,
            show fφ (1 - 0) = ((meromorphicOrderAt φ (1 - 0)).untop₀ : ℂ) from
              Set.indicator_of_mem h1Rh _,
            sub_zero, meromorphicOrderAt_scatteringHalfFactor_zero hh_pos,
            meromorphicOrderAt_scatteringDet_one hh_pos]
        · by_cases hre_lt : u.re < 1 / 2
          · have h1uRh : 1 - u ∈ Complex.Rectangle z_h w := by
              have ⟨⟨h1, _⟩, ⟨h3, h4⟩⟩ := (hmem_R u).mp huR
              exact (hmem_Rh (1 - u)).mpr
                ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
            rw [show gHφ u = ((meromorphicOrderAt Hφ u).untop₀ : ℂ) from
              Set.indicator_of_mem huR _,
              show fφ (1 - u) = ((meromorphicOrderAt φ (1 - u)).untop₀ : ℂ) from
                Set.indicator_of_mem h1uRh _]
            have hord_eq : meromorphicOrderAt Hφ u = meromorphicOrderAt φ (1 - u) := by
              set s : ℂ := 1 - u
              have hs_re : 1 / 2 < s.re := by simp only [s, sub_re, one_re]; linarith
              have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re; linarith
              have hsh : s ≠ 1 / 2 := fun h ↦ by rw [h, div_ofNat_re, one_re] at hs_re; linarith
              have hs1 : s ≠ 1 := fun h ↦ hu0 (by linear_combination -h)
              have hHφs_an := analyticAt_scatteringHalfFactor (Q := Q) hh_pos hs0 hsh
              have hHφs_ne :=
                scatteringHalfFactor_ne_zero_of_half_le_re (Q := Q) hh_pos hs_re.le hsh
              have hev : (fun v ↦ Hφ (1 - v)) =ᶠ[𝓝[≠] s] (φ * Hφ) := by
                have h1 : ∀ᶠ v in 𝓝 s, v ≠ 1 / 2 := isOpen_ne.mem_nhds hsh
                have h2 : ∀ᶠ v in 𝓝 s, v ≠ 1 := isOpen_ne.mem_nhds hs1
                have h4 : ∀ᶠ v in 𝓝 s, Hφ v ≠ 0 := hHφs_an.continuousAt.eventually_ne hHφs_ne
                filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and h4))]
                  with v ⟨hv1, hv2, hv4⟩
                have hr := scatteringDet_eq_halfFactor_ratio (Q := Q) hh_pos hv1 hv2
                exact (div_mul_cancel₀ (Hφ (1 - v)) hv4).symm.trans (by rw [← hr]; rfl)
              have hHφs_ord : meromorphicOrderAt Hφ s = 0 := by
                rw [hHφs_an.meromorphicOrderAt_eq,
                  hHφs_an.analyticOrderAt_eq_zero.mpr hHφs_ne]; rfl
              have h1_eq : meromorphicOrderAt Hφ u = meromorphicOrderAt (fun v ↦ Hφ (1 - v)) s := by
                rw [meromorphicOrderAt_one_sub (meromorphic_scatteringHalfFactor hh_pos)
                  (by rw [show 1 - s = u by dsimp [s]; ring]
                      exact meromorphicOrderAt_scatteringHalfFactor_ne_top hh_pos u)]
                congr 1; dsimp [s]; ring
              rw [h1_eq, meromorphicOrderAt_congr hev,
                meromorphicOrderAt_mul (meromorphic_scatteringDet hh_pos s)
                  (meromorphic_scatteringHalfFactor hh_pos s),
                hHφs_ord, add_zero]
            rw [hord_eq]
          · push Not at hre_lt
            have hHφu_an := analyticAt_scatteringHalfFactor (Q := Q) hh_pos hu0 huh
            have hHφu_ne :=
              scatteringHalfFactor_ne_zero_of_half_le_re (Q := Q) hh_pos hre_lt huh
            have hHφu_ord : meromorphicOrderAt Hφ u = 0 := by
              rw [hHφu_an.meromorphicOrderAt_eq,
                hHφu_an.analyticOrderAt_eq_zero.mpr hHφu_ne]; rfl
            rw [show gHφ u = ((meromorphicOrderAt Hφ u).untop₀ : ℂ) from
              Set.indicator_of_mem huR _, hHφu_ord]
            simp only [WithTop.untop₀_zero, Int.cast_zero]
            by_cases h1uRh : 1 - u ∈ Complex.Rectangle z_h w
            · have h1u_re : (1 - u).re = 1 / 2 := by
                have hge := ((hmem_Rh (1 - u)).mp h1uRh).1.1
                simp only [sub_re, one_re] at hge ⊢; linarith
              have h1u_fr : 1 - u ∈ halfRectBoundary A T := by
                rw [mem_halfRectBoundary_iff]; right
                exact ⟨Or.inl h1u_re, ((hmem_Rh (1 - u)).mp h1uRh).2⟩
              have hreg := (isRegularNonvanishingOn_iff _ _).mp hφreg (1 - u) h1u_fr
              have hφ_ord0 : meromorphicOrderAt φ (1 - u) = 0 := by
                rw [hreg.1.meromorphicOrderAt_eq, hreg.1.analyticOrderAt_eq_zero.mpr hreg.2]; rfl
              rw [show fφ (1 - u) = ((meromorphicOrderAt φ (1 - u)).untop₀ : ℂ) from
                Set.indicator_of_mem h1uRh _, hφ_ord0]; simp
            · exact (Set.indicator_of_notMem h1uRh _).symm
      · have h1u_not : 1 - u ∉ Complex.Rectangle z_h w := by
          intro h1uRh
          have ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := (hmem_Rh (1 - u)).mp h1uRh
          simp only [sub_re, one_re, sub_im, one_im, zero_sub] at h1 h2 h3 h4
          exact huR ((hmem_R u).mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        dsimp only [gHφ, fφ]
        rw [Set.indicator_of_notMem huR, Set.indicator_of_notMem h1u_not]
  have hsupp_fφ1 : (Function.support (fun u : ℂ ↦ fφ (1 - u))).Finite := by
    have hfin := finite_support_indicator_untop₀ (z := z_h) (w := w)
      (meromorphic_scatteringDet (Q := Q) hh_pos)
    exact hfin.preimage (Equiv.subLeft (1 : ℂ)).injective.injOn
  have hsupp_pt :
      (Function.support (fun u : ℂ ↦ if u = (1 / 2 : ℂ) then (-1 : ℂ) else 0)).Finite :=
    (Set.finite_singleton (1 / 2 : ℂ)).subset fun u hu ↦ by
      simp only [Function.mem_support, ne_eq] at hu
      by_cases h : u = 1 / 2
      · exact h
      · simp only [h, ↓reduceIte] at hu; exact absurd trivial hu
  have hsum_pt : (∑ᶠ u : ℂ, if u = (1 / 2 : ℂ) then (-1 : ℂ) else 0) = -1 := by
    rw [finsum_eq_single _ (1 / 2 : ℂ) (fun u hu ↦ by simp only [hu, ↓reduceIte])]; simp
  have hcomp : (∑ᶠ u : ℂ, fφ (1 - u)) = ∑ᶠ s : ℂ, fφ s :=
    finsum_comp_equiv (Equiv.subLeft (1 : ℂ))
  change (∑ᶠ u : ℂ, gHφ u) = _
  rw [show gHφ = fun u ↦ fφ (1 - u) + if u = 1 / 2 then (-1 : ℂ) else 0 from funext hpt,
    finsum_add_distrib hsupp_fφ1 hsupp_pt, hcomp, hsum_fφ, hsum_pt]
  ring

private lemma continuousOn_logDeriv_of_regular {f : ℂ → ℂ} {s : Set ℂ}
    (hf : IsRegularNonvanishingOn f s) : ContinuousOn (logDeriv f) s := fun u hu ↦
  let hreg := (isRegularNonvanishingOn_iff _ _).mp hf u hu
  ((hreg.1.deriv.continuousAt.div hreg.1.continuousAt hreg.2).congr
    (Filter.Eventually.of_forall fun v ↦ (logDeriv_apply f v).symm)).continuousWithinAt

private lemma selbergZeta_contour_relation {h Q : ℕ} {ell : List ℕ} {t : ℕ → ℝ}
    (hh_pos : 0 < h) (hell2 : ∀ m ∈ ell, 2 ≤ m)
    (hS_an : ∀ s : ℂ, AnalyticAt ℂ (spectralProduct t) s)
    {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hZreg : IsRegularNonvanishingOn (selbergZeta h Q ell t) (symmRectBoundary A T))
    (hφreg : IsRegularNonvanishingOn (scatteringDet h Q) (halfRectBoundary A T))
    (hcont_ldZ : ContinuousOn (logDeriv (selbergZeta h Q ell t)) (symmRectBoundary A T)) :
    polygonalContourIntegral (logDeriv (selbergZeta h Q ell t)) A T -
      polygonalContourIntegral (fun v ↦ logDeriv (selbergZeta h Q ell t) (1 - v)) A T =
      2 * polygonalContourIntegral (logDeriv (selbergZeta h Q ell t)) A T +
        polygonalContourIntegral (logDeriv (scatteringDet h Q)) A T -
        polygonalContourIntegral (selbergCFunction 0 ell) A T := by
  let Z : ℂ → ℂ := selbergZeta h Q ell t
  let φ : ℂ → ℂ := scatteringDet h Q
  let Hφ : ℂ → ℂ := scatteringHalfFactor h Q
  let HC : ℂ → ℂ := PaperLib.AutomorphicForm.selbergGammaFactor 0 1 ell
  let S : ℂ → ℂ := spectralProduct t
  have hZ_split : Z = Hφ * HC * S := funext (selbergZeta_def h Q ell t)
  have hcont_ldφ : ContinuousOn (logDeriv φ) (halfRectBoundary A T) :=
    continuousOn_logDeriv_of_regular hφreg
  have hcont_C : ContinuousOn (selbergCFunction 0 ell) (halfRectBoundary A T) := by
    let rC : ℂ → ℂ := fun v ↦ HC (1 - v) / HC v
    have hbd_strip : ∀ u ∈ halfRectBoundary A T, -1 / 2 < u.re ∧ u.re < 3 / 2 ∧ u ≠ 0 ∧ u ≠ 1 := by
      intro u hu
      rw [mem_halfRectBoundary_iff] at hu
      have hlo : 1 / 2 ≤ u.re := by rcases hu with ⟨⟨h1, _⟩, _⟩ | ⟨h1 | h1, _⟩ <;> linarith
      have hhi : u.re ≤ A := by rcases hu with ⟨⟨_, h2⟩, _⟩ | ⟨h2 | h2, _⟩ <;> linarith
      have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hlo; linarith
      have hu1 : u ≠ 1 := by
        intro h1; rcases hu with ⟨_, h | h⟩ | ⟨h | h, _⟩
        · rw [h1, one_im] at h; linarith
        · rw [h1, one_im] at h; linarith
        · rw [h1, one_re] at h; linarith
        · rw [h1, one_re] at h; linarith
      exact ⟨by linarith, by linarith, hu0, hu1⟩
    intro u hu
    have hst := hbd_strip u hu
    have h1 := PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor
      (g := 0) (h := 1) hell2 hst.1 hst.2.2.1
    have h2 := PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor
      (g := 0) (h := 1) hell2
      (by simp only [sub_re, one_re]; linarith) (sub_ne_zero.mpr (Ne.symm hst.2.2.2))
    have hr_an : AnalyticAt ℂ rC u :=
      (h2.1.comp (analyticAt_const.sub analyticAt_id)).div h1.1 h1.2
    have hr_ne : rC u ≠ 0 := div_ne_zero h2.2 h1.2
    have hneg_cont : ContinuousAt (fun v ↦ -logDeriv rC v) u :=
      ((hr_an.deriv.continuousAt.div hr_an.continuousAt hr_ne).congr
        (Filter.Eventually.of_forall fun v ↦ (logDeriv_apply rC v).symm)).neg
    refine hneg_cont.continuousWithinAt.congr (fun v hv ↦ ?_) ?_
    · rw [PaperLib.AutomorphicForm.logDeriv_selbergGammaFactor_ratio hell2
        (Or.inr (hbd_strip v hv)), PaperLib.AutomorphicForm.selbergTraceKernel_one, neg_neg]
    · rw [PaperLib.AutomorphicForm.logDeriv_selbergGammaFactor_ratio hell2 (Or.inr hst),
        PaperLib.AutomorphicForm.selbergTraceKernel_one, neg_neg]
  have hld_rel : ∀ {u : ℂ}, u ∈ symmRectBoundary A T → 1 - u ∈ symmRectBoundary A T →
      u ∈ halfRectBoundary A T → u ≠ 1 / 2 →
      logDeriv Z u - logDeriv Z (1 - u) =
        2 * logDeriv Z u + logDeriv φ u - selbergCFunction 0 ell u := by
    intro u hu_symm h1u_symm hu_half hu_half_ne
    have hu' := hu_half
    rw [mem_halfRectBoundary_iff] at hu'
    have hu_re_lo : 1 / 2 ≤ u.re := by rcases hu' with ⟨⟨h1, _⟩, _⟩ | ⟨h1 | h1, _⟩ <;> linarith
    have hu_re_hi : u.re ≤ A := by rcases hu' with ⟨⟨_, h2⟩, _⟩ | ⟨h2 | h2, _⟩ <;> linarith
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hu_re_lo; linarith
    have hu1 : u ≠ 1 := by
      intro h1; rcases hu' with ⟨_, him' | him'⟩ | ⟨hre' | hre', _⟩
      · rw [h1, one_im] at him'; linarith
      · rw [h1, one_im] at him'; linarith
      · rw [h1, one_re] at hre'; linarith
      · rw [h1, one_re] at hre'; linarith
    have h1u0 : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    have h1u_half : 1 - u ≠ 1 / 2 := fun h ↦ hu_half_ne (by linear_combination -h)
    have hZ_u_ne : Z u ≠ 0 := ((isRegularNonvanishingOn_iff _ _).mp hZreg u hu_symm).2
    have hZ_1u_ne : Z (1 - u) ≠ 0 :=
      ((isRegularNonvanishingOn_iff _ _).mp hZreg (1 - u) h1u_symm).2
    have hHφ_u_an : AnalyticAt ℂ Hφ u := analyticAt_scatteringHalfFactor hh_pos hu0 hu_half_ne
    have hHφ_u_ne : Hφ u ≠ 0 :=
      scatteringHalfFactor_ne_zero_of_half_le_re hh_pos hu_re_lo hu_half_ne
    have hHφ_1u_an : AnalyticAt ℂ Hφ (1 - u) :=
      analyticAt_scatteringHalfFactor hh_pos h1u0 h1u_half
    have hHφ_1u_ne : Hφ (1 - u) ≠ 0 := fun h0 ↦ hZ_1u_ne (by simp [Z, selbergZeta_def, Hφ, h0])
    have hHC_u := PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor
      (g := 0) (h := 1) hell2 (s := u) (by linarith) hu0
    have hHC_1u := PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor
      (g := 0) (h := 1) hell2 (s := 1 - u)
      (by simp only [sub_re, one_re]; linarith) h1u0
    have hS_u_ne : S u ≠ 0 := fun h0 ↦ hZ_u_ne (by simp [Z, selbergZeta_def, S, h0])
    have hS_1u_ne : S (1 - u) ≠ 0 := fun h0 ↦ hZ_1u_ne (by simp [Z, selbergZeta_def, S, h0])
    have hφ_u := (isRegularNonvanishingOn_iff _ _).mp hφreg u hu_half
    have hld_Hφ : -logDeriv Hφ (1 - u) = logDeriv φ u + logDeriv Hφ u := by
      have hev : (fun v ↦ Hφ (1 - v)) =ᶠ[𝓝 u] (fun v ↦ φ v * Hφ v) := by
        have h1 : ∀ᶠ v in 𝓝 u, v ≠ 1 / 2 := isOpen_ne.mem_nhds hu_half_ne
        have h2 : ∀ᶠ v in 𝓝 u, v ≠ 1 := isOpen_ne.mem_nhds hu1
        have h4 : ∀ᶠ v in 𝓝 u, Hφ v ≠ 0 := hHφ_u_an.continuousAt.eventually_ne hHφ_u_ne
        filter_upwards [h1, h2, h4] with v hv1 hv2 hv4
        have hr := scatteringDet_eq_halfFactor_ratio (Q := Q) hh_pos hv1 hv2
        exact (div_mul_cancel₀ (Hφ (1 - v)) hv4).symm.trans (by rw [← hr])
      have hself : Hφ (1 - u) = φ u * Hφ u := hev.self_of_nhds
      have hEq : logDeriv (fun v ↦ Hφ (1 - v)) u = logDeriv (fun v ↦ φ v * Hφ v) u := by
        rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hself]
      rw [logDeriv_comp_one_sub hHφ_1u_an.differentiableAt] at hEq
      rw [hEq]
      exact logDeriv_mul (f := φ) (g := Hφ) u hφ_u.2 hHφ_u_ne
        hφ_u.1.differentiableAt hHφ_u_an.differentiableAt
    have hld_HC : -logDeriv HC (1 - u) - logDeriv HC u = -selbergCFunction 0 ell u := by
      have h1 : logDeriv ((fun v : ℂ ↦ HC (1 - v)) / HC) u = -selbergCFunction 0 ell u := by
        rw [← PaperLib.AutomorphicForm.selbergTraceKernel_one 0 ell u]
        exact PaperLib.AutomorphicForm.logDeriv_selbergGammaFactor_ratio hell2
          (Or.inr ⟨by linarith, by linarith, hu0, hu1⟩)
      have hcomp_d : DifferentiableAt ℂ (fun v : ℂ ↦ HC (1 - v)) u :=
        DifferentiableAt.comp (g := HC) (f := fun v : ℂ ↦ (1 : ℂ) - v) u
          hHC_1u.1.differentiableAt ((differentiableAt_const (1 : ℂ)).sub differentiableAt_fun_id)
      rw [logDeriv_div (f := fun v : ℂ ↦ HC (1 - v)) (g := HC) u
        hHC_1u.2 hHC_u.2 hcomp_d hHC_u.1.differentiableAt,
        logDeriv_comp_one_sub hHC_1u.1.differentiableAt] at h1
      exact h1
    have hld_S : -logDeriv S (1 - u) = logDeriv S u := by
      have h1 : logDeriv (fun v ↦ S (1 - v)) u = logDeriv S u := by
        rw [show (fun v ↦ S (1 - v)) = S from funext (spectralProduct_one_sub t)]
      rwa [logDeriv_comp_one_sub (hS_an (1 - u)).differentiableAt] at h1
    have hld_Zu : logDeriv Z u = logDeriv Hφ u + logDeriv HC u + logDeriv S u := by
      rw [hZ_split, logDeriv_mul (f := Hφ * HC) (g := S) u
        (mul_ne_zero hHφ_u_ne hHC_u.2) hS_u_ne
        (hHφ_u_an.differentiableAt.mul hHC_u.1.differentiableAt) (hS_an u).differentiableAt,
        logDeriv_mul (f := Hφ) (g := HC) u hHφ_u_ne hHC_u.2
          hHφ_u_an.differentiableAt hHC_u.1.differentiableAt]
    have hld_Z1u : logDeriv Z (1 - u) =
        logDeriv Hφ (1 - u) + logDeriv HC (1 - u) + logDeriv S (1 - u) := by
      rw [hZ_split, logDeriv_mul (f := Hφ * HC) (g := S) (1 - u)
        (mul_ne_zero hHφ_1u_ne hHC_1u.2) hS_1u_ne
        (hHφ_1u_an.differentiableAt.mul hHC_1u.1.differentiableAt)
        (hS_an (1 - u)).differentiableAt,
        logDeriv_mul (f := Hφ) (g := HC) (1 - u) hHφ_1u_ne hHC_1u.2
          hHφ_1u_an.differentiableAt hHC_1u.1.differentiableAt]
    linear_combination -hld_Zu - hld_Z1u + hld_Hφ + hld_HC + hld_S
  have h1s_symm : ∀ {v : ℂ}, v ∈ symmRectBoundary A T → 1 - v ∈ symmRectBoundary A T := by
    intro v hv
    rw [mem_symmRectBoundary_iff] at hv ⊢
    rcases hv with ⟨⟨h1, h2⟩, h | h⟩ | ⟨h | h, ⟨h3, h4⟩⟩
    · exact Or.inl ⟨⟨by simp; linarith, by simp; linarith⟩, Or.inr (by simp [h])⟩
    · exact Or.inl ⟨⟨by simp; linarith, by simp; linarith⟩, Or.inl (by simp [h])⟩
    · exact Or.inr ⟨Or.inr (by simp [h]), ⟨by simp; linarith, by simp; linarith⟩⟩
    · exact Or.inr ⟨Or.inl (by simp [h]), ⟨by simp; linarith, by simp; linarith⟩⟩
  have hcont_ldZ1 : ContinuousOn (fun v ↦ logDeriv Z (1 - v)) (symmRectBoundary A T) :=
    hcont_ldZ.comp (continuous_const.sub continuous_id).continuousOn fun _ hv ↦ h1s_symm hv
  have hedge_eq : ∀ {a b : ℝ} {γ : ℝ → ℂ}, a ≤ b → Continuous γ →
      (∀ x ∈ Icc a b, γ x ∈ symmRectBoundary A T) →
      (∀ x ∈ Icc a b, γ x ∈ halfRectBoundary A T) →
      (∀ x ∈ Icc a b, γ x ≠ 1 / 2) →
      (∫ x in a..b, logDeriv Z (γ x)) - (∫ x in a..b, logDeriv Z (1 - γ x)) =
        2 * (∫ x in a..b, logDeriv Z (γ x)) + (∫ x in a..b, logDeriv φ (γ x)) -
          (∫ x in a..b, selbergCFunction 0 ell (γ x)) := by
    intro a b γ hab hγ hs hh hne
    have hi1 : IntervalIntegrable (fun x ↦ logDeriv Z (γ x)) volume a b :=
      (hcont_ldZ.comp hγ.continuousOn hs).intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun x ↦ logDeriv Z (1 - γ x)) volume a b :=
      (hcont_ldZ1.comp hγ.continuousOn hs).intervalIntegrable_of_Icc hab
    have hi3 : IntervalIntegrable (fun x ↦ logDeriv φ (γ x)) volume a b :=
      (hcont_ldφ.comp hγ.continuousOn hh).intervalIntegrable_of_Icc hab
    have hi4 : IntervalIntegrable (fun x ↦ selbergCFunction 0 ell (γ x)) volume a b :=
      (hcont_C.comp hγ.continuousOn hh).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul 2) hi3,
      ← intervalIntegral.integral_sub ((hi1.const_mul 2).add hi3) hi4]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    exact hld_rel (hs x hx) (h1s_symm (hs x hx)) (hh x hx) (hne x hx)
  have hbot_eq := hedge_eq (a := (1 / 2 : ℝ)) (b := A)
    (γ := fun σ : ℝ ↦ (σ : ℂ) - (T : ℂ) * I) (by linarith)
    (Complex.continuous_ofReal.sub continuous_const)
    (fun σ hσ ↦ by
      rw [mem_symmRectBoundary_iff]; left
      exact ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩, Or.inl (by simp)⟩)
    (fun σ hσ ↦ by
      rw [mem_halfRectBoundary_iff]; left; exact ⟨by simpa using hσ, Or.inl (by simp)⟩)
    (fun σ _ h ↦ by have := congr_arg Complex.im h; simp at this; linarith)
  have htop_eq := hedge_eq (a := (1 / 2 : ℝ)) (b := A)
    (γ := fun σ : ℝ ↦ (σ : ℂ) + (T : ℂ) * I) (by linarith)
    (Complex.continuous_ofReal.add continuous_const)
    (fun σ hσ ↦ by
      rw [mem_symmRectBoundary_iff]; left
      exact ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩, Or.inr (by simp)⟩)
    (fun σ hσ ↦ by
      rw [mem_halfRectBoundary_iff]; left; exact ⟨by simpa using hσ, Or.inr (by simp)⟩)
    (fun σ _ h ↦ by have := congr_arg Complex.im h; simp at this; linarith)
  have hright_eq := hedge_eq (a := -T) (b := T)
    (γ := fun y : ℝ ↦ (A : ℂ) + (y : ℂ) * I) (by linarith)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (fun y hy ↦ by
      rw [mem_symmRectBoundary_iff]; right; exact ⟨Or.inr (by simp), by simpa using hy⟩)
    (fun y hy ↦ by
      rw [mem_halfRectBoundary_iff]; right; exact ⟨Or.inr (by simp), by simpa using hy⟩)
    (fun y _ h ↦ by have := congr_arg Complex.re h; simp at this; linarith)
  simp only [polygonalContourIntegral_def]
  linear_combination hbot_eq + I * hright_eq - htop_eq

private lemma remainder_eq_contourIntegral {h Q : ℕ} {ell : List ℕ} {t lam : ℕ → ℝ}
    (hh_pos : 0 < h) (hell2 : ∀ m ∈ ell, 2 ≤ m)
    (ht0 : t 0 = 0) (ht_mono : StrictMono t) (ht_tendsto : Tendsto t atTop atTop)
    (hlam_eq : ∀ k : ℕ, lam k = if k = 0 then 0 else 1 / 4 + (t k) ^ 2)
    (hlam_seq : IsLaplaceEigenvalueSeq lam)
    (hsum_t4 : Summable (fun k : ℕ ↦ 1 / (t (k + 1)) ^ 4))
    (hS_an : ∀ s : ℂ, AnalyticAt ℂ (spectralProduct t) s)
    (hZ_mer : Meromorphic (selbergZeta h Q ell t))
    (hZ_ne_top : ∀ s : ℂ, meromorphicOrderAt (selbergZeta h Q ell t) s ≠ ⊤)
    (hS_ne_top : ∀ s : ℂ, meromorphicOrderAt (spectralProduct t) s ≠ ⊤)
    {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hZreg : IsRegularNonvanishingOn (selbergZeta h Q ell t) (symmRectBoundary A T)) :
    (((spectralCount lam T : ℝ) - scatteringMainTerm h Q ell T : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ) * I)) *
        polygonalContourIntegral (logDeriv (selbergZeta h Q ell t)) A T := by
  have hφreg := regularNonvanishing_scatteringDet_of_selbergZeta hh_pos hA1 hT hZreg
  let Z : ℂ → ℂ := selbergZeta h Q ell t
  let S : ℂ → ℂ := spectralProduct t
  let HC : ℂ → ℂ := PaperLib.AutomorphicForm.selbergGammaFactor 0 1 ell
  let Hφ : ℂ → ℂ := scatteringHalfFactor h Q
  let φ : ℂ → ℂ := scatteringDet h Q
  have hS_mer : Meromorphic S := fun s ↦ (hS_an s).meromorphicAt
  have hZ_split : Z = Hφ * HC * S := funext (selbergZeta_def h Q ell t)
  let z : ℂ := ((1 - A : ℝ) : ℂ) - (T : ℂ) * I
  let w : ℂ := (A : ℂ) + (T : ℂ) * I
  have hre : z.re ≤ w.re := by simp [z, w]; linarith
  have him : z.im ≤ w.im := by simp [z, w]; linarith
  have hfr_eq : frontier (Complex.Rectangle z w) = symmRectBoundary A T :=
    frontier_rectangle_symmRect (by linarith) hT.le
  have hmem_R (u : ℂ) := mem_symmRect_iff (by linarith : (1 / 2 : ℝ) ≤ A) hT.le u
  have hZ_ord_zero : meromorphicOrderAt Z 0 = (-1 : ℤ) := by
    have h3 : meromorphicOrderAt S 0 = (1 : ℤ) :=
      meromorphicOrderAt_spectralProduct_eq_one ht0 ht_mono ht_tendsto hsum_t4 (Or.inl rfl)
    rw [hZ_split, meromorphicOrderAt_mul
      ((meromorphic_scatteringHalfFactor hh_pos 0).mul
        (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell 0))
      (hS_mer 0),
      meromorphicOrderAt_mul (meromorphic_scatteringHalfFactor hh_pos 0)
        (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell 0),
      meromorphicOrderAt_scatteringHalfFactor_zero hh_pos,
      PaperLib.AutomorphicForm.meromorphicOrderAt_selbergGammaFactor_zero (g := 0) (h := 1) hell2,
      h3]
    rfl
  have hZ_ord_half : meromorphicOrderAt Z (1 / 2) = (-1 : ℤ) := by
    have h2 := PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor
      (g := 0) (h := 1) hell2 (s := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
    have h2_ord : meromorphicOrderAt HC (1 / 2) = 0 := by
      rw [h2.1.meromorphicOrderAt_eq, h2.1.analyticOrderAt_eq_zero.mpr h2.2]; rfl
    have h3_ord : meromorphicOrderAt S (1 / 2) = 0 := by
      have hnot : ¬ ((1 / 2 : ℂ) = 0 ∨ (1 / 2 : ℂ) = 1 ∨ ∃ k : ℕ,
          (1 / 2 : ℂ) = 1 / 2 + (t (k + 1) : ℂ) * I ∨
          (1 / 2 : ℂ) = 1 / 2 - (t (k + 1) : ℂ) * I) := by
        rintro (h | h | ⟨k, h | h⟩)
        · norm_num at h
        · norm_num at h
        · have hpos : 0 < t (k + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos k)
          have := congr_arg Complex.im h; simp at this; linarith
        · have hpos : 0 < t (k + 1) := by rw [← ht0]; exact ht_mono (Nat.succ_pos k)
          have := congr_arg Complex.im h; simp at this; linarith
      exact meromorphicOrderAt_spectralProduct_eq_zero ht0 ht_mono ht_tendsto hsum_t4 hnot
    rw [hZ_split, meromorphicOrderAt_mul
      ((meromorphic_scatteringHalfFactor hh_pos (1 / 2)).mul
        (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell (1 / 2)))
      (hS_mer (1 / 2)),
      meromorphicOrderAt_mul (meromorphic_scatteringHalfFactor hh_pos (1 / 2))
        (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell (1 / 2)),
      meromorphicOrderAt_scatteringHalfFactor_half hh_pos, h2_ord, h3_ord, add_zero, add_zero]
  have hZ_clean : ∀ x ∈ Complex.Rectangle z w, x ∉ (∅ : Finset ℂ) →
      meromorphicOrderAt Z x = 0 → AnalyticAt ℂ Z x ∧ Z x ≠ 0 := by
    intro x hx _ hord
    have hx0 : x ≠ 0 := by rintro rfl; rw [hZ_ord_zero] at hord; exact absurd hord (by decide)
    have hxh : x ≠ 1 / 2 := by rintro rfl; rw [hZ_ord_half] at hord; exact absurd hord (by decide)
    have hx_re := ((hmem_R x).mp hx).1.1
    have han : AnalyticAt ℂ Z x := by
      rw [hZ_split]
      exact ((analyticAt_scatteringHalfFactor hh_pos hx0 hxh).mul
        (PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor
          (g := 0) (h := 1) hell2 (s := x) (by linarith) hx0).1).mul
        (hS_an x)
    refine ⟨han, fun h0 ↦ ?_⟩
    have hpos : 0 < analyticOrderAt Z x := (han.analyticOrderAt_ne_zero.mpr h0).bot_lt
    rw [han.meromorphicOrderAt_eq] at hord
    cases ho : analyticOrderAt Z x with
    | top => rw [ho] at hord; simp at hord
    | coe n =>
      rw [ho] at hord
      simp only [ENat.map_natCast, WithTop.coe_eq_zero, Nat.cast_eq_zero] at hord
      subst hord; rw [ho] at hpos; exact lt_irrefl 0 hpos
  have hcont_ldZ : ContinuousOn (logDeriv Z) (symmRectBoundary A T) :=
    continuousOn_logDeriv_of_regular hZreg
  have hap := argumentPrinciple_rectBoundary_of_meromorphic (f := Z) hre him hZ_mer hZ_ne_top
    (by rw [hfr_eq]; exact hZreg) ∅ (by simp) hZ_clean
  rw [integral_rectBoundary_symmRect (by linarith) hT.le hcont_ldZ,
    selbergZeta_contour_relation hh_pos hell2 hS_an hA1 hA32 hT hZreg hφreg
      hcont_ldZ] at hap
  let gZ : ℂ → ℂ := Set.indicator (Complex.Rectangle z w)
    (fun u ↦ ((meromorphicOrderAt Z u).untop₀ : ℂ))
  let gHφ : ℂ → ℂ := Set.indicator (Complex.Rectangle z w)
    (fun u ↦ ((meromorphicOrderAt Hφ u).untop₀ : ℂ))
  let gHC : ℂ → ℂ := Set.indicator (Complex.Rectangle z w)
    (fun u ↦ ((meromorphicOrderAt HC u).untop₀ : ℂ))
  let gS : ℂ → ℂ := Set.indicator (Complex.Rectangle z w)
    (fun u ↦ ((meromorphicOrderAt S u).untop₀ : ℂ))
  have hsplit_g : gZ = fun u ↦ gHφ u + gHC u + gS u := by
    ext u
    by_cases hu : u ∈ Complex.Rectangle z w
    · simp only [gZ, gHφ, gHC, gS, Set.indicator_of_mem hu, hZ_split]
      rw [meromorphicOrderAt_mul
        ((meromorphic_scatteringHalfFactor hh_pos u).mul
          (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell u))
        (hS_mer u),
        meromorphicOrderAt_mul (meromorphic_scatteringHalfFactor hh_pos u)
          (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell u)]
      cases h1 : meromorphicOrderAt Hφ u with
      | top => exact absurd h1 (meromorphicOrderAt_scatteringHalfFactor_ne_top hh_pos u)
      | coe a =>
        cases h2 : meromorphicOrderAt HC u with
        | top =>
          exact absurd h2
            (PaperLib.AutomorphicForm.meromorphicOrderAt_selbergGammaFactor_ne_top
              (g := 0) (h := 1) hell2 u)
        | coe b =>
          cases h3 : meromorphicOrderAt S u with
          | top => exact absurd h3 (hS_ne_top u)
          | coe c =>
            change ((((a + b + c : ℤ) : WithTop ℤ).untop₀ : ℤ) : ℂ) =
              (((a : WithTop ℤ).untop₀ : ℤ) : ℂ) + (((b : WithTop ℤ).untop₀ : ℤ) : ℂ) +
                (((c : WithTop ℤ).untop₀ : ℤ) : ℂ)
            simp
    · simp [gZ, gHφ, gHC, gS, Set.indicator_of_notMem hu]
  have hsupp_Hφ : (Function.support gHφ).Finite :=
    finite_support_indicator_untop₀ (meromorphic_scatteringHalfFactor hh_pos)
  have hsupp_HC : (Function.support gHC).Finite :=
    finite_support_indicator_untop₀
      (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell)
  have hsupp_S : (Function.support gS).Finite := finite_support_indicator_untop₀ hS_mer
  have hsum_HC : (∑ᶠ u : ℂ, gHC u) = -1 := by
    rw [finsum_eq_single gHC 0]
    · have h0R : (0 : ℂ) ∈ Complex.Rectangle z w :=
        (hmem_R 0).mpr ⟨⟨by simp; linarith, by simp; linarith⟩,
          ⟨by simp; linarith, by simp; linarith⟩⟩
      rw [show gHC 0 = ((meromorphicOrderAt HC 0).untop₀ : ℂ) from Set.indicator_of_mem h0R _,
        PaperLib.AutomorphicForm.meromorphicOrderAt_selbergGammaFactor_zero
          (g := 0) (h := 1) hell2]
      norm_num
    · intro u hu0
      by_cases huR : u ∈ Complex.Rectangle z w
      · rw [show gHC u = ((meromorphicOrderAt HC u).untop₀ : ℂ) from Set.indicator_of_mem huR _]
        have hreg := PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor
          (g := 0) (h := 1) hell2 (by linarith [((hmem_R u).mp huR).1.1]) hu0
        have hord0 : meromorphicOrderAt HC u = 0 := by
          rw [hreg.1.meromorphicOrderAt_eq, hreg.1.analyticOrderAt_eq_zero.mpr hreg.2]; rfl
        rw [hord0]; simp
      · exact Set.indicator_of_notMem huR _
  have hsum_S : (∑ᶠ u : ℂ, gS u) = 2 * (spectralCount lam T : ℂ) + 2 :=
    finsum_indicator_spectralProduct ht0 ht_mono ht_tendsto hlam_eq hlam_seq hsum_t4 hA1 hT
  have hsum_Hφ : (∑ᶠ u : ℂ, gHφ u) = 2 * (scatteringZeroCountInStrip φ A T : ℂ) - 2 :=
    finsum_indicator_scatteringHalfFactor hh_pos hA1 hA32 hT hφreg
  have hsum_Z : (∑ᶠ s : ℂ, Set.indicator (Complex.Rectangle z w)
      (fun u ↦ ((meromorphicOrderAt Z u).untop₀ : ℂ)) s) =
      2 * (spectralCount lam T : ℂ) + 2 * (scatteringZeroCountInStrip φ A T : ℂ) - 1 := by
    change (∑ᶠ s : ℂ, gZ s) = _
    rw [hsplit_g, finsum_add_distrib (hsupp_Hφ.union hsupp_HC |>.subset fun u hu ↦ by
        by_contra hnot
        simp only [mem_union, Function.mem_support, not_or, not_not] at hnot
        simp only [Function.mem_support, ne_eq] at hu
        exact hu (by simp [hnot.1, hnot.2])) hsupp_S,
      finsum_add_distrib hsupp_Hφ hsupp_HC, hsum_Hφ, hsum_HC, hsum_S]
    ring
  rw [hsum_Z] at hap
  have hφap := scatteringDet_argumentPrinciple (Q := Q) hh_pos A T hA1 hA32 hT hφreg
  rw [realScatteringDivisor_scatteringDet hh_pos A] at hφap
  have hCap := PaperLib.AutomorphicForm.polygonalContourIntegral_selbergCFunction
    (g := 0) hell2 hA1 hA32 hT
  simp only [Nat.cast_zero, sub_zero] at hCap
  have hF := scatteringMainTerm_eq_symm_integral (Q := Q) hh_pos ell T
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpiC) Complex.I_ne_zero
  have h4piI : 4 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpiC) Complex.I_ne_zero
  have hdiv := congr_arg (fun x : ℂ ↦ (1 / (4 * (Real.pi : ℂ) * I)) * x) hap
  have hdiv_simp :
      (1 / (2 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv Z) A T +
        (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T -
        (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (selbergCFunction 0 ell) A T =
      (spectralCount lam T : ℂ) + (scatteringZeroCountInStrip φ A T : ℂ) - 1 / 2 := by
    have hhalf : (1 / (4 * (Real.pi : ℂ) * I)) * 2 = 1 / (2 * (Real.pi : ℂ) * I) := by
      rw [eq_div_iff h2piI, mul_assoc,
        show (2 : ℂ) * (2 * (Real.pi : ℂ) * I) = 4 * (Real.pi : ℂ) * I by ring,
        one_div_mul_cancel h4piI]
    have hc : (1 / (4 * (Real.pi : ℂ) * I)) * (2 * (Real.pi : ℂ) * I) = 1 / 2 := by
      rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_assoc,
        show 2 * (Real.pi : ℂ) * I * 2 = 4 * (Real.pi : ℂ) * I by ring,
        one_div_mul_cancel h4piI]
    have h1 : (1 / (4 * (Real.pi : ℂ) * I)) *
        (2 * polygonalContourIntegral (logDeriv Z) A T +
          polygonalContourIntegral (logDeriv φ) A T -
          polygonalContourIntegral (selbergCFunction 0 ell) A T) =
        (1 / (2 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv Z) A T +
          (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T -
          (1 / (4 * (Real.pi : ℂ) * I)) *
            polygonalContourIntegral (selbergCFunction 0 ell) A T := by
      linear_combination (polygonalContourIntegral (logDeriv Z) A T) * hhalf
    have h2 : (1 / (4 * (Real.pi : ℂ) * I)) *
        (2 * (Real.pi : ℂ) * I * (2 * (spectralCount lam T : ℂ) +
          2 * (scatteringZeroCountInStrip φ A T : ℂ) - 1)) =
        (spectralCount lam T : ℂ) + (scatteringZeroCountInStrip φ A T : ℂ) - 1 / 2 := by
      linear_combination (2 * (spectralCount lam T : ℂ) +
        2 * (scatteringZeroCountInStrip φ A T : ℂ) - 1) * hc
    rw [← h1, hdiv, h2]
  rw [hφap, hCap] at hdiv_simp
  simp only [Int.cast_zero, zero_div, add_zero, ofReal_sub, ofReal_natCast, hF] at hdiv_simp ⊢
  linear_combination -hdiv_simp

/-! ### Master proof theorem -/

/-- Complete witness under standard Lean axioms theorem for cofinite one-cusp congruence groups
between $\Gamma_0(N)$
and its normalizer, supplying all clauses of
`AutomorphicForm.selberg_iwaniec_hejhal_congruence_oneCusp`. -/
theorem selberg_iwaniec_hejhal_congruence_oneCusp_core
    (N : ℕ) (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ))
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ) :
    ∃ (g : ℕ) (ell : List ℕ) (lam : ℕ → ℝ) (φ Z : ℂ → ℂ) (R₁ : ℝ → ℝ),
      IsOneCuspSignature g ell ∧
        oneCuspGaussBonnetVolume g ell =
          (Real.pi / 3) * (((Γ ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
            (((Γ ⊓ 𝒮ℒ).subgroupOf Γ).index : ℝ) ∧
        IsLaplaceEigenvalueSeq lam ∧
        IsEisensteinScatteringDet φ ∧
        (∀ s : ℂ, 1 < s.re →
          Summable (fun c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0} ↦
            ‖bottomRowDirichletTerm Γ s c‖) ∧
          φ s = (Real.sqrt Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
            bottomRowDirichletSeries Γ s) ∧
        (∀ z : ℂ, meromorphicOrderAt φ z = 0 → meromorphicOrderAt φ (1 - z) = 0 →
          φ z * φ (1 - z) = 1) ∧
        (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn φ (halfRectBoundary A T) →
          (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T =
            (scatteringZeroCountInStrip φ A T : ℂ) - 1 / 2 + (realScatteringDivisor φ A : ℂ) / 2 +
              (1 / (4 * (Real.pi : ℂ))) *
                ∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) ∧
        (Meromorphic Z ∧ (∀ s : ℂ, meromorphicOrderAt Z s ≠ ⊤) ∧
          (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ Z s ∧ Z s ≠ 0)) ∧
        meromorphicOrderAt Z 1 = (1 : ℤ) ∧
        (∀ s : ℂ, -1 / 2 < s.re → s.re < 0 → AnalyticAt ℂ Z s ∧ (φ (1 - s) ≠ 0 → Z s ≠ 0)) ∧
        (∀ T : ℝ, 0 < T → ContinuousWithinAt R₁ (Ioi T) T) ∧
        (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn Z (symmRectBoundary A T) →
          (R₁ T : ℂ) = (1 / (2 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv Z) A T) ∧
        (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn Z (symmRectBoundary A T) →
          IsRegularNonvanishingOn φ (halfRectBoundary A T) →
          (spectralCount lam T : ℂ) + (scatteringZeroCountInStrip φ A T : ℂ) =
            1 + ((1 - (φ (1 / 2)).re : ℝ) : ℂ) / 4 - (g : ℂ) - (smallEigenvalueCount lam : ℂ) -
              (quarterMultiplicity lam : ℂ) - (realScatteringDivisor φ A : ℂ) / 2 + (R₁ T : ℂ) +
              (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T -
              (1 / (4 * (Real.pi : ℂ) * I)) *
                polygonalContourIntegral (selbergCFunction g ell) A T) ∧
        (∀ T : ℝ, IntervalIntegrable R₁ volume 0 T) ∧
        R₁ =O[atTop] (fun T : ℝ ↦ T / Real.log T) ∧
        (fun T : ℝ ↦ ∫ t : ℝ in (0 : ℝ)..T, R₁ t) =O[atTop] (fun T : ℝ ↦ T / (Real.log T) ^ 2) ∧
        (∀ k : ℕ, 1 / 4 < lam k →
          Z ((1 / 2 : ℂ) + (Real.sqrt (lam k - 1 / 4) : ℂ) * Complex.I) = 0) ∧
        (∀ k : ℕ, 0 ≤ lam k → lam k ≤ 1 / 4 →
          Z ((1 / 2 : ℂ) + (Real.sqrt (1 / 4 - lam k) : ℂ)) = 0) ∧
        (N ≤ 18 → 1 / 4 < lam 1) := by
  obtain ⟨h, Q, ell, hh_pos, hh_dvd, hQ_pos, hQ_sq, hN, hell_234, hsig, _, hvol, _⟩ :=
    congruence_oneCusp_structure hΓ hcong
  have hell2 : ∀ m ∈ ell, 2 ≤ m := fun m hm ↦ by
    rcases hell_234 m hm with rfl | rfl | rfl <;> omega
  obtain ⟨t, lam, ht0, ht_mono, ht_tendsto, hlam_eq, hlam_seq, hlam1_gt, hsmall, hquart,
    hsum_t4, hR₁_rcont, hR₁_int, hO1, hO2⟩ :=
    exists_spectral_sequence_for_mainTerm (Q := Q) hh_pos hsig
  let φ : ℂ → ℂ := scatteringDet h Q
  let Hφ : ℂ → ℂ := scatteringHalfFactor h Q
  let HC : ℂ → ℂ := PaperLib.AutomorphicForm.selbergGammaFactor 0 1 ell
  let S : ℂ → ℂ := spectralProduct t
  let Z : ℂ → ℂ := selbergZeta h Q ell t
  let R₁ : ℝ → ℝ := fun T ↦ (spectralCount lam T : ℝ) - scatteringMainTerm h Q ell T
  have hS_diff : Differentiable ℂ S := differentiable_spectralProduct ht_tendsto hsum_t4
  have hS_an : ∀ s : ℂ, AnalyticAt ℂ S s := fun s ↦
    (analyticOnNhd_univ_iff_differentiable.mpr hS_diff) s trivial
  have hS_mer : Meromorphic S := fun s ↦ (hS_an s).meromorphicAt
  have hS_ne_top : ∀ s : ℂ, meromorphicOrderAt S s ≠ ⊤ := by
    intro s
    by_cases h : s = 0 ∨ s = 1 ∨ ∃ k : ℕ,
        s = 1 / 2 + (t (k + 1) : ℂ) * I ∨ s = 1 / 2 - (t (k + 1) : ℂ) * I
    · rw [meromorphicOrderAt_spectralProduct_eq_one ht0 ht_mono ht_tendsto hsum_t4 h]
      exact WithTop.coe_ne_top
    · rw [meromorphicOrderAt_spectralProduct_eq_zero ht0 ht_mono ht_tendsto hsum_t4 h]
      exact WithTop.coe_ne_top
  have hZ_split : Z = Hφ * HC * S := funext (selbergZeta_def h Q ell t)
  have hZ_mer : Meromorphic Z := fun s ↦
    ((meromorphic_scatteringHalfFactor hh_pos s).mul
      (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell s)).mul (hS_mer s)
  have hZ_ne_top : ∀ s : ℂ, meromorphicOrderAt Z s ≠ ⊤ := by
    intro s
    rw [hZ_split, meromorphicOrderAt_mul
      ((meromorphic_scatteringHalfFactor hh_pos s).mul
        (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell s))
      (hS_mer s),
      meromorphicOrderAt_mul (meromorphic_scatteringHalfFactor hh_pos s)
        (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell s)]
    exact WithTop.add_ne_top.mpr ⟨WithTop.add_ne_top.mpr
      ⟨meromorphicOrderAt_scatteringHalfFactor_ne_top hh_pos s,
       PaperLib.AutomorphicForm.meromorphicOrderAt_selbergGammaFactor_ne_top
         (g := 0) (h := 1) hell2 s⟩, hS_ne_top s⟩
  have hZ_one_lt : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ Z s ∧ Z s ≠ 0 := by
    intro s hs
    have h1_an : AnalyticAt ℂ Hφ s := analyticAt_scatteringHalfFactor hh_pos
      (fun h0 ↦ by rw [h0, zero_re] at hs; linarith)
      (fun h2 ↦ by rw [h2, div_ofNat_re, one_re] at hs; linarith)
    have h1_ne : Hφ s ≠ 0 := scatteringHalfFactor_ne_zero_of_half_le_re hh_pos (by linarith)
      (fun h2 ↦ by rw [h2, div_ofNat_re, one_re] at hs; linarith)
    have h2 := PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor
      (g := 0) (h := 1) hell2 (s := s) (by linarith)
      (fun h0 ↦ by rw [h0, zero_re] at hs; linarith)
    have h3_ne : S s ≠ 0 := by
      intro h0
      rcases (spectralProduct_eq_zero_iff ht0 ht_mono ht_tendsto hsum_t4 s).mp h0 with
        rfl | rfl | ⟨k, rfl | rfl⟩ <;> simp at hs <;> linarith
    rw [hZ_split]
    exact ⟨(h1_an.mul h2.1).mul (hS_an s), mul_ne_zero (mul_ne_zero h1_ne h2.2) h3_ne⟩
  have hZ_ord_one : meromorphicOrderAt Z 1 = (1 : ℤ) := by
    have h1_an : AnalyticAt ℂ Hφ 1 :=
      analyticAt_scatteringHalfFactor hh_pos one_ne_zero (by norm_num)
    have h1_ne : Hφ 1 ≠ 0 :=
      scatteringHalfFactor_ne_zero_of_half_le_re hh_pos (by norm_num) (by norm_num)
    have h1_ord : meromorphicOrderAt Hφ 1 = 0 := by
      rw [h1_an.meromorphicOrderAt_eq, h1_an.analyticOrderAt_eq_zero.mpr h1_ne]; rfl
    have h2 := PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor
      (g := 0) (h := 1) hell2 (s := (1 : ℂ)) (by norm_num) one_ne_zero
    have h2_ord : meromorphicOrderAt HC 1 = 0 := by
      rw [h2.1.meromorphicOrderAt_eq, h2.1.analyticOrderAt_eq_zero.mpr h2.2]; rfl
    have h3_ord : meromorphicOrderAt S 1 = (1 : ℤ) :=
      meromorphicOrderAt_spectralProduct_eq_one ht0 ht_mono ht_tendsto hsum_t4 (Or.inr (Or.inl rfl))
    rw [hZ_split, meromorphicOrderAt_mul
      ((meromorphic_scatteringHalfFactor hh_pos 1).mul
        (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell 1))
      (hS_mer 1),
      meromorphicOrderAt_mul (meromorphic_scatteringHalfFactor hh_pos 1)
        (PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor 0 1 ell 1),
      h1_ord, h2_ord, h3_ord, zero_add, zero_add]
  have hZ_neg_strip : ∀ s : ℂ, -1 / 2 < s.re → s.re < 0 →
      AnalyticAt ℂ Z s ∧ (φ (1 - s) ≠ 0 → Z s ≠ 0) := by
    intro s hs1 hs2
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hs2; linarith
    have hs_half : s ≠ 1 / 2 := fun h2 ↦ by rw [h2, div_ofNat_re, one_re] at hs2; linarith
    have h1_an : AnalyticAt ℂ Hφ s := analyticAt_scatteringHalfFactor hh_pos hs0 hs_half
    have h1_ne : Hφ s ≠ 0 := scatteringHalfFactor_ne_zero_of_re_lt_zero hh_pos hs2
    have h2 := PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor
      (g := 0) (h := 1) hell2 hs1 hs0
    have h3_ne : S s ≠ 0 := by
      intro h0
      rcases (spectralProduct_eq_zero_iff ht0 ht_mono ht_tendsto hsum_t4 s).mp h0 with
        rfl | rfl | ⟨k, rfl | rfl⟩ <;> simp at hs2 <;> linarith
    rw [hZ_split]
    exact ⟨(h1_an.mul h2.1).mul (hS_an s), fun _ ↦ mul_ne_zero (mul_ne_zero h1_ne h2.2) h3_ne⟩
  refine ⟨0, ell, lam, φ, Z, R₁, hsig, hvol, hlam_seq,
    isEisensteinScatteringDet_scatteringDet hh_pos,
    fun s hs ↦ scatteringDet_eq_dirichletSeries hΓ hcong hh_pos hh_dvd hQ_pos hQ_sq hN hs,
    fun z hz1 hz2 ↦ scatteringDet_functional_eq hh_pos hz1 hz2,
    fun A T hA1 hA32 hT hreg ↦ scatteringDet_argumentPrinciple hh_pos A T hA1 hA32 hT hreg,
    ⟨hZ_mer, hZ_ne_top, hZ_one_lt⟩,
    hZ_ord_one, hZ_neg_strip, hR₁_rcont,
    fun A T hA1 hA32 hT hZreg ↦ remainder_eq_contourIntegral hh_pos hell2 ht0 ht_mono
      ht_tendsto hlam_eq hlam_seq hsum_t4 hS_an hZ_mer hZ_ne_top hS_ne_top hA1 hA32 hT hZreg,
    ?_, hR₁_int, hO1, hO2, ?_, ?_, fun _ ↦ hlam1_gt⟩
  · intro A T hA1 hA32 hT _ hφreg
    have hφap := scatteringDet_argumentPrinciple (Q := Q) hh_pos A T hA1 hA32 hT hφreg
    have hCap := PaperLib.AutomorphicForm.polygonalContourIntegral_selbergCFunction
      (g := 0) hell2 hA1 hA32 hT
    simp only [Nat.cast_zero, sub_zero] at hCap
    have hF := scatteringMainTerm_eq_symm_integral (Q := Q) hh_pos ell T
    have hreal : realScatteringDivisor φ A = 0 := realScatteringDivisor_scatteringDet hh_pos A
    have hhalf : (φ (1 / 2)).re = -1 := by
      rw [show φ (1 / 2) = -1 from scatteringDet_one_half h Q]; simp
    rw [hφap, hCap, hreal, hhalf, hsmall, hquart]
    simp only [R₁, ofReal_sub, ofReal_natCast, hF]
    push_cast; ring
  · intro k hk
    have hk0 : k ≠ 0 := by rintro rfl; rw [hlam_eq 0] at hk; norm_num at hk
    have hlamk : lam k = 1 / 4 + (t k) ^ 2 := by simp [hlam_eq k, hk0]
    have htk_pos : 0 < t k := by rw [← ht0]; exact ht_mono (Nat.pos_of_ne_zero hk0)
    have hsqrt : Real.sqrt (lam k - 1 / 4) = t k := by
      rw [hlamk, add_sub_cancel_left, Real.sqrt_sq htk_pos.le]
    rw [hsqrt]
    dsimp only [Z]
    rw [selbergZeta_def]
    have hS0 : spectralProduct t ((1 / 2 : ℂ) + (t k : ℂ) * I) = 0 := by
      rw [spectralProduct_eq_zero_iff ht0 ht_mono ht_tendsto hsum_t4]
      right; right; exact ⟨k - 1, Or.inl (by rw [show k - 1 + 1 = k by omega])⟩
    rw [hS0, mul_zero]
  · intro k hk0 hk1
    have hk_eq : k = 0 := by
      by_contra hne
      have hlamk : lam k = 1 / 4 + (t k) ^ 2 := by simp [hlam_eq k, hne]
      have htk_pos : 0 < t k := by rw [← ht0]; exact ht_mono (Nat.pos_of_ne_zero hne)
      nlinarith
    subst hk_eq
    have hlam0 : lam 0 = 0 := by simp [hlam_eq]
    rw [hlam0]
    have h1 : (1 / 2 : ℂ) + (Real.sqrt (1 / 4 - (0 : ℝ)) : ℂ) = 1 := by
      have hsq : Real.sqrt (1 / 4 - (0 : ℝ)) = 1 / 2 := by
        rw [sub_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
    rw [h1]
    dsimp only [Z]
    rw [selbergZeta_def, spectralProduct_one, mul_zero]

end AutomorphicForm
