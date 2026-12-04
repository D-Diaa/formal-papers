/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.Compact

/-!
# Minimal-Regularity $C^1$ and Monotone-Weight Van der Corput Oscillatory Integral Bounds

This module establishes minimal-regularity first- and second-derivative Van der Corput oscillatory
integral estimates (Ivić, *The Riemann Zeta-Function*, Lemmas 2.1 and 2.2) without assuming
second-derivative integrability of the phase or differentiability of the monotone weight:

- **First-derivative $C^1$ Van der Corput lemma**
  (`MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp`,
  `MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv`): for $g \in C^1([a, b])$ with
  monotone or antitone nonvanishing derivative $g'$, uniform-partition step approximation, the
  fundamental theorem of calculus, and Abel summation by parts yield
  $\|\int_a^b e^{i g(t)}\,dt\| \le 2 \max(|g'(a)|^{-1}, |g'(b)|^{-1}) \le 2/|g'(a)| + 2/|g'(b)|$
  with no $g''$ hypothesis.
- **Pure-phase second-derivative Van der Corput lemma**
  (`MeasureTheory.norm_integral_exp_I_le_of_deriv2_ge`): for $F$ twice differentiable on $[a, b]$
  with $F'' \ge \mu > 0$ or $F'' \le -\mu < 0$ (with no continuity or integrability assumption on
  $F''$), a three-interval split yields $\|\int_a^b e^{i F(x)}\,dx\| \le 4\sqrt{2}/\sqrt{\mu}$.
- **Monotone-weight amplitude lifting**
  (`MeasureTheory.norm_integral_mul_exp_I_le_of_bound_monotoneOn`): any uniform bound $B$ on the
  left and right pure-phase partial integrals lifts to
  $\|\int_a^b G(x) e^{i F(x)}\,dx\| \le B M$ for any nonnegative monotone or antitone weight
  $0 \le G \le M$ via step-function Abel summation, countability of discontinuity points of
  monotone functions, and dominated convergence.
- **Second-derivative monotone-weight and $C^1$-weight Van der Corput lemmas**
  (`MeasureTheory.norm_integral_mul_exp_I_le_of_deriv2_ge_sharp`,
  `MeasureTheory.norm_integral_mul_exp_I_le_of_deriv2_ge`,
  `MeasureTheory.norm_integral_mul_exp_I_le_of_deriv2_ge_c1`) with sharp constant
  $4\sqrt{2} M / \sqrt{\mu}$ and simplified bound $8 M / \sqrt{\mu}$.
- **Nontrivial witnesses** (`MeasureTheory.norm_integral_inv_one_add_mul_exp_I_sq_le`,
  `MeasureTheory.norm_integral_exp_I_const_eq`): quadratic phase $F(x) = x^2$ with decreasing
  weight $G(x) = (1 + x)^{-1}$ on $[0, 1]$, and constant-phase linear growth witnessing sharpness.

## Main declarations

- `MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp`,
  `MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv`: first-derivative $C^1$ Van der
  Corput bounds without $g''$.
- `MeasureTheory.norm_integral_exp_I_le_of_deriv2_ge`: pure-phase second-derivative Van der Corput
  bound $4\sqrt{2} / \sqrt{\mu}$ without $F''$ integrability.
- `MeasureTheory.norm_integral_mul_exp_I_le_of_bound_monotoneOn`: monotone-weight amplitude
  lifting $\|\int_a^b G(x) e^{i F(x)}\,dx\| \le B M$ without differentiability of $G$.
- `MeasureTheory.norm_integral_mul_exp_I_le_of_deriv2_ge_sharp`,
  `MeasureTheory.norm_integral_mul_exp_I_le_of_deriv2_ge`,
  `MeasureTheory.norm_integral_mul_exp_I_le_of_deriv2_ge_c1`: second-derivative Van der Corput
  estimates for monotone real weights and $C^1$ complex amplitudes.
- `MeasureTheory.norm_integral_inv_one_add_mul_exp_I_sq_le`,
  `MeasureTheory.norm_integral_exp_I_const_eq`: intended-domain positive and sharpness witnesses.
-/

@[expose] public section

open scoped Topology

namespace MeasureTheory

/-! ### Uniform grids and Abel summation by parts -/

private noncomputable def gridPt (a b : ℝ) (n j : ℕ) : ℝ :=
  a + (j : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a)

private lemma gridPt_zero (a b : ℝ) (n : ℕ) : gridPt a b n 0 = a := by
  simp [gridPt]

private lemma gridPt_succ_self (a b : ℝ) (n : ℕ) : gridPt a b n (n + 1) = b := by
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  dsimp only [gridPt]
  rw [div_self hne, one_mul, add_sub_cancel]

private lemma gridPt_sub_succ (a b : ℝ) (n j : ℕ) :
    gridPt a b n (j + 1) - gridPt a b n j = (b - a) / ((n + 1 : ℕ) : ℝ) := by
  simp only [gridPt, Nat.cast_add, Nat.cast_one]
  ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) : Monotone (gridPt a b n) := by
  intro j k hjk
  dsimp only [gridPt]
  gcongr

private lemma gridPt_mem_Icc {a b : ℝ} (hab : a ≤ b) {n j : ℕ} (hj : j ≤ n + 1) :
    gridPt a b n j ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · calc a = gridPt a b n 0 := (gridPt_zero a b n).symm
      _ ≤ gridPt a b n j := gridPt_mono hab n (Nat.zero_le j)
  · calc gridPt a b n j ≤ gridPt a b n (n + 1) := gridPt_mono hab n hj
      _ = b := gridPt_succ_self a b n

private lemma sum_abel_by_parts (c : ℕ → ℝ) (s : ℕ → ℂ) :
    ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (c j : ℂ) * (s (j + 1) - s j) =
      (c n : ℂ) * s (n + 1) - (c 0 : ℂ) * s 0 -
        ∑ j ∈ Finset.range n, ((c (j + 1) - c j : ℝ) : ℂ) * s (j + 1)
  | 0 => by simp [mul_sub]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_abel_by_parts c s n, Finset.sum_range_succ]
    push_cast
    ring

private lemma le_of_step_le {c : ℕ → ℝ} {n : ℕ}
    (hinc : ∀ j < n, c j ≤ c (j + 1)) : ∀ k ≤ n, c 0 ≤ c k
  | 0, _ => le_rfl
  | k + 1, hk =>
    (le_of_step_le hinc k (Nat.le_of_lt hk)).trans (hinc k hk)

private lemma ge_of_step_le {c : ℕ → ℝ} {n : ℕ}
    (hdec : ∀ j < n, c (j + 1) ≤ c j) : ∀ k ≤ n, c k ≤ c 0
  | 0, _ => le_rfl
  | k + 1, hk =>
    (hdec k hk).trans (ge_of_step_le hdec k (Nat.le_of_lt hk))

private lemma sum_abs_diff_eq_of_mono {c : ℕ → ℝ} {n : ℕ}
    (hmono : (∀ j < n, c j ≤ c (j + 1)) ∨ (∀ j < n, c (j + 1) ≤ c j)) :
    ∑ j ∈ Finset.range n, |c (j + 1) - c j| = |c n - c 0| := by
  rcases hmono with hinc | hdec
  · have hsum : ∑ j ∈ Finset.range n, |c (j + 1) - c j| =
        ∑ j ∈ Finset.range n, (c (j + 1) - c j) :=
      Finset.sum_congr rfl fun j hj ↦
        abs_of_nonneg (sub_nonneg.mpr (hinc j (Finset.mem_range.mp hj)))
    rw [hsum, Finset.sum_range_sub c n]
    exact (abs_of_nonneg (sub_nonneg.mpr (le_of_step_le hinc n le_rfl))).symm
  · have hsum : ∑ j ∈ Finset.range n, |c (j + 1) - c j| =
        ∑ j ∈ Finset.range n, (c j - c (j + 1)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hdec j (Finset.mem_range.mp hj)))]
    rw [hsum, Finset.sum_range_sub' c n]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ge_of_step_le hdec n le_rfl))]

private lemma abs_add_abs_add_abs_sub_of_same_sign {x y : ℝ}
    (hsign : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    |y| + |x| + |y - x| = 2 * max |x| |y| := by
  rcases hsign with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy), max_eq_right hxy]; ring
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_left hyx]; ring
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    rcases le_total (-x) (-y) with hxy | hyx
    · have hsub : y - x = -((-y) - (-x)) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hxy), max_eq_right hxy]; ring
    · have hsub : y - x = (-x) - (-y) := by ring
      rw [hsub, abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_left hyx]; ring

private lemma norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuousOn_exp_I_mul {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ Complex.exp (Complex.I * (f t : ℂ))) s :=
  Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf))

private lemma const_sign_of_continuousOn_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hne : ∀ x ∈ Set.Icc a b, f x ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 < f x) ∨ (∀ x ∈ Set.Icc a b, f x < 0) := by
  rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with ha | ha
  · right
    intro x hx
    rcases lt_or_gt_of_ne (hne x hx) with hx' | hx'
    · exact hx'
    · exfalso
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx.1
        (hf.mono (Set.Icc_subset_Icc_right hx.2)) (⟨ha.le, hx'.le⟩ : (0 : ℝ) ∈ Set.Icc (f a) (f x))
      exact hne c ⟨hc.1, hc.2.trans hx.2⟩ hc0
  · left
    intro x hx
    rcases lt_or_gt_of_ne (hne x hx) with hx' | hx'
    · exfalso
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1
        (hf.mono (Set.Icc_subset_Icc_right hx.2)) (⟨hx'.le, ha.le⟩ : (0 : ℝ) ∈ Set.Icc (f x) (f a))
      exact hne c ⟨hc.1, hc.2.trans hx.2⟩ hc0
    · exact hx'

/-! ### First-derivative $C^1$ Van der Corput lemma -/

/-- **First-derivative $C^1$ Van der Corput lemma** (sharp endpoint bound): if $a \le b$, $g$ is
differentiable on $[a, b]$ with continuous, nonvanishing derivative $g'$ that is monotone or
antitone on $[a, b]$, then
$\|\int_a^b e^{i g(t)}\,dt\| \le 2 \max(|g'(a)|^{-1}, |g'(b)|^{-1})$.
No second-derivative hypothesis on $g$ is required. -/
theorem norm_integral_exp_I_le_of_monotoneOn_deriv_sharp
    {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg'_mono : MonotoneOn g' (Set.Icc a b) ∨ AntitoneOn g' (Set.Icc a b))
    (hg'_ne : ∀ x ∈ Set.Icc a b, g' x ≠ 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (g t : ℂ))‖ ≤
      2 * max |g' a|⁻¹ |g' b|⁻¹ := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [intervalIntegral.integral_same, norm_zero]
    positivity
  have hsign := const_sign_of_continuousOn_ne_zero hab hg'_cont hg'_ne
  let w : ℝ → ℝ := fun t ↦ (g' t)⁻¹
  have hw_cont : ContinuousOn w (Set.Icc a b) := hg'_cont.inv₀ hg'_ne
  have hw_unif : UniformContinuousOn w (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hw_cont
  have hw_sign : (∀ x ∈ Set.Icc a b, 0 < w x) ∨ (∀ x ∈ Set.Icc a b, w x < 0) :=
    hsign.imp (fun h x hx ↦ inv_pos.mpr (h x hx)) (fun h x hx ↦ inv_lt_zero.mpr (h x hx))
  have hw_mono : MonotoneOn w (Set.Icc a b) ∨ AntitoneOn w (Set.Icc a b) := by
    rcases hg'_mono with hinc | hdec
    · right
      intro x hx y hy hxy
      rcases hsign with hpos | hneg
      · exact inv_anti₀ (hpos x hx) (hinc hx hy hxy)
      · have h1 : -g' y ≤ -g' x := neg_le_neg (hinc hx hy hxy)
        have h2 : (-g' x)⁻¹ ≤ (-g' y)⁻¹ := inv_anti₀ (neg_pos.mpr (hneg y hy)) h1
        simpa only [w, inv_neg, neg_le_neg_iff] using h2
    · left
      intro x hx y hy hxy
      rcases hsign with hpos | hneg
      · exact inv_anti₀ (hpos y hy) (hdec hx hy hxy)
      · have h1 : -g' x ≤ -g' y := neg_le_neg (hdec hx hy hxy)
        have h2 : (-g' y)⁻¹ ≤ (-g' x)⁻¹ := inv_anti₀ (neg_pos.mpr (hneg x hx)) h1
        simpa only [w, inv_neg, neg_le_neg_iff] using h2
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  have hexp_cont : ContinuousOn (fun t ↦ Complex.exp (Complex.I * (g t : ℂ))) (Set.Icc a b) :=
    continuousOn_exp_I_mul hg_cont
  have hprod_cont : ContinuousOn
      (fun t ↦ (g' t : ℂ) * Complex.exp (Complex.I * (g t : ℂ))) (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hg'_cont).mul hexp_cont
  let Φ : ℝ → ℂ := fun t ↦ -Complex.I * Complex.exp (Complex.I * (g t : ℂ))
  have hΦ_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt Φ ((g' t : ℂ) * Complex.exp (Complex.I * (g t : ℂ))) t := by
    intro t ht
    have h1 : HasDerivAt (fun x ↦ Complex.I * (g x : ℂ)) (Complex.I * (g' t : ℂ)) t :=
      (hg t ht).ofReal_comp.const_mul Complex.I
    have h2 : HasDerivAt Φ
        (-Complex.I * (Complex.exp (Complex.I * (g t : ℂ)) * (Complex.I * (g' t : ℂ)))) t :=
      h1.cexp.const_mul (-Complex.I)
    convert h2 using 1
    ring_nf
    simp [Complex.I_sq]
  have hΦ_norm : ∀ t, ‖Φ t‖ = 1 := fun t ↦ by
    simp [Φ]
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.bddAbove_image hg'_cont.norm
  let C : ℝ := max 1 C₀
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  have hg'_bdd : ∀ t ∈ Set.Icc a b, |g' t| ≤ C := fun t ht ↦
    (hC₀ (Set.mem_image_of_mem (fun x ↦ ‖g' x‖) ht)).trans (le_max_right 1 C₀)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hba_pos : 0 < b - a := sub_pos.mpr hab'
  let η : ℝ := ε / (C * (b - a))
  have hη_pos : 0 < η := div_pos hε (mul_pos hC_pos hba_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hw_unif η hη_pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  let t : ℕ → ℝ := gridPt a b n
  have hstep_lt : (b - a) / ((n + 1 : ℕ) : ℝ) < δ := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    rw [div_lt_iff₀ hn1_pos]
    have h1 : b - a < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
    have h2 : (n : ℝ) * δ < ((n + 1 : ℕ) : ℝ) * δ := by
      push_cast; nlinarith
    linarith
  let S : ℂ := ∑ j ∈ Finset.range (n + 1),
    (w (t j) : ℂ) * ∫ x in t j..t (j + 1), (g' x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))
  have hS_eq : S = ∑ j ∈ Finset.range (n + 1), (w (t j) : ℂ) * (Φ (t (j + 1)) - Φ (t j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n + 1 := Finset.mem_range.mp hj
    have hsub : Set.uIcc (t j) (t (j + 1)) ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le (gridPt_mono hab n (Nat.le_succ j))]
      exact Set.Icc_subset_Icc (gridPt_mem_Icc hab (Nat.le_of_lt hj_lt)).1
        (gridPt_mem_Icc hab hj_lt).2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hΦ_deriv x (hsub hx))
      ((hprod_cont.mono hsub).intervalIntegrable)
    rw [hftc]
  have hS_bound : ‖S‖ ≤ 2 * max |g' a|⁻¹ |g' b|⁻¹ := by
    rw [hS_eq, sum_abel_by_parts (fun j ↦ w (t j)) (fun j ↦ Φ (t j)) n]
    have htri : ‖(w (t n) : ℂ) * Φ (t (n + 1)) - (w (t 0) : ℂ) * Φ (t 0) -
        ∑ j ∈ Finset.range n, ((w (t (j + 1)) - w (t j) : ℝ) : ℂ) * Φ (t (j + 1))‖ ≤
        |w (t n)| + |w (t 0)| + ∑ j ∈ Finset.range n, |w (t (j + 1)) - w (t j)| := by
      calc ‖_‖ ≤ ‖(w (t n) : ℂ) * Φ (t (n + 1)) - (w (t 0) : ℂ) * Φ (t 0)‖ +
            ‖∑ j ∈ Finset.range n, ((w (t (j + 1)) - w (t j) : ℝ) : ℂ) * Φ (t (j + 1))‖ :=
          norm_sub_le _ _
        _ ≤ ‖(w (t n) : ℂ) * Φ (t (n + 1))‖ + ‖(w (t 0) : ℂ) * Φ (t 0)‖ +
            ∑ j ∈ Finset.range n, ‖((w (t (j + 1)) - w (t j) : ℝ) : ℂ) * Φ (t (j + 1))‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
        _ = |w (t n)| + |w (t 0)| + ∑ j ∈ Finset.range n, |w (t (j + 1)) - w (t j)| := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hΦ_norm, mul_one]
    have hsum_abs : ∑ j ∈ Finset.range n, |w (t (j + 1)) - w (t j)| = |w (t n) - w (t 0)| := by
      refine sum_abs_diff_eq_of_mono (c := fun j ↦ w (t j)) ?_
      rcases hw_mono with hinc | hdec
      · left; intro j hj
        exact hinc (gridPt_mem_Icc hab (by omega)) (gridPt_mem_Icc hab (by omega))
          (gridPt_mono hab n (Nat.le_succ j))
      · right; intro j hj
        exact hdec (gridPt_mem_Icc hab (by omega)) (gridPt_mem_Icc hab (by omega))
          (gridPt_mono hab n (Nat.le_succ j))
    have ht0 : t 0 = a := gridPt_zero a b n
    have htn_mem : t n ∈ Set.Icc a b := gridPt_mem_Icc hab (Nat.le_succ n)
    have hsign_0n : (0 ≤ w (t 0) ∧ 0 ≤ w (t n)) ∨ (w (t 0) ≤ 0 ∧ w (t n) ≤ 0) :=
      hw_sign.imp (fun h ↦ ⟨(h a ⟨le_rfl, hab⟩).le |> (ht0 ▸ ·), (h (t n) htn_mem).le⟩)
        (fun h ↦ ⟨(h a ⟨le_rfl, hab⟩).le |> (ht0 ▸ ·), (h (t n) htn_mem).le⟩)
    have htn_le : |w (t n)| ≤ max |w a| |w b| := by
      rcases hw_mono with hinc | hdec
      · have h1 := hinc ⟨le_rfl, hab⟩ htn_mem htn_mem.1
        have h2 := hinc htn_mem ⟨hab, le_rfl⟩ htn_mem.2
        rcases hw_sign with hpos | hneg
        · rw [abs_of_pos (hpos _ htn_mem), abs_of_pos (hpos b ⟨hab, le_rfl⟩)]
          exact h2.trans (le_max_right _ _)
        · rw [abs_of_neg (hneg _ htn_mem), abs_of_neg (hneg a ⟨le_rfl, hab⟩)]
          exact (neg_le_neg h1).trans (le_max_left _ _)
      · have h1 := hdec ⟨le_rfl, hab⟩ htn_mem htn_mem.1
        have h2 := hdec htn_mem ⟨hab, le_rfl⟩ htn_mem.2
        rcases hw_sign with hpos | hneg
        · rw [abs_of_pos (hpos _ htn_mem), abs_of_pos (hpos a ⟨le_rfl, hab⟩)]
          exact h1.trans (le_max_left _ _)
        · rw [abs_of_neg (hneg _ htn_mem), abs_of_neg (hneg b ⟨hab, le_rfl⟩)]
          exact (neg_le_neg h2).trans (le_max_right _ _)
    calc ‖_‖ ≤ |w (t n)| + |w (t 0)| + |w (t n) - w (t 0)| := hsum_abs ▸ htri
      _ = 2 * max |w (t 0)| |w (t n)| := abs_add_abs_add_abs_sub_of_same_sign hsign_0n
      _ ≤ 2 * max |w a| |w b| := by
        have hmax_le : max |w (t 0)| |w (t n)| ≤ max |w a| |w b| := by
          rw [ht0]
          exact max_le (le_max_left _ _) htn_le
        exact mul_le_mul_of_nonneg_left hmax_le zero_le_two
      _ = 2 * max |g' a|⁻¹ |g' b|⁻¹ := by simp [w, abs_inv]
  have hI_split : ∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ)) =
      ∑ j ∈ Finset.range (n + 1), ∫ x in t j..t (j + 1), Complex.exp (Complex.I * (g x : ℂ)) := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := n + 1)
      (f := fun x ↦ Complex.exp (Complex.I * (g x : ℂ))) (μ := volume) fun j hj ↦ by
        have hsub : Set.uIcc (t j) (t (j + 1)) ⊆ Set.Icc a b := by
          rw [Set.uIcc_of_le (gridPt_mono hab n (Nat.le_succ j))]
          exact Set.Icc_subset_Icc (gridPt_mem_Icc hab (Nat.le_of_lt hj)).1
            (gridPt_mem_Icc hab hj).2
        exact (hexp_cont.mono hsub).intervalIntegrable
    change ∑ k ∈ Finset.range (n + 1),
        ∫ x in gridPt a b n k..gridPt a b n (k + 1), Complex.exp (Complex.I * (g x : ℂ)) =
      ∫ x in gridPt a b n 0..gridPt a b n (n + 1), Complex.exp (Complex.I * (g x : ℂ)) at hsplit
    rw [gridPt_zero, gridPt_succ_self] at hsplit
    exact hsplit.symm
  have herr_bound : ‖(∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ))) - S‖ ≤ ε := by
    rw [hI_split, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.range (n + 1),
          ((∫ x in t j..t (j + 1), Complex.exp (Complex.I * (g x : ℂ))) -
            (w (t j) : ℂ) * ∫ x in t j..t (j + 1),
              (g' x : ℂ) * Complex.exp (Complex.I * (g x : ℂ)))‖
      _ ≤ ∑ j ∈ Finset.range (n + 1),
          ‖(∫ x in t j..t (j + 1), Complex.exp (Complex.I * (g x : ℂ))) -
            (w (t j) : ℂ) * ∫ x in t j..t (j + 1),
              (g' x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), η * C * ((b - a) / ((n + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < n + 1 := Finset.mem_range.mp hj
        have hle : t j ≤ t (j + 1) := gridPt_mono hab n (Nat.le_succ j)
        have hsub : Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc (gridPt_mem_Icc hab (Nat.le_of_lt hj_lt)).1
            (gridPt_mem_Icc hab hj_lt).2
        have hsub' : Set.uIcc (t j) (t (j + 1)) ⊆ Set.Icc a b := by
          rwa [Set.uIcc_of_le hle]
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hexp_cont.mono hsub').intervalIntegrable
            ((hprod_cont.mono hsub').intervalIntegrable.const_mul _)]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := η * C)
          (f := fun x ↦ Complex.exp (Complex.I * (g x : ℂ)) -
            (w (t j) : ℂ) * ((g' x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))))
          fun x hx ↦ by
            have hx_Icc : x ∈ Set.Icc (t j) (t (j + 1)) := by
              rw [Set.uIoc_of_le hle] at hx
              exact Set.Ioc_subset_Icc_self hx
            have hx_ab : x ∈ Set.Icc a b := hsub hx_Icc
            have htj_ab : t j ∈ Set.Icc a b := hsub ⟨le_rfl, hle⟩
            have hfac : Complex.exp (Complex.I * (g x : ℂ)) -
                (w (t j) : ℂ) * ((g' x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))) =
                ((w x - w (t j) : ℝ) : ℂ) *
                  ((g' x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))) := by
              have hne : (g' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hg'_ne x hx_ab)
              simp only [w, Complex.ofReal_sub, Complex.ofReal_inv]
              field_simp [hne]
            rw [hfac, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              norm_exp_I_mul_ofReal, mul_one]
            have hdist : dist x (t j) < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_Icc.1)]
              exact (sub_le_sub_right hx_Icc.2 _).trans_lt
                (by rwa [gridPt_sub_succ])
            have hw_lt : |w x - w (t j)| < η := by
              simpa [Real.dist_eq] using hδ x hx_ab (t j) htj_ab hdist
            exact mul_le_mul hw_lt.le (hg'_bdd x hx_ab) (abs_nonneg _) hη_pos.le
        rw [abs_of_nonneg (sub_nonneg.mpr hle), gridPt_sub_succ] at hbd
        exact hbd
      _ = ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hCne : C ≠ 0 := hC_pos.ne'
        have hbane : b - a ≠ 0 := hba_pos.ne'
        simp only [η]
        field_simp [hn1, hCne, hbane]
  calc ‖∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ))‖
      = ‖S + ((∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ))) - S)‖ := by ring_nf
    _ ≤ ‖S‖ + ‖(∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ))) - S‖ := norm_add_le _ _
    _ ≤ 2 * max |g' a|⁻¹ |g' b|⁻¹ + ε := add_le_add hS_bound herr_bound

/-- **First-derivative $C^1$ Van der Corput lemma** (symmetric endpoint sum bound): if $a \le b$,
$g$ is differentiable on $[a, b]$ with continuous, nonvanishing derivative $g'$ that is monotone or
antitone on $[a, b]$, then
$\|\int_a^b e^{i g(t)}\,dt\| \le 2/|g'(a)| + 2/|g'(b)|$. -/
theorem norm_integral_exp_I_le_of_monotoneOn_deriv
    {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg'_mono : MonotoneOn g' (Set.Icc a b) ∨ AntitoneOn g' (Set.Icc a b))
    (hg'_ne : ∀ x ∈ Set.Icc a b, g' x ≠ 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (g t : ℂ))‖ ≤
      2 / |g' a| + 2 / |g' b| := by
  refine (norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hab hg hg'_cont hg'_mono hg'_ne).trans ?_
  have h1 : 0 ≤ |g' a|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have h2 : 0 ≤ |g' b|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hmax : max |g' a|⁻¹ |g' b|⁻¹ ≤ |g' a|⁻¹ + |g' b|⁻¹ := max_le (by linarith) (by linarith)
  simp only [div_eq_mul_inv]
  linarith

/-! ### Pure-phase second-derivative Van der Corput lemma -/

private lemma sub_ge_mul_sub_of_deriv_ge {f f' : ℝ → ℝ} {a b μ : ℝ}
    (h : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hge : ∀ x ∈ Set.Icc a b, μ ≤ f' x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    μ * (y - x) ≤ f y - f x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Set.Icc x y) :=
      fun z hz ↦ (h z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z :=
      fun z hz ↦ h z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hc_Icc : c ∈ Set.Icc a b := ⟨hx.1.trans hc_mem.1.le, hc_mem.2.le.trans hy.2⟩
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have h1 : f' c * (y - x) = f y - f x := by
      rw [hc_eq]; exact div_mul_cancel₀ _ hpos.ne'
    nlinarith [hge c hc_Icc]

private lemma interval_split_of_deriv_ge {f f' : ℝ → ℝ} {a b μ m : ℝ}
    (hab : a ≤ b) (hμ : 0 < μ) (hm : 0 < m)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hge : ∀ x ∈ Set.Icc a b, μ ≤ f' x) :
    ∃ c₁ c₂ : ℝ, a ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ b ∧
      (a < c₁ → ∀ x ∈ Set.Icc a c₁, m ≤ |f x|) ∧
      (c₂ - c₁ ≤ 2 * m / μ) ∧
      (c₂ < b → ∀ x ∈ Set.Icc c₂ b, m ≤ |f x|) := by
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc a b) := by
    intro x hx y hy hxy
    have := sub_ge_mul_sub_of_deriv_ge hf hge hx hy hxy
    have hnn : 0 ≤ μ * (y - x) := mul_nonneg hμ.le (sub_nonneg.mpr hxy)
    linarith
  have hex₁ : ∃ c₁ : ℝ, a ≤ c₁ ∧ c₁ ≤ b ∧
      (a < c₁ → ∀ x ∈ Set.Icc a c₁, f x ≤ -m) ∧ (c₁ < b → -m ≤ f c₁) := by
    by_cases h1 : f b ≤ -m
    · exact ⟨b, hab, le_rfl, fun _ x hx ↦ (hmono hx ⟨hab, le_rfl⟩ hx.2).trans h1,
        fun hlt ↦ (lt_irrefl b hlt).elim⟩
    · by_cases h2 : -m ≤ f a
      · exact ⟨a, le_rfl, hab, fun hlt ↦ (lt_irrefl a hlt).elim, fun _ ↦ h2⟩
      · obtain ⟨c₁, hc₁, hc₁_eq⟩ := intermediate_value_Icc hab hf_cont
          (⟨by linarith, by linarith⟩ : (-m : ℝ) ∈ Set.Icc (f a) (f b))
        exact ⟨c₁, hc₁.1, hc₁.2,
          fun _ x hx ↦ (hmono ⟨hx.1, hx.2.trans hc₁.2⟩ hc₁ hx.2).trans hc₁_eq.le,
          fun _ ↦ hc₁_eq.symm.le⟩
  obtain ⟨c₁, hac₁, hc₁b, hc₁_left, hc₁_right⟩ := hex₁
  have hex₂ : ∃ c₂ : ℝ, c₁ ≤ c₂ ∧ c₂ ≤ b ∧
      (c₁ < c₂ → f c₂ ≤ m) ∧ (c₂ < b → ∀ x ∈ Set.Icc c₂ b, m ≤ f x) := by
    by_cases h1 : f b ≤ m
    · exact ⟨b, hc₁b, le_rfl, fun _ ↦ h1, fun hlt ↦ (lt_irrefl b hlt).elim⟩
    · by_cases h2 : m ≤ f c₁
      · exact ⟨c₁, le_rfl, hc₁b, fun hlt ↦ (lt_irrefl c₁ hlt).elim,
          fun _ x hx ↦ h2.trans (hmono ⟨hac₁, hc₁b⟩ ⟨hac₁.trans hx.1, hx.2⟩ hx.1)⟩
      · obtain ⟨c₂, hc₂, hc₂_eq⟩ := intermediate_value_Icc hc₁b
          (hf_cont.mono (Set.Icc_subset_Icc_left hac₁))
          (⟨by linarith, by linarith⟩ : (m : ℝ) ∈ Set.Icc (f c₁) (f b))
        exact ⟨c₂, hc₂.1, hc₂.2, fun _ ↦ hc₂_eq.le,
          fun _ x hx ↦ hc₂_eq.symm.le.trans
            (hmono ⟨hac₁.trans hc₂.1, hc₂.2⟩ ⟨hac₁.trans (hc₂.1.trans hx.1), hx.2⟩ hx.1)⟩
  obtain ⟨c₂, hc₁c₂, hc₂b, hc₂_mid, hc₂_right⟩ := hex₂
  refine ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b,
    fun hlt x hx ↦ le_abs'.mpr (Or.inl (hc₁_left hlt x hx)), ?_,
    fun hlt x hx ↦ le_abs'.mpr (Or.inr (hc₂_right hlt x hx))⟩
  rcases hc₁c₂.eq_or_lt with rfl | hlt
  · rw [sub_self]; positivity
  · have hfc₁ := hc₁_right (hlt.trans_le hc₂b)
    have hfc₂ := hc₂_mid hlt
    have hmvt := sub_ge_mul_sub_of_deriv_ge hf hge ⟨hac₁, hc₁b⟩ ⟨hac₁.trans hc₁c₂, hc₂b⟩ hc₁c₂
    exact (le_div_iff₀' hμ).mpr (hmvt.trans (by linarith))

private lemma norm_integral_exp_I_le_of_deriv2_ge_pos
    {F F' F'' : ℝ → ℝ} {μ a b : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Icc a b, HasDerivAt F' (F'' x) x)
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ F'' x) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      4 * Real.sqrt 2 / Real.sqrt μ := by
  let δ : ℝ := Real.sqrt (2 / μ)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos two_pos hμ)
  let m : ℝ := μ * δ
  have hm_pos : 0 < m := mul_pos hμ hδ_pos
  obtain ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, hleft, hmid, hright⟩ :=
    interval_split_of_deriv_ge hab hμ hm_pos hF' hcurv
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  have hF'_cont : ContinuousOn F' (Set.Icc a b) :=
    fun x hx ↦ (hF' x hx).continuousAt.continuousWithinAt
  have hF'_mono : MonotoneOn F' (Set.Icc a b) := fun x hx y hy hxy ↦ by
    have := sub_ge_mul_sub_of_deriv_ge hF' hcurv hx hy hxy
    have hnn : 0 ≤ μ * (y - x) := mul_nonneg hμ.le (sub_nonneg.mpr hxy)
    linarith
  have hexp_cont : ContinuousOn (fun x ↦ Complex.exp (Complex.I * (F x : ℂ))) (Set.Icc a b) :=
    continuousOn_exp_I_mul hF_cont
  have hint : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable (fun x ↦ Complex.exp (Complex.I * (F x : ℂ))) volume u v :=
    fun u v hau huv hvb ↦
      (hexp_cont.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv
  have hsplit : ∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ)) =
      (∫ x in a..c₁, Complex.exp (Complex.I * (F x : ℂ))) +
      (∫ x in c₁..c₂, Complex.exp (Complex.I * (F x : ℂ))) +
      (∫ x in c₂..b, Complex.exp (Complex.I * (F x : ℂ))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hint a c₁ le_rfl hac₁ (hc₁c₂.trans hc₂b)) (hint c₁ c₂ hac₁ hc₁c₂ hc₂b),
      intervalIntegral.integral_add_adjacent_intervals
      (hint a c₂ le_rfl (hac₁.trans hc₁c₂) hc₂b) (hint c₂ b (hac₁.trans hc₁c₂) hc₂b le_rfl)]
  have htail : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      (u < v → ∀ x ∈ Set.Icc u v, m ≤ |F' x|) →
      ‖∫ x in u..v, Complex.exp (Complex.I * (F x : ℂ))‖ ≤ 2 / m := by
    intro u v hau huv hvb hge
    rcases huv.eq_or_lt with rfl | hlt
    · simp only [intervalIntegral.integral_same, norm_zero]; positivity
    · have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
      have hne : ∀ x ∈ Set.Icc u v, F' x ≠ 0 := fun x hx h0 ↦ by
        have := hge hlt x hx; rw [h0, abs_zero] at this; linarith
      refine (norm_integral_exp_I_le_of_monotoneOn_deriv_sharp huv
        (fun x hx ↦ hF x (hsub hx)) (hF'_cont.mono hsub)
        (Or.inl (hF'_mono.mono hsub)) hne).trans ?_
      rw [div_eq_mul_inv]
      gcongr
      exact max_le (inv_anti₀ hm_pos (hge hlt u ⟨le_rfl, huv⟩))
        (inv_anti₀ hm_pos (hge hlt v ⟨huv, le_rfl⟩))
  have h1 := htail le_rfl hac₁ (hc₁c₂.trans hc₂b) hleft
  have h3 := htail (hac₁.trans hc₁c₂) hc₂b le_rfl hright
  have h2 : ‖∫ x in c₁..c₂, Complex.exp (Complex.I * (F x : ℂ))‖ ≤ 2 * δ := by
    have htriv : ‖∫ x in c₁..c₂, Complex.exp (Complex.I * (F x : ℂ))‖ ≤ c₂ - c₁ := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := c₁) (b := c₂) (f := fun x ↦ Complex.exp (Complex.I * (F x : ℂ)))
        fun x _ ↦ by rw [norm_exp_I_mul_ofReal]
      rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr hc₁c₂)] at hbd
    refine htriv.trans (hmid.trans_eq ?_)
    simp only [m]
    field_simp [hμ.ne']
  have hsum_eq : 2 / m + 2 * δ + 2 / m = 4 * Real.sqrt 2 / Real.sqrt μ := by
    have hsqμ : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hδ_eq : δ = Real.sqrt 2 / Real.sqrt μ := Real.sqrt_div zero_le_two μ
    have hμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp only [m, hδ_eq]
    field_simp [hμ_ne, h2_ne]
    nlinarith [hsqμ, hsq2]
  rw [hsplit, ← hsum_eq]
  calc ‖_‖ ≤ ‖(∫ x in a..c₁, Complex.exp (Complex.I * (F x : ℂ))) +
          ∫ x in c₁..c₂, Complex.exp (Complex.I * (F x : ℂ))‖ +
          ‖∫ x in c₂..b, Complex.exp (Complex.I * (F x : ℂ))‖ := norm_add_le _ _
    _ ≤ ‖∫ x in a..c₁, Complex.exp (Complex.I * (F x : ℂ))‖ +
          ‖∫ x in c₁..c₂, Complex.exp (Complex.I * (F x : ℂ))‖ +
          ‖∫ x in c₂..b, Complex.exp (Complex.I * (F x : ℂ))‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ 2 / m + 2 * δ + 2 / m := by linarith

/-- **Pure-phase second-derivative Van der Corput lemma**: if $a \le b$, $\mu > 0$, $F$ has
derivative $F'$ on $[a, b]$, and $F'$ has derivative $F''$ on $[a, b]$ satisfying either
$F''(x) \ge \mu$ for all $x \in [a, b]$ or $F''(x) \le -\mu$ for all $x \in [a, b]$, then
$\|\int_a^b e^{i F(x)}\,dx\| \le 4\sqrt{2}/\sqrt{\mu}$.
No continuity or integrability hypothesis on $F''$ is required. -/
theorem norm_integral_exp_I_le_of_deriv2_ge
    {F F' F'' : ℝ → ℝ} {μ a b : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Icc a b, HasDerivAt F' (F'' x) x)
    (hcurv : (∀ x ∈ Set.Icc a b, μ ≤ F'' x) ∨ (∀ x ∈ Set.Icc a b, F'' x ≤ -μ)) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      4 * Real.sqrt 2 / Real.sqrt μ := by
  rcases hcurv with hpos | hneg
  · exact norm_integral_exp_I_le_of_deriv2_ge_pos hab hμ hF hF' hpos
  · have hconj : ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖ =
        ‖∫ x in a..b, Complex.exp (Complex.I * ((-F x : ℝ) : ℂ))‖ := by
      have heq : (∫ x in a..b, Complex.exp (Complex.I * ((-F x : ℝ) : ℂ))) =
          starRingEnd ℂ (∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))) := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
          ← integral_conj]
        congr 1
        ext x
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        simp [mul_neg]
      rw [heq, Complex.norm_conj]
    rw [hconj]
    exact norm_integral_exp_I_le_of_deriv2_ge_pos hab hμ
      (fun x hx ↦ (hF x hx).neg) (fun x hx ↦ (hF' x hx).neg)
      (fun x hx ↦ le_neg.mp (hneg x hx))

/-! ### Monotone-weight amplitude lifting -/

private lemma exists_unique_grid_Ioc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Ioc a b) (n : ℕ) :
    ∃! j : ℕ, j < n + 1 ∧ t ∈ Set.Ioc (gridPt a b n j) (gridPt a b n (j + 1)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let s : ℝ := (t - a) / (b - a) * ((n + 1 : ℕ) : ℝ)
  have hs_pos : 0 < s := mul_pos (div_pos (sub_pos.mpr ht.1) hba) hn1
  have hs_le : s ≤ ((n + 1 : ℕ) : ℝ) := by
    have : (t - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right ht.2 a)
    nlinarith
  have hceil_pos : 1 ≤ ⌈s⌉₊ := Nat.ceil_pos.mpr hs_pos
  have hceil_le : ⌈s⌉₊ ≤ n + 1 := Nat.ceil_le.mpr hs_le
  let j₀ : ℕ := ⌈s⌉₊ - 1
  have hj₀_lt : j₀ < n + 1 := by omega
  have hj₀_succ : j₀ + 1 = ⌈s⌉₊ := Nat.sub_add_cancel hceil_pos
  have hmem_iff : ∀ j : ℕ, t ∈ Set.Ioc (gridPt a b n j) (gridPt a b n (j + 1)) ↔
      (j : ℝ) < s ∧ s ≤ ((j + 1 : ℕ) : ℝ) := by
    intro j
    simp only [Set.mem_Ioc, gridPt, s]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have h1' : (j : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a) < t - a := by linarith
        have h1'' : (j : ℝ) / ((n + 1 : ℕ) : ℝ) < (t - a) / (b - a) := (lt_div_iff₀ hba).mpr h1'
        exact (div_lt_iff₀ hn1).mp h1''
      · have h2' : t - a ≤ ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a) := by linarith
        have h2'' : (t - a) / (b - a) ≤ ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          (div_le_iff₀ hba).mpr h2'
        exact (le_div_iff₀ hn1).mp h2''
    · rintro ⟨h1, h2⟩
      constructor
      · have h1' : (j : ℝ) / ((n + 1 : ℕ) : ℝ) < (t - a) / (b - a) := (div_lt_iff₀ hn1).mpr h1
        have h1'' : (j : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a) < t - a := (lt_div_iff₀ hba).mp h1'
        linarith
      · have h2' : (t - a) / (b - a) ≤ ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          (le_div_iff₀ hn1).mpr h2
        have h2'' : t - a ≤ ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a) :=
          (div_le_iff₀ hba).mp h2'
        linarith
  refine ⟨j₀, ⟨hj₀_lt, (hmem_iff j₀).mpr ⟨?_, ?_⟩⟩, ?_⟩
  · by_contra hle
    push Not at hle
    have : ⌈s⌉₊ ≤ j₀ := Nat.ceil_le.mpr hle
    omega
  · rw [hj₀_succ]; exact Nat.le_ceil s
  · rintro j ⟨_, hj_mem⟩
    obtain ⟨h1, h2⟩ := (hmem_iff j).mp hj_mem
    have hle1 : ⌈s⌉₊ ≤ j + 1 := Nat.ceil_le.mpr h2
    have hlt2 : j < ⌈s⌉₊ := Nat.lt_ceil.mpr h1
    omega

private lemma norm_integral_mul_exp_I_le_of_bound_antitoneOn
    {F G : ℝ → ℝ} {a b B M : ℝ} (hab : a ≤ b) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hF : ContinuousOn F (Set.Icc a b))
    (hleft : ∀ x ∈ Set.Icc a b, ‖∫ t in a..x, Complex.exp (Complex.I * (F t : ℂ))‖ ≤ B)
    (hG_nn : ∀ x ∈ Set.Icc a b, 0 ≤ G x)
    (hG_le : ∀ x ∈ Set.Icc a b, G x ≤ M)
    (hG_anti : AntitoneOn G (Set.Icc a b)) :
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * (F x : ℂ))‖ ≤ B * M := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  have hexp_cont : ContinuousOn (fun t ↦ Complex.exp (Complex.I * (F t : ℂ))) (Set.Icc a b) :=
    continuousOn_exp_I_mul hF
  let Gn : ℕ → ℝ → ℝ := fun n t ↦
    ∑ j ∈ Finset.range (n + 1),
      (Set.Ioc (gridPt a b n j) (gridPt a b n (j + 1))).indicator
        (fun _ ↦ G (gridPt a b n j)) t
  let Fn : ℕ → ℝ → ℂ := fun n t ↦ (Gn n t : ℂ) * Complex.exp (Complex.I * (F t : ℂ))
  have hGn_val : ∀ n t, t ∈ Set.Ioc a b →
      ∃ j < n + 1, t ∈ Set.Ioc (gridPt a b n j) (gridPt a b n (j + 1)) ∧
        Gn n t = G (gridPt a b n j) := by
    intro n t ht
    obtain ⟨j₀, ⟨hj₀_lt, hj₀_mem⟩, hj₀_uniq⟩ := exists_unique_grid_Ioc hab' ht n
    refine ⟨j₀, hj₀_lt, hj₀_mem, ?_⟩
    dsimp only [Gn]
    rw [Finset.sum_eq_single j₀]
    · exact Set.indicator_of_mem hj₀_mem _
    · intro j hj hne
      refine Set.indicator_of_notMem (fun hmem ↦ hne (hj₀_uniq j ⟨Finset.mem_range.mp hj, hmem⟩)) _
    · intro hnot; exact (hnot (Finset.mem_range.mpr hj₀_lt)).elim
  have hFn_meas : ∀ n, AEStronglyMeasurable (Fn n) (volume.restrict (Set.uIoc a b)) := by
    intro n
    have hGn_meas : Measurable (Gn n) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator measurableSet_Ioc
    have hexp_sub : ContinuousOn (fun t ↦ Complex.exp (Complex.I * (F t : ℂ))) (Set.uIoc a b) :=
      hexp_cont.mono (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self)
    have hexp_meas : AEStronglyMeasurable
        (fun t ↦ Complex.exp (Complex.I * (F t : ℂ))) (volume.restrict (Set.uIoc a b)) :=
      hexp_sub.aestronglyMeasurable measurableSet_uIoc
    exact (Complex.continuous_ofReal.measurable.comp hGn_meas).aestronglyMeasurable.mul hexp_meas
  have hFn_bound : ∀ n, ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ‖Fn n t‖ ≤ M := by
    intro n
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le hab] at ht
    obtain ⟨j, hj, _, hval⟩ := hGn_val n t ht
    have htj : gridPt a b n j ∈ Set.Icc a b := gridPt_mem_Icc hab (Nat.le_of_lt hj)
    simp only [Fn, hval, norm_mul, Complex.norm_real, norm_exp_I_mul_ofReal, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (hG_nn _ htj)]
    exact hG_le _ htj
  have hFn_lim : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
      Filter.Tendsto (fun n ↦ Fn n t) Filter.atTop
        (𝓝 ((G t : ℂ) * Complex.exp (Complex.I * (F t : ℂ)))) := by
    have hcount : Set.Countable {x ∈ Set.Icc a b | ¬ContinuousWithinAt G (Set.Icc a b) x} :=
      hG_anti.countable_not_continuousWithinAt
    have hnull : volume {x ∈ Set.Icc a b | ¬ContinuousWithinAt G (Set.Icc a b) x} = 0 :=
      hcount.measure_zero volume
    have hae : ∀ᵐ t ∂volume, t ∉ {x ∈ Set.Icc a b | ¬ContinuousWithinAt G (Set.Icc a b) x} := by
      rw [ae_iff]
      convert hnull using 2
      ext x
      simp [and_assoc]
    filter_upwards [hae] with t ht_cont ht_mem
    rw [Set.uIoc_of_le hab] at ht_mem
    have ht_Icc : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht_mem
    have hcont_t : ContinuousWithinAt G (Set.Icc a b) t := by
      by_contra hnc; exact ht_cont ⟨ht_Icc, hnc⟩
    have hGn_tendsto : Filter.Tendsto (fun n ↦ Gn n t) Filter.atTop (𝓝 (G t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont_t ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨j, hj, hj_mem, hval⟩ := hGn_val n t ht_mem
      rw [hval]
      have htj_Icc : gridPt a b n j ∈ Set.Icc a b := gridPt_mem_Icc hab (Nat.le_of_lt hj)
      have hdist : dist (gridPt a b n j) t < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hj_mem.1.le)]
        have hstep : t - gridPt a b n j ≤ (b - a) / ((n + 1 : ℕ) : ℝ) := by
          rw [← gridPt_sub_succ a b n j]; linarith [hj_mem.2]
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hlt : (b - a) / ((n + 1 : ℕ) : ℝ) < δ := by
          rw [div_lt_iff₀ hn1_pos]
          have h1 : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
          have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have h3 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith
        exact hstep.trans_lt hlt
      exact hδ htj_Icc hdist
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hGn_tendsto).mul tendsto_const_nhds
  have htendsto_int : Filter.Tendsto (fun n ↦ ∫ x in a..b, Fn n x) Filter.atTop
      (𝓝 (∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * (F x : ℂ)))) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Filter.Eventually.of_forall hFn_meas)
      (Filter.Eventually.of_forall hFn_bound)
      intervalIntegrable_const hFn_lim
  have hFn_int_bound : ∀ n, ‖∫ x in a..b, Fn n x‖ ≤ B * M := by
    intro n
    let t : ℕ → ℝ := gridPt a b n
    let H : ℝ → ℂ := fun x ↦ ∫ u in a..x, Complex.exp (Complex.I * (F u : ℂ))
    have hInt_eq : ∫ x in a..b, Fn n x =
        ∑ j ∈ Finset.range (n + 1), (G (t j) : ℂ) * (H (t (j + 1)) - H (t j)) := by
      rw [intervalIntegral.integral_of_le hab]
      have hsum_fn : ∀ x, Fn n x = ∑ j ∈ Finset.range (n + 1),
          (Set.Ioc (t j) (t (j + 1))).indicator
            (fun u ↦ (G (t j) : ℂ) * Complex.exp (Complex.I * (F u : ℂ))) x := by
        intro x
        simp only [Fn, Gn, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hx : x ∈ Set.Ioc (gridPt a b n j) (gridPt a b n (j + 1))
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (s := Set.Ioc (t j) (t (j + 1))) hx]
        · rw [Set.indicator_of_notMem hx,
            Set.indicator_of_notMem (s := Set.Ioc (t j) (t (j + 1))) hx, Complex.ofReal_zero,
            zero_mul]
      simp_rw [hsum_fn]
      have hint_term : ∀ j ∈ Finset.range (n + 1), IntegrableOn
          ((Set.Ioc (t j) (t (j + 1))).indicator
            (fun u ↦ (G (t j) : ℂ) * Complex.exp (Complex.I * (F u : ℂ))))
          (Set.Ioc a b) volume := by
        intro j _
        have hcont_sub : ContinuousOn
            (fun u ↦ (G (t j) : ℂ) * Complex.exp (Complex.I * (F u : ℂ))) (Set.Icc a b) :=
          continuousOn_const.mul hexp_cont
        exact (hcont_sub.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
          measurableSet_Ioc
      rw [integral_finsetSum _ hint_term]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n + 1 := Finset.mem_range.mp hj
      have hle : t j ≤ t (j + 1) := gridPt_mono hab n (Nat.le_succ j)
      have hsub_Ioc : Set.Ioc (t j) (t (j + 1)) ⊆ Set.Ioc a b :=
        Set.Ioc_subset_Ioc (gridPt_mem_Icc hab (Nat.le_of_lt hj_lt)).1
          (gridPt_mem_Icc hab hj_lt).2
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub_Ioc,
        integral_const_mul, ← intervalIntegral.integral_of_le hle]
      congr 1
      have h1 : IntervalIntegrable (fun u ↦ Complex.exp (Complex.I * (F u : ℂ))) volume a (t j) :=
        (hexp_cont.mono (Set.Icc_subset_Icc_right
          (gridPt_mem_Icc hab (Nat.le_of_lt hj_lt)).2)).intervalIntegrable_of_Icc
          (gridPt_mem_Icc hab (Nat.le_of_lt hj_lt)).1
      have h2 : IntervalIntegrable
          (fun u ↦ Complex.exp (Complex.I * (F u : ℂ))) volume (t j) (t (j + 1)) :=
        (hexp_cont.mono (Set.Icc_subset_Icc (gridPt_mem_Icc hab (Nat.le_of_lt hj_lt)).1
          (gridPt_mem_Icc hab hj_lt).2)).intervalIntegrable_of_Icc hle
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      dsimp only [H]
      exact eq_sub_of_add_eq' hadd
    rw [hInt_eq, sum_abel_by_parts (fun j ↦ G (t j)) (fun j ↦ H (t j)) n]
    have hH0 : H (t 0) = 0 := by simp [H, t, gridPt_zero]
    rw [hH0, mul_zero, sub_zero]
    have hH_bd : ∀ j ≤ n + 1, ‖H (t j)‖ ≤ B := fun j hj ↦ hleft (t j) (gridPt_mem_Icc hab hj)
    have hGn_nn : 0 ≤ G (t n) := hG_nn _ (gridPt_mem_Icc hab (Nat.le_succ n))
    have hG_diff_nn : ∀ j < n, 0 ≤ G (t j) - G (t (j + 1)) := fun j hj ↦
      sub_nonneg.mpr (hG_anti (gridPt_mem_Icc hab (by omega)) (gridPt_mem_Icc hab (by omega))
        (gridPt_mono hab n (Nat.le_succ j)))
    calc ‖(G (t n) : ℂ) * H (t (n + 1)) -
          ∑ j ∈ Finset.range n, ((G (t (j + 1)) - G (t j) : ℝ) : ℂ) * H (t (j + 1))‖
        ≤ ‖(G (t n) : ℂ) * H (t (n + 1))‖ +
          ‖∑ j ∈ Finset.range n, ((G (t (j + 1)) - G (t j) : ℝ) : ℂ) * H (t (j + 1))‖ :=
        norm_sub_le _ _
      _ ≤ G (t n) * B + ∑ j ∈ Finset.range n, (G (t j) - G (t (j + 1))) * B := by
        gcongr
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hGn_nn]
          exact mul_le_mul_of_nonneg_left (hH_bd (n + 1) le_rfl) hGn_nn
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
          have hj_lt : j < n := Finset.mem_range.mp hj
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
            abs_of_nonneg (hG_diff_nn j hj_lt)]
          exact mul_le_mul_of_nonneg_left (hH_bd (j + 1) (by omega)) (hG_diff_nn j hj_lt)
      _ = G (t 0) * B := by
        rw [← Finset.sum_mul, Finset.sum_range_sub' (fun j ↦ G (t j)) n]
        ring
      _ ≤ B * M := by
        change G (gridPt a b n 0) * B ≤ B * M
        rw [gridPt_zero, mul_comm]
        exact mul_le_mul_of_nonneg_left (hG_le a ⟨le_rfl, hab⟩) hB
  exact le_of_tendsto htendsto_int.norm (Filter.Eventually.of_forall hFn_int_bound)

/-- **Monotone-weight amplitude lifting**: if $a \le b$, $B \ge 0$, $M \ge 0$, $F$ is continuous on
$[a, b]$, every left and right pure-phase subinterval integral satisfies
$\|\int_a^x e^{i F(t)}\,dt\| \le B$ and $\|\int_x^b e^{i F(t)}\,dt\| \le B$ for $x \in [a, b]$, and
$G : \mathbb{R} \to \mathbb{R}$ is nonnegative, bounded above by $M$, and monotone or antitone on
$[a, b]$, then $\|\int_a^b G(x) e^{i F(x)}\,dx\| \le B M$.
No differentiability or continuity of $G$ is required. -/
theorem norm_integral_mul_exp_I_le_of_bound_monotoneOn
    {F G : ℝ → ℝ} {a b B M : ℝ} (hab : a ≤ b) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hF : ContinuousOn F (Set.Icc a b))
    (hleft : ∀ x ∈ Set.Icc a b, ‖∫ t in a..x, Complex.exp (Complex.I * (F t : ℂ))‖ ≤ B)
    (hright : ∀ x ∈ Set.Icc a b, ‖∫ t in x..b, Complex.exp (Complex.I * (F t : ℂ))‖ ≤ B)
    (hG_nn : ∀ x ∈ Set.Icc a b, 0 ≤ G x)
    (hG_le : ∀ x ∈ Set.Icc a b, G x ≤ M)
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b)) :
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * (F x : ℂ))‖ ≤ B * M := by
  rcases hG_mono with hinc | hdec
  · have hneg_eq : (∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * (F x : ℂ))) =
        ∫ x in (-b)..(-a), (G (-x) : ℂ) * Complex.exp (Complex.I * (F (-x) : ℂ)) := by
      simpa using (intervalIntegral.integral_comp_neg
        (f := fun u ↦ (G u : ℂ) * Complex.exp (Complex.I * (F u : ℂ)))
        (a := -b) (b := -a)).symm
    rw [hneg_eq]
    have hmem : ∀ {x : ℝ}, x ∈ Set.Icc (-b) (-a) → -x ∈ Set.Icc a b :=
      fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine norm_integral_mul_exp_I_le_of_bound_antitoneOn (neg_le_neg hab) hB hM
      (hF.comp continuousOn_neg fun _ hx ↦ hmem hx)
      (fun x hx ↦ ?_)
      (fun x hx ↦ hG_nn (-x) (hmem hx))
      (fun x hx ↦ hG_le (-x) (hmem hx))
      (fun x hx y hy hxy ↦ hinc (hmem hy) (hmem hx) (neg_le_neg hxy))
    have hsub : (∫ t in (-b)..x, Complex.exp (Complex.I * (F (-t) : ℂ))) =
        ∫ t in (-x)..b, Complex.exp (Complex.I * (F t : ℂ)) := by
      simpa using intervalIntegral.integral_comp_neg
        (f := fun u ↦ Complex.exp (Complex.I * (F u : ℂ))) (a := -b) (b := x)
    rw [hsub]
    exact hright (-x) (hmem hx)
  · exact norm_integral_mul_exp_I_le_of_bound_antitoneOn hab hB hM hF hleft hG_nn hG_le hdec

/-! ### Second-derivative monotone-weight and $C^1$-weight Van der Corput lemmas -/

/-- **Second-derivative monotone-weight Van der Corput lemma** (sharp constant): if $a \le b$,
$\mu > 0$, $M \ge 0$, $F$ is twice differentiable on $[a, b]$ with $F'' \ge \mu$ or
$F'' \le -\mu$ on $[a, b]$, and $G$ is nonnegative, bounded above by $M$, and monotone or antitone
on $[a, b]$, then
$\|\int_a^b G(x) e^{i F(x)}\,dx\| \le 4\sqrt{2} M / \sqrt{\mu}$. -/
theorem norm_integral_mul_exp_I_le_of_deriv2_ge_sharp
    {F F' F'' G : ℝ → ℝ} {μ a b M : ℝ} (hab : a ≤ b) (hμ : 0 < μ) (hM : 0 ≤ M)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Icc a b, HasDerivAt F' (F'' x) x)
    (hcurv : (∀ x ∈ Set.Icc a b, μ ≤ F'' x) ∨ (∀ x ∈ Set.Icc a b, F'' x ≤ -μ))
    (hG_nn : ∀ x ∈ Set.Icc a b, 0 ≤ G x)
    (hG_le : ∀ x ∈ Set.Icc a b, G x ≤ M)
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b)) :
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      4 * Real.sqrt 2 * M / Real.sqrt μ := by
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  have hB_nn : 0 ≤ 4 * Real.sqrt 2 / Real.sqrt μ := by positivity
  have hsub_bd : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      ‖∫ t in u..v, Complex.exp (Complex.I * (F t : ℂ))‖ ≤ 4 * Real.sqrt 2 / Real.sqrt μ := by
    intro u v hau huv hvb
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    exact norm_integral_exp_I_le_of_deriv2_ge huv hμ
      (fun y hy ↦ hF y (hsub hy)) (fun y hy ↦ hF' y (hsub hy))
      (hcurv.imp (fun h y hy ↦ h y (hsub hy)) (fun h y hy ↦ h y (hsub hy)))
  have hbound := norm_integral_mul_exp_I_le_of_bound_monotoneOn hab hB_nn hM hF_cont
    (fun x hx ↦ hsub_bd le_rfl hx.1 hx.2) (fun x hx ↦ hsub_bd hx.1 hx.2 le_rfl)
    hG_nn hG_le hG_mono
  simpa [div_mul_eq_mul_div] using hbound

/-- **Second-derivative monotone-weight Van der Corput lemma** (constant $8$): if $a \le b$,
$\mu > 0$, $M \ge 0$, $F$ is twice differentiable on $[a, b]$ with $F'' \ge \mu$ or
$F'' \le -\mu$ on $[a, b]$ (without assuming continuity or integrability of $F''$), and
$G : \mathbb{R} \to \mathbb{R}$ is nonnegative, bounded by $M$, and monotone or antitone on
$[a, b]$, then $\|\int_a^b G(x) e^{\mathrm{i} F(x)}\,\mathrm{d}x\| \le 8 M / \sqrt{\mu}$. -/
theorem norm_integral_mul_exp_I_le_of_deriv2_ge
    {F F' F'' G : ℝ → ℝ} {μ a b M : ℝ} (hab : a ≤ b) (hμ : 0 < μ) (hM : 0 ≤ M)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Icc a b, HasDerivAt F' (F'' x) x)
    (hcurv : (∀ x ∈ Set.Icc a b, μ ≤ F'' x) ∨ (∀ x ∈ Set.Icc a b, F'' x ≤ -μ))
    (hG_nn : ∀ x ∈ Set.Icc a b, 0 ≤ G x)
    (hG_le : ∀ x ∈ Set.Icc a b, G x ≤ M)
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b)) :
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      8 * M / Real.sqrt μ := by
  refine (norm_integral_mul_exp_I_le_of_deriv2_ge_sharp hab hμ hM hF hF' hcurv
    hG_nn hG_le hG_mono).trans ?_
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hnum : 4 * Real.sqrt 2 * M ≤ 8 * M := by nlinarith
  exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg μ)

/-- **Second-derivative $C^1$-amplitude Van der Corput lemma**: if $a \le b$, $\mu > 0$, $F$ is
twice differentiable on $[a, b]$ with $F'' \ge \mu$ or $F'' \le -\mu$ on $[a, b]$ (without
assuming continuity or integrability of $F''$), and $\psi : \mathbb{R} \to \mathbb{C}$ is
differentiable on $[a, b]$ with continuous derivative $\psi'$, then
$\|\int_a^b \psi(x) e^{i F(x)}\,dx\| \le
  (4\sqrt{2}/\sqrt{\mu})(\|\psi(b)\| + \int_a^b \|\psi'(x)\|\,dx)$. -/
theorem norm_integral_mul_exp_I_le_of_deriv2_ge_c1
    {F F' F'' : ℝ → ℝ} {ψ ψ' : ℝ → ℂ} {μ a b : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Icc a b, HasDerivAt F' (F'' x) x)
    (hcurv : (∀ x ∈ Set.Icc a b, μ ≤ F'' x) ∨ (∀ x ∈ Set.Icc a b, F'' x ≤ -μ))
    (hψ : ∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x)
    (hψ'_cont : ContinuousOn ψ' (Set.Icc a b)) :
    ‖∫ x in a..b, ψ x * Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      4 * Real.sqrt 2 / Real.sqrt μ * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (F x : ℂ))
  let H : ℝ → ℂ := fun x ↦ ∫ t in a..x, e t
  let B : ℝ := 4 * Real.sqrt 2 / Real.sqrt μ
  have he_cont : ContinuousOn e (Set.Icc a b) :=
    continuousOn_exp_I_mul fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hH_deriv : ∀ x ∈ Set.uIcc a b, HasDerivWithinAt H (e x) (Set.uIcc a b) x := by
    rw [huIcc]
    intro x hx
    have he_int_ax : IntervalIntegrable e volume a x :=
      (he_cont.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have : Fact (x ∈ Set.Icc a b) := ⟨hx⟩
    have he_meas : StronglyMeasurableAtFilter e (𝓝[Set.Icc a b] x) volume :=
      he_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    exact intervalIntegral.integral_hasDerivWithinAt_right he_int_ax he_meas (he_cont x hx)
  have hψ_deriv : ∀ x ∈ Set.uIcc a b, HasDerivWithinAt ψ (ψ' x) (Set.uIcc a b) x := by
    rw [huIcc]; exact fun x hx ↦ (hψ x hx).hasDerivWithinAt
  have he_int : IntervalIntegrable e volume a b := he_cont.intervalIntegrable_of_Icc hab
  have hψ'_int : IntervalIntegrable ψ' volume a b := hψ'_cont.intervalIntegrable_of_Icc hab
  have hH_bd : ∀ x ∈ Set.Icc a b, ‖H x‖ ≤ B := fun x hx ↦ by
    have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    exact norm_integral_exp_I_le_of_deriv2_ge hx.1 hμ
      (fun y hy ↦ hF y (hsub hy)) (fun y hy ↦ hF' y (hsub hy))
      (hcurv.imp (fun h y hy ↦ h y (hsub hy)) (fun h y hy ↦ h y (hsub hy)))
  have h1 : IntervalIntegrable (fun x ↦ e x * ψ x) volume a b :=
    he_int.mul_continuousOn (fun x hx ↦ (hψ_deriv x hx).continuousWithinAt)
  have h2 : IntervalIntegrable (fun x ↦ H x * ψ' x) volume a b :=
    hψ'_int.continuousOn_mul (fun x hx ↦ (hH_deriv x hx).continuousWithinAt)
  have htot := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right
    (fun x hx ↦ (hH_deriv x hx).continuousWithinAt)
    (fun x hx ↦ (hψ_deriv x hx).continuousWithinAt)
    (fun x hx ↦ ((hH_deriv x (Set.mem_Icc_of_Ioo hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    (fun x hx ↦ ((hψ_deriv x (Set.mem_Icc_of_Ioo hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    he_int hψ'_int
  rw [intervalIntegral.integral_add h1 h2] at htot
  have hHa : H a = 0 := intervalIntegral.integral_same
  have hident : ∫ x in a..b, ψ x * e x = H b * ψ b - ∫ x in a..b, H x * ψ' x := by
    have hcomm : (∫ x in a..b, ψ x * e x) = ∫ x in a..b, e x * ψ x :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hcomm, eq_sub_of_add_eq htot, hHa, zero_mul, sub_zero]
  rw [hident]
  calc ‖H b * ψ b - ∫ x in a..b, H x * ψ' x‖
      ≤ ‖H b * ψ b‖ + ‖∫ x in a..b, H x * ψ' x‖ := norm_sub_le _ _
    _ ≤ B * ‖ψ b‖ + ∫ x in a..b, B * ‖ψ' x‖ := by
      gcongr
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hH_bd b ⟨hab, le_rfl⟩) (norm_nonneg _)
      · refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hψ'_int.norm.const_mul B)
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hH_bd x (Set.Ioc_subset_Icc_self hx)) (norm_nonneg _)
    _ = B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
      rw [intervalIntegral.integral_const_mul, mul_add]

/-! ### Intended-domain witnesses and sharpness -/

/-- **Quadratic-phase monotone-weight witness**: for the quadratic phase $F(x) = x^2$ and the
decreasing nonnegative weight $G(x) = (1 + x)^{-1}$ on $[0, 1]$, the sharp second-derivative
monotone-weight Van der Corput theorem yields
$\|\int_0^1 (1 + x)^{-1} e^{i x^2}\,dx\| \le 4$. -/
theorem norm_integral_inv_one_add_mul_exp_I_sq_le :
    ‖∫ x in (0 : ℝ)..1, ((1 / (1 + x) : ℝ) : ℂ) * Complex.exp (Complex.I * ((x ^ 2 : ℝ) : ℂ))‖ ≤
      4 := by
  have h := norm_integral_mul_exp_I_le_of_deriv2_ge_sharp
    (F := fun x : ℝ ↦ x ^ 2) (F' := fun x : ℝ ↦ 2 * x) (F'' := fun _ : ℝ ↦ (2 : ℝ))
    (G := fun x : ℝ ↦ 1 / (1 + x)) (μ := 2) (a := 0) (b := 1) (M := 1)
    zero_le_one zero_lt_two zero_le_one
    (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
    (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))
    (Or.inl fun _ _ ↦ le_rfl)
    (fun x hx ↦ div_nonneg zero_le_one (by linarith [hx.1]))
    (fun x hx ↦ (div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1]))
    (Or.inr fun x hx y hy hxy ↦ one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith))
  have h4 : 4 * Real.sqrt 2 * 1 / Real.sqrt 2 = 4 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hne]
  rwa [h4] at h

/-- **Constant-phase sharpness witness**: for any constant phase $F(x) = c$ and interval length
$L \ge 0$, $\|\int_0^L e^{i c}\,dx\| = L$, demonstrating that no uniform bound independent of
interval length holds without a nonvanishing derivative or curvature hypothesis. -/
theorem norm_integral_exp_I_const_eq (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ‖∫ _ in (0 : ℝ)..L, Complex.exp (Complex.I * (c : ℂ))‖ = L := by
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL, norm_exp_I_mul_ofReal, mul_one]

end MeasureTheory
