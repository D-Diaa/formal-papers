/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Partitioned Van der Corput Bounds and Cosine-Phase Stationary-Phase Decay

This module establishes partitioned first-derivative Van der Corput oscillatory integral bounds
(both pure-phase and amplitude-weighted) and uniform $O(|\xi|^{-1/2})$ stationary-phase decay for
trigonometric cosine-phase interval integrals over circular arcs:

- **Partitioned pure-phase first-derivative Van der Corput lemma**
  (`PaperLib.MeasureTheory.norm_integral_exp_I_mul_le_of_monotoneOn_partition`,
  `PaperLib.MeasureTheory.norm_integral_exp_I_mul_subinterval_le_of_monotoneOn_partition`): for a
  $C^1$ phase $u : \mathbb{R} \to \mathbb{R}$ on $[a, b]$ with $|u'(t)| \ge m > 0$ on $(a, b)$ whose
  derivative $u'$ is monotone or antitone on each open subinterval of an $M$-element partition
  $a = x_0 < x_1 < \dots < x_M = b$, clamping the partition to $[a, t]$ and applying the sharp
  $C^1$ Van der Corput estimate on each active piece yields
  $\|\int_a^t e^{\mathrm{i} \lambda u(s)}\,\mathrm{d}s\| \le 2 M / (\lambda m)$ for every
  $t \in [a, b]$ and $\lambda > 0$.
- **Partitioned amplitude-weighted first-derivative Van der Corput lemma**
  (`PaperLib.MeasureTheory.norm_integral_exp_I_mul_amp_le_of_monotoneOn_partition`,
  `PaperLib.MeasureTheory.norm_integral_exp_I_mul_amp_le_two_mul_add_two`): integrating by parts
  against a continuous complex amplitude $\phi : \mathbb{R} \to \mathbb{C}$ on $[a, b]$ with
  integrable derivative $\phi'$ on $(a, b)$ yields
  $\|\int_a^b e^{\mathrm{i} \lambda u(t)} \phi(t)\,\mathrm{d}t\| \le
    (2 M / (\lambda m)) (\|\phi(b)\| + \int_a^b \|\phi'(t)\|\,\mathrm{d}t)$,
  specializing at $m = 1$ to the $(2 M + 2) \lambda^{-1}$ bound.
- **Uniform cosine-phase stationary-phase $O(|\xi|^{-1/2})$ decay**
  (`PaperLib.MeasureTheory.norm_integral_exp_I_mul_cos_le`,
  `PaperLib.MeasureTheory.exists_norm_integral_exp_I_mul_cos_le`): for every interval $[a, b]$ of
  length $0 \le b - a \le 2\pi$, phase shift $\beta \in \mathbb{R}$, and nonzero frequency
  $\xi \in \mathbb{R} \setminus \{0\}$,
  $\|\int_a^b e^{\mathrm{i} \xi \cos(\theta - \beta)}\,\mathrm{d}\theta\| \le 128 |\xi|^{-1/2}$
  uniformly in $a, b, \beta$.
- **Intended-domain positive and sharpness witnesses**
  (`PaperLib.MeasureTheory.norm_integral_exp_I_mul_two_mul_add_sin_le`,
  `PaperLib.MeasureTheory.norm_integral_exp_I_mul_zero_eq_one`,
  `PaperLib.MeasureTheory.not_exists_norm_integral_exp_I_mul_zero_le_div`): concrete two-branch
  phase $u(t) = 2 t + \sin t$ on $[0, 2\pi]$ achieving $4 / \lambda$ decay, and the zero-phase
  witness on $[0, 1]$ showing that $O(\lambda^{-1})$ decay fails without a positive lower bound on
  $|u'|$.

## Main declarations

- `PaperLib.MeasureTheory.norm_integral_exp_I_mul_subinterval_le_of_monotoneOn_partition`,
  `PaperLib.MeasureTheory.norm_integral_exp_I_mul_le_of_monotoneOn_partition`: partitioned
  pure-phase first-derivative Van der Corput estimates on subintervals $[a, t]$ and $[a, b]$.
- `PaperLib.MeasureTheory.norm_integral_exp_I_mul_amp_le_of_monotoneOn_partition`,
  `PaperLib.MeasureTheory.norm_integral_exp_I_mul_amp_le_two_mul_add_two`: amplitude-weighted
  partitioned first-derivative Van der Corput estimates.
- `PaperLib.MeasureTheory.norm_integral_exp_I_mul_cos_le`,
  `PaperLib.MeasureTheory.exists_norm_integral_exp_I_mul_cos_le`: uniform explicit and existential
  $O(|\xi|^{-1/2})$ stationary-phase bounds for cosine-phase integrals over arcs of length at most
  $2\pi$.
- `PaperLib.MeasureTheory.norm_integral_exp_I_mul_two_mul_add_sin_le`,
  `PaperLib.MeasureTheory.norm_integral_exp_I_mul_zero_eq_one`,
  `PaperLib.MeasureTheory.not_exists_norm_integral_exp_I_mul_zero_le_div`: intended-domain positive
  and sharpness witnesses.
-/

public section

open MeasureTheory
open scoped Topology

namespace PaperLib.MeasureTheory

/-! ### Continuity extensions from open to closed intervals -/

private lemma le_on_Icc_of_Ioo {a b m : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ge : ∀ t ∈ Set.Ioo a b, m ≤ f t) :
    ∀ t ∈ Set.Icc a b, m ≤ f t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hf_cont a ⟨le_rfl, hab.le⟩) ε hε
    let s : ℝ := min ((a + b) / 2) (a + δ / 2)
    have hs_oo : s ∈ Set.Ioo a b := by
      refine ⟨lt_min (by linarith) (by linarith), ?_⟩
      exact (min_le_left _ _).trans_lt (by linarith)
    have hdist : dist s a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_oo.1)]
      have hle : s ≤ a + δ / 2 := min_le_right _ _
      linarith
    have hclose : |f s - f a| < ε := by
      simpa [Real.dist_eq] using hδ (Set.Ioo_subset_Icc_self hs_oo) hdist
    linarith [hf_ge s hs_oo, (abs_lt.mp hclose).2]
  · rcases ht.2.eq_or_lt with rfl | htb
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousWithinAt_iff.mp (hf_cont t ⟨hab.le, le_rfl⟩) ε hε
      let s : ℝ := max ((a + t) / 2) (t - δ / 2)
      have hs_oo : s ∈ Set.Ioo a t := by
        refine ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
        exact max_lt (by linarith) (by linarith)
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs_oo.2)]
        have hge : t - δ / 2 ≤ s := le_max_right _ _
        linarith
      have hclose : |f s - f t| < ε := by
        simpa [Real.dist_eq] using hδ (Set.Ioo_subset_Icc_self hs_oo) hdist
      linarith [hf_ge s hs_oo, (abs_lt.mp hclose).2]
    · exact hf_ge t ⟨hat, htb⟩

private lemma monotoneOn_Icc_of_Ioo {p q : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc p q))
    (hf_mono : MonotoneOn f (Set.Ioo p q)) :
    MonotoneOn f (Set.Icc p q) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · let c : ℝ := (s + t) / 2
    have hsc : s < c := by dsimp [c]; linarith
    have hct : c < t := by dsimp [c]; linarith
    have hc_oo : c ∈ Set.Ioo p q := ⟨lt_of_le_of_lt hs.1 hsc, lt_of_lt_of_le hct ht.2⟩
    have h1 : -f c ≤ -f s :=
      le_on_Icc_of_Ioo hsc (hf_cont.neg.mono (Set.Icc_subset_Icc hs.1 hc_oo.2.le))
        (fun z hz ↦ neg_le_neg (hf_mono ⟨lt_of_le_of_lt hs.1 hz.1, hz.2.trans hc_oo.2⟩
          hc_oo hz.2.le))
        s ⟨le_rfl, hsc.le⟩
    have h2 : f c ≤ f t :=
      le_on_Icc_of_Ioo hct (hf_cont.mono (Set.Icc_subset_Icc hc_oo.1.le ht.2))
        (fun z hz ↦ hf_mono hc_oo ⟨hc_oo.1.trans hz.1, lt_of_lt_of_le hz.2 ht.2⟩ hz.1.le)
        t ⟨hct.le, le_rfl⟩
    linarith

private lemma antitoneOn_Icc_of_Ioo {p q : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc p q))
    (hf_anti : AntitoneOn f (Set.Ioo p q)) :
    AntitoneOn f (Set.Icc p q) := by
  have hmono : MonotoneOn (-f) (Set.Icc p q) :=
    monotoneOn_Icc_of_Ioo hf_cont.neg hf_anti.neg
  intro s hs t ht hst
  exact neg_le_neg_iff.mp (hmono hs ht hst)

private lemma norm_exp_I_mul_ofReal_eq_one (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuousOn_exp_I_mul_ofReal {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ Complex.exp (Complex.I * (f t : ℂ))) s :=
  Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf))

/-! ### Partitioned pure-phase and amplitude-weighted Van der Corput lemmas -/

/-- **Partitioned pure-phase first-derivative Van der Corput lemma on subintervals**: if $M > 0$,
$a < b$, $m > 0$, $\lambda > 0$, $a = x_0 < x_1 < \dots < x_M = b$ is a strictly increasing
partition of $[a, b]$, $u : \mathbb{R} \to \mathbb{R}$ has continuous derivative $u'$ on $[a, b]$
satisfying $|u'(s)| \ge m$ on $(a, b)$, and $u'$ is monotone or antitone on each open subinterval
$(x_i, x_{i+1})$, then for every $t \in [a, b]$,
$\|\int_a^t e^{\mathrm{i} \lambda u(s)}\,\mathrm{d}s\| \le 2 M / (\lambda m)$. -/
theorem norm_integral_exp_I_mul_subinterval_le_of_monotoneOn_partition
    {M : ℕ} (hM : 0 < M) {a b m lam : ℝ} (hab : a < b) (hm : 0 < m) (hlam : 0 < lam)
    {u u' : ℝ → ℝ} {x : Fin (M + 1) → ℝ}
    (hx0 : x 0 = a) (hxM : x (Fin.last M) = b) (hx_mono : StrictMono x)
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Icc a b))
    (hu'_ge : ∀ t ∈ Set.Ioo a b, m ≤ |u' t|)
    (hpart : ∀ i : Fin M,
      MonotoneOn u' (Set.Ioo (x i.castSucc) (x i.succ)) ∨
        AntitoneOn u' (Set.Ioo (x i.castSucc) (x i.succ)))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖∫ s in a..t, Complex.exp (Complex.I * ((lam * u s : ℝ) : ℂ))‖ ≤
      2 * (M : ℝ) / (lam * m) := by
  rcases ht.1.eq_or_lt with rfl | hat
  · simp only [intervalIntegral.integral_same, norm_zero]
    exact (div_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hM)) (mul_pos hlam hm)).le
  have hlm_pos : 0 < lam * m := mul_pos hlam hm
  have hu'_ge_Icc : ∀ s ∈ Set.Icc a b, m ≤ |u' s| :=
    le_on_Icc_of_Ioo hab (continuous_abs.comp_continuousOn hu'_cont) hu'_ge
  let g : ℝ → ℝ := fun s ↦ lam * u s
  let g' : ℝ → ℝ := fun s ↦ lam * u' s
  have hg : ∀ s ∈ Set.Icc a b, HasDerivAt g (g' s) s :=
    fun s hs ↦ (hu s hs).const_mul lam
  have hg'_cont : ContinuousOn g' (Set.Icc a b) := continuousOn_const.mul hu'_cont
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt
  have hexp_cont : ContinuousOn (fun s ↦ Complex.exp (Complex.I * (g s : ℂ))) (Set.Icc a b) :=
    continuousOn_exp_I_mul_ofReal hg_cont
  have hg'_ge : ∀ s ∈ Set.Icc a b, lam * m ≤ |g' s| := fun s hs ↦ by
    dsimp only [g']
    rw [abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hu'_ge_Icc s hs) hlam.le
  have hx_mem : ∀ j : Fin (M + 1), x j ∈ Set.Icc a b := fun j ↦
    ⟨hx0 ▸ hx_mono.monotone (Fin.zero_le j), hxM ▸ hx_mono.monotone (Fin.le_last j)⟩
  let y : ℕ → ℝ := fun k ↦ if h : k < M + 1 then min (x ⟨k, h⟩) t else t
  have hy0 : y 0 = a := by
    simp only [y, Nat.zero_lt_succ, ↓reduceDIte]
    change min (x 0) t = a
    rw [hx0, min_eq_left ht.1]
  have hyM : y M = t := by
    have hlt : M < M + 1 := Nat.lt_succ_self M
    simp only [y, hlt, ↓reduceDIte]
    have hlast : (⟨M, hlt⟩ : Fin (M + 1)) = Fin.last M := rfl
    rw [hlast, hxM, min_eq_right ht.2]
  have hy_step : ∀ k (hk : k < M), y k = min (x (Fin.castSucc ⟨k, hk⟩)) t ∧
      y (k + 1) = min (x (Fin.succ ⟨k, hk⟩)) t ∧
      y k ≤ y (k + 1) ∧ y k ∈ Set.Icc a b ∧ y (k + 1) ∈ Set.Icc a b := by
    intro k hk
    let i : Fin M := ⟨k, hk⟩
    have hk1 : k < M + 1 := Nat.lt_succ_of_lt hk
    have hk2 : k + 1 < M + 1 := Nat.succ_lt_succ hk
    have hyk : y k = min (x i.castSucc) t := by simp only [y, hk1, ↓reduceDIte]; rfl
    have hyk1 : y (k + 1) = min (x i.succ) t := by simp only [y, hk2, ↓reduceDIte]; rfl
    have hle : y k ≤ y (k + 1) := by
      rw [hyk, hyk1]
      exact min_le_min_right t (hx_mono Fin.castSucc_lt_succ).le
    have hmem1 : y k ∈ Set.Icc a b := by
      rw [hyk]
      exact ⟨le_min (hx_mem i.castSucc).1 ht.1, (min_le_right _ _).trans ht.2⟩
    have hmem2 : y (k + 1) ∈ Set.Icc a b := by
      rw [hyk1]
      exact ⟨le_min (hx_mem i.succ).1 ht.1, (min_le_right _ _).trans ht.2⟩
    exact ⟨hyk, hyk1, hle, hmem1, hmem2⟩
  have hsplit : (∫ s in a..t, Complex.exp (Complex.I * (g s : ℂ))) =
      ∑ k ∈ Finset.range M, ∫ s in y k..y (k + 1), Complex.exp (Complex.I * (g s : ℂ)) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := y) (n := M)
      (f := fun s ↦ Complex.exp (Complex.I * (g s : ℂ))) (μ := volume) fun k hk ↦ by
        obtain ⟨_, _, hle, hmem1, hmem2⟩ := hy_step k hk
        exact (hexp_cont.mono (Set.Icc_subset_Icc hmem1.1 hmem2.2)).intervalIntegrable_of_Icc hle
    rw [hy0, hyM] at hsum
    exact hsum.symm
  have hpiece : ∀ k ∈ Finset.range M,
      ‖∫ s in y k..y (k + 1), Complex.exp (Complex.I * (g s : ℂ))‖ ≤ 2 / (lam * m) := by
    intro k hk_mem
    have hk : k < M := Finset.mem_range.mp hk_mem
    let i : Fin M := ⟨k, hk⟩
    obtain ⟨hyk, hyk1, hle, hmem1, hmem2⟩ := hy_step k hk
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same, norm_zero]
      exact (div_pos zero_lt_two hlm_pos).le
    · have hxi_lt : x i.castSucc < x i.succ := hx_mono Fin.castSucc_lt_succ
      have hxi_le_t : x i.castSucc ≤ t := by
        by_contra hnot
        push Not at hnot
        have h1 : y k = t := by rw [hyk]; exact min_eq_right hnot.le
        have h2 : y (k + 1) = t := by rw [hyk1]; exact min_eq_right (hnot.trans hxi_lt).le
        exact hlt.ne (h1.trans h2.symm)
      have hsub_i : Set.Icc (y k) (y (k + 1)) ⊆ Set.Icc (x i.castSucc) (x i.succ) := by
        refine Set.Icc_subset_Icc ?_ ?_
        · rw [hyk, min_eq_left hxi_le_t]
        · rw [hyk1]; exact min_le_left _ _
      have hsub_ab : Set.Icc (y k) (y (k + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc hmem1.1 hmem2.2
      have hxi_ab : Set.Icc (x i.castSucc) (x i.succ) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hx_mem i.castSucc).1 (hx_mem i.succ).2
      have hg'_mono_i : MonotoneOn g' (Set.Icc (y k) (y (k + 1))) ∨
          AntitoneOn g' (Set.Icc (y k) (y (k + 1))) := by
        rcases hpart i with hmono | hanti
        · left
          have hm_Icc := monotoneOn_Icc_of_Ioo (hu'_cont.mono hxi_ab) hmono
          intro p hp q hq hpq
          exact mul_le_mul_of_nonneg_left (hm_Icc (hsub_i hp) (hsub_i hq) hpq) hlam.le
        · right
          have ha_Icc := antitoneOn_Icc_of_Ioo (hu'_cont.mono hxi_ab) hanti
          intro p hp q hq hpq
          exact mul_le_mul_of_nonneg_left (ha_Icc (hsub_i hp) (hsub_i hq) hpq) hlam.le
      have hg'_ne : ∀ s ∈ Set.Icc (y k) (y (k + 1)), g' s ≠ 0 := fun s hs h0 ↦ by
        have hbd := hg'_ge s (hsub_ab hs)
        rw [h0, abs_zero] at hbd
        linarith
      refine (norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hle
        (fun s hs ↦ hg s (hsub_ab hs)) (hg'_cont.mono hsub_ab) hg'_mono_i hg'_ne).trans ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      exact max_le (inv_anti₀ hlm_pos (hg'_ge (y k) hmem1))
        (inv_anti₀ hlm_pos (hg'_ge (y (k + 1)) hmem2))
  change ‖∫ s in a..t, Complex.exp (Complex.I * (g s : ℂ))‖ ≤ 2 * (M : ℝ) / (lam * m)
  rw [hsplit]
  calc ‖∑ k ∈ Finset.range M, ∫ s in y k..y (k + 1), Complex.exp (Complex.I * (g s : ℂ))‖
      ≤ ∑ k ∈ Finset.range M,
          ‖∫ s in y k..y (k + 1), Complex.exp (Complex.I * (g s : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range M, 2 / (lam * m) := Finset.sum_le_sum hpiece
    _ = 2 * (M : ℝ) / (lam * m) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- **Partitioned pure-phase first-derivative Van der Corput lemma**: if $M > 0$, $a < b$, $m > 0$,
$\lambda > 0$, $a = x_0 < x_1 < \dots < x_M = b$ is a strictly increasing partition of $[a, b]$,
$u : \mathbb{R} \to \mathbb{R}$ has continuous derivative $u'$ on $[a, b]$ satisfying
$|u'(t)| \ge m$ on $(a, b)$, and $u'$ is monotone or antitone on each open subinterval
$(x_i, x_{i+1})$, then
$\|\int_a^b e^{\mathrm{i} \lambda u(t)}\,\mathrm{d}t\| \le 2 M / (\lambda m)$. -/
theorem norm_integral_exp_I_mul_le_of_monotoneOn_partition
    {M : ℕ} (hM : 0 < M) {a b m lam : ℝ} (hab : a < b) (hm : 0 < m) (hlam : 0 < lam)
    {u u' : ℝ → ℝ} {x : Fin (M + 1) → ℝ}
    (hx0 : x 0 = a) (hxM : x (Fin.last M) = b) (hx_mono : StrictMono x)
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Icc a b))
    (hu'_ge : ∀ t ∈ Set.Ioo a b, m ≤ |u' t|)
    (hpart : ∀ i : Fin M,
      MonotoneOn u' (Set.Ioo (x i.castSucc) (x i.succ)) ∨
        AntitoneOn u' (Set.Ioo (x i.castSucc) (x i.succ))) :
    ‖∫ t in a..b, Complex.exp (Complex.I * ((lam * u t : ℝ) : ℂ))‖ ≤
      2 * (M : ℝ) / (lam * m) :=
  norm_integral_exp_I_mul_subinterval_le_of_monotoneOn_partition hM hab hm hlam hx0 hxM hx_mono
    hu hu'_cont hu'_ge hpart ⟨hab.le, le_rfl⟩

/-- **Partitioned amplitude-weighted first-derivative Van der Corput lemma**: under the partitioned
monotone-derivative hypotheses on the real phase $u : \mathbb{R} \to \mathbb{R}$ with
$|u'(t)| \ge m > 0$ on $(a, b)$, if $\phi : \mathbb{R} \to \mathbb{C}$ is continuous on $[a, b]$
and differentiable on $(a, b)$ with interval-integrable derivative $\phi'$ on $[a, b]$, then
$\|\int_a^b e^{\mathrm{i} \lambda u(t)} \phi(t)\,\mathrm{d}t\| \le
  (2 M / (\lambda m)) (\|\phi(b)\| + \int_a^b \|\phi'(t)\|\,\mathrm{d}t)$. -/
theorem norm_integral_exp_I_mul_amp_le_of_monotoneOn_partition
    {M : ℕ} (hM : 0 < M) {a b m lam : ℝ} (hab : a < b) (hm : 0 < m) (hlam : 0 < lam)
    {u u' : ℝ → ℝ} {x : Fin (M + 1) → ℝ}
    (hx0 : x 0 = a) (hxM : x (Fin.last M) = b) (hx_mono : StrictMono x)
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Icc a b))
    (hu'_ge : ∀ t ∈ Set.Ioo a b, m ≤ |u' t|)
    (hpart : ∀ i : Fin M,
      MonotoneOn u' (Set.Ioo (x i.castSucc) (x i.succ)) ∨
        AntitoneOn u' (Set.Ioo (x i.castSucc) (x i.succ)))
    {ϕ ϕ' : ℝ → ℂ}
    (hϕ_cont : ContinuousOn ϕ (Set.Icc a b))
    (hϕ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt ϕ (ϕ' t) t)
    (hϕ'_int : IntervalIntegrable ϕ' volume a b) :
    ‖∫ t in a..b, Complex.exp (Complex.I * ((lam * u t : ℝ) : ℂ)) * ϕ t‖ ≤
      (2 * (M : ℝ) / (lam * m)) * (‖ϕ b‖ + ∫ t in a..b, ‖ϕ' t‖) := by
  let e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((lam * u t : ℝ) : ℂ))
  let F : ℝ → ℂ := fun t ↦ ∫ s in a..t, e s
  let B : ℝ := 2 * (M : ℝ) / (lam * m)
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have he_cont : ContinuousOn e (Set.Icc a b) :=
    continuousOn_exp_I_mul_ofReal (continuousOn_const.mul hu_cont)
  have he_int : IntervalIntegrable e volume a b := he_cont.intervalIntegrable_of_Icc hab.le
  have hF_derivWithin : ∀ t ∈ Set.Icc a b, HasDerivWithinAt F (e t) (Set.Icc a b) t := by
    intro t ht
    have he_int_at : IntervalIntegrable e volume a t :=
      (he_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have : Fact (t ∈ Set.Icc a b) := ⟨ht⟩
    have he_meas : StronglyMeasurableAtFilter e (𝓝[Set.Icc a b] t) volume :=
      he_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    exact intervalIntegral.integral_hasDerivWithinAt_right he_int_at he_meas (he_cont t ht)
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    fun t ht ↦ (hF_derivWithin t ht).continuousWithinAt
  have hF_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt F (e t) t := fun t ht ↦
    (hF_derivWithin t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have h1 : IntervalIntegrable (fun t ↦ e t * ϕ t) volume a b :=
    he_int.mul_continuousOn (huIcc.symm ▸ hϕ_cont)
  have h2 : IntervalIntegrable (fun t ↦ F t * ϕ' t) volume a b :=
    hϕ'_int.continuousOn_mul (huIcc.symm ▸ hF_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hF_cont.mul hϕ_cont)
    (fun t ht ↦ (hF_deriv t ht).fun_mul (hϕ_deriv t ht))
    (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2] at hftc
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hident : ∫ t in a..b, e t * ϕ t = F b * ϕ b - ∫ t in a..b, F t * ϕ' t := by
    simp only [Pi.mul_apply] at hftc
    rw [eq_sub_of_add_eq hftc, hFa, zero_mul, sub_zero]
  have hF_bd : ∀ t ∈ Set.Icc a b, ‖F t‖ ≤ B := fun t ht ↦
    norm_integral_exp_I_mul_subinterval_le_of_monotoneOn_partition hM hab hm hlam hx0 hxM hx_mono
      hu hu'_cont hu'_ge hpart ht
  change ‖∫ t in a..b, e t * ϕ t‖ ≤ B * (‖ϕ b‖ + ∫ t in a..b, ‖ϕ' t‖)
  rw [hident]
  calc ‖F b * ϕ b - ∫ t in a..b, F t * ϕ' t‖
      ≤ ‖F b * ϕ b‖ + ‖∫ t in a..b, F t * ϕ' t‖ := norm_sub_le _ _
    _ ≤ B * ‖ϕ b‖ + ∫ t in a..b, B * ‖ϕ' t‖ := by
      gcongr
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hF_bd b ⟨hab.le, le_rfl⟩) (norm_nonneg _)
      · refine intervalIntegral.norm_integral_le_of_norm_le hab.le ?_ (hϕ'_int.norm.const_mul B)
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hF_bd t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _)
    _ = B * (‖ϕ b‖ + ∫ t in a..b, ‖ϕ' t‖) := by
      rw [intervalIntegral.integral_const_mul, mul_add]

/-- **Unit-slope partitioned amplitude-weighted Van der Corput bound**: under $|u'(t)| \ge 1$ on
$(a, b)$ and $M > 0$ monotone-derivative partition subintervals, for any $\lambda > 0$ and
continuous $\phi : \mathbb{R} \to \mathbb{C}$ on $[a, b]$ with interval-integrable derivative
$\phi'$ on $(a, b)$,
$\|\int_a^b e^{\mathrm{i} \lambda u(t)} \phi(t)\,\mathrm{d}t\| \le
  (2 M + 2) \lambda^{-1} (\|\phi(b)\| + \int_a^b \|\phi'(t)\|\,\mathrm{d}t)$. -/
theorem norm_integral_exp_I_mul_amp_le_two_mul_add_two
    {M : ℕ} (hM : 0 < M) {a b lam : ℝ} (hab : a < b) (hlam : 0 < lam)
    {u u' : ℝ → ℝ} {x : Fin (M + 1) → ℝ}
    (hx0 : x 0 = a) (hxM : x (Fin.last M) = b) (hx_mono : StrictMono x)
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Icc a b))
    (hu'_ge : ∀ t ∈ Set.Ioo a b, 1 ≤ |u' t|)
    (hpart : ∀ i : Fin M,
      MonotoneOn u' (Set.Ioo (x i.castSucc) (x i.succ)) ∨
        AntitoneOn u' (Set.Ioo (x i.castSucc) (x i.succ)))
    {ϕ ϕ' : ℝ → ℂ}
    (hϕ_cont : ContinuousOn ϕ (Set.Icc a b))
    (hϕ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt ϕ (ϕ' t) t)
    (hϕ'_int : IntervalIntegrable ϕ' volume a b) :
    ‖∫ t in a..b, Complex.exp (Complex.I * ((lam * u t : ℝ) : ℂ)) * ϕ t‖ ≤
      (2 * (M : ℝ) + 2) * lam⁻¹ * (‖ϕ b‖ + ∫ t in a..b, ‖ϕ' t‖) := by
  refine (norm_integral_exp_I_mul_amp_le_of_monotoneOn_partition hM hab zero_lt_one hlam hx0 hxM
    hx_mono hu hu'_cont hu'_ge hpart hϕ_cont hϕ_deriv hϕ'_int).trans ?_
  have hamp_nn : 0 ≤ ‖ϕ b‖ + ∫ t in a..b, ‖ϕ' t‖ :=
    add_nonneg (norm_nonneg _)
      (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ norm_nonneg _)
  have hcoef : 2 * (M : ℝ) / (lam * 1) ≤ (2 * (M : ℝ) + 2) * lam⁻¹ := by
    rw [mul_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hlam.le)
  exact mul_le_mul_of_nonneg_right hcoef hamp_nn

/-! ### Uniform stationary-phase decay for cosine-phase interval integrals -/

private lemma half_le_sqrt_two_div_two : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt zero_le_one zero_le_two]
    norm_num
  linarith

private lemma cos_or_sin_octant_props (k : ℕ) :
    ((∀ φ ∈ Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4)),
        (1 / 2 : ℝ) ≤ Real.cos φ) ∨
      (∀ φ ∈ Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4)),
        Real.cos φ ≤ -(1 / 2 : ℝ))) ∨
    ((MonotoneOn Real.sin
          (Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4))) ∨
        AntitoneOn Real.sin
          (Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4)))) ∧
      ∀ φ ∈ Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4)),
        (1 / 2 : ℝ) ≤ |Real.sin φ|) := by
  let q : ℕ := k / 4
  let r : ℕ := k % 4
  have hk_eq : k = 4 * q + r := (Nat.div_add_mod k 4).symm
  have hr_lt : r < 4 := Nat.mod_lt k (by norm_num)
  have hshift_mem : ∀ {φ : ℝ},
      φ ∈ Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4)) →
      φ - (q : ℝ) * Real.pi ∈
        Set.Icc ((r : ℝ) * (Real.pi / 4)) (((r + 1 : ℕ) : ℝ) * (Real.pi / 4)) := by
    intro φ hφ
    have hk_cast : (k : ℝ) = 4 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hk_eq
    have hk1_cast : ((k + 1 : ℕ) : ℝ) = 4 * (q : ℝ) + ((r + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h1 : (k : ℝ) * (Real.pi / 4) = (q : ℝ) * Real.pi + (r : ℝ) * (Real.pi / 4) := by
      rw [hk_cast]; ring
    have h2 : ((k + 1 : ℕ) : ℝ) * (Real.pi / 4) =
        (q : ℝ) * Real.pi + ((r + 1 : ℕ) : ℝ) * (Real.pi / 4) := by
      rw [hk1_cast]; ring
    refine ⟨?_, ?_⟩ <;> linarith [hφ.1, hφ.2, h1, h2]
  have hcos_shift : ∀ φ : ℝ, Real.cos φ = (-1 : ℝ) ^ q * Real.cos (φ - (q : ℝ) * Real.pi) := by
    intro φ
    have heq : φ = (φ - (q : ℝ) * Real.pi) + (q : ℝ) * Real.pi := by ring
    nth_rw 1 [heq]
    exact Real.cos_add_nat_mul_pi _ q
  have hsin_shift : ∀ φ : ℝ, Real.sin φ = (-1 : ℝ) ^ q * Real.sin (φ - (q : ℝ) * Real.pi) := by
    intro φ
    have heq : φ = (φ - (q : ℝ) * Real.pi) + (q : ℝ) * Real.pi := by ring
    nth_rw 1 [heq]
    exact Real.sin_add_nat_mul_pi _ q
  have hsign : (-1 : ℝ) ^ q = 1 ∨ (-1 : ℝ) ^ q = -1 := neg_one_pow_eq_or ℝ q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with hr0 | hr1 | hr2 | hr3
  · left
    have hbase : ∀ φ ∈ Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4)),
        (1 / 2 : ℝ) ≤ Real.cos (φ - (q : ℝ) * Real.pi) := by
      intro φ hφ
      have hm := hshift_mem hφ
      rw [hr0] at hm
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at hm
      have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (φ - (q : ℝ) * Real.pi) :=
        Real.antitoneOn_cos ⟨hm.1, hm.2.trans (by linarith)⟩ ⟨by linarith, by linarith⟩ hm.2
      rw [Real.cos_pi_div_four] at h1
      exact half_le_sqrt_two_div_two.trans h1
    rcases hsign with hs1 | hs2
    · left; intro φ hφ; rw [hcos_shift, hs1, one_mul]; exact hbase φ hφ
    · right; intro φ hφ; rw [hcos_shift, hs2, neg_one_mul]; linarith [hbase φ hφ]
  · right
    have hbase_mem : ∀ {φ : ℝ},
        φ ∈ Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4)) →
        φ - (q : ℝ) * Real.pi ∈ Set.Icc (Real.pi / 4) (Real.pi / 2) := by
      intro φ hφ
      have hm := hshift_mem hφ
      rw [hr1] at hm
      refine ⟨by push_cast at hm; linarith [hm.1], by push_cast at hm; linarith [hm.2]⟩
    refine ⟨?_, ?_⟩
    · rcases hsign with hs1 | hs2
      · left; intro x hx y hy hxy
        rw [hsin_shift x, hsin_shift y, hs1, one_mul, one_mul]
        have hx' := hbase_mem hx
        have hy' := hbase_mem hy
        exact Real.monotoneOn_sin ⟨by linarith [hx'.1], hx'.2⟩
          ⟨by linarith [hy'.1], hy'.2⟩ (sub_le_sub_right hxy _)
      · right; intro x hx y hy hxy
        rw [hsin_shift x, hsin_shift y, hs2, neg_one_mul, neg_one_mul]
        have hx' := hbase_mem hx
        have hy' := hbase_mem hy
        exact neg_le_neg (Real.monotoneOn_sin ⟨by linarith [hx'.1], hx'.2⟩
          ⟨by linarith [hy'.1], hy'.2⟩ (sub_le_sub_right hxy _))
    · intro φ hφ
      have hm := hbase_mem hφ
      rw [hsin_shift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h1 : Real.sin (Real.pi / 4) ≤ Real.sin (φ - (q : ℝ) * Real.pi) :=
        Real.monotoneOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith [hm.1], hm.2⟩ hm.1
      rw [Real.sin_pi_div_four] at h1
      exact (half_le_sqrt_two_div_two.trans h1).trans (le_abs_self _)
  · right
    have hbase_mem : ∀ {φ : ℝ},
        φ ∈ Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4)) →
        Real.pi - (φ - (q : ℝ) * Real.pi) ∈ Set.Icc (Real.pi / 4) (Real.pi / 2) := by
      intro φ hφ
      have hm := hshift_mem hφ
      rw [hr2] at hm
      refine ⟨by push_cast at hm; linarith [hm.2], by push_cast at hm; linarith [hm.1]⟩
    refine ⟨?_, ?_⟩
    · rcases hsign with hs1 | hs2
      · right; intro x hx y hy hxy
        rw [hsin_shift x, hsin_shift y, hs1, one_mul, one_mul,
          ← Real.sin_pi_sub (x - (q : ℝ) * Real.pi),
          ← Real.sin_pi_sub (y - (q : ℝ) * Real.pi)]
        have hx' := hbase_mem hx
        have hy' := hbase_mem hy
        exact Real.monotoneOn_sin ⟨by linarith [hy'.1], hy'.2⟩
          ⟨by linarith [hx'.1], hx'.2⟩ (by linarith)
      · left; intro x hx y hy hxy
        rw [hsin_shift x, hsin_shift y, hs2, neg_one_mul, neg_one_mul,
          ← Real.sin_pi_sub (x - (q : ℝ) * Real.pi),
          ← Real.sin_pi_sub (y - (q : ℝ) * Real.pi)]
        have hx' := hbase_mem hx
        have hy' := hbase_mem hy
        exact neg_le_neg (Real.monotoneOn_sin ⟨by linarith [hy'.1], hy'.2⟩
          ⟨by linarith [hx'.1], hx'.2⟩ (by linarith))
    · intro φ hφ
      have hm := hbase_mem hφ
      rw [hsin_shift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        ← Real.sin_pi_sub (φ - (q : ℝ) * Real.pi)]
      have h1 : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi - (φ - (q : ℝ) * Real.pi)) :=
        Real.monotoneOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith [hm.1], hm.2⟩ hm.1
      rw [Real.sin_pi_div_four] at h1
      exact (half_le_sqrt_two_div_two.trans h1).trans (le_abs_self _)
  · left
    have hbase : ∀ φ ∈ Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4)),
        Real.cos (φ - (q : ℝ) * Real.pi) ≤ -(1 / 2 : ℝ) := by
      intro φ hφ
      have hm := hshift_mem hφ
      rw [hr3] at hm
      have hpi_sub : Real.pi - (φ - (q : ℝ) * Real.pi) ∈ Set.Icc 0 (Real.pi / 4) :=
        ⟨by push_cast at hm; linarith [hm.2], by push_cast at hm; linarith [hm.1]⟩
      have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi - (φ - (q : ℝ) * Real.pi)) :=
        Real.antitoneOn_cos ⟨hpi_sub.1, hpi_sub.2.trans (by linarith)⟩
          ⟨by linarith, by linarith⟩ hpi_sub.2
      rw [Real.cos_pi_div_four, Real.cos_pi_sub] at h1
      linarith [half_le_sqrt_two_div_two]
    rcases hsign with hs1 | hs2
    · right; intro φ hφ; rw [hcos_shift, hs1, one_mul]; exact hbase φ hφ
    · left; intro φ hφ; rw [hcos_shift, hs2, neg_one_mul]; linarith [hbase φ hφ]

private lemma norm_integral_exp_I_mul_cos_octant_le
    {lam u v : ℝ} (hlam : 1 < lam) (huv : u ≤ v) (k : ℕ)
    (hsub : Set.Icc u v ⊆
      Set.Icc ((k : ℝ) * (Real.pi / 4)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 4))) :
    ‖∫ φ in u..v, Complex.exp (Complex.I * ((lam * Real.cos φ : ℝ) : ℂ))‖ ≤
      8 / Real.sqrt lam := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  rcases huv.eq_or_lt with rfl | hlt
  · simp only [intervalIntegral.integral_same, norm_zero]
    exact (div_pos (by norm_num) hsqrt_pos).le
  let F : ℝ → ℝ := fun φ ↦ lam * Real.cos φ
  let F' : ℝ → ℝ := fun φ ↦ -(lam * Real.sin φ)
  let F'' : ℝ → ℝ := fun φ ↦ -(lam * Real.cos φ)
  have hF : ∀ φ ∈ Set.Icc u v, HasDerivAt F (F' φ) φ := fun φ _ ↦ by
    simpa [F, F', mul_neg] using (Real.hasDerivAt_cos φ).const_mul lam
  have hF' : ∀ φ ∈ Set.Icc u v, HasDerivAt F' (F'' φ) φ := fun φ _ ↦
    ((Real.hasDerivAt_sin φ).const_mul lam).fun_neg
  rcases cos_or_sin_octant_props k with hcos | ⟨hsin_mono, hsin_ge⟩
  · have hcurv : (∀ φ ∈ Set.Icc u v, lam / 2 ≤ F'' φ) ∨
        (∀ φ ∈ Set.Icc u v, F'' φ ≤ -(lam / 2)) := by
      rcases hcos with hc_pos | hc_neg
      · right; intro φ hφ
        have hc := hc_pos φ (hsub hφ)
        dsimp only [F'']; nlinarith
      · left; intro φ hφ
        have hc := hc_neg φ (hsub hφ)
        dsimp only [F'']; nlinarith
    refine (norm_integral_exp_I_le_of_deriv2_ge huv (half_pos hlam_pos) hF hF' hcurv).trans_eq ?_
    rw [Real.sqrt_div hlam_pos.le]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hlne : Real.sqrt lam ≠ 0 := hsqrt_pos.ne'
    field_simp [h2ne, hlne]
    nlinarith [hsq2]
  · have hF'_cont : ContinuousOn F' (Set.Icc u v) :=
      (continuousOn_const.mul Real.continuous_sin.continuousOn).neg
    have hF'_mono : MonotoneOn F' (Set.Icc u v) ∨ AntitoneOn F' (Set.Icc u v) := by
      rcases hsin_mono with hinc | hdec
      · right; intro x hx y hy hxy
        exact neg_le_neg (mul_le_mul_of_nonneg_left (hinc (hsub hx) (hsub hy) hxy) hlam_pos.le)
      · left; intro x hx y hy hxy
        exact neg_le_neg (mul_le_mul_of_nonneg_left (hdec (hsub hx) (hsub hy) hxy) hlam_pos.le)
    have hF'_ge : ∀ φ ∈ Set.Icc u v, lam / 2 ≤ |F' φ| := fun φ hφ ↦ by
      dsimp only [F']
      rw [abs_neg, abs_mul, abs_of_pos hlam_pos]
      have hs := hsin_ge φ (hsub hφ)
      nlinarith
    have hF'_ne : ∀ φ ∈ Set.Icc u v, F' φ ≠ 0 := fun φ hφ h0 ↦ by
      have hbd := hF'_ge φ hφ
      rw [h0, abs_zero] at hbd
      linarith
    have hbd := norm_integral_exp_I_le_of_monotoneOn_deriv_sharp huv hF hF'_cont hF'_mono hF'_ne
    have hmax : 2 * max |F' u|⁻¹ |F' v|⁻¹ ≤ 4 / lam := by
      have hm_le : max |F' u|⁻¹ |F' v|⁻¹ ≤ (lam / 2)⁻¹ :=
        max_le (inv_anti₀ (half_pos hlam_pos) (hF'_ge u ⟨le_rfl, huv⟩))
          (inv_anti₀ (half_pos hlam_pos) (hF'_ge v ⟨huv, le_rfl⟩))
      calc 2 * max |F' u|⁻¹ |F' v|⁻¹ ≤ 2 * (lam / 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hm_le zero_le_two
        _ = 4 / lam := by field_simp [hlam_pos.ne']; ring
    have hsqrt_lt : Real.sqrt lam < lam := by
      have h1 : 1 < Real.sqrt lam := by
        rw [Real.lt_sqrt zero_le_one]
        linarith
      calc Real.sqrt lam = Real.sqrt lam * 1 := (mul_one _).symm
        _ < Real.sqrt lam * Real.sqrt lam := mul_lt_mul_of_pos_left h1 hsqrt_pos
        _ = lam := Real.mul_self_sqrt hlam_pos.le
    calc ‖∫ φ in u..v, Complex.exp (Complex.I * (F φ : ℂ))‖
        ≤ 4 / lam := hbd.trans hmax
      _ ≤ 4 / Real.sqrt lam := div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_lt.le
      _ ≤ 8 / Real.sqrt lam := div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le

private lemma norm_integral_exp_I_mul_cos_pos_gt_one_le
    {A B lam : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ 4 * Real.pi) (hlam : 1 < lam) :
    ‖∫ φ in A..B, Complex.exp (Complex.I * ((lam * Real.cos φ : ℝ) : ℂ))‖ ≤
      128 / Real.sqrt lam := by
  let z : ℕ → ℝ := fun k ↦ (k : ℝ) * (Real.pi / 4)
  let y : ℕ → ℝ := fun k ↦ min (max A (z k)) B
  have hz_mono : Monotone z := fun j k hjk ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) (by positivity)
  have hy_mono : Monotone y := fun j k hjk ↦
    min_le_min_right B (max_le_max_left A (hz_mono hjk))
  have hy0 : y 0 = A := by
    simp only [y, z, Nat.cast_zero, zero_mul, max_eq_left hA, min_eq_left hAB]
  have hy16 : y 16 = B := by
    have hz16 : z 16 = 4 * Real.pi := by dsimp [z]; ring
    simp only [y, hz16, max_eq_right (hAB.trans hB), min_eq_right hB]
  have hexp_cont :
      Continuous (fun φ : ℝ ↦ Complex.exp (Complex.I * ((lam * Real.cos φ : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos)))
  have hsplit : (∫ φ in A..B, Complex.exp (Complex.I * ((lam * Real.cos φ : ℝ) : ℂ))) =
      ∑ k ∈ Finset.range 16,
        ∫ φ in y k..y (k + 1), Complex.exp (Complex.I * ((lam * Real.cos φ : ℝ) : ℂ)) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := y) (n := 16)
      (f := fun φ ↦ Complex.exp (Complex.I * ((lam * Real.cos φ : ℝ) : ℂ))) (μ := volume)
      fun k _ ↦ hexp_cont.intervalIntegrable _ _
    rw [hy0, hy16] at hsum
    exact hsum.symm
  have hpiece : ∀ k ∈ Finset.range 16,
      ‖∫ φ in y k..y (k + 1), Complex.exp (Complex.I * ((lam * Real.cos φ : ℝ) : ℂ))‖ ≤
        8 / Real.sqrt lam := by
    intro k _
    have hle : y k ≤ y (k + 1) := hy_mono (Nat.le_succ k)
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same, norm_zero]
      have hpos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr (zero_lt_one.trans hlam)
      exact (div_pos (by norm_num) hpos).le
    · have hzk_le_B : z k ≤ B := by
        by_contra hnot
        push Not at hnot
        have hz_le : z k ≤ z (k + 1) := hz_mono (Nat.le_succ k)
        have h1 : y k = B := min_eq_right (hnot.le.trans (le_max_right A (z k)))
        have h2 : y (k + 1) = B :=
          min_eq_right ((hnot.trans_le hz_le).le.trans (le_max_right A (z (k + 1))))
        exact hlt.ne (h1.trans h2.symm)
      have hA_le_zk1 : A ≤ z (k + 1) := by
        by_contra hnot
        push Not at hnot
        have hz_le : z k ≤ z (k + 1) := hz_mono (Nat.le_succ k)
        have h1 : y k = min A B := by dsimp [y]; rw [max_eq_left (hz_le.trans_lt hnot).le]
        have h2 : y (k + 1) = min A B := by dsimp [y]; rw [max_eq_left hnot.le]
        exact hlt.ne (h1.trans h2.symm)
      have hsub : Set.Icc (y k) (y (k + 1)) ⊆ Set.Icc (z k) (z (k + 1)) := by
        refine Set.Icc_subset_Icc ?_ ?_
        · exact le_min (le_max_right A (z k)) hzk_le_B
        · exact (min_le_left _ B).trans (max_le hA_le_zk1 le_rfl)
      exact norm_integral_exp_I_mul_cos_octant_le hlam hle k hsub
  rw [hsplit]
  calc ‖∑ k ∈ Finset.range 16,
          ∫ φ in y k..y (k + 1), Complex.exp (Complex.I * ((lam * Real.cos φ : ℝ) : ℂ))‖
      ≤ ∑ k ∈ Finset.range 16,
          ‖∫ φ in y k..y (k + 1), Complex.exp (Complex.I * ((lam * Real.cos φ : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range 16, 8 / Real.sqrt lam := Finset.sum_le_sum hpiece
    _ = 128 / Real.sqrt lam := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- **Explicit uniform stationary-phase bound for cosine-phase interval integrals**: for any
interval $[a, b]$ of length $0 \le b - a \le 2\pi$, phase shift $\beta \in \mathbb{R}$, and nonzero
frequency $\xi \in \mathbb{R} \setminus \{0\}$,
$\|\int_a^b e^{\mathrm{i} \xi \cos(\theta - \beta)}\,\mathrm{d}\theta\| \le 128 |\xi|^{-1/2}$. -/
theorem norm_integral_exp_I_mul_cos_le
    {a b β ξ : ℝ} (hab0 : 0 ≤ b - a) (hab2 : b - a ≤ 2 * Real.pi) (hξ : ξ ≠ 0) :
    ‖∫ θ in a..b, Complex.exp (Complex.I * ((ξ * Real.cos (θ - β) : ℝ) : ℂ))‖ ≤
      128 * |ξ| ^ (-(1 / 2 : ℝ)) := by
  have hab : a ≤ b := sub_nonneg.mp hab0
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  rcases le_or_gt |ξ| 1 with hξ_le | hξ_gt
  · have htriv : ‖∫ θ in a..b, Complex.exp (Complex.I * ((ξ * Real.cos (θ - β) : ℝ) : ℂ))‖ ≤
        b - a := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := a) (b := b)
        (f := fun θ ↦ Complex.exp (Complex.I * ((ξ * Real.cos (θ - β) : ℝ) : ℂ)))
        fun θ _ ↦ le_of_eq (norm_exp_I_mul_ofReal_eq_one _)
      rwa [one_mul, abs_of_nonneg hab0] at hbd
    have h2pi_le : 2 * Real.pi ≤ 128 := by linarith [Real.pi_le_four]
    have hrpow_ge : 1 ≤ |ξ| ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hξ_pos hξ_le (by norm_num)
    calc ‖∫ θ in a..b, Complex.exp (Complex.I * ((ξ * Real.cos (θ - β) : ℝ) : ℂ))‖
        ≤ b - a := htriv
      _ ≤ 2 * Real.pi := hab2
      _ ≤ 128 := h2pi_le
      _ = 128 * 1 := (mul_one 128).symm
      _ ≤ 128 * |ξ| ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)
  · have hshift1 : (∫ θ in a..b, Complex.exp (Complex.I * ((ξ * Real.cos (θ - β) : ℝ) : ℂ))) =
        ∫ φ in (a - β)..(b - β), Complex.exp (Complex.I * ((ξ * Real.cos φ : ℝ) : ℂ)) :=
      intervalIntegral.integral_comp_sub_right
        (fun φ ↦ Complex.exp (Complex.I * ((ξ * Real.cos φ : ℝ) : ℂ))) β
    let n : ℤ := ⌊(a - β) / (2 * Real.pi)⌋
    let A : ℝ := (a - β) - (n : ℝ) * (2 * Real.pi)
    let B : ℝ := (b - β) - (n : ℝ) * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have hA_nn : 0 ≤ A := by
      have hfl : (n : ℝ) ≤ (a - β) / (2 * Real.pi) := Int.floor_le _
      have hmul : (n : ℝ) * (2 * Real.pi) ≤ a - β := (le_div_iff₀ h2pi_pos).mp hfl
      dsimp [A]; linarith
    have hA_lt : A < 2 * Real.pi := by
      have hlt : (a - β) / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul : a - β < ((n : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hlt
      dsimp [A]; linarith
    have hAB : A ≤ B := by dsimp [A, B]; linarith
    have hB_le : B ≤ 4 * Real.pi := by dsimp [A, B] at *; linarith
    have hshift2 : (∫ φ in (a - β)..(b - β),
          Complex.exp (Complex.I * ((ξ * Real.cos φ : ℝ) : ℂ))) =
        ∫ φ in A..B, Complex.exp (Complex.I * ((ξ * Real.cos φ : ℝ) : ℂ)) := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun φ ↦ Complex.exp (Complex.I * ((ξ * Real.cos φ : ℝ) : ℂ))) ((n : ℝ) * (2 * Real.pi))
        (a := a - β) (b := b - β)
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      simp only [Real.cos_sub_int_mul_two_pi]
    have hnorm_abs : ‖∫ φ in A..B, Complex.exp (Complex.I * ((ξ * Real.cos φ : ℝ) : ℂ))‖ =
        ‖∫ φ in A..B, Complex.exp (Complex.I * ((|ξ| * Real.cos φ : ℝ) : ℂ))‖ := by
      rcases le_or_gt 0 ξ with hξ_nn | hξ_neg
      · rw [abs_of_nonneg hξ_nn]
      · rw [abs_of_neg hξ_neg]
        have heq : (∫ φ in A..B, Complex.exp (Complex.I * (((-ξ) * Real.cos φ : ℝ) : ℂ))) =
            starRingEnd ℂ (∫ φ in A..B, Complex.exp (Complex.I * ((ξ * Real.cos φ : ℝ) : ℂ))) := by
          rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hAB,
            ← integral_conj]
          congr 1
          ext φ
          rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
          simp [neg_mul]
        rw [heq, Complex.norm_conj]
    rw [hshift1, hshift2, hnorm_abs]
    refine (norm_integral_exp_I_mul_cos_pos_gt_one_le hA_nn hAB hB_le hξ_gt).trans_eq ?_
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hξ_pos.le]

/-- **Uniform stationary-phase $O(|\xi|^{-1/2})$ decay of cosine-phase interval integrals**: there
exists a universal constant $C > 0$ such that for all $a, b, \beta, \xi \in \mathbb{R}$ with
$0 \le b - a \le 2\pi$ and $\xi \ne 0$,
$\|\int_a^b e^{\mathrm{i} \xi \cos(\theta - \beta)}\,\mathrm{d}\theta\| \le C |\xi|^{-1/2}$. -/
theorem exists_norm_integral_exp_I_mul_cos_le :
    ∃ C > 0, ∀ (a b β ξ : ℝ), 0 ≤ b - a → b - a ≤ 2 * Real.pi → ξ ≠ 0 →
      ‖∫ θ in a..b, Complex.exp (Complex.I * ((ξ * Real.cos (θ - β) : ℝ) : ℂ))‖ ≤
        C * |ξ| ^ (-(1 / 2 : ℝ)) :=
  ⟨128, by norm_num, fun _ _ _ _ hab0 hab2 hξ ↦ norm_integral_exp_I_mul_cos_le hab0 hab2 hξ⟩

/-! ### Intended-domain positive and sharpness witnesses -/

/-- **Two-branch oscillatory phase witness**: for the smooth phase $u(t) = 2 t + \sin t$ on
$[0, 2\pi]$, whose derivative $u'(t) = 2 + \cos t \ge 1$ is antitone on $(0, \pi)$ and monotone on
$(\pi, 2\pi)$ ($M = 2$ branches, $m = 1$), the partitioned first-derivative Van der Corput bound
gives $\|\int_0^{2\pi} e^{\mathrm{i} \lambda (2 t + \sin t)}\,\mathrm{d}t\| \le 4 / \lambda$ for
every $\lambda > 0$. -/
theorem norm_integral_exp_I_mul_two_mul_add_sin_le {lam : ℝ} (hlam : 0 < lam) :
    ‖∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((lam * (2 * t + Real.sin t) : ℝ) : ℂ))‖ ≤
      4 / lam := by
  let x : Fin 3 → ℝ := fun i ↦ ((i : ℕ) : ℝ) * Real.pi
  have hx0 : x 0 = 0 := by simp [x]
  have hx2 : x (Fin.last 2) = 2 * Real.pi := by simp [x, Fin.last]
  have hx_mono : StrictMono x := fun i j hij ↦
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos
  have hu : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ 2 * s + Real.sin s) (2 + Real.cos t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℝ)
    exact h1.fun_add (Real.hasDerivAt_sin t)
  have hu'_cont : ContinuousOn (fun t ↦ 2 + Real.cos t) (Set.Icc 0 (2 * Real.pi)) :=
    continuousOn_const.add Real.continuous_cos.continuousOn
  have hu'_ge : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), 1 ≤ |2 + Real.cos t| := fun t _ ↦ by
    have hc : -1 ≤ Real.cos t := Real.neg_one_le_cos t
    exact (by linarith : (1 : ℝ) ≤ 2 + Real.cos t).trans (le_abs_self _)
  have hpart : ∀ i : Fin 2,
      MonotoneOn (fun t ↦ 2 + Real.cos t) (Set.Ioo (x i.castSucc) (x i.succ)) ∨
        AntitoneOn (fun t ↦ 2 + Real.cos t) (Set.Ioo (x i.castSucc) (x i.succ)) := by
    intro i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · right
      intro s hs t ht hst
      have hx0' : x (Fin.castSucc 0) = 0 := by simp [x]
      have hx1' : x (Fin.succ 0) = Real.pi := by simp [x]
      rw [hx0', hx1'] at hs ht
      dsimp only
      linarith [Real.antitoneOn_cos (Set.Ioo_subset_Icc_self hs)
        (Set.Ioo_subset_Icc_self ht) hst]
    · left
      intro s hs t ht hst
      have hx1 : x (Fin.castSucc 1) = Real.pi := by simp [x]
      have hx2' : x (Fin.succ 1) = 2 * Real.pi := by simp [x]
      rw [hx1, hx2'] at hs ht
      have hs' : s - Real.pi ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht' : t - Real.pi ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hanti := Real.antitoneOn_cos hs' ht' (sub_le_sub_right hst Real.pi)
      have hcs : Real.cos (s - Real.pi) = -Real.cos s := Real.cos_sub_pi s
      have hct : Real.cos (t - Real.pi) = -Real.cos t := Real.cos_sub_pi t
      dsimp only
      linarith
  have hbd := norm_integral_exp_I_mul_le_of_monotoneOn_partition
    (M := 2) zero_lt_two Real.two_pi_pos zero_lt_one hlam hx0 hx2 hx_mono hu hu'_cont hu'_ge hpart
  refine hbd.trans_eq ?_
  ring

/-- **Zero-phase sharpness witness**: for the stationary phase $u = 0$ on $[0, 1]$ (where
$|u'| = 0$), $\|\int_0^1 e^{\mathrm{i} (\lambda \cdot 0)}\,\mathrm{d}t\| = 1$ for every
$\lambda \in \mathbb{R}$. -/
theorem norm_integral_exp_I_mul_zero_eq_one (lam : ℝ) :
    ‖∫ _ in (0 : ℝ)..1, Complex.exp (Complex.I * ((lam * (0 : ℝ) : ℝ) : ℂ))‖ = 1 := by
  simp [intervalIntegral.integral_const]

/-- **Failure of $O(\lambda^{-1})$ decay without nonvanishing derivative**: for the zero phase on
$[0, 1]$, there is no constant $C \in \mathbb{R}$ bounding
$\|\int_0^1 e^{\mathrm{i} (\lambda \cdot 0)}\,\mathrm{d}t\| \le C / \lambda$ for all
$\lambda > 0$. -/
theorem not_exists_norm_integral_exp_I_mul_zero_le_div :
    ¬ ∃ C : ℝ, ∀ lam : ℝ, 0 < lam →
      ‖∫ _ in (0 : ℝ)..1, Complex.exp (Complex.I * ((lam * (0 : ℝ) : ℝ) : ℂ))‖ ≤ C / lam := by
  rintro ⟨C, hC⟩
  let lam : ℝ := max C 0 + 1
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hbd := hC lam hlam_pos
  rw [norm_integral_exp_I_mul_zero_eq_one, le_div_iff₀ hlam_pos, one_mul] at hbd
  have hgt : C < lam := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  linarith

end PaperLib.MeasureTheory
