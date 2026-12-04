module

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.DirichletTruncation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Compact Embedding and Weak-Strong Subsequence Extraction for $\mathbb{H}(\Omega)$

Building on `PaperLib.Analysis.PDE.LogarithmicLaplacian.DirichletTruncation`, this module proves
that the canonical inclusion `toL2CLM : LogDirichletSpace E Ω hΩ →L[ℝ] Lp ℝ 2 volume` is a compact
linear operator (Correa–De Pablo *J. Math. Anal. Appl.* 461 (2018), Theorem 2.1; Laptev–Weth
*Anal. Math. Phys.* 11 (2021), Corollary 2.3), via radial Lipschitz kernel averaging and
Arzelà–Ascoli, and derives simultaneous weak-$\mathbb{H}(\Omega)$ and strong-$L^2(E)$ subsequence
extraction on bounded sequences.

## Main declarations

* `PaperLib.PDE.LogDirichletSpace.isCompactOperator_toL2CLM`.
* `PaperLib.PDE.LogDirichletSpace.exists_subseq_weak_and_L2_tendsto`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise Real

/-! ### 1. Smoothed Near-Field Kernel -/

section SmoothKernel

private lemma abs_pow_sub_pow_le_two (d : ℕ) {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hb0 : 0 ≤ b) (hb2 : b ≤ 2) :
    |a ^ d - b ^ d| ≤ (d : ℝ) * (2 : ℝ) ^ d * |a - b| := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : a ^ (d + 1) - b ^ (d + 1) = a * (a ^ d - b ^ d) + (a - b) * b ^ d := by ring
    have hb_pow : |b ^ d| ≤ (2 : ℝ) ^ d := by
      rw [abs_of_nonneg (pow_nonneg hb0 d)]
      exact pow_le_pow_left₀ hb0 hb2 d
    calc |a ^ (d + 1) - b ^ (d + 1)|
        ≤ |a * (a ^ d - b ^ d)| + |(a - b) * b ^ d| := by rw [hsplit]; exact abs_add_le _ _
      _ = |a| * |a ^ d - b ^ d| + |a - b| * |b ^ d| := by rw [abs_mul, abs_mul]
      _ ≤ 2 * ((d : ℝ) * (2 : ℝ) ^ d * |a - b|) + |a - b| * (2 : ℝ) ^ d := by
          gcongr
          rw [abs_of_nonneg ha0]; exact ha2
      _ ≤ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) * |a - b| := by
          push_cast; rw [pow_succ]
          have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ d * |a - b| := by positivity
          nlinarith

private def smoothNearKernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ) (z : E) : ℝ :=
  (((min 2 (max ‖z‖ ((1 / 2 : ℝ) ^ (K + 1)))) ^ Module.finrank ℝ E)⁻¹) *
    min 1 (max 0 (2 - 2 * ‖z‖))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma smoothNearKernel_nonneg (K : ℕ) (z : E) : 0 ≤ smoothNearKernel E K z := by
  unfold smoothNearKernel
  refine mul_nonneg (inv_nonneg.mpr (pow_nonneg ?_ _)) (le_min zero_le_one (le_max_left 0 _))
  exact le_min (by norm_num) ((by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1)).trans
    (le_max_right _ _))

private lemma smoothNearKernel_le_bound (K : ℕ) (z : E) :
    smoothNearKernel E K z ≤ (2 : ℝ) ^ ((K + 1) * Module.finrank ℝ E) := by
  unfold smoothNearKernel
  have ha : (1 / 2 : ℝ) ^ (K + 1) ≤ min 2 (max ‖z‖ ((1 / 2 : ℝ) ^ (K + 1))) :=
    le_min ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)) (le_max_right _ _)
  have h1 : (((min 2 (max ‖z‖ ((1 / 2 : ℝ) ^ (K + 1)))) ^ Module.finrank ℝ E)⁻¹) ≤
      (2 : ℝ) ^ ((K + 1) * Module.finrank ℝ E) := by
    calc (((min 2 (max ‖z‖ ((1 / 2 : ℝ) ^ (K + 1)))) ^ Module.finrank ℝ E)⁻¹)
        ≤ (((1 / 2 : ℝ) ^ (K + 1)) ^ Module.finrank ℝ E)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ha _)
      _ = (2 : ℝ) ^ ((K + 1) * Module.finrank ℝ E) := by
          rw [← pow_mul, one_div, inv_pow, inv_inv]
  have h2 : min 1 (max 0 (2 - 2 * ‖z‖)) ≤ 1 := min_le_left 1 _
  have h2_nn : 0 ≤ min 1 (max 0 (2 - 2 * ‖z‖)) := le_min zero_le_one (le_max_left 0 _)
  have hp : (0 : ℝ) < (2 : ℝ) ^ ((K + 1) * Module.finrank ℝ E) := by positivity
  nlinarith

private lemma smoothNearKernel_eq_zero_of_one_le {K : ℕ} {z : E} (hz : 1 ≤ ‖z‖) :
    smoothNearKernel E K z = 0 := by
  unfold smoothNearKernel
  rw [max_eq_left (by linarith : 2 - 2 * ‖z‖ ≤ 0), min_eq_right zero_le_one, mul_zero]

private lemma smoothNearKernel_le_logNearKernel [FiniteDimensional ℝ E] {K : ℕ} {z : E}
    (hz : z ≠ 0) :
    smoothNearKernel E K z ≤ logNearKernel E z := by
  by_cases hz1 : ‖z‖ < 1
  · unfold smoothNearKernel
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hdim : 0 < Module.finrank ℝ E :=
      have : Nontrivial E := ⟨⟨z, 0, hz⟩⟩
      Module.finrank_pos
    rw [logNearKernel_def]
    simp only [hdim, hpos, hz1, and_self, ↓reduceIte]
    have hmin : min 2 (max ‖z‖ ((1 / 2 : ℝ) ^ (K + 1))) = max ‖z‖ ((1 / 2 : ℝ) ^ (K + 1)) :=
      min_eq_right (max_le (by linarith)
        ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)))
    rw [hmin]
    have h1 : ((max ‖z‖ ((1 / 2 : ℝ) ^ (K + 1)) ^ Module.finrank ℝ E)⁻¹) ≤
        (‖z‖ ^ Module.finrank ℝ E)⁻¹ :=
      inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le (le_max_left _ _) _)
    exact (mul_le_of_le_one_right (by positivity) (min_le_left 1 _)).trans h1
  · rw [smoothNearKernel_eq_zero_of_one_le (not_lt.mp hz1), logNearKernel_def]
    simp [hz1]

private lemma smoothNearKernel_eq_logNearKernel_on_half_annulus [FiniteDimensional ℝ E]
    {K : ℕ} {z : E}
    (hz : z ∈ ball (0 : E) (1 / 2) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 1))) :
    smoothNearKernel E K z = logNearKernel E z := by
  have hup : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz.1
  have hlow : (1 / 2 : ℝ) ^ (K + 1) ≤ ‖z‖ := not_lt.mp (mem_ball_zero_iff.not.mp hz.2)
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hlow
  have hdim : 0 < Module.finrank ℝ E :=
    have : Nontrivial E := ⟨⟨z, 0, norm_pos_iff.mp hz_pos⟩⟩
    Module.finrank_pos
  have hz1 : ‖z‖ < 1 := by linarith
  unfold smoothNearKernel
  rw [logNearKernel_def]
  simp only [hdim, hz_pos, hz1, and_self, ↓reduceIte]
  rw [max_eq_left hlow, min_eq_right (by linarith), max_eq_right (by linarith),
    min_eq_left (by linarith), mul_one]

variable (E) in
private lemma exists_lipschitzWith_smoothNearKernel (K : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (smoothNearKernel E K) := by
  let d := Module.finrank ℝ E
  let a : ℝ := (1 / 2 : ℝ) ^ (K + 1)
  have ha_pos : 0 < a := by positivity
  have ha_le2 : a ≤ 2 := (pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)
  let C₁ : ℝ := (d : ℝ) * (2 : ℝ) ^ d / (a ^ d * a ^ d)
  let B₁ : ℝ := (a ^ d)⁻¹
  refine ⟨⟨C₁ + 2 * B₁, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  let tx := min 2 (max ‖x‖ a)
  let ty := min 2 (max ‖y‖ a)
  have htx_a : a ≤ tx := le_min ha_le2 (le_max_right _ _)
  have hty_a : a ≤ ty := le_min ha_le2 (le_max_right _ _)
  have htx_pos : 0 < tx := lt_of_lt_of_le ha_pos htx_a
  have hty_pos : 0 < ty := lt_of_lt_of_le ha_pos hty_a
  have hlip_norm : LipschitzWith 1 (fun z : E ↦ ‖z‖) :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le z₁ z₂
  have ht_diff : |tx - ty| ≤ dist x y := by
    have hlip : LipschitzWith 1 (fun z : E ↦ min 2 (max ‖z‖ a)) := by
      have hm1 : max (1 : ℝ≥0) 0 = 1 := max_eq_left zero_le
      have hm0 : max (0 : ℝ≥0) 1 = 1 := max_eq_right zero_le
      have h := (LipschitzWith.const 2).min (hlip_norm.max (LipschitzWith.const a))
      rwa [hm1, hm0] at h
    simpa [tx, ty, Real.dist_eq] using hlip.dist_le_mul x y
  let gx := min 1 (max 0 (2 - 2 * ‖x‖))
  let gy := min 1 (max 0 (2 - 2 * ‖y‖))
  have hg_diff : |gx - gy| ≤ 2 * dist x y := by
    have hlip2 : LipschitzWith 2 (fun z : E ↦ 2 - 2 * ‖z‖) := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      have hd := abs_norm_sub_norm_le z₁ z₂
      rw [← dist_eq_norm] at hd
      rw [Real.dist_eq]
      calc |(2 - 2 * ‖z₁‖) - (2 - 2 * ‖z₂‖)| = 2 * |‖z₁‖ - ‖z₂‖| := by
            rw [show (2 - 2 * ‖z₁‖) - (2 - 2 * ‖z₂‖) = -2 * (‖z₁‖ - ‖z₂‖) by ring,
              abs_mul, abs_neg, abs_of_pos two_pos]
        _ ≤ ((2 : ℝ≥0) : ℝ) * dist z₁ z₂ := by push_cast; linarith
    have hlip : LipschitzWith 2 (fun z : E ↦ min 1 (max 0 (2 - 2 * ‖z‖))) := by
      have hm2 : max (0 : ℝ≥0) 2 = 2 := max_eq_right zero_le
      have h := (LipschitzWith.const 1).min ((LipschitzWith.const 0).max hlip2)
      rwa [hm2, hm2] at h
    simpa [gx, gy, Real.dist_eq] using hlip.dist_le_mul x y
  have hinv_diff : |(tx ^ d)⁻¹ - (ty ^ d)⁻¹| ≤ C₁ * dist x y := by
    have hsub : (tx ^ d)⁻¹ - (ty ^ d)⁻¹ = (ty ^ d - tx ^ d) / (tx ^ d * ty ^ d) :=
      inv_sub_inv (pow_ne_zero d htx_pos.ne') (pow_ne_zero d hty_pos.ne')
    rw [hsub, abs_div, abs_sub_comm, abs_of_pos (mul_pos (pow_pos htx_pos d) (pow_pos hty_pos d))]
    have hnum := abs_pow_sub_pow_le_two d htx_pos.le (min_le_left _ _) hty_pos.le (min_le_left _ _)
    have hden : a ^ d * a ^ d ≤ tx ^ d * ty ^ d :=
      mul_le_mul (pow_le_pow_left₀ ha_pos.le htx_a d) (pow_le_pow_left₀ ha_pos.le hty_a d)
        (by positivity) (by positivity)
    calc |tx ^ d - ty ^ d| / (tx ^ d * ty ^ d)
        ≤ ((d : ℝ) * (2 : ℝ) ^ d * |tx - ty|) / (a ^ d * a ^ d) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = C₁ * |tx - ty| := by dsimp [C₁]; ring
      _ ≤ C₁ * dist x y := mul_le_mul_of_nonneg_left ht_diff (by positivity)
  have hgx_le : |gx| ≤ 1 := by
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left 0 _))]; exact min_le_left 1 _
  have hty_inv : |(ty ^ d)⁻¹| ≤ B₁ := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hty_pos d))]
    exact inv_anti₀ (pow_pos ha_pos d) (pow_le_pow_left₀ ha_pos.le hty_a d)
  rw [Real.dist_eq]
  change |(tx ^ d)⁻¹ * gx - (ty ^ d)⁻¹ * gy| ≤ (C₁ + 2 * B₁) * dist x y
  calc |(tx ^ d)⁻¹ * gx - (ty ^ d)⁻¹ * gy|
      = |((tx ^ d)⁻¹ - (ty ^ d)⁻¹) * gx + (ty ^ d)⁻¹ * (gx - gy)| := by ring_nf
    _ ≤ |((tx ^ d)⁻¹ - (ty ^ d)⁻¹) * gx| + |(ty ^ d)⁻¹ * (gx - gy)| := abs_add_le _ _
    _ = |(tx ^ d)⁻¹ - (ty ^ d)⁻¹| * |gx| + |(ty ^ d)⁻¹| * |gx - gy| := by rw [abs_mul, abs_mul]
    _ ≤ (C₁ * dist x y) * 1 + B₁ * (2 * dist x y) := by gcongr
    _ = (C₁ + 2 * B₁) * dist x y := by ring

end SmoothKernel

namespace LogDirichletSpace

section DyadicLowerBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma finrank_pos [Nontrivial E] : 1 ≤ Module.finrank ℝ E :=
  Nat.succ_le_of_lt Module.finrank_pos

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma dyadic_shell_eq_smul_unit (j : ℕ) :
    ball (0 : E) ((1 / 2 : ℝ) ^ j) \ ball (0 : E) ((1 / 2 : ℝ) ^ (j + 1)) =
      ((1 / 2 : ℝ) ^ j) • (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) := by
  have hr : 0 < (1 / 2 : ℝ) ^ j := by positivity
  ext x
  simp only [Set.mem_sdiff, mem_ball_zero_iff, not_lt, mem_smul_set_iff_inv_smul_mem₀ hr.ne',
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(inv_mul_lt_iff₀ hr).mpr (by linarith), ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith [(inv_mul_lt_iff₀ hr).mp h1], ?_⟩⟩
  · rw [le_inv_mul_iff₀ hr]; simpa [pow_succ, mul_comm] using h2
  · rw [le_inv_mul_iff₀ hr] at h2; simpa [pow_succ, mul_comm] using h2

theorem volume_unitShell_pos [Nontrivial E] :
    0 < volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) := by
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E (c := (3 / 4 : ℝ)) (by norm_num)
  have hsmall : ball e₀ (1 / 8) ⊆ ball (0 : E) 1 \ ball (0 : E) (1 / 2) := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    refine ⟨mem_ball_zero_iff.mpr ?_, fun hmem ↦ ?_⟩
    · calc ‖y‖ = ‖(y - e₀) + e₀‖ := by abel_nf
        _ ≤ ‖y - e₀‖ + ‖e₀‖ := norm_add_le _ _
        _ < 1 / 8 + 3 / 4 := by linarith
        _ < 1 := by norm_num
    · rw [mem_ball_zero_iff] at hmem
      have : ‖e₀‖ ≤ ‖y - e₀‖ + ‖y‖ := by
        calc ‖e₀‖ = ‖(e₀ - y) + y‖ := by abel_nf
          _ ≤ ‖e₀ - y‖ + ‖y‖ := norm_add_le _ _
          _ = ‖y - e₀‖ + ‖y‖ := by rw [norm_sub_rev]
      linarith
  exact ENNReal.toReal_pos
    ((measure_ball_pos volume e₀ (by norm_num)).trans_le (measure_mono hsmall)).ne'
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne

theorem integrableOn_logNearKernel_shell (j : ℕ) :
    IntegrableOn (logNearKernel E)
      (ball (0 : E) ((1 / 2 : ℝ) ^ j) \ ball (0 : E) ((1 / 2 : ℝ) ^ (j + 1))) volume := by
  let S := ball (0 : E) ((1 / 2 : ℝ) ^ j) \ ball (0 : E) ((1 / 2 : ℝ) ^ (j + 1))
  have hmS : MeasurableSet S := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hfin : volume S < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  refine IntegrableOn.of_bound hfin measurable_logNearKernel.aestronglyMeasurable
    ((2 : ℝ) ^ ((j + 1) * Module.finrank ℝ E)) ?_
  filter_upwards [ae_restrict_mem hmS] with z hz
  have hz1 : ‖z‖ < 1 :=
    (mem_ball_zero_iff.mp hz.1).trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  have hlow : (1 / 2 : ℝ) ^ (j + 1) ≤ ‖z‖ := not_lt.mp (mem_ball_zero_iff.not.mp hz.2)
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hlow
  have hdim : 0 < Module.finrank ℝ E :=
    have : Nontrivial E := ⟨⟨z, 0, norm_pos_iff.mp hz_pos⟩⟩
    Module.finrank_pos
  rw [Real.norm_eq_abs, abs_of_nonneg (logNearKernel_nonneg z), logNearKernel_def]
  simp only [hdim, hz_pos, hz1, and_self, ↓reduceIte]
  calc (‖z‖ ^ Module.finrank ℝ E)⁻¹
      ≤ (((1 / 2 : ℝ) ^ (j + 1)) ^ Module.finrank ℝ E)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlow _)
    _ = (2 : ℝ) ^ ((j + 1) * Module.finrank ℝ E) := by
        rw [← pow_mul, one_div, inv_pow, inv_inv]

theorem integral_logNearKernel_shell_ge (j : ℕ) :
    volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) ≤
      ∫ z in ball (0 : E) ((1 / 2 : ℝ) ^ j) \ ball (0 : E) ((1 / 2 : ℝ) ^ (j + 1)),
        logNearKernel E z := by
  let B := ball (0 : E) ((1 / 2 : ℝ) ^ j) \ ball (0 : E) ((1 / 2 : ℝ) ^ (j + 1))
  have hmB : MeasurableSet B := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hconst : ∫ _ in B, ((2 : ℝ) ^ j) ^ Module.finrank ℝ E ≤
      ∫ z in B, logNearKernel E z := by
    refine setIntegral_mono_on
      (integrableOn_const (((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne))
      (integrableOn_logNearKernel_shell j) hmB fun z hz ↦ ?_
    have hz_up : ‖z‖ < (1 / 2 : ℝ) ^ j := mem_ball_zero_iff.mp hz.1
    have hz1 : ‖z‖ < 1 := hz_up.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    have hz_pos : 0 < ‖z‖ :=
      lt_of_lt_of_le (by positivity) (not_lt.mp (mem_ball_zero_iff.not.mp hz.2))
    have hdim : 0 < Module.finrank ℝ E :=
      have : Nontrivial E := ⟨⟨z, 0, norm_pos_iff.mp hz_pos⟩⟩
      Module.finrank_pos
    rw [logNearKernel_def]
    simp only [hdim, hz_pos, hz1, and_self, ↓reduceIte]
    calc ((2 : ℝ) ^ j) ^ Module.finrank ℝ E
        = (((1 / 2 : ℝ) ^ j) ^ Module.finrank ℝ E)⁻¹ := by rw [one_div, inv_pow, inv_pow, inv_inv]
      _ ≤ (‖z‖ ^ Module.finrank ℝ E)⁻¹ :=
          inv_anti₀ (pow_pos hz_pos _) (pow_le_pow_left₀ hz_pos.le hz_up.le _)
  rw [setIntegral_const, smul_eq_mul] at hconst
  have hvolB : volume.real B =
      (((1 / 2 : ℝ) ^ j) ^ Module.finrank ℝ E) *
        volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) := by
    dsimp [B]
    rw [dyadic_shell_eq_smul_unit, measureReal_def, Measure.addHaar_smul,
      abs_of_pos (by positivity : (0 : ℝ) < ((1 / 2 : ℝ) ^ j) ^ Module.finrank ℝ E),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]
  rw [hvolB] at hconst
  have hprod : ((1 / 2 : ℝ) ^ j) ^ Module.finrank ℝ E * ((2 : ℝ) ^ j) ^ Module.finrank ℝ E = 1 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have hcancel : (((1 / 2 : ℝ) ^ j) ^ Module.finrank ℝ E) *
      volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) *
      ((2 : ℝ) ^ j) ^ Module.finrank ℝ E =
      volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) := by
    calc (((1 / 2 : ℝ) ^ j) ^ Module.finrank ℝ E) *
          volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) *
          ((2 : ℝ) ^ j) ^ Module.finrank ℝ E
        = (((1 / 2 : ℝ) ^ j) ^ Module.finrank ℝ E * ((2 : ℝ) ^ j) ^ Module.finrank ℝ E) *
            volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) := by ring
      _ = volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) := by rw [hprod, one_mul]
  rwa [hcancel] at hconst

theorem integrableOn_logNearKernel_annulus {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (logNearKernel E) (ball (0 : E) b \ ball (0 : E) a) volume := by
  let S := ball (0 : E) b \ ball (0 : E) a
  have hmS : MeasurableSet S := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hfin : volume S < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  refine IntegrableOn.of_bound hfin measurable_logNearKernel.aestronglyMeasurable
    ((a ^ Module.finrank ℝ E)⁻¹) ?_
  filter_upwards [ae_restrict_mem hmS] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (logNearKernel_nonneg z), logNearKernel_def]
  split_ifs with hz1
  · have hlow : a ≤ ‖z‖ := not_lt.mp (mem_ball_zero_iff.not.mp hz.2)
    exact inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le hlow _)
  · positivity

private lemma integral_logNearKernel_half_annulus_ge (K : ℕ) :
    (K : ℝ) * volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) ≤
      ∫ z in ball (0 : E) (1 / 2) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 1)),
        logNearKernel E z := by
  induction K with
  | zero => simp
  | succ K ih =>
    let A := ball (0 : E) (1 / 2) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 1))
    let B := ball (0 : E) ((1 / 2 : ℝ) ^ (K + 1)) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 2))
    have hAB : ball (0 : E) (1 / 2) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 2)) = A ∪ B := by
      ext z; simp only [A, B, Set.mem_sdiff, mem_union, mem_ball_zero_iff, not_lt]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
      · by_cases hK : (1 / 2 : ℝ) ^ (K + 1) ≤ ‖z‖
        · exact Or.inl ⟨h1, hK⟩
        · exact Or.inr ⟨lt_of_not_ge hK, h2⟩
      · rintro (⟨h1, hK⟩ | ⟨hK, h2⟩)
        · exact ⟨h1, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)).trans hK⟩
        · refine ⟨hK.trans_le ?_, h2⟩
          simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            (Nat.succ_pos K)
    have hdisj : Disjoint A B := disjoint_left.mpr fun _ hzA hzB ↦ hzA.2 hzB.1
    have hmB : MeasurableSet B := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    rw [hAB, setIntegral_union hdisj hmB (integrableOn_logNearKernel_annulus (by positivity))
      (integrableOn_logNearKernel_shell (K + 1))]
    have hB := integral_logNearKernel_shell_ge (E := E) (K + 1)
    push_cast; linarith

end DyadicLowerBounds

/-! ### 2. Compact Embedding $\mathbb{H}(\Omega) \hookrightarrow L^2(E)$ -/

section CompactEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

omit [Nontrivial E] in
private lemma integrable_smoothNearKernel (K : ℕ) :
    Integrable (smoothNearKernel E K) volume := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_smoothNearKernel E K
  let B : ℝ := (2 : ℝ) ^ ((K + 1) * Module.finrank ℝ E)
  have hdom : Integrable ((closedBall (0 : E) 1).indicator fun _ : E ↦ B) volume :=
    memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 isClosed_closedBall.measurableSet.nullMeasurableSet B
        (Or.inr measure_closedBall_lt_top.ne))
  refine hdom.mono' hL.continuous.measurable.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ closedBall (0 : E) 1
  · rw [indicator_of_mem hz, Real.norm_of_nonneg (smoothNearKernel_nonneg K z)]
    exact smoothNearKernel_le_bound K z
  · rw [indicator_of_notMem hz]
    rw [mem_closedBall_zero_iff, not_le] at hz
    rw [smoothNearKernel_eq_zero_of_one_le hz.le, norm_zero]

omit [Nontrivial E] in
private lemma integral_smoothNearKernel_ge (K : ℕ) :
    (K : ℝ) * volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) ≤
      ∫ z : E, smoothNearKernel E K z := by
  let S := ball (0 : E) (1 / 2) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 1))
  have hmS : MeasurableSet S := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  calc (K : ℝ) * volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2))
      ≤ ∫ z in S, logNearKernel E z := integral_logNearKernel_half_annulus_ge K
    _ = ∫ z in S, smoothNearKernel E K z :=
        setIntegral_congr_fun hmS fun z hz ↦
          (smoothNearKernel_eq_logNearKernel_on_half_annulus hz).symm
    _ ≤ ∫ z : E, smoothNearKernel E K z :=
        setIntegral_le_integral (integrable_smoothNearKernel K)
          (.of_forall fun z ↦ smoothNearKernel_nonneg K z)

private lemma surjective_inclusionInDoubleDual_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let J := InnerProductSpace.toDual ℝ H
  let J_clm : H →L[ℝ] StrongDual ℝ H := J.toLinearIsometry.toContinuousLinearMap
  let x : H := J.symm (Φ.comp J_clm)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = J (J.symm f) := (J.apply_symm_apply f).symm
  have hx : J x = Φ.comp J_clm := J.apply_symm_apply _
  calc NormedSpace.inclusionInDoubleDual ℝ H x f
      = f x := rfl
    _ = J (J.symm f) x := by rw [← hf]
    _ = ⟪J.symm f, x⟫_ℝ := InnerProductSpace.toDual_apply_apply
    _ = ⟪x, J.symm f⟫_ℝ := real_inner_comm _ _
    _ = J x (J.symm f) := InnerProductSpace.toDual_apply_apply.symm
    _ = Φ (J_clm (J.symm f)) := by rw [hx]; rfl
    _ = Φ (J (J.symm f)) := rfl
    _ = Φ f := congrArg Φ (J.apply_symm_apply f)

/-- **Compactness of the embedding $\mathbb{H}(\Omega) \hookrightarrow L^2(E)$**
(Correa–De Pablo *J. Math. Anal. Appl.* 461 (2018), Theorem 2.1; Laptev–Weth *Anal. Math. Phys.*
11 (2021), Corollary 2.3): for `[Nontrivial E]` and bounded `Ω ⊆ E`, `toL2CLM E Ω hΩ` is a compact
linear operator. -/
theorem isCompactOperator_toL2CLM (hΩ : Bornology.IsBounded Ω) :
    IsCompactOperator (toL2CLM E Ω hΩ) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : E)
  let R : ℝ := max R₀ 1
  have hΩ_cb : Ω ⊆ closedBall (0 : E) R :=
    (hR₀.trans (ball_subset_ball (le_max_left R₀ 1))).trans ball_subset_closedBall
  let X : Set E := closedBall (0 : E) R
  have hX_comp : IsCompact X := isCompact_closedBall (0 : E) R
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
  have hX_vol_lt : volume X < ⊤ := measure_closedBall_lt_top
  let V_R : ℝ := volume.real X
  have hVR_nonneg : 0 ≤ V_R := ENNReal.toReal_nonneg
  let extFun : (BoundedContinuousFunction X ℝ) → E → ℝ := fun g x ↦
    if hx : x ∈ X then g ⟨x, hx⟩ else 0
  have hext_meas : ∀ g : BoundedContinuousFunction X ℝ, Measurable (extFun g) := fun g ↦ by
    intro s hs
    have hpre : extFun g ⁻¹' s =
        Subtype.val '' ((fun y : X ↦ g y) ⁻¹' s) ∪ (if (0 : ℝ) ∈ s then Xᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ X <;> by_cases h0 : (0 : ℝ) ∈ s
      · simp [extFun, hx, h0]
      · simp [extFun, hx, h0]
      · simp [extFun, hx, h0]
      · simp [extFun, hx, h0]
    rw [hpre]
    have hsub_emb : MeasurableEmbedding (Subtype.val : X → E) :=
      MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
    refine MeasurableSet.union (hsub_emb.measurableSet_image.mpr (g.continuous.measurable hs)) ?_
    split_ifs
    · exact isClosed_closedBall.measurableSet.compl
    · exact MeasurableSet.empty
  have hext_memLp : ∀ g : BoundedContinuousFunction X ℝ,
      MemLp (extFun g) 2 (volume : Measure E) := fun g ↦ by
    have hdom : MemLp (X.indicator fun _ : E ↦ ‖g‖) 2 volume :=
      memLp_indicator_const 2 isClosed_closedBall.measurableSet.nullMeasurableSet ‖g‖
        (Or.inr hX_vol_lt.ne)
    refine hdom.mono' (hext_meas g).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ X
    · rw [indicator_of_mem hx]; simpa [extFun, hx] using g.norm_coe_le_norm ⟨x, hx⟩
    · simp [extFun, hx]
  let extL2 : (BoundedContinuousFunction X ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ (hext_memLp g).toLp (extFun g)
        map_add' := fun g₁ g₂ ↦ by
          rw [Lp.ext_iff]
          filter_upwards [(hext_memLp (g₁ + g₂)).coeFn_toLp,
            Lp.coeFn_add ((hext_memLp g₁).toLp _) ((hext_memLp g₂).toLp _),
            (hext_memLp g₁).coeFn_toLp, (hext_memLp g₂).coeFn_toLp] with x h12 hadd h1 h2
          rw [h12, hadd, Pi.add_apply, h1, h2]
          by_cases hx : x ∈ X <;> simp [extFun, hx]
        map_smul' := fun c g ↦ by
          rw [RingHom.id_apply, Lp.ext_iff]
          filter_upwards [(hext_memLp (c • g)).coeFn_toLp,
            Lp.coeFn_smul c ((hext_memLp g).toLp _), (hext_memLp g).coeFn_toLp] with x hcg hsm hg
          rw [hcg, hsm, Pi.smul_apply, hg]
          by_cases hx : x ∈ X <;> simp [extFun, hx] }
      (Real.sqrt V_R) fun g ↦ by
        have hsq : ‖(hext_memLp g).toLp (extFun g)‖ ^ 2 ≤ (Real.sqrt V_R * ‖g‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hVR_nonneg, ← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : (∫ x : E, ⟪((hext_memLp g).toLp (extFun g) : E → ℝ) x,
              ((hext_memLp g).toLp (extFun g) : E → ℝ) x⟫_ℝ) =
              ∫ x in X, (extFun g x) ^ 2 := by
            rw [← integral_indicator isClosed_closedBall.measurableSet]
            refine integral_congr_ae ?_
            filter_upwards [(hext_memLp g).coeFn_toLp] with x hx
            simp only [RCLike.inner_apply, conj_trivial]
            rw [hx]
            by_cases hm : x ∈ X
            · rw [indicator_of_mem hm]; simp [extFun, hm, sq]
            · rw [indicator_of_notMem hm]; simp [extFun, hm]
          rw [hcongr]
          calc ∫ x in X, (extFun g x) ^ 2
              ≤ ∫ _ in X, ‖g‖ ^ 2 := by
                refine setIntegral_mono_on
                  (((hext_memLp g).integrable_sq).integrableOn)
                  (integrableOn_const hX_vol_lt.ne) isClosed_closedBall.measurableSet fun x hx ↦ ?_
                have := pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm ⟨x, hx⟩) 2
                simpa [extFun, hx, Real.norm_eq_abs, sq_abs] using this
            _ = V_R * ‖g‖ ^ 2 := by rw [setIntegral_const, smul_eq_mul]
        exact le_of_sq_le_sq hsq (by positivity)
  have hc_shell : 0 < volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) := volume_unitShell_pos
  have hM_pos : ∀ K : ℕ, 0 < ∫ z : E, smoothNearKernel E (K + 1) z := fun K ↦ by
    have hge := integral_smoothNearKernel_ge (E := E) (K + 1)
    push_cast at hge; nlinarith
  let M : ℕ → ℝ := fun K ↦ ∫ z : E, smoothNearKernel E (K + 1) z
  have hint_conv : ∀ (K : ℕ) (x : E) (u : LogDirichletSpace E Ω hΩ),
      Integrable (fun y : E ↦ smoothNearKernel E (K + 1) (x - y) * u y) volume := fun K x u ↦ by
    obtain ⟨L, hL⟩ := exists_lipschitzWith_smoothNearKernel E (K + 1)
    let B_K : ℝ := (2 : ℝ) ^ ((K + 2) * Module.finrank ℝ E)
    have hdom : MemLp ((closedBall x 1).indicator fun _ : E ↦ B_K) 2 volume :=
      memLp_indicator_const 2 isClosed_closedBall.measurableSet.nullMeasurableSet B_K
        (Or.inr measure_closedBall_lt_top.ne)
    have hψ_mem : MemLp (fun y : E ↦ smoothNearKernel E (K + 1) (x - y)) 2 volume := by
      refine hdom.mono'
        ((hL.continuous.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ closedBall x 1
      · rw [indicator_of_mem hy, Real.norm_of_nonneg (smoothNearKernel_nonneg _ _)]
        exact smoothNearKernel_le_bound (K + 1) (x - y)
      · rw [indicator_of_notMem hy]
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
        rw [smoothNearKernel_eq_zero_of_one_le hy.le, norm_zero]
    exact (hψ_mem.integrable_mul (Lp.memLp u.toLp)).congr (.of_forall fun _ ↦ rfl)
  have hL1_X : ∀ u : LogDirichletSpace E Ω hΩ,
      Integrable (fun y : E ↦ |(u.toLp : E → ℝ) y|) volume ∧
      (∫ y : E, |(u.toLp : E → ℝ) y|) ≤ Real.sqrt V_R * ‖u.toLp‖ := fun u ↦ by
    have h1X : MemLp (X.indicator fun _ : E ↦ (1 : ℝ)) 2 volume :=
      memLp_indicator_const 2 isClosed_closedBall.measurableSet.nullMeasurableSet 1
        (Or.inr hX_vol_lt.ne)
    have hint_u : Integrable (fun y : E ↦ |(u.toLp : E → ℝ) y|) volume := by
      refine (h1X.integrable_mul (Lp.memLp u.toLp).abs).congr ?_
      filter_upwards [u.ae_zero_outside] with y hy
      by_cases hm : y ∈ X
      · simp [hm]
      · simp [hm, hy fun h ↦ hm (hΩ_cb h)]
    refine ⟨hint_u, ?_⟩
    have heq : (∫ y : E, |(u.toLp : E → ℝ) y|) =
        ⟪h1X.toLp _, (Lp.memLp u.toLp).abs.toLp _⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h1X.coeFn_toLp, (Lp.memLp u.toLp).abs.coeFn_toLp, u.ae_zero_outside]
        with y h1 h2 hy
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]
      by_cases hm : y ∈ X
      · simp [hm]
      · simp [hm, hy fun h ↦ hm (hΩ_cb h)]
    have hn1 : ‖h1X.toLp _‖ ≤ Real.sqrt V_R := by
      have hsq : ‖h1X.toLp _‖ ^ 2 ≤ Real.sqrt V_R ^ 2 := by
        rw [Real.sq_sqrt hVR_nonneg, ← real_inner_self_eq_norm_sq, L2.inner_def]
        have hc : (∫ y : E, ⟪(h1X.toLp _ : E → ℝ) y, (h1X.toLp _ : E → ℝ) y⟫_ℝ) =
            ∫ _ in X, (1 : ℝ) := by
          rw [← integral_indicator isClosed_closedBall.measurableSet]
          refine integral_congr_ae ?_
          filter_upwards [h1X.coeFn_toLp] with y hy
          simp only [RCLike.inner_apply, conj_trivial]
          rw [hy]
          by_cases hm : y ∈ X
          · rw [indicator_of_mem hm]; simp
          · rw [indicator_of_notMem hm]; simp
        rw [hc, setIntegral_const, smul_eq_mul, mul_one]
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    have hn2 : ‖(Lp.memLp u.toLp).abs.toLp _‖ = ‖u.toLp‖ := by
      have hsq : ‖(Lp.memLp u.toLp).abs.toLp _‖ ^ 2 = ‖u.toLp‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp u.toLp).abs.coeFn_toLp] with y hy
        simp only [RCLike.inner_apply, conj_trivial]; rw [hy]
        simp only [Pi.abs_apply, ← sq, sq_abs]
      nlinarith [norm_nonneg ((Lp.memLp u.toLp).abs.toLp _), norm_nonneg u.toLp]
    rw [heq]; exact (real_inner_le_norm _ _).trans (hn2 ▸ mul_le_mul_of_nonneg_right hn1
      (norm_nonneg _))
  have hconv_bound : ∀ (K : ℕ) (x : E) (u : LogDirichletSpace E Ω hΩ),
      |∫ y : E, smoothNearKernel E (K + 1) (x - y) * u y| ≤
        (2 : ℝ) ^ ((K + 2) * Module.finrank ℝ E) * Real.sqrt V_R * ‖u.toLp‖ := fun K x u ↦ by
    let B_K : ℝ := (2 : ℝ) ^ ((K + 2) * Module.finrank ℝ E)
    obtain ⟨hint_u, hL1_u⟩ := hL1_X u
    calc |∫ y : E, smoothNearKernel E (K + 1) (x - y) * u y|
        ≤ ∫ y : E, |smoothNearKernel E (K + 1) (x - y) * u y| := abs_integral_le_integral_abs
      _ ≤ ∫ y : E, B_K * |(u.toLp : E → ℝ) y| := by
          refine integral_mono_ae (hint_conv K x u).abs (hint_u.const_mul B_K)
            (.of_forall fun y ↦ ?_)
          dsimp; rw [abs_mul, abs_of_nonneg (smoothNearKernel_nonneg _ _), coe_apply]
          exact mul_le_mul_of_nonneg_right (smoothNearKernel_le_bound (K + 1) (x - y))
            (abs_nonneg _)
      _ = B_K * ∫ y : E, |(u.toLp : E → ℝ) y| := integral_const_mul _ _
      _ ≤ B_K * (Real.sqrt V_R * ‖u.toLp‖) :=
          mul_le_mul_of_nonneg_left hL1_u (by dsimp [B_K]; positivity)
      _ = B_K * Real.sqrt V_R * ‖u.toLp‖ := by ring
  have hconv_lip : ∀ K : ℕ, ∃ C_L ≥ 0, ∀ (x₁ x₂ : E) (u : LogDirichletSpace E Ω hΩ),
      |(∫ y : E, smoothNearKernel E (K + 1) (x₁ - y) * u y) -
        ∫ y : E, smoothNearKernel E (K + 1) (x₂ - y) * u y| ≤
        C_L * dist x₁ x₂ * ‖u.toLp‖ := fun K ↦ by
    obtain ⟨L, hL⟩ := exists_lipschitzWith_smoothNearKernel E (K + 1)
    refine ⟨(L : ℝ) * Real.sqrt V_R, by positivity, fun x₁ x₂ u ↦ ?_⟩
    rw [← integral_sub (hint_conv K x₁ u) (hint_conv K x₂ u)]
    let c : ℝ := (L : ℝ) * dist x₁ x₂
    obtain ⟨hint_u, hL1_u⟩ := hL1_X u
    calc |∫ y : E, (smoothNearKernel E (K + 1) (x₁ - y) * u y -
            smoothNearKernel E (K + 1) (x₂ - y) * u y)|
        ≤ ∫ y : E, |smoothNearKernel E (K + 1) (x₁ - y) * u y -
            smoothNearKernel E (K + 1) (x₂ - y) * u y| := abs_integral_le_integral_abs
      _ ≤ ∫ y : E, c * |(u.toLp : E → ℝ) y| := by
          refine integral_mono_ae ((hint_conv K x₁ u).sub (hint_conv K x₂ u)).abs
            (hint_u.const_mul c) (.of_forall fun y ↦ ?_)
          dsimp; rw [← sub_mul, abs_mul, coe_apply]
          have hd := hL.dist_le_mul (x₁ - y) (x₂ - y)
          rw [Real.dist_eq, dist_sub_right] at hd
          exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _ = c * ∫ y : E, |(u.toLp : E → ℝ) y| := integral_const_mul _ _
      _ ≤ c * (Real.sqrt V_R * ‖u.toLp‖) :=
          mul_le_mul_of_nonneg_left hL1_u (by dsimp [c]; positivity)
      _ = (L : ℝ) * Real.sqrt V_R * dist x₁ x₂ * ‖u.toLp‖ := by dsimp [c]; ring
  let toBCF : ∀ K : ℕ, LogDirichletSpace E Ω hΩ → (BoundedContinuousFunction X ℝ) := fun K u ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : X ↦ (M K)⁻¹ * ∫ y : E, smoothNearKernel E (K + 1) ((x : E) - y) * u y)
      (by
        obtain ⟨C_L, hCL_nn, hCL⟩ := hconv_lip K
        have hMK_pos : 0 < M K := hM_pos K
        refine Metric.continuous_iff.mpr fun x₁ ε hε ↦ ?_
        let D : ℝ := (M K)⁻¹ * C_L * ‖u.toLp‖ + 1
        have hD : 0 < D := by dsimp [D]; positivity
        refine ⟨ε / D, div_pos hε hD, fun x₂ hx₂ ↦ ?_⟩
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hMK_pos)]
        have hle := mul_le_mul_of_nonneg_left (hCL x₁ x₂ u) (inv_pos.mpr hMK_pos).le
        have hd : dist (x₂ : E) (x₁ : E) < ε / D := hx₂
        rw [dist_comm] at hd
        calc (M K)⁻¹ * |(∫ y, smoothNearKernel E (K + 1) ((x₂ : E) - y) * u y) -
              ∫ y, smoothNearKernel E (K + 1) ((x₁ : E) - y) * u y|
            = (M K)⁻¹ * |(∫ y, smoothNearKernel E (K + 1) ((x₁ : E) - y) * u y) -
                ∫ y, smoothNearKernel E (K + 1) ((x₂ : E) - y) * u y| := by rw [abs_sub_comm]
          _ ≤ (M K)⁻¹ * (C_L * dist (x₁ : E) (x₂ : E) * ‖u.toLp‖) := hle
          _ ≤ D * dist (x₁ : E) (x₂ : E) := by
              have hnn : 0 ≤ dist (x₁ : E) (x₂ : E) := dist_nonneg
              dsimp [D]; nlinarith
          _ < D * (ε / D) := mul_lt_mul_of_pos_left hd hD
          _ = ε := mul_div_cancel₀ ε hD.ne')
      ((M K)⁻¹ * ((2 : ℝ) ^ ((K + 2) * Module.finrank ℝ E) * Real.sqrt V_R * ‖u.toLp‖))
      fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hM_pos K))]
        exact mul_le_mul_of_nonneg_left (hconv_bound K x u) (inv_pos.mpr (hM_pos K)).le
  let F : ∀ K : ℕ, LogDirichletSpace E Ω hΩ →L[ℝ] (BoundedContinuousFunction X ℝ) := fun K ↦
    LinearMap.mkContinuous
      { toFun := toBCF K
        map_add' := fun u v ↦ by
          ext x
          simp only [toBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup, add_apply]
          rw [← mul_add, ← integral_add (hint_conv K x u) (hint_conv K x v)]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add u.toLp v.toLp] with y hy
          change smoothNearKernel E (K + 1) ((x : E) - y) * ((u + v).toLp : E → ℝ) y = _
          rw [toLp_add, hy, Pi.add_apply, coe_apply, coe_apply]; ring
        map_smul' := fun c u ↦ by
          ext x
          simp only [toBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_apply,
            smul_eq_mul, RingHom.id_apply]
          have hc : (∫ y : E, smoothNearKernel E (K + 1) ((x : E) - y) * (c • u) y) =
              c * ∫ y : E, smoothNearKernel E (K + 1) ((x : E) - y) * u y := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c u.toLp] with y hy
            change smoothNearKernel E (K + 1) ((x : E) - y) * ((c • u).toLp : E → ℝ) y = _
            rw [toLp_smul, hy, Pi.smul_apply, smul_eq_mul, coe_apply]; ring
          rw [hc]; ring }
      ((M K)⁻¹ * ((2 : ℝ) ^ ((K + 2) * Module.finrank ℝ E) * Real.sqrt V_R * ‖toL2CLM E Ω hΩ‖))
      fun u ↦ by
        have hMK_pos : 0 < M K := hM_pos K
        refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
        change |((M K)⁻¹ * ∫ y, smoothNearKernel E (K + 1) ((x : E) - y) * u y)| ≤ _
        rw [abs_mul, abs_of_pos (inv_pos.mpr hMK_pos)]
        have h1 := hconv_bound K x u
        have h2 : ‖u.toLp‖ ≤ ‖toL2CLM E Ω hΩ‖ * ‖u‖ := by
          simpa [toL2CLM_apply] using (toL2CLM E Ω hΩ).le_opNorm u
        refine (mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hMK_pos).le).trans ?_
        have hpos : 0 ≤ (M K)⁻¹ * ((2 : ℝ) ^ ((K + 2) * Module.finrank ℝ E) * Real.sqrt V_R) := by
          positivity
        nlinarith
  have hF_comp : ∀ K : ℕ, IsCompactOperator (F K) := fun K ↦ by
    rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
    refine ⟨ball 0 1, ball_mem_nhds 0 one_pos, ?_⟩
    let B_val : ℝ := ‖F K‖
    obtain ⟨C_L, hCL_nn, hCL⟩ := hconv_lip K
    have hMK_pos : 0 < M K := hM_pos K
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-B_val) B_val) isCompact_Icc _
      (fun g x hg ↦ ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := hg
      have hn : ‖F K u‖ ≤ B_val := by
        calc ‖F K u‖ ≤ ‖F K‖ * ‖u‖ := (F K).le_opNorm u
          _ ≤ ‖F K‖ * 1 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (norm_nonneg _)
          _ = B_val := mul_one _
      have hx := (F K u).norm_coe_le_norm x |>.trans hn
      rwa [Real.norm_eq_abs, abs_le] at hx
    · rw [Equicontinuous]
      intro x₀
      rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      let D : ℝ := (M K)⁻¹ * C_L * ‖toL2CLM E Ω hΩ‖ + 1
      have hD : 0 < D := by dsimp [D]; positivity
      refine ⟨ball x₀ (ε / (2 * D)), ball_mem_nhds x₀ (by positivity),
        fun x₁ hx₁ x₂ hx₂ ⟨_, u, hu, rfl⟩ ↦ ?_⟩
      have hd12 : dist (x₁ : E) (x₂ : E) < ε / D := by
        calc dist (x₁ : E) (x₂ : E) ≤ dist x₁ x₀ + dist x₂ x₀ := dist_triangle_right x₁ x₂ x₀
          _ < ε / (2 * D) + ε / (2 * D) := add_lt_add hx₁ hx₂
          _ = ε / D := by field_simp [hD.ne']; ring
      have hu_norm : ‖u.toLp‖ ≤ ‖toL2CLM E Ω hΩ‖ := by
        have hop : ‖u.toLp‖ ≤ ‖toL2CLM E Ω hΩ‖ * ‖u‖ := by
          simpa [toL2CLM_apply] using (toL2CLM E Ω hΩ).le_opNorm u
        calc ‖u.toLp‖ ≤ ‖toL2CLM E Ω hΩ‖ * ‖u‖ := hop
          _ ≤ ‖toL2CLM E Ω hΩ‖ * 1 :=
              mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (norm_nonneg _)
          _ = ‖toL2CLM E Ω hΩ‖ := mul_one _
      change dist ((F K u) x₁) ((F K u) x₂) < ε
      simp only [F, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, toBCF,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.dist_eq]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hMK_pos)]
      have hMK_inv_nn : 0 ≤ (M K)⁻¹ := (inv_pos.mpr hMK_pos).le
      calc (M K)⁻¹ * |(∫ y, smoothNearKernel E (K + 1) ((x₁ : E) - y) * u y) -
            ∫ y, smoothNearKernel E (K + 1) ((x₂ : E) - y) * u y|
          ≤ (M K)⁻¹ * (C_L * dist (x₁ : E) (x₂ : E) * ‖u.toLp‖) :=
            mul_le_mul_of_nonneg_left (hCL x₁ x₂ u) hMK_inv_nn
        _ ≤ (M K)⁻¹ * (C_L * dist (x₁ : E) (x₂ : E) * ‖toL2CLM E Ω hΩ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hu_norm (mul_nonneg hCL_nn dist_nonneg)) hMK_inv_nn
        _ ≤ D * dist (x₁ : E) (x₂ : E) := by
            have : 0 ≤ dist (x₁ : E) (x₂ : E) := dist_nonneg
            dsimp [D]; nlinarith
        _ < D * (ε / D) := mul_lt_mul_of_pos_left hd12 hD
        _ = ε := mul_div_cancel₀ ε hD.ne'
  let S : ℕ → LogDirichletSpace E Ω hΩ →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    fun K ↦ extL2.comp (F K)
  have hS_comp : ∀ K : ℕ, IsCompactOperator (S K) := fun K ↦
    (hF_comp K).clm_comp extL2
  have hcd_pos : 0 < logLaplacianConst (Module.finrank ℝ E) := logLaplacianConst_pos finrank_pos
  have hdiff_opNorm : ∀ K : ℕ,
      ‖S K - toL2CLM E Ω hΩ‖ ≤
        Real.sqrt (2 / (logLaplacianConst (Module.finrank ℝ E) * M K)) := fun K ↦ by
    have hMK_pos : 0 < M K := hM_pos K
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    have hsq : ‖(S K - toL2CLM E Ω hΩ) u‖ ^ 2 ≤
        (Real.sqrt (2 / (logLaplacianConst (Module.finrank ℝ E) * M K)) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hcoe_SK : ((S K u : Lp ℝ 2 volume) : E → ℝ) =ᵐ[volume]
          fun x ↦ if x ∈ X then
            (M K)⁻¹ * ∫ y : E, smoothNearKernel E (K + 1) (x - y) * u y else 0 := by
        filter_upwards [(hext_memLp (F K u)).coeFn_toLp] with x hx
        change ((extL2 (F K u) : Lp ℝ 2 volume) : E → ℝ) x = _
        rw [show extL2 (F K u) = (hext_memLp (F K u)).toLp (extFun (F K u)) from rfl, hx]
        by_cases hm : x ∈ X <;> simp [extFun, hm, F, toBCF]
      have hpw_le : ∀ᵐ x ∂(volume : Measure E),
          (((S K - toL2CLM E Ω hΩ) u : Lp ℝ 2 volume) x) ^ 2 ≤
            (M K)⁻¹ * ∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z)) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (S K u) (toL2CLM E Ω hΩ u), hcoe_SK, u.ae_zero_outside]
          with x hsub hSK hu_out
        rw [sub_apply, hsub, Pi.sub_apply, toL2CLM_apply, ← coe_apply, hSK]
        by_cases hxX : x ∈ X
        · simp only [hxX, ↓reduceIte]
          have hshift : (∫ y : E, smoothNearKernel E (K + 1) (x - y) * u y) =
              ∫ z : E, smoothNearKernel E (K + 1) z * u (x - z) := by
            have h := integral_sub_left_eq_self
              (fun y : E ↦ smoothNearKernel E (K + 1) (x - y) * u y) volume x
            simpa [sub_sub_cancel] using h.symm
          have hconst_int : (∫ z : E, smoothNearKernel E (K + 1) z * u x) = M K * u x := by
            simp [integral_mul_const, M]
          have hdiff_int : (M K)⁻¹ * (∫ y : E, smoothNearKernel E (K + 1) (x - y) * u y) - u x =
              -(M K)⁻¹ * ∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z)) := by
            have hint1 : Integrable (fun z : E ↦ smoothNearKernel E (K + 1) z * u x) volume :=
              (integrable_smoothNearKernel (K + 1)).mul_const (u x)
            have hint2 : Integrable (fun z : E ↦ smoothNearKernel E (K + 1) z * u (x - z))
                volume :=
              (memLp_one_iff_integrable.mp
                ((memLp_one_iff_integrable.mpr (hint_conv K x u)).comp_measurePreserving
                  (Measure.measurePreserving_sub_left volume x))).congr
                (.of_forall fun z ↦ by dsimp; rw [sub_sub_cancel])
            have hsub_i := integral_sub hint1 hint2
            simp_rw [← mul_sub] at hsub_i
            rw [← hshift, hconst_int] at hsub_i
            have hMK : M K ≠ 0 := hMK_pos.ne'
            rw [hsub_i]; field_simp [hMK]; ring
          rw [hdiff_int]
          let f₁ : E → ℝ := fun z ↦ Real.sqrt (smoothNearKernel E (K + 1) z)
          let f₂ : E → ℝ := fun z ↦
            Real.sqrt (smoothNearKernel E (K + 1) z) * (u x - u (x - z))
          let B_sqrt : ℝ := Real.sqrt ((2 : ℝ) ^ ((K + 2) * Module.finrank ℝ E))
          have hf₁ : MemLp f₁ 2 volume := by
            have hdom1 : MemLp ((closedBall (0 : E) 1).indicator fun _ : E ↦ B_sqrt) 2 volume :=
              memLp_indicator_const 2 isClosed_closedBall.measurableSet.nullMeasurableSet B_sqrt
                (Or.inr measure_closedBall_lt_top.ne)
            refine hdom1.mono'
              ((Real.continuous_sqrt.comp
                (exists_lipschitzWith_smoothNearKernel E (K + 1)).choose_spec.continuous
                ).measurable.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
            by_cases hz : z ∈ closedBall (0 : E) 1
            · rw [indicator_of_mem hz, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              exact Real.sqrt_le_sqrt (smoothNearKernel_le_bound (K + 1) z)
            · rw [indicator_of_notMem hz]
              rw [mem_closedBall_zero_iff, not_le] at hz
              simp [f₁, smoothNearKernel_eq_zero_of_one_le hz.le]
          have hf₂ : MemLp f₂ 2 volume := by
            have hu_shift : MemLp (fun z : E ↦ u (x - z)) 2 volume :=
              (Lp.memLp u.toLp).comp_measurePreserving
                (Measure.measurePreserving_sub_left volume x)
            have hp1 : MemLp (fun z : E ↦ u x * f₁ z) 2 volume := hf₁.const_mul (u x)
            have hp2 : MemLp (fun z : E ↦ f₁ z * u (x - z)) 2 volume := by
              refine (hu_shift.abs.const_mul B_sqrt).mono'
                (hf₁.aestronglyMeasurable.mul hu_shift.aestronglyMeasurable)
                (.of_forall fun z ↦ ?_)
              change |f₁ z * u (x - z)| ≤ B_sqrt * |u (x - z)|
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_mul_of_nonneg_right
                (Real.sqrt_le_sqrt (smoothNearKernel_le_bound (K + 1) z)) (abs_nonneg _)
            have heq_f₂ : f₂ = (fun z : E ↦ u x * f₁ z) - (fun z : E ↦ f₁ z * u (x - z)) := by
              ext z; dsimp [f₂]; ring
            rw [heq_f₂]
            exact hp1.sub hp2
          have hcs : (∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z))) ^ 2 ≤
              M K * ∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z)) ^ 2 := by
            have heq1 : (∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z))) =
                ⟪hf₁.toLp f₁, hf₂.toLp f₂⟫_ℝ := by
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hf₁.coeFn_toLp, hf₂.coeFn_toLp] with z h1 h2
              simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]
              dsimp [f₁, f₂]
              calc smoothNearKernel E (K + 1) z * (u x - u (x - z))
                  = Real.sqrt (smoothNearKernel E (K + 1) z) ^ 2 * (u x - u (x - z)) := by
                    rw [Real.sq_sqrt (smoothNearKernel_nonneg _ _)]
                _ = Real.sqrt (smoothNearKernel E (K + 1) z) * (u x - u (x - z)) *
                      Real.sqrt (smoothNearKernel E (K + 1) z) := by ring
            have hn1_sq : ‖hf₁.toLp f₁‖ ^ 2 = M K := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              dsimp [M]; refine integral_congr_ae ?_
              filter_upwards [hf₁.coeFn_toLp] with z hz
              simp only [conj_trivial]; rw [hz]
              change Real.sqrt (smoothNearKernel E (K + 1) z) *
                Real.sqrt (smoothNearKernel E (K + 1) z) = _
              rw [← sq, Real.sq_sqrt (smoothNearKernel_nonneg _ _)]
            have hn2_sq : ‖hf₂.toLp f₂‖ ^ 2 =
                ∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z)) ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hf₂.coeFn_toLp] with z hz
              simp only [RCLike.inner_apply, conj_trivial]; rw [hz]
              change (Real.sqrt (smoothNearKernel E (K + 1) z) * (u x - u (x - z))) *
                (Real.sqrt (smoothNearKernel E (K + 1) z) * (u x - u (x - z))) = _
              calc (Real.sqrt (smoothNearKernel E (K + 1) z) * (u x - u (x - z))) *
                    (Real.sqrt (smoothNearKernel E (K + 1) z) * (u x - u (x - z)))
                  = Real.sqrt (smoothNearKernel E (K + 1) z) ^ 2 * (u x - u (x - z)) ^ 2 := by ring
                _ = smoothNearKernel E (K + 1) z * (u x - u (x - z)) ^ 2 := by
                    rw [Real.sq_sqrt (smoothNearKernel_nonneg _ _)]
            rw [heq1, ← hn1_sq, ← hn2_sq, ← mul_pow]
            have habs := abs_real_inner_le_norm (hf₁.toLp f₁) (hf₂.toLp f₂)
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
          calc (-(M K)⁻¹ * ∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z))) ^ 2
              = ((M K)⁻¹) ^ 2 *
                  (∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z))) ^ 2 := by
                ring
            _ ≤ ((M K)⁻¹) ^ 2 * (M K *
                  ∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z)) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ = (M K)⁻¹ * ∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z)) ^ 2 := by
                have hMK := hMK_pos.ne'; field_simp [hMK]
        · simp only [hxX, ↓reduceIte, hu_out fun hm ↦ hxX (hΩ_cb hm), sub_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact mul_nonneg (inv_pos.mpr hMK_pos).le
            (integral_nonneg fun z ↦ mul_nonneg (smoothNearKernel_nonneg _ _) (sq_nonneg _))
      have hlin : ENNReal.ofReal (‖(S K - toL2CLM E Ω hΩ) u‖ ^ 2) ≤
          ENNReal.ofReal ((M K)⁻¹) * eLogEnergy E u := by
        have hint_diff : Integrable
            (fun x : E ↦ (((S K - toL2CLM E Ω hΩ) u : Lp ℝ 2 volume) x) ^ 2) volume := by
          simpa [sq] using
            L2.integrable_inner (𝕜 := ℝ) ((S K - toL2CLM E Ω hΩ) u) ((S K - toL2CLM E Ω hΩ) u)
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hsq_eq : (∫ x : E, ⟪(((S K - toL2CLM E Ω hΩ) u : Lp ℝ 2 volume) : E → ℝ) x,
            (((S K - toL2CLM E Ω hΩ) u : Lp ℝ 2 volume) : E → ℝ) x⟫_ℝ) =
            ∫ x : E, (((S K - toL2CLM E Ω hΩ) u : Lp ℝ 2 volume) x) ^ 2 :=
          integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
        rw [hsq_eq, ofReal_integral_eq_lintegral_ofReal hint_diff (.of_forall fun _ ↦ sq_nonneg _)]
        calc ∫⁻ x : E, ENNReal.ofReal ((((S K - toL2CLM E Ω hΩ) u : Lp ℝ 2 volume) x) ^ 2)
            ≤ ∫⁻ x : E, ENNReal.ofReal ((M K)⁻¹ *
                ∫ z : E, smoothNearKernel E (K + 1) z * (u x - u (x - z)) ^ 2) := by
              refine lintegral_mono_ae ?_
              filter_upwards [hpw_le] with x hx
              exact ENNReal.ofReal_le_ofReal hx
          _ ≤ ∫⁻ x : E, ENNReal.ofReal ((M K)⁻¹) *
                ∫⁻ z : E, ENNReal.ofReal
                  (smoothNearKernel E (K + 1) z * (u x - u (x - z)) ^ 2) := by
              refine lintegral_mono fun x ↦ ?_
              rw [ENNReal.ofReal_mul (inv_pos.mpr hMK_pos).le]
              gcongr
              rw [← Real.eNorm_eq_ofReal
                (integral_nonneg fun z ↦ mul_nonneg (smoothNearKernel_nonneg _ _) (sq_nonneg _))]
              refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
              rw [Real.eNorm_eq_ofReal (mul_nonneg (smoothNearKernel_nonneg _ _) (sq_nonneg _))]
          _ = ENNReal.ofReal ((M K)⁻¹) *
                ∫⁻ z : E, ENNReal.ofReal (smoothNearKernel E (K + 1) z) *
                  ∫⁻ x : E, ENNReal.ofReal ((u x - u (x - z)) ^ 2) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              congr 1
              have hm_prod : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal
                  (smoothNearKernel E (K + 1) p.2 * (u p.1 - u (p.1 - p.2)) ^ 2))
                  ((volume : Measure E).prod (volume : Measure E)) := by
                obtain ⟨L, hL⟩ := exists_lipschitzWith_smoothNearKernel E (K + 1)
                have h1 := (aemeasurable_coe u).comp_quasiMeasurePreserving
                  (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
                    (ν := (volume : Measure E)))
                have h2 := (aemeasurable_coe u).comp_quasiMeasurePreserving
                  (MeasureTheory.quasiMeasurePreserving_sub (μ := (volume : Measure E))
                    (ν := (volume : Measure E)))
                exact ENNReal.measurable_ofReal.comp_aemeasurable
                  ((hL.continuous.measurable.comp measurable_snd).aemeasurable.mul
                    ((h1.sub h2).pow_const 2))
              rw [lintegral_lintegral_swap hm_prod]
              refine lintegral_congr fun z ↦ ?_
              simp_rw [ENNReal.ofReal_mul (smoothNearKernel_nonneg (K + 1) z)]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal ((M K)⁻¹) * eLogEnergy E u := by
              gcongr
              rw [eLogEnergy_eq_lintegral_shift (aemeasurable_coe u)]
              have hz0 : ∀ᵐ z : E ∂volume, z ≠ 0 := by rw [ae_iff]; simp
              refine lintegral_mono_ae ?_
              filter_upwards [hz0] with z hz
              gcongr
              exact smoothNearKernel_le_logNearKernel hz
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.eLogEnergy_lt_top.ne) hlin
      rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_pos.mpr hMK_pos).le] at hreal
      have hu_norm : (eLogEnergy E u).toReal =
          2 / logLaplacianConst (Module.finrank ℝ E) * ‖u‖ ^ 2 := by
        rw [norm_sq_eq, nearBilinearForm_self_eq_toReal]
        field_simp [hcd_pos.ne']
      rw [hu_norm] at hreal
      refine hreal.trans_eq ?_
      change (M K)⁻¹ * (2 / logLaplacianConst (Module.finrank ℝ E) * ‖u‖ ^ 2) = _
      field_simp [hMK_pos.ne', hcd_pos.ne']
    exact le_of_sq_le_sq hsq (by positivity)
  have htend_zero : Tendsto
      (fun K : ℕ ↦ Real.sqrt (2 / (logLaplacianConst (Module.finrank ℝ E) * M K)))
      atTop (𝓝 0) := by
    have hM_top : Tendsto M atTop atTop := by
      refine tendsto_atTop_mono (fun K ↦ ?_)
        ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const
          hc_shell)
      have hge := integral_smoothNearKernel_ge (E := E) (K + 1)
      simpa [M] using hge
    have hdiv : Tendsto (fun K : ℕ ↦ 2 / (logLaplacianConst (Module.finrank ℝ E) * M K))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hcd_pos hM_top)
    have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
    rw [← h0]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
  have hS_tend : Tendsto S atTop (𝓝 (toL2CLM E Ω hΩ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_opNorm htend_zero
  exact isCompactOperator_of_tendsto hS_tend (.of_forall hS_comp)

/-- **Weak + strong-$L^2$ subsequence extraction** on `LogDirichletSpace E Ω hΩ`: every norm-bounded
sequence `(u n)` in `LogDirichletSpace E Ω hΩ` admits a strictly increasing subsequence `φ` and a
limit `u₀` such that `u (φ k) ⇀ u₀` weakly in `LogDirichletSpace E Ω hΩ` and `(u (φ k)).toLp →
u₀.toLp` strongly in `Lp ℝ 2 volume`. -/
theorem exists_subseq_weak_and_L2_tendsto {u : ℕ → LogDirichletSpace E Ω hΩ}
    (hbdd : Bornology.IsBounded (range u)) :
    ∃ (u₀ : LogDirichletSpace E Ω hΩ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ v : LogDirichletSpace E Ω hΩ,
        Tendsto (fun k ↦ ⟪u (φ k), v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ)) ∧
      Tendsto (fun k ↦ (u (φ k)).toLp) atTop (𝓝 u₀.toLp) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hrefl := surjective_inclusionInDoubleDual_hilbert (H := LogDirichletSpace E Ω hΩ)
  have hwk_comp := TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : LogDirichletSpace E Ω hΩ) R
  have hseq_wk := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hwk_comp
  obtain ⟨w, hw_mem, φ₁, hφ₁, hlim_wk⟩ := hseq_wk (x := fun n ↦ toWeakSpace ℝ _ (u n))
    fun n ↦ mem_image_of_mem _ (hR (mem_range_self n))
  obtain ⟨u₀, -, rfl⟩ := hw_mem
  have hL2_comp : IsCompact (closure ((toL2CLM E Ω hΩ) '' closedBall 0 R)) :=
    (isCompactOperator_toL2CLM hΩ).isCompact_closure_image_of_isVonNBounded
      (NormedSpace.isVonNBounded_closedBall ℝ _ R)
  obtain ⟨y₀, -, φ₂, hφ₂, hlim_L2⟩ := hL2_comp.isSeqCompact
    (x := fun k ↦ toL2CLM E Ω hΩ (u (φ₁ k)))
    fun k ↦ subset_closure (mem_image_of_mem _ (hR (mem_range_self (φ₁ k))))
  let φ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hwk_φ : Tendsto (fun k ↦ toWeakSpace ℝ (LogDirichletSpace E Ω hΩ) (u (φ k))) atTop
      (𝓝 (toWeakSpace ℝ (LogDirichletSpace E Ω hΩ) u₀)) := hlim_wk.comp hφ₂.tendsto_atTop
  have hdual_lim : ∀ L : StrongDual ℝ (LogDirichletSpace E Ω hΩ),
      Tendsto (fun k ↦ L (u (φ k))) atTop (𝓝 (L u₀)) := fun L ↦ by
    have hev := (WeakBilin.eval_continuous (topDualPairing ℝ (LogDirichletSpace E Ω hΩ)).flip L
      ).tendsto (toWeakSpace ℝ _ u₀)
    exact hev.comp hwk_φ
  have hy₀_eq : y₀ = u₀.toLp := by
    apply ext_inner_right ℝ
    intro g
    let Lg : StrongDual ℝ (LogDirichletSpace E Ω hΩ) :=
      ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E))) g).comp (toL2CLM E Ω hΩ)
    have h1 : Tendsto (fun k ↦ ⟪(u (φ k)).toLp, g⟫_ℝ) atTop (𝓝 ⟪y₀, g⟫_ℝ) := by
      have hc : Continuous (fun z : Lp ℝ 2 (volume : Measure E) ↦ ⟪z, g⟫_ℝ) :=
        continuous_id.inner continuous_const
      simpa [φ, Function.comp_def, toL2CLM_apply] using (hc.tendsto y₀).comp hlim_L2
    have h2 : Tendsto (fun k ↦ ⟪(u (φ k)).toLp, g⟫_ℝ) atTop (𝓝 ⟪u₀.toLp, g⟫_ℝ) := by
      have heq : ∀ w : LogDirichletSpace E Ω hΩ, Lg w = ⟪w.toLp, g⟫_ℝ := fun w ↦ by
        change (InnerProductSpace.toDual ℝ _ g) (toL2CLM E Ω hΩ w) = _
        rw [toL2CLM_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      simpa [heq] using hdual_lim Lg
    exact tendsto_nhds_unique h1 h2
  refine ⟨u₀, φ, hφ, fun v ↦ ?_, ?_⟩
  · let Lv : StrongDual ℝ (LogDirichletSpace E Ω hΩ) := InnerProductSpace.toDual ℝ _ v
    have heq : ∀ w : LogDirichletSpace E Ω hΩ, Lv w = ⟪w, v⟫_ℝ := fun w ↦ by
      change InnerProductSpace.toDual ℝ _ v w = _
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simpa [heq] using hdual_lim Lv
  · rw [← hy₀_eq]
    simpa [φ, Function.comp_def, toL2CLM_apply] using hlim_L2

end CompactEmbedding

end LogDirichletSpace

end PaperLib.PDE
