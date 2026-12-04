module

public import PaperLib.Analysis.HerzSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.HerzSpace.MollifierKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Compact-Support Inclusion and Density in Herz Spaces

This module proves the inclusion and strong norm density of continuous and smooth compactly
supported functions `C_c(Ω; F)` and `C_c^∞(Ω; F)` in homogeneous and inhomogeneous dyadic Herz
spaces on an open subset `Ω` of a finite-dimensional real normed space `E` equipped with an
additive Haar measure `μ`.

See `PaperLib.Analysis.HerzSpace.MollifierKernel` for `herzMollifier` and its uniform operator
bounds, and `PaperLib.Analysis.HerzSpace.Mollification` for strong approximate-identity
convergence.

## Main declarations

* `MeasureTheory.memInhomHerz_of_hasCompactSupport_continuous`,
  `MeasureTheory.memHomHerz_of_hasCompactSupport_continuous`: inclusion of `C_c(Ω; F)` into
  inhomogeneous and homogeneous Herz spaces.
* `MeasureTheory.MemHomHerz.exists_contDiff_hasCompactSupport_norm_sub_lt`,
  `MeasureTheory.MemHomHerz.exists_continuous_hasCompactSupport_norm_sub_lt`: density of
  `C_c^∞(Ω; F)` and `C_c(Ω; F)` in `MemHomHerz (μ.restrict Ω) α p q` (`1 ≤ p < ∞`, `1 ≤ q < ∞`,
  arbitrary `α : ℝ`; under `-(Module.finrank ℝ E : ℝ) / p.toReal < α`, `C_c^∞(Ω; F)` and
  `C_c(Ω; F)` are genuine subspaces via `memHomHerz_of_hasCompactSupport_continuous`).
* `MeasureTheory.MemInhomHerz.exists_contDiff_hasCompactSupport_norm_sub_lt`,
  `MeasureTheory.MemInhomHerz.exists_continuous_hasCompactSupport_norm_sub_lt`: unconditional
  density of `C_c^∞(Ω; F)` and `C_c(Ω; F)` in `MemInhomHerz (μ.restrict Ω) α p q` (`1 ≤ p < ∞`,
  `1 ≤ q < ∞`, arbitrary `α : ℝ`).
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Module Set
open scoped Convolution ENNReal NNReal Topology

namespace MeasureTheory

section Density

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mem_herzBall_of_compact_aux {K : Set E} (hK : IsCompact K) :
    ∃ M : ℕ, 0 < M ∧ K ⊆ herzBall E (M : ℤ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
  have hlim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨m, hm⟩ := (hlim.eventually_gt_atTop R).exists
  refine ⟨m + 1, Nat.succ_pos m, fun x hx ↦ ?_⟩
  rw [mem_herzBall_iff, dist_zero_right]
  calc ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hx
    _ < (2 : ℝ) ^ m := hm
    _ ≤ (2 : ℝ) ^ ((m + 1 : ℕ) : ℤ) := by
        rw [zpow_natCast]
        exact pow_le_pow_right₀ one_le_two (Nat.le_succ m)

private lemma tsum_zpow_Iic_lt_top_aux {r : ℝ} (hr : 0 < r) (M : ℤ) :
    ∑' k : ℤ, (if k ≤ M then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * r)) else 0) <
      (∞ : ℝ≥0∞) := by
  have heq : (∑' k : ℤ, if k ≤ M then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * r)) else 0) =
      ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((M - m : ℤ) : ℝ) * r)) := by
    let e : ℕ ≃ ↑{k : ℤ | k ≤ M} :=
      { toFun := fun m ↦ ⟨M - m, by change M - (m : ℤ) ≤ M; omega⟩
        invFun := fun k ↦ (M - k.1).toNat
        left_inv := fun m ↦ by dsimp; omega
        right_inv := fun k ↦ by ext; dsimp; have hk : k.1 ≤ M := k.2; omega }
    have hsupp : support
        (fun k : ℤ ↦ if k ≤ M then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * r)) else 0) ⊆
        {k : ℤ | k ≤ M} := fun k hk ↦ by
      by_contra hnot
      have hnot' : ¬ k ≤ M := hnot
      exact hk (by dsimp only; rw [ite_eq_right]; exact fun h ↦ absurd h hnot')
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    have he := Equiv.tsum_eq e (fun x : ↑{k : ℤ | k ≤ M} ↦
      if (x : ℤ) ≤ M then ENNReal.ofReal ((2 : ℝ) ^ ((x : ℝ) * r)) else 0)
    rw [← he]
    refine tsum_congr fun m ↦ ?_
    simp [e, show M - (m : ℤ) ≤ M by omega]
  rw [heq]
  have hfactor : ∀ m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((M - m : ℤ) : ℝ) * r)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((M : ℝ) * r)) * (ENNReal.ofReal ((2 : ℝ) ^ (-r))) ^ m := by
    intro m
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    congr 2; push_cast; ring
  simp_rw [hfactor, ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact tsum_geometric_lt_top.mpr
    (ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hr)))

/-- Every continuous function `g : E → F` with compact support belongs to the inhomogeneous Herz
space `MemInhomHerz (μ.restrict Ω) α p q g` for all `α : ℝ`, `p : ℝ≥0∞`, and `0 < q ≤ ∞`. -/
theorem memInhomHerz_of_hasCompactSupport_continuous {Ω : Set E}
    {α : ℝ} {p q : ℝ≥0∞} (hq : 0 < q) {g : E → F} (hg : Continuous g)
    (hg_cpt : HasCompactSupport g) :
    MemInhomHerz (μ.restrict Ω) α p q g := by
  refine ⟨hg.aestronglyMeasurable.restrict, ?_⟩
  obtain ⟨M, _, hKM⟩ := mem_herzBall_of_compact_aux hg_cpt.isCompact
  have hg_zero : ∀ k : ℕ, M ≤ k →
      eLpNorm g p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1))) = 0 := by
    intro k hk
    refine eLpNorm_eq_zero_of_ae_zero ?_
    filter_upwards [ae_restrict_mem (measurableSet_herzShell _)] with x hx
    have hx_not : x ∉ tsupport g := fun hxt ↦ by
      have hxB := mem_herzBall_iff.mp (hKM hxt)
      rw [mem_herzShell_iff] at hx
      have hpow : (2 : ℝ) ^ (M : ℤ) ≤ (2 : ℝ) ^ (((k : ℤ) + 1) - 1) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      linarith [hxB, hx.1, hpow]
    exact image_eq_zero_of_notMem_tsupport hx_not
  have hmemLp_res : MemLp g p (μ.restrict Ω) := (hg.memLp_of_hasCompactSupport hg_cpt).restrict Ω
  rw [eInhomHerzNorm_eq_add_eFamLpNorm]
  have h0_lt : eLpNorm g p ((μ.restrict Ω).restrict (herzBall E 0)) < (∞ : ℝ≥0∞) :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hmemLp_res.eLpNorm_lt_top
  refine ENNReal.add_lt_top.mpr ⟨h0_lt, ?_⟩
  let u : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
    eLpNorm g p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1)))
  have hu_le : eFamLpNorm q u ≤
      eFamLpNorm q (fun k : ℕ ↦ if k < M then u k else 0) := by
    refine eFamLpNorm_mono fun k ↦ ?_
    by_cases hk : k < M
    · simp [hk]
    · simp only [hk, ↓reduceIte, u, hg_zero k (not_lt.mp hk), mul_zero, le_refl]
  refine hu_le.trans_lt ?_
  have hu_fin (k : ℕ) : u k < (∞ : ℝ≥0∞) :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hmemLp_res.eLpNorm_lt_top)
  rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
  · rw [eFamLpNorm_exponent_top]
    have hsup : ⨆ k : ℕ, (if k < M then u k else 0) ≤ ∑ k ∈ Finset.range M, u k := by
      refine iSup_le fun k ↦ ?_
      split_ifs with hk
      · exact Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.mpr hk)
      · exact zero_le
    exact hsup.trans_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ hu_fin k)
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq_top
    rw [eFamLpNorm_eq_tsum hq.ne' hq_top]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hsum_eq : (∑' k : ℕ, (if k < M then u k else 0) ^ q.toReal) =
        ∑ k ∈ Finset.range M, u k ^ q.toReal := by
      rw [tsum_eq_sum (s := Finset.range M) (f := fun k ↦ (if k < M then u k else 0) ^ q.toReal)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk; simp [hk]
      · intro k hk
        rw [Finset.mem_range] at hk; simp [hk, ENNReal.zero_rpow_of_pos hqr]
    rw [hsum_eq]
    exact (ENNReal.sum_lt_top.mpr fun k _ ↦
      ENNReal.rpow_lt_top_of_nonneg hqr.le (hu_fin k).ne).ne

/-- Every continuous function `g : E → F` with compact support belongs to the homogeneous Herz
space `MemHomHerz (μ.restrict Ω) α p q g` whenever `-(Module.finrank ℝ E : ℝ) / p.toReal < α`
(`1 ≤ p ≤ ∞`, `0 < q ≤ ∞`). Note that when `p = (∞ : ℝ≥0∞)`, `-(n : ℝ) / p.toReal = 0`, matching
`0 < α`. -/
theorem memHomHerz_of_hasCompactSupport_continuous {Ω : Set E}
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q)
    (hα : -(Module.finrank ℝ E : ℝ) / p.toReal < α)
    {g : E → F} (hg : Continuous g) (hg_cpt : HasCompactSupport g) :
    MemHomHerz (μ.restrict Ω) α p q g := by
  refine ⟨hg.aestronglyMeasurable.restrict, ?_⟩
  obtain ⟨M, _, hKM⟩ := mem_herzBall_of_compact_aux hg_cpt.isCompact
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hg_cpt
  let C' : ℝ := max C 0
  have hC' : ∀ x, ‖g x‖ ≤ C' := fun x ↦ (hC x).trans (le_max_left C 0)
  have hg_zero : ∀ k : ℤ, (M : ℤ) < k →
      eLpNorm g p ((μ.restrict Ω).restrict (herzShell E k)) = 0 := fun k hk ↦ by
    refine eLpNorm_eq_zero_of_ae_zero ?_
    filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
    have hx_not : x ∉ tsupport g := fun hxt ↦ by
      have hxB := mem_herzBall_iff.mp (hKM hxt)
      rw [mem_herzShell_iff] at hx
      have hpow : (2 : ℝ) ^ (M : ℤ) ≤ (2 : ℝ) ^ (k - 1) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      linarith [hxB, hx.1, hpow]
    exact image_eq_zero_of_notMem_tsupport hx_not
  have hω_lt : μ (Metric.ball (0 : E) 1) < (∞ : ℝ≥0∞) := measure_ball_lt_top
  let n : ℕ := Module.finrank ℝ E
  let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  let K₁ : ℝ≥0∞ := ENNReal.ofReal C' * ω ^ (1 / p.toReal)
  have hK₁_lt : K₁ < (∞ : ℝ≥0∞) :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hω_lt.ne)
  let γ : ℝ := α + (n : ℝ) / p.toReal
  have hγ : 0 < γ := by
    have hα' : -((n : ℝ) / p.toReal) < α := by simpa only [neg_div] using hα
    dsimp [γ]; linarith
  have hshell_le (k : ℤ) :
      eLpNorm g p ((μ.restrict Ω).restrict (herzShell E k)) ≤
        ENNReal.ofReal C' * (μ (herzShell E k)) ^ (1 / p.toReal) := by
    have hbd : ∀ᵐ x ∂((μ.restrict Ω).restrict (herzShell E k)),
        ‖g x‖ₑ ≤ ‖C'‖ₑ := Filter.Eventually.of_forall fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (le_max_right C 0)]
      exact ENNReal.ofReal_le_ofReal (hC' x)
    have hconst : eLpNorm g p ((μ.restrict Ω).restrict (herzShell E k)) ≤
        eLpNorm (fun _ : E ↦ C') p ((μ.restrict Ω).restrict (herzShell E k)) :=
      eLpNorm_mono_eNorm_ae hg.aestronglyMeasurable.restrict.restrict hbd
    by_cases h0m : (μ.restrict Ω).restrict (herzShell E k) = 0
    · simp [h0m]
    · refine hconst.trans ?_
      rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' h0m, Measure.restrict_apply_univ,
        Real.eNorm_of_nonneg (le_max_right C 0)]
      exact mul_le_mul_right
        (ENNReal.rpow_le_rpow (Measure.restrict_apply_le _ _) (by positivity)) _
  have hterm_le (k : ℤ) :
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm g p ((μ.restrict Ω).restrict (herzShell E k)) ≤
        if k ≤ (M : ℤ) then K₁ * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) else 0 := by
    by_cases hk : k ≤ (M : ℤ)
    · simp only [hk, ↓reduceIte]
      have hm : (μ (herzShell E k)) ^ (1 / p.toReal) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) / p.toReal))) * ω ^ (1 / p.toReal) := by
        calc (μ (herzShell E k)) ^ (1 / p.toReal)
          _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (k * (n : ℤ))) * ω) ^ (1 / p.toReal) :=
              ENNReal.rpow_le_rpow (measure_herzShell_le μ k) (by positivity)
          _ = ENNReal.ofReal ((2 : ℝ) ^ (k * (n : ℤ))) ^ (1 / p.toReal) * ω ^ (1 / p.toReal) :=
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
          _ = _ := by
              congr 1
              rw [ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _), ← Real.rpow_intCast,
                ← Real.rpow_mul two_pos.le]
              push_cast; rw [mul_assoc, mul_one_div]
      calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm g p ((μ.restrict Ω).restrict (herzShell E k))
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              (ENNReal.ofReal C' * (μ (herzShell E k)) ^ (1 / p.toReal)) :=
            mul_le_mul_right (hshell_le k) _
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              (ENNReal.ofReal C' *
                (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) / p.toReal))) *
                  ω ^ (1 / p.toReal))) :=
            mul_le_mul_right (mul_le_mul_right hm _) _
        _ = K₁ * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) := by
            have hpow : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) / p.toReal))) =
                ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
              congr 2; dsimp [γ]; ring
            dsimp [K₁]
            calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                  (ENNReal.ofReal C' *
                    (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) / p.toReal))) *
                      ω ^ (1 / p.toReal)))
              _ = (ENNReal.ofReal C' * ω ^ (1 / p.toReal)) *
                    (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) / p.toReal)))) := by ring
              _ = _ := by rw [hpow]
    · simp only [hk, ↓reduceIte, hg_zero k (lt_of_not_ge hk), mul_zero, le_refl]
  rw [eHomHerzNorm_eq_eFamLpNorm]
  refine (eFamLpNorm_mono hterm_le).trans_lt ?_
  rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
  · rw [eFamLpNorm_exponent_top]
    have hsup : ⨆ k : ℤ, (if k ≤ (M : ℤ) then
          K₁ * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) else 0) ≤
        K₁ * ENNReal.ofReal ((2 : ℝ) ^ ((M : ℝ) * γ)) := by
      refine iSup_le fun k ↦ ?_
      split_ifs with hk
      · refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hk) hγ.le)
      · exact zero_le
    exact hsup.trans_lt (ENNReal.mul_lt_top hK₁_lt ENNReal.ofReal_lt_top)
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq_top
    rw [eFamLpNorm_eq_tsum hq.ne' hq_top]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hseq_eq : (fun k : ℤ ↦
          (if k ≤ (M : ℤ) then K₁ * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) else 0) ^ q.toReal) =
        fun k : ℤ ↦ K₁ ^ q.toReal *
          if k ≤ (M : ℤ) then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (γ * q.toReal))) else 0 := by
      ext k; split_ifs
      · rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
          ← Real.rpow_mul two_pos.le, mul_assoc]
      · simp [ENNReal.zero_rpow_of_pos hqr]
    rw [hseq_eq, ENNReal.tsum_mul_left]
    exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hqr.le hK₁_lt.ne)
      (tsum_zpow_Iic_lt_top_aux (mul_pos hγ hqr) (M : ℤ))).ne

private lemma exists_smooth_bump_unit_aux (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ J : E → ℝ, Continuous J ∧ ContDiff ℝ (⊤ : ℕ∞) J ∧ HasCompactSupport J ∧
      tsupport J ⊆ Metric.closedBall 0 1 ∧ (∀ x, 0 ≤ J x) ∧ ∫ x, J x ∂μ = 1 := by
  obtain ⟨ϕ₀, hϕ₀_supp, hϕ₀_cpt, hϕ₀_smooth, hϕ₀_range, hϕ₀_zero⟩ :=
    exists_contDiff_tsupport_subset (s := Metric.ball (0 : E) 1) (x := 0) (n := (⊤ : ℕ∞))
      (Metric.ball_mem_nhds 0 zero_lt_one)
  have hϕ₀_nonneg : ∀ x, 0 ≤ ϕ₀ x := fun x ↦ (hϕ₀_range ⟨x, rfl⟩).1
  have hϕ₀_cont : Continuous ϕ₀ := hϕ₀_smooth.continuous
  have hϕ₀_int : Integrable ϕ₀ μ := hϕ₀_cont.integrable_of_hasCompactSupport hϕ₀_cpt
  have hpos_int : 0 < ∫ x, ϕ₀ x ∂μ :=
    (integral_pos_iff_support_of_nonneg hϕ₀_nonneg hϕ₀_int).mpr
      ((hϕ₀_cont.isOpen_support).measure_pos μ ⟨0, by simp [hϕ₀_zero]⟩)
  let c : ℝ := (∫ x, ϕ₀ x ∂μ)⁻¹
  have hc : 0 < c := inv_pos.mpr hpos_int
  refine ⟨fun x ↦ c * ϕ₀ x, continuous_const.mul hϕ₀_cont, contDiff_const.mul hϕ₀_smooth,
    hϕ₀_cpt.mul_left, ?_, fun x ↦ mul_nonneg hc.le (hϕ₀_nonneg x), ?_⟩
  · refine (tsupport_mul_subset_right (f := fun _ ↦ c) (g := ϕ₀)).trans
      (hϕ₀_supp.trans Metric.ball_subset_closedBall)
  · rw [integral_const_mul, inv_mul_cancel₀ hpos_int.ne']

private lemma exists_pos_mul_ofReal_le_aux {L η : ℝ≥0∞} (hL : L < ∞) (hη : η ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r * L ≤ η := by
  by_cases hη_top : η = ∞
  · exact ⟨1, one_pos, by simp [hη_top]⟩
  by_cases hL0 : L = 0
  · exact ⟨1, one_pos, by simp [hL0]⟩
  have hdiv : 0 < η / L := ENNReal.div_pos hη hL.ne
  obtain ⟨r, _, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_min hdiv zero_lt_one)
  have hr0 : 0 < r := by
    by_contra hnot; push Not at hnot
    rw [ENNReal.ofReal_of_nonpos hnot] at hr_pos
    exact (lt_irrefl 0) hr_pos
  exact ⟨r, hr0, ENNReal.mul_le_of_le_div ((hr_lt.trans_le (min_le_left _ _)).le)⟩

private lemma herzMollifier_sub_norm_le_aux [NormedSpace ℝ F] [CompleteSpace F]
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) {g : E → F} (hg_cont : Continuous g)
    {ε δ r : ℝ} (hε : 0 < ε) (hεδ : ε < δ)
    (hδ : ∀ ⦃x y : E⦄, dist x y < δ → dist (g x) (g y) < r) (x : E) :
    ‖(herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) x‖ ≤ r := by
  have hϕ_int : Integrable (herzMollifier J ε) μ :=
    (hJ_cont.herzMollifier ε).integrable_of_hasCompactSupport (hJ_cpt.herzMollifier hε)
  have hϕ_eq : ∫ t, herzMollifier J ε t ∂μ = 1 :=
    integral_herzMollifier_eq_one hJ_int hε
  have hint_g : Integrable (fun t ↦ herzMollifier J ε t • g (x - t)) μ :=
    ((hJ_cont.herzMollifier ε).smul
      (hg_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ((hJ_cpt.herzMollifier hε).smul_right)
  have hint_gx : Integrable (fun t ↦ herzMollifier J ε t • g x) μ :=
    hϕ_int.smul_const (g x)
  have hdiff_eq : (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) x =
      ∫ t, herzMollifier J ε t • (g (x - t) - g x) ∂μ := by
    have hconst : g x = ∫ t, herzMollifier J ε t • g x ∂μ := by
      rw [integral_smul_const, hϕ_eq, one_smul]
    simp only [Pi.sub_apply, convolution_def, lsmul_apply]
    conv_lhs => rw [hconst]
    rw [← integral_sub hint_g hint_gx]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [smul_sub]
  rw [hdiff_eq]
  calc ‖∫ t, herzMollifier J ε t • (g (x - t) - g x) ∂μ‖
    _ ≤ ∫ t, ‖herzMollifier J ε t • (g (x - t) - g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, herzMollifier J ε t * r ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hϕ_int.mul_const r) (.of_forall fun t ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (herzMollifier_nonneg hJ_nonneg hε t)]
        by_cases ht : t ∈ tsupport (herzMollifier J ε)
        · have ht_ball : ‖t‖ ≤ ε := by
            have := (tsupport_herzMollifier_subset hJ_supp hε) ht
            rwa [Metric.mem_closedBall, dist_zero_right] at this
          have hdist : dist (x - t) x < δ := by
            simpa [dist_eq_norm] using ht_ball.trans_lt hεδ
          have hgr : ‖g (x - t) - g x‖ < r := by simpa [dist_eq_norm] using hδ hdist
          exact mul_le_mul_of_nonneg_left hgr.le (herzMollifier_nonneg hJ_nonneg hε t)
        · have h0 : herzMollifier J ε t = 0 := image_eq_zero_of_notMem_tsupport ht
          simp only [h0, zero_mul, le_refl]
    _ = r := by rw [integral_mul_const, hϕ_eq, one_mul]

private lemma exists_contDiff_hasCompactSupport_eLpNorm_sub_lt [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {K : Set E} (hK_cpt : IsCompact K) (hK_sub : K ⊆ Ω)
    {f : E → F} (hf_mem : MemLp (K.indicator f) p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : E → F, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      eLpNorm (K.indicator f - g) p μ < ε := by
  rcases eq_or_ne ε (∞ : ℝ≥0∞) with rfl | hε_top
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
    · simp [tsupport]
    · simpa only [sub_zero] using hf_mem.eLpNorm_lt_top
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK_cpt.exists_cthickening_subset_open hΩ hK_sub
  let u : Set E := Metric.thickening (δ₀ / 2) K
  have hu_open : IsOpen u := Metric.isOpen_thickening
  have hKu : K ⊆ u := Metric.self_subset_thickening (half_pos hδ₀_pos) K
  have hu_cl : closure u ⊆ Ω := by
    refine (closure_minimal (Metric.thickening_subset_cthickening (δ₀ / 2) K)
      Metric.isClosed_cthickening).trans ?_
    exact (Metric.cthickening_mono (half_le_self hδ₀_pos.le) K).trans hδ₀_sub
  have hu_cpt : IsCompact (closure u) :=
    (hK_cpt.cthickening).of_isClosed_subset isClosed_closure
      (closure_minimal (Metric.thickening_subset_cthickening (δ₀ / 2) K)
        Metric.isClosed_cthickening)
  let ε3 : ℝ≥0∞ := ε / 3
  have hε3 : ε3 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε, by simp⟩
  obtain ⟨g₁, _, hg₁_le, hg₁_cont, _⟩ :=
    hf_mem.exists_hasCompactSupport_eLpNorm_sub_le hp_top hε3
  obtain ⟨χ, hχ_u, hχ_K, hχ_range⟩ :=
    exists_continuous_zero_one_of_isClosed hu_open.isClosed_compl hK_cpt.isClosed
      (Set.disjoint_compl_left_iff_subset.mpr hKu)
  let g₂ : E → F := fun x ↦ χ x • g₁ x
  have hg₂_cont : Continuous g₂ := χ.continuous.smul hg₁_cont
  have hg₂_supp : tsupport g₂ ⊆ closure u := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    rw [mem_support] at hx
    by_contra hx_not
    have hx_uc : x ∈ uᶜ := fun hxu ↦ hx_not (subset_closure hxu)
    have hχ0 : χ x = 0 := hχ_u hx_uc
    exact hx (by simp [g₂, hχ0])
  have hg₂_cpt : HasCompactSupport g₂ := hu_cpt.of_isClosed_subset isClosed_closure hg₂_supp
  have hg₂_sub_Ω : tsupport g₂ ⊆ Ω := hg₂_supp.trans hu_cl
  have hg₂_err : eLpNorm (K.indicator f - g₂) p μ ≤ ε3 := by
    have hmeas_diff : AEStronglyMeasurable (K.indicator f - g₂) μ :=
      hf_mem.aestronglyMeasurable.sub hg₂_cont.aestronglyMeasurable
    refine (eLpNorm_mono_eNorm_ae hmeas_diff (.of_forall fun x ↦ ?_)).trans hg₁_le
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : x ∈ K
    · simp only [Pi.sub_apply, Set.indicator_of_mem hx, g₂, hχ_K hx]
      simp
    · simp only [Pi.sub_apply, Set.indicator_of_notMem hx, zero_sub, norm_neg, g₂, norm_smul]
      have hr := hχ_range x
      rw [Real.norm_of_nonneg hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  obtain ⟨J, hJ_cont, hJ_smooth, hJ_cpt, hJ_supp, hJ_nonneg, hJ_int⟩ :=
    exists_smooth_bump_unit_aux μ
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    hg₂_cpt.isCompact.exists_cthickening_subset_open hΩ hg₂_sub_Ω
  let K_big : Set E := Metric.cthickening δ₁ (tsupport g₂)
  have hKbig_cpt : IsCompact K_big := hg₂_cpt.isCompact.cthickening
  have hKbig_lt : μ K_big ^ (1 / p.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hKbig_cpt.measure_lt_top.ne
  obtain ⟨r, hr_pos, hr_le⟩ := exists_pos_mul_ofReal_le_aux hKbig_lt
    (ENNReal.div_ne_zero.mpr ⟨hε3, by simp⟩ : ε3 / 2 ≠ 0)
  have hg₂_uc : UniformContinuous g₂ := hg₂_cpt.uniformContinuous_of_continuous hg₂_cont
  rw [Metric.uniformContinuous_iff] at hg₂_uc
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hg₂_uc r hr_pos
  let ε' : ℝ := min δ₁ δ₂ / 2
  have hε'_pos : 0 < ε' := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hε'_lt_δ₁ : ε' < δ₁ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_left _ _)
  have hε'_lt_δ₂ : ε' < δ₂ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_right _ _)
  let g : E → F := herzMollifier J ε' ⋆[lsmul ℝ ℝ, μ] g₂
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    (hJ_cpt.herzMollifier hε'_pos).contDiff_convolution_left (lsmul ℝ ℝ)
      (hJ_smooth.herzMollifier ε') hg₂_cont.locallyIntegrable
  have hg_cpt : HasCompactSupport g :=
    (hJ_cpt.herzMollifier hε'_pos).convolution (lsmul ℝ ℝ) hg₂_cpt
  have hg_supp_Kbig : tsupport g ⊆ K_big := by
    have h1 : support g ⊆ K_big := by
      intro x hx
      obtain ⟨t, ht1, ht2⟩ : ∃ t, herzMollifier J ε' t ≠ 0 ∧ g₂ (x - t) ≠ 0 := by
        by_contra hnot; push Not at hnot
        have h0 : g x = 0 := by
          dsimp [g]; rw [convolution_def]
          have hzero : (fun t ↦ (lsmul ℝ ℝ) (herzMollifier J ε' t) (g₂ (x - t))) = fun _ ↦ 0 := by
            ext t
            by_cases ht1 : herzMollifier J ε' t = 0
            · rw [lsmul_apply, ht1, zero_smul]
            · rw [lsmul_apply, hnot t ht1, smul_zero]
          rw [hzero, integral_zero]
        exact hx h0
      have ht_ball : ‖t‖ ≤ ε' := by
        have := (tsupport_herzMollifier_subset hJ_supp hε'_pos) (subset_closure ht1)
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      refine Metric.mem_cthickening_of_dist_le x (x - t) δ₁ (tsupport g₂) (subset_closure ht2) ?_
      simpa [dist_eq_norm] using ht_ball.trans hε'_lt_δ₁.le
    exact closure_minimal h1 Metric.isClosed_cthickening
  have hg_supp : tsupport g ⊆ Ω := hg_supp_Kbig.trans hδ₁_sub
  have hg_conv_err : eLpNorm (g - g₂) p μ < ε3 := by
    have hmeas_diff : AEStronglyMeasurable (g - g₂) μ :=
      hg_smooth.continuous.aestronglyMeasurable.sub hg₂_cont.aestronglyMeasurable
    have hsupp_diff : tsupport (g - g₂) ⊆ K_big := by
      refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_cthickening
      by_contra hx_not
      have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hxt ↦ hx_not (hg_supp_Kbig hxt))
      have hg₂0 : g₂ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hxt ↦ hx_not (Metric.self_subset_cthickening (tsupport g₂) hxt))
      exact hx (by simp [hg0, hg₂0])
    have hle_ind : eLpNorm (g - g₂) p μ ≤ eLpNorm (K_big.indicator (fun _ ↦ r)) p μ := by
      refine eLpNorm_mono_eNorm_ae hmeas_diff (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K_big
      · rw [Set.indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hr_pos.le]
        exact ENNReal.ofReal_le_ofReal (herzMollifier_sub_norm_le_aux hJ_cont hJ_cpt hJ_supp
          hJ_nonneg hJ_int hg₂_cont hε'_pos hε'_lt_δ₂ hδ₂ x)
      · have h0 : (g - g₂) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hxt ↦ hx (hsupp_diff hxt))
        simp [h0]
    have hind_eq : eLpNorm (K_big.indicator (fun _ ↦ r)) p μ =
        ENNReal.ofReal r * μ K_big ^ (1 / p.toReal) := by
      rw [eLpNorm_indicator_const hKbig_cpt.measurableSet.nullMeasurableSet
          (zero_lt_one.trans_le hp).ne' hp_top,
        ← ofReal_norm, Real.norm_of_nonneg hr_pos.le, mul_comm]
    have hε3_top : ε3 ≠ ∞ := ENNReal.div_ne_top hε_top (by simp)
    exact (hle_ind.trans_eq hind_eq).trans_lt (hr_le.trans_lt (ENNReal.half_lt_self hε3 hε3_top))
  have hg_err : eLpNorm (K.indicator f - g) p μ < ε := by
    have heq : K.indicator f - g = (K.indicator f - g₂) + (g₂ - g) := by
      ext x; simp [sub_add_sub_cancel]
    have htri : eLpNorm (K.indicator f - g) p μ ≤
        eLpNorm (K.indicator f - g₂) p μ + eLpNorm (g - g₂) p μ := by
      rw [heq, ← eLpNorm_neg (g - g₂), neg_sub]
      exact eLpNorm_add_le hp
    have hε3_top : ε3 ≠ ∞ := ENNReal.div_ne_top hε_top (by simp)
    have hne_top : eLpNorm (K.indicator f - g₂) p μ ≠ ∞ :=
      (hg₂_err.trans_lt (lt_of_le_of_lt le_rfl hε3_top.lt_top)).ne
    have hlt : eLpNorm (K.indicator f - g₂) p μ + eLpNorm (g - g₂) p μ < ε3 + ε3 :=
      ENNReal.add_lt_add_of_le_of_lt hne_top hg₂_err hg_conv_err
    have h23 : ε3 + ε3 ≤ ε := by
      dsimp [ε3]
      have h3 : (3 : ℝ≥0∞) * (ε / 3) = ε := ENNReal.mul_div_cancel (by simp) (by simp)
      calc ε / 3 + ε / 3 = (2 : ℝ≥0∞) * (ε / 3) := by ring
        _ ≤ (3 : ℝ≥0∞) * (ε / 3) := mul_le_mul_left (by norm_num) _
        _ = ε := h3
    exact (htri.trans_lt hlt).trans_le h23
  exact ⟨g, hg_smooth, hg_cpt, hg_supp, hg_err⟩

private lemma eFamLpNorm_le_tsum_aux {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {q : ℝ≥0∞} (hq : 1 ≤ q)
    (w : ι → ℝ≥0∞) : eFamLpNorm q w ≤ ∑' k : ι, w k := by
  refine (eFamLpNorm_le_of_le one_pos hq w).trans_eq ?_
  rw [eFamLpNorm_eq_tsum one_ne_zero ENNReal.one_ne_top]
  simp

private lemma exists_isCompact_subset_open_eLpNorm_diff_lt {Ω S : Set E} (hΩ : IsOpen Ω)
    (hS_meas : MeasurableSet S) (hS_fin : μ S < ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : E → F} (hS_memLp : MemLp (S.indicator f) p (μ.restrict Ω)) {η : ℝ≥0∞} (hη : η ≠ 0)
    (hη_top : η ≠ ∞) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∩ S ∧
      eLpNorm ((S \ K).indicator f) p (μ.restrict Ω) < η := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have h_int_fin : ∫⁻ x, ‖S.indicator f x‖ₑ ^ p.toReal ∂(μ.restrict Ω) ≠ ∞ := by
    have hlt := hS_memLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hS_memLp.aestronglyMeasurable] at hlt
    exact ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpr)).mp hlt).ne
  have hηp : η ^ p.toReal ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hη) hη_top).ne'
  obtain ⟨θ, hθ_pos, hθ⟩ := exists_pos_setLIntegral_lt_of_measure_lt h_int_fin hηp
  have h_meas_OS : MeasurableSet (Ω ∩ S) := hΩ.measurableSet.inter hS_meas
  have h_fin_OS : μ (Ω ∩ S) ≠ ∞ := ((measure_mono inter_subset_right).trans_lt hS_fin).ne
  obtain ⟨K, hK_sub, hK_cpt, _, hK_diff_lt⟩ :=
    h_meas_OS.exists_isCompact_isClosed_sdiff_lt h_fin_OS hθ_pos.ne'
  refine ⟨K, hK_cpt, hK_sub, ?_⟩
  have hind_eq : (S \ K).indicator f = (S \ K).indicator (S.indicator f) := by
    ext x; by_cases hx : x ∈ S \ K
    · simp [hx, hx.1]
    · simp [hx]
  rw [hind_eq]
  have h_meas_sk : MeasurableSet (S \ K) := hS_meas.diff hK_cpt.measurableSet
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    (hS_memLp.aestronglyMeasurable.indicator h_meas_sk)]
  have h_lint_eq : (∫⁻ x, ‖(S \ K).indicator (S.indicator f) x‖ₑ ^ p.toReal ∂(μ.restrict Ω)) =
      ∫⁻ x in S \ K, ‖S.indicator f x‖ₑ ^ p.toReal ∂(μ.restrict Ω) := by
    rw [← lintegral_indicator h_meas_sk]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S \ K
    · simp [hx]
    · simp [hx, ENNReal.zero_rpow_of_pos hpr]
  rw [h_lint_eq]
  have h_meas_lt : (μ.restrict Ω) (S \ K) < θ := by
    rw [Measure.restrict_apply h_meas_sk]
    have heq_set : (S \ K) ∩ Ω = (Ω ∩ S) \ K := by
      ext x; simp [and_comm, and_assoc]
    rwa [heq_set]
  have h_lt := hθ (S \ K) h_meas_lt
  calc (∫⁻ x in S \ K, ‖S.indicator f x‖ₑ ^ p.toReal ∂(μ.restrict Ω)) ^ (1 / p.toReal)
    _ < (η ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_lt_rpow h_lt (one_div_pos.mpr hpr)
    _ = η := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma eHomHerzNorm_sub_le_three_aux {ν : Measure E} {α : ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (f g h : E → F) :
    eHomHerzNorm ν α p q (f - h) ≤
      eHomHerzNorm ν α p q (f - g) + eHomHerzNorm ν α p q (g - h) := by
  have heq : f - h = (f - g) + (g - h) := by ext x; simp [sub_add_sub_cancel]
  rw [heq]
  exact eHomHerzNorm_add_le hp hq _ _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma eInhomHerzNorm_sub_le_three_aux {ν : Measure E} {α : ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (f g h : E → F) :
    eInhomHerzNorm ν α p q (f - h) ≤
      eInhomHerzNorm ν α p q (f - g) + eInhomHerzNorm ν α p q (g - h) := by
  have heq : f - h = (f - g) + (g - h) := by ext x; simp [sub_add_sub_cancel]
  rw [heq]
  exact eInhomHerzNorm_add_le hp hq _ _

private lemma mul_card_div_succ_lt {M : ℝ≥0∞} (hM_top : M ≠ ∞) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) (hδ_top : δ ≠ ∞) (m : ℕ) :
    (m : ℝ≥0∞) * ((M + 1) * (δ / ((M + 1) * ((m + 1 : ℕ) : ℝ≥0∞)))) < δ := by
  have hM1_ne : M + 1 ≠ 0 := by simp
  have hM1_top : M + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hM_top, by simp⟩
  have hm1_ne : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hm1_top : ((m + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := by simp
  have hden_ne : (M + 1) * ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := mul_ne_zero hM1_ne hm1_ne
  have hden_top : (M + 1) * ((m + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top hM1_top hm1_top
  let η : ℝ≥0∞ := δ / ((M + 1) * ((m + 1 : ℕ) : ℝ≥0∞))
  have hη_ne : η ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hδ, hden_top⟩
  have hη_top : η ≠ ∞ := ENNReal.div_ne_top hδ_top hden_ne
  have hprod_ne : (M + 1) * η ≠ 0 := mul_ne_zero hM1_ne hη_ne
  have hprod_top : (M + 1) * η ≠ ∞ := ENNReal.mul_ne_top hM1_top hη_top
  calc (m : ℝ≥0∞) * ((M + 1) * η)
    _ < ((m + 1 : ℕ) : ℝ≥0∞) * ((M + 1) * η) := by
        rw [mul_comm (m : ℝ≥0∞), mul_comm ((m + 1 : ℕ) : ℝ≥0∞)]
        exact ENNReal.mul_lt_mul_right hprod_ne hprod_top (Nat.cast_lt.mpr (Nat.lt_succ_self m))
    _ = ((M + 1) * ((m + 1 : ℕ) : ℝ≥0∞)) * η := by ring
    _ = δ := ENNReal.mul_div_cancel hden_ne hden_top

/-- Density of smooth compactly supported functions `C_c^∞(Ω; F)` in homogeneous Herz spaces
`MemHomHerz (μ.restrict Ω) α p q` when `1 ≤ p < ∞` and `1 ≤ q < ∞` (for any `α : ℝ`, since
compactly supported approximants stay away from `0` if needed). -/
theorem MemHomHerz.exists_contDiff_hasCompactSupport_norm_sub_lt [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} (hΩ : IsOpen Ω) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hq : 1 ≤ q) (hq_top : q ≠ ∞)
    {f : E → F} (hf : MemHomHerz (μ.restrict Ω) α p q f) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ g : E → F, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      eHomHerzNorm (μ.restrict Ω) α p q (f - g) < δ := by
  rcases eq_or_ne δ (∞ : ℝ≥0∞) with rfl | hδ_top
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
    · simp [tsupport]
    · simpa only [sub_zero] using hf.eHomHerzNorm_lt_top
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  let δ3 : ℝ≥0∞ := δ / 3
  have hδ3 : δ3 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hδ, by simp⟩
  have hδ3_top : δ3 ≠ (∞ : ℝ≥0∞) := ENNReal.div_ne_top hδ_top (by simp)
  let v : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
    eLpNorm f p ((μ.restrict Ω).restrict (herzShell E k))
  have hsum_fin : ∑' k : ℤ, v k ^ q.toReal ≠ (∞ : ℝ≥0∞) := by
    have hlt := hf.eHomHerzNorm_lt_top
    rw [eHomHerzNorm_eq_eFamLpNorm, eFamLpNorm_eq_tsum hq0 hq_top] at hlt
    exact ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hqr)).mp hlt).ne
  -- Tail vanishes along `atTop` on `Finset ℤ` via `ENNReal.tendsto_tsum_compl_atTop_zero`!
  have hlim_compl := ENNReal.tendsto_tsum_compl_atTop_zero hsum_fin
  have hlim_rpow : Tendsto (fun s : Finset ℤ ↦ (∑' b : {x // x ∉ s}, v b ^ q.toReal) ^
      (1 / q.toReal)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) ^ (1 / q.toReal) = 0 := ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqr)
    simpa only [h0] using hlim_compl.ennrpow_const (1 / q.toReal)
  obtain ⟨s₀, hs₀⟩ := (Filter.eventually_atTop.mp
    (hlim_rpow.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hδ3))))
  let N : ℕ := s₀.sup Int.natAbs
  let fin_M : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hs₀_sub : s₀ ⊆ fin_M := by
    intro k hk
    have hle : k.natAbs ≤ N := Finset.le_sup hk
    rw [Finset.mem_Icc]
    omega
  have h_tail_fin : (∑' b : {x // x ∉ fin_M}, v b ^ q.toReal) ^ (1 / q.toReal) < δ3 :=
    hs₀ fin_M hs₀_sub
  let S : Set E := ⋃ k ∈ fin_M, herzShell E k
  have hS_meas : MeasurableSet S :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_herzShell k
  have hS_fin : μ S < (∞ : ℝ≥0∞) := by
    refine (measure_biUnion_finset_le _ _).trans_lt ?_
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
    exact ((measure_herzShell_le μ k).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top))
  have hmem_shell (k : ℤ) : eLpNorm f p ((μ.restrict Ω).restrict (herzShell E k)) < (∞ : ℝ≥0∞) := by
    have hv := le_eFamLpNorm (zero_lt_one.trans_le hq) v k
    rw [← eHomHerzNorm_eq_eFamLpNorm] at hv
    have hfin := hv.trans_lt hf.eHomHerzNorm_lt_top
    have hpos_w : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
    by_contra hnot; rw [not_lt, top_le_iff] at hnot
    exact hfin.ne (by dsimp [v]; rw [hnot, ENNReal.mul_top hpos_w])
  have hS_memLp : MemLp (S.indicator f) p (μ.restrict Ω) := by
    rw [memLp_iff]
    have h_eq : S.indicator f = ∑ k ∈ fin_M, (herzShell E k).indicator f := by
      ext x; rw [Finset.sum_apply]
      by_cases hx : x ∈ S
      · obtain ⟨k₀, hk₀, hxk₀⟩ := mem_iUnion₂.mp hx
        rw [Set.indicator_of_mem hx, Finset.sum_eq_single k₀]
        · exact (Set.indicator_of_mem hxk₀ f).symm
        · intro k _ hk_ne
          exact Set.indicator_of_notMem
            (Set.disjoint_right.mp (pairwiseDisjoint_herzShell trivial trivial hk_ne) hxk₀) _
        · intro hnot; exact absurd hk₀ hnot
      · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero]
        intro k hk
        exact Set.indicator_of_notMem (fun hxk ↦ hx (mem_iUnion₂.mpr ⟨k, hk, hxk⟩)) _
    have h_le : eLpNorm (S.indicator f) p (μ.restrict Ω) ≤
        ∑ k ∈ fin_M, eLpNorm f p ((μ.restrict Ω).restrict (herzShell E k)) := by
      rw [h_eq]
      refine (eLpNorm_sum_le hp).trans ?_
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzShell k).nullMeasurableSet]
    exact h_le.trans_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ hmem_shell k)
  let cMax : ℝ≥0∞ := fin_M.sup fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α))
  have hcMax_lt : cMax < (∞ : ℝ≥0∞) :=
    (Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0∞) < ∞)).mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  let η : ℝ≥0∞ := δ3 / ((cMax + 1) * ((fin_M.card + 1 : ℕ) : ℝ≥0∞))
  have hη : η ≠ 0 := ENNReal.div_ne_zero.mpr
    ⟨hδ3, ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hcMax_lt.ne, by simp⟩) (by simp)⟩
  have hη_top : η ≠ ∞ := ENNReal.div_ne_top hδ3_top
    (mul_ne_zero (by simp) (by positivity))
  obtain ⟨K₀, hK₀_cpt, hK₀_sub_OS, hm⟩ :=
    exists_isCompact_subset_open_eLpNorm_diff_lt hΩ hS_meas hS_fin hp hp_top hS_memLp hη hη_top
  have hK₀_sub : K₀ ⊆ Ω := hK₀_sub_OS.trans inter_subset_left
  have hK₀_sub_S : K₀ ⊆ S := hK₀_sub_OS.trans inter_subset_right
  have hK₀_meas : MeasurableSet K₀ := hK₀_cpt.measurableSet
  have hK₀_memLp : MemLp (K₀.indicator f) p μ := by
    rw [memLp_iff]
    have h_le : eLpNorm (K₀.indicator f) p μ ≤ eLpNorm (S.indicator f) p (μ.restrict Ω) := by
      have h_eq : eLpNorm (K₀.indicator f) p μ = eLpNorm (K₀.indicator f) p (μ.restrict Ω) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hK₀_meas.nullMeasurableSet,
          eLpNorm_indicator_eq_eLpNorm_restrict hK₀_meas.nullMeasurableSet,
          Measure.restrict_restrict_of_subset hK₀_sub]
      rw [h_eq]
      refine eLpNorm_mono_eNorm_ae
        ((aestronglyMeasurable_indicator_iff hK₀_meas).mpr
          ((Measure.restrict_restrict_of_subset hK₀_sub).symm ▸ hf.1.restrict))
        (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K₀
      · simp [hx, hK₀_sub_S hx]
      · simp [hx]
    exact h_le.trans_lt hS_memLp.eLpNorm_lt_top
  let Ω' : Set E := Ω ∩ herzBall E ((N : ℤ) + 1) ∩
    (Metric.closedBall (0 : E) ((2 : ℝ) ^ (-(N : ℤ) - 2)))ᶜ
  have hΩ'_open : IsOpen Ω' :=
    (hΩ.inter Metric.isOpen_ball).inter Metric.isClosed_closedBall.isOpen_compl
  have hK₀_sub_Ω' : K₀ ⊆ Ω' := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hK₀_sub_S hx)
    rw [Finset.mem_Icc] at hk; rw [mem_herzShell_iff] at hxk
    refine ⟨⟨hK₀_sub hx, ?_⟩, ?_⟩
    · rw [mem_herzBall_iff]
      exact hxk.2.trans_le (zpow_le_zpow_right₀ one_le_two (by omega))
    · intro hxcb
      rw [Metric.mem_closedBall] at hxcb
      have hpow : (2 : ℝ) ^ (-(N : ℤ) - 2) < (2 : ℝ) ^ (k - 1) :=
        zpow_lt_zpow_right₀ one_lt_two (by omega)
      linarith [hxcb, hxk.1, hpow]
  let fin_G : Finset ℤ := Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)
  let cMax₁ : ℝ≥0∞ := fin_G.sup fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α))
  have hcMax₁_lt : cMax₁ < (∞ : ℝ≥0∞) :=
    (Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0∞) < ∞)).mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  let ε_g : ℝ≥0∞ := δ3 / ((cMax₁ + 1) * ((fin_G.card + 1 : ℕ) : ℝ≥0∞))
  have hε_g : ε_g ≠ 0 := ENNReal.div_ne_zero.mpr
    ⟨hδ3, ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hcMax₁_lt.ne, by simp⟩) (by simp)⟩
  obtain ⟨g, hg_smooth, hg_cpt, hg_supp', hg_err⟩ :=
    exists_contDiff_hasCompactSupport_eLpNorm_sub_lt hΩ'_open hp hp_top hK₀_cpt hK₀_sub_Ω'
      hK₀_memLp hε_g
  have hg_supp : tsupport g ⊆ Ω := hg_supp'.trans (inter_subset_left.trans inter_subset_left)
  have h_err1 : eHomHerzNorm (μ.restrict Ω) α p q (f - K₀.indicator f) < δ3 + δ3 := by
    let u_tail : ℤ → ℝ≥0∞ := fun k ↦ if k ∈ fin_M then 0 else v k
    let u_mid : ℤ → ℝ≥0∞ := fun k ↦
      if k ∈ fin_M then
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzShell E k))
      else 0
    have h_pt (k : ℤ) :
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzShell E k)) ≤
          u_mid k + u_tail k := by
      by_cases hk : k ∈ fin_M
      · simp [u_mid, u_tail, hk]
      · simp only [u_mid, u_tail, hk, ↓reduceIte, zero_add]
        refine mul_le_mul_right ?_ _
        refine eLpNorm_mono_eNorm_ae (hf.1.sub (hf.1.indicator hK₀_meas)).restrict
          (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ K₀ <;> simp [hx]
    have h_tail_lt : eFamLpNorm q u_tail < δ3 := by
      rw [eFamLpNorm_eq_tsum hq0 hq_top]
      have hsupp : support (fun k : ℤ ↦ u_tail k ^ q.toReal) ⊆ {x : ℤ | x ∉ fin_M} := by
        intro k hk; by_contra hnot
        have hmem : k ∈ fin_M := not_not.mp hnot
        exact hk (by simp [u_tail, hmem, ENNReal.zero_rpow_of_pos hqr])
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      have hcongr : (∑' x : ↑{x : ℤ | x ∉ fin_M}, u_tail x.1 ^ q.toReal) =
          ∑' b : {x : ℤ // x ∉ fin_M}, v b.1 ^ q.toReal := by
        refine tsum_congr fun b ↦ ?_
        have hb : b.1 ∉ fin_M := b.2
        simp [u_tail, hb]
      rw [hcongr]
      exact h_tail_fin
    have h_mid_lt : eFamLpNorm q u_mid < δ3 := by
      have hsum_eq : ∑' k : ℤ, u_mid k = ∑ k ∈ fin_M, u_mid k :=
        tsum_eq_sum fun k hk ↦ by simp [u_mid, hk]
      have hterm_le (k : ℤ) (hk : k ∈ fin_M) : u_mid k ≤ (cMax + 1) * η := by
        simp only [u_mid, hk, ↓reduceIte]
        have hw_le : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) ≤ cMax + 1 :=
          (Finset.le_sup (f := fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α))) hk).trans
            le_self_add
        have he_le : eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzShell E k)) ≤
            eLpNorm ((S \ K₀).indicator f) p (μ.restrict Ω) := by
          rw [← eLpNorm_indicator_eq_eLpNorm_restrict
            (measurableSet_herzShell k).nullMeasurableSet]
          refine eLpNorm_mono_eNorm_ae
            ((hf.1.sub (hf.1.indicator hK₀_meas)).indicator (measurableSet_herzShell k))
            (.of_forall fun x ↦ ?_)
          by_cases hxk : x ∈ herzShell E k
          · have hxS : x ∈ S := mem_iUnion₂.mpr ⟨k, hk, hxk⟩
            by_cases hxK₀ : x ∈ K₀ <;> simp [hxk, hxK₀, hxS]
          · simp [hxk]
        exact mul_le_mul hw_le (he_le.trans hm.le) zero_le zero_le
      calc eFamLpNorm q u_mid
        _ ≤ ∑' k : ℤ, u_mid k := eFamLpNorm_le_tsum_aux hq u_mid
        _ = ∑ k ∈ fin_M, u_mid k := hsum_eq
        _ ≤ ∑ _ ∈ fin_M, (cMax + 1) * η := Finset.sum_le_sum hterm_le
        _ = (fin_M.card : ℝ≥0∞) * ((cMax + 1) * η) := by simp
        _ < δ3 := mul_card_div_succ_lt hcMax_lt.ne hδ3 hδ3_top fin_M.card
    rw [eHomHerzNorm_eq_eFamLpNorm]
    refine ((eFamLpNorm_mono h_pt).trans (eFamLpNorm_add_le hq u_mid u_tail)).trans_lt ?_
    exact ENNReal.add_lt_add h_mid_lt h_tail_lt
  have h_err2 : eHomHerzNorm (μ.restrict Ω) α p q (K₀.indicator f - g) < δ3 := by
    let u_g : ℤ → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm (K₀.indicator f - g) p ((μ.restrict Ω).restrict (herzShell E k))
    have hu_g_zero (k : ℤ) (hk : k ∉ fin_G) : u_g k = 0 := by
      dsimp [u_g]
      have he0 : eLpNorm (K₀.indicator f - g) p ((μ.restrict Ω).restrict (herzShell E k)) = 0 := by
        refine eLpNorm_eq_zero_of_ae_zero ?_
        filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hxk
        have hx_not_Ω' : x ∉ Ω' := fun hxt ↦ by
          rw [Finset.mem_Icc] at hk; push Not at hk
          by_cases h1 : -(N : ℤ) - 1 ≤ k
          · have hk_gt : (N : ℤ) + 1 < k := hk h1
            have hxB := mem_herzBall_iff.mp hxt.1.2
            rw [mem_herzShell_iff] at hxk
            have hpow : (2 : ℝ) ^ ((N : ℤ) + 1) ≤ (2 : ℝ) ^ (k - 1) :=
              zpow_le_zpow_right₀ one_le_two (by omega)
            linarith [hxB, hxk.1, hpow]
          · push Not at h1
            apply hxt.2
            rw [mem_herzShell_iff] at hxk; rw [Metric.mem_closedBall]
            exact hxk.2.le.trans (zpow_le_zpow_right₀ one_le_two (by omega))
        have hxK₀ : x ∉ K₀ := fun hx0 ↦ hx_not_Ω' (hK₀_sub_Ω' hx0)
        have hxg : g x = 0 := by
          by_contra hne; exact hx_not_Ω' (hg_supp' (subset_closure hne))
        simp [hxK₀, hxg]
      rw [he0, mul_zero]
    have hsum_eq : ∑' k : ℤ, u_g k = ∑ k ∈ fin_G, u_g k :=
      tsum_eq_sum fun k hk ↦ hu_g_zero k hk
    have hterm_le (k : ℤ) (hk : k ∈ fin_G) : u_g k ≤ (cMax₁ + 1) * ε_g := by
      dsimp [u_g]
      have hw_le : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) ≤ cMax₁ + 1 :=
        (Finset.le_sup (f := fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α))) hk).trans
          le_self_add
      have he_le : eLpNorm (K₀.indicator f - g) p ((μ.restrict Ω).restrict (herzShell E k)) ≤
          eLpNorm (K₀.indicator f - g) p μ :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
      exact mul_le_mul hw_le (he_le.trans hg_err.le) zero_le zero_le
    rw [eHomHerzNorm_eq_eFamLpNorm]
    calc eFamLpNorm q u_g
      _ ≤ ∑' k : ℤ, u_g k := eFamLpNorm_le_tsum_aux hq u_g
      _ = ∑ k ∈ fin_G, u_g k := hsum_eq
      _ ≤ ∑ _ ∈ fin_G, (cMax₁ + 1) * ε_g := Finset.sum_le_sum hterm_le
      _ = (fin_G.card : ℝ≥0∞) * ((cMax₁ + 1) * ε_g) := by simp
      _ < δ3 := mul_card_div_succ_lt hcMax₁_lt.ne hδ3 hδ3_top fin_G.card
  refine ⟨g, hg_smooth, hg_cpt, hg_supp, ?_⟩
  calc eHomHerzNorm (μ.restrict Ω) α p q (f - g)
    _ ≤ eHomHerzNorm (μ.restrict Ω) α p q (f - K₀.indicator f) +
          eHomHerzNorm (μ.restrict Ω) α p q (K₀.indicator f - g) :=
        eHomHerzNorm_sub_le_three_aux hp hq f (K₀.indicator f) g
    _ < (δ3 + δ3) + δ3 := ENNReal.add_lt_add h_err1 h_err2
    _ = δ := by
        dsimp [δ3]
        have h3 : (3 : ℝ≥0∞) * (δ / 3) = δ := ENNReal.mul_div_cancel (by simp) (by simp)
        calc δ / 3 + δ / 3 + δ / 3 = (3 : ℝ≥0∞) * (δ / 3) := by ring
          _ = δ := h3

/-- Density of continuous compactly supported functions `C_c(Ω; F)` in homogeneous Herz spaces
`MemHomHerz (μ.restrict Ω) α p q` when `1 ≤ p < ∞` and `1 ≤ q < ∞`. -/
theorem MemHomHerz.exists_continuous_hasCompactSupport_norm_sub_lt [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set E} (hΩ : IsOpen Ω) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (hq : 1 ≤ q) (hq_top : q ≠ ∞)
    {f : E → F} (hf : MemHomHerz (μ.restrict Ω) α p q f) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ g : E → F, Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      eHomHerzNorm (μ.restrict Ω) α p q (f - g) < δ := by
  obtain ⟨g, hg_smooth, hg_cpt, hg_supp, hg_lt⟩ :=
    hf.exists_contDiff_hasCompactSupport_norm_sub_lt hΩ hp hp_top hq hq_top hδ
  exact ⟨g, hg_smooth.continuous, hg_cpt, hg_supp, hg_lt⟩

/-- Unconditional density of smooth compactly supported functions `C_c^∞(Ω; F)` in inhomogeneous
Herz spaces `MemInhomHerz (μ.restrict Ω) α p q` when `1 ≤ p < ∞` and `1 ≤ q < ∞`. -/
theorem MemInhomHerz.exists_contDiff_hasCompactSupport_norm_sub_lt [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set E} (hΩ : IsOpen Ω) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (hq : 1 ≤ q) (hq_top : q ≠ ∞)
    {f : E → F} (hf : MemInhomHerz (μ.restrict Ω) α p q f) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ g : E → F, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      eInhomHerzNorm (μ.restrict Ω) α p q (f - g) < δ := by
  rcases eq_or_ne δ (∞ : ℝ≥0∞) with rfl | hδ_top
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
    · simp [tsupport]
    · simpa only [sub_zero] using hf.eInhomHerzNorm_lt_top
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  let δ3 : ℝ≥0∞ := δ / 3
  have hδ3 : δ3 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hδ, by simp⟩
  have hδ3_top : δ3 ≠ (∞ : ℝ≥0∞) := ENNReal.div_ne_top hδ_top (by simp)
  let v : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
    eLpNorm f p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1)))
  have hfin_tot := hf.eInhomHerzNorm_lt_top
  rw [eInhomHerzNorm_eq_add_eFamLpNorm] at hfin_tot
  have h0_lt : eLpNorm f p ((μ.restrict Ω).restrict (herzBall E 0)) < (∞ : ℝ≥0∞) :=
    (ENNReal.add_lt_top.mp hfin_tot).1
  have hsum_fin : ∑' k : ℕ, v k ^ q.toReal ≠ (∞ : ℝ≥0∞) := by
    have hlt := (ENNReal.add_lt_top.mp hfin_tot).2
    rw [eFamLpNorm_eq_tsum hq0 hq_top] at hlt
    exact ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hqr)).mp hlt).ne
  have hlim_compl := ENNReal.tendsto_tsum_compl_atTop_zero hsum_fin
  have hlim_rpow : Tendsto (fun s : Finset ℕ ↦ (∑' b : {x // x ∉ s}, v b ^ q.toReal) ^
      (1 / q.toReal)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) ^ (1 / q.toReal) = 0 := ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqr)
    simpa only [h0] using hlim_compl.ennrpow_const (1 / q.toReal)
  obtain ⟨s₀, hs₀⟩ := (Filter.eventually_atTop.mp
    (hlim_rpow.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hδ3))))
  let N : ℕ := s₀.sup id + 1
  have hs₀_sub : s₀ ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have h_tail_fin : (∑' b : {x // x ∉ Finset.range N}, v b ^ q.toReal) ^ (1 / q.toReal) < δ3 :=
    hs₀ (Finset.range N) hs₀_sub
  let B_N : Set E := herzBall E (N : ℤ)
  have hBN_meas : MeasurableSet B_N := measurableSet_herzBall N
  have hBN_fin : μ B_N < ∞ := by
    dsimp [B_N]; rw [herzBall_def]; exact measure_ball_lt_top
  have hmem_shell (k : ℕ) :
      eLpNorm f p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1))) < (∞ : ℝ≥0∞) := by
    have hv := le_eFamLpNorm (zero_lt_one.trans_le hq) v k
    have hfin := hv.trans_lt (ENNReal.add_lt_top.mp hfin_tot).2
    have hpos_w : ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
    by_contra hnot; rw [not_lt, top_le_iff] at hnot
    exact hfin.ne (by dsimp [v]; rw [hnot, ENNReal.mul_top hpos_w])
  have hBN_eq_union : B_N = herzBall E 0 ∪ ⋃ k ∈ Finset.range N, herzShell E ((k : ℤ) + 1) := by
    ext x; constructor
    · intro hx
      by_cases hx0 : x ∈ herzBall E 0
      · exact Or.inl hx0
      · right
        have hnz : x ≠ 0 := fun h0 ↦ hx0 (by simp [h0, mem_herzBall_iff])
        have hx_c : x ∈ ({0} : Set E)ᶜ := hnz
        rw [← iUnion_herzShell_eq_compl_zero] at hx_c
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hx_c
        have hj1 : 1 ≤ j := by
          by_contra hnot; push Not at hnot; apply hx0
          rw [mem_herzShell_iff] at hxj; rw [mem_herzBall_iff]
          have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
          rw [zpow_zero] at hpow ⊢
          exact hxj.2.trans_le hpow
        have hjN : j ≤ (N : ℤ) := by
          by_contra hnot; push Not at hnot
          have hxB := mem_herzBall_iff.mp hx; rw [mem_herzShell_iff] at hxj
          have hpow : (2 : ℝ) ^ (N : ℤ) ≤ (2 : ℝ) ^ (j - 1) :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          linarith [hxB, hxj.1, hpow]
        refine mem_iUnion₂.mpr ⟨(j - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        have heq_j : (((j - 1).toNat : ℤ) + 1) = j := by omega
        rwa [heq_j]
    · rintro (hx0 | hxS)
      · rw [mem_herzBall_iff] at hx0 ⊢
        exact hx0.trans_le (zpow_le_zpow_right₀ one_le_two (by omega))
      · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxS
        rw [Finset.mem_range] at hk; rw [mem_herzShell_iff] at hxk; rw [mem_herzBall_iff]
        exact hxk.2.trans_le (zpow_le_zpow_right₀ one_le_two (by omega))
  have hBN_memLp : MemLp (B_N.indicator f) p (μ.restrict Ω) := by
    rw [memLp_iff]
    have h_ind : B_N.indicator f = (herzBall E 0).indicator f +
        ∑ k ∈ Finset.range N, (herzShell E ((k : ℤ) + 1)).indicator f := by
      ext x; rw [Pi.add_apply, Finset.sum_apply]
      by_cases hx : x ∈ B_N
      · rw [Set.indicator_of_mem hx]
        rcases hBN_eq_union ▸ hx with hx0 | hxS
        · rw [Set.indicator_of_mem hx0, Finset.sum_eq_zero]
          · simp
          · intro k _; refine Set.indicator_of_notMem (fun hxk ↦ ?_) _
            rw [mem_herzBall_iff, zpow_zero] at hx0; rw [mem_herzShell_iff] at hxk
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((k : ℤ) + 1) - 1) :=
              one_le_zpow₀ one_le_two (by omega)
            linarith [hx0, hxk.1, h1]
        · obtain ⟨k₀, hk₀, hxk₀⟩ := mem_iUnion₂.mp hxS
          have hnot0 : x ∉ herzBall E 0 := fun hx0 ↦ by
            rw [mem_herzBall_iff, zpow_zero] at hx0; rw [mem_herzShell_iff] at hxk₀
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((k₀ : ℤ) + 1) - 1) :=
              one_le_zpow₀ one_le_two (by omega)
            linarith [hx0, hxk₀.1, h1]
          rw [Set.indicator_of_notMem hnot0, zero_add, Finset.sum_eq_single k₀]
          · exact (Set.indicator_of_mem hxk₀ f).symm
          · intro k _ hk_ne
            have hne_z : ((k : ℤ) + 1) ≠ ((k₀ : ℤ) + 1) := by omega
            exact Set.indicator_of_notMem
              (Set.disjoint_right.mp (pairwiseDisjoint_herzShell trivial trivial hne_z) hxk₀) _
          · intro hnot; exact absurd hk₀ hnot
      · have hnot0 : x ∉ herzBall E 0 := fun hx0 ↦ hx (hBN_eq_union ▸ Or.inl hx0)
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot0, zero_add,
          Finset.sum_eq_zero]
        intro k hk
        exact Set.indicator_of_notMem
          (fun hxk ↦ hx (hBN_eq_union ▸ Or.inr (mem_iUnion₂.mpr ⟨k, hk, hxk⟩))) _
    have h_le : eLpNorm (B_N.indicator f) p (μ.restrict Ω) ≤
        eLpNorm f p ((μ.restrict Ω).restrict (herzBall E 0)) +
          ∑ k ∈ Finset.range N,
            eLpNorm f p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1))) := by
      rw [h_ind]
      refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
      · rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzBall 0).nullMeasurableSet]
      · refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzShell _).nullMeasurableSet]
    exact h_le.trans_lt (ENNReal.add_lt_top.mpr
      ⟨h0_lt, ENNReal.sum_lt_top.mpr fun k _ ↦ hmem_shell k⟩)
  let cMax : ℝ≥0∞ := (Finset.range N).sup fun k : ℕ ↦
    ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α))
  have hcMax_lt : cMax < (∞ : ℝ≥0∞) :=
    (Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0∞) < ∞)).mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  let η : ℝ≥0∞ := δ3 / ((cMax + 1) * ((N + 2 : ℕ) : ℝ≥0∞))
  have hη : η ≠ 0 := ENNReal.div_ne_zero.mpr
    ⟨hδ3, ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hcMax_lt.ne, by simp⟩) (by simp)⟩
  have hη_top : η ≠ ∞ := ENNReal.div_ne_top hδ3_top (mul_ne_zero (by simp) (by positivity))
  obtain ⟨K₀, hK₀_cpt, hK₀_sub_OB, hm⟩ :=
    exists_isCompact_subset_open_eLpNorm_diff_lt hΩ hBN_meas hBN_fin hp hp_top hBN_memLp hη hη_top
  have hK₀_sub : K₀ ⊆ Ω := hK₀_sub_OB.trans inter_subset_left
  have hK₀_sub_B : K₀ ⊆ B_N := hK₀_sub_OB.trans inter_subset_right
  have hK₀_meas : MeasurableSet K₀ := hK₀_cpt.measurableSet
  have hK₀_memLp : MemLp (K₀.indicator f) p μ := by
    rw [memLp_iff]
    have h_le : eLpNorm (K₀.indicator f) p μ ≤ eLpNorm (B_N.indicator f) p (μ.restrict Ω) := by
      have h_eq : eLpNorm (K₀.indicator f) p μ = eLpNorm (K₀.indicator f) p (μ.restrict Ω) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hK₀_meas.nullMeasurableSet,
          eLpNorm_indicator_eq_eLpNorm_restrict hK₀_meas.nullMeasurableSet,
          Measure.restrict_restrict_of_subset hK₀_sub]
      rw [h_eq]
      refine eLpNorm_mono_eNorm_ae
        ((aestronglyMeasurable_indicator_iff hK₀_meas).mpr
          ((Measure.restrict_restrict_of_subset hK₀_sub).symm ▸ hf.1.restrict))
        (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K₀
      · simp [hx, hK₀_sub_B hx]
      · simp [hx]
    exact h_le.trans_lt hBN_memLp.eLpNorm_lt_top
  let Ω' : Set E := Ω ∩ herzBall E ((N : ℤ) + 1)
  have hΩ'_open : IsOpen Ω' := hΩ.inter Metric.isOpen_ball
  have hK₀_sub_Ω' : K₀ ⊆ Ω' := fun x hx ↦ ⟨hK₀_sub hx, by
    have hxB := mem_herzBall_iff.mp (hK₀_sub_B hx)
    rw [mem_herzBall_iff]
    exact hxB.trans_le (zpow_le_zpow_right₀ one_le_two (by omega))⟩
  let cMax₁ : ℝ≥0∞ := (Finset.range (N + 1)).sup fun k : ℕ ↦
    ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α))
  have hcMax₁_lt : cMax₁ < (∞ : ℝ≥0∞) :=
    (Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0∞) < ∞)).mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  let ε_g : ℝ≥0∞ := δ3 / ((cMax₁ + 1) * ((N + 3 : ℕ) : ℝ≥0∞))
  have hε_g : ε_g ≠ 0 := ENNReal.div_ne_zero.mpr
    ⟨hδ3, ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hcMax₁_lt.ne, by simp⟩) (by simp)⟩
  obtain ⟨g, hg_smooth, hg_cpt, hg_supp', hg_err⟩ :=
    exists_contDiff_hasCompactSupport_eLpNorm_sub_lt hΩ'_open hp hp_top hK₀_cpt hK₀_sub_Ω'
      hK₀_memLp hε_g
  have hg_supp : tsupport g ⊆ Ω := hg_supp'.trans inter_subset_left
  have h_err1 : eInhomHerzNorm (μ.restrict Ω) α p q (f - K₀.indicator f) < δ3 + δ3 := by
    rw [eInhomHerzNorm_eq_add_eFamLpNorm]
    let u_tail : ℕ → ℝ≥0∞ := fun k ↦ if k ∈ Finset.range N then 0 else v k
    let u_mid : ℕ → ℝ≥0∞ := fun k ↦
      if k ∈ Finset.range N then
        ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
          eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1)))
      else 0
    have h_pt (k : ℕ) :
        ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
            eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1))) ≤
          u_mid k + u_tail k := by
      by_cases hk : k ∈ Finset.range N
      · dsimp [u_mid, u_tail]
        simp only [hk, ↓reduceIte, add_zero, le_rfl]
      · simp only [u_mid, u_tail, hk, ↓reduceIte, zero_add]
        refine mul_le_mul_right ?_ _
        refine eLpNorm_mono_eNorm_ae (hf.1.sub (hf.1.indicator hK₀_meas)).restrict
          (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ K₀ <;> simp [hx]
    have h_tail_lt : eFamLpNorm q u_tail < δ3 := by
      rw [eFamLpNorm_eq_tsum hq0 hq_top]
      have hsupp : support (fun k : ℕ ↦ u_tail k ^ q.toReal) ⊆
          {x : ℕ | x ∉ Finset.range N} := by
        intro k hk; by_contra hnot
        have hmem : k ∈ Finset.range N := not_not.mp hnot
        exact hk (by dsimp [u_tail]; simp [hmem, ENNReal.zero_rpow_of_pos hqr])
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      have hcongr : (∑' x : ↑{x : ℕ | x ∉ Finset.range N}, u_tail x.1 ^ q.toReal) =
          ∑' b : {x : ℕ // x ∉ Finset.range N}, v b.1 ^ q.toReal := by
        refine tsum_congr fun b ↦ ?_
        have hb : b.1 ∉ Finset.range N := b.2
        dsimp [u_tail]; simp only [hb, ↓reduceIte]
      rw [hcongr]; exact h_tail_fin
    have h0_le_η : eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzBall E 0)) ≤
        (cMax + 1) * η := by
      have h1 : eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzBall E 0)) ≤
          eLpNorm ((B_N \ K₀).indicator f) p (μ.restrict Ω) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzBall 0).nullMeasurableSet]
        refine eLpNorm_mono_eNorm_ae
          ((hf.1.sub (hf.1.indicator hK₀_meas)).indicator (measurableSet_herzBall 0))
          (.of_forall fun x ↦ ?_)
        by_cases hx0 : x ∈ herzBall E 0
        · have hxB : x ∈ B_N := hBN_eq_union ▸ Or.inl hx0
          by_cases hxK : x ∈ K₀ <;> simp [hx0, hxB, hxK]
        · simp [hx0]
      exact (h1.trans hm.le).trans (le_mul_of_one_le_left zero_le (by simp))
    have hmid_le : eFamLpNorm q u_mid ≤ (N : ℝ≥0∞) * ((cMax + 1) * η) := by
      have hsum_eq : ∑' k : ℕ, u_mid k = ∑ k ∈ Finset.range N, u_mid k :=
        tsum_eq_sum fun k hk ↦ by dsimp [u_mid]; simp only [hk, ↓reduceIte]
      have hterm (k : ℕ) (hk : k ∈ Finset.range N) : u_mid k ≤ (cMax + 1) * η := by
        dsimp [u_mid]; simp only [hk, ↓reduceIte]
        have hw_le : ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) ≤ cMax + 1 :=
          (Finset.le_sup (f := fun j : ℕ ↦
            ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * α))) hk).trans le_self_add
        have he_le : eLpNorm (f - K₀.indicator f) p
            ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1))) ≤
            eLpNorm ((B_N \ K₀).indicator f) p (μ.restrict Ω) := by
          rw [← eLpNorm_indicator_eq_eLpNorm_restrict
            (measurableSet_herzShell _).nullMeasurableSet]
          refine eLpNorm_mono_eNorm_ae
            ((hf.1.sub (hf.1.indicator hK₀_meas)).indicator (measurableSet_herzShell _))
            (.of_forall fun x ↦ ?_)
          by_cases hxk : x ∈ herzShell E ((k : ℤ) + 1)
          · have hxB : x ∈ B_N := hBN_eq_union ▸ Or.inr (mem_iUnion₂.mpr ⟨k, hk, hxk⟩)
            by_cases hxK : x ∈ K₀ <;> simp [hxk, hxB, hxK]
          · simp [hxk]
        exact mul_le_mul hw_le (he_le.trans hm.le) zero_le zero_le
      calc eFamLpNorm q u_mid
        _ ≤ ∑' k : ℕ, u_mid k := eFamLpNorm_le_tsum_aux hq u_mid
        _ = ∑ k ∈ Finset.range N, u_mid k := hsum_eq
        _ ≤ ∑ _ ∈ Finset.range N, (cMax + 1) * η := Finset.sum_le_sum hterm
        _ = (N : ℝ≥0∞) * ((cMax + 1) * η) := by simp
    have h_first_lt : eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzBall E 0)) +
        eFamLpNorm q u_mid < δ3 := by
      calc eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzBall E 0)) +
            eFamLpNorm q u_mid
        _ ≤ (cMax + 1) * η + (N : ℝ≥0∞) * ((cMax + 1) * η) := add_le_add h0_le_η hmid_le
        _ = ((N + 1 : ℕ) : ℝ≥0∞) * ((cMax + 1) * η) := by push_cast; ring
        _ < δ3 := mul_card_div_succ_lt hcMax_lt.ne hδ3 hδ3_top (N + 1)
    calc eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzBall E 0)) + _
      _ ≤ eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzBall E 0)) +
            (eFamLpNorm q u_mid + eFamLpNorm q u_tail) :=
          add_le_add_right ((eFamLpNorm_mono h_pt).trans (eFamLpNorm_add_le hq _ _)) _
      _ = (eLpNorm (f - K₀.indicator f) p ((μ.restrict Ω).restrict (herzBall E 0)) +
            eFamLpNorm q u_mid) + eFamLpNorm q u_tail := by rw [add_assoc]
      _ < δ3 + δ3 := ENNReal.add_lt_add h_first_lt h_tail_lt
  have h_err2 : eInhomHerzNorm (μ.restrict Ω) α p q (K₀.indicator f - g) < δ3 := by
    rw [eInhomHerzNorm_eq_add_eFamLpNorm]
    let u_g : ℕ → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (K₀.indicator f - g) p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1)))
    have hu_g_zero (k : ℕ) (hk : k ∉ Finset.range (N + 1)) : u_g k = 0 := by
      rw [Finset.mem_range, not_lt] at hk
      dsimp [u_g]
      have he0 : eLpNorm (K₀.indicator f - g) p
          ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1))) = 0 := by
        refine eLpNorm_eq_zero_of_ae_zero ?_
        filter_upwards [ae_restrict_mem (measurableSet_herzShell _)] with x hxk
        have hxB : x ∉ herzBall E ((N : ℤ) + 1) := fun hx1 ↦ by
          rw [mem_herzBall_iff] at hx1; rw [mem_herzShell_iff] at hxk
          have hpow : (2 : ℝ) ^ ((N : ℤ) + 1) ≤ (2 : ℝ) ^ (((k : ℤ) + 1) - 1) :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          linarith [hx1, hxk.1, hpow]
        have hxK₀ : x ∉ K₀ := fun hx0 ↦ hxB (hK₀_sub_Ω' hx0).2
        have hxg : g x = 0 := by
          by_contra hne; exact hxB (hg_supp' (subset_closure hne)).2
        simp [hxK₀, hxg]
      rw [he0, mul_zero]
    have hsum_eq : ∑' k : ℕ, u_g k = ∑ k ∈ Finset.range (N + 1), u_g k :=
      tsum_eq_sum fun k hk ↦ hu_g_zero k hk
    have h0_le : eLpNorm (K₀.indicator f - g) p ((μ.restrict Ω).restrict (herzBall E 0)) ≤
        (cMax₁ + 1) * ε_g := by
      have he_le : eLpNorm (K₀.indicator f - g) p ((μ.restrict Ω).restrict (herzBall E 0)) ≤
          eLpNorm (K₀.indicator f - g) p μ :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
      exact (he_le.trans hg_err.le).trans (le_mul_of_one_le_left zero_le (by simp))
    have hterm_le (k : ℕ) (hk : k ∈ Finset.range (N + 1)) : u_g k ≤ (cMax₁ + 1) * ε_g := by
      dsimp [u_g]
      have hw_le : ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) ≤ cMax₁ + 1 :=
        (Finset.le_sup (f := fun j : ℕ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * α))) hk).trans le_self_add
      have he_le : eLpNorm (K₀.indicator f - g) p
          ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1))) ≤
          eLpNorm (K₀.indicator f - g) p μ :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
      exact mul_le_mul hw_le (he_le.trans hg_err.le) zero_le zero_le
    calc eLpNorm (K₀.indicator f - g) p ((μ.restrict Ω).restrict (herzBall E 0)) + eFamLpNorm q u_g
      _ ≤ (cMax₁ + 1) * ε_g + ∑' k : ℕ, u_g k :=
          add_le_add h0_le (eFamLpNorm_le_tsum_aux hq u_g)
      _ = (cMax₁ + 1) * ε_g + ∑ k ∈ Finset.range (N + 1), u_g k := by rw [hsum_eq]
      _ ≤ (cMax₁ + 1) * ε_g + ∑ _ ∈ Finset.range (N + 1), (cMax₁ + 1) * ε_g :=
          add_le_add_right (Finset.sum_le_sum hterm_le) _
      _ = ((N + 2 : ℕ) : ℝ≥0∞) * ((cMax₁ + 1) * ε_g) := by simp; ring
      _ < δ3 := mul_card_div_succ_lt hcMax₁_lt.ne hδ3 hδ3_top (N + 2)
  refine ⟨g, hg_smooth, hg_cpt, hg_supp, ?_⟩
  calc eInhomHerzNorm (μ.restrict Ω) α p q (f - g)
    _ ≤ eInhomHerzNorm (μ.restrict Ω) α p q (f - K₀.indicator f) +
          eInhomHerzNorm (μ.restrict Ω) α p q (K₀.indicator f - g) :=
        eInhomHerzNorm_sub_le_three_aux hp hq f (K₀.indicator f) g
    _ < (δ3 + δ3) + δ3 := ENNReal.add_lt_add h_err1 h_err2
    _ = δ := by
        dsimp [δ3]
        have h3 : (3 : ℝ≥0∞) * (δ / 3) = δ := ENNReal.mul_div_cancel (by simp) (by simp)
        calc δ / 3 + δ / 3 + δ / 3 = (3 : ℝ≥0∞) * (δ / 3) := by ring
          _ = δ := h3

/-- Unconditional density of continuous compactly supported functions `C_c(Ω; F)` in
inhomogeneous Herz spaces `MemInhomHerz (μ.restrict Ω) α p q` when `1 ≤ p < ∞` and `1 ≤ q < ∞`. -/
theorem MemInhomHerz.exists_continuous_hasCompactSupport_norm_sub_lt [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set E} (hΩ : IsOpen Ω) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (hq : 1 ≤ q) (hq_top : q ≠ ∞)
    {f : E → F} (hf : MemInhomHerz (μ.restrict Ω) α p q f) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ g : E → F, Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      eInhomHerzNorm (μ.restrict Ω) α p q (f - g) < δ := by
  obtain ⟨g, hg_smooth, hg_cpt, hg_supp, hg_lt⟩ :=
    hf.exists_contDiff_hasCompactSupport_norm_sub_lt hΩ hp hp_top hq hq_top hδ
  exact ⟨g, hg_smooth.continuous, hg_cpt, hg_supp, hg_lt⟩

end Density

end MeasureTheory
