/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Chart-Localized $H^{1/2}$ Boundary Estimates on Lipschitz Domains

This module provides $L^2$ and $H^{1/2}$ Gagliardo localization estimates for smooth compactly
supported boundary cutoffs in a Lipschitz boundary chart, together with 2D radial integrability
bounds and isometric measure-transport lemmas via `euclid3Split`.

## Main declarations

* `MeasureTheory.chart_localized_gagliardo_bound`: uniform $H^{1/2}(\mathbb{R}^2)$ estimate for
  chart-localized boundary data $\psi(p(y)) g'(p(y))$ in terms of
  $\|g'\|_{H^{1/2}(\partial\Omega')}$.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace MeasureTheory

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

private abbrev Space3 := WithLp 2 (ℝ × Plane2)

/-! ### Elementary `eLpNorm`, Gagliardo, and `Lp` convergence helpers -/

/-- Squared $L^2$ `eLpNorm` equals the `lintegral` of squared extended norms. -/
theorem eLpNorm_two_sq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {u : α → F} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hu]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Squared $H^{1/2}$ Gagliardo seminorm equals the double `lintegral` with cubic kernel. -/
theorem gagliardoSeminorm_half_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (u : E → ℝ) :
    gagliardoSeminorm 2 (1 / 2) 2 univ μ u ^ 2 =
      ∫⁻ w : E × E, ‖u w.1 - u w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3 ∂(μ.prod μ) := by
  rw [gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm'_eq_lintegral_eNorm]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have hexp : (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hexp, ENNReal.rpow_one]
  refine lintegral_congr fun w => ?_
  rw [gagliardoDiffQuotient_apply]
  have h32 : (((2 : ℕ) : ℝ) + 1 / 2 * 2) / 2 = 3 / 2 := by norm_num
  rw [h32]
  by_cases h : w.1 = w.2
  · simp [h]
  · have hpos : 0 < ‖w.1 - w.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hpow : (‖w.1 - w.2‖ ^ (3 / 2 : ℝ)) ^ 2 = ‖w.1 - w.2‖ ^ 3 := by
      rw [← Real.rpow_natCast (‖w.1 - w.2‖ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hpos.le]
      norm_num
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ← ofReal_norm (w.1 - w.2),
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_pow hpos.le, ← ENNReal.ofReal_div_of_pos (pow_pos hpos 3),
      abs_div, div_pow, abs_of_pos (Real.rpow_pos_of_pos hpos _), hpow]

/-- Almost-everywhere congruence for the $H^{1/2}$ Gagliardo seminorm. -/
theorem gagliardoSeminorm_half_congr_ae {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {u v : E → ℝ} (huv : u =ᵐ[μ] v) :
    gagliardoSeminorm 2 (1 / 2) 2 univ μ u = gagliardoSeminorm 2 (1 / 2) 2 univ μ v := by
  have hae : (fun w : E × E => ‖u w.1 - u w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3) =ᵐ[μ.prod μ]
      fun w => ‖v w.1 - v w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3 := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae huv
    have h2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae huv
    filter_upwards [h1, h2] with w hw1 hw2
    rw [hw1, hw2]
  have hsq : gagliardoSeminorm 2 (1 / 2) 2 univ μ u ^ 2 =
      gagliardoSeminorm 2 (1 / 2) 2 univ μ v ^ 2 := by
    rw [gagliardoSeminorm_half_sq, gagliardoSeminorm_half_sq]
    exact lintegral_congr_ae hae
  have hroot := congrArg (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) hsq
  simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] using hroot

/-- Convergence in `Lp F 2 μ` implies `eLpNorm` convergence of representatives to $0$. -/
theorem tendsto_eLpNorm_sub_zero_of_tendsto_Lp {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {u_n : ℕ → Lp F 2 μ} {u : Lp F 2 μ}
    {f_n : ℕ → α → F} {f : α → F}
    (htend : Tendsto u_n atTop (𝓝 u))
    (hfn : ∀ n, (u_n n : α → F) =ᵐ[μ] f_n n)
    (hf : (u : α → F) =ᵐ[μ] f) :
    Tendsto (fun n => eLpNorm (fun x => f_n n x - f x) 2 μ) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => ‖u_n n - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htend
  have hof : Tendsto (fun n => ENNReal.ofReal ‖u_n n - u‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  refine hof.congr fun n => ?_
  have hae : (u_n n - u : Lp F 2 μ) =ᵐ[μ] fun x => f_n n x - f x :=
    (Lp.coeFn_sub (u_n n) u).trans ((hfn n).sub hf)
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae hae

/-- `eLpNorm` convergence of representatives to $0$ implies convergence in `Lp F 2 μ`. -/
theorem tendsto_Lp_of_tendsto_eLpNorm_sub_zero {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {u_n : ℕ → Lp F 2 μ} {u : Lp F 2 μ}
    {f_n : ℕ → α → F} {f : α → F}
    (hfn : ∀ n, (u_n n : α → F) =ᵐ[μ] f_n n)
    (hf : (u : α → F) =ᵐ[μ] f)
    (htend : Tendsto (fun n => eLpNorm (fun x => f_n n x - f x) 2 μ) atTop (𝓝 0)) :
    Tendsto u_n atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hreal : Tendsto (fun n => (eLpNorm (fun x => f_n n x - f x) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  refine hreal.congr fun n => ?_
  have hae : (u_n n - u : Lp F 2 μ) =ᵐ[μ] fun x => f_n n x - f x :=
    (Lp.coeFn_sub (u_n n) u).trans ((hfn n).sub hf)
  rw [Lp.norm_def, eLpNorm_congr_ae hae]

/-! ### 2D radial `lintegral` bounds by dyadic annuli -/

private theorem lintegral_inv_enorm_ball_lt_top (R : ℝ) :
    ∫⁻ h in ball (0 : Plane2) R, ‖h‖ₑ⁻¹ < ⊤ := by
  by_cases hR : R ≤ 0
  · rw [Metric.ball_eq_empty.mpr hR, setLIntegral_empty]
    exact ENNReal.zero_lt_top
  push Not at hR
  let A : ℕ → Set Plane2 := fun n =>
    ball (0 : Plane2) (R / 2 ^ n) \ ball (0 : Plane2) (R / 2 ^ (n + 1))
  have hsub : ball (0 : Plane2) R \ {(0 : Plane2)} ⊆ ⋃ n : ℕ, A n := by
    intro h hh
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr (by simpa using hh.2)
    have hlt : ‖h‖ < R := by simpa [mem_ball, dist_zero_right] using hh.1
    have hex : ∃ n : ℕ, R / 2 ^ (n + 1) ≤ ‖h‖ := by
      obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖h‖)
      refine ⟨n, ?_⟩
      have h2n : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
        calc (n : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
          _ ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
      have hgt : R / ‖h‖ < 2 ^ (n + 1) := hn.trans h2n
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hpos).mp hgt
      linarith
    classical
    let n := Nat.find hex
    have hn_le : R / 2 ^ (n + 1) ≤ ‖h‖ := Nat.find_spec hex
    have hn_lt : ‖h‖ < R / 2 ^ n := by
      rcases hn : n with _ | m
      · simpa using hlt
      · have hmin : ¬ (R / 2 ^ (m + 1) ≤ ‖h‖) :=
          Nat.find_min hex (by change m < n; rw [hn]; exact Nat.lt_succ_self m)
        exact lt_of_not_ge hmin
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · simpa [mem_ball, dist_zero_right] using hn_lt
    · simpa [mem_ball, dist_zero_right, not_lt] using hn_le
  have hzero : ∫⁻ h in ball (0 : Plane2) R, ‖h‖ₑ⁻¹ =
      ∫⁻ h in ball (0 : Plane2) R \ {(0 : Plane2)}, ‖h‖ₑ⁻¹ := by
    refine setLIntegral_congr ?_
    exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))).symm
  rw [hzero]
  let V₁ : ℝ≥0∞ := volume (ball (0 : Plane2) 1)
  have hV₁ : V₁ < ⊤ := measure_ball_lt_top
  have hfinrank : Module.finrank ℝ Plane2 = 2 := finrank_euclideanSpace_fin
  have hterm : ∀ n : ℕ, ∫⁻ h in A n, ‖h‖ₑ⁻¹ ≤
      (ENNReal.ofReal (2 * R) * V₁) * (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    have hbd : ∀ h ∈ A n, ‖h‖ₑ⁻¹ ≤ ENNReal.ofReal (2 ^ (n + 1) / R) := by
      intro h hh
      have hge : R / 2 ^ (n + 1) ≤ ‖h‖ := by
        simpa [A, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt] using hh.2
      have hrpos : 0 < R / 2 ^ (n + 1) := by positivity
      rw [← ofReal_norm h]
      calc (ENNReal.ofReal ‖h‖)⁻¹ ≤ (ENNReal.ofReal (R / 2 ^ (n + 1)))⁻¹ :=
            ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hge)
        _ = ENNReal.ofReal ((R / 2 ^ (n + 1))⁻¹) := (ENNReal.ofReal_inv_of_pos hrpos).symm
        _ = ENNReal.ofReal (2 ^ (n + 1) / R) := by rw [inv_div]
    calc ∫⁻ h in A n, ‖h‖ₑ⁻¹
        ≤ ∫⁻ _ in A n, ENNReal.ofReal (2 ^ (n + 1) / R) := setLIntegral_mono'
            (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) hbd
      _ = ENNReal.ofReal (2 ^ (n + 1) / R) * volume (A n) := by simp
      _ ≤ ENNReal.ofReal (2 ^ (n + 1) / R) * volume (ball (0 : Plane2) (R / 2 ^ n)) := by
            gcongr
            exact sdiff_subset
      _ = ENNReal.ofReal (2 ^ (n + 1) / R) * (ENNReal.ofReal ((R / 2 ^ n) ^ 2) * V₁) := by
            rw [Measure.addHaar_ball volume 0 (by positivity), hfinrank]
      _ = ENNReal.ofReal ((2 ^ (n + 1) / R) * (R / 2 ^ n) ^ 2) * V₁ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = (ENNReal.ofReal (2 * R) * V₁) * (1 / 2 : ℝ≥0∞) ^ n := by
            have halg : (2 ^ (n + 1) / R) * (R / 2 ^ n) ^ 2 = (2 * R) * (1 / 2 : ℝ) ^ n := by
              have hRne : R ≠ 0 := hR.ne'
              have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
              rw [one_div, inv_pow]
              field_simp
              ring
            rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
            ring
  have hsum_lt : ∑' n : ℕ, (ENNReal.ofReal (2 * R) * V₁) * (1 / 2 : ℝ≥0∞) ^ n < ⊤ := by
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁) ?_
    rw [ENNReal.tsum_geometric]
    have hlt1 : (1 / 2 : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp))]; norm_num
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)
  calc ∫⁻ h in ball (0 : Plane2) R \ {(0 : Plane2)}, ‖h‖ₑ⁻¹
      ≤ ∫⁻ h in ⋃ n : ℕ, A n, ‖h‖ₑ⁻¹ := lintegral_mono_set hsub
    _ ≤ ∑' n : ℕ, ∫⁻ h in A n, ‖h‖ₑ⁻¹ := lintegral_iUnion_le A _
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal (2 * R) * V₁) * (1 / 2 : ℝ≥0∞) ^ n :=
          tsum_le_tsum hterm
    _ < ⊤ := hsum_lt

private theorem lintegral_inv_enorm_cube_compl_ball_lt_top {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ h in (ball (0 : Plane2) δ)ᶜ, (‖h‖ₑ ^ 3)⁻¹ < ⊤ := by
  let B : ℕ → Set Plane2 := fun n =>
    ball (0 : Plane2) (2 ^ (n + 1) * δ) \ ball (0 : Plane2) (2 ^ n * δ)
  have hsub : (ball (0 : Plane2) δ)ᶜ ⊆ ⋃ n : ℕ, B n := by
    intro h hh
    have hge : δ ≤ ‖h‖ := by simpa [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hh
    have hex : ∃ n : ℕ, ‖h‖ < 2 ^ (n + 1) * δ := by
      obtain ⟨n, hn⟩ := exists_nat_gt (‖h‖ / δ)
      refine ⟨n, ?_⟩
      have h2n : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
        calc (n : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
          _ ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
      exact (div_lt_iff₀ hδ).mp (hn.trans h2n)
    classical
    let n := Nat.find hex
    have hn_lt : ‖h‖ < 2 ^ (n + 1) * δ := Nat.find_spec hex
    have hn_ge : 2 ^ n * δ ≤ ‖h‖ := by
      rcases hn : n with _ | m
      · simpa using hge
      · have hmin : ¬ (‖h‖ < 2 ^ (m + 1) * δ) :=
          Nat.find_min hex (by change m < n; rw [hn]; exact Nat.lt_succ_self m)
        exact le_of_not_gt hmin
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · simpa [mem_ball, dist_zero_right] using hn_lt
    · simpa [mem_ball, dist_zero_right, not_lt] using hn_ge
  let V₁ : ℝ≥0∞ := volume (ball (0 : Plane2) 1)
  have hV₁ : V₁ < ⊤ := measure_ball_lt_top
  have hfinrank : Module.finrank ℝ Plane2 = 2 := finrank_euclideanSpace_fin
  have hterm : ∀ n : ℕ, ∫⁻ h in B n, (‖h‖ₑ ^ 3)⁻¹ ≤
      (ENNReal.ofReal (4 / δ) * V₁) * (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    have hbd : ∀ h ∈ B n, (‖h‖ₑ ^ 3)⁻¹ ≤ ENNReal.ofReal ((2 ^ n * δ) ^ 3)⁻¹ := by
      intro h hh
      have hge : 2 ^ n * δ ≤ ‖h‖ := by
        simpa [B, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt] using hh.2
      have hpos3 : 0 < (2 ^ n * δ) ^ 3 := by positivity
      rw [← ofReal_norm h, ← ENNReal.ofReal_pow (norm_nonneg h),
        ENNReal.ofReal_inv_of_pos hpos3]
      exact ENNReal.inv_le_inv.mpr
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hge 3))
    calc ∫⁻ h in B n, (‖h‖ₑ ^ 3)⁻¹
        ≤ ∫⁻ _ in B n, ENNReal.ofReal ((2 ^ n * δ) ^ 3)⁻¹ := setLIntegral_mono'
            (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) hbd
      _ = ENNReal.ofReal ((2 ^ n * δ) ^ 3)⁻¹ * volume (B n) := by simp
      _ ≤ ENNReal.ofReal ((2 ^ n * δ) ^ 3)⁻¹ *
            volume (ball (0 : Plane2) (2 ^ (n + 1) * δ)) := by
            gcongr
            exact sdiff_subset
      _ = ENNReal.ofReal ((2 ^ n * δ) ^ 3)⁻¹ *
            (ENNReal.ofReal ((2 ^ (n + 1) * δ) ^ 2) * V₁) := by
            rw [Measure.addHaar_ball volume 0 (by positivity), hfinrank]
      _ = ENNReal.ofReal (((2 ^ n * δ) ^ 3)⁻¹ * (2 ^ (n + 1) * δ) ^ 2) * V₁ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = (ENNReal.ofReal (4 / δ) * V₁) * (1 / 2 : ℝ≥0∞) ^ n := by
            have halg : ((2 ^ n * δ) ^ 3)⁻¹ * (2 ^ (n + 1) * δ) ^ 2 =
                (4 / δ) * (1 / 2 : ℝ) ^ n := by
              have hδne : δ ≠ 0 := hδ.ne'
              have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
              rw [one_div, inv_pow]
              field_simp
              ring
            rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
            ring
  have hsum_lt : ∑' n : ℕ, (ENNReal.ofReal (4 / δ) * V₁) * (1 / 2 : ℝ≥0∞) ^ n < ⊤ := by
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁) ?_
    rw [ENNReal.tsum_geometric]
    have hlt1 : (1 / 2 : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp))]; norm_num
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)
  calc ∫⁻ h in (ball (0 : Plane2) δ)ᶜ, (‖h‖ₑ ^ 3)⁻¹
      ≤ ∫⁻ h in ⋃ n : ℕ, B n, (‖h‖ₑ ^ 3)⁻¹ := lintegral_mono_set hsub
    _ ≤ ∑' n : ℕ, ∫⁻ h in B n, (‖h‖ₑ ^ 3)⁻¹ := lintegral_iUnion_le B _
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal (4 / δ) * V₁) * (1 / 2 : ℝ≥0∞) ^ n :=
          tsum_le_tsum hterm
    _ < ⊤ := hsum_lt

/-! ### Measure-theoretic transport via `TauCeti.PDE.euclideanSplitEquiv` and chart maps -/

/-- `TauCeti.PDE.euclideanSplitEquiv` preserves restricted Lebesgue volume on open subsets of
`Euclid3`. -/
theorem measurePreserving_euclid3Split_restrict_open {Ω : Set Euclid3} (hΩ : IsOpen Ω) :
    MeasurePreserving (TauCeti.PDE.euclideanSplitEquiv (by decide : 0 < 3))
      (volume.restrict Ω)
      (volume.restrict ((TauCeti.PDE.euclideanSplitEquiv (by decide : 0 < 3)) '' Ω)) := by
  let Φ := TauCeti.PDE.euclideanSplitEquiv (by decide : 0 < 3)
  have hmp : MeasurePreserving Φ volume volume :=
    Φ.toAffineIsometryEquiv.measurePreserving
  refine ⟨Φ.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply Φ.continuous.measurable hs,
    Measure.restrict_apply (Φ.continuous.measurable hs),
    Measure.restrict_apply hs]
  have heq : Φ ⁻¹' (s ∩ Φ '' Ω) = Φ ⁻¹' s ∩ Ω := by
    ext x
    simp only [mem_preimage, mem_inter_iff, Φ.injective.mem_set_image]
  have hopen : IsOpen (Φ '' Ω) := Φ.toHomeomorph.isOpenMap _ hΩ
  rw [← heq, ← Measure.map_apply Φ.continuous.measurable (hs.inter hopen.measurableSet),
    hmp.map_eq]

/-- `TauCeti.PDE.euclideanSplitEquiv` preserves 2D Euclidean Hausdorff measure on domain
frontiers. -/
theorem measurePreserving_euclid3Split_frontier (Ω : Set Euclid3) :
    MeasurePreserving (TauCeti.PDE.euclideanSplitEquiv (by decide : 0 < 3))
      ((μHE[2] : Measure Euclid3).restrict (frontier Ω))
      ((μHE[2] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).restrict
        (frontier ((TauCeti.PDE.euclideanSplitEquiv (by decide : 0 < 3)) '' Ω))) := by
  let Φ := TauCeti.PDE.euclideanSplitEquiv (by decide : 0 < 3)
  refine ⟨Φ.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply Φ.continuous.measurable hs,
    Measure.restrict_apply (Φ.continuous.measurable hs),
    Measure.restrict_apply hs, ← Φ.isometry.euclideanHausdorffMeasure_image]
  congr 1
  have himg : frontier (Φ '' Ω) = Φ '' frontier Ω :=
    (Φ.toHomeomorph.image_frontier Ω).symm
  rw [himg]
  ext z
  constructor
  · rintro ⟨x, ⟨hxs, hxfr⟩, rfl⟩
    exact ⟨hxs, ⟨x, hxfr, rfl⟩⟩
  · rintro ⟨hzs, x, hxfr, rfl⟩
    exact ⟨x, ⟨hzs, hxfr⟩, rfl⟩

private theorem map_volume_boundaryParametrization_le {Ω' : Set Space3} {L : ℝ≥0}
    {e : Space3 ≃ᵃⁱ[ℝ] Space3} {φ : Plane2 → ℝ} {a b : ℝ}
    (hchart : Ω'.IsLipschitzChartWith L e φ a b) :
    ((volume : Measure Plane2).restrict
        (TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b)).map
      (fun y => e.symm (TauCeti.normalGraphEmbedding φ y)) ≤
      (μHE[2] : Measure Space3).restrict (frontier Ω') := by
  let p : Plane2 → Space3 := fun y => e.symm (TauCeti.normalGraphEmbedding φ y)
  have hp_meas : Measurable p := hchart.lipschitzWith_boundaryParametrization.continuous.measurable
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply hp_meas hA, Measure.restrict_apply (hp_meas hA),
    Measure.restrict_apply hA]
  have hfin : Module.finrank ℝ Plane2 = 2 := finrank_euclideanSpace_fin
  calc volume (p ⁻¹' A ∩ (TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b))
      ≤ μHE[2] (TauCeti.normalGraphEmbedding φ ''
          (p ⁻¹' A ∩ (TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b))) := by
        simpa only [hfin] using
          TauCeti.volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image φ _
    _ = μHE[2] (p ''
          (p ⁻¹' A ∩ (TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b))) := by
        rw [← e.symm.isometry.euclideanHausdorffMeasure_image, image_image]
    _ ≤ μHE[2] (A ∩ frontier Ω') := by
        refine measure_mono fun z hz => ?_
        rcases hz with ⟨y, ⟨hyA, hyU⟩, rfl⟩
        have hfr : p y ∈ frontier Ω' ∩ e ⁻¹' TauCeti.normalCylinder a b := by
          rw [← hchart.image_boundaryParametrization]
          exact ⟨y, hyU, rfl⟩
        exact ⟨hyA, hfr.1⟩

/-! ### Chart-localized $H^{1/2}$ boundary estimate -/

/-- **Chart-localized $H^{1/2}$ estimate**: multiplying $g' \in H^{1/2}(\partial\Omega')$ by a
compactly supported smooth chart cutoff $\psi$ and pulling back along the graph parametrization
yields a function in $H^{1/2}(\mathbb{R}^2)$ controlled uniformly by
$\|g'\|_{L^2(\partial\Omega')} + [g']_{H^{1/2}(\partial\Omega')}$. -/
theorem chart_localized_gagliardo_bound
    {Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {a b : ℝ}
    (hchart : Ω'.IsLipschitzChartWith L e φ a b)
    (hfin_fr : (μHE[2] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) (frontier Ω') < ⊤)
    {ψ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g' : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ,
        let σ' :=
          (μHE[2] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).restrict (frontier Ω')
        MemLp g' 2 σ' →
        gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' < ⊤ →
        let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y =>
          ψ (e.symm (TauCeti.normalGraphEmbedding φ y)) *
            g' (e.symm (TauCeti.normalGraphEmbedding φ y))
        MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
        gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin 2))) f < ⊤ ∧
        (eLpNorm f 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) +
            gagliardoSeminorm 2 (1 / 2) 2 univ
              (volume : Measure (EuclideanSpace ℝ (Fin 2))) f).toReal ≤
          C * ((eLpNorm g' 2 σ').toReal +
            (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal) := by
  let σ' : Measure Space3 := (μHE[2] : Measure Space3).restrict (frontier Ω')
  have hfin_σ' : IsFiniteMeasure σ' := ⟨by rw [Measure.restrict_apply_univ]; exact hfin_fr⟩
  let p : Plane2 → Space3 := fun y => e.symm (TauCeti.normalGraphEmbedding φ y)
  have hp_lip : LipschitzWith (L + 1) p := hchart.lipschitzWith_boundaryParametrization
  have hp_meas : Measurable p := hp_lip.continuous.measurable
  let U_y : Set Plane2 := TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b
  have hU_y : MeasurableSet U_y := hchart.measurableSet_normalGraphEmbedding_preimage_normalCylinder
  let ν : Measure Plane2 := volume.restrict U_y
  have hν_le : ν.map p ≤ σ' := map_volume_boundaryParametrization_le hchart
  have hfin_νp : IsFiniteMeasure (ν.map p) := isFiniteMeasure_of_le σ' hν_le
  obtain ⟨δ, hδ, hthick⟩ := hψ_cpt.exists_thickening_subset_open
    ((TauCeti.isOpen_normalCylinder a b).preimage e.continuous) hψ_sub
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  let r₀ : ℝ := δ / ((L : ℝ) + 1)
  have hr₀ : 0 < r₀ := div_pos hδ hL1_pos
  have hsep : ∀ y₁ y₂ : Plane2, p y₁ ∈ tsupport ψ → y₂ ∉ U_y → r₀ ≤ ‖y₁ - y₂‖ := by
    intro y₁ y₂ h1 h2
    have hp2_not : p y₂ ∉ e ⁻¹' TauCeti.normalCylinder a b := by
      simpa [p, U_y, e.apply_symm_apply] using h2
    have hnot_th : p y₂ ∉ Metric.thickening δ (tsupport ψ) := fun hm => hp2_not (hthick hm)
    rw [Metric.mem_thickening_iff] at hnot_th
    push Not at hnot_th
    have hdist_p : δ ≤ dist (p y₂) (p y₁) := hnot_th (p y₁) h1
    have hlip := hp_lip.dist_le_mul y₂ y₁
    have hle : δ ≤ ((L : ℝ) + 1) * ‖y₁ - y₂‖ := by
      calc δ ≤ dist (p y₂) (p y₁) := hdist_p
        _ ≤ ((L + 1 : ℝ≥0) : ℝ) * dist y₂ y₁ := hlip
        _ = ((L : ℝ) + 1) * ‖y₁ - y₂‖ := by
              rw [dist_comm, dist_eq_norm]; push_cast; rfl
    exact (div_le_iff₀ hL1_pos).mpr (by linarith)
  have hψ_lip : ∀ z₁ z₂ : Space3, |ψ z₁ - ψ z₂| ≤ M * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have hfd : ∀ z ∈ (univ : Set Space3), ‖fderiv ℝ ψ z‖ ≤ M := fun z _ => by
      have heq : ‖fderiv ℝ ψ z‖ = ‖∇ ψ z‖ := by
        rw [_root_.gradient, LinearIsometryEquiv.norm_map]
      rw [heq]
      exact hgM z
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hψ.differentiable (by simp)).differentiableAt) hfd (mem_univ z₂) (mem_univ z₁)
    simpa only [Real.norm_eq_abs] using hmv
  let K₁ : Plane2 → ℝ≥0∞ := fun h =>
    (ball (0 : Plane2) 1).indicator
        (fun x => ENNReal.ofReal (M * ((L : ℝ) + 1)) ^ 2 * ‖x‖ₑ⁻¹) h +
      (ball (0 : Plane2) 1)ᶜ.indicator
        (fun x => ENNReal.ofReal (2 * M) ^ 2 * (‖x‖ₑ ^ 3)⁻¹) h
  have hK₁_meas : Measurable K₁ := by
    have h1 : Measurable (fun x : Plane2 => ENNReal.ofReal (M * ((L : ℝ) + 1)) ^ 2 * ‖x‖ₑ⁻¹) :=
      measurable_const.mul (continuous_eNorm.measurable.inv)
    have h2 : Measurable (fun x : Plane2 => ENNReal.ofReal (2 * M) ^ 2 * (‖x‖ₑ ^ 3)⁻¹) :=
      measurable_const.mul ((continuous_eNorm.measurable.pow_const 3).inv)
    exact (h1.indicator isOpen_ball.measurableSet).add
      (h2.indicator isOpen_ball.measurableSet.compl)
  have hK₁_int_lt : ∫⁻ h : Plane2, K₁ h < ⊤ := by
    have hm1 : Measurable fun x : Plane2 =>
        (ball (0 : Plane2) 1).indicator
          (fun h => ENNReal.ofReal (M * ((L : ℝ) + 1)) ^ 2 * ‖h‖ₑ⁻¹) x :=
      (measurable_const.mul continuous_eNorm.measurable.inv).indicator isOpen_ball.measurableSet
    dsimp only [K₁]
    rw [lintegral_add_left hm1, lintegral_indicator isOpen_ball.measurableSet,
      lintegral_indicator isOpen_ball.measurableSet.compl,
      lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne,
      lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        (lintegral_inv_enorm_ball_lt_top 1)
    · exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        (lintegral_inv_enorm_cube_compl_ball_lt_top zero_lt_one)
  let I_r₀ : ℝ≥0∞ := ∫⁻ h in (ball (0 : Plane2) r₀)ᶜ, (‖h‖ₑ ^ 3)⁻¹
  have hIr₀_lt : I_r₀ < ⊤ := lintegral_inv_enorm_cube_compl_ball_lt_top hr₀
  let A_en : ℝ≥0∞ := 2 * ENNReal.ofReal M ^ 2 * ENNReal.ofReal ((L : ℝ) + 1) ^ 3
  let B_en : ℝ≥0∞ := 2 * (∫⁻ h : Plane2, K₁ h) + 2 * ENNReal.ofReal M ^ 2 * I_r₀
  have hA_lt : A_en < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hB_lt : B_en < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hK₁_int_lt,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
        hIr₀_lt⟩
  let C : ℝ := M + Real.sqrt A_en.toReal + Real.sqrt B_en.toReal
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun g' hg'_lp hg'_gag => ?_⟩
  let f : Plane2 → ℝ := fun y => ψ (p y) * g' (p y)
  let g₀ : Space3 → ℝ := hg'_lp.aestronglyMeasurable.mk g'
  have hg₀_meas : Measurable g₀ := hg'_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_ae : g' =ᵐ[σ'] g₀ := hg'_lp.aestronglyMeasurable.ae_eq_mk
  let f₀ : Plane2 → ℝ := fun y => ψ (p y) * g₀ (p y)
  have hf₀_meas : Measurable f₀ :=
    (hψ.continuous.measurable.comp hp_meas).mul (hg₀_meas.comp hp_meas)
  have hψ_off : ∀ y : Plane2, y ∉ U_y → ψ (p y) = 0 := fun y hy => by
    refine image_eq_zero_of_notMem_tsupport fun hm => hy ?_
    have := hψ_sub hm
    simpa [p, U_y, e.apply_symm_apply] using this
  have hf_ae : f =ᵐ[volume] f₀ := by
    have hae_νp : g' =ᵐ[ν.map p] g₀ := Measure.absolutelyContinuous_of_le hν_le hg₀_ae
    have hae_ν : (fun y => g' (p y)) =ᵐ[ν] fun y => g₀ (p y) :=
      ae_of_ae_map hp_meas.aemeasurable hae_νp
    have hae_all : ∀ᵐ y ∂(volume : Measure Plane2), y ∈ U_y → g' (p y) = g₀ (p y) :=
      (ae_restrict_iff' hU_y).mp hae_ν
    filter_upwards [hae_all] with y hy
    by_cases hyU : y ∈ U_y
    · dsimp only [f, f₀]; rw [hy hyU]
    · dsimp only [f, f₀]; rw [hψ_off y hyU, zero_mul, zero_mul]
  have hf₀_L2_sq : ∫⁻ y : Plane2, ‖f₀ y‖ₑ ^ 2 ≤ ENNReal.ofReal M ^ 2 * ∫⁻ z, ‖g₀ z‖ₑ ^ 2 ∂σ' := by
    have hsplit : ∫⁻ y : Plane2, ‖f₀ y‖ₑ ^ 2 = ∫⁻ y in U_y, ‖f₀ y‖ₑ ^ 2 := by
      rw [← lintegral_indicator hU_y]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ U_y
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]; simp [f₀, hψ_off y hy]
    rw [hsplit]
    calc ∫⁻ y in U_y, ‖f₀ y‖ₑ ^ 2
        ≤ ENNReal.ofReal M ^ 2 * ∫⁻ y in U_y, ‖g₀ (p y)‖ₑ ^ 2 := by
            rw [← lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne]
            refine setLIntegral_mono' hU_y fun y _ => ?_
            dsimp only [f₀]
            rw [eNorm_mul, mul_pow]
            gcongr
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (hψM (p y))
      _ = ENNReal.ofReal M ^ 2 * ∫⁻ z, ‖g₀ z‖ₑ ^ 2 ∂(ν.map p) := by
            rw [lintegral_map (hg₀_meas.eNorm.pow_const 2) hp_meas]
      _ ≤ ENNReal.ofReal M ^ 2 * ∫⁻ z, ‖g₀ z‖ₑ ^ 2 ∂σ' := by
            gcongr
  have hg₀_L2_eq : ∫⁻ z, ‖g₀ z‖ₑ ^ 2 ∂σ' = eLpNorm g' 2 σ' ^ 2 := by
    rw [← eLpNorm_two_sq hg₀_meas.aestronglyMeasurable, eLpNorm_congr_ae hg₀_ae.symm]
  have hf_L2_le : eLpNorm f 2 (volume : Measure Plane2) ≤ ENNReal.ofReal M * eLpNorm g' 2 σ' := by
    rw [eLpNorm_congr_ae hf_ae]
    have hsq : eLpNorm f₀ 2 (volume : Measure Plane2) ^ 2 ≤
        (ENNReal.ofReal M * eLpNorm g' 2 σ') ^ 2 := by
      rw [eLpNorm_two_sq hf₀_meas.aestronglyMeasurable, mul_pow, ← hg₀_L2_eq]
      exact hf₀_L2_sq
    have hroot := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] using hroot
  have hf_lp : MemLp f 2 (volume : Measure Plane2) :=
    hf_L2_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg'_lp.eLpNorm_lt_top)
  -- Pointwise decomposition of the squared Gagliardo difference quotient of `f₀`.
  let T_diag : Plane2 × Plane2 → ℝ≥0∞ :=
    (U_y ×ˢ U_y).indicator fun w =>
      A_en * (‖g₀ (p w.1) - g₀ (p w.2)‖ₑ ^ 2 / ‖p w.1 - p w.2‖ₑ ^ 3)
  let T_lip : Plane2 × Plane2 → ℝ≥0∞ :=
    fun w => 2 * K₁ (w.1 - w.2) * (U_y.indicator (fun y => ‖g₀ (p y)‖ₑ ^ 2) w.2)
  let T_off1 : Plane2 × Plane2 → ℝ≥0∞ :=
    fun w => ENNReal.ofReal M ^ 2 * (U_y.indicator (fun y => ‖g₀ (p y)‖ₑ ^ 2) w.1) *
      (ball (0 : Plane2) r₀)ᶜ.indicator (fun h => (‖h‖ₑ ^ 3)⁻¹) (w.2 - w.1)
  let T_off2 : Plane2 × Plane2 → ℝ≥0∞ :=
    fun w => ENNReal.ofReal M ^ 2 * (U_y.indicator (fun y => ‖g₀ (p y)‖ₑ ^ 2) w.2) *
      (ball (0 : Plane2) r₀)ᶜ.indicator (fun h => (‖h‖ₑ ^ 3)⁻¹) (w.1 - w.2)
  have hpt : ∀ w : Plane2 × Plane2,
      ‖f₀ w.1 - f₀ w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3 ≤
        T_diag w + T_lip w + T_off1 w + T_off2 w := by
    intro ⟨y₁, y₂⟩
    by_cases h1 : y₁ ∈ U_y
    · by_cases h2 : y₂ ∈ U_y
      · -- Case 1: both `y₁, y₂ ∈ U_y`.
        have htri : ‖f₀ y₁ - f₀ y₂‖ₑ ^ 2 ≤
            2 * ENNReal.ofReal M ^ 2 * ‖g₀ (p y₁) - g₀ (p y₂)‖ₑ ^ 2 +
            2 * ‖ψ (p y₁) - ψ (p y₂)‖ₑ ^ 2 * ‖g₀ (p y₂)‖ₑ ^ 2 := by
          have hreal : |f₀ y₁ - f₀ y₂| ^ 2 ≤
              2 * M ^ 2 * |g₀ (p y₁) - g₀ (p y₂)| ^ 2 +
              2 * |ψ (p y₁) - ψ (p y₂)| ^ 2 * |g₀ (p y₂)| ^ 2 := by
            have hdecomp : f₀ y₁ - f₀ y₂ =
                ψ (p y₁) * (g₀ (p y₁) - g₀ (p y₂)) + (ψ (p y₁) - ψ (p y₂)) * g₀ (p y₂) := by
              dsimp only [f₀]; ring
            have habs : |f₀ y₁ - f₀ y₂| ≤
                M * |g₀ (p y₁) - g₀ (p y₂)| + |ψ (p y₁) - ψ (p y₂)| * |g₀ (p y₂)| := by
              rw [hdecomp]
              calc |ψ (p y₁) * (g₀ (p y₁) - g₀ (p y₂)) + (ψ (p y₁) - ψ (p y₂)) * g₀ (p y₂)|
                  ≤ |ψ (p y₁) * (g₀ (p y₁) - g₀ (p y₂))| +
                      |(ψ (p y₁) - ψ (p y₂)) * g₀ (p y₂)| := abs_add_le _ _
                _ = |ψ (p y₁)| * |g₀ (p y₁) - g₀ (p y₂)| +
                      |ψ (p y₁) - ψ (p y₂)| * |g₀ (p y₂)| := by rw [abs_mul, abs_mul]
                _ ≤ M * |g₀ (p y₁) - g₀ (p y₂)| +
                      |ψ (p y₁) - ψ (p y₂)| * |g₀ (p y₂)| := by
                      gcongr; exact hψM (p y₁)
            have hsq1 : |f₀ y₁ - f₀ y₂| ^ 2 ≤
                (M * |g₀ (p y₁) - g₀ (p y₂)| + |ψ (p y₁) - ψ (p y₂)| * |g₀ (p y₂)|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
            nlinarith [sq_nonneg (M * |g₀ (p y₁) - g₀ (p y₂)| -
              |ψ (p y₁) - ψ (p y₂)| * |g₀ (p y₂)|)]
          have hof := ENNReal.ofReal_le_ofReal hreal
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hM,
            ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _),
            ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _)] at hof
          simpa only [Real.eNorm_eq_ofReal_abs] using hof
        have hpart1 : 2 * ENNReal.ofReal M ^ 2 * ‖g₀ (p y₁) - g₀ (p y₂)‖ₑ ^ 2 / ‖y₁ - y₂‖ₑ ^ 3 ≤
            T_diag (y₁, y₂) := by
          dsimp only [T_diag]
          rw [indicator_of_mem (mk_mem_prod h1 h2)]
          by_cases heq : y₁ = y₂
          · simp [heq]
          · have hy_pos : 0 < ‖y₁ - y₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
            have hp_inj : Function.Injective p :=
              e.symm.injective.comp (TauCeti.injective_normalGraphEmbedding φ)
            have hp_pos : 0 < ‖p y₁ - p y₂‖ :=
              norm_pos_iff.mpr (sub_ne_zero.mpr fun h => heq (hp_inj h))
            have hlip_y : ‖p y₁ - p y₂‖ ≤ ((L : ℝ) + 1) * ‖y₁ - y₂‖ := by
              simpa [dist_eq_norm] using hp_lip.dist_le_mul y₁ y₂
            have hinv : (‖y₁ - y₂‖ₑ ^ 3)⁻¹ ≤
                ENNReal.ofReal ((L : ℝ) + 1) ^ 3 * (‖p y₁ - p y₂‖ₑ ^ 3)⁻¹ := by
              have hcube : ‖p y₁ - p y₂‖ ^ 3 ≤ (((L : ℝ) + 1) * ‖y₁ - y₂‖) ^ 3 :=
                pow_le_pow_left₀ hp_pos.le hlip_y 3
              have hreal_inv : (‖y₁ - y₂‖ ^ 3)⁻¹ ≤
                  ((L : ℝ) + 1) ^ 3 * (‖p y₁ - p y₂‖ ^ 3)⁻¹ := by
                rw [mul_pow] at hcube
                have h1' : ‖p y₁ - p y₂‖ ^ 3 / (((L : ℝ) + 1) ^ 3 * ‖y₁ - y₂‖ ^ 3) ≤ 1 :=
                  (div_le_one (by positivity)).mpr hcube
                rw [inv_eq_one_div, inv_eq_one_div, mul_one_div]
                rw [div_le_div_iff₀ (pow_pos hy_pos 3) (pow_pos hp_pos 3)]
                linarith
              have hof := ENNReal.ofReal_le_ofReal hreal_inv
              rw [ENNReal.ofReal_inv_of_pos (pow_pos hy_pos 3),
                ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_inv_of_pos (pow_pos hp_pos 3),
                ENNReal.ofReal_pow hy_pos.le, ENNReal.ofReal_pow hp_pos.le,
                ENNReal.ofReal_pow hL1_pos.le] at hof
              simpa only [← ofReal_norm (y₁ - y₂),
                ← ofReal_norm (p y₁ - p y₂)] using hof
            dsimp only [A_en]
            simp only [div_eq_mul_inv]
            calc 2 * ENNReal.ofReal M ^ 2 * ‖g₀ (p y₁) - g₀ (p y₂)‖ₑ ^ 2 * (‖y₁ - y₂‖ₑ ^ 3)⁻¹
                ≤ 2 * ENNReal.ofReal M ^ 2 * ‖g₀ (p y₁) - g₀ (p y₂)‖ₑ ^ 2 *
                    (ENNReal.ofReal ((L : ℝ) + 1) ^ 3 * (‖p y₁ - p y₂‖ₑ ^ 3)⁻¹) := by gcongr
              _ = 2 * ENNReal.ofReal M ^ 2 * ENNReal.ofReal ((L : ℝ) + 1) ^ 3 *
                    (‖g₀ (p y₁) - g₀ (p y₂)‖ₑ ^ 2 * (‖p y₁ - p y₂‖ₑ ^ 3)⁻¹) := by ring
        have hpart2 : 2 * ‖ψ (p y₁) - ψ (p y₂)‖ₑ ^ 2 * ‖g₀ (p y₂)‖ₑ ^ 2 / ‖y₁ - y₂‖ₑ ^ 3 ≤
            T_lip (y₁, y₂) := by
          dsimp only [T_lip]
          rw [indicator_of_mem h2]
          have hquo : ‖ψ (p y₁) - ψ (p y₂)‖ₑ ^ 2 / ‖y₁ - y₂‖ₑ ^ 3 ≤ K₁ (y₁ - y₂) := by
            by_cases heq : y₁ = y₂
            · simp [heq]
            · have hy_pos : 0 < ‖y₁ - y₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
              by_cases hlt1 : ‖y₁ - y₂‖ < 1
              · have hmem : y₁ - y₂ ∈ ball (0 : Plane2) 1 := by
                  simpa [mem_ball, dist_zero_right] using hlt1
                have hdiff : |ψ (p y₁) - ψ (p y₂)| ≤ M * ((L : ℝ) + 1) * ‖y₁ - y₂‖ := by
                  calc |ψ (p y₁) - ψ (p y₂)| ≤ M * ‖p y₁ - p y₂‖ := hψ_lip (p y₁) (p y₂)
                    _ ≤ M * (((L : ℝ) + 1) * ‖y₁ - y₂‖) := by
                          gcongr
                          simpa [dist_eq_norm] using hp_lip.dist_le_mul y₁ y₂
                    _ = M * ((L : ℝ) + 1) * ‖y₁ - y₂‖ := by ring
                have hreal : |ψ (p y₁) - ψ (p y₂)| ^ 2 / ‖y₁ - y₂‖ ^ 3 ≤
                    (M * ((L : ℝ) + 1)) ^ 2 * ‖y₁ - y₂‖⁻¹ := by
                  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
                  rw [mul_pow] at hsq
                  calc |ψ (p y₁) - ψ (p y₂)| ^ 2 / ‖y₁ - y₂‖ ^ 3
                      ≤ (M * ((L : ℝ) + 1)) ^ 2 * ‖y₁ - y₂‖ ^ 2 / ‖y₁ - y₂‖ ^ 3 := by gcongr
                    _ = (M * ((L : ℝ) + 1)) ^ 2 * ‖y₁ - y₂‖⁻¹ := by
                          have hne : ‖y₁ - y₂‖ ≠ 0 := hy_pos.ne'
                          field_simp
                have hof := ENNReal.ofReal_le_ofReal hreal
                rw [ENNReal.ofReal_div_of_pos (pow_pos hy_pos 3),
                  ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hy_pos,
                  ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow hy_pos.le,
                  ENNReal.ofReal_pow (by positivity)] at hof
                refine le_trans ?_ (le_self_add (a := (ball (0 : Plane2) 1).indicator _ (y₁ - y₂)))
                rw [indicator_of_mem hmem]
                simpa only [Real.eNorm_eq_ofReal_abs, ← ofReal_norm (y₁ - y₂)] using hof
              · have hnot : y₁ - y₂ ∈ (ball (0 : Plane2) 1)ᶜ := by
                  simpa [mem_compl_iff, mem_ball, dist_zero_right] using hlt1
                have hdiff : |ψ (p y₁) - ψ (p y₂)| ≤ 2 * M := by
                  calc |ψ (p y₁) - ψ (p y₂)| ≤ |ψ (p y₁)| + |ψ (p y₂)| := abs_sub _ _
                    _ ≤ M + M := add_le_add (hψM _) (hψM _)
                    _ = 2 * M := by ring
                refine le_trans ?_ (le_add_self (a := (ball (0 : Plane2) 1)ᶜ.indicator _ (y₁ - y₂)))
                rw [indicator_of_mem hnot, div_eq_mul_inv]
                gcongr
                rw [Real.eNorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal hdiff
          calc 2 * ‖ψ (p y₁) - ψ (p y₂)‖ₑ ^ 2 * ‖g₀ (p y₂)‖ₑ ^ 2 / ‖y₁ - y₂‖ₑ ^ 3
              = 2 * (‖ψ (p y₁) - ψ (p y₂)‖ₑ ^ 2 / ‖y₁ - y₂‖ₑ ^ 3) * ‖g₀ (p y₂)‖ₑ ^ 2 := by
                  simp only [div_eq_mul_inv]; ring
            _ ≤ 2 * K₁ (y₁ - y₂) * ‖g₀ (p y₂)‖ₑ ^ 2 := by gcongr
        calc ‖f₀ y₁ - f₀ y₂‖ₑ ^ 2 / ‖y₁ - y₂‖ₑ ^ 3
            ≤ (2 * ENNReal.ofReal M ^ 2 * ‖g₀ (p y₁) - g₀ (p y₂)‖ₑ ^ 2 +
                2 * ‖ψ (p y₁) - ψ (p y₂)‖ₑ ^ 2 * ‖g₀ (p y₂)‖ₑ ^ 2) / ‖y₁ - y₂‖ₑ ^ 3 := by gcongr
          _ = 2 * ENNReal.ofReal M ^ 2 * ‖g₀ (p y₁) - g₀ (p y₂)‖ₑ ^ 2 / ‖y₁ - y₂‖ₑ ^ 3 +
                2 * ‖ψ (p y₁) - ψ (p y₂)‖ₑ ^ 2 * ‖g₀ (p y₂)‖ₑ ^ 2 / ‖y₁ - y₂‖ₑ ^ 3 := by
                  rw [ENNReal.add_div]
          _ ≤ T_diag (y₁, y₂) + T_lip (y₁, y₂) := add_le_add hpart1 hpart2
          _ ≤ T_diag (y₁, y₂) + T_lip (y₁, y₂) + T_off1 (y₁, y₂) + T_off2 (y₁, y₂) := by
                exact le_trans le_self_add le_self_add
      · -- Case 2: `y₁ ∈ U_y`, `y₂ ∉ U_y`.
        have hf2 : f₀ y₂ = 0 := by simp [f₀, hψ_off y₂ h2]
        rw [hf2, sub_zero]
        by_cases hsupp : p y₁ ∈ tsupport ψ
        · have hge : r₀ ≤ ‖y₂ - y₁‖ := by
            rw [norm_sub_rev]; exact hsep y₁ y₂ hsupp h2
          have hmem : y₂ - y₁ ∈ (ball (0 : Plane2) r₀)ᶜ := by
            simpa [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hge
          have hbound : ‖f₀ y₁‖ₑ ^ 2 / ‖y₁ - y₂‖ₑ ^ 3 ≤ T_off1 (y₁, y₂) := by
            dsimp only [T_off1, f₀]
            have hsub_eq : ‖y₁ - y₂‖ₑ = ‖y₂ - y₁‖ₑ := by rw [← eNorm_neg, neg_sub]
            rw [indicator_of_mem h1, indicator_of_mem hmem, div_eq_mul_inv, eNorm_mul, mul_pow,
              hsub_eq]
            gcongr
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (hψM (p y₁))
          exact hbound.trans (le_trans le_add_self le_self_add)
        · have hf1 : f₀ y₁ = 0 := by simp [f₀, image_eq_zero_of_notMem_tsupport hsupp]
          simp [hf1]
    · by_cases h2 : y₂ ∈ U_y
      · -- Case 3: `y₁ ∉ U_y`, `y₂ ∈ U_y`.
        have hf1 : f₀ y₁ = 0 := by simp [f₀, hψ_off y₁ h1]
        rw [hf1, zero_sub, eNorm_neg]
        by_cases hsupp : p y₂ ∈ tsupport ψ
        · have hge : r₀ ≤ ‖y₁ - y₂‖ := by
            rw [norm_sub_rev]; exact hsep y₂ y₁ hsupp h1
          have hmem : y₁ - y₂ ∈ (ball (0 : Plane2) r₀)ᶜ := by
            simpa [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hge
          have hbound : ‖f₀ y₂‖ₑ ^ 2 / ‖y₁ - y₂‖ₑ ^ 3 ≤ T_off2 (y₁, y₂) := by
            dsimp only [T_off2, f₀]
            rw [indicator_of_mem h2, indicator_of_mem hmem, div_eq_mul_inv, eNorm_mul, mul_pow]
            gcongr
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (hψM (p y₂))
          exact hbound.trans le_add_self
        · have hf2 : f₀ y₂ = 0 := by simp [f₀, image_eq_zero_of_notMem_tsupport hsupp]
          simp [hf2]
      · -- Case 4: neither `y₁` nor `y₂` lies in `U_y`.
        simp [f₀, hψ_off y₁ h1, hψ_off y₂ h2]
  -- Integrate each of the four pieces over `volume.prod volume`.
  have hmeas_diag : Measurable T_diag := by
    have hnum : Measurable (fun w : Plane2 × Plane2 => ‖g₀ (p w.1) - g₀ (p w.2)‖ₑ ^ 2) :=
      (((hg₀_meas.comp hp_meas).comp measurable_fst).sub
        ((hg₀_meas.comp hp_meas).comp measurable_snd)).eNorm.pow_const 2
    have hden : Measurable (fun w : Plane2 × Plane2 => ‖p w.1 - p w.2‖ₑ ^ 3) :=
      ((hp_meas.comp measurable_fst).sub (hp_meas.comp measurable_snd)).eNorm.pow_const 3
    exact (measurable_const.mul (hnum.div hden)).indicator (hU_y.prod hU_y)
  have hmeas_lip : Measurable T_lip :=
    (measurable_const.mul (hK₁_meas.comp (measurable_fst.sub measurable_snd))).mul
      ((((hg₀_meas.comp hp_meas).eNorm.pow_const 2).indicator hU_y).comp measurable_snd)
  have hmeas_off1 : Measurable T_off1 :=
    (measurable_const.mul
      ((((hg₀_meas.comp hp_meas).eNorm.pow_const 2).indicator hU_y).comp measurable_fst)).mul
      (((continuous_eNorm.measurable.pow_const 3).inv.indicator
        isOpen_ball.measurableSet.compl).comp (measurable_snd.sub measurable_fst))
  have hmeas_off2 : Measurable T_off2 :=
    (measurable_const.mul
      ((((hg₀_meas.comp hp_meas).eNorm.pow_const 2).indicator hU_y).comp measurable_snd)).mul
      (((continuous_eNorm.measurable.pow_const 3).inv.indicator
        isOpen_ball.measurableSet.compl).comp (measurable_fst.sub measurable_snd))
  have hint_diag : ∫⁻ w : Plane2 × Plane2, T_diag w ∂(volume.prod volume) ≤
      A_en * gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' ^ 2 := by
    dsimp only [T_diag]
    rw [lintegral_indicator (hU_y.prod hU_y), ← Measure.prod_restrict]
    have hmeas_q : Measurable (fun w : Space3 × Space3 =>
        A_en * (‖g₀ w.1 - g₀ w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3)) :=
      measurable_const.mul
        ((((hg₀_meas.comp measurable_fst).sub (hg₀_meas.comp measurable_snd)).eNorm.pow_const 2).div
          ((measurable_fst.sub measurable_snd).eNorm.pow_const 3))
    have hmap : (ν.prod ν).map (Prod.map p p) = (ν.map p).prod (ν.map p) :=
      (Measure.map_prod_map ν ν hp_meas hp_meas).symm
    have hprod_le : (ν.map p).prod (ν.map p) ≤ σ'.prod σ' := Measure.prod_mono hν_le hν_le
    calc ∫⁻ w : Plane2 × Plane2,
            A_en * (‖g₀ (p w.1) - g₀ (p w.2)‖ₑ ^ 2 / ‖p w.1 - p w.2‖ₑ ^ 3) ∂(ν.prod ν)
        = ∫⁻ w : Space3 × Space3,
            A_en * (‖g₀ w.1 - g₀ w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3)
              ∂((ν.prod ν).map (Prod.map p p)) := by
            rw [lintegral_map hmeas_q (hp_meas.prodMap hp_meas)]
            rfl
      _ ≤ ∫⁻ w : Space3 × Space3,
            A_en * (‖g₀ w.1 - g₀ w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3) ∂(σ'.prod σ') := by
            rw [hmap]
            exact lintegral_mono' hprod_le le_rfl
      _ = A_en * gagliardoSeminorm 2 (1 / 2) 2 univ σ' g₀ ^ 2 := by
            rw [lintegral_const_mul' _ _ hA_lt.ne, ← gagliardoSeminorm_half_sq]
      _ = A_en * gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' ^ 2 := by
            rw [gagliardoSeminorm_half_congr_ae hg₀_ae.symm]
  have hint_ind : ∫⁻ y : Plane2, U_y.indicator (fun z => ‖g₀ (p z)‖ₑ ^ 2) y ≤
      eLpNorm g' 2 σ' ^ 2 := by
    rw [lintegral_indicator hU_y, ← hg₀_L2_eq]
    calc ∫⁻ y, ‖g₀ (p y)‖ₑ ^ 2 ∂ν
        = ∫⁻ z, ‖g₀ z‖ₑ ^ 2 ∂(ν.map p) := (lintegral_map (hg₀_meas.eNorm.pow_const 2) hp_meas).symm
      _ ≤ ∫⁻ z, ‖g₀ z‖ₑ ^ 2 ∂σ' := lintegral_mono' hν_le le_rfl
  have hint_lip : ∫⁻ w : Plane2 × Plane2, T_lip w ∂(volume.prod volume) ≤
      2 * (∫⁻ h : Plane2, K₁ h) * eLpNorm g' 2 σ' ^ 2 := by
    rw [lintegral_prod_symm _ hmeas_lip.aemeasurable]
    have h2K_ne : 2 * ∫⁻ h : Plane2, K₁ h ≠ ⊤ :=
      (ENNReal.mul_lt_top (by simp) hK₁_int_lt).ne
    calc ∫⁻ y₂ : Plane2, ∫⁻ y₁ : Plane2, T_lip (y₁, y₂)
        = ∫⁻ y₂ : Plane2,
            (2 * (∫⁻ h : Plane2, K₁ h)) * U_y.indicator (fun y => ‖g₀ (p y)‖ₑ ^ 2) y₂ := by
            refine lintegral_congr fun y₂ => ?_
            dsimp only [T_lip]
            have hm_y₂ : Measurable fun y₁ : Plane2 => 2 * K₁ (y₁ - y₂) :=
              measurable_const.mul (hK₁_meas.comp (measurable_id.sub measurable_const))
            rw [lintegral_mul_const _ hm_y₂, lintegral_const_mul' _ _ (by simp),
              lintegral_sub_right_eq_self K₁ y₂]
      _ = 2 * (∫⁻ h : Plane2, K₁ h) *
            ∫⁻ y₂ : Plane2, U_y.indicator (fun y => ‖g₀ (p y)‖ₑ ^ 2) y₂ := by
            rw [lintegral_const_mul' _ _ h2K_ne]
      _ ≤ 2 * (∫⁻ h : Plane2, K₁ h) * eLpNorm g' 2 σ' ^ 2 := by gcongr
  have hMI_ne : ENNReal.ofReal M ^ 2 * I_r₀ ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hIr₀_lt).ne
  have hint_off1 : ∫⁻ w : Plane2 × Plane2, T_off1 w ∂(volume.prod volume) ≤
      ENNReal.ofReal M ^ 2 * I_r₀ * eLpNorm g' 2 σ' ^ 2 := by
    rw [lintegral_prod _ hmeas_off1.aemeasurable]
    have hmeas_r₀ : Measurable fun h : Plane2 =>
        (ball (0 : Plane2) r₀)ᶜ.indicator (fun x => (‖x‖ₑ ^ 3)⁻¹) h :=
      (continuous_eNorm.measurable.pow_const 3).inv.indicator isOpen_ball.measurableSet.compl
    calc ∫⁻ y₁ : Plane2, ∫⁻ y₂ : Plane2, T_off1 (y₁, y₂)
        = ∫⁻ y₁ : Plane2,
            ENNReal.ofReal M ^ 2 * U_y.indicator (fun y => ‖g₀ (p y)‖ₑ ^ 2) y₁ * I_r₀ := by
            refine lintegral_congr fun y₁ => ?_
            dsimp only [T_off1, I_r₀]
            have hm_y₁ : Measurable fun y₂ : Plane2 =>
                (ball (0 : Plane2) r₀)ᶜ.indicator (fun x => (‖x‖ₑ ^ 3)⁻¹) (y₂ - y₁) :=
              hmeas_r₀.comp (measurable_id.sub measurable_const)
            rw [lintegral_const_mul _ hm_y₁,
              lintegral_sub_right_eq_self _ y₁, lintegral_indicator isOpen_ball.measurableSet.compl]
      _ = ENNReal.ofReal M ^ 2 * I_r₀ *
            ∫⁻ y₁ : Plane2, U_y.indicator (fun y => ‖g₀ (p y)‖ₑ ^ 2) y₁ := by
            simp_rw [mul_assoc, mul_comm _ I_r₀, ← mul_assoc]
            rw [lintegral_const_mul' _ _ hMI_ne]
      _ ≤ ENNReal.ofReal M ^ 2 * I_r₀ * eLpNorm g' 2 σ' ^ 2 := by gcongr
  have hint_off2 : ∫⁻ w : Plane2 × Plane2, T_off2 w ∂(volume.prod volume) ≤
      ENNReal.ofReal M ^ 2 * I_r₀ * eLpNorm g' 2 σ' ^ 2 := by
    rw [lintegral_prod_symm _ hmeas_off2.aemeasurable]
    have hmeas_r₀ : Measurable fun h : Plane2 =>
        (ball (0 : Plane2) r₀)ᶜ.indicator (fun x => (‖x‖ₑ ^ 3)⁻¹) h :=
      (continuous_eNorm.measurable.pow_const 3).inv.indicator isOpen_ball.measurableSet.compl
    calc ∫⁻ y₂ : Plane2, ∫⁻ y₁ : Plane2, T_off2 (y₁, y₂)
        = ∫⁻ y₂ : Plane2,
            ENNReal.ofReal M ^ 2 * U_y.indicator (fun y => ‖g₀ (p y)‖ₑ ^ 2) y₂ * I_r₀ := by
            refine lintegral_congr fun y₂ => ?_
            dsimp only [T_off2, I_r₀]
            have hm_y₂ : Measurable fun y₁ : Plane2 =>
                (ball (0 : Plane2) r₀)ᶜ.indicator (fun x => (‖x‖ₑ ^ 3)⁻¹) (y₁ - y₂) :=
              hmeas_r₀.comp (measurable_id.sub measurable_const)
            rw [lintegral_const_mul _ hm_y₂,
              lintegral_sub_right_eq_self _ y₂, lintegral_indicator isOpen_ball.measurableSet.compl]
      _ = ENNReal.ofReal M ^ 2 * I_r₀ *
            ∫⁻ y₂ : Plane2, U_y.indicator (fun y => ‖g₀ (p y)‖ₑ ^ 2) y₂ := by
            simp_rw [mul_assoc, mul_comm _ I_r₀, ← mul_assoc]
            rw [lintegral_const_mul' _ _ hMI_ne]
      _ ≤ ENNReal.ofReal M ^ 2 * I_r₀ * eLpNorm g' 2 σ' ^ 2 := by gcongr
  have hf_gag_sq : gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2) f ^ 2 ≤
      A_en * gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' ^ 2 + B_en * eLpNorm g' 2 σ' ^ 2 := by
    rw [gagliardoSeminorm_half_congr_ae hf_ae, gagliardoSeminorm_half_sq]
    calc ∫⁻ w : Plane2 × Plane2, ‖f₀ w.1 - f₀ w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3 ∂(volume.prod volume)
        ≤ ∫⁻ w : Plane2 × Plane2,
            (T_diag w + T_lip w + T_off1 w + T_off2 w) ∂(volume.prod volume) :=
          lintegral_mono hpt
      _ = (∫⁻ w, T_diag w ∂(volume.prod volume)) + (∫⁻ w, T_lip w ∂(volume.prod volume)) +
            (∫⁻ w, T_off1 w ∂(volume.prod volume)) + (∫⁻ w, T_off2 w ∂(volume.prod volume)) := by
          have hm12 : Measurable fun w => T_diag w + T_lip w := hmeas_diag.add hmeas_lip
          have hm123 : Measurable fun w => T_diag w + T_lip w + T_off1 w := hm12.add hmeas_off1
          rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left hmeas_diag]
      _ ≤ A_en * gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' ^ 2 +
            2 * (∫⁻ h : Plane2, K₁ h) * eLpNorm g' 2 σ' ^ 2 +
            ENNReal.ofReal M ^ 2 * I_r₀ * eLpNorm g' 2 σ' ^ 2 +
            ENNReal.ofReal M ^ 2 * I_r₀ * eLpNorm g' 2 σ' ^ 2 := by gcongr
      _ = A_en * gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' ^ 2 + B_en * eLpNorm g' 2 σ' ^ 2 := by
          dsimp only [B_en]; ring
  have hf_gag_lt : gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2) f < ⊤ := by
    have hsq_lt : gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2) f ^ 2 < ⊤ :=
      hf_gag_sq.trans_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top hA_lt (ENNReal.pow_lt_top hg'_gag),
         ENNReal.mul_lt_top hB_lt (ENNReal.pow_lt_top hg'_lp.eLpNorm_lt_top)⟩)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hsq_lt
    simp at hsq_lt
  refine ⟨hf_lp, hf_gag_lt, ?_⟩
  have h1 : (eLpNorm f 2 (volume : Measure Plane2)).toReal ≤ M * (eLpNorm g' 2 σ').toReal := by
    calc (eLpNorm f 2 (volume : Measure Plane2)).toReal
        ≤ (ENNReal.ofReal M * eLpNorm g' 2 σ').toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg'_lp.eLpNorm_lt_top.ne)
            hf_L2_le
      _ = M * (eLpNorm g' 2 σ').toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
  have h2_sq : (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2) f).toReal ^ 2 ≤
      A_en.toReal * (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal ^ 2 +
        B_en.toReal * (eLpNorm g' 2 σ').toReal ^ 2 := by
    have hne : A_en * gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' ^ 2 +
        B_en * eLpNorm g' 2 σ' ^ 2 ≠ ⊤ :=
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hA_lt (ENNReal.pow_lt_top hg'_gag),
        ENNReal.mul_lt_top hB_lt (ENNReal.pow_lt_top hg'_lp.eLpNorm_lt_top)⟩).ne
    have hmono := ENNReal.toReal_mono hne hf_gag_sq
    rw [ENNReal.toReal_pow, ENNReal.toReal_add
        (ENNReal.mul_ne_top hA_lt.ne (ENNReal.pow_lt_top hg'_gag).ne)
        (ENNReal.mul_ne_top hB_lt.ne (ENNReal.pow_lt_top hg'_lp.eLpNorm_lt_top).ne),
      ENNReal.toReal_mul (a := A_en), ENNReal.toReal_mul (a := B_en),
      ENNReal.toReal_pow, ENNReal.toReal_pow] at hmono
    exact hmono
  have h2 : (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2) f).toReal ≤
      Real.sqrt A_en.toReal * (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal +
        Real.sqrt B_en.toReal * (eLpNorm g' 2 σ').toReal := by
    have ha0 : 0 ≤ Real.sqrt A_en.toReal * (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal :=
      by positivity
    have hb0 : 0 ≤ Real.sqrt B_en.toReal * (eLpNorm g' 2 σ').toReal := by positivity
    have hsq_le : (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2) f).toReal ^ 2 ≤
        (Real.sqrt A_en.toReal * (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal +
          Real.sqrt B_en.toReal * (eLpNorm g' 2 σ').toReal) ^ 2 := by
      have hA_sq : (Real.sqrt A_en.toReal) ^ 2 = A_en.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
      have hB_sq : (Real.sqrt B_en.toReal) ^ 2 = B_en.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
      nlinarith [mul_nonneg ha0 hb0]
    exact le_of_sq_le_sq hsq_le (add_nonneg ha0 hb0)
  rw [ENNReal.toReal_add hf_lp.eLpNorm_lt_top.ne hf_gag_lt.ne]
  have hgn1 : 0 ≤ (eLpNorm g' 2 σ').toReal := ENNReal.toReal_nonneg
  have hgn2 : 0 ≤ (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal := ENNReal.toReal_nonneg
  have hA0 : 0 ≤ Real.sqrt A_en.toReal := Real.sqrt_nonneg _
  have hB0 : 0 ≤ Real.sqrt B_en.toReal := Real.sqrt_nonneg _
  dsimp only [C]
  nlinarith


end MeasureTheory
