/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.Support

import PaperLib.Analysis.PDE.EmdenFowlerCylindrical
import PaperLib.Analysis.Sobolev.OneDimSobolev
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Felli–Schneider Non-Radial Symmetry Breaking for CKN Inequalities

This module proves the Felli–Schneider non-radial symmetry-breaking theorem for the
Caffarelli–Kohn–Nirenberg (CKN) weighted Sobolev inequalities in dimensions `n ≥ 3` under standard
Lean axioms: whenever `a < 0` and `a ≤ b < b_FS(a)`, there exists an explicit compactly supported
smooth non-radial test function `u ∈ C^1_c(ℝ^n \ {0})` whose CKN Rayleigh quotient strictly beats
every nonzero radial test function in `C^1_c(ℝ^n \ {0})`.

## Main declarations

* `PaperLib.Analysis.PDE.felli_schneider_symmetry_breaking`: non-radial symmetry breaking below
  the Felli–Schneider curve via Pöschl–Teller first spherical-harmonic perturbation and smooth
  logarithmic truncation.

## References

* V. Felli and M. Schneider, *Perturbation results of critical elliptic equations of
  Caffarelli–Kohn–Nirenberg type*, J. Differential Equations **191** (2003), no. 1, 121–142.
* F. Catrina and Z.-Q. Wang, *On the Caffarelli–Kohn–Nirenberg inequalities: sharp constants,
  existence (and nonexistence), and symmetry of extremal functions*, Comm. Pure Appl. Math.
  **54** (2001), no. 2, 229–258.
* L. Caffarelli, R. Kohn, and L. Nirenberg, *First order interpolation inequalities with weights*,
  Compos. Math. **53** (1984), no. 3, 259–275.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.Sobolev
open scoped ENNReal Gradient InnerProductSpace Interval NNReal Topology

namespace PaperLib.Analysis.PDE

private lemma nontrivial_euclid_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, fun h ↦
    (by norm_num : (1 : ℝ) ≠ 0) (by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h)⟩⟩

private lemma rpow_one_add_ge_quad {p ε z : ℝ} (hp : 2 < p) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hz : |z| ≤ ε) :
    1 + p * z + (p * (p - 1) / 2) * (1 - ε) ^ (p - 2) * z ^ 2 ≤ (1 + z) ^ p := by
  set c : ℝ := (1 - ε) ^ (p - 2)
  let G : ℝ → ℝ := fun s ↦ (1 + s) ^ p - 1 - p * s - (p * (p - 1) / 2) * c * s ^ 2
  let G' : ℝ → ℝ := fun s ↦ p * (1 + s) ^ (p - 1) - p - p * (p - 1) * c * s
  have h1s_pos : ∀ s ∈ Icc (-ε) ε, 0 < 1 + s := fun s hs ↦ by linarith [hs.1]
  have hG_deriv : ∀ s ∈ Icc (-ε) ε, HasDerivAt G (G' s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ p) (p * (1 + s) ^ (p - 1)) s := by
      have hi : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 s := (hasDerivAt_id s).const_add 1
      simpa using hi.rpow_const (p := p) (Or.inl (h1s_pos s hs).ne')
    have h2 : HasDerivAt (fun u : ℝ ↦ p * u) p s := by
      simpa using (hasDerivAt_id s).const_mul p
    have h3 : HasDerivAt (fun u : ℝ ↦ (p * (p - 1) / 2) * c * u ^ 2)
        (p * (p - 1) * c * s) s := by
      have h := ((hasDerivAt_pow 2 s).const_mul ((p * (p - 1) / 2) * c))
      convert h using 1; ring
    exact (((h1.sub (hasDerivAt_const s (1 : ℝ))).sub h2).sub h3).congr_deriv (by simp [G'])
  have hG'_deriv : ∀ s ∈ Icc (-ε) ε,
      HasDerivAt G' (p * (p - 1) * ((1 + s) ^ (p - 2) - c)) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ p * (1 + u) ^ (p - 1))
        (p * ((p - 1) * (1 + s) ^ (p - 2))) s := by
      have hi : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 s := (hasDerivAt_id s).const_add 1
      have hr := hi.rpow_const (p := p - 1) (Or.inl (h1s_pos s hs).ne')
      convert hr.const_mul p using 1; ring_nf
    have h2 : HasDerivAt (fun u : ℝ ↦ p * (p - 1) * c * u) (p * (p - 1) * c) s := by
      simpa using (hasDerivAt_id s).const_mul (p * (p - 1) * c)
    exact ((h1.sub (hasDerivAt_const s p)).sub h2).congr_deriv (by ring)
  have hG'_mono : MonotoneOn G' (Icc (-ε) ε) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-ε) ε)
      (fun s hs ↦ (hG'_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hG'_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' : s ∈ Icc (-ε) ε := interior_subset hs
    rw [(hG'_deriv s hs').deriv]
    refine mul_nonneg (by nlinarith) ?_
    have hge : 1 - ε ≤ 1 + s := by linarith [hs'.1]
    have hpow : (1 - ε) ^ (p - 2) ≤ (1 + s) ^ (p - 2) :=
      Real.rpow_le_rpow (by linarith) hge (by linarith)
    linarith
  have hG'0 : G' 0 = 0 := by simp [G']
  have hG0 : G 0 = 0 := by simp [G]
  have h0_mem : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, by linarith⟩
  have hz_mem : z ∈ Icc (-ε) ε := abs_le.mp hz
  have hGz : 0 ≤ G z := by
    rcases le_total 0 z with hz_nn | hz_np
    · have hmono : MonotoneOn G (Icc 0 ε) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
          (fun s hs ↦ (hG_deriv s ⟨by linarith [hs.1], hs.2⟩).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hG_deriv s ⟨by linarith [(interior_subset hs).1],
            (interior_subset hs).2⟩).differentiableAt.differentiableWithinAt)
          fun s hs ↦ ?_
        have hs' : s ∈ Icc (-ε) ε := ⟨by linarith [(interior_subset hs).1], (interior_subset hs).2⟩
        rw [(hG_deriv s hs').deriv, ← hG'0]
        exact hG'_mono h0_mem hs' (interior_subset hs).1
      rw [← hG0]
      exact hmono ⟨le_rfl, hε0.le⟩ ⟨hz_nn, hz_mem.2⟩ hz_nn
    · have hanti : AntitoneOn G (Icc (-ε) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-ε) 0)
          (fun s hs ↦ (hG_deriv s ⟨hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hG_deriv s ⟨(interior_subset hs).1,
            by linarith [(interior_subset hs).2]⟩).differentiableAt.differentiableWithinAt)
          fun s hs ↦ ?_
        have hs' : s ∈ Icc (-ε) ε := ⟨(interior_subset hs).1, by linarith [(interior_subset hs).2]⟩
        rw [(hG_deriv s hs').deriv, ← hG'0]
        exact hG'_mono hs' h0_mem (interior_subset hs).2
      rw [← hG0]
      exact hanti ⟨hz_mem.1, hz_np⟩ ⟨by linarith, le_rfl⟩ hz_np
  dsimp only [G] at hGz
  linarith

private lemma exists_small_eps_strict {p A B : ℝ} (hlt : (p / 2) * A < B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      (1 + A * ε ^ 2) ^ (p / 2) < 1 + B * (1 - ε) ^ (p - 2) * ε ^ 2 := by
  have hd : HasDerivAt (fun s : ℝ ↦ (1 + A * s) ^ (p / 2)) ((p / 2) * A) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + A * s) A 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul A).const_add 1
    have h2 := h1.rpow_const (p := p / 2) (Or.inl (by norm_num : (1 : ℝ) + A * 0 ≠ 0))
    convert h2 using 1
    simp [mul_comm]
  have hlim1 : Tendsto (fun ε : ℝ ↦ ((1 + A * ε ^ 2) ^ (p / 2) - 1) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((p / 2) * A)) := by
    have hslope : Tendsto (fun s : ℝ ↦ ((1 + A * s) ^ (p / 2) - 1) / s)
        (𝓝[≠] (0 : ℝ)) (𝓝 ((p / 2) * A)) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr fun s ↦ by
        simp [smul_eq_mul, div_eq_inv_mul]
    have hsq_tend : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 ^ 2)) :=
          (continuous_pow 2).tendsto 0
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (sq_pos_of_pos (mem_Ioi.mp hε)).ne'
    exact hslope.comp hsq_tend
  have hlim2 : Tendsto (fun ε : ℝ ↦ B * (1 - ε) ^ (p - 2)) (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ B * (1 - ε) ^ (p - 2)) 0 :=
      continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by norm_num)))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev := (hlim2.sub hlim1).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))
  have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε h1 h2
    exact ⟨mem_Ioi.mp h1, le_of_lt (mem_Iio.mp h2)⟩
  obtain ⟨ε, hsub, hε0, hε1⟩ := (hev.and hev2).exists
  refine ⟨ε, hε0, hε1, ?_⟩
  have hlt_q : ((1 + A * ε ^ 2) ^ (p / 2) - 1) / ε ^ 2 < B * (1 - ε) ^ (p - 2) := sub_pos.mp hsub
  have hmul := (div_lt_iff₀ (sq_pos_of_pos hε0)).mp hlt_q
  linarith

private lemma poschl_teller_second_variation {n : ℕ} (hn : 3 ≤ n) {p α : ℝ}
    (hp : 2 < p) (hα : 0 < α) (hinstab : (n : ℝ) - 1 - (p ^ 2 - 4) / 4 * α ^ 2 < 0) :
    let W : ℝ → ℝ := fun t ↦ solitonProfile1D p (α * t)
    let φ : ℝ → ℝ := fun t ↦ W t ^ (p / 2)
    Integrable (fun t : ℝ ↦ φ t ^ 2) ∧
      Integrable (fun t : ℝ ↦ deriv φ t ^ 2) ∧
      Integrable (fun t : ℝ ↦ W t ^ (p - 2) * φ t ^ 2) ∧
      0 < ∫ t : ℝ, (deriv φ t ^ 2 + (α ^ 2 + ((n : ℝ) - 1)) * φ t ^ 2) ∧
      0 < ∫ t : ℝ, W t ^ (p - 2) * φ t ^ 2 ∧
      ∫ t : ℝ, (deriv φ t ^ 2 + (α ^ 2 + ((n : ℝ) - 1)) * φ t ^ 2) <
        (p * (p - 1) / 2) * α ^ 2 * ∫ t : ℝ, W t ^ (p - 2) * φ t ^ 2 := by
  intro W φ
  set β : ℝ := (p - 2) / 2
  have hβ : 0 < β := by positivity
  have hW_pos : ∀ t, 0 < W t := fun t ↦ solitonProfile1D_pos p (α * t)
  have hW_le1 : ∀ t, W t ≤ 1 := fun t ↦ solitonProfile1D_le_one hp (α * t)
  have hφ_pos : ∀ t, 0 < φ t := fun t ↦ Real.rpow_pos_of_pos (hW_pos t) _
  have hφ_le_W : ∀ t, φ t ≤ W t := fun t ↦
    (Real.rpow_le_rpow_of_exponent_ge (hW_pos t) (hW_le1 t)
      (by linarith : (1 : ℝ) ≤ p / 2)).trans_eq (Real.rpow_one _)
  have hW_deriv : ∀ t, HasDerivAt W (-α * Real.tanh (β * (α * t)) * W t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    have h2 := (hasDerivAt_solitonProfile1D hp (α * t)).comp t h1
    convert h2 using 1
    · rfl
    · dsimp only [W, β]; ring
  have hφ_deriv : ∀ t, HasDerivAt φ (-(p / 2) * α * Real.tanh (β * (α * t)) * φ t) t := fun t ↦ by
    have h := (hW_deriv t).rpow_const (p := p / 2) (Or.inl (hW_pos t).ne')
    convert h using 1
    dsimp only [φ]
    rw [Real.rpow_sub (hW_pos t), Real.rpow_one]
    field_simp [(hW_pos t).ne']
  have hW_sq_int : Integrable (fun t : ℝ ↦ W t ^ 2) :=
    (solitonProfile1D_integrable hp).1.comp_mul_left' hα.ne'
  have hW_cont : Continuous W :=
    continuous_iff_continuousAt.mpr fun t ↦ (hW_deriv t).continuousAt
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  have hφ_sq_int : Integrable (fun t : ℝ ↦ φ t ^ 2) := by
    refine hW_sq_int.mono' (hφ_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hφ_pos t).le (hφ_le_W t) 2
  have hφd_cont : Continuous (deriv φ) := by
    have heq : deriv φ = fun t ↦ -(p / 2) * α * Real.tanh (β * (α * t)) * φ t :=
      funext fun t ↦ (hφ_deriv t).deriv
    rw [heq]
    have htanh : Continuous Real.tanh := by
      rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
    exact (continuous_const.mul (htanh.comp (continuous_const.mul (continuous_const.mul
      continuous_id)))).mul hφ_cont
  have htanh_sq_le : ∀ s : ℝ, Real.tanh s ^ 2 ≤ 1 := fun s ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one (sq_pos_of_pos (Real.cosh_pos _))]
    linarith [Real.cosh_sq_sub_sinh_sq s]
  have hφd_sq_int : Integrable (fun t : ℝ ↦ deriv φ t ^ 2) := by
    refine (hφ_sq_int.const_mul (((p / 2) * α) ^ 2)).mono'
      (hφd_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), (hφ_deriv t).deriv]
    have hle := htanh_sq_le (β * (α * t))
    have hsq : (-(p / 2) * α * Real.tanh (β * (α * t)) * φ t) ^ 2 =
        ((p / 2) * α) ^ 2 * Real.tanh (β * (α * t)) ^ 2 * φ t ^ 2 := by ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hle) (sq_nonneg _)
  have hWφ_int : Integrable (fun t : ℝ ↦ W t ^ (p - 2) * φ t ^ 2) := by
    have hcont : Continuous (fun t : ℝ ↦ W t ^ (p - 2) * φ t ^ 2) :=
      (hW_cont.rpow_const fun t ↦ Or.inl (hW_pos t).ne').mul (hφ_cont.pow 2)
    refine hφ_sq_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hW_pos t).le _) (sq_nonneg _))]
    have hle1 : W t ^ (p - 2) ≤ 1 := Real.rpow_le_one (hW_pos t).le (hW_le1 t) (by linarith)
    nlinarith [sq_nonneg (φ t)]
  let G : ℝ → ℝ := fun t ↦ -(p / 2) * α * Real.tanh (β * (α * t)) * φ t ^ 2
  have hG_deriv : ∀ t, HasDerivAt G
      (deriv φ t ^ 2 + (p ^ 2 / 4) * α ^ 2 * φ t ^ 2 -
        (p * (p - 1) / 2) * α ^ 2 * (W t ^ (p - 2) * φ t ^ 2)) t := by
    intro t
    have htanh_d : HasDerivAt (fun s ↦ Real.tanh (β * (α * s)))
        ((1 / Real.cosh (β * (α * t)) ^ 2) * (β * α)) t := by
      have h1 : HasDerivAt (fun s ↦ β * (α * s)) (β * α) t := by
        simpa [mul_assoc] using (hasDerivAt_id t).const_mul (β * α)
      have h2 : HasDerivAt Real.tanh (1 / Real.cosh (β * (α * t)) ^ 2) (β * (α * t)) := by
        have h := (Real.hasDerivAt_sinh (β * (α * t))).div (Real.hasDerivAt_cosh (β * (α * t)))
          (Real.cosh_pos _).ne'
        convert h using 1
        · funext x; exact Real.tanh_eq_sinh_div_cosh x
        · rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]
      exact h2.comp t h1
    have hφ2_d : HasDerivAt (fun s ↦ φ s ^ 2)
        (2 * φ t * (-(p / 2) * α * Real.tanh (β * (α * t)) * φ t)) t := by
      have h := (hφ_deriv t).pow 2
      convert h using 1; ring
    have hG := (htanh_d.const_mul (-(p / 2) * α)).mul hφ2_d
    convert hG using 1
    have hsech : 1 / Real.cosh (β * (α * t)) ^ 2 = W t ^ (p - 2) := by
      dsimp only [W, β]
      rw [solitonProfile1D_rpow_sub_two hp (α * t), Real.rpow_neg (Real.cosh_pos _).le,
        Real.rpow_two, one_div]
    have htanh_sq : Real.tanh (β * (α * t)) ^ 2 = 1 - W t ^ (p - 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, ← hsech, eq_sub_iff_add_eq, ← add_div]
      have hc : Real.cosh (β * (α * t)) ^ 2 ≠ 0 := (sq_pos_of_pos (Real.cosh_pos _)).ne'
      rw [show Real.sinh (β * (α * t)) ^ 2 + 1 = Real.cosh (β * (α * t)) ^ 2 by
        linarith [Real.cosh_sq_sub_sinh_sq (β * (α * t))], div_self hc]
    rw [(hφ_deriv t).deriv, hsech]
    have hstep : (-(p / 2) * α * Real.tanh (β * (α * t)) * φ t) ^ 2 =
        (p ^ 2 / 4) * α ^ 2 * (1 - W t ^ (p - 2)) * φ t ^ 2 := by
      have : (-(p / 2) * α * Real.tanh (β * (α * t)) * φ t) ^ 2 =
          (p ^ 2 / 4) * α ^ 2 * Real.tanh (β * (α * t)) ^ 2 * φ t ^ 2 := by ring
      rw [this, htanh_sq]
    have hstep2 : -(p / 2) * α * Real.tanh (β * (α * t)) *
        (2 * φ t * (-(p / 2) * α * Real.tanh (β * (α * t)) * φ t)) =
        2 * (p ^ 2 / 4) * α ^ 2 * (1 - W t ^ (p - 2)) * φ t ^ 2 := by
      have : -(p / 2) * α * Real.tanh (β * (α * t)) *
          (2 * φ t * (-(p / 2) * α * Real.tanh (β * (α * t)) * φ t)) =
          2 * (p ^ 2 / 4) * α ^ 2 * Real.tanh (β * (α * t)) ^ 2 * φ t ^ 2 := by ring
      rw [this, htanh_sq]
    rw [hstep, hstep2]
    dsimp only [β]
    ring
  have hG_bound : ∀ t, ‖G t‖ ≤ (p / 2) * α * ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 *
      Real.exp (-2 * α * |t|) := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < p / 2), abs_of_pos hα, abs_of_nonneg (sq_nonneg (φ t))]
    have ht1 : |Real.tanh (β * (α * t))| ≤ 1 := by
      have hsq := htanh_sq_le (β * (α * t))
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg (Real.tanh (β * (α * t)))]
    have hW_exp : W t ≤ (2 : ℝ) ^ (2 / (p - 2)) * Real.exp (-α * |t|) := by
      have h := solitonProfile1D_le_exp hp (α * t)
      rw [abs_mul, abs_of_pos hα] at h
      simpa [neg_mul] using h
    have hφ2 : φ t ^ 2 ≤ ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * α * |t|) := by
      calc φ t ^ 2 ≤ W t ^ 2 := pow_le_pow_left₀ (hφ_pos t).le (hφ_le_W t) 2
        _ ≤ ((2 : ℝ) ^ (2 / (p - 2)) * Real.exp (-α * |t|)) ^ 2 :=
              pow_le_pow_left₀ (hW_pos t).le hW_exp 2
        _ = ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * α * |t|) := by
              rw [mul_pow, show Real.exp (-α * |t|) ^ 2 = Real.exp (-2 * α * |t|) by
                rw [sq, ← Real.exp_add]; congr 1; ring]
    calc p / 2 * α * |Real.tanh (β * (α * t))| * φ t ^ 2
        ≤ p / 2 * α * 1 * (((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * α * |t|)) := by
            gcongr
      _ = p / 2 * α * ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * α * |t|) := by ring
  have hG_top : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm hG_bound ?_
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have hev : (fun t : ℝ ↦ (p / 2) * α * ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 *
          Real.exp (-2 * α * |t|)) =ᶠ[atTop]
        fun t : ℝ ↦ (p / 2) * α * ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * α * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [abs_of_nonneg ht]
    simpa using (h1.const_mul ((p / 2) * α * ((2 : ℝ) ^ (2 / (p - 2))) ^ 2)).congr' hev.symm
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    refine squeeze_zero_norm hG_bound ?_
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (2 * α * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith))
    have hev : (fun t : ℝ ↦ (p / 2) * α * ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 *
          Real.exp (-2 * α * |t|)) =ᶠ[atBot]
        fun t : ℝ ↦ (p / 2) * α * ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (2 * α * t) := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      rw [abs_of_nonpos ht]; ring_nf
    simpa using (h1.const_mul ((p / 2) * α * ((2 : ℝ) ^ (2 / (p - 2))) ^ 2)).congr' hev.symm
  have hadd1 : Integrable (fun t : ℝ ↦ deriv φ t ^ 2 + (p ^ 2 / 4) * α ^ 2 * φ t ^ 2) :=
    hφd_sq_int.add (hφ_sq_int.const_mul _)
  have hzero := integral_of_hasDerivAt_of_tendsto hG_deriv
    (hadd1.sub (hWφ_int.const_mul ((p * (p - 1) / 2) * α ^ 2))) hG_bot hG_top
  rw [sub_self, integral_sub hadd1 (hWφ_int.const_mul _),
    integral_add hφd_sq_int (hφ_sq_int.const_mul _), integral_const_mul,
    integral_const_mul] at hzero
  have hφ_sq_pos : 0 < ∫ t : ℝ, φ t ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (hφ_cont.pow 2) hφ_sq_int
      (fun t ↦ sq_nonneg _) (x := (0 : ℝ)) (sq_pos_of_pos (hφ_pos 0)).ne'
  have hWφ_pos : 0 < ∫ t : ℝ, W t ^ (p - 2) * φ t ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero
      ((hW_cont.rpow_const fun t ↦ Or.inl (hW_pos t).ne').mul (hφ_cont.pow 2)) hWφ_int
      (fun t ↦ mul_nonneg (Real.rpow_nonneg (hW_pos t).le _) (sq_nonneg _))
      (x := (0 : ℝ)) (mul_pos (Real.rpow_pos_of_pos (hW_pos 0) _) (sq_pos_of_pos (hφ_pos 0))).ne'
  have hJE_eq : ∫ t : ℝ, (deriv φ t ^ 2 + (α ^ 2 + ((n : ℝ) - 1)) * φ t ^ 2) =
      (∫ t : ℝ, deriv φ t ^ 2) + (α ^ 2 + ((n : ℝ) - 1)) * ∫ t : ℝ, φ t ^ 2 := by
    rw [integral_add hφd_sq_int (hφ_sq_int.const_mul _), integral_const_mul]
  have hJE_pos : 0 < ∫ t : ℝ, (deriv φ t ^ 2 + (α ^ 2 + ((n : ℝ) - 1)) * φ t ^ 2) := by
    rw [hJE_eq]
    have h1 : 0 ≤ ∫ t : ℝ, deriv φ t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  have hstrict : ∫ t : ℝ, (deriv φ t ^ 2 + (α ^ 2 + ((n : ℝ) - 1)) * φ t ^ 2) <
      (p * (p - 1) / 2) * α ^ 2 * ∫ t : ℝ, W t ^ (p - 2) * φ t ^ 2 := by
    rw [hJE_eq]
    nlinarith
  exact ⟨hφ_sq_int, hφd_sq_int, hWφ_int, hJE_pos, hWφ_pos, hstrict⟩

/-- Exact weighted Dirichlet energy of a first-spherical-harmonic perturbation
`u(x) = ‖x‖^(-α) f(log ‖x‖) + ε ‖x‖^(-α) h(log ‖x‖) (x_0 / ‖x‖)` for `f, h ∈ C^1_c(ℝ)`. -/
private lemma ckn_perturbed_energy_eq {n : ℕ} (hn : 3 ≤ n) {a ε : ℝ} (ha : a < ((n : ℝ) - 2) / 2)
    (R : ℝ) (hR : 1 ≤ R)
    {f h : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hh_cd : ContDiff ℝ 1 h)
    (hf_supp : ∀ t : ℝ, R ≤ |t| → f t = 0) (hh_supp : ∀ t : ℝ, R ≤ |t| → h t = 0) :
    let α : ℝ := ((n : ℝ) - 2 - 2 * a) / 2
    let i₀ : Fin n := ⟨0, by omega⟩
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      ‖x‖ ^ (-α) * f (Real.log ‖x‖) +
        ε * (‖x‖ ^ (-α) * h (Real.log ‖x‖) * (x i₀ / ‖x‖))
    (ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u) ∧
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2 =
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).real univ *
          ((∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2)) +
            (ε ^ 2 / (n : ℝ)) *
              ∫ t : ℝ, (deriv h t ^ 2 + (α ^ 2 + ((n : ℝ) - 1)) * h t ^ 2)) := by
  intro α i₀ u
  have hn_pos : 0 < n := by omega
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht ↦ by
      rw [mem_Icc, ← abs_le]; by_contra! hgt; exact ht (hf_supp t hgt.le)
  have hh_cs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht ↦ by
      rw [mem_Icc, ← abs_le]; by_contra! hgt; exact ht (hh_supp t hgt.le)
  have hu_small : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ Real.exp (-R) → u x = 0 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [u, Real.zero_rpow (neg_ne_zero.mpr hα_pos.ne')]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hlog : Real.log ‖x‖ ≤ -R := (Real.log_le_iff_le_exp hnx).mpr hx
      have habs : R ≤ |Real.log ‖x‖| := by rw [abs_of_nonpos (by linarith)]; linarith
      simp [u, hf_supp _ habs, hh_supp _ habs]
  have hu_large : ∀ x : EuclideanSpace ℝ (Fin n), Real.exp R ≤ ‖x‖ → u x = 0 := by
    intro x hx
    have hnx : 0 < ‖x‖ := lt_of_lt_of_le (Real.exp_pos _) hx
    have hlog : R ≤ Real.log ‖x‖ := (Real.le_log_iff_exp_le hnx).mpr hx
    have habs : R ≤ |Real.log ‖x‖| := by rw [abs_of_nonneg (by linarith)]; exact hlog
    simp [u, hf_supp _ habs, hh_supp _ habs]
  have hu_cd : ContDiff ℝ 1 u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (Real.exp (-R))
    · have hev : u =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        exact hu_small y (mem_ball_zero_iff.mp hy).le
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hnx : 0 < ‖x‖ := by
        rw [mem_ball_zero_iff, not_lt] at hx
        exact lt_of_lt_of_le (Real.exp_pos _) hx
      have hn_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
        ContDiffAt.norm ℝ (contDiffAt_id : ContDiffAt ℝ 1 id x) (norm_pos_iff.mp hnx)
      have hlog_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖y‖) x :=
        (Real.contDiffAt_log.mpr hnx.ne').comp x hn_cd
      have hpow_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-α)) x :=
        hn_cd.rpow_const_of_ne hnx.ne'
      have h1_cd := hpow_cd.mul (hf_cd.contDiffAt.comp x hlog_cd)
      have h2_cd := (hpow_cd.mul (hh_cd.contDiffAt.comp x hlog_cd)).mul
        (((EuclideanSpace.proj i₀).contDiff.contDiffAt).div hn_cd hnx.ne')
      exact h1_cd.add (contDiffAt_const.mul h2_cd)
  have hu_supp : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.exp R))
      fun x hx ↦ by
        rw [mem_closedBall_zero_iff]; by_contra! hgt
        exact hx (hu_large x hgt.le)
  have hu_0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u := fun hm ↦ by
    obtain ⟨x, hx_s, hx_b⟩ := Metric.mem_closure_iff.mp hm (Real.exp (-R)) (Real.exp_pos _)
    rw [dist_zero_left] at hx_b
    exact hx_s (hu_small x hx_b.le)
  refine ⟨⟨hu_cd, hu_supp, hu_0⟩, ?_⟩
  -- Pointwise squared gradient norm for x ≠ 0
  have hgrad_sq : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ≠ 0 →
      ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2 =
        ‖x‖ ^ (-(n : ℝ)) *
          (((deriv f (Real.log ‖x‖) - α * f (Real.log ‖x‖)) +
            ε * (deriv h (Real.log ‖x‖) - α * h (Real.log ‖x‖)) * (x i₀ / ‖x‖)) ^ 2 +
          ε ^ 2 * h (Real.log ‖x‖) ^ 2 * (1 - (x i₀ / ‖x‖) ^ 2)) := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set θ : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
    set θ₀ : ℝ := x i₀ / ‖x‖
    have hθ_norm : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
        inv_mul_cancel₀ hnx.ne']
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hinner_e₀_θ : ⟪e₀, θ⟫_ℝ = θ₀ := by
      dsimp only [e₀, θ, θ₀]
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      change ‖x‖⁻¹ * x i₀ = x i₀ / ‖x‖
      rw [div_eq_inv_mul]
    have horth : ⟪θ, e₀ - θ₀ • θ⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_comm, hinner_e₀_θ,
        real_inner_self_eq_norm_sq, hθ_norm]
      ring
    have hperp_sq : ‖e₀ - θ₀ • θ‖ ^ 2 = 1 - θ₀ ^ 2 := by
      rw [norm_sub_sq_real, he₀_norm, norm_smul, Real.norm_eq_abs, hθ_norm, mul_one, sq_abs,
        inner_smul_right, hinner_e₀_θ]
      ring
    have hf1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_radial_log (α := α) hf_cd hx)
    have hf2a := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_radial_log (α := α) hh_cd hx)
    have hf2b := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_coord_div_norm i₀ hx)
    have hf2 := hf2a.mul hf2b
    have hfu := hf1.add (hf2.const_mul ε)
    set A_c : ℝ := ‖x‖ ^ (-α - 1) * ((deriv f (Real.log ‖x‖) - α * f (Real.log ‖x‖)) +
      ε * (deriv h (Real.log ‖x‖) - α * h (Real.log ‖x‖)) * θ₀)
    set B_c : ℝ := ‖x‖ ^ (-α - 1) * (ε * h (Real.log ‖x‖))
    have hgu : HasGradientAt u (A_c • θ + B_c • (e₀ - θ₀ • θ)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd_eq :
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
              ((‖x‖ ^ (-α - 1) * (deriv f (Real.log ‖x‖) - α * f (Real.log ‖x‖))) •
                (‖x‖⁻¹ • x)) +
            ε • ((‖x‖ ^ (-α) * h (Real.log ‖x‖)) •
                InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
                  (‖x‖⁻¹ • (EuclideanSpace.single i₀ (1 : ℝ) - (x i₀ / ‖x‖) • (‖x‖⁻¹ • x))) +
              (x i₀ / ‖x‖) •
                InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
                  ((‖x‖ ^ (-α - 1) * (deriv h (Real.log ‖x‖) - α * h (Real.log ‖x‖))) •
                    (‖x‖⁻¹ • x))) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (A_c • θ + B_c • (e₀ - θ₀ • θ)) := by
        have hrpow : ‖x‖ ^ (-α) * ‖x‖⁻¹ = ‖x‖ ^ (-α - 1) := by
          rw [Real.rpow_sub hnx, Real.rpow_one, div_eq_mul_inv]
        ext v
        dsimp only [A_c, B_c, θ, e₀, θ₀]
        simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
          inner_add_left, inner_smul_left, conj_trivial, smul_eq_mul]
        rw [← hrpow]
        ring
      exact hfd_eq ▸ hfu
    have hnorm_sq : ‖gradient u x‖ ^ 2 = A_c ^ 2 + B_c ^ 2 * (1 - θ₀ ^ 2) := by
      have h1 : ‖A_c • θ‖ ^ 2 = A_c ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, hθ_norm, mul_one, sq_abs]
      have h2 : ‖B_c • (e₀ - θ₀ • θ)‖ ^ 2 = B_c ^ 2 * (1 - θ₀ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hperp_sq]
      rw [hgu.gradient, norm_add_sq_real, inner_smul_left, inner_smul_right, horth,
        mul_zero, mul_zero, h1, h2]
      ring
    rw [hnorm_sq]
    have hpow_merge : ‖x‖ ^ (-(2 * a)) * (‖x‖ ^ (-α - 1)) ^ 2 = ‖x‖ ^ (-(n : ℝ)) := by
      rw [← Real.rpow_natCast (‖x‖ ^ (-α - 1)) 2, ← Real.rpow_mul hnx.le, ← Real.rpow_add hnx]
      congr 1; dsimp only [α]; push_cast; ring
    dsimp only [A_c, B_c, θ₀]
    calc ‖x‖ ^ (-(2 * a)) * ((‖x‖ ^ (-α - 1) *
            ((deriv f (Real.log ‖x‖) - α * f (Real.log ‖x‖)) +
              ε * (deriv h (Real.log ‖x‖) - α * h (Real.log ‖x‖)) * (x i₀ / ‖x‖))) ^ 2 +
          (‖x‖ ^ (-α - 1) * (ε * h (Real.log ‖x‖))) ^ 2 * (1 - (x i₀ / ‖x‖) ^ 2))
        = (‖x‖ ^ (-(2 * a)) * (‖x‖ ^ (-α - 1)) ^ 2) *
            (((deriv f (Real.log ‖x‖) - α * f (Real.log ‖x‖)) +
              ε * (deriv h (Real.log ‖x‖) - α * h (Real.log ‖x‖)) * (x i₀ / ‖x‖)) ^ 2 +
            ε ^ 2 * h (Real.log ‖x‖) ^ 2 * (1 - (x i₀ / ‖x‖) ^ 2)) := by ring
      _ = ‖x‖ ^ (-(n : ℝ)) *
            (((deriv f (Real.log ‖x‖) - α * f (Real.log ‖x‖)) +
              ε * (deriv h (Real.log ‖x‖) - α * h (Real.log ‖x‖)) * (x i₀ / ‖x‖)) ^ 2 +
            ε ^ 2 * h (Real.log ‖x‖) ^ 2 * (1 - (x i₀ / ‖x‖) ^ 2)) := by rw [hpow_merge]
  have hE_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (Real.exp (-R) / 2)
      · have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦
            ‖y‖ ^ (-(2 * a)) * ‖gradient u y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          have huy : u =ᶠ[𝓝 y] 0 := by
            filter_upwards [isOpen_ball.mem_nhds
              (ball_subset_ball (by linarith [Real.exp_pos (-R)] :
                Real.exp (-R) / 2 ≤ Real.exp (-R)) hy)] with z hz
            exact hu_small z (mem_ball_zero_iff.mp hz).le
          have hgy : gradient u y = 0 := by rw [huy.gradient_eq]; simp
          simp [hgy]
        exact continuousAt_const.congr hev.symm
      · have hnx : 0 < ‖x‖ := by
          rw [mem_ball_zero_iff, not_lt] at hx; linarith [Real.exp_pos (-R)]
        have hgc : Continuous (gradient u) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
            (hu_cd.continuous_fderiv one_ne_zero)
        exact (continuous_norm.continuousAt.rpow_const (Or.inl hnx.ne')).mul
          (hgc.continuousAt.norm.pow 2)
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.exp R + 1))
        fun x hx ↦ ?_)
    rw [mem_closedBall_zero_iff]; by_contra! hgt
    have hu0 : u =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | Real.exp R < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (by linarith : Real.exp R < ‖x‖)] with y hy
      exact hu_large y (le_of_lt hy)
    have hgx : gradient u x = 0 := by rw [hu0.gradient_eq]; simp
    exact hx (by simp [hgx])
  rw [integral_eq_integral_toSphere_Ioi hn_pos hE_int]
  set I₁ : ℝ := ∫ t : ℝ, (deriv f t - α * f t) ^ 2
  set I₂ : ℝ := ∫ t : ℝ, (deriv f t - α * f t) * (deriv h t - α * h t)
  set I₃ : ℝ := ∫ t : ℝ, (deriv h t - α * h t) ^ 2
  set I₄ : ℝ := ∫ t : ℝ, h t ^ 2
  have hI₁_int : Integrable (fun t : ℝ ↦ (deriv f t - α * f t) ^ 2) :=
    (((hf_cd.continuous_deriv le_rfl).sub (continuous_const.mul hf_cd.continuous)).pow
      2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hf_cs.deriv.union hf_cs) fun t ht ↦ by
        by_contra hnot
        have h1 : deriv f t = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (Or.inl hm))
        have h2 : f t = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (Or.inr hm))
        exact ht (by simp [h1, h2]))
  have hI₂_int : Integrable (fun t : ℝ ↦ (deriv f t - α * f t) * (deriv h t - α * h t)) :=
    (((hf_cd.continuous_deriv le_rfl).sub (continuous_const.mul hf_cd.continuous)).mul
      ((hh_cd.continuous_deriv le_rfl).sub
        (continuous_const.mul hh_cd.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hf_cs.deriv.union hf_cs) fun t ht ↦ by
        by_contra hnot
        have h1 : deriv f t = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (Or.inl hm))
        have h2 : f t = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (Or.inr hm))
        exact ht (by simp [h1, h2]))
  have hI₃_int : Integrable (fun t : ℝ ↦ (deriv h t - α * h t) ^ 2) :=
    (((hh_cd.continuous_deriv le_rfl).sub (continuous_const.mul hh_cd.continuous)).pow
      2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hh_cs.deriv.union hh_cs) fun t ht ↦ by
        by_contra hnot
        have h1 : deriv h t = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (Or.inl hm))
        have h2 : h t = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (Or.inr hm))
        exact ht (by simp [h1, h2]))
  have hI₄_int : Integrable (fun t : ℝ ↦ h t ^ 2) :=
    (hh_cd.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hh_cs fun t ht ↦
        subset_closure (fun h0 ↦ ht (by simp [h0])))
  have hrad_eval : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (-(2 * a)) *
        ‖gradient u (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2) =
      I₁ + (2 * ε * I₂) * (θ : EuclideanSpace ℝ (Fin n)) i₀ +
        (ε ^ 2 * I₃) * ((θ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2 +
        (ε ^ 2 * I₄) * (1 - ((θ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2) := by
    intro θ
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    set θ₀ : ℝ := (θ : EuclideanSpace ℝ (Fin n)) i₀
    rw [setIntegral_Ioi_eq_integral_exp]
    have hpt : (fun t : ℝ ↦ Real.exp t * (Real.exp t ^ (n - 1) *
        (‖(Real.exp t) • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (-(2 * a)) *
          ‖gradient u ((Real.exp t) • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2))) =
        fun t : ℝ ↦ (deriv f t - α * f t) ^ 2 +
          (2 * ε * θ₀) * ((deriv f t - α * f t) * (deriv h t - α * h t)) +
          (ε ^ 2 * θ₀ ^ 2) * (deriv h t - α * h t) ^ 2 +
          (ε ^ 2 * (1 - θ₀ ^ 2)) * h t ^ 2 := by
      funext t
      have hrt : ‖(Real.exp t) • (θ : EuclideanSpace ℝ (Fin n))‖ = Real.exp t := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, hθ, mul_one]
      have hne : (Real.exp t) • (θ : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
        rw [← norm_pos_iff, hrt]; exact Real.exp_pos t
      rw [hgrad_sq hne, hrt, Real.log_exp]
      have hcoord : ((Real.exp t) • (θ : EuclideanSpace ℝ (Fin n))) i₀ / Real.exp t = θ₀ := by
        change (Real.exp t * θ₀) / Real.exp t = θ₀
        exact mul_div_cancel_left₀ _ (Real.exp_pos t).ne'
      rw [hcoord]
      have hpow : Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ (-(n : ℝ)) = 1 := by
        calc Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ (-(n : ℝ))
            = Real.exp t ^ (1 : ℝ) * Real.exp t ^ ((n - 1 : ℕ) : ℝ) *
                Real.exp t ^ (-(n : ℝ)) := by rw [Real.rpow_one, Real.rpow_natCast]
          _ = Real.exp t ^ ((1 : ℝ) + ((n - 1 : ℕ) : ℝ) + -(n : ℝ)) := by
                rw [← Real.rpow_add (Real.exp_pos t), ← Real.rpow_add (Real.exp_pos t)]
          _ = Real.exp t ^ (0 : ℝ) := by congr 1; push_cast [show 1 ≤ n by omega]; ring
          _ = 1 := Real.rpow_zero _
      calc Real.exp t * (Real.exp t ^ (n - 1) * (Real.exp t ^ (-(n : ℝ)) *
              ((deriv f t - α * f t + ε * (deriv h t - α * h t) * θ₀) ^ 2 +
                ε ^ 2 * h t ^ 2 * (1 - θ₀ ^ 2))))
          = (Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ (-(n : ℝ))) *
              ((deriv f t - α * f t + ε * (deriv h t - α * h t) * θ₀) ^ 2 +
                ε ^ 2 * h t ^ 2 * (1 - θ₀ ^ 2)) := by ring
        _ = 1 * ((deriv f t - α * f t + ε * (deriv h t - α * h t) * θ₀) ^ 2 +
              ε ^ 2 * h t ^ 2 * (1 - θ₀ ^ 2)) := by rw [hpow]
        _ = (deriv f t - α * f t) ^ 2 +
              (2 * ε * θ₀) * ((deriv f t - α * f t) * (deriv h t - α * h t)) +
              (ε ^ 2 * θ₀ ^ 2) * (deriv h t - α * h t) ^ 2 +
              (ε ^ 2 * (1 - θ₀ ^ 2)) * h t ^ 2 := by ring
    have ha12 : Integrable (fun t : ℝ ↦ (deriv f t - α * f t) ^ 2 +
        (2 * ε * θ₀) * ((deriv f t - α * f t) * (deriv h t - α * h t))) :=
      hI₁_int.add (hI₂_int.const_mul _)
    have ha123 : Integrable (fun t : ℝ ↦ (deriv f t - α * f t) ^ 2 +
        (2 * ε * θ₀) * ((deriv f t - α * f t) * (deriv h t - α * h t)) +
        (ε ^ 2 * θ₀ ^ 2) * (deriv h t - α * h t) ^ 2) :=
      ha12.add (hI₃_int.const_mul _)
    rw [hpt, integral_add ha123 (hI₄_int.const_mul _),
      integral_add ha12 (hI₃_int.const_mul _),
      integral_add hI₁_int (hI₂_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [I₁, I₂, I₃, I₄, θ₀]; ring
  simp_rw [hrad_eval]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclid_of_pos hn_pos
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hint_c : Integrable (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ I₁) σ :=
    integrable_const _
  have hint_1 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (2 * ε * I₂) * (θ : EuclideanSpace ℝ (Fin n)) i₀) σ :=
    (continuous_const.mul ((EuclideanSpace.proj i₀).continuous.comp
      continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_2 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (ε ^ 2 * I₃) * ((θ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2) σ :=
    (continuous_const.mul (((EuclideanSpace.proj i₀).continuous.comp
      continuous_subtype_val).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_3 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (ε ^ 2 * I₄) * (1 - ((θ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2)) σ :=
    (continuous_const.mul (continuous_const.sub (((EuclideanSpace.proj i₀).continuous.comp
      continuous_subtype_val).pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h12_s : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      I₁ + (2 * ε * I₂) * (θ : EuclideanSpace ℝ (Fin n)) i₀) σ := hint_c.add hint_1
  have h123_s : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      I₁ + (2 * ε * I₂) * (θ : EuclideanSpace ℝ (Fin n)) i₀ +
      (ε ^ 2 * I₃) * ((θ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2) σ := h12_s.add hint_2
  have hsq_s : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ((θ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2) σ :=
    (((EuclideanSpace.proj i₀).continuous.comp continuous_subtype_val).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add h123_s hint_3, integral_add h12_s hint_2, integral_add hint_c hint_1,
    integral_const, smul_eq_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_toSphere_coord_zero hn_pos i₀,
    integral_sub (integrable_const (1 : ℝ)) hsq_s,
    integral_const, smul_eq_mul, mul_one, integral_toSphere_coord_sq hn_pos i₀]
  have hI₁_eq : I₁ = ∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2) :=
    integral_deriv_sub_mul_sq hf_cd hf_cs
  have hI₃_eq : I₃ = ∫ t : ℝ, (deriv h t ^ 2 + α ^ 2 * h t ^ 2) :=
    integral_deriv_sub_mul_sq hh_cd hh_cs
  have hI₃₄ : I₃ + ((n : ℝ) - 1) * I₄ =
      ∫ t : ℝ, (deriv h t ^ 2 + (α ^ 2 + ((n : ℝ) - 1)) * h t ^ 2) := by
    rw [hI₃_eq]
    have h1 : Integrable (fun t : ℝ ↦ deriv h t ^ 2 + α ^ 2 * h t ^ 2) :=
      (((hh_cd.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hh_cs.deriv fun t ht ↦
          subset_closure (fun h0 ↦ ht (by simp [h0])))).add (hI₄_int.const_mul (α ^ 2))
    rw [← integral_const_mul, ← integral_add h1 (hI₄_int.const_mul ((n : ℝ) - 1))]
    congr 1; funext t; ring
  rw [← hI₃₄, hI₁_eq]
  field_simp [show (n : ℝ) ≠ 0 by positivity]
  ring

/-- Quadratic lower bound on the weighted `L^p` integral of the smoothly truncated perturbation
`u_R` using `(1 + z)^p ≥ 1 + p z + (p(p-1)/2)(1-ε)^(p-2) z^2`. -/
private lemma ckn_perturbed_lp_ge {n : ℕ} (hn : 3 ≤ n) {a b ε : ℝ} (ha : a < ((n : ℝ) - 2) / 2)
    (hab : a ≤ b) (hb1 : b < a + 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (R : ℕ)
    {χ W φ : ℝ → ℝ} (hχ_cd : ContDiff ℝ 1 χ) (hW_cd : ContDiff ℝ 1 W) (hφ_cd : ContDiff ℝ 1 φ)
    (hχ_bounds : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) (hχ_one : ∀ t, |t| ≤ (R : ℝ) → χ t = 1)
    (hχ_zero : ∀ t, (R : ℝ) + 1 ≤ |t| → χ t = 0)
    (hW_pos : ∀ t, 0 < W t) (hφ_pos : ∀ t, 0 < φ t) (hφ_le_W : ∀ t, φ t ≤ W t) :
    let p : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2 + 2 * (b - a))
    let α : ℝ := ((n : ℝ) - 2 - 2 * a) / 2
    let i₀ : Fin n := ⟨0, by omega⟩
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      ‖x‖ ^ (-α) * (χ (Real.log ‖x‖) * W (Real.log ‖x‖)) +
        ε * (‖x‖ ^ (-α) * (χ (Real.log ‖x‖) * φ (Real.log ‖x‖)) * (x i₀ / ‖x‖))
    let ω : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).real univ
    ω * ((∫ t in Icc (-(R : ℝ)) (R : ℝ), W t ^ p) +
        (ε ^ 2 / (n : ℝ)) * (p * (p - 1) / 2) * (1 - ε) ^ (p - 2) *
          ∫ t in Icc (-(R : ℝ)) (R : ℝ), W t ^ (p - 2) * φ t ^ 2) ≤
      ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u x|) ^ p := by
  intro p α i₀ u ω
  have hn_pos : 0 < n := by omega
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hden_pos : 0 < (n : ℝ) - 2 + 2 * (b - a) := by linarith
  have hp_gt2 : 2 < p := by dsimp only [p]; rw [lt_div_iff₀ hden_pos]; linarith
  have hp_pos : 0 < p := by linarith
  have hbal : (n : ℝ) - b * p = α * p := by dsimp only [p, α]; field_simp [hden_pos.ne']; ring
  have hu_small : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ Real.exp (-((R : ℝ) + 1)) → u x = 0 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [u, Real.zero_rpow (neg_ne_zero.mpr hα_pos.ne')]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hlog : Real.log ‖x‖ ≤ -((R : ℝ) + 1) := (Real.log_le_iff_le_exp hnx).mpr hx
      have habs : (R : ℝ) + 1 ≤ |Real.log ‖x‖| := by rw [abs_of_nonpos (by linarith)]; linarith
      simp [u, hχ_zero _ habs]
  have hu_large : ∀ x : EuclideanSpace ℝ (Fin n), Real.exp ((R : ℝ) + 1) ≤ ‖x‖ → u x = 0 := by
    intro x hx
    have hnx : 0 < ‖x‖ := lt_of_lt_of_le (Real.exp_pos _) hx
    have hlog : (R : ℝ) + 1 ≤ Real.log ‖x‖ := (Real.le_log_iff_exp_le hnx).mpr hx
    have habs : (R : ℝ) + 1 ≤ |Real.log ‖x‖| := by rw [abs_of_nonneg (by linarith)]; exact hlog
    simp [u, hχ_zero _ habs]
  have hLp_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ (-b) * |u x|) ^ p) := by
    have hu_cont : Continuous u := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (Real.exp (-((R : ℝ) + 1)))
      · have hev : u =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          exact hu_small y (mem_ball_zero_iff.mp hy).le
        exact continuousAt_const.congr hev.symm
      · have hnx : 0 < ‖x‖ := by
          rw [mem_ball_zero_iff, not_lt] at hx; exact lt_of_lt_of_le (Real.exp_pos _) hx
        have hn_c : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
          continuous_norm.continuousAt
        have hlog_c : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖y‖) x :=
          (Real.continuousAt_log hnx.ne').comp hn_c
        have hpow_c : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-α)) x :=
          hn_c.rpow_const (Or.inl hnx.ne')
        exact (hpow_c.mul ((hχ_cd.continuous.continuousAt.comp hlog_c).mul
          (hW_cd.continuous.continuousAt.comp hlog_c))).add
          (continuousAt_const.mul ((hpow_c.mul ((hχ_cd.continuous.continuousAt.comp hlog_c).mul
            (hφ_cd.continuous.continuousAt.comp hlog_c))).mul
            ((EuclideanSpace.proj i₀).continuous.continuousAt.div hn_c hnx.ne')))
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ (-b) * |u x|) ^ p) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (Real.exp (-((R : ℝ) + 1)) / 2)
      · have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ (-b) * |u y|) ^ p) =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          simp [hu_small y (mem_ball_zero_iff.mp
            (ball_subset_ball (by linarith [Real.exp_pos (-((R : ℝ) + 1))] :
              Real.exp (-((R : ℝ) + 1)) / 2 ≤ Real.exp (-((R : ℝ) + 1))) hy)).le,
            Real.zero_rpow hp_pos.ne']
        exact continuousAt_const.congr hev.symm
      · have hnx : 0 < ‖x‖ := by
          rw [mem_ball_zero_iff, not_lt] at hx; linarith [Real.exp_pos (-((R : ℝ) + 1))]
        exact ((continuous_norm.continuousAt.rpow_const (Or.inl hnx.ne')).mul
          hu_cont.continuousAt.abs).rpow_const (Or.inr hp_pos.le)
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall 0 (Real.exp ((R : ℝ) + 1))) fun x hx ↦ ?_)
    rw [mem_closedBall_zero_iff]; by_contra! hgt
    exact hx (by simp [hu_large x hgt.le, Real.zero_rpow hp_pos.ne'])
  rw [integral_eq_integral_toSphere_Ioi hn_pos hLp_int]
  set S₀ : ℝ := ∫ t in Icc (-(R : ℝ)) (R : ℝ), W t ^ p
  set S₁ : ℝ := ∫ t in Icc (-(R : ℝ)) (R : ℝ), W t ^ (p - 1) * φ t
  set S₂ : ℝ := ∫ t in Icc (-(R : ℝ)) (R : ℝ), W t ^ (p - 2) * φ t ^ 2
  have hS₀_int : IntegrableOn (fun t : ℝ ↦ W t ^ p) (Icc (-(R : ℝ)) (R : ℝ)) :=
    (hW_cd.continuous.rpow_const fun t ↦ Or.inl (hW_pos t).ne').integrableOn_Icc
  have hS₁_int : IntegrableOn (fun t : ℝ ↦ W t ^ (p - 1) * φ t) (Icc (-(R : ℝ)) (R : ℝ)) :=
    ((hW_cd.continuous.rpow_const fun t ↦ Or.inl (hW_pos t).ne').mul
      hφ_cd.continuous).integrableOn_Icc
  have hS₂_int : IntegrableOn (fun t : ℝ ↦ W t ^ (p - 2) * φ t ^ 2) (Icc (-(R : ℝ)) (R : ℝ)) :=
    ((hW_cd.continuous.rpow_const fun t ↦ Or.inl (hW_pos t).ne').mul
      (hφ_cd.continuous.pow 2)).integrableOn_Icc
  have hrad_ge : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      S₀ + (p * ε * S₁) * (θ : EuclideanSpace ℝ (Fin n)) i₀ +
        ((p * (p - 1) / 2) * (1 - ε) ^ (p - 2) * ε ^ 2 * S₂) *
          ((θ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2 ≤
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (-b) *
        |u (r • (θ : EuclideanSpace ℝ (Fin n)))|) ^ p := by
    intro θ
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    set θ₀ : ℝ := (θ : EuclideanSpace ℝ (Fin n)) i₀
    have hθ₀_le : |θ₀| ≤ 1 := by
      have h := PiLp.norm_apply_le (θ : EuclideanSpace ℝ (Fin n)) i₀
      simpa [Real.norm_eq_abs, hθ] using h
    rw [setIntegral_Ioi_eq_integral_exp]
    have hpt : (fun t : ℝ ↦ Real.exp t * (Real.exp t ^ (n - 1) *
        (‖(Real.exp t) • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (-b) *
          |u ((Real.exp t) • (θ : EuclideanSpace ℝ (Fin n)))|) ^ p)) =
        fun t : ℝ ↦ χ t ^ p * |W t + ε * φ t * θ₀| ^ p := by
      funext t
      have hrt : ‖(Real.exp t) • (θ : EuclideanSpace ℝ (Fin n))‖ = Real.exp t := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, hθ, mul_one]
      have hcoord : ((Real.exp t) • (θ : EuclideanSpace ℝ (Fin n))) i₀ / Real.exp t = θ₀ := by
        change (Real.exp t * θ₀) / Real.exp t = θ₀
        exact mul_div_cancel_left₀ _ (Real.exp_pos t).ne'
      have hu_val : u ((Real.exp t) • (θ : EuclideanSpace ℝ (Fin n))) =
          Real.exp t ^ (-α) * (χ t * (W t + ε * φ t * θ₀)) := by
        dsimp only [u]; rw [hrt, Real.log_exp, hcoord]; ring
      rw [hrt, hu_val, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos t) _),
        abs_of_nonneg (hχ_bounds t).1]
      have hmul_in : Real.exp t ^ (-b) * (Real.exp t ^ (-α) * (χ t * |W t + ε * φ t * θ₀|)) =
          Real.exp t ^ (-b + -α) * (χ t * |W t + ε * φ t * θ₀|) := by
        rw [← mul_assoc, ← Real.rpow_add (Real.exp_pos t)]
      rw [hmul_in, Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos t).le _)
          (mul_nonneg (hχ_bounds t).1 (abs_nonneg _)),
        Real.mul_rpow (hχ_bounds t).1 (abs_nonneg _),
        ← Real.rpow_mul (Real.exp_pos t).le]
      have hpow : Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ ((-b + -α) * p) = 1 := by
        calc Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ ((-b + -α) * p)
            = Real.exp t ^ (1 : ℝ) * Real.exp t ^ ((n - 1 : ℕ) : ℝ) *
                Real.exp t ^ ((-b + -α) * p) := by rw [Real.rpow_one, Real.rpow_natCast]
          _ = Real.exp t ^ ((1 : ℝ) + ((n - 1 : ℕ) : ℝ) + (-b + -α) * p) := by
                rw [← Real.rpow_add (Real.exp_pos t), ← Real.rpow_add (Real.exp_pos t)]
          _ = Real.exp t ^ (0 : ℝ) := by congr 1; push_cast [show 1 ≤ n by omega]; linarith
          _ = 1 := Real.rpow_zero _
      calc Real.exp t * (Real.exp t ^ (n - 1) *
              (Real.exp t ^ ((-b + -α) * p) * (χ t ^ p * |W t + ε * φ t * θ₀| ^ p)))
          = (Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ ((-b + -α) * p)) *
              (χ t ^ p * |W t + ε * φ t * θ₀| ^ p) := by ring
        _ = 1 * (χ t ^ p * |W t + ε * φ t * θ₀| ^ p) := by rw [hpow]
        _ = χ t ^ p * |W t + ε * φ t * θ₀| ^ p := one_mul _
    rw [hpt]
    have hfull_int : Integrable (fun t : ℝ ↦ χ t ^ p * |W t + ε * φ t * θ₀| ^ p) := by
      have hc : Continuous (fun t : ℝ ↦ χ t ^ p * |W t + ε * φ t * θ₀| ^ p) :=
        (hχ_cd.continuous.rpow_const fun _ ↦ Or.inr hp_pos.le).mul
          ((hW_cd.continuous.add ((continuous_const.mul hφ_cd.continuous).mul
            continuous_const)).abs.rpow_const fun _ ↦ Or.inr hp_pos.le)
      exact hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -((R : ℝ) + 1)) (b := (R : ℝ) + 1)) fun t ht ↦ by
            rw [mem_Icc, ← abs_le]; by_contra! hgt
            exact ht (by simp [hχ_zero t hgt.le, Real.zero_rpow hp_pos.ne']))
    have hlow01 : IntegrableOn (fun t : ℝ ↦ W t ^ p + (p * ε * θ₀) * (W t ^ (p - 1) * φ t))
        (Icc (-(R : ℝ)) (R : ℝ)) := hS₀_int.add (hS₁_int.const_mul _)
    have hlow_int : IntegrableOn (fun t : ℝ ↦ W t ^ p + (p * ε * θ₀) * (W t ^ (p - 1) * φ t) +
        ((p * (p - 1) / 2) * (1 - ε) ^ (p - 2) * ε ^ 2 * θ₀ ^ 2) * (W t ^ (p - 2) * φ t ^ 2))
        (Icc (-(R : ℝ)) (R : ℝ)) := hlow01.add (hS₂_int.const_mul _)
    have hstep1 : ∫ t in Icc (-(R : ℝ)) (R : ℝ),
          (W t ^ p + (p * ε * θ₀) * (W t ^ (p - 1) * φ t) +
            ((p * (p - 1) / 2) * (1 - ε) ^ (p - 2) * ε ^ 2 * θ₀ ^ 2) *
              (W t ^ (p - 2) * φ t ^ 2)) =
        S₀ + (p * ε * S₁) * θ₀ +
          ((p * (p - 1) / 2) * (1 - ε) ^ (p - 2) * ε ^ 2 * S₂) * θ₀ ^ 2 := by
      rw [integral_add hlow01 (hS₂_int.const_mul _),
        integral_add hS₀_int (hS₁_int.const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp only [S₀, S₁, S₂]; ring
    rw [← hstep1]
    calc ∫ t in Icc (-(R : ℝ)) (R : ℝ),
            (W t ^ p + (p * ε * θ₀) * (W t ^ (p - 1) * φ t) +
              ((p * (p - 1) / 2) * (1 - ε) ^ (p - 2) * ε ^ 2 * θ₀ ^ 2) *
                (W t ^ (p - 2) * φ t ^ 2))
        ≤ ∫ t in Icc (-(R : ℝ)) (R : ℝ), χ t ^ p * |W t + ε * φ t * θ₀| ^ p := by
          refine setIntegral_mono_on hlow_int hfull_int.integrableOn measurableSet_Icc
            fun t ht ↦ ?_
          rw [hχ_one t (abs_le.mpr ht), Real.one_rpow, one_mul]
          set z : ℝ := ε * (φ t / W t) * θ₀
          have hz_le : |z| ≤ ε := by
            dsimp only [z]
            rw [abs_mul, abs_mul, abs_of_pos hε0, abs_of_pos (div_pos (hφ_pos t) (hW_pos t))]
            have hdiv1 : φ t / W t ≤ 1 := (div_le_one (hW_pos t)).mpr (hφ_le_W t)
            calc ε * (φ t / W t) * |θ₀| ≤ ε * 1 * 1 := by gcongr
              _ = ε := by ring
          have hpos_sum : 0 < W t + ε * φ t * θ₀ := by
            have h1 : |ε * φ t * θ₀| ≤ ε * W t := by
              rw [abs_mul, abs_mul, abs_of_pos hε0, abs_of_pos (hφ_pos t)]
              calc ε * φ t * |θ₀| ≤ ε * W t * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (hφ_le_W t) hε0.le) hθ₀_le
                      (abs_nonneg _) (mul_nonneg hε0.le (hW_pos t).le)
                _ = ε * W t := mul_one _
            nlinarith [(abs_le.mp h1).1, hW_pos t, hε1]
          rw [abs_of_pos hpos_sum]
          have hfac : W t + ε * φ t * θ₀ = W t * (1 + z) := by
            dsimp only [z]; field_simp [(hW_pos t).ne']
          rw [hfac, Real.mul_rpow (hW_pos t).le (by linarith [(abs_le.mp hz_le).1])]
          have hquad := rpow_one_add_ge_quad hp_gt2 hε0 hε1 hz_le
          have hmul := mul_le_mul_of_nonneg_left hquad (Real.rpow_nonneg (hW_pos t).le p)
          refine le_trans (le_of_eq ?_) hmul
          have hWp1 : W t ^ p * (φ t / W t) = W t ^ (p - 1) * φ t := by
            rw [Real.rpow_sub (hW_pos t), Real.rpow_one]; field_simp [(hW_pos t).ne']
          have hWp2 : W t ^ p * (φ t / W t) ^ 2 = W t ^ (p - 2) * φ t ^ 2 := by
            rw [Real.rpow_sub (hW_pos t), Real.rpow_two]; field_simp [(hW_pos t).ne']
          dsimp only [z]
          calc W t ^ p + p * ε * θ₀ * (W t ^ (p - 1) * φ t) +
                  p * (p - 1) / 2 * (1 - ε) ^ (p - 2) * ε ^ 2 * θ₀ ^ 2 *
                    (W t ^ (p - 2) * φ t ^ 2)
              = W t ^ p + p * ε * θ₀ * (W t ^ p * (φ t / W t)) +
                  p * (p - 1) / 2 * (1 - ε) ^ (p - 2) * ε ^ 2 * θ₀ ^ 2 *
                    (W t ^ p * (φ t / W t) ^ 2) := by rw [hWp1, hWp2]
            _ = W t ^ p * (1 + p * (ε * (φ t / W t) * θ₀) +
                  p * (p - 1) / 2 * (1 - ε) ^ (p - 2) *
                    (ε * (φ t / W t) * θ₀) ^ 2) := by ring
      _ ≤ ∫ t : ℝ, χ t ^ p * |W t + ε * φ t * θ₀| ^ p :=
          setIntegral_le_integral hfull_int
            (Eventually.of_forall fun t ↦ mul_nonneg
              (Real.rpow_nonneg (hχ_bounds t).1 _) (Real.rpow_nonneg (abs_nonneg _) _))
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclid_of_pos hn_pos
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hi0 : Integrable (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ S₀) σ :=
    integrable_const _
  have hi1 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (p * ε * S₁) * (θ : EuclideanSpace ℝ (Fin n)) i₀) σ :=
    (continuous_const.mul ((EuclideanSpace.proj i₀).continuous.comp
      continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ((p * (p - 1) / 2) * (1 - ε) ^ (p - 2) * ε ^ 2 * S₂) *
        ((θ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2) σ :=
    (continuous_const.mul (((EuclideanSpace.proj i₀).continuous.comp
      continuous_subtype_val).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi01 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      S₀ + (p * ε * S₁) * (θ : EuclideanSpace ℝ (Fin n)) i₀) σ := hi0.add hi1
  have hlow_sph_int : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      S₀ + (p * ε * S₁) * (θ : EuclideanSpace ℝ (Fin n)) i₀ +
        ((p * (p - 1) / 2) * (1 - ε) ^ (p - 2) * ε ^ 2 * S₂) *
          ((θ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2) σ := hi01.add hi2
  have hrhs_sph_int : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (-b) *
        |u (r • (θ : EuclideanSpace ℝ (Fin n)))|) ^ p) σ := by
    have hmp :=
      (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_homeomorphUnitSphereProd
    rw [finrank_euclideanSpace_fin] at hmp
    let g_p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) → ℝ :=
      fun q ↦ (‖q.2.1 • q.1.1‖ ^ (-b) * |u (q.2.1 • q.1.1)|) ^ p
    have hcomp : g_p ∘ homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) =
        fun x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) ↦ (‖x.1‖ ^ (-b) * |u x.1|) ^ p := by
      funext x
      simp only [g_p, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2), one_smul]
    have hgp_int : Integrable g_p (σ.prod (Measure.volumeIoiPow (n - 1))) := by
      rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp]
      change Integrable ((fun x : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ ^ (-b) * |u x|) ^ p) ∘ Subtype.val) _
      rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
      exact hLp_int.integrableOn
    refine hgp_int.integral_prod_left.congr (Eventually.of_forall fun θ ↦ ?_)
    simp only [g_p, Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const _).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi
        fun r ↦ Real.toNNReal (r ^ (n - 1)) •
          (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (-b) *
            |u (r • (θ : EuclideanSpace ℝ (Fin n)))|) ^ p]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]
  have hsph_eval : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (S₀ + (p * ε * S₁) * (θ : EuclideanSpace ℝ (Fin n)) i₀ +
        ((p * (p - 1) / 2) * (1 - ε) ^ (p - 2) * ε ^ 2 * S₂) *
          ((θ : EuclideanSpace ℝ (Fin n)) i₀) ^ 2) ∂σ =
      ω * (S₀ + (ε ^ 2 / (n : ℝ)) * (p * (p - 1) / 2) * (1 - ε) ^ (p - 2) * S₂) := by
    rw [integral_add hi01 hi2, integral_add hi0 hi1,
      integral_const, smul_eq_mul, integral_const_mul, integral_const_mul,
      integral_toSphere_coord_zero hn_pos i₀, integral_toSphere_coord_sq hn_pos i₀]
    dsimp only [ω, σ]; ring
  rw [← hsph_eval]
  exact integral_mono hlow_sph_int hrhs_sph_int hrad_ge

private def smoothCutoff (R : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((R : ℝ) + 1 - t) * Real.smoothTransition ((R : ℝ) + 1 + t)

private lemma smoothCutoff_contDiff (R : ℕ) : ContDiff ℝ 1 (smoothCutoff R) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private lemma smoothCutoff_bounds (R : ℕ) (t : ℝ) :
    0 ≤ smoothCutoff R t ∧ smoothCutoff R t ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

private lemma smoothCutoff_one (R : ℕ) (t : ℝ) (ht : |t| ≤ (R : ℝ)) : smoothCutoff R t = 1 := by
  have hle := abs_le.mp ht
  simp [smoothCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (R : ℝ) + 1 - t),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (R : ℝ) + 1 + t)]

private lemma smoothCutoff_zero (R : ℕ) (t : ℝ) (ht : (R : ℝ) + 1 ≤ |t|) :
    smoothCutoff R t = 0 := by
  rcases le_or_gt 0 t with htp | htn
  · rw [abs_of_nonneg htp] at ht
    simp [smoothCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : (R : ℝ) + 1 - t ≤ 0)]
  · rw [abs_of_neg htn] at ht
    simp [smoothCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : (R : ℝ) + 1 + t ≤ 0)]

private lemma exists_smoothCutoff_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℕ) (t : ℝ), |deriv (smoothCutoff R) t| ≤ 2 * M := by
  obtain ⟨M_st, hM_st_nn, hM_st⟩ :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
    have hcont_st : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      hcont_st.abs.continuousOn
    refine ⟨|deriv Real.smoothTransition t₀|, abs_nonneg _, fun t ↦ ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact ht₀ ht
    · have hder0 : deriv Real.smoothTransition t = 0 := by
        rcases not_and_or.mp ht with ht0 | ht1
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] 0 := by
            filter_upwards [gt_mem_nhds (not_le.mp ht0)] with s hs
            exact Real.smoothTransition.zero_of_nonpos hs.le
          rw [hev.deriv_eq]; simp
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] 1 := by
            filter_upwards [lt_mem_nhds (not_le.mp ht1)] with s hs
            exact Real.smoothTransition.one_of_one_le hs.le
          rw [hev.deriv_eq]; simp
      rw [hder0, abs_zero]; exact abs_nonneg _
  refine ⟨M_st, hM_st_nn, fun R t ↦ ?_⟩
  have h1 : HasDerivAt (fun s ↦ Real.smoothTransition ((R : ℝ) + 1 - s))
      (-deriv Real.smoothTransition ((R : ℝ) + 1 - t)) t := by
    have ha' : HasDerivAt (fun s : ℝ ↦ (R : ℝ) + 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub ((R : ℝ) + 1)
    have hc := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((R : ℝ) + 1 - t)).hasDerivAt.comp t ha'
    change HasDerivAt (fun s ↦ Real.smoothTransition ((R : ℝ) + 1 - s))
      (deriv Real.smoothTransition ((R : ℝ) + 1 - t) * (-1)) t at hc
    simpa using hc
  have h2 : HasDerivAt (fun s ↦ Real.smoothTransition ((R : ℝ) + 1 + s))
      (deriv Real.smoothTransition ((R : ℝ) + 1 + t)) t := by
    have ha' : HasDerivAt (fun s : ℝ ↦ (R : ℝ) + 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add ((R : ℝ) + 1)
    have hc := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((R : ℝ) + 1 + t)).hasDerivAt.comp t ha'
    change HasDerivAt (fun s ↦ Real.smoothTransition ((R : ℝ) + 1 + s))
      (deriv Real.smoothTransition ((R : ℝ) + 1 + t) * 1) t at hc
    simpa using hc
  have hmul : HasDerivAt (smoothCutoff R)
      (-deriv Real.smoothTransition ((R : ℝ) + 1 - t) * Real.smoothTransition ((R : ℝ) + 1 + t) +
        Real.smoothTransition ((R : ℝ) + 1 - t) *
          deriv Real.smoothTransition ((R : ℝ) + 1 + t)) t :=
    h1.mul h2
  rw [hmul.deriv]
  calc |-deriv Real.smoothTransition ((R : ℝ) + 1 - t) *
          Real.smoothTransition ((R : ℝ) + 1 + t) +
        Real.smoothTransition ((R : ℝ) + 1 - t) *
          deriv Real.smoothTransition ((R : ℝ) + 1 + t)|
      ≤ |-deriv Real.smoothTransition ((R : ℝ) + 1 - t) *
          Real.smoothTransition ((R : ℝ) + 1 + t)| +
        |Real.smoothTransition ((R : ℝ) + 1 - t) *
          deriv Real.smoothTransition ((R : ℝ) + 1 + t)| := abs_add_le _ _
    _ ≤ M_st * 1 + 1 * M_st := by
          rw [abs_mul, abs_neg, abs_mul,
            abs_of_nonneg (Real.smoothTransition.nonneg _),
            abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact add_le_add
            (mul_le_mul (hM_st _) (Real.smoothTransition.le_one _)
              (Real.smoothTransition.nonneg _) hM_st_nn)
            (mul_le_mul (Real.smoothTransition.le_one _) (hM_st _)
              (abs_nonneg _) zero_le_one)
    _ = 2 * M_st := by ring

private lemma cutoff_energy_tendsto {c : ℝ} (hc : 0 ≤ c) {F : ℝ → ℝ} (hF_cd : ContDiff ℝ 1 F)
    (hF_sq : Integrable (fun t : ℝ ↦ F t ^ 2))
    (hFd_sq : Integrable (fun t : ℝ ↦ deriv F t ^ 2)) :
    Tendsto (fun R : ℕ ↦ ∫ t : ℝ, (deriv (fun s ↦ smoothCutoff R s * F s) t ^ 2 +
        c * (smoothCutoff R t * F t) ^ 2))
      atTop (𝓝 (∫ t : ℝ, (deriv F t ^ 2 + c * F t ^ 2))) := by
  obtain ⟨M_st, _, hM_bound⟩ := exists_smoothCutoff_deriv_bound
  have hdom_int : Integrable (fun t : ℝ ↦ (8 * M_st ^ 2 + c) * F t ^ 2 + 2 * deriv F t ^ 2) :=
    (hF_sq.const_mul _).add (hFd_sq.const_mul 2)
  refine tendsto_integral_of_dominated_convergence _ (fun R ↦ ?_) hdom_int (fun R ↦ ?_) ?_
  · exact ((((smoothCutoff_contDiff R).mul hF_cd).continuous_deriv le_rfl).pow 2 |>.add
      (continuous_const.mul (((smoothCutoff_contDiff R).mul hF_cd).continuous.pow
        2))).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hc (sq_nonneg _)))]
    have hd : deriv (fun s ↦ smoothCutoff R s * F s) t =
        deriv (smoothCutoff R) t * F t + smoothCutoff R t * deriv F t :=
      (((smoothCutoff_contDiff R).differentiable one_ne_zero t).hasDerivAt.mul
        (hF_cd.differentiable one_ne_zero t).hasDerivAt).deriv
    have hsq1 : deriv (fun s ↦ smoothCutoff R s * F s) t ^ 2 ≤
        2 * (deriv (smoothCutoff R) t * F t) ^ 2 + 2 * (smoothCutoff R t * deriv F t) ^ 2 := by
      rw [hd]; nlinarith [sq_nonneg (deriv (smoothCutoff R) t * F t - smoothCutoff R t * deriv F t)]
    have hχd : deriv (smoothCutoff R) t ^ 2 ≤ (2 * M_st) ^ 2 := by
      rw [← sq_abs (deriv (smoothCutoff R) t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM_bound R t) 2
    have hχ2 : smoothCutoff R t ^ 2 ≤ 1 := by
      nlinarith [(smoothCutoff_bounds R t).1, (smoothCutoff_bounds R t).2]
    have h1 : (deriv (smoothCutoff R) t * F t) ^ 2 ≤ (2 * M_st) ^ 2 * F t ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hχd (sq_nonneg _)
    have h2 : (smoothCutoff R t * deriv F t) ^ 2 ≤ deriv F t ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (deriv F t)]
    have h3 : (smoothCutoff R t * F t) ^ 2 ≤ F t ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (F t)]
    nlinarith
  · refine Eventually.of_forall fun t ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (|t| + 1)
    filter_upwards [eventually_ge_atTop N] with R hR_ge
    have hR_gt : |t| + 1 < (R : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hR_ge)
    have hev : (fun s ↦ smoothCutoff R s * F s) =ᶠ[𝓝 t] F := by
      filter_upwards [Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with s hs
      have habs : |s| ≤ (R : ℝ) := by
        rw [abs_le]
        have := abs_le.mp (le_refl |t|)
        constructor <;> linarith [hs.1, hs.2]
      simp [smoothCutoff_one R s habs]
    rw [hev.deriv_eq, hev.eq_of_nhds]

private lemma setIntegral_Icc_tendsto {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_nn : ∀ t, 0 ≤ F t) (hF_int : Integrable F) :
    Tendsto (fun R : ℕ ↦ ∫ t in Icc (-(R : ℝ)) (R : ℝ), F t) atTop (𝓝 (∫ t : ℝ, F t)) := by
  have heq : ∀ R : ℕ, ∫ t in Icc (-(R : ℝ)) (R : ℝ), F t =
      ∫ t : ℝ, (Icc (-(R : ℝ)) (R : ℝ)).indicator F t :=
    fun R ↦ (integral_indicator measurableSet_Icc).symm
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence F
    (fun R ↦ hF_cont.aestronglyMeasurable.indicator measurableSet_Icc)
    hF_int (fun R ↦ Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
  · by_cases ht : t ∈ Icc (-(R : ℝ)) (R : ℝ)
    · simp [Set.indicator_of_mem ht, Real.norm_of_nonneg (hF_nn t)]
    · simp [Set.indicator_of_notMem ht, hF_nn t]
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    filter_upwards [eventually_ge_atTop N] with R hR_ge
    have ht : t ∈ Icc (-(R : ℝ)) (R : ℝ) :=
      abs_le.mp (le_of_lt (lt_of_lt_of_le hN (by exact_mod_cast hR_ge)))
    simp [Set.indicator_of_mem ht]

/-- **Felli–Schneider Non-Radial Symmetry Breaking Below `b_FS(a)` (standard Lean axioms)**:
for every `n ≥ 3`, `a < 0`, and `a ≤ b < b_FS(n, a)`, there exists a smooth compactly supported
non-radial test function `u ∈ C^1_c(ℝ^n \ {0})` with positive weighted `L^p` integral whose CKN
Rayleigh quotient is strictly smaller than that of every nonzero radial `v ∈ C^1_c(ℝ^n \ {0})`. -/
theorem felli_schneider_symmetry_breaking {n : ℕ} (hn : 3 ≤ n)
    {a b : ℝ} (ha_neg : a < 0) (hab : a ≤ b)
    (hb_fs : b < (n : ℝ) * ((n : ℝ) - 2 - 2 * a) /
        (2 * Real.sqrt (((n : ℝ) - 2 - 2 * a) ^ 2 + 4 * ((n : ℝ) - 1))) +
      a - ((n : ℝ) - 2) / 2) :
    let p := 2 * (n : ℝ) / ((n : ℝ) - 2 + 2 * (b - a))
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u ∧
        0 < ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u x|) ^ p ∧
        ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
          (∃ g : ℝ → ℝ, ∀ x, v x = g ‖x‖) →
          ContDiff ℝ 1 v → HasCompactSupport v → (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport v →
          0 < ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |v x|) ^ p →
          (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2) /
              (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u x|) ^ p) ^ (2 / p) <
            (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient v x‖ ^ 2) /
              (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |v x|) ^ p) ^ (2 / p) := by
  intro p
  have hn_pos : 0 < n := by omega
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : a < ((n : ℝ) - 2) / 2 := by linarith
  set d : ℝ := (n : ℝ) - 2 - 2 * a
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  set α : ℝ := d / 2
  have hα_pos : 0 < α := by positivity
  have hsqrt_pos : 0 < Real.sqrt (d ^ 2 + 4 * ((n : ℝ) - 1)) := Real.sqrt_pos.mpr (by nlinarith)
  have hb1 : b < a + 1 := by
    have hlt_sq : d < Real.sqrt (d ^ 2 + 4 * ((n : ℝ) - 1)) :=
      calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd_pos.le).symm
        _ < Real.sqrt (d ^ 2 + 4 * ((n : ℝ) - 1)) :=
            Real.sqrt_lt_sqrt (sq_nonneg d) (by linarith)
    have hfrac : (n : ℝ) * d / (2 * Real.sqrt (d ^ 2 + 4 * ((n : ℝ) - 1))) < (n : ℝ) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    dsimp only [d] at hfrac
    linarith
  have hden_pos : 0 < (n : ℝ) - 2 + 2 * (b - a) := by linarith
  have hp_gt2 : 2 < p := by dsimp only [p]; rw [lt_div_iff₀ hden_pos]; linarith
  have hp_pos : 0 < p := by linarith
  have hinstab : (n : ℝ) - 1 - (p ^ 2 - 4) / 4 * α ^ 2 < 0 := by
    have h1 : d + 2 * b < (n : ℝ) * d / Real.sqrt (d ^ 2 + 4 * ((n : ℝ) - 1)) := by
      have hdiv : (n : ℝ) * d / (2 * Real.sqrt (d ^ 2 + 4 * ((n : ℝ) - 1))) =
          ((n : ℝ) * d / Real.sqrt (d ^ 2 + 4 * ((n : ℝ) - 1))) / 2 := by ring
      dsimp only [d] at hb_fs hdiv ⊢
      linarith
    have hdb_pos : 0 < d + 2 * b := by dsimp only [d]; linarith
    have h2 : Real.sqrt (d ^ 2 + 4 * ((n : ℝ) - 1)) < p * α := by
      have hpa : p * α = (n : ℝ) * d / (d + 2 * b) := by
        dsimp only [p, α, d]
        have heq : (n : ℝ) - 2 + 2 * (b - a) = (n : ℝ) - 2 - 2 * a + 2 * b := by ring
        rw [heq]; field_simp [show (n : ℝ) - 2 - 2 * a + 2 * b ≠ 0 by linarith]
      rw [hpa, lt_div_iff₀ hdb_pos, mul_comm]
      exact (lt_div_iff₀ hsqrt_pos).mp h1
    have hsq := sq_lt_sq' (by linarith [hsqrt_pos, mul_pos hp_pos hα_pos]) h2
    rw [Real.sq_sqrt (by nlinarith)] at hsq
    dsimp only [α] at hsq ⊢
    nlinarith
  let W : ℝ → ℝ := fun t ↦ solitonProfile1D p (α * t)
  let φ : ℝ → ℝ := fun t ↦ W t ^ (p / 2)
  have hW_pos : ∀ t, 0 < W t := fun t ↦ solitonProfile1D_pos p (α * t)
  have hW_le1 : ∀ t, W t ≤ 1 := fun t ↦ solitonProfile1D_le_one hp_gt2 (α * t)
  have hφ_pos : ∀ t, 0 < φ t := fun t ↦ Real.rpow_pos_of_pos (hW_pos t) _
  have hφ_le_W : ∀ t, φ t ≤ W t := fun t ↦
    (Real.rpow_le_rpow_of_exponent_ge (hW_pos t) (hW_le1 t)
      (by linarith : (1 : ℝ) ≤ p / 2)).trans_eq (Real.rpow_one _)
  have hW_cd : ContDiff ℝ 1 W := by
    have hcd1 : ContDiff ℝ 1 (solitonProfile1D p) := by
      rw [show solitonProfile1D p = fun t ↦
          (Real.cosh (((p - 2) / 2) * t)) ^ (-(2 / (p - 2))) from funext (solitonProfile1D_def p)]
      exact (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).rpow_const_of_ne
        fun _ ↦ (Real.cosh_pos _).ne'
    exact hcd1.comp (contDiff_const.mul contDiff_id)
  have hφ_cd : ContDiff ℝ 1 φ := hW_cd.rpow_const_of_ne fun t ↦ (hW_pos t).ne'
  set I_E : ℝ := ∫ t : ℝ, (deriv W t ^ 2 + α ^ 2 * W t ^ 2)
  set I_N : ℝ := ∫ t : ℝ, W t ^ p
  have hW_int : Integrable (fun t : ℝ ↦ W t ^ 2) ∧ Integrable (fun t : ℝ ↦ deriv W t ^ 2) ∧
      Integrable (fun t : ℝ ↦ W t ^ p) := by
    obtain ⟨h1, h2, h3⟩ := solitonProfile1D_integrable hp_gt2
    have hWd : ∀ t, deriv W t = deriv (solitonProfile1D p) (α * t) * α := fun t ↦ by
      have h1' : HasDerivAt (fun s ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
      rw [(hasDerivAt_solitonProfile1D hp_gt2 (α * t)).deriv]
      exact ((hasDerivAt_solitonProfile1D hp_gt2 (α * t)).comp t h1').deriv
    refine ⟨h1.comp_mul_left' hα_pos.ne', ?_, h3.comp_mul_left' hα_pos.ne'⟩
    have heq : (fun t : ℝ ↦ deriv W t ^ 2) =
        fun t : ℝ ↦ α ^ 2 * deriv (solitonProfile1D p) (α * t) ^ 2 := by
      funext t; rw [hWd t]; ring
    rw [heq]; exact (h2.comp_mul_left' hα_pos.ne').const_mul (α ^ 2)
  have hIN_eq : I_N = α⁻¹ * ∫ s : ℝ, solitonProfile1D p s ^ p := by
    dsimp only [I_N, W]
    simpa [abs_of_pos hα_pos] using
      Measure.integral_comp_mul_left (fun s : ℝ ↦ solitonProfile1D p s ^ p) α
  have hIE_eq : I_E = α * ∫ s : ℝ, (deriv (solitonProfile1D p) s ^ 2 +
      solitonProfile1D p s ^ 2) := by
    dsimp only [I_E, W]
    have hWd : ∀ t, deriv (fun s ↦ solitonProfile1D p (α * s)) t =
        deriv (solitonProfile1D p) (α * t) * α := fun t ↦ by
      have h1' : HasDerivAt (fun s ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
      rw [(hasDerivAt_solitonProfile1D hp_gt2 (α * t)).deriv]
      exact ((hasDerivAt_solitonProfile1D hp_gt2 (α * t)).comp t h1').deriv
    have heq : (fun t : ℝ ↦ deriv (fun s ↦ solitonProfile1D p (α * s)) t ^ 2 +
          α ^ 2 * solitonProfile1D p (α * t) ^ 2) =
        fun t : ℝ ↦ α ^ 2 * (deriv (solitonProfile1D p) (α * t) ^ 2 +
          solitonProfile1D p (α * t) ^ 2) := by
      funext t; rw [hWd t]; ring
    rw [heq, integral_const_mul, Measure.integral_comp_mul_left
      (fun s : ℝ ↦ deriv (solitonProfile1D p) s ^ 2 + solitonProfile1D p s ^ 2) α,
      abs_inv, abs_of_pos hα_pos, smul_eq_mul]
    field_simp [hα_pos.ne']
  have hIN_pos : 0 < I_N := by
    rw [hIN_eq]; exact mul_pos (inv_pos.mpr hα_pos) (solitonProfile1D_lp_pos hp_gt2)
  have hIE_virial : I_E = (p / 2) * α ^ 2 * I_N := by
    rw [hIE_eq, hIN_eq, solitonProfile1D_virial_identity hp_gt2]
    field_simp [hα_pos.ne']
  have hIE_pos : 0 < I_E := by rw [hIE_virial]; positivity
  obtain ⟨hφ_sq_int, hφd_sq_int, hWφ_int, hJE_pos, hWφ_pos, hSV⟩ :=
    poschl_teller_second_variation hn hp_gt2 hα_pos hinstab
  set J_E : ℝ := ∫ t : ℝ, (deriv φ t ^ 2 + (α ^ 2 + ((n : ℝ) - 1)) * φ t ^ 2)
  set J_N : ℝ := (p * (p - 1) / 2) * ∫ t : ℝ, W t ^ (p - 2) * φ t ^ 2
  have hJN_pos : 0 < J_N := mul_pos (by nlinarith) hWφ_pos
  set A : ℝ := J_E / ((n : ℝ) * I_E)
  set B : ℝ := J_N / ((n : ℝ) * I_N)
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hAB_lt : (p / 2) * A < B := by
    dsimp only [A, B]
    rw [hIE_virial]
    have hlhs : (p / 2) * (J_E / ((n : ℝ) * ((p / 2) * α ^ 2 * I_N))) =
        J_E / ((n : ℝ) * α ^ 2 * I_N) := by
      field_simp [hp_pos.ne', hα_pos.ne', hIN_pos.ne', show (n : ℝ) ≠ 0 by positivity]
    rw [hlhs, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hSV' : J_E < α ^ 2 * J_N := by dsimp only [J_E, J_N]; linarith
    have hc : 0 < (n : ℝ) * I_N := by positivity
    nlinarith
  obtain ⟨ε, hε0, hε1, hε_strict⟩ := exists_small_eps_strict hAB_lt
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun R x ↦
    ‖x‖ ^ (-α) * (smoothCutoff R (Real.log ‖x‖) * W (Real.log ‖x‖)) +
      ε * (‖x‖ ^ (-α) * (smoothCutoff R (Real.log ‖x‖) * φ (Real.log ‖x‖)) * (x i₀ / ‖x‖))
  have hu_prop : ∀ R : ℕ,
      (ContDiff ℝ 1 (u R) ∧ HasCompactSupport (u R) ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (u R)) ∧
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (u R) x‖ ^ 2 =
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).real univ *
          ((∫ t : ℝ, (deriv (fun s ↦ smoothCutoff R s * W s) t ^ 2 +
              α ^ 2 * (smoothCutoff R t * W t) ^ 2)) +
            (ε ^ 2 / (n : ℝ)) *
              ∫ t : ℝ, (deriv (fun s ↦ smoothCutoff R s * φ s) t ^ 2 +
                (α ^ 2 + ((n : ℝ) - 1)) * (smoothCutoff R t * φ t) ^ 2)) := fun R ↦
    ckn_perturbed_energy_eq hn ha ((R : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) R])
      ((smoothCutoff_contDiff R).mul hW_cd) ((smoothCutoff_contDiff R).mul hφ_cd)
      (fun t ht ↦ by simp [smoothCutoff_zero R t ht])
      (fun t ht ↦ by simp [smoothCutoff_zero R t ht])
  set ω : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).real univ
  have hω_pos : 0 < ω := toSphere_real_univ_pos hn_pos
  let L_N : ℕ → ℝ := fun R ↦
    ω * ((∫ t in Icc (-(R : ℝ)) (R : ℝ), W t ^ p) +
      (ε ^ 2 / (n : ℝ)) * (p * (p - 1) / 2) * (1 - ε) ^ (p - 2) *
        ∫ t in Icc (-(R : ℝ)) (R : ℝ), W t ^ (p - 2) * φ t ^ 2)
  have hu_lp_ge : ∀ R : ℕ, L_N R ≤
      ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u R x|) ^ p := fun R ↦
    ckn_perturbed_lp_ge hn ha hab hb1 hε0 hε1 R (smoothCutoff_contDiff R) hW_cd hφ_cd
      (smoothCutoff_bounds R) (smoothCutoff_one R) (smoothCutoff_zero R) hW_pos hφ_pos hφ_le_W
  have hE_f_lim := cutoff_energy_tendsto (sq_nonneg α) hW_cd hW_int.1 hW_int.2.1
  have hE_h_lim := cutoff_energy_tendsto (by linarith [sq_nonneg α] : 0 ≤ α ^ 2 + ((n : ℝ) - 1))
    hφ_cd hφ_sq_int hφd_sq_int
  have hS0_lim := setIntegral_Icc_tendsto
    (hW_cd.continuous.rpow_const fun t ↦ Or.inl (hW_pos t).ne')
    (fun t ↦ Real.rpow_nonneg (hW_pos t).le _) hW_int.2.2
  have hS2_lim := setIntegral_Icc_tendsto
    ((hW_cd.continuous.rpow_const fun t ↦ Or.inl (hW_pos t).ne').mul (hφ_cd.continuous.pow 2))
    (fun t ↦ mul_nonneg (Real.rpow_nonneg (hW_pos t).le _) (sq_nonneg _)) hWφ_int
  set C_rad : ℝ := ω ^ (1 - 2 / p) * (I_E / I_N ^ (2 / p))
  set E_lim : ℝ := ω * (I_E + (ε ^ 2 / (n : ℝ)) * J_E)
  set N_lim : ℝ := ω * (I_N + (ε ^ 2 / (n : ℝ)) * (1 - ε) ^ (p - 2) * J_N)
  have h1mε_pos : 0 < (1 - ε) ^ (p - 2) := Real.rpow_pos_of_pos (by linarith) _
  have hN_lim_pos : 0 < N_lim := by dsimp only [N_lim]; positivity
  have hstrict_lim : E_lim / N_lim ^ (2 / p) < C_rad := by
    have h1 : (I_E + (ε ^ 2 / (n : ℝ)) * J_E) / I_E = 1 + A * ε ^ 2 := by
      dsimp only [A]; field_simp [hIE_pos.ne', show (n : ℝ) ≠ 0 by positivity]
    have h2 : (I_N + (ε ^ 2 / (n : ℝ)) * (1 - ε) ^ (p - 2) * J_N) / I_N =
        1 + B * (1 - ε) ^ (p - 2) * ε ^ 2 := by
      dsimp only [B]; field_simp [hIN_pos.ne', show (n : ℝ) ≠ 0 by positivity]
    have hpow_lt : 1 + A * ε ^ 2 < (1 + B * (1 - ε) ^ (p - 2) * ε ^ 2) ^ (2 / p) := by
      have hpos1 : 0 < 1 + A * ε ^ 2 := by positivity
      have h := Real.rpow_lt_rpow (Real.rpow_nonneg hpos1.le _) hε_strict
        (by positivity : 0 < 2 / p)
      rwa [← Real.rpow_mul hpos1.le, show (p / 2) * (2 / p) = 1 by field_simp [hp_pos.ne'],
        Real.rpow_one] at h
    rw [← h1, ← h2, Real.div_rpow (by positivity) hIN_pos.le,
      div_lt_div_iff₀ hIE_pos (Real.rpow_pos_of_pos hIN_pos _)] at hpow_lt
    have hq_lt : (I_E + (ε ^ 2 / (n : ℝ)) * J_E) /
        (I_N + (ε ^ 2 / (n : ℝ)) * (1 - ε) ^ (p - 2) * J_N) ^ (2 / p) <
        I_E / I_N ^ (2 / p) := by
      rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos hIN_pos _)]
      linarith
    have hω_pull : E_lim / N_lim ^ (2 / p) =
        ω ^ (1 - 2 / p) * ((I_E + (ε ^ 2 / (n : ℝ)) * J_E) /
          (I_N + (ε ^ 2 / (n : ℝ)) * (1 - ε) ^ (p - 2) * J_N) ^ (2 / p)) := by
      dsimp only [E_lim, N_lim]
      rw [Real.mul_rpow hω_pos.le (by positivity), Real.rpow_sub hω_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hω_pos _).ne']
    rw [hω_pull]
    exact mul_lt_mul_of_pos_left hq_lt (Real.rpow_pos_of_pos hω_pos _)
  have hEu_lim : Tendsto (fun R : ℕ ↦
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (u R) x‖ ^ 2)
      atTop (𝓝 E_lim) := by
    have heq : (fun R : ℕ ↦
        ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (u R) x‖ ^ 2) =
        fun R : ℕ ↦ ω * ((∫ t : ℝ, (deriv (fun s ↦ smoothCutoff R s * W s) t ^ 2 +
            α ^ 2 * (smoothCutoff R t * W t) ^ 2)) +
          (ε ^ 2 / (n : ℝ)) *
            ∫ t : ℝ, (deriv (fun s ↦ smoothCutoff R s * φ s) t ^ 2 +
              (α ^ 2 + ((n : ℝ) - 1)) * (smoothCutoff R t * φ t) ^ 2)) :=
      funext fun R ↦ (hu_prop R).2
    rw [heq]
    exact (hE_f_lim.add (hE_h_lim.const_mul (ε ^ 2 / (n : ℝ)))).const_mul ω
  have hLN_lim : Tendsto L_N atTop (𝓝 N_lim) := by
    have h1 : Tendsto (fun R : ℕ ↦
        ω * ((∫ t in Icc (-(R : ℝ)) (R : ℝ), W t ^ p) +
          (ε ^ 2 / (n : ℝ)) * (p * (p - 1) / 2) * (1 - ε) ^ (p - 2) *
            ∫ t in Icc (-(R : ℝ)) (R : ℝ), W t ^ (p - 2) * φ t ^ 2))
        atTop (𝓝 (ω * (I_N + (ε ^ 2 / (n : ℝ)) * (p * (p - 1) / 2) * (1 - ε) ^ (p - 2) *
          ∫ t : ℝ, W t ^ (p - 2) * φ t ^ 2))) :=
      (hS0_lim.add (hS2_lim.const_mul _)).const_mul ω
    convert h1 using 2
    dsimp only [N_lim, J_N]; ring
  have hratio_lim : Tendsto (fun R : ℕ ↦
      (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (u R) x‖ ^ 2) /
        (L_N R) ^ (2 / p))
      atTop (𝓝 (E_lim / N_lim ^ (2 / p))) :=
    hEu_lim.div (hLN_lim.rpow_const (Or.inl hN_lim_pos.ne')) (Real.rpow_pos_of_pos hN_lim_pos _).ne'
  have hev_pos := hLN_lim.eventually (Ioi_mem_nhds hN_lim_pos)
  have hev_lt := hratio_lim.eventually (Iio_mem_nhds hstrict_lim)
  obtain ⟨R, hLN_pos, hR_lt⟩ := (hev_pos.and hev_lt).exists
  have hNu_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u R x|) ^ p :=
    lt_of_lt_of_le hLN_pos (hu_lp_ge R)
  refine ⟨u R, (hu_prop R).1.1, (hu_prop R).1.2.1, (hu_prop R).1.2.2, hNu_pos,
    fun v hrad hv hv_supp hv0 hv_pos ↦ ?_⟩
  have hu_lt_rad :
      (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (u R) x‖ ^ 2) /
        (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u R x|) ^ p) ^ (2 / p) < C_rad := by
    have hE_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (u R) x‖ ^ 2 :=
      integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (sq_nonneg _)
    have hden_le : (L_N R) ^ (2 / p) ≤
        (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u R x|) ^ p) ^ (2 / p) :=
      Real.rpow_le_rpow hLN_pos.le (hu_lp_ge R) (by positivity)
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_left hE_nn (Real.rpow_pos_of_pos hLN_pos _) hden_le) hR_lt
  have hrad_ge := ckn_radial_sharp_lower_bound hn ha hab hb1 hrad hv hv_supp hv0 hv_pos
  exact lt_of_lt_of_le hu_lt_rad hrad_ge

end PaperLib.Analysis.PDE

end
