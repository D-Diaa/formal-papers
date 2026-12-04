/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FisherKPP.RegularityHarnack

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace

/-!
# Parabolic Strong Maximum Principle and Half-Space Hopf Lemma

Under standard Lean axioms, parabolic strong maximum principles on `ℝ^N` and on open half-spaces
`{x | ⟪x - p, ν⟫_ℝ < 0}`, together with the half-space parabolic comparison principle and
Hopf boundary-point lemma proved via the method of images.

## Main declarations

* `TauCeti.PDE.exp_mul_heatCauchyPotential_le_of_supersol`: comparison from below for a
  whole-space parabolic supersolution `∂_t w ≥ Δ w - L w` against the damped Cauchy heat potential.
* `TauCeti.PDE.wholeSpace_strict_pos_of_nonneg_supersol`: whole-space parabolic strong maximum
  principle on `[t₀, t₁] × ℝ^N`.
* `TauCeti.PDE.le_of_halfSpace_subsol_le_supersol`: half-space parabolic comparison principle on
  `[t₀, t₁] × {x | ⟪x - p, ν⟫_ℝ ≤ 0}`.
* `TauCeti.PDE.halfSpace_strong_max_and_hopf`: half-space parabolic strong maximum principle and
  Hopf boundary-point lemma via the method of images.
* `TauCeti.PDE.heatKernel_pos_of_wholeSpace_strong_max` and
  `TauCeti.PDE.halfSpace_dipole_strong_max_and_hopf`: concrete non-vacuity witnesses on `ℝ²`.

## Source correspondence

* Whole-space and half-space parabolic strong maximum principle and parabolic Hopf boundary-point
  lemma under hyperplane reflection for semilinear parabolic PDEs on `ℝ^N`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff Convolution NNReal RealInnerProductSpace

/-! ### Whole-space parabolic strong maximum principle -/

section WholeSpaceStrongMax

/-- Express the Laplacian on `EuclideanSpace ℝ (Fin N)` as the trace against the identity matrix
in the standard basis. -/
private lemma laplacian_eq_sum_one_mul_fderiv_fderiv {N : ℕ}
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Δ u x = ∑ i : Fin N, ∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin N) ℝ)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply, iteratedFDeriv_two_apply]

/-- Continuous tent bump supported in `ball y₀ r` with peak value `c` at `y₀`. -/
private lemma continuous_tent_bump {E : Type*} [NormedAddCommGroup E]
    (y₀ : E) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    let g : E → ℝ := fun y ↦ c * max 0 (1 - ‖y - y₀‖ / r)
    Continuous g ∧ (∀ y, 0 ≤ g y) ∧ (∀ y, |g y| ≤ c) ∧ g y₀ = c ∧
      (∀ y, y ∉ ball y₀ r → g y = 0) := by
  intro g
  refine ⟨by fun_prop, fun y ↦ mul_nonneg hc.le (le_max_left _ _), fun y ↦ ?_, by simp [g],
    fun y hy ↦ ?_⟩
  · rw [abs_of_nonneg (mul_nonneg hc.le (le_max_left _ _))]
    exact mul_le_of_le_one_right hc.le
      (max_le zero_le_one (by linarith [div_nonneg (norm_nonneg (y - y₀)) hr.le]))
  · rw [mem_ball, dist_eq_norm, not_lt] at hy
    have hle : 1 - ‖y - y₀‖ / r ≤ 0 := by rwa [sub_nonpos, one_le_div hr]
    simp [g, max_eq_left hle]

/-- Time-shift continuity on `[0, t₁ - t₀] × S` induced by continuity on `[t₀, t₁] × S`. -/
private lemma continuousOn_timeShift {E : Type*} [TopologicalSpace E] {t₀ t₁ : ℝ}
    {S : Set E} {w : ℝ → E → ℝ} (hw : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ S)) :
    ContinuousOn (Function.uncurry fun σ x ↦ w (t₀ + σ) x) (Icc 0 (t₁ - t₀) ×ˢ S) :=
  hw.comp (f := fun q : ℝ × E ↦ (t₀ + q.1, q.2))
    ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
    fun q hq ↦ ⟨⟨by linarith [(hq.1.1 : 0 ≤ q.1)], by linarith [(hq.1.2 : q.1 ≤ t₁ - t₀)]⟩, hq.2⟩

/-- Time-shift derivative `HasDerivAt (fun r ↦ w (t₀ + r) x) (deriv (w · x) (t₀ + σ)) σ`. -/
private lemma hasDerivAt_timeShift {t₀ σ : ℝ} {w : ℝ → ℝ}
    (hw : DifferentiableAt ℝ w (t₀ + σ)) :
    HasDerivAt (fun r ↦ w (t₀ + r)) (deriv w (t₀ + σ)) σ := by
  have hlin : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 σ := by
    simpa using (hasDerivAt_const σ t₀).fun_add (hasDerivAt_id σ)
  exact (hw.hasDerivAt.comp σ hlin).congr_deriv (mul_one _)

/-- Exponential bound `exp (-L * σ) ≤ exp (|L| * T)` for `σ ∈ [0, T]`. -/
private lemma exp_neg_mul_le_exp_abs_mul {L σ T : ℝ} (hσ : σ ∈ Icc 0 T) :
    exp (-L * σ) ≤ exp (|L| * T) :=
  Real.exp_le_exp.mpr <| (neg_mul_eq_neg_mul L σ ▸ neg_le_abs (L * σ)).trans <| by
    rw [abs_mul, abs_of_nonneg hσ.1]
    exact mul_le_mul_of_nonneg_left hσ.2 (abs_nonneg L)

/-- Comparison from below for a whole-space supersolution `∂_t w ≥ Δ w - L w` against the
damped Cauchy heat potential `exp (-L (t - t₀)) * heatCauchyPotential g (t - t₀) x`. -/
theorem exp_mul_heatCauchyPotential_le_of_supersol {N : ℕ} {t₀ t₁ L M M_g : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ univ))
    (hw_bdd : ∀ t ∈ Icc t₀ t₁, ∀ x, |w t x| ≤ M)
    (hw_c2 : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (w t))
    (hw_dt : ∀ t ∈ Ioc t₀ t₁, ∀ x, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hpde : ∀ t ∈ Ioc t₀ t₁, ∀ x, Δ (w t) x - L * w t x ≤ deriv (fun s ↦ w s x) t)
    (hg_cont : Continuous g) (hg_bdd : ∀ x, |g x| ≤ M_g)
    (hinit : ∀ x, g x ≤ w t₀ x) :
    ∀ t ∈ Icc t₀ t₁, ∀ x,
      exp (-L * (t - t₀)) * heatCauchyPotential g (t - t₀) x ≤ w t x := by
  intro t ht x
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [hinit x]
  let E := EuclideanSpace ℝ (Fin N)
  let T : ℝ := t₁ - t₀
  let z : ℝ → E → ℝ := fun σ y ↦ exp (-L * σ) * heatCauchyPotential g σ y
  let v : ℝ → E → ℝ := fun σ y ↦ w (t₀ + σ) y
  have hg_norm : ∀ y, ‖g y‖ ≤ M_g := fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd y
  have hz_cont : ContinuousOn (Function.uncurry z) (Icc 0 T ×ˢ univ) :=
    ((continuous_const.mul continuous_fst).rexp.mul
      (continuous_heatCauchyPotential hg_cont hg_norm)).continuousOn
  have hMg0 : 0 ≤ M_g := (abs_nonneg _).trans (hg_bdd 0)
  have hbdd : BddAbove (Function.uncurry (z - v) '' Icc 0 T ×ˢ univ) := by
    refine ⟨exp (|L| * T) * M_g + M, ?_⟩
    rintro _ ⟨⟨σ, y⟩, ⟨hσ, -⟩, rfl⟩
    have hpot : heatCauchyPotential g σ y ≤ M_g :=
      (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using norm_heatCauchyPotential_le hg_norm σ y)
    have hv_le : -w (t₀ + σ) y ≤ M :=
      (neg_le_abs _).trans (hw_bdd (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y)
    have hmul : exp (-L * σ) * heatCauchyPotential g σ y ≤ exp (|L| * T) * M_g := by
      rcases le_total 0 (heatCauchyPotential g σ y) with hp | hp
      · exact mul_le_mul (exp_neg_mul_le_exp_abs_mul hσ) hpot hp (Real.exp_pos _).le
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hp).trans
          (mul_nonneg (Real.exp_pos _).le hMg0)
    simp only [Function.uncurry_apply_pair, Pi.sub_apply]
    linarith
  have hpot_c2 : ∀ σ ∈ Ioo 0 T, ContDiff ℝ 2 (heatCauchyPotential g σ) := fun σ hσ ↦ by
    rw [heatCauchyPotential_eq_convolution_fun g hσ.1]
    exact (contDiff_heatKernel_convolution hσ.1 (ae_of_all _ hg_norm)).of_le (by norm_num)
  have hz_c2 : ∀ σ ∈ Ioo 0 T, ContDiff ℝ 2 (z σ) := fun σ hσ ↦ by
    rw [show z σ = exp (-L * σ) • heatCauchyPotential g σ from rfl]
    exact contDiff_const.smul (hpot_c2 σ hσ)
  have hz_dt : ∀ σ ∈ Ioo 0 T, ∀ y,
      HasDerivAt (fun r ↦ z r y) (Δ (z σ) y + (-L) * z σ y) σ := fun σ hσ y ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ exp (-L * r)) (-L * exp (-L * σ)) σ := by
      simpa [mul_comm] using ((hasDerivAt_id σ).const_mul (-L)).exp
    have hpot := hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hg_norm) hσ.1 y
    have hΔ : Δ (z σ) y = exp (-L * σ) * Δ (heatCauchyPotential g σ) y := by
      rw [show z σ = exp (-L * σ) • heatCauchyPotential g σ from rfl]
      exact laplacian_smul (exp (-L * σ)) (hpot_c2 σ hσ).contDiffAt
    exact (hexp.mul hpot).congr_deriv (by rw [hΔ]; dsimp only [z]; ring)
  have hv_dt : ∀ σ ∈ Ioo 0 T, ∀ y,
      HasDerivAt (fun r ↦ v r y) (deriv (fun r ↦ w r y) (t₀ + σ)) σ := fun σ hσ y ↦
    hasDerivAt_timeShift (hw_dt (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y)
  have hcomp := le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial
    (ι := Fin N) (T := T) (a := fun _ _ ↦ 1) (b := fun _ _ ↦ 0) (c := fun _ _ ↦ -L)
    (u := z) (v := v) (Lam := N) (β := 0) (γ := -L)
    (fun _ _ _ ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec]
      simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i))
    (fun _ _ y ↦ by
      simp only [Matrix.trace_one, Fintype.card_fin]
      exact le_mul_of_one_le_right (Nat.cast_nonneg N) (by linarith [sq_nonneg ‖y‖]))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl)
    hz_cont (continuousOn_timeShift hw_cont) hbdd
    (fun σ hσ y ↦ (hz_c2 σ hσ).contDiffAt)
    (fun σ hσ y ↦ (hw_c2 (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).contDiffAt)
    (fun σ hσ y ↦ (hz_dt σ hσ y).differentiableAt)
    (fun σ hσ y ↦ (hv_dt σ hσ y).differentiableAt)
    (fun σ hσ y ↦ by
      rw [(hz_dt σ hσ y).deriv, (hv_dt σ hσ y).deriv,
        ← laplacian_eq_sum_one_mul_fderiv_fderiv (z σ) y,
        ← laplacian_eq_sum_one_mul_fderiv_fderiv (v σ) y]
      simp only [map_zero, add_zero]
      have hp := hpde (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y
      dsimp only [v]; linarith)
    (fun y ↦ by simpa [z, v] using hinit y)
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩ x
  simpa [z, v, add_sub_cancel] using hcomp

/-- **Whole-space parabolic strong maximum principle.** Let `w : ℝ → E → ℝ` be continuous,
bounded, and nonnegative on `[t₀, t₁] × E`, `C²` in space and differentiable in time on
`(t₀, t₁] × E`, and satisfy `∂ₜw ≥ Δw - L w` there. If `0 < w t₀ x₀` at some point `x₀`,
then `0 < w t x` for all `t ∈ (t₀, t₁]` and `x : E`. -/
theorem wholeSpace_strict_pos_of_nonneg_supersol {N : ℕ} {t₀ t₁ L M : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ univ))
    (hw_bdd : ∀ t ∈ Icc t₀ t₁, ∀ x, |w t x| ≤ M)
    (hw_nonneg : ∀ t ∈ Icc t₀ t₁, ∀ x, 0 ≤ w t x)
    (hw_c2 : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (w t))
    (hw_dt : ∀ t ∈ Ioc t₀ t₁, ∀ x, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hpde : ∀ t ∈ Ioc t₀ t₁, ∀ x, Δ (w t) x - L * w t x ≤ deriv (fun s ↦ w s x) t)
    (hx₀ : ∃ x₀, 0 < w t₀ x₀) :
    ∀ t ∈ Ioc t₀ t₁, ∀ x, 0 < w t x := by
  intro t ht x
  obtain ⟨x₀, hx₀_pos⟩ := hx₀
  have ht₀_mem : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht.1.le.trans ht.2⟩
  have hw0_cont : Continuous (w t₀) :=
    hw_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨ht₀_mem, mem_univ y⟩
  set c : ℝ := w t₀ x₀ / 2
  have hc : 0 < c := half_pos hx₀_pos
  obtain ⟨r, hr, hr_ball⟩ := Metric.continuousAt_iff.mp hw0_cont.continuousAt c hc
  obtain ⟨hg_cont, hg_nonneg, hg_bdd, hg_y₀, hg_supp⟩ := continuous_tent_bump x₀ hr hc
  set g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ c * max 0 (1 - ‖y - x₀‖ / r)
  have hg_le : ∀ y, g y ≤ w t₀ y := fun y ↦ by
    by_cases hy : y ∈ ball x₀ r
    · have hdist : |w t₀ y - w t₀ x₀| < c := by simpa [Real.dist_eq] using hr_ball hy
      have hlow : c ≤ w t₀ y := by dsimp only [c] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
      exact (le_abs_self _).trans ((hg_bdd y).trans hlow)
    · rw [hg_supp y hy]
      exact hw_nonneg t₀ ht₀_mem y
  have hle := exp_mul_heatCauchyPotential_le_of_supersol hw_cont hw_bdd hw_c2 hw_dt hpde
    hg_cont hg_bdd hg_le t (Ioc_subset_Icc_self ht) x
  have hs : 0 < t - t₀ := sub_pos.mpr ht.1
  have hpot_pos : 0 < heatCauchyPotential g (t - t₀) x := by
    rw [heatCauchyPotential_eq_convolution g hs x, convolution_def]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := x - x₀) ?_ ?_ ?_ ?_
    · exact ((contDiff_heatKernel (k := 0) (t - t₀)).continuous).mul
        (hg_cont.comp (continuous_const.sub continuous_id))
    · exact ((integrable_heatKernel hs).mul_const c).mono'
        ((((contDiff_heatKernel (k := 0) (t - t₀)).continuous).mul
          (hg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_pos (heatKernel_pos hs z)]
          exact mul_le_mul_of_nonneg_left (hg_bdd _) (heatKernel_pos hs z).le)
    · exact fun z ↦ mul_nonneg (heatKernel_pos hs z).le (hg_nonneg _)
    · simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel, hg_y₀]
      exact mul_ne_zero (heatKernel_pos hs _).ne' hc.ne'
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpot_pos) hle

end WholeSpaceStrongMax

/-! ### Half-space parabolic comparison principle -/

section HalfSpaceComparison

/-- Characterization of the interior of a closed half-space `{y | ⟪y - p, ν⟫_ℝ ≤ 0}` when
`‖ν‖ = 1`. -/
private lemma mem_interior_halfSpace_le {N : ℕ}
    {p ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ interior {y | ⟪y - p, ν⟫_ℝ ≤ 0} ↔ ⟪x - p, ν⟫_ℝ < 0 := by
  constructor
  · intro hx
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    by_contra hnot
    push Not at hnot
    have hy_ball : x + (δ / 2) • ν ∈ ball x δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hδ).le, hν, mul_one]
      exact half_lt_self hδ
    have hy_le : ⟪(x + (δ / 2) • ν) - p, ν⟫_ℝ ≤ 0 := hball hy_ball
    have hnn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    rw [show (x + (δ / 2) • ν) - p = (x - p) + (δ / 2) • ν by abel,
      inner_add_left, real_inner_smul_left, hnn, mul_one] at hy_le
    linarith
  · intro hx
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin N) | ⟪y - p, ν⟫_ℝ < 0} :=
      isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
    have hsub : {y : EuclideanSpace ℝ (Fin N) | ⟪y - p, ν⟫_ℝ < 0} ⊆
        {y : EuclideanSpace ℝ (Fin N) | ⟪y - p, ν⟫_ℝ ≤ 0} :=
      fun y (hy : ⟪y - p, ν⟫_ℝ < 0) ↦ (le_of_lt hy : ⟪y - p, ν⟫_ℝ ≤ 0)
    exact interior_maximal hsub hopen hx

/-- Barrier contradiction step on `[0, T] × {y | ⟪y - p, ν⟫_ℝ ≤ 0}` when `c ≤ 0`. -/
private lemma halfSpace_barrier_contradiction {N : ℕ} {T : ℝ}
    {p ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    {c d : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hc : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 → c s y ≤ 0)
    (hd_cd : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 → ContDiffAt ℝ 2 (d s) y)
    (hd_dt : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 →
      DifferentiableAt ℝ (fun r ↦ d r y) s)
    (hsub : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 →
      deriv (fun r ↦ d r y) s ≤ Δ (d s) y + c s y * d s y)
    (hbdry : ∀ s ∈ Icc 0 T, ∀ y, ⟪y - p, ν⟫_ℝ = 0 → d s y ≤ 0)
    {ε : ℝ} (hε : 0 < ε) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 T)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀H : ⟪x₀ - p, ν⟫_ℝ ≤ 0)
    (hd₀ : 0 < d s₀ x₀) :
    ¬∀ s ∈ Icc 0 s₀, ∀ y, ⟪y - p, ν⟫_ℝ ≤ 0 →
      d s y - ε * (exp ((2 * (N : ℝ) + 1) * s) * (1 + ‖y‖ ^ 2)) ≤
        d s₀ x₀ - ε * (exp ((2 * (N : ℝ) + 1) * s₀) * (1 + ‖x₀‖ ^ 2)) := by
  intro hglob
  have hx₀_lt : ⟪x₀ - p, ν⟫_ℝ < 0 :=
    lt_of_le_of_ne hx₀H fun heq ↦ by linarith [hbdry s₀ ⟨hs₀.1.le, hs₀.2.le⟩ x₀ heq]
  have hx₀_int : x₀ ∈ interior {y | ⟪y - p, ν⟫_ℝ ≤ 0} :=
    (mem_interior_halfSpace_le hν x₀).mpr hx₀_lt
  set K : ℝ := 2 * (N : ℝ) + 1
  set e : ℝ := exp (K * s₀)
  have he : 0 < e := Real.exp_pos _
  set q : ℝ := ‖x₀‖
  set f : EuclideanSpace ℝ (Fin N) → ℝ := d s₀ + (-(ε * e)) • fun y ↦ ‖y‖ ^ 2
  have hf : ∀ y, f y = d s₀ y - ε * (e * (1 + ‖y‖ ^ 2)) + ε * e := fun y ↦ by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hfmax : IsLocalMax f x₀ :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx₀_int) fun y hy ↦ by
      rw [hf, hf]; linarith [hglob s₀ ⟨hs₀.1.le, le_rfl⟩ y hy]
  have hnormcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) x₀ :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hsmulcd :
      ContDiffAt ℝ 2 ((-(ε * e)) • fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) x₀ :=
    hnormcd.const_smul (-(ε * e))
  have hLf : Δ f x₀ ≤ 0 :=
    laplacian_nonpos_of_isLocalMax ((hd_cd s₀ hs₀ x₀ hx₀_lt).add hsmulcd) hfmax
  have hΔf : Δ f x₀ = Δ (d s₀) x₀ - ε * e * (2 * (N : ℝ)) := by
    rw [show f = d s₀ + (-(ε * e)) • fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2 from rfl,
      (hd_cd s₀ hs₀ x₀ hx₀_lt).laplacian_add hsmulcd,
      laplacian_smul _ hnormcd, laplacian_norm_sq]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]; ring
  have hg : HasDerivAt (fun s ↦ d s x₀ - ε * (exp (K * s) * (1 + q ^ 2)))
      (deriv (fun s ↦ d s x₀) s₀ - ε * (K * e * (1 + q ^ 2))) s₀ := by
    have hexp : HasDerivAt (fun s ↦ exp (K * s)) (K * e) s₀ := by
      simpa [e, mul_comm] using ((hasDerivAt_id s₀).const_mul K).exp
    exact (hd_dt s₀ hs₀ x₀ hx₀_lt).hasDerivAt.sub
      ((hexp.mul_const (1 + q ^ 2)).const_mul ε)
  have hleft :
      IsLocalMaxOn (fun s ↦ d s x₀ - ε * (exp (K * s) * (1 + q ^ 2))) (Iic s₀) s₀ :=
    Filter.mem_of_superset (Icc_mem_nhdsLE hs₀.1) fun s hs ↦ hglob s hs x₀ hx₀H
  have htime := hleft.hasDerivWithinAt_Iic_nonneg hg.hasDerivWithinAt
  have hcd0 : c s₀ x₀ * d s₀ x₀ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hc s₀ hs₀ x₀ hx₀_lt) hd₀.le
  have hsub0 := hsub s₀ hs₀ x₀ hx₀_lt
  have hεe : 0 < ε * e := mul_pos hε he
  have hq0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_left hq0 (by positivity : 0 ≤ ε * e * (2 * (N : ℝ)))]

/-- Maximum principle on `[0, T] × {y | ⟪y - p, ν⟫_ℝ ≤ 0}` when `c ≤ 0`. -/
private lemma halfSpace_nonpos_of_subsol {N : ℕ} {T M : ℝ}
    {p ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    {c d : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hc : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 → c s y ≤ 0)
    (hd_cont : ContinuousOn (Function.uncurry d) (Icc 0 T ×ˢ {y | ⟪y - p, ν⟫_ℝ ≤ 0}))
    (hd_bdd : ∀ s ∈ Icc 0 T, ∀ y, ⟪y - p, ν⟫_ℝ ≤ 0 → d s y ≤ M)
    (hd_cd : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 → ContDiffAt ℝ 2 (d s) y)
    (hd_dt : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 →
      DifferentiableAt ℝ (fun r ↦ d r y) s)
    (hsub : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 →
      deriv (fun r ↦ d r y) s ≤ Δ (d s) y + c s y * d s y)
    (hinit : ∀ y, ⟪y - p, ν⟫_ℝ ≤ 0 → d 0 y ≤ 0)
    (hbdry : ∀ s ∈ Icc 0 T, ∀ y, ⟪y - p, ν⟫_ℝ = 0 → d s y ≤ 0) :
    ∀ s ∈ Icc 0 T, ∀ y, ⟪y - p, ν⟫_ℝ ≤ 0 → d s y ≤ 0 := by
  let H : Set (EuclideanSpace ℝ (Fin N)) := {y | ⟪y - p, ν⟫_ℝ ≤ 0}
  have hH_closed : IsClosed H :=
    isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
  set K : ℝ := 2 * (N : ℝ) + 1
  have hK : 0 < K := by positivity
  have hlt_top : ∀ s₁ ∈ Ico 0 T, ∀ x₁ ∈ H, d s₁ x₁ ≤ 0 := by
    intro s₁ hs₁ x₁ hx₁H
    refine le_of_forall_pos_mul_le (C := exp (K * s₁) * (1 + ‖x₁‖ ^ 2)) fun ε hε ↦ ?_
    rw [zero_add]
    by_contra hlt
    push Not at hlt
    let w : ℝ × EuclideanSpace ℝ (Fin N) → ℝ :=
      fun q ↦ d q.1 q.2 - ε * (exp (K * q.1) * (1 + ‖q.2‖ ^ 2))
    have hw₁ : 0 < w (s₁, x₁) := by dsimp [w]; linarith
    set R : ℝ := |M| / ε + 1
    have hout : ∀ s ∈ Icc 0 s₁, ∀ y ∈ H, R < ‖y‖ → w (s, y) < 0 :=
      fun s hs y hyH hy ↦ by
        have h1 : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
        have h2 : |M| / ε < 1 + ‖y‖ ^ 2 := by dsimp [R] at hy; linarith
        have h4 : |M| < ε * (1 + ‖y‖ ^ 2) := by
          simpa [mul_comm] using (div_lt_iff₀ hε).mp h2
        have h5 : ε * (1 + ‖y‖ ^ 2) ≤ ε * (exp (K * s) * (1 + ‖y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (mul_nonneg hK.le hs.1)))
            hε.le
        have hd_le : d s y ≤ M := hd_bdd s ⟨hs.1, hs.2.trans hs₁.2.le⟩ y hyH
        dsimp [w]; linarith [le_abs_self M]
    have hx₁R : x₁ ∈ closedBall 0 R := by
      rw [mem_closedBall_zero_iff]
      by_contra hnot
      exact (hout s₁ ⟨hs₁.1, le_rfl⟩ x₁ hx₁H (not_le.mp hnot)).not_gt hw₁
    have hcomp :
        IsCompact (Icc 0 s₁ ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R ∩ H)) :=
      isCompact_Icc.prod ((isCompact_closedBall 0 R).inter_right hH_closed)
    have hw_cont :
        ContinuousOn w (Icc 0 s₁ ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R ∩ H)) :=
      ((hd_cont.mono (prod_mono (Icc_subset_Icc_right hs₁.2.le) inter_subset_right))).sub
        ((by fun_prop : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
          ε * (exp (K * q.1) * (1 + ‖q.2‖ ^ 2))).continuousOn.mono
            (prod_mono le_rfl (subset_univ _)))
    obtain ⟨⟨s₀, x₀⟩, ⟨hs₀, _, hx₀H⟩, hmax⟩ :=
      hcomp.exists_isMaxOn ⟨(s₁, x₁), ⟨hs₁.1, le_rfl⟩, hx₁R, hx₁H⟩ hw_cont
    have hw₀ : 0 < w (s₀, x₀) :=
      hw₁.trans_le (hmax ⟨⟨hs₁.1, le_rfl⟩, hx₁R, hx₁H⟩)
    have hglob : ∀ s ∈ Icc 0 s₁, ∀ y ∈ H, w (s, y) ≤ w (s₀, x₀) :=
      fun s hs y hyH ↦ by
        by_cases hyR : ‖y‖ ≤ R
        · exact hmax ⟨hs, mem_closedBall_zero_iff.mpr hyR, hyH⟩
        · exact ((hout s hs y hyH (not_le.mp hyR)).trans hw₀).le
    rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
    · have h0 := hinit x₀ hx₀H
      have hbar : 0 < ε * (exp (K * 0) * (1 + ‖x₀‖ ^ 2)) := by positivity
      dsimp [w] at hw₀; linarith
    · have hd₀ : 0 < d s₀ x₀ := by
        have hbar : 0 < ε * (exp (K * s₀) * (1 + ‖x₀‖ ^ 2)) := by positivity
        dsimp [w] at hw₀; linarith
      exact halfSpace_barrier_contradiction hν hc hd_cd hd_dt hsub hbdry hε
        ⟨hs₀_pos, hs₀.2.trans_lt hs₁.2⟩ hx₀H hd₀ fun s hs y hyH ↦
        hglob s ⟨hs.1, hs.2.trans hs₀.2⟩ y hyH
  exact fun s hs y hyH ↦
    le_of_continuousOn_of_forall_mem_Ico_le hd_cont hyH (hinit y hyH)
      (fun r hr ↦ hlt_top r hr y hyH) hs

/-- **Half-space parabolic comparison principle.** Let `H = {x | ⟪x - p, ν⟫_ℝ ≤ 0}` with
`‖ν‖ = 1`. Suppose `u, v : ℝ → E → ℝ` are continuous and bounded on `[t₀, t₁] × H`,
`C²` in space and differentiable in time on `(t₀, t₁) × {x | ⟪x - p, ν⟫_ℝ < 0}`, and
satisfy `∂ₜu - Δu - c u ≤ ∂ₜv - Δv - c v` there with `c ≤ C₀`. If `u t₀ ≤ v t₀` on `H` and
`u t ≤ v t` on `{x | ⟪x - p, ν⟫_ℝ = 0}` for all `t ∈ [t₀, t₁]`, then `u ≤ v` on
`[t₀, t₁] × H`. -/
theorem le_of_halfSpace_subsol_le_supersol {N : ℕ} {t₀ t₁ C₀ M_u M_v : ℝ}
    {p ν : EuclideanSpace ℝ (Fin N)} {c u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hν : ‖ν‖ = 1)
    (hc : ∀ t ∈ Ioo t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ < 0 → c t x ≤ C₀)
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Icc t₀ t₁ ×ˢ {x | ⟪x - p, ν⟫_ℝ ≤ 0}))
    (hv_cont : ContinuousOn (Function.uncurry v)
      (Icc t₀ t₁ ×ˢ {x | ⟪x - p, ν⟫_ℝ ≤ 0}))
    (hu_bdd : ∀ t ∈ Icc t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ ≤ 0 → |u t x| ≤ M_u)
    (hv_bdd : ∀ t ∈ Icc t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ ≤ 0 → |v t x| ≤ M_v)
    (hu_c2 : ∀ t ∈ Ioo t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ < 0 → ContDiffAt ℝ 2 (u t) x)
    (hv_c2 : ∀ t ∈ Ioo t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ < 0 → ContDiffAt ℝ 2 (v t) x)
    (hu_dt : ∀ t ∈ Ioo t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ < 0 →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hv_dt : ∀ t ∈ Ioo t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ < 0 →
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hpde : ∀ t ∈ Ioo t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ < 0 →
      deriv (fun s ↦ u s x) t - Δ (u t) x - c t x * u t x ≤
        deriv (fun s ↦ v s x) t - Δ (v t) x - c t x * v t x)
    (hinit : ∀ x, ⟪x - p, ν⟫_ℝ ≤ 0 → u t₀ x ≤ v t₀ x)
    (hbdry : ∀ t ∈ Icc t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ = 0 → u t x ≤ v t x) :
    ∀ t ∈ Icc t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ ≤ 0 → u t x ≤ v t x := by
  intro t ht x hxH
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact hinit x hxH
  let T : ℝ := t₁ - t₀
  let γ : ℝ := max C₀ 0
  have hγ : 0 ≤ γ := le_max_right _ _
  let d : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun s y ↦ exp (-γ * s) * (u (t₀ + s) y - v (t₀ + s) y)
  have hd_cont :
      ContinuousOn (Function.uncurry d) (Icc 0 T ×ˢ {y | ⟪y - p, ν⟫_ℝ ≤ 0}) :=
    (continuous_const.mul continuous_fst).rexp.continuousOn.mul
      ((continuousOn_timeShift hu_cont).sub (continuousOn_timeShift hv_cont))
  have hd_bdd : ∀ s ∈ Icc 0 T, ∀ y, ⟪y - p, ν⟫_ℝ ≤ 0 → d s y ≤ |M_u| + |M_v| :=
    fun s hs y hyH ↦ by
      have hexp : exp (-γ * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hγ hs.1))
      have hts : t₀ + s ∈ Icc t₀ t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 := (le_abs_self _).trans ((hu_bdd (t₀ + s) hts y hyH).trans (le_abs_self M_u))
      have h2 := (neg_le_abs _).trans ((hv_bdd (t₀ + s) hts y hyH).trans (le_abs_self M_v))
      dsimp only [d]
      nlinarith [Real.exp_pos (-γ * s), abs_nonneg M_u, abs_nonneg M_v]
  have hd_cd : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 → ContDiffAt ℝ 2 (d s) y :=
    fun s hs y hy ↦ contDiffAt_const.mul
      ((hu_c2 (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y hy).sub
        (hv_c2 (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y hy))
  have hd_dt : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 →
      DifferentiableAt ℝ (fun r ↦ d r y) s := fun s hs y hy ↦ by
    have hts : t₀ + s ∈ Ioo t₀ t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ((hasDerivAt_id s).const_mul (-γ)).exp.differentiableAt.mul
      ((hasDerivAt_timeShift (hu_dt (t₀ + s) hts y hy)).differentiableAt.sub
        (hasDerivAt_timeShift (hv_dt (t₀ + s) hts y hy)).differentiableAt)
  have hsub : ∀ s ∈ Ioo 0 T, ∀ y, ⟪y - p, ν⟫_ℝ < 0 →
      deriv (fun r ↦ d r y) s ≤ Δ (d s) y + (c (t₀ + s) y - γ) * d s y :=
    fun s hs y hy ↦ by
      have hts : t₀ + s ∈ Ioo t₀ t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hexp : HasDerivAt (fun r : ℝ ↦ exp (-γ * r)) (-γ * exp (-γ * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-γ)).exp
      have hu' := hasDerivAt_timeShift (hu_dt (t₀ + s) hts y hy)
      have hv' := hasDerivAt_timeShift (hv_dt (t₀ + s) hts y hy)
      have hdt_eq : deriv (fun r ↦ d r y) s =
          -γ * d s y + exp (-γ * s) *
            (deriv (fun r ↦ u r y) (t₀ + s) - deriv (fun r ↦ v r y) (t₀ + s)) := by
        rw [(hexp.fun_mul (hu'.fun_sub hv')).deriv]; dsimp only [d]; ring
      have hΔ_eq : Δ (d s) y = exp (-γ * s) * (Δ (u (t₀ + s)) y - Δ (v (t₀ + s)) y) := by
        have hcd_sub : ContDiffAt ℝ 2 (u (t₀ + s) - v (t₀ + s)) y :=
          (hu_c2 (t₀ + s) hts y hy).sub (hv_c2 (t₀ + s) hts y hy)
        rw [show d s = exp (-γ * s) • (u (t₀ + s) - v (t₀ + s)) from rfl,
          laplacian_smul _ hcd_sub,
          (hu_c2 (t₀ + s) hts y hy).laplacian_sub (hv_c2 (t₀ + s) hts y hy), smul_eq_mul]
      rw [hdt_eq, hΔ_eq]
      have hp := hpde (t₀ + s) hts y hy
      have hmul := mul_le_mul_of_nonneg_left (by linarith :
        deriv (fun r ↦ u r y) (t₀ + s) - deriv (fun r ↦ v r y) (t₀ + s) ≤
          Δ (u (t₀ + s)) y - Δ (v (t₀ + s)) y +
            c (t₀ + s) y * (u (t₀ + s) y - v (t₀ + s) y))
        (Real.exp_pos (-γ * s)).le
      dsimp only [d] at hmul ⊢; linarith
  have hnonpos := halfSpace_nonpos_of_subsol hν
    (fun s hs y hy ↦ sub_nonpos.mpr
      ((hc (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y hy).trans (le_max_left _ _)))
    hd_cont hd_bdd hd_cd hd_dt hsub
    (fun y hyH ↦ by simpa [d] using sub_nonpos.mpr (hinit y hyH))
    (fun s hs y hy0 ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hbdry _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ y hy0)))
    (t - t₀) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩ x hxH
  dsimp only [d] at hnonpos
  rw [add_sub_cancel] at hnonpos
  have hdiff : u t x - v t x ≤ 0 := by
    by_contra hpos; push Not at hpos
    exact (mul_pos (Real.exp_pos _) hpos).not_ge hnonpos
  linarith

end HalfSpaceComparison

/-! ### Half-space parabolic strong maximum principle and Hopf lemma -/

section HalfSpaceStrongMaxAndHopf

/-- Linear orthogonal reflection across the hyperplane orthogonal to unit vector `ν`. -/
private def linearReflection {N : ℕ} (ν : EuclideanSpace ℝ (Fin N)) (hν : ‖ν‖ = 1) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun y := y - (2 * ⟪y, ν⟫_ℝ) • ν
  map_add' x y := by rw [inner_add_left, mul_add, add_smul]; abel
  map_smul' c x := by
    rw [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]; congr 2; ring
  invFun y := y - (2 * ⟪y, ν⟫_ℝ) • ν
  left_inv y := by
    have hnn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    dsimp only
    rw [inner_sub_left, real_inner_smul_left, hnn, mul_one]; module
  right_inv y := by
    have hnn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    dsimp only
    rw [inner_sub_left, real_inner_smul_left, hnn, mul_one]; module
  norm_map' y := by
    have hnn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    change ‖y - (2 * ⟪y, ν⟫_ℝ) • ν‖ = ‖y‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hnn, real_inner_comm ν y]
    ring

/-- Affine orthogonal reflection across the hyperplane `{x | ⟪x - p, ν⟫_ℝ = 0}`. -/
private def halfSpaceReflection {N : ℕ} (p ν : EuclideanSpace ℝ (Fin N)) (hν : ‖ν‖ = 1) :
    EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin N) :=
  (AffineIsometryEquiv.vaddConst ℝ (-p)).trans
    ((linearReflection ν hν).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ p))

private lemma halfSpaceReflection_apply {N : ℕ} (p ν : EuclideanSpace ℝ (Fin N)) (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin N)) :
    halfSpaceReflection p ν hν x = x - (2 * ⟪x - p, ν⟫_ℝ) • ν := by
  dsimp only [halfSpaceReflection]
  rw [AffineIsometryEquiv.coe_trans, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    Function.comp_apply, AffineIsometryEquiv.coe_vaddConst, AffineIsometryEquiv.coe_vaddConst,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  dsimp only
  rw [vadd_eq_add, vadd_eq_add]
  change ((x + -p) - (2 * ⟪x + -p, ν⟫_ℝ) • ν) + p = x - (2 * ⟪x - p, ν⟫_ℝ) • ν
  rw [show x + -p = x - p by abel]
  abel

private lemma halfSpaceReflection_involutive {N : ℕ} (p ν : EuclideanSpace ℝ (Fin N))
    (hν : ‖ν‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    halfSpaceReflection p ν hν (halfSpaceReflection p ν hν x) = x := by
  have hnn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  rw [halfSpaceReflection_apply, halfSpaceReflection_apply,
    show x - (2 * ⟪x - p, ν⟫_ℝ) • ν - p = (x - p) - (2 * ⟪x - p, ν⟫_ℝ) • ν by abel]
  have hinner : ⟪(x - p) - (2 * ⟪x - p, ν⟫_ℝ) • ν, ν⟫_ℝ = -⟪x - p, ν⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, hnn]
    ring
  rw [hinner]
  module

private lemma contDiff_halfSpaceReflection {N : ℕ} (p ν : EuclideanSpace ℝ (Fin N))
    (hν : ‖ν‖ = 1) : ContDiff ℝ ∞ (halfSpaceReflection p ν hν) := by
  have hR : (halfSpaceReflection p ν hν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
      fun y ↦ (linearReflection ν hν).toContinuousLinearMap y +
        (p - (linearReflection ν hν).toContinuousLinearMap p) := funext fun y ↦ by
    rw [halfSpaceReflection_apply]
    change y - (2 * ⟪y - p, ν⟫_ℝ) • ν =
      (y - (2 * ⟪y, ν⟫_ℝ) • ν) + (p - (p - (2 * ⟪p, ν⟫_ℝ) • ν))
    rw [inner_sub_left, mul_sub, sub_smul]
    abel
  rw [hR]
  exact (linearReflection ν hν).toContinuousLinearMap.contDiff.add contDiff_const

private lemma inner_halfSpaceReflection_sub {N : ℕ} (p ν : EuclideanSpace ℝ (Fin N))
    (hν : ‖ν‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪halfSpaceReflection p ν hν x - p, ν⟫_ℝ = -⟪x - p, ν⟫_ℝ := by
  have hnn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  rw [halfSpaceReflection_apply, show x - (2 * ⟪x - p, ν⟫_ℝ) • ν - p =
    (x - p) - (2 * ⟪x - p, ν⟫_ℝ) • ν by abel, inner_sub_left, real_inner_smul_left, hnn]
  ring

private lemma halfSpaceReflection_eq_self {N : ℕ} {p ν x : EuclideanSpace ℝ (Fin N)}
    (hν : ‖ν‖ = 1) (hx : ⟪x - p, ν⟫_ℝ = 0) :
    halfSpaceReflection p ν hν x = x := by
  simp [halfSpaceReflection_apply, hx]

private lemma fderiv_halfSpaceReflection_apply {N : ℕ} (p ν x : EuclideanSpace ℝ (Fin N))
    (hν : ‖ν‖ = 1) :
    fderiv ℝ (halfSpaceReflection p ν hν) x ν = -ν := by
  let L₀ := (linearReflection ν hν).toContinuousLinearMap
  have hR : (halfSpaceReflection p ν hν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
      fun y ↦ L₀ y + (p - L₀ p) := funext fun y ↦ by
    rw [halfSpaceReflection_apply]
    change y - (2 * ⟪y - p, ν⟫_ℝ) • ν =
      (y - (2 * ⟪y, ν⟫_ℝ) • ν) + (p - (p - (2 * ⟪p, ν⟫_ℝ) • ν))
    rw [inner_sub_left, mul_sub, sub_smul]
    abel
  have hfd : HasFDerivAt (halfSpaceReflection p ν hν) L₀ x := by
    rw [hR]
    simpa using L₀.hasFDerivAt.add_const (p - L₀ p)
  have hnn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  rw [hfd.fderiv]
  change ν - (2 * ⟪ν, ν⟫_ℝ) • ν = -ν
  rw [hnn, mul_one]
  module

private lemma norm_sub_halfSpaceReflection_sq {N : ℕ} (p ν : EuclideanSpace ℝ (Fin N))
    (hν : ‖ν‖ = 1) (x y : EuclideanSpace ℝ (Fin N)) :
    ‖x - halfSpaceReflection p ν hν y‖ ^ 2 =
      ‖x - y‖ ^ 2 + 4 * ⟪x - p, ν⟫_ℝ * ⟪y - p, ν⟫_ℝ := by
  have hnn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  rw [halfSpaceReflection_apply]
  have hvec : x - (y - (2 * ⟪y - p, ν⟫_ℝ) • ν) = (x - y) + (2 * ⟪y - p, ν⟫_ℝ) • ν := by abel
  have hxy : ⟪x - y, ν⟫_ℝ = ⟪x - p, ν⟫_ℝ - ⟪y - p, ν⟫_ℝ := by
    rw [show x - y = (x - p) - (y - p) by abel, inner_sub_left]
  have hxy' : ⟪ν, x - y⟫_ℝ = ⟪x - p, ν⟫_ℝ - ⟪y - p, ν⟫_ℝ := by
    rw [real_inner_comm, hxy]
  rw [hvec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, hnn, hxy, hxy']
  ring

/-- Spatial Fréchet derivative of the heat kernel at `z` evaluated against `w`. -/
private lemma fderiv_heatKernel_eval {N : ℕ} {s : ℝ} (hs : 0 < s)
    (z w : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) z w =
      -(⟪z, w⟫_ℝ / (2 * s)) * heatKernel s z := by
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ -‖u‖ ^ 2 / (4 * s))
      ((-(2 * s)⁻¹) • innerSL ℝ z) z := by
    rw [show (fun u : EuclideanSpace ℝ (Fin N) ↦ -‖u‖ ^ 2 / (4 * s)) =
        fun u ↦ (4 * s)⁻¹ * -(‖u‖ ^ 2) from funext fun _ ↦ by ring]
    refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).neg.const_mul (4 * s)⁻¹).congr_fderiv ?_
    ext u
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hs.ne']
    ring
  have hK : HasFDerivAt (heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ)
      ((heatKernel s z) • ((-(2 * s)⁻¹) • innerSL ℝ z)) z := by
    rw [show (heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) = fun u ↦
        (4 * π * s) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) / 2) *
          exp (-‖u‖ ^ 2 / (4 * s)) from funext (heatKernel_apply s)]
    refine ((h1.exp).const_mul _).congr_fderiv ?_
    ext u
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [hK.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Positivity of the method-of-images heat potential inside `{x | ⟪x - p, ν⟫_ℝ < 0}`. -/
private lemma image_heatCauchyPotential_sub_pos {N : ℕ}
    {p ν y₀ : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hg_cont : Continuous g) (hg_nonneg : ∀ y, 0 ≤ g y) (hg_bdd : ∀ y, |g y| ≤ c)
    (hg_y₀ : g y₀ = c) (hg_neg : ∀ y, g y ≠ 0 → ⟪y - p, ν⟫_ℝ < 0)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ⟪x - p, ν⟫_ℝ < 0) :
    0 < heatCauchyPotential g s x - heatCauchyPotential g s (halfSpaceReflection p ν hν x) := by
  let R := halfSpaceReflection p ν hν
  have hg_norm : ∀ y, ‖g y‖ ≤ c := fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd y
  have hint_x : Integrable fun y ↦ heatKernel s (x - y) * g y := by
    simpa [mul_comm] using ((integrable_heatKernel hs).comp_sub_left x).bdd_mul
      hg_cont.aestronglyMeasurable (ae_of_all _ hg_norm)
  have hint_Rx : Integrable fun y ↦ heatKernel s (R x - y) * g y := by
    simpa [mul_comm] using ((integrable_heatKernel hs).comp_sub_left (R x)).bdd_mul
      hg_cont.aestronglyMeasurable (ae_of_all _ hg_norm)
  have hnorm_R : ∀ y, ‖R x - y‖ = ‖x - R y‖ := fun y ↦ by
    rw [← dist_eq_norm, ← dist_eq_norm, ← R.isometry.dist_eq x (R y),
      halfSpaceReflection_involutive]
  have heq_x : heatCauchyPotential g s x = ∫ y, heatKernel s (x - y) * g y := by
    rw [heatCauchyPotential_eq_convolution g hs x, convolution_def]
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using
      integral_sub_left_eq_self (fun y ↦ heatKernel s (x - y) * g y) volume x
  have heq_Rx : heatCauchyPotential g s (R x) = ∫ y, heatKernel s (x - R y) * g y := by
    rw [heatCauchyPotential_eq_convolution g hs (R x), convolution_def]
    have h1 : ∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ) (heatKernel s t)) (g (R x - t)) =
        ∫ y, heatKernel s (R x - y) * g y := by
      simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using
        integral_sub_left_eq_self (fun y ↦ heatKernel s (R x - y) * g y) volume (R x)
    rw [h1]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [heatKernel_apply, hnorm_R y])
  have hint_xR : Integrable fun y ↦ heatKernel s (x - R y) * g y :=
    hint_Rx.congr (ae_of_all _ fun y ↦ by simp only [heatKernel_apply, hnorm_R y])
  rw [heq_x, heq_Rx, ← integral_sub hint_x hint_xR]
  have hsub_eq : (fun y ↦ heatKernel s (x - y) * g y - heatKernel s (x - R y) * g y) =
      fun y ↦ (heatKernel s (x - y) - heatKernel s (x - R y)) * g y :=
    funext fun y ↦ by ring
  rw [hsub_eq]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := y₀) ?_ ?_ ?_ ?_
  · exact (((contDiff_heatKernel (k := 0) s).continuous.comp
      (continuous_const.sub continuous_id)).sub
      ((contDiff_heatKernel (k := 0) s).continuous.comp
        (continuous_const.sub R.continuous))).mul hg_cont
  · rw [← hsub_eq]
    exact hint_x.sub hint_xR
  · intro y
    by_cases hy : g y = 0
    · simp [hy]
    · have hy_lt : ⟪y - p, ν⟫_ℝ < 0 := hg_neg y hy
      have hsq : ‖x - y‖ ^ 2 < ‖x - R y‖ ^ 2 := by
        rw [norm_sub_halfSpaceReflection_sq]
        nlinarith
      have hK_lt : heatKernel s (x - R y) < heatKernel s (x - y) := by
        rw [heatKernel_apply, heatKernel_apply]
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
        exact div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity)
      exact mul_nonneg (sub_pos.mpr hK_lt).le (hg_nonneg y)
  · have hy₀_lt : ⟪y₀ - p, ν⟫_ℝ < 0 := hg_neg y₀ (by rw [hg_y₀]; exact hc.ne')
    have hsq : ‖x - y₀‖ ^ 2 < ‖x - R y₀‖ ^ 2 := by
      rw [norm_sub_halfSpaceReflection_sq]
      nlinarith
    have hK_lt : heatKernel s (x - R y₀) < heatKernel s (x - y₀) := by
      rw [heatKernel_apply, heatKernel_apply]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
      exact div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity)
    rw [hg_y₀]
    exact mul_ne_zero (sub_pos.mpr hK_lt).ne' hc.ne'

/-- Strict negativity of the outward normal derivative of the method-of-images heat potential
at any boundary point `x₀` with `⟪x₀ - p, ν⟫_ℝ = 0`. -/
private lemma fderiv_image_heatCauchyPotential_sub_neg {N : ℕ}
    {p ν y₀ : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hg_cont : Continuous g) (hg_nonneg : ∀ y, 0 ≤ g y) (hg_bdd : ∀ y, |g y| ≤ c)
    (hg_y₀ : g y₀ = c) (hg_neg : ∀ y, g y ≠ 0 → ⟪y - p, ν⟫_ℝ < 0)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : ⟪x₀ - p, ν⟫_ℝ = 0) :
    fderiv ℝ (fun x ↦ heatCauchyPotential g s x -
      heatCauchyPotential g s (halfSpaceReflection p ν hν x)) x₀ ν < 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  let R := halfSpaceReflection p ν hν
  have hg_norm : ∀ y, ‖g y‖ ≤ c := fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd y
  let u₀ : E → ℝ := heatCauchyPotential g s
  have hu₀_cd : ContDiff ℝ ∞ u₀ := by
    rw [show u₀ = heatKernel s ⋆ g from heatCauchyPotential_eq_convolution_fun g hs]
    exact contDiff_heatKernel_convolution hs (ae_of_all _ hg_norm)
  have hu₀_diff : DifferentiableAt ℝ u₀ x₀ := hu₀_cd.differentiable (by norm_num) x₀
  have hR_diff : DifferentiableAt ℝ R x₀ :=
    (contDiff_halfSpaceReflection p ν hν).differentiable (by norm_num) x₀
  have hRx₀ : R x₀ = x₀ := halfSpaceReflection_eq_self hν hx₀
  have huR_diff : DifferentiableAt ℝ (u₀ ∘ R) x₀ :=
    (hu₀_cd.differentiable (by norm_num) (R x₀)).comp x₀ hR_diff
  have hfd_sub : fderiv ℝ (fun x ↦ u₀ x - u₀ (R x)) x₀ ν = 2 * fderiv ℝ u₀ x₀ ν := by
    rw [show (fun x ↦ u₀ x - u₀ (R x)) = u₀ - (u₀ ∘ R) from rfl,
      fderiv_sub hu₀_diff huR_diff, sub_apply,
      fderiv_comp x₀ (by rw [hRx₀]; exact hu₀_diff) hR_diff,
      ContinuousLinearMap.comp_apply, hRx₀, fderiv_halfSpaceReflection_apply, map_neg]
    ring
  have hfd_u₀ : fderiv ℝ u₀ x₀ ν =
      ∫ y, (⟪y - p, ν⟫_ℝ / (2 * s)) * heatKernel s (x₀ - y) * g y := by
    have h1eq : fderiv ℝ (heatKernel s ⋆ g) x₀ ν =
        iteratedFDeriv ℝ 1 (heatKernel s ⋆ g) x₀ ![ν] := by
      rw [iteratedFDeriv_one_apply]
      rfl
    rw [show u₀ = heatKernel s ⋆ g from heatCauchyPotential_eq_convolution_fun g hs, h1eq,
      iteratedFDeriv_heatKernel_convolution hs hg_cont.aestronglyMeasurable (ae_of_all _ hg_norm)
        1 x₀]
    have hint_it : Integrable fun z : E ↦
        (iteratedFDeriv ℝ 1 (heatKernel s : E → ℝ) z).smulRight (g (x₀ - z)) := by
      refine ((integrable_iteratedFDeriv_heatKernel hs 1).norm.mul_const c).mono' ?_ ?_
      · exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ E) ℝ).continuous₂.comp
          (((contDiff_heatKernel (k := ⊤) s).continuous_iteratedFDeriv le_top).prodMk
            (hg_cont.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
      · filter_upwards with z
        rw [ContinuousMultilinearMap.norm_smulRight]
        exact mul_le_mul_of_nonneg_left (hg_norm _) (norm_nonneg _)
    rw [ContinuousMultilinearMap.integral_apply hint_it ![ν]]
    simp only [ContinuousMultilinearMap.smulRight_apply, Matrix.cons_val_zero,
      iteratedFDeriv_one_apply, smul_eq_mul]
    have htr := integral_sub_left_eq_self
      (fun z : E ↦ fderiv ℝ (heatKernel s : E → ℝ) z ν * g (x₀ - z)) volume x₀
    simp only [sub_sub_cancel] at htr
    rw [← htr]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [fderiv_heatKernel_eval hs (x₀ - y) ν]
    have hinner : ⟪x₀ - y, ν⟫_ℝ = -⟪y - p, ν⟫_ℝ := by
      rw [show x₀ - y = (x₀ - p) - (y - p) by abel, inner_sub_left, hx₀, zero_sub]
    rw [hinner]
    ring
  have hfd_pos : 0 < -fderiv ℝ u₀ x₀ ν := by
    rw [hfd_u₀, ← integral_neg]
    have hneg_eq : (fun y ↦ -((⟪y - p, ν⟫_ℝ / (2 * s)) * heatKernel s (x₀ - y) * g y)) =
        fun y ↦ ((-⟪y - p, ν⟫_ℝ / (2 * s)) * heatKernel s (x₀ - y)) * g y :=
      funext fun y ↦ by ring
    rw [hneg_eq]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := y₀) ?_ ?_ ?_ ?_
    · exact (((((continuous_id.sub continuous_const).inner continuous_const).neg.div_const
        (2 * s)).mul ((contDiff_heatKernel (k := 0) s).continuous.comp
          (continuous_const.sub continuous_id)))).mul hg_cont
    · refine ((integrable_iteratedFDeriv_heatKernel hs 1).norm.comp_sub_left x₀
        |>.mul_const c).mono' ?_ (ae_of_all _ fun y ↦ ?_)
      · exact (((((continuous_id.sub continuous_const).inner continuous_const).neg.div_const
          (2 * s)).mul ((contDiff_heatKernel (k := 0) s).continuous.comp
            (continuous_const.sub continuous_id))).mul hg_cont).aestronglyMeasurable
      · have hinner : ⟪x₀ - y, ν⟫_ℝ = -⟪y - p, ν⟫_ℝ := by
          rw [show x₀ - y = (x₀ - p) - (y - p) by abel, inner_sub_left, hx₀, zero_sub]
        have heval : (-⟪y - p, ν⟫_ℝ / (2 * s)) * heatKernel s (x₀ - y) =
            -(fderiv ℝ (heatKernel s : E → ℝ) (x₀ - y) ν) := by
          rw [fderiv_heatKernel_eval hs (x₀ - y) ν, hinner]
          ring
        rw [Real.norm_eq_abs, abs_mul, heval, abs_neg]
        have hle1 : |fderiv ℝ (heatKernel s : E → ℝ) (x₀ - y) ν| ≤
            ‖iteratedFDeriv ℝ 1 (heatKernel s : E → ℝ) (x₀ - y)‖ := by
          rw [← Real.norm_eq_abs, norm_iteratedFDeriv_one]
          simpa [hν] using (fderiv ℝ (heatKernel s : E → ℝ) (x₀ - y)).le_opNorm ν
        exact mul_le_mul hle1 (hg_bdd y) (abs_nonneg _) (norm_nonneg _)
    · intro y
      by_cases hy : g y = 0
      · simp [hy]
      · have hy_lt : ⟪y - p, ν⟫_ℝ < 0 := hg_neg y hy
        exact mul_nonneg (mul_nonneg (div_nonneg (neg_pos.mpr hy_lt).le (by positivity))
          (heatKernel_pos hs _).le) (hg_nonneg y)
    · have hy₀_lt : ⟪y₀ - p, ν⟫_ℝ < 0 := hg_neg y₀ (by rw [hg_y₀]; exact hc.ne')
      rw [hg_y₀]
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_pos.mpr hy₀_lt).ne' (by positivity))
        (heatKernel_pos hs _).ne') hc.ne'
  dsimp only [u₀] at hfd_sub hfd_pos
  linarith

/-- **Half-space parabolic strong maximum principle and Hopf boundary-point lemma.**
Let `H = {x | ⟪x - p, ν⟫_ℝ ≤ 0}` with `‖ν‖ = 1`. Suppose `w : ℝ → E → ℝ` is continuous,
bounded, and nonnegative on `[t₀, t₁] × H`, `C²` in space and differentiable in time on
`(t₀, t₁] × {x | ⟪x - p, ν⟫_ℝ < 0}`, and satisfies `∂ₜw ≥ Δw - L w` there. If
`0 < w t₀ y₀` at some interior point `⟪y₀ - p, ν⟫_ℝ < 0`, then for every `t ∈ (t₀, t₁]`:
1. `0 < w t x` for every interior point `⟪x - p, ν⟫_ℝ < 0`;
2. if `w t x₀ = 0` at a boundary point `⟪x₀ - p, ν⟫_ℝ = 0` where `w t` is differentiable,
   then the outward normal derivative is strictly negative: `fderiv ℝ (w t) x₀ ν < 0`. -/
theorem halfSpace_strong_max_and_hopf {N : ℕ} {t₀ t₁ L M : ℝ}
    {p ν : EuclideanSpace ℝ (Fin N)} {w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hν : ‖ν‖ = 1)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ {x | ⟪x - p, ν⟫_ℝ ≤ 0}))
    (hw_bdd : ∀ t ∈ Icc t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ ≤ 0 → |w t x| ≤ M)
    (hw_nonneg : ∀ t ∈ Icc t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ ≤ 0 → 0 ≤ w t x)
    (hw_c2 : ∀ t ∈ Ioc t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ < 0 → ContDiffAt ℝ 2 (w t) x)
    (hw_dt : ∀ t ∈ Ioc t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ < 0 → DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hpde : ∀ t ∈ Ioc t₀ t₁, ∀ x, ⟪x - p, ν⟫_ℝ < 0 →
      Δ (w t) x - L * w t x ≤ deriv (fun s ↦ w s x) t)
    (hy₀ : ∃ y₀, ⟪y₀ - p, ν⟫_ℝ < 0 ∧ 0 < w t₀ y₀) :
    ∀ t ∈ Ioc t₀ t₁,
      (∀ x, ⟪x - p, ν⟫_ℝ < 0 → 0 < w t x) ∧
      (∀ x₀, ⟪x₀ - p, ν⟫_ℝ = 0 → w t x₀ = 0 → DifferentiableAt ℝ (w t) x₀ →
        fderiv ℝ (w t) x₀ ν < 0) := by
  intro t ht
  obtain ⟨y₀, hy₀_lt, hy₀_pos⟩ := hy₀
  let E := EuclideanSpace ℝ (Fin N)
  let R := halfSpaceReflection p ν hν
  have ht₀_mem : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht.1.le.trans ht.2⟩
  have hy₀_int : y₀ ∈ interior {x | ⟪x - p, ν⟫_ℝ ≤ 0} :=
    (mem_interior_halfSpace_le hν y₀).mpr hy₀_lt
  have hw0_cwa : ContinuousWithinAt (w t₀) {x | ⟪x - p, ν⟫_ℝ ≤ 0} y₀ :=
    (hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨ht₀_mem, hy⟩) y₀ (le_of_lt hy₀_lt)
  have hw0_ca : ContinuousAt (w t₀) y₀ :=
    hw0_cwa.continuousAt (mem_interior_iff_mem_nhds.mp hy₀_int)
  set c : ℝ := w t₀ y₀ / 2
  have hc : 0 < c := half_pos hy₀_pos
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.continuousAt_iff.mp hw0_ca c hc
  set r₂ : ℝ := -⟪y₀ - p, ν⟫_ℝ
  have hr₂ : 0 < r₂ := neg_pos.mpr hy₀_lt
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨hg_cont, hg_nonneg, hg_bdd, hg_y₀, hg_supp⟩ := continuous_tent_bump y₀ hr hc
  set g : E → ℝ := fun y ↦ c * max 0 (1 - ‖y - y₀‖ / r)
  have hg_norm : ∀ y, ‖g y‖ ≤ c := fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd y
  have hg_neg : ∀ y, g y ≠ 0 → ⟪y - p, ν⟫_ℝ < 0 := fun y hy ↦ by
    have hy_ball : y ∈ ball y₀ r := by
      by_contra hnot
      exact hy (hg_supp y hnot)
    have hdist : ‖y - y₀‖ < r₂ :=
      (mem_ball.mp hy_ball).trans_le (min_le_right _ _)
    have hinner : ⟪y - y₀, ν⟫_ℝ ≤ ‖y - y₀‖ := by
      simpa [hν] using real_inner_le_norm (y - y₀) ν
    rw [show y - p = (y₀ - p) + (y - y₀) by abel, inner_add_left]
    linarith
  let T : ℝ := t₁ - t₀
  have hT : 0 < T := sub_pos.mpr (ht.1.trans_le ht.2)
  let z : ℝ → E → ℝ :=
    fun σ x ↦ exp (-L * σ) * (heatCauchyPotential g σ x - heatCauchyPotential g σ (R x))
  let v : ℝ → E → ℝ := fun σ x ↦ w (t₀ + σ) x
  have hz_cont : ContinuousOn (Function.uncurry z) (Icc 0 T ×ˢ {x | ⟪x - p, ν⟫_ℝ ≤ 0}) := by
    have hpot_c : Continuous fun q : ℝ × E ↦ heatCauchyPotential g q.1 q.2 :=
      continuous_heatCauchyPotential hg_cont hg_norm
    have hpot_Rc : Continuous fun q : ℝ × E ↦ heatCauchyPotential g q.1 (R q.2) :=
      hpot_c.comp (continuous_fst.prodMk (R.continuous.comp continuous_snd))
    exact ((continuous_const.mul continuous_fst).rexp.mul (hpot_c.sub hpot_Rc)).continuousOn
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ {x | ⟪x - p, ν⟫_ℝ ≤ 0}) :=
    hw_cont.comp (f := fun q : ℝ × E ↦ (t₀ + q.1, q.2))
      ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq ↦ ⟨⟨by linarith [(hq.1.1 : 0 ≤ q.1)], by linarith [(hq.1.2 : q.1 ≤ T)]⟩, hq.2⟩
  have hz_bdd : ∀ σ ∈ Icc 0 T, ∀ x, ⟪x - p, ν⟫_ℝ ≤ 0 → |z σ x| ≤ exp (|L| * T) * (2 * c) :=
    fun σ hσ x _ ↦ by
      have hexp : exp (-L * σ) ≤ exp (|L| * T) := Real.exp_le_exp.mpr <|
        (neg_mul_eq_neg_mul L σ ▸ neg_le_abs (L * σ)).trans <| by
          rw [abs_mul, abs_of_nonneg hσ.1]
          exact mul_le_mul_of_nonneg_left hσ.2 (abs_nonneg L)
      have h1 : |heatCauchyPotential g σ x| ≤ c := by
        simpa [Real.norm_eq_abs] using norm_heatCauchyPotential_le hg_norm σ x
      have h2 : |heatCauchyPotential g σ (R x)| ≤ c := by
        simpa [Real.norm_eq_abs] using norm_heatCauchyPotential_le hg_norm σ (R x)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
        (Real.exp_pos _).le
  have hR_cd : ContDiff ℝ 2 R := (contDiff_halfSpaceReflection p ν hν).of_le (by norm_num)
  have hpot_c2 : ∀ σ ∈ Ioo 0 T, ContDiff ℝ 2 (heatCauchyPotential g σ) := fun σ hσ ↦ by
    rw [heatCauchyPotential_eq_convolution_fun g hσ.1]
    exact (contDiff_heatKernel_convolution hσ.1 (ae_of_all _ hg_norm)).of_le (by norm_num)
  have hz_c2 : ∀ σ ∈ Ioo 0 T, ContDiff ℝ 2 (z σ) := fun σ hσ ↦ by
    rw [show z σ = exp (-L * σ) • (heatCauchyPotential g σ - (heatCauchyPotential g σ ∘ R)) from
        rfl]
    exact contDiff_const.smul ((hpot_c2 σ hσ).sub ((hpot_c2 σ hσ).comp hR_cd))
  have hz_dt : ∀ σ ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun r ↦ z r x) (Δ (z σ) x + (-L) * z σ x) σ := fun σ hσ x ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ exp (-L * r)) (-L * exp (-L * σ)) σ := by
      simpa [mul_comm] using ((hasDerivAt_id σ).const_mul (-L)).exp
    have h1 := hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hg_norm) hσ.1 x
    have h2 := hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hg_norm) hσ.1 (R x)
    have hΔ : Δ (z σ) x =
        exp (-L * σ) * (Δ (heatCauchyPotential g σ) x - Δ (heatCauchyPotential g σ) (R x)) := by
      have hsub_cd : ContDiffAt ℝ 2
          (heatCauchyPotential g σ - (heatCauchyPotential g σ ∘ R)) x :=
        (hpot_c2 σ hσ).contDiffAt.sub ((hpot_c2 σ hσ).comp hR_cd).contDiffAt
      rw [show z σ = exp (-L * σ) • (heatCauchyPotential g σ - (heatCauchyPotential g σ ∘ R)) from
          rfl,
        laplacian_smul _ hsub_cd,
        (hpot_c2 σ hσ).contDiffAt.laplacian_sub ((hpot_c2 σ hσ).comp hR_cd).contDiffAt,
        laplacian_comp_affineIsometryEquiv_right R, Function.comp_apply, smul_eq_mul]
    exact (hexp.fun_mul (h1.fun_sub h2)).congr_deriv (by rw [hΔ]; dsimp only [z]; ring)
  have hv_dt : ∀ σ ∈ Ioo 0 T, ∀ x, ⟪x - p, ν⟫_ℝ < 0 →
      HasDerivAt (fun r ↦ v r x) (deriv (fun r ↦ w r x) (t₀ + σ)) σ := fun σ hσ x hx ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 σ := by
      simpa using (hasDerivAt_const σ t₀).fun_add (hasDerivAt_id σ)
    exact ((hw_dt (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x hx).hasDerivAt.comp σ
      hlin).congr_deriv (mul_one _)
  have hcomp : ∀ σ ∈ Icc 0 T, ∀ x, ⟪x - p, ν⟫_ℝ ≤ 0 → z σ x ≤ v σ x := by
    refine le_of_halfSpace_subsol_le_supersol (C₀ := -L) (c := fun _ _ ↦ -L) hν
      (fun _ _ _ _ ↦ le_rfl) hz_cont hv_cont hz_bdd
      (fun σ hσ x hxH ↦ hw_bdd (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x hxH)
      (fun σ hσ x _ ↦ (hz_c2 σ hσ).contDiffAt)
      (fun σ hσ x hx ↦ hw_c2 (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x hx)
      (fun σ hσ x _ ↦ (hz_dt σ hσ x).differentiableAt)
      (fun σ hσ x hx ↦ (hv_dt σ hσ x hx).differentiableAt)
      (fun σ hσ x hx ↦ by
        rw [(hz_dt σ hσ x).deriv, (hv_dt σ hσ x hx).deriv]
        have hp := hpde (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x hx
        dsimp only [v]
        linarith)
      (fun x hxH ↦ by
        simp only [z, v, mul_zero, Real.exp_zero, one_mul, heatCauchyPotential_zero, add_zero]
        have hgRx : g (R x) = 0 := by
          by_contra hne
          have hlt := hg_neg (R x) hne
          rw [inner_halfSpaceReflection_sub] at hlt
          linarith
        rw [hgRx, sub_zero]
        by_cases hy : x ∈ ball y₀ r
        · have hy1 : x ∈ ball y₀ r₁ := (mem_ball.mp hy).trans_le (min_le_left _ _)
          have hdist : |w t₀ x - w t₀ y₀| < c := by simpa [Real.dist_eq] using hr₁_ball hy1
          have hlow : c ≤ w t₀ x := by
            dsimp only [c] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
          exact (le_abs_self _).trans ((hg_bdd x).trans hlow)
        · rw [hg_supp x hy]
          exact hw_nonneg t₀ ht₀_mem x hxH)
      (fun σ hσ x hx0 ↦ by
        have hRx : R x = x := halfSpaceReflection_eq_self hν hx0
        have hz0 : z σ x = 0 := by simp [z, hRx]
        rw [hz0]
        exact hw_nonneg (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x (le_of_eq hx0))
  have hs : 0 < t - t₀ := sub_pos.mpr ht.1
  have hs_mem : t - t₀ ∈ Icc 0 T := ⟨hs.le, sub_le_sub_right ht.2 t₀⟩
  refine ⟨fun x hx ↦ ?_, fun x₀ hx₀ hw_zero hw_diff ↦ ?_⟩
  · have hle := hcomp (t - t₀) hs_mem x (le_of_lt hx)
    dsimp only [z, v] at hle
    rw [add_sub_cancel] at hle
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _)
      (image_heatCauchyPotential_sub_pos hν hc hs hg_cont hg_nonneg hg_bdd hg_y₀ hg_neg hx)) hle
  · have hRx₀ : R x₀ = x₀ := halfSpaceReflection_eq_self hν hx₀
    have hz_zero : z (t - t₀) x₀ = 0 := by simp [z, hRx₀]
    have hnn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    have hle_ray : ∀ h ∈ Ioi (0 : ℝ), z (t - t₀) (x₀ - h • ν) ≤ w t (x₀ - h • ν) := by
      intro h hh
      have hx_mem : ⟪(x₀ - h • ν) - p, ν⟫_ℝ ≤ 0 := by
        rw [show (x₀ - h • ν) - p = (x₀ - p) - h • ν by abel, inner_sub_left,
          real_inner_smul_left, hx₀, hnn, mul_one, zero_sub]
        exact neg_nonpos.mpr (hh : 0 < h).le
      simpa [v, add_sub_cancel] using hcomp (t - t₀) hs_mem (x₀ - h • ν) hx_mem
    have hlin : HasDerivAt (fun h : ℝ ↦ x₀ - h • ν) (-ν) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) x₀).fun_sub ((hasDerivAt_id (0 : ℝ)).smul_const ν)
    have hray_w : HasDerivAt (fun h : ℝ ↦ w t (x₀ - h • ν)) (-fderiv ℝ (w t) x₀ ν) 0 := by
      have hfd_w : HasFDerivAt (w t) (fderiv ℝ (w t) x₀) (x₀ - (0 : ℝ) • ν) := by
        simpa using hw_diff.hasFDerivAt
      simpa only [Function.comp_def, map_neg] using hfd_w.comp_hasDerivAt 0 hlin
    have hpot_c2_s : ContDiff ℝ 2 (heatCauchyPotential g (t - t₀)) := by
      rw [heatCauchyPotential_eq_convolution_fun g hs]
      exact (contDiff_heatKernel_convolution hs (ae_of_all _ hg_norm)).of_le (by norm_num)
    have hz_cd_top : ContDiff ℝ 2 (z (t - t₀)) := by
      rw [show z (t - t₀) = exp (-L * (t - t₀)) •
        (heatCauchyPotential g (t - t₀) - (heatCauchyPotential g (t - t₀) ∘ R)) from rfl]
      exact contDiff_const.smul (hpot_c2_s.sub (hpot_c2_s.comp hR_cd))
    have hz_diff : DifferentiableAt ℝ (z (t - t₀)) x₀ :=
      (hz_cd_top.differentiable (by norm_num)).differentiableAt
    have hray_z : HasDerivAt (fun h : ℝ ↦ z (t - t₀) (x₀ - h • ν))
        (-fderiv ℝ (z (t - t₀)) x₀ ν) 0 := by
      have hfd_z : HasFDerivAt (z (t - t₀)) (fderiv ℝ (z (t - t₀)) x₀) (x₀ - (0 : ℝ) • ν) := by
        simpa using hz_diff.hasFDerivAt
      simpa only [Function.comp_def, map_neg] using hfd_z.comp_hasDerivAt 0 hlin
    have hsub_compl : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun h hh ↦ ne_of_gt hh
    have htend_w : Tendsto (slope (fun h : ℝ ↦ w t (x₀ - h • ν)) 0) (𝓝[>] 0)
        (𝓝 (-fderiv ℝ (w t) x₀ ν)) :=
      (hasDerivAt_iff_tendsto_slope.mp hray_w).mono_left (nhdsWithin_mono 0 hsub_compl)
    have htend_z : Tendsto (slope (fun h : ℝ ↦ z (t - t₀) (x₀ - h • ν)) 0) (𝓝[>] 0)
        (𝓝 (-fderiv ℝ (z (t - t₀)) x₀ ν)) :=
      (hasDerivAt_iff_tendsto_slope.mp hray_z).mono_left (nhdsWithin_mono 0 hsub_compl)
    have hslope_le : ∀ h ∈ Ioi (0 : ℝ),
        slope (fun h : ℝ ↦ z (t - t₀) (x₀ - h • ν)) 0 h ≤
          slope (fun h : ℝ ↦ w t (x₀ - h • ν)) 0 h := fun h hh ↦ by
      simp only [slope_def_field, zero_smul, sub_zero, hz_zero, hw_zero]
      exact div_le_div_of_nonneg_right (hle_ray h hh) (hh : 0 < h).le
    have hneg_le : -fderiv ℝ (z (t - t₀)) x₀ ν ≤ -fderiv ℝ (w t) x₀ ν :=
      le_of_tendsto_of_tendsto htend_z htend_w
        (eventually_nhdsWithin_of_forall hslope_le)
    have hfd_z_neg : fderiv ℝ (z (t - t₀)) x₀ ν < 0 := by
      have hfd_eq : fderiv ℝ (z (t - t₀)) x₀ ν =
          exp (-L * (t - t₀)) * fderiv ℝ (fun x ↦
            heatCauchyPotential g (t - t₀) x - heatCauchyPotential g (t - t₀) (R x)) x₀ ν := by
        have hpot_d1 : DifferentiableAt ℝ (heatCauchyPotential g (t - t₀)) x₀ :=
          (hpot_c2_s.differentiable (by norm_num)).differentiableAt
        have hpot_d2 : DifferentiableAt ℝ (fun x ↦ heatCauchyPotential g (t - t₀) (R x)) x₀ :=
          ((hpot_c2_s.comp hR_cd).differentiable (by norm_num)).differentiableAt
        have hsub_d : DifferentiableAt ℝ (fun x ↦
            heatCauchyPotential g (t - t₀) x - heatCauchyPotential g (t - t₀) (R x)) x₀ :=
          hpot_d1.fun_sub hpot_d2
        rw [show z (t - t₀) = exp (-L * (t - t₀)) • (fun x ↦
            heatCauchyPotential g (t - t₀) x - heatCauchyPotential g (t - t₀) (R x)) from rfl,
          fderiv_const_smul hsub_d, smul_apply, smul_eq_mul]
      rw [hfd_eq]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _)
        (fderiv_image_heatCauchyPotential_sub_neg hν hc hs hg_cont hg_nonneg hg_bdd hg_y₀ hg_neg
          hx₀)
    linarith

end HalfSpaceStrongMaxAndHopf


/-! ### Non-vacuity and concrete witnesses on `ℝ²` -/

section Witnesses

/-- Joint continuity of the shifted 2D heat kernel `(t, x) ↦ heatKernel (t + a) x` on
`{t | 0 < t + a} × ℝ²`. -/
private lemma continuousOn_heatKernel_shift {s : Set ℝ} {a : ℝ} (hs : ∀ t ∈ s, 0 < t + a) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ heatKernel (p.1 + a) p.2)
      (s ×ˢ univ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  rw [show (fun p : ℝ × E ↦ heatKernel (p.1 + a) p.2) = fun p ↦
      (4 * π * (p.1 + a)) ^ (-(finrank ℝ E : ℝ) / 2) * exp (-‖p.2‖ ^ 2 / (4 * (p.1 + a))) from
      funext fun p ↦ heatKernel_apply (p.1 + a) p.2]
  exact ((continuous_const.mul (continuous_fst.add continuous_const)).continuousOn.rpow_const
    fun p hp ↦ Or.inl (by
      have hpos : 0 < p.1 + a := hs p.1 hp.1
      change 4 * π * (p.1 + a) ≠ 0
      positivity)).mul
    (((continuous_snd.norm.pow 2).neg.continuousOn.div
      (continuous_const.mul (continuous_fst.add continuous_const)).continuousOn fun p hp ↦ by
        have hpos : 0 < p.1 + a := hs p.1 hp.1
        change 4 * (p.1 + a) ≠ 0
        positivity).rexp)

/-- Pointwise upper bound `heatKernel t x ≤ (4 * π)⁻¹` on `ℝ²` whenever `1 ≤ t`. -/
private lemma heatKernel_two_le_inv_four_pi {t : ℝ} (ht : 1 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    heatKernel t x ≤ (4 * π)⁻¹ := by
  refine (heatKernel_le (by linarith) x).trans ?_
  have hpi : 0 < 4 * π := by positivity
  simp only [finrank_euclideanSpace_fin]
  have hexp : (-(2 : ℕ) : ℝ) / 2 = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]
  exact inv_anti₀ hpi (by nlinarith [Real.pi_gt_three])

/-- Concrete witness for `wholeSpace_strict_pos_of_nonneg_supersol`: the 2D heat kernel on
`[1, 2] × ℝ²` is strictly positive at `t = 2`. -/
theorem heatKernel_pos_of_wholeSpace_strong_max (x : EuclideanSpace ℝ (Fin 2)) :
    0 < heatKernel 2 x := by
  refine wholeSpace_strict_pos_of_nonneg_supersol (t₀ := 1) (t₁ := 2) (L := 0) (M := (4 * π)⁻¹)
    (w := heatKernel) ?_ ?_ ?_ ?_ ?_ ?_ ⟨0, heatKernel_pos one_pos 0⟩ 2 ⟨by norm_num, le_rfl⟩ x
  · simpa [Function.uncurry_def] using
      continuousOn_heatKernel_shift (s := Icc 1 2) (a := 0) fun t ht ↦ by linarith [ht.1]
  · intro t ht y
    rw [abs_of_pos (heatKernel_pos (by linarith [ht.1]) y)]
    exact heatKernel_two_le_inv_four_pi ht.1 y
  · exact fun t ht y ↦ (heatKernel_pos (by linarith [ht.1]) y).le
  · exact fun t _ ↦ contDiff_heatKernel (k := 2) t
  · exact fun t ht y ↦ (hasDerivAt_heatKernel (by linarith [ht.1]) y).differentiableAt
  · intro t ht y
    rw [(hasDerivAt_heatKernel (by linarith [ht.1]) y).deriv, zero_mul, sub_zero]

/-- Concrete witness for `le_of_halfSpace_subsol_le_supersol` and
`halfSpace_strong_max_and_hopf`: comparing `u ≡ 0` against the reflected 2D heat-kernel dipole on
`{x : EuclideanSpace ℝ (Fin 2) | ⟪x, e₀⟫_ℝ ≤ 0}` yields nonnegativity by comparison, strict
interior positivity, and strictly negative outward normal derivative on the boundary. -/
theorem halfSpace_dipole_strong_max_and_hopf :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ heatKernel (t + 1) (x + e₀) - heatKernel (t + 1) (x - e₀)
    0 ≤ w 1 (-e₀) ∧ 0 < w 1 (-e₀) ∧ fderiv ℝ (w 1) 0 e₀ < 0 := by
  intro e₀ w
  let E := EuclideanSpace ℝ (Fin 2)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hnn : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 1 ×ˢ {x : E | ⟪x - 0, e₀⟫_ℝ ≤ 0}) := by
    have hK := continuousOn_heatKernel_shift (s := Icc 0 1) (a := 1) fun t ht ↦ by linarith [ht.1]
    have h1 : ContinuousOn (fun p : ℝ × E ↦ heatKernel (p.1 + 1) (p.2 + e₀))
        (Icc 0 1 ×ˢ {x : E | ⟪x - 0, e₀⟫_ℝ ≤ 0}) :=
      hK.comp (f := fun p : ℝ × E ↦ (p.1, p.2 + e₀))
        (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have h2 : ContinuousOn (fun p : ℝ × E ↦ heatKernel (p.1 + 1) (p.2 - e₀))
        (Icc 0 1 ×ˢ {x : E | ⟪x - 0, e₀⟫_ℝ ≤ 0}) :=
      hK.comp (f := fun p : ℝ × E ↦ (p.1, p.2 - e₀))
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    exact h1.sub h2
  have hw_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E, ⟪x - 0, e₀⟫_ℝ ≤ 0 →
      |w t x| ≤ 2 * (4 * π)⁻¹ := fun t ht x _ ↦ by
    have ht1 : 1 ≤ t + 1 := by linarith [ht.1]
    have ht0 : 0 < t + 1 := by linarith
    have hle1 := heatKernel_two_le_inv_four_pi ht1 (x + e₀)
    have hle2 := heatKernel_two_le_inv_four_pi ht1 (x - e₀)
    have hp1 := (heatKernel_pos ht0 (x + e₀)).le
    have hp2 := (heatKernel_pos ht0 (x - e₀)).le
    dsimp only [w]
    rw [abs_le]
    constructor <;> linarith
  have hw_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E, ⟪x - 0, e₀⟫_ℝ ≤ 0 → 0 ≤ w t x :=
    fun t ht x hx ↦ by
      have ht0 : 0 < t + 1 := by linarith [ht.1]
      have hsq : ‖x + e₀‖ ^ 2 ≤ ‖x - e₀‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
          inner_add_right, inner_add_right, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm e₀ x, hnn]
        rw [sub_zero, real_inner_comm] at hx
        linarith
      have hK_le : heatKernel (t + 1) (x - e₀) ≤ heatKernel (t + 1) (x + e₀) := by
        rw [heatKernel_apply, heatKernel_apply]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
      exact sub_nonneg.mpr hK_le
  have hw_c2 : ∀ t : ℝ, ContDiff ℝ 2 (w t) := fun t ↦
    ((contDiff_heatKernel (t + 1)).comp (contDiff_id.add contDiff_const)).sub
      ((contDiff_heatKernel (t + 1)).comp (contDiff_id.sub contDiff_const))
  have hw_dt : ∀ t > (0 : ℝ), ∀ x : E,
      HasDerivAt (fun s ↦ w s x) (Δ (w t) x) t := fun t ht x ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by
      simpa using (hasDerivAt_id t).fun_add (hasDerivAt_const t 1)
    have hd1 : HasDerivAt (fun s ↦ heatKernel (s + 1) (x + e₀))
        (Δ (heatKernel (t + 1) : E → ℝ) (x + e₀)) t := by
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_heatKernel (by linarith : 0 < t + 1) (x + e₀)).comp t hlin
    have hd2 : HasDerivAt (fun s ↦ heatKernel (s + 1) (x - e₀))
        (Δ (heatKernel (t + 1) : E → ℝ) (x - e₀)) t := by
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_heatKernel (by linarith : 0 < t + 1) (x - e₀)).comp t hlin
    have hΔ1 : Δ (fun y : E ↦ heatKernel (t + 1) (y + e₀)) x =
        Δ (heatKernel (t + 1) : E → ℝ) (x + e₀) :=
      congrFun (laplacian_comp_add_right (heatKernel (t + 1)) e₀) x
    have hΔ2 : Δ (fun y : E ↦ heatKernel (t + 1) (y - e₀)) x =
        Δ (heatKernel (t + 1) : E → ℝ) (x - e₀) := by
      simpa [sub_eq_add_neg] using
        congrFun (laplacian_comp_add_right (heatKernel (t + 1)) (-e₀)) x
    have hcd1 : ContDiffAt ℝ 2 (fun y : E ↦ heatKernel (t + 1) (y + e₀)) x :=
      ((contDiff_heatKernel (t + 1)).comp (contDiff_id.add contDiff_const)).contDiffAt
    have hcd2 : ContDiffAt ℝ 2 (fun y : E ↦ heatKernel (t + 1) (y - e₀)) x :=
      ((contDiff_heatKernel (t + 1)).comp (contDiff_id.sub contDiff_const)).contDiffAt
    have hΔw : Δ (w t) x =
        Δ (heatKernel (t + 1) : E → ℝ) (x + e₀) - Δ (heatKernel (t + 1) : E → ℝ) (x - e₀) := by
      rw [show w t = (fun y : E ↦ heatKernel (t + 1) (y + e₀)) -
          (fun y : E ↦ heatKernel (t + 1) (y - e₀)) from rfl,
        hcd1.laplacian_sub hcd2, hΔ1, hΔ2]
    rw [hΔw]
    exact hd1.fun_sub hd2
  have hcomp := le_of_halfSpace_subsol_le_supersol (t₀ := 0) (t₁ := 1) (C₀ := 0)
    (M_u := 0) (M_v := 2 * (4 * π)⁻¹) (p := 0) (ν := e₀) (c := fun _ _ ↦ 0)
    (u := fun _ _ ↦ 0) (v := w) he₀ (fun _ _ _ _ ↦ le_rfl)
    continuousOn_const hw_cont (fun _ _ _ _ ↦ by simp) hw_bdd
    (fun _ _ _ _ ↦ contDiffAt_const) (fun t _ x _ ↦ (hw_c2 t).contDiffAt)
    (fun _ _ _ _ ↦ differentiableAt_const _) (fun t ht x _ ↦ (hw_dt t ht.1 x).differentiableAt)
    (fun t ht x _ ↦ by
      rw [deriv_const, laplacian_const, Pi.zero_apply, (hw_dt t ht.1 x).deriv]
      simp)
    (fun x hx ↦ hw_nonneg 0 ⟨le_rfl, zero_le_one⟩ x hx)
    (fun t ht x hx ↦ hw_nonneg t ht x (le_of_eq hx))
  have hy₀_in : ⟪(-e₀ : E) - 0, e₀⟫_ℝ < 0 := by
    rw [sub_zero, inner_neg_left, hnn]
    norm_num
  have hy₀_pos : 0 < w 0 (-e₀) := by
    dsimp only [w]
    rw [zero_add, neg_add_cancel]
    have hvec : (-e₀ : E) - e₀ = (2 : ℝ) • (-e₀) := by module
    rw [hvec]
    have hsq : ‖(0 : E)‖ ^ 2 < ‖(2 : ℝ) • (-e₀)‖ ^ 2 := by
      rw [norm_zero, norm_smul, norm_neg, he₀, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have hK_lt : heatKernel 1 ((2 : ℝ) • (-e₀)) < heatKernel 1 (0 : E) := by
      rw [heatKernel_apply, heatKernel_apply]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
      exact div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity)
    linarith
  have hsh := halfSpace_strong_max_and_hopf (t₀ := 0) (t₁ := 1) (L := 0)
    (M := 2 * (4 * π)⁻¹) (p := 0) (ν := e₀) (w := w) he₀ hw_cont hw_bdd hw_nonneg
    (fun t _ x _ ↦ (hw_c2 t).contDiffAt) (fun t ht x _ ↦ (hw_dt t ht.1 x).differentiableAt)
    (fun t ht x _ ↦ by rw [(hw_dt t ht.1 x).deriv, zero_mul, sub_zero])
    ⟨-e₀, hy₀_in, hy₀_pos⟩ 1 ⟨zero_lt_one, le_rfl⟩
  have hw10 : w 1 0 = 0 := by
    dsimp only [w]
    rw [zero_add, zero_sub, heatKernel_neg, sub_self]
  refine ⟨hcomp 1 ⟨zero_le_one, le_rfl⟩ (-e₀) (le_of_lt hy₀_in),
    hsh.1 (-e₀) hy₀_in,
    hsh.2 0 (by simp) hw10 ((hw_c2 1).differentiable (by norm_num) 0)⟩


end Witnesses

end TauCeti.PDE

end
