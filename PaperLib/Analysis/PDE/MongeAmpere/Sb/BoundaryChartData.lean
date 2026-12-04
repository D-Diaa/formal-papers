/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ChartCalculus

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Extended Chart Hessian, Determinant, Remainder, and Tangential-Trace Bounds

Uniform closure bounds on a flattened `C⁵` boundary chart `c : GraphBoundaryChart m 5 Ω x₀`:

* `extChartHessian`, `extChartHessian_apply`, `extChartHessian_eq_mongeAmpere`,
  `continuousOn_extChartHessian_entry`, and pullback inequality
  `norm_sub_D2u_le_of_extChartHessian`.
* `chart_Φ_lipschitz_on_closedBall` and `extChartHessian_bounds_on_closedHalfBall` (symmetry,
  entry bound, `blockTan` determinant lower bound, and Lipschitz determinant bound on
  `closedHalfBall 0 0 r`).
* `chartRem`, `chartRemLipConst`, `chartRem_lipschitz_on_closedHalfBall`, `chartWp`, `chartDwp`,
  `extChartHessian_eq_chartDwp_add_rem`, and `chart_wp_properties`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian extendToClosure extendToClosure_apply_of_mem
  mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply norm_extendToClosure_le
  uniformContinuous_extendToClosure)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE
/-! ## Section 2: Extended chart Hessian bounds and pullback back to ambient coordinates -/

section ChartDataBounds

/-- Extended chart Hessian matrix `M_ext y p q = D2u (c.Φ y) (DΦ y e_p) (DΦ y e_q)` defined on
all of `closedHalfBall 0 0 R_h`. -/
@[expose] def extChartHessian {m : ℕ}
    (D2u : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  chartHessian
    (fun x ↦ Matrix.of fun i j ↦
      D2u x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Φ y

@[simp]
theorem extChartHessian_apply {m : ℕ}
    (D2u : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    extChartHessian D2u Φ y p q =
      D2u (Φ y) (fderiv ℝ Φ y (EuclideanSpace.single p 1))
        (fderiv ℝ Φ y (EuclideanSpace.single q 1)) :=
  chartHessian_bilinear_eq D2u Φ y p q

theorem extChartHessian_eq_mongeAmpere {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {D2u : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hD2u_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) :
    extChartHessian D2u c.Φ y = chartHessian (mongeAmpereHessian u) c.Φ y := by
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y (mem_halfBall.1 hy).1).2 (mem_halfBall.1 hy).2
  ext p q
  rw [extChartHessian_apply]
  have heq : mongeAmpereHessian u = fun x ↦ Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    ext x i j; simp [mongeAmpereHessian_apply]
  rw [heq, chartHessian_bilinear_eq, hD2u_eq _ hyΩ]

/-- Density sequence `y + ε_k • e₀ ∈ halfBall 0 0 c.R` approaching any `y ∈ closedHalfBall 0 0 r`
(`r < c.R`). -/
theorem exists_seq_halfBall_tendsto {m : ℕ} {R r : ℝ} (hr_lt : r < R)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ closedHalfBall 0 0 r) :
    ∃ s : ℕ → EuclideanSpace ℝ (Fin (m + 1)),
      (∀ k, s k ∈ halfBall 0 0 R) ∧ Tendsto s atTop (𝓝[closedHalfBall 0 0 R] y) := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hgap : 0 < R - r := sub_pos.2 hr_lt
  let ε : ℕ → ℝ := fun k ↦ (R - r) / (2 * ((k : ℝ) + 2))
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ k, ε k < R - r := fun k ↦ by
    dsimp [ε]; exact div_lt_self hgap (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_t : Tendsto ε atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul ((R - r) / 2)
    rw [mul_zero] at h2
    refine h2.congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div, ε]
    have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hne]; ring
  refine ⟨fun k ↦ y + ε k • e₀, fun k ↦ mem_halfBall.2 ⟨?_, ?_⟩, ?_⟩
  · calc dist (y + ε k • e₀) 0 ≤ dist (y + ε k • e₀) y + dist y 0 := dist_triangle _ _ _
      _ = ε k + dist y 0 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hε_pos k).le,
            he₀_norm, mul_one]
      _ < (R - r) + r := add_lt_add_of_lt_of_le (hε_lt k) (mem_closedHalfBall.1 hy).1
      _ = R := by ring
  · have hnn : 0 ≤ y 0 := (mem_closedHalfBall.1 hy).2
    have hv : (y + ε k • e₀) 0 = y 0 + ε k := by simp [he₀_0]
    rw [hv]; linarith [hε_pos k]
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := y)).add (hε_t.smul_const e₀)
    · exact Eventually.of_forall fun k ↦ halfBall_subset_closedHalfBall (mem_halfBall.2 ⟨
        by
          calc dist (y + ε k • e₀) 0 ≤ dist (y + ε k • e₀) y + dist y 0 := dist_triangle _ _ _
            _ = ε k + dist y 0 := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
                  Real.norm_of_nonneg (hε_pos k).le, he₀_norm, mul_one]
            _ < (R - r) + r := add_lt_add_of_lt_of_le (hε_lt k) (mem_closedHalfBall.1 hy).1
            _ = R := by ring,
        by
          have hnn : 0 ≤ y 0 := (mem_closedHalfBall.1 hy).2
          have hv : (y + ε k • e₀) 0 = y 0 + ε k := by simp [he₀_0]
          rw [hv]; linarith [hε_pos k]⟩)

/-- Continuity of `y ↦ extChartHessian D2u c.Φ y p q` on `closedHalfBall 0 0 R_h` (`R_h < c.R`). -/
theorem continuousOn_extChartHessian_entry {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m 5 Ω x₀) {R_h : ℝ} (hRh : R_h < c.R)
    {D2u : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hD2u_cont : ContinuousOn D2u (closure Ω)) (p q : Fin (m + 1)) :
    ContinuousOn (fun y ↦ extChartHessian D2u c.Φ y p q) (closedHalfBall 0 0 R_h) := by
  have hmaps_cl : MapsTo c.Φ (closedHalfBall 0 0 R_h) (closure Ω) := fun y hy ↦
    (c.mem_closure_iff (closedBall_subset_ball hRh (mem_closedHalfBall.1 hy).1)).2
      (mem_closedHalfBall.1 hy).2
  have hΦ_cont : ContinuousOn c.Φ (closedHalfBall 0 0 R_h) :=
    c.contDiffOn_Φ.continuousOn.mono fun y hy ↦
      closedBall_subset_ball hRh (mem_closedHalfBall.1 hy).1
  have hDΦ_cont : ContinuousOn (fderiv ℝ c.Φ) (closedHalfBall 0 0 R_h) :=
    (c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)).continuousOn.mono
      fun y hy ↦ closedBall_subset_ball hRh (mem_closedHalfBall.1 hy).1
  have hB : ContinuousOn (fun y ↦ D2u (c.Φ y)) (closedHalfBall 0 0 R_h) :=
    hD2u_cont.comp hΦ_cont hmaps_cl
  have hvp : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single p 1))
      (closedHalfBall 0 0 R_h) :=
    (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single p 1)).continuous.comp_continuousOn
      hDΦ_cont
  have hvq : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
      (closedHalfBall 0 0 R_h) :=
    (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single q 1)).continuous.comp_continuousOn
      hDΦ_cont
  have h1 : ContinuousOn (fun y ↦ D2u (c.Φ y) (fderiv ℝ c.Φ y (EuclideanSpace.single p 1)))
      (closedHalfBall 0 0 R_h) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (hB.prodMk hvp)
  have h2 : ContinuousOn (fun y ↦ D2u (c.Φ y) (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))
      (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))) (closedHalfBall 0 0 R_h) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (h1.prodMk hvq)
  exact h2.congr fun y _ ↦ extChartHessian_apply D2u c.Φ y p q

/-- Pullback inequality recovering `‖D2u (c.Φ y₁) - D2u (c.Φ y₂)‖` from entrywise bounds on
`extChartHessian D2u c.Φ y₁ - extChartHessian D2u c.Φ y₂` plus `dist y₁ y₂`. -/
theorem norm_sub_D2u_le_of_extChartHessian {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m 5 Ω x₀) {r M₂ L_Ψ δ_M : ℝ}
    (hr_lt : r < c.R) (hM₂ : 0 ≤ M₂) (hLΨ : 0 ≤ L_Ψ) (hδM : 0 ≤ δ_M)
    (hLipΨ : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        ‖fderiv ℝ c.Ψ (c.Φ y₁) - fderiv ℝ c.Ψ (c.Φ y₂)‖ ≤ L_Ψ * dist y₁ y₂)
    {D2u : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1))}
    (hy₁ : y₁ ∈ closedBall 0 r) (hy₂ : y₂ ∈ closedBall 0 r)
    (hD2_bnd : ‖D2u (c.Φ y₂)‖ ≤ M₂)
    (hM_diff : ∀ p q : Fin (m + 1),
      |extChartHessian D2u c.Φ y₁ p q - extChartHessian D2u c.Φ y₂ p q| ≤ δ_M) :
    ‖D2u (c.Φ y₁) - D2u (c.Φ y₂)‖ ≤
      ((m + 1 : ℕ) : ℝ) ^ 3 * (c.L' ^ 2 * δ_M +
        2 * M₂ * c.L ^ 2 * c.L' * L_Ψ * dist y₁ y₂) := by
  have hy₁R : y₁ ∈ ball 0 c.R := closedBall_subset_ball hr_lt hy₁
  have hy₂R : y₂ ∈ ball 0 c.R := closedBall_subset_ball hr_lt hy₂
  have h1L := c.one_le_L_and_L'.1
  have h1L' := c.one_le_L_and_L'.2
  have hL_nn : 0 ≤ c.L := by linarith
  have hL'_nn : 0 ≤ c.L' := by linarith
  have hinv_Φ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R,
      ∀ v : EuclideanSpace ℝ (Fin (m + 1)), fderiv ℝ c.Φ y (fderiv ℝ c.Ψ (c.Φ y) v) = v := by
    intro y hy v
    have hΦd := ((c.contDiffOn_Φ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hΨd := ((c.contDiffOn_Ψ.contDiffAt (c.isOpen_V.mem_nhds
      (c.mapsTo_Φ hy))).differentiableAt (by norm_num)).hasFDerivAt
    have hev : (c.Φ ∘ c.Ψ) =ᶠ[𝓝 (c.Φ y)] id :=
      Filter.eventually_of_mem (c.isOpen_V.mem_nhds (c.mapsTo_Φ hy)) fun w hw ↦ c.rightInvOn hw
    have hΦd' : HasFDerivAt c.Φ (fderiv ℝ c.Φ y) (c.Ψ (c.Φ y)) := by
      rwa [c.leftInvOn hy]
    have hcomp := (hΦd'.comp (c.Φ y) hΨd).fderiv
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    have := congrArg (fun L ↦ L v) hcomp.symm
    simpa using this
  have hrepr : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R,
      ∀ i j : Fin (m + 1),
        D2u (c.Φ y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
            (fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single i 1) p) *
            (fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single j 1) q) *
            extChartHessian D2u c.Φ y p q := by
    intro y hy i j
    set vi := fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single i 1)
    set vj := fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single j 1)
    have hvi : vi = ∑ p : Fin (m + 1), vi p • EuclideanSpace.single p (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hvj : vj = ∑ q : Fin (m + 1), vj q • EuclideanSpace.single q (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    calc D2u (c.Φ y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        = D2u (c.Φ y) (fderiv ℝ c.Φ y vi) (fderiv ℝ c.Φ y vj) := by
            rw [hinv_Φ y hy, hinv_Φ y hy]
      _ = D2u (c.Φ y) (fderiv ℝ c.Φ y (∑ p, vi p • EuclideanSpace.single p 1))
            (fderiv ℝ c.Φ y (∑ q, vj q • EuclideanSpace.single q 1)) := by
            conv_lhs => rw [hvi, hvj]
      _ = ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
            vi p * vj q * extChartHessian D2u c.Φ y p q := by
            simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
              extChartHessian_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hM2_entry : ∀ p q : Fin (m + 1), |extChartHessian D2u c.Φ y₂ p q| ≤ M₂ * c.L ^ 2 := by
    intro p q
    rw [extChartHessian_apply]
    have hp : ‖(EuclideanSpace.single p (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hq : ‖(EuclideanSpace.single q (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hvp : ‖fderiv ℝ c.Φ y₂ (EuclideanSpace.single p 1)‖ ≤ c.L := by
      calc _ ≤ ‖fderiv ℝ c.Φ y₂‖ * 1 := by
            simpa [hp] using (fderiv ℝ c.Φ y₂).le_opNorm (EuclideanSpace.single p 1)
        _ ≤ c.L := by rw [mul_one]; exact c.norm_fderiv_Φ_le y₂ hy₂R
    have hvq : ‖fderiv ℝ c.Φ y₂ (EuclideanSpace.single q 1)‖ ≤ c.L := by
      calc _ ≤ ‖fderiv ℝ c.Φ y₂‖ * 1 := by
            simpa [hq] using (fderiv ℝ c.Φ y₂).le_opNorm (EuclideanSpace.single q 1)
        _ ≤ c.L := by rw [mul_one]; exact c.norm_fderiv_Φ_le y₂ hy₂R
    calc |D2u (c.Φ y₂) (fderiv ℝ c.Φ y₂ (EuclideanSpace.single p 1))
            (fderiv ℝ c.Φ y₂ (EuclideanSpace.single q 1))|
        ≤ ‖D2u (c.Φ y₂) (fderiv ℝ c.Φ y₂ (EuclideanSpace.single p 1))‖ *
            ‖fderiv ℝ c.Φ y₂ (EuclideanSpace.single q 1)‖ :=
          by simpa only [Real.norm_eq_abs] using (D2u (c.Φ y₂) _).le_opNorm _
      _ ≤ (‖D2u (c.Φ y₂)‖ * ‖fderiv ℝ c.Φ y₂ (EuclideanSpace.single p 1)‖) *
            ‖fderiv ℝ c.Φ y₂ (EuclideanSpace.single q 1)‖ :=
          mul_le_mul_of_nonneg_right ((D2u (c.Φ y₂)).le_opNorm _) (norm_nonneg _)
      _ ≤ (M₂ * c.L) * c.L := by gcongr
      _ = M₂ * c.L ^ 2 := by ring
  have hΨ_bnd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R,
      ∀ i p : Fin (m + 1), |fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single i 1) p| ≤ c.L' := by
    intro y hy i p
    have hi : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have h1 := PiLp.norm_apply_le (fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single i 1)) p
    rw [Real.norm_eq_abs] at h1
    calc _ ≤ ‖fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single i 1)‖ := h1
      _ ≤ ‖fderiv ℝ c.Ψ (c.Φ y)‖ * 1 := by
          simpa [hi] using (fderiv ℝ c.Ψ (c.Φ y)).le_opNorm (EuclideanSpace.single i 1)
      _ ≤ c.L' := by rw [mul_one]; exact c.norm_fderiv_Ψ_le _ (c.mapsTo_Φ hy)
  have hΨ_diff : ∀ i p : Fin (m + 1),
      |fderiv ℝ c.Ψ (c.Φ y₁) (EuclideanSpace.single i 1) p -
        fderiv ℝ c.Ψ (c.Φ y₂) (EuclideanSpace.single i 1) p| ≤ L_Ψ * dist y₁ y₂ := by
    intro i p
    have hi : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hsub : fderiv ℝ c.Ψ (c.Φ y₁) (EuclideanSpace.single i 1) p -
        fderiv ℝ c.Ψ (c.Φ y₂) (EuclideanSpace.single i 1) p =
        ((fderiv ℝ c.Ψ (c.Φ y₁) - fderiv ℝ c.Ψ (c.Φ y₂)) (EuclideanSpace.single i 1)) p := by
      simp [sub_apply]
    rw [hsub]
    have h1 := PiLp.norm_apply_le
      ((fderiv ℝ c.Ψ (c.Φ y₁) - fderiv ℝ c.Ψ (c.Φ y₂)) (EuclideanSpace.single i 1)) p
    rw [Real.norm_eq_abs] at h1
    calc _ ≤ ‖(fderiv ℝ c.Ψ (c.Φ y₁) - fderiv ℝ c.Ψ (c.Φ y₂)) (EuclideanSpace.single i 1)‖ := h1
      _ ≤ ‖fderiv ℝ c.Ψ (c.Φ y₁) - fderiv ℝ c.Ψ (c.Φ y₂)‖ * 1 := by
          simpa [hi] using (fderiv ℝ c.Ψ (c.Φ y₁) - fderiv ℝ c.Ψ (c.Φ y₂)).le_opNorm
            (EuclideanSpace.single i 1)
      _ ≤ L_Ψ * dist y₁ y₂ := by rw [mul_one]; exact hLipΨ y₁ hy₁ y₂ hy₂
  let C_e : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 *
      (c.L' ^ 2 * δ_M + 2 * M₂ * c.L ^ 2 * c.L' * L_Ψ * dist y₁ y₂)
  have hCe_nn : 0 ≤ C_e := by dsimp only [C_e]; positivity
  have hentry : ∀ i j : Fin (m + 1),
      |(D2u (c.Φ y₁) - D2u (c.Φ y₂)) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ C_e := by
    intro i j
    simp only [sub_apply]
    rw [hrepr y₁ hy₁R i j, hrepr y₂ hy₂R i j]
    have hsum_sub :
        (∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
          fderiv ℝ c.Ψ (c.Φ y₁) (EuclideanSpace.single i 1) p *
          fderiv ℝ c.Ψ (c.Φ y₁) (EuclideanSpace.single j 1) q *
          extChartHessian D2u c.Φ y₁ p q) -
        (∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
          fderiv ℝ c.Ψ (c.Φ y₂) (EuclideanSpace.single i 1) p *
          fderiv ℝ c.Ψ (c.Φ y₂) (EuclideanSpace.single j 1) q *
          extChartHessian D2u c.Φ y₂ p q) =
        ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
          (fderiv ℝ c.Ψ (c.Φ y₁) (EuclideanSpace.single i 1) p *
            fderiv ℝ c.Ψ (c.Φ y₁) (EuclideanSpace.single j 1) q *
            extChartHessian D2u c.Φ y₁ p q -
          fderiv ℝ c.Ψ (c.Φ y₂) (EuclideanSpace.single i 1) p *
            fderiv ℝ c.Ψ (c.Φ y₂) (EuclideanSpace.single j 1) q *
            extChartHessian D2u c.Φ y₂ p q) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ (Finset.sum_sub_distrib _ _).symm
    rw [hsum_sub]
    calc _ ≤ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
            |fderiv ℝ c.Ψ (c.Φ y₁) (EuclideanSpace.single i 1) p *
              fderiv ℝ c.Ψ (c.Φ y₁) (EuclideanSpace.single j 1) q *
              extChartHessian D2u c.Φ y₁ p q -
            fderiv ℝ c.Ψ (c.Φ y₂) (EuclideanSpace.single i 1) p *
              fderiv ℝ c.Ψ (c.Φ y₂) (EuclideanSpace.single j 1) q *
              extChartHessian D2u c.Φ y₂ p q| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _p : Fin (m + 1), ∑ _q : Fin (m + 1),
            (c.L' ^ 2 * δ_M + 2 * M₂ * c.L ^ 2 * c.L' * L_Ψ * dist y₁ y₂) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          set a₁ := fderiv ℝ c.Ψ (c.Φ y₁) (EuclideanSpace.single i 1) p
          set b₁ := fderiv ℝ c.Ψ (c.Φ y₁) (EuclideanSpace.single j 1) q
          set c₁ := extChartHessian D2u c.Φ y₁ p q
          set a₂ := fderiv ℝ c.Ψ (c.Φ y₂) (EuclideanSpace.single i 1) p
          set b₂ := fderiv ℝ c.Ψ (c.Φ y₂) (EuclideanSpace.single j 1) q
          set c₂ := extChartHessian D2u c.Φ y₂ p q
          have hsp : a₁ * b₁ * c₁ - a₂ * b₂ * c₂ =
              a₁ * b₁ * (c₁ - c₂) + (a₁ - a₂) * b₁ * c₂ + a₂ * (b₁ - b₂) * c₂ := by ring
          rw [hsp]
          have h1 : |a₁ * b₁ * (c₁ - c₂)| ≤ c.L' ^ 2 * δ_M := by
            rw [abs_mul, abs_mul]
            calc |a₁| * |b₁| * |c₁ - c₂| ≤ c.L' * c.L' * δ_M := by
                  have ha := hΨ_bnd y₁ hy₁R i p; have hb := hΨ_bnd y₁ hy₁R j q
                  have hc := hM_diff p q; gcongr
              _ = c.L' ^ 2 * δ_M := by ring
          have h2 : |(a₁ - a₂) * b₁ * c₂| ≤ M₂ * c.L ^ 2 * c.L' * L_Ψ * dist y₁ y₂ := by
            rw [abs_mul, abs_mul]
            calc |a₁ - a₂| * |b₁| * |c₂|
                ≤ (L_Ψ * dist y₁ y₂) * c.L' * (M₂ * c.L ^ 2) := by
                  have ha := hΨ_diff i p; have hb := hΨ_bnd y₁ hy₁R j q
                  have hc := hM2_entry p q; gcongr
              _ = M₂ * c.L ^ 2 * c.L' * L_Ψ * dist y₁ y₂ := by ring
          have h3 : |a₂ * (b₁ - b₂) * c₂| ≤ M₂ * c.L ^ 2 * c.L' * L_Ψ * dist y₁ y₂ := by
            rw [abs_mul, abs_mul]
            calc |a₂| * |b₁ - b₂| * |c₂|
                ≤ c.L' * (L_Ψ * dist y₁ y₂) * (M₂ * c.L ^ 2) := by
                  have ha := hΨ_bnd y₂ hy₂R i p; have hb := hΨ_diff j q
                  have hc := hM2_entry p q; gcongr
              _ = M₂ * c.L ^ 2 * c.L' * L_Ψ * dist y₁ y₂ := by ring
          have ht := abs_add_le (a₁ * b₁ * (c₁ - c₂) + (a₁ - a₂) * b₁ * c₂)
            (a₂ * (b₁ - b₂) * c₂)
          have ht' := abs_add_le (a₁ * b₁ * (c₁ - c₂)) ((a₁ - a₂) * b₁ * c₂)
          linarith only [ht, ht', h1, h2, h3]
      _ = C_e := by
          dsimp only [C_e]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hop := opNorm_bilin_le_of_entry_le (D2u (c.Φ y₁) - D2u (c.Φ y₂)) hCe_nn hentry
  calc ‖D2u (c.Φ y₁) - D2u (c.Φ y₂)‖ ≤ ((m + 1 : ℕ) : ℝ) * C_e := hop
    _ = ((m + 1 : ℕ) : ℝ) ^ 3 * (c.L' ^ 2 * δ_M +
          2 * M₂ * c.L ^ 2 * c.L' * L_Ψ * dist y₁ y₂) := by dsimp only [C_e]; ring

/-- Uniform chart `c.Φ` Lipschitz bounds on `closedBall 0 r` (`r < c.R`). -/
theorem chart_Φ_lipschitz_on_closedBall {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m 5 Ω x₀) {r C2Φ C3Φ : ℝ}
    (hr_lt : r < c.R) (hC2Φ : 0 ≤ C2Φ) (hC3Φ : 0 ≤ C3Φ)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    {y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1))}
    (hy₁ : y₁ ∈ closedBall 0 r) (hy₂ : y₂ ∈ closedBall 0 r) :
    dist (c.Φ y₁) (c.Φ y₂) ≤ c.L * dist y₁ y₂ ∧
    ‖fderiv ℝ c.Φ y₁ - fderiv ℝ c.Φ y₂‖ ≤ C2Φ * dist y₁ y₂ ∧
    ‖fderiv ℝ (fderiv ℝ c.Φ) y₁ - fderiv ℝ (fderiv ℝ c.Φ) y₂‖ ≤ C3Φ * dist y₁ y₂ := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r ⊆ ball 0 c.R :=
    closedBall_subset_ball hr_lt
  have hL_nn : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  have hcd1 : ContDiffOn ℝ 4 (fderiv ℝ c.Φ) (ball 0 c.R) :=
    c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)
  have hcd2 : ContDiffOn ℝ 3 (fderiv ℝ (fderiv ℝ c.Φ)) (ball 0 c.R) :=
    hcd1.fderiv_of_isOpen (m := 3) isOpen_ball (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hlip : LipschitzOnWith c.L.toNNReal c.Φ (closedBall 0 r) :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y hy ↦ (c.contDiffOn_Φ.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).differentiableAt
          (by norm_num))
        (fun y hy ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact (c.norm_fderiv_Φ_le y (hsub hy)).trans (Real.le_coe_toNNReal c.L))
        (convex_closedBall 0 r)
    have h := hlip.dist_le_mul y₁ hy₁ y₂ hy₂
    rwa [Real.coe_toNNReal c.L hL_nn] at h
  · have hlip : LipschitzOnWith C2Φ.toNNReal (fderiv ℝ c.Φ) (closedBall 0 r) :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y hy ↦ (hcd1.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).differentiableAt
          (by norm_num))
        (fun y hy ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact (hΦ2 y hy).trans (Real.le_coe_toNNReal C2Φ))
        (convex_closedBall 0 r)
    have h := hlip.dist_le_mul y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal C2Φ hC2Φ, dist_eq_norm] at h
    exact h
  · have hlip : LipschitzOnWith C3Φ.toNNReal (fderiv ℝ (fderiv ℝ c.Φ)) (closedBall 0 r) :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y hy ↦ (hcd2.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).differentiableAt
          (by norm_num))
        (fun y hy ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact (hΦ3 y hy).trans (Real.le_coe_toNNReal C3Φ))
        (convex_closedBall 0 r)
    have h := hlip.dist_le_mul y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal C3Φ hC3Φ, dist_eq_norm] at h
    exact h

/-- Explicit Lipschitz constant for `(extChartHessian D2u c.Φ y).det` on `closedHalfBall 0 0 r`. -/
@[expose] def chartDetLipConst (m : ℕ) (L C2Φ C_g K_g : ℝ) : ℝ :=
  let B_d : ℝ := (Nat.factorial (m + 1) : ℝ) * L ^ (m + 1)
  let L_d : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * L ^ m * C2Φ
  2 * B_d * L_d * C_g + B_d ^ 2 * K_g * L

theorem chartDetLipConst_nonneg {m : ℕ} {L C2Φ C_g K_g : ℝ}
    (hL : 0 ≤ L) (hC2Φ : 0 ≤ C2Φ) (hCg : 0 ≤ C_g) (hKg : 0 ≤ K_g) :
    0 ≤ chartDetLipConst m L C2Φ C_g K_g := by
  dsimp only [chartDetLipConst]; positivity

private lemma continuousOn_finset_sum_aux {X ι : Type*} [TopologicalSpace X] {S : Set X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun w ↦ ∑ i ∈ s, f i w) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      funext w; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Symmetry, entry bound, `blockTan` determinant lower bound, and Lipschitz determinant bound
for `extChartHessian D2u c.Φ` on ALL of `closedHalfBall 0 0 r` (`r < c.R`). -/
theorem extChartHessian_bounds_on_closedHalfBall {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r C2Φ c_g C_g K_g lam_H Lam_H : ℝ}
    (hr_lt : r < c.R) (hC2Φ : 0 ≤ C2Φ) (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg : 0 ≤ K_g)
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {D2u : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hD2u_cont : ContinuousOn D2u (closure Ω))
    (hD2u_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x)
    (hg_cd : ContDiffOn ℝ 1 g Ω)
    (hg_bnd : ∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g)
    (hg1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H) :
    (∀ y ∈ closedHalfBall 0 0 r, (extChartHessian D2u c.Φ y).IsSymm) ∧
    (∀ y ∈ closedHalfBall 0 0 r, ∀ p q : Fin (m + 1),
      |extChartHessian D2u c.Φ y p q| ≤ Lam_H * c.L ^ 2) ∧
    (∀ y ∈ closedHalfBall 0 0 r,
      (lam_H / c.L' ^ 2) ^ m ≤ (blockTan (extChartHessian D2u c.Φ y)).det) ∧
    (∀ y₁ ∈ closedHalfBall 0 0 r, ∀ y₂ ∈ closedHalfBall 0 0 r,
      |(extChartHessian D2u c.Φ y₁).det - (extChartHessian D2u c.Φ y₂).det| ≤
        chartDetLipConst m c.L C2Φ C_g K_g * dist y₁ y₂) := by
  classical
  obtain ⟨h1L, h1L'⟩ := c.one_le_L_and_L'
  have hL_nn : 0 ≤ c.L := by linarith
  have hL'_pos : 0 < c.L' := lt_of_lt_of_le zero_lt_one h1L'
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r ⊆ ball 0 c.R :=
    closedBall_subset_ball hr_lt
  have hmaps_open : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  let M : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    extChartHessian D2u c.Φ
  have hM_ell_open : UniformlyEllipticOn (halfBall 0 0 c.R)
      (chartHessian (mongeAmpereHessian u) c.Φ)
      (lam_H / c.L' ^ 2) (Lam_H * c.L ^ 2) :=
    chartHessian_uniformlyElliptic (by norm_num) c (fun w hw ↦ (mem_halfBall.1 hw).1)
      hlam hLam (hH_ell.mono_set (mapsTo_iff_image_subset.1 hmaps_open))
  -- Continuous extension of `g` to `closure Ω`
  have hlip_g : LipschitzOnWith K_g.toNNReal g Ω :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hg_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_eq_iteratedFDeriv_one]
        exact (hg1 x hx).trans (Real.le_coe_toNNReal K_g))
      hΩ_conv
  have huc_g : UniformContinuousOn g Ω := hlip_g.uniformContinuousOn
  let g_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x ↦ if hx : x ∈ closure Ω then extendToClosure Ω g ⟨x, hx⟩ else 0
  have hg_ext_cont : ContinuousOn g_ext (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (uniformContinuous_extendToClosure huc_g).continuous.congr fun ⟨x, hx⟩ ↦ by
      simp [g_ext, hx]
  have hg_ext_eq : ∀ x ∈ Ω, g_ext x = g x := fun x hx ↦ by
    simp only [g_ext, subset_closure hx, ↓reduceDIte]
    exact extendToClosure_apply_of_mem huc_g hx
  have hg_ext_le : ∀ x ∈ closure Ω, |g_ext x| ≤ C_g := fun x hx ↦ by
    have h := norm_extendToClosure_le huc_g (M := C_g) (fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc_g (hg_bnd z hz).1)]
      exact (hg_bnd z hz).2) ⟨x, hx⟩
    simpa [g_ext, hx, Real.norm_eq_abs] using h
  have hg_ext_lip : ∀ x₁ ∈ closure Ω, ∀ x₂ ∈ closure Ω,
      |g_ext x₁ - g_ext x₂| ≤ K_g * dist x₁ x₂ := fun x₁ hx₁ x₂ hx₂ ↦ by
    have h := lipschitz_on_closure_of_fderiv_le hΩ_open hΩ_conv hKg hg_ext_cont hg_cd hg_ext_eq
      (fun z hz ↦ by rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hg1 z hz) hx₁ hx₂
    simpa only [Real.norm_eq_abs] using h
  -- Midpoint radius `R_mid` strictly between `r` and `c.R` for continuity
  let R_mid : ℝ := (r + c.R) / 2
  have hr_mid : r < R_mid := by dsimp [R_mid]; linarith
  have hmid_R : R_mid < c.R := by dsimp [R_mid]; linarith
  have hM_cont : ∀ p q : Fin (m + 1),
      ContinuousOn (fun y ↦ M y p q) (closedHalfBall 0 0 R_mid) :=
    fun p q ↦ continuousOn_extChartHessian_entry c hmid_R hD2u_cont p q
  have hM_symm : ∀ y ∈ closedHalfBall 0 0 r, (M y).IsSymm := fun y hy ↦ by
    have hy_cl : c.Φ y ∈ closure Ω :=
      (c.mem_closure_iff (hsub (mem_closedHalfBall.1 hy).1)).2 (mem_closedHalfBall.1 hy).2
    ext p q
    simp only [Matrix.transpose_apply, M, extChartHessian_apply]
    exact isSymm_bilin_on_closure hD2u_cont (fun x hx v w ↦ by
      rw [hD2u_eq x hx]
      exact (hu_cd.contDiffAt (hΩ_open.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) v w)
      hy_cl _ _
  have hM_bnd : ∀ y ∈ closedHalfBall 0 0 r, ∀ p q : Fin (m + 1), |M y p q| ≤ Lam_H * c.L ^ 2 := by
    intro y hy p q
    obtain ⟨s, hs_in, hs_t⟩ := exists_seq_halfBall_tendsto hr_mid hy
    have hval : ∀ k, |M (s k) p q| ≤ Lam_H * c.L ^ 2 := fun k ↦ by
      have hsR : s k ∈ halfBall 0 0 c.R :=
        mem_halfBall.2 ⟨ball_subset_ball hmid_R.le (mem_halfBall.1 (hs_in k)).1,
          (mem_halfBall.1 (hs_in k)).2⟩
      have heq := extChartHessian_eq_mongeAmpere c hD2u_eq hsR
      have hup := ((uniformlyEllipticOn_iff.1 hM_ell_open).2.2 hsR).2
        (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ))
      have hp : ‖(EuclideanSpace.single p (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
        simp [PiLp.norm_single]
      have hq : ‖(EuclideanSpace.single q (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
        simp [PiLp.norm_single]
      have hdot : (WithLp.ofLp (EuclideanSpace.single p (1 : ℝ))) ⬝ᵥ
          (chartHessian (mongeAmpereHessian u) c.Φ (s k) *ᵥ
            WithLp.ofLp (EuclideanSpace.single q (1 : ℝ))) =
          chartHessian (mongeAmpereHessian u) c.Φ (s k) p q := by
        simp [dotProduct, Matrix.mulVec, PiLp.single_apply]
      rw [hdot, hp, hq, mul_one, mul_one] at hup
      simpa only [M, heq] using hup
    have hyM : y ∈ closedHalfBall 0 0 R_mid := closedHalfBall_subset_closedHalfBall hr_mid.le hy
    have htend : Tendsto (fun k ↦ |M (s k) p q|) atTop (𝓝 |M y p q|) :=
      ((hM_cont p q y hyM).tendsto.comp hs_t).abs
    exact le_of_tendsto htend (Eventually.of_forall hval)
  have hM_co : ∀ y ∈ closedHalfBall 0 0 r, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      (lam_H / c.L' ^ 2) * ‖ξ‖ ^ 2 ≤ (M y).toQuadraticForm' ξ := by
    intro y hy ξ
    obtain ⟨s, hs_in, hs_t⟩ := exists_seq_halfBall_tendsto hr_mid hy
    have hval : ∀ k, (lam_H / c.L' ^ 2) * ‖ξ‖ ^ 2 ≤ (M (s k)).toQuadraticForm' ξ := fun k ↦ by
      have hsR : s k ∈ halfBall 0 0 c.R :=
        mem_halfBall.2 ⟨ball_subset_ball hmid_R.le (mem_halfBall.1 (hs_in k)).1,
          (mem_halfBall.1 (hs_in k)).2⟩
      have heq := extChartHessian_eq_mongeAmpere c hD2u_eq hsR
      simpa only [M, heq] using ((uniformlyEllipticOn_iff.1 hM_ell_open).2.2 hsR).1 ξ
    have hyM : y ∈ closedHalfBall 0 0 R_mid := closedHalfBall_subset_closedHalfBall hr_mid.le hy
    have hqf_cont : ContinuousOn (fun w ↦ (M w).toQuadraticForm' ξ) (closedHalfBall 0 0 R_mid) := by
      have heq : (fun w ↦ (M w).toQuadraticForm' ξ) =
          fun w ↦ ∑ p : Fin (m + 1), ξ p * ∑ q : Fin (m + 1), M w p q * ξ q := by
        funext w; simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec]
      rw [heq]
      refine continuousOn_finset_sum_aux Finset.univ fun p _ ↦
        (continuousOn_const (c := ξ p)).mul
          (continuousOn_finset_sum_aux Finset.univ fun q _ ↦
            (hM_cont p q).mul (continuousOn_const (c := ξ q)))
    have htend : Tendsto (fun k ↦ (M (s k)).toQuadraticForm' ξ) atTop
        (𝓝 ((M y).toQuadraticForm' ξ)) := (hqf_cont y hyM).tendsto.comp hs_t
    exact ge_of_tendsto htend (Eventually.of_forall hval)
  have hM_bt : ∀ y ∈ closedHalfBall 0 0 r,
      (lam_H / c.L' ^ 2) ^ m ≤ (blockTan (M y)).det := fun y hy ↦
    det_blockTan_ge_of_lower_bound (div_pos hlam (sq_pos_of_pos hL'_pos)) (hM_symm y hy)
      (hM_co y hy)
  -- Determinant formula on `closedHalfBall 0 0 r`
  have hM_det_eq : ∀ y ∈ closedHalfBall 0 0 r,
      (M y).det = ((fderiv ℝ c.Φ y).det) ^ 2 * g_ext (c.Φ y) := by
    intro y hy
    obtain ⟨s, hs_in, hs_t⟩ := exists_seq_halfBall_tendsto hr_mid hy
    have hyM : y ∈ closedHalfBall 0 0 R_mid := closedHalfBall_subset_closedHalfBall hr_mid.le hy
    have hdet_cont : ContinuousOn (fun w ↦ (M w).det) (closedHalfBall 0 0 R_mid) := by
      have hmat : ContinuousOn M (closedHalfBall 0 0 R_mid) :=
        continuousOn_pi.2 fun p ↦ continuousOn_pi.2 fun q ↦ hM_cont p q
      exact continuous_id.matrix_det.comp_continuousOn hmat
    have hmaps_mid : MapsTo c.Φ (closedHalfBall 0 0 R_mid) (closure Ω) := fun w hw ↦
      (c.mem_closure_iff (closedBall_subset_ball hmid_R (mem_closedHalfBall.1 hw).1)).2
        (mem_closedHalfBall.1 hw).2
    have hΦ_cont : ContinuousOn c.Φ (closedHalfBall 0 0 R_mid) :=
      c.contDiffOn_Φ.continuousOn.mono fun w hw ↦
        closedBall_subset_ball hmid_R (mem_closedHalfBall.1 hw).1
    have hdetΦ_cont : ContinuousOn (fun w ↦ ((fderiv ℝ c.Φ w).det) ^ 2)
        (closedHalfBall 0 0 R_mid) := by
      have hDΦ : ContinuousOn (fderiv ℝ c.Φ) (closedHalfBall 0 0 R_mid) :=
        (c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)).continuousOn.mono
          fun w hw ↦ closedBall_subset_ball hmid_R (mem_closedHalfBall.1 hw).1
      have hJ : ContinuousOn (fun w ↦ jacMat c.Φ w) (closedHalfBall 0 0 R_mid) := by
        refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
        let ev : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] ℝ :=
          (EuclideanSpace.proj i).comp
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1)))
              (EuclideanSpace.single j 1))
        exact (ev.continuous.comp_continuousOn hDΦ).congr fun w _ ↦ by
          simpa [ev] using jacMat_apply c.Φ w i j
      have hdetJ : ContinuousOn (fun w ↦ (jacMat c.Φ w).det ^ 2) (closedHalfBall 0 0 R_mid) :=
        (continuous_id.matrix_det.comp_continuousOn hJ).pow 2
      exact hdetJ.congr fun w _ ↦ by dsimp only; rw [det_jacMat]
    have hrhs_cont : ContinuousOn (fun w ↦ ((fderiv ℝ c.Φ w).det) ^ 2 * g_ext (c.Φ w))
        (closedHalfBall 0 0 R_mid) :=
      hdetΦ_cont.mul (hg_ext_cont.comp hΦ_cont hmaps_mid)
    have htL := (hdet_cont y hyM).tendsto.comp hs_t
    have htR := (hrhs_cont y hyM).tendsto.comp hs_t
    have heq_k : ∀ k, (M (s k)).det = ((fderiv ℝ c.Φ (s k)).det) ^ 2 * g_ext (c.Φ (s k)) := by
      intro k
      have hsR : s k ∈ halfBall 0 0 c.R :=
        mem_halfBall.2 ⟨ball_subset_ball hmid_R.le (mem_halfBall.1 (hs_in k)).1,
          (mem_halfBall.1 (hs_in k)).2⟩
      have hΩk : c.Φ (s k) ∈ Ω := hmaps_open hsR
      rw [show M (s k) = chartHessian (mongeAmpereHessian u) c.Φ (s k) from
        extChartHessian_eq_mongeAmpere c hD2u_eq hsR, det_chartHessian, det_mongeAmpereHessian,
        hdet _ hΩk, hg_ext_eq _ hΩk]
    exact tendsto_nhds_unique htL (htR.congr fun k ↦ (heq_k k).symm)
  -- Lipschitz bound on `(M y).det`
  have hM_det_lip : ∀ y₁ ∈ closedHalfBall 0 0 r, ∀ y₂ ∈ closedHalfBall 0 0 r,
      |(M y₁).det - (M y₂).det| ≤ chartDetLipConst m c.L C2Φ C_g K_g * dist y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂
    have hy₁b : y₁ ∈ closedBall 0 r := (mem_closedHalfBall.1 hy₁).1
    have hy₂b : y₂ ∈ closedBall 0 r := (mem_closedHalfBall.1 hy₂).1
    have hy₁cl : c.Φ y₁ ∈ closure Ω :=
      (c.mem_closure_iff (hsub hy₁b)).2 (mem_closedHalfBall.1 hy₁).2
    have hy₂cl : c.Φ y₂ ∈ closure Ω :=
      (c.mem_closure_iff (hsub hy₂b)).2 (mem_closedHalfBall.1 hy₂).2
    have hΦ_lip : dist (c.Φ y₁) (c.Φ y₂) ≤ c.L * dist y₁ y₂ := by
      have hlip : LipschitzOnWith c.L.toNNReal c.Φ (closedBall 0 r) :=
        Convex.lipschitzOnWith_of_nnNorm_fderiv_le
          (fun w hw ↦ (c.contDiffOn_Φ.contDiffAt (isOpen_ball.mem_nhds (hsub hw))).differentiableAt
            (by norm_num))
          (fun w hw ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm]
            exact (c.norm_fderiv_Φ_le w (hsub hw)).trans (Real.le_coe_toNNReal c.L))
          (convex_closedBall 0 r)
      have h := hlip.dist_le_mul y₁ hy₁b y₂ hy₂b
      rwa [Real.coe_toNNReal c.L hL_nn] at h
    have hDΦ_lip : ‖fderiv ℝ c.Φ y₁ - fderiv ℝ c.Φ y₂‖ ≤ C2Φ * dist y₁ y₂ := by
      have hcd1 : ContDiffOn ℝ 4 (fderiv ℝ c.Φ) (ball 0 c.R) :=
        c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)
      have hlip : LipschitzOnWith C2Φ.toNNReal (fderiv ℝ c.Φ) (closedBall 0 r) :=
        Convex.lipschitzOnWith_of_nnNorm_fderiv_le
          (fun w hw ↦ (hcd1.contDiffAt (isOpen_ball.mem_nhds (hsub hw))).differentiableAt
            (by norm_num))
          (fun w hw ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm]
            exact (hΦ2 w hw).trans (Real.le_coe_toNNReal C2Φ))
          (convex_closedBall 0 r)
      have h := hlip.dist_le_mul y₁ hy₁b y₂ hy₂b
      rwa [Real.coe_toNNReal C2Φ hC2Φ, dist_eq_norm] at h
    have hJ_bnd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        ∀ i j : Fin (m + 1), |jacMat c.Φ y i j| ≤ c.L := fun y hy i j ↦ by
      rw [jacMat_apply]
      have h1 := PiLp.norm_apply_le (fderiv ℝ c.Φ y (EuclideanSpace.single j (1 : ℝ))) i
      rw [Real.norm_eq_abs] at h1
      have hj : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
        simp [PiLp.norm_single]
      calc _ ≤ ‖fderiv ℝ c.Φ y (EuclideanSpace.single j 1)‖ := h1
        _ ≤ ‖fderiv ℝ c.Φ y‖ * 1 := by
            simpa [hj] using (fderiv ℝ c.Φ y).le_opNorm (EuclideanSpace.single j 1)
        _ ≤ c.L := by rw [mul_one]; exact c.norm_fderiv_Φ_le y (hsub hy)
    have hJ_diff : ∀ i j : Fin (m + 1),
        |jacMat c.Φ y₁ i j - jacMat c.Φ y₂ i j| ≤ C2Φ * dist y₁ y₂ := fun i j ↦ by
      rw [jacMat_apply, jacMat_apply]
      have hj : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
        simp [PiLp.norm_single]
      have hsub' : fderiv ℝ c.Φ y₁ (EuclideanSpace.single j 1) i -
          fderiv ℝ c.Φ y₂ (EuclideanSpace.single j 1) i =
          ((fderiv ℝ c.Φ y₁ - fderiv ℝ c.Φ y₂) (EuclideanSpace.single j 1)) i := by
        simp [sub_apply]
      rw [hsub']
      have h1 := PiLp.norm_apply_le
        ((fderiv ℝ c.Φ y₁ - fderiv ℝ c.Φ y₂) (EuclideanSpace.single j 1)) i
      rw [Real.norm_eq_abs] at h1
      calc _ ≤ ‖(fderiv ℝ c.Φ y₁ - fderiv ℝ c.Φ y₂) (EuclideanSpace.single j 1)‖ := h1
        _ ≤ ‖fderiv ℝ c.Φ y₁ - fderiv ℝ c.Φ y₂‖ * 1 := by
            simpa [hj] using (fderiv ℝ c.Φ y₁ - fderiv ℝ c.Φ y₂).le_opNorm
              (EuclideanSpace.single j 1)
        _ ≤ C2Φ * dist y₁ y₂ := by rw [mul_one]; exact hDΦ_lip
    let B_d : ℝ := (Nat.factorial (m + 1) : ℝ) * c.L ^ (m + 1)
    let L_d : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * c.L ^ m * C2Φ
    have hd1 : |(fderiv ℝ c.Φ y₁).det| ≤ B_d := by
      rw [← det_jacMat]; exact abs_det_le_of_entry_le hL_nn (hJ_bnd y₁ hy₁b)
    have hd2 : |(fderiv ℝ c.Φ y₂).det| ≤ B_d := by
      rw [← det_jacMat]; exact abs_det_le_of_entry_le hL_nn (hJ_bnd y₂ hy₂b)
    have hdd : |(fderiv ℝ c.Φ y₁).det - (fderiv ℝ c.Φ y₂).det| ≤ L_d * dist y₁ y₂ := by
      rw [← det_jacMat, ← det_jacMat]
      have h := abs_sub_det_le (M := c.L) (δ := C2Φ * dist y₁ y₂) hL_nn
        (mul_nonneg hC2Φ dist_nonneg) (hJ_bnd y₁ hy₁b) (hJ_bnd y₂ hy₂b) hJ_diff
      simpa only [L_d, Nat.add_sub_cancel, mul_assoc] using h
    have hsq_diff : |((fderiv ℝ c.Φ y₁).det) ^ 2 - ((fderiv ℝ c.Φ y₂).det) ^ 2| ≤
        2 * B_d * L_d * dist y₁ y₂ := by
      have hfac : ((fderiv ℝ c.Φ y₁).det) ^ 2 - ((fderiv ℝ c.Φ y₂).det) ^ 2 =
          ((fderiv ℝ c.Φ y₁).det + (fderiv ℝ c.Φ y₂).det) *
          ((fderiv ℝ c.Φ y₁).det - (fderiv ℝ c.Φ y₂).det) := by ring
      rw [hfac, abs_mul]
      have hsum : |(fderiv ℝ c.Φ y₁).det + (fderiv ℝ c.Φ y₂).det| ≤ 2 * B_d :=
        (abs_add_le _ _).trans (by linarith)
      calc _ ≤ (2 * B_d) * (L_d * dist y₁ y₂) :=
            mul_le_mul hsum hdd (abs_nonneg _) (by positivity)
        _ = 2 * B_d * L_d * dist y₁ y₂ := by ring
    have hsq2 : |((fderiv ℝ c.Φ y₂).det) ^ 2| ≤ B_d ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
    have hgd : |g_ext (c.Φ y₁) - g_ext (c.Φ y₂)| ≤ K_g * c.L * dist y₁ y₂ := by
      calc _ ≤ K_g * dist (c.Φ y₁) (c.Φ y₂) := hg_ext_lip _ hy₁cl _ hy₂cl
        _ ≤ K_g * (c.L * dist y₁ y₂) := mul_le_mul_of_nonneg_left hΦ_lip hKg
        _ = K_g * c.L * dist y₁ y₂ := by ring
    rw [hM_det_eq y₁ hy₁, hM_det_eq y₂ hy₂]
    have hmul := abs_sub_mul_le (a₁ := ((fderiv ℝ c.Φ y₁).det) ^ 2)
      (b₁ := g_ext (c.Φ y₁)) (a₂ := ((fderiv ℝ c.Φ y₂).det) ^ 2) (b₂ := g_ext (c.Φ y₂))
      (M_a := B_d ^ 2) (M_b := C_g) (hg_ext_le _ hy₁cl) hsq2
    have ht1 : |((fderiv ℝ c.Φ y₁).det) ^ 2 - ((fderiv ℝ c.Φ y₂).det) ^ 2| * C_g ≤
        (2 * B_d * L_d * dist y₁ y₂) * C_g :=
      mul_le_mul_of_nonneg_right hsq_diff (lt_of_lt_of_le hc_g hCg).le
    have ht2 : B_d ^ 2 * |g_ext (c.Φ y₁) - g_ext (c.Φ y₂)| ≤ B_d ^ 2 * (K_g * c.L * dist y₁ y₂) :=
      mul_le_mul_of_nonneg_left hgd (sq_nonneg _)
    dsimp only [chartDetLipConst]
    calc _ ≤ _ := hmul
      _ ≤ (2 * B_d * L_d * dist y₁ y₂) * C_g + B_d ^ 2 * (K_g * c.L * dist y₁ y₂) :=
          add_le_add ht1 ht2
      _ = (2 * B_d * L_d * C_g + B_d ^ 2 * K_g * c.L) * dist y₁ y₂ := by ring
  exact ⟨hM_symm, hM_bnd, hM_bt, hM_det_lip⟩

/-- Lower-order chart remainder term relating `extChartHessian D2u c.Φ y p q` and `Dwp p y e_q`. -/
@[expose] def chartRem {m : ℕ}
    (D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ))
    (D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) : ℝ :=
  D2φ (Φ y) (fderiv ℝ Φ y (EuclideanSpace.single p 1))
      (fderiv ℝ Φ y (EuclideanSpace.single q 1)) -
    (D1u (Φ y) - D1φ (Φ y))
      (fderiv ℝ (fderiv ℝ Φ) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))

/-- Explicit Lipschitz constant for `chartRem` on `closedHalfBall 0 0 r`. -/
@[expose] def chartRemLipConst (L C2Φ C3Φ M₂ Mφ : ℝ) : ℝ :=
  Mφ * L ^ 3 + 2 * Mφ * L * C2Φ + (M₂ + Mφ) * L * C2Φ + (M₂ + Mφ) * C3Φ

theorem chartRemLipConst_nonneg {L C2Φ C3Φ M₂ Mφ : ℝ}
    (hL : 0 ≤ L) (hC2Φ : 0 ≤ C2Φ) (hC3Φ : 0 ≤ C3Φ) (hM₂ : 0 ≤ M₂) (hMφ : 0 ≤ Mφ) :
    0 ≤ chartRemLipConst L C2Φ C3Φ M₂ Mφ := by
  dsimp only [chartRemLipConst]; positivity

/-- Uniform Lipschitz bound on `chartRem` over `closedHalfBall 0 0 r` (`r < c.R`). -/
theorem chartRem_lipschitz_on_closedHalfBall {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r C2Φ C3Φ M₂ Mφ : ℝ} (hr_lt : r < c.R) (hC2Φ : 0 ≤ C2Φ) (hC3Φ : 0 ≤ C3Φ)
    (hM₂ : 0 ≤ M₂) (hMφ : 0 ≤ Mφ)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    {D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    {D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hD1u_b : ∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₂)
    (hD1u_l : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖D1u x - D1u y‖ ≤ M₂ * dist x y)
    (hD1φ_b : ∀ x ∈ closure Ω, ‖D1φ x‖ ≤ Mφ)
    (hD1φ_l : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖D1φ x - D1φ y‖ ≤ Mφ * dist x y)
    (hD2φ_b : ∀ x ∈ closure Ω, ‖D2φ x‖ ≤ Mφ)
    (hD2φ_l : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖D2φ x - D2φ y‖ ≤ Mφ * dist x y)
    {y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1))}
    (hy₁ : y₁ ∈ closedHalfBall 0 0 r) (hy₂ : y₂ ∈ closedHalfBall 0 0 r)
    (p q : Fin (m + 1)) :
    |chartRem D1u D1φ D2φ c.Φ y₁ p q - chartRem D1u D1φ D2φ c.Φ y₂ p q| ≤
      chartRemLipConst c.L C2Φ C3Φ M₂ Mφ * dist y₁ y₂ := by
  have hy₁b : y₁ ∈ closedBall 0 r := (mem_closedHalfBall.1 hy₁).1
  have hy₂b : y₂ ∈ closedBall 0 r := (mem_closedHalfBall.1 hy₂).1
  have hy₁R : y₁ ∈ ball 0 c.R := closedBall_subset_ball hr_lt hy₁b
  have hy₂R : y₂ ∈ ball 0 c.R := closedBall_subset_ball hr_lt hy₂b
  have hy₁cl : c.Φ y₁ ∈ closure Ω := (c.mem_closure_iff hy₁R).2 (mem_closedHalfBall.1 hy₁).2
  have hy₂cl : c.Φ y₂ ∈ closure Ω := (c.mem_closure_iff hy₂R).2 (mem_closedHalfBall.1 hy₂).2
  obtain ⟨hΦl, hDΦl, hD2Φl⟩ := chart_Φ_lipschitz_on_closedBall c hr_lt hC2Φ hC3Φ hΦ2 hΦ3 hy₁b hy₂b
  have hL_nn : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
  have hep : ‖ep‖ = 1 := by simp [ep, PiLp.norm_single]
  have heq_ : ‖eq_‖ = 1 := by simp [eq_, PiLp.norm_single]
  have hv_bnd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R,
      ∀ v : EuclideanSpace ℝ (Fin (m + 1)), ‖v‖ = 1 → ‖fderiv ℝ c.Φ y v‖ ≤ c.L :=
    fun y hy v hv ↦ by
      calc _ ≤ ‖fderiv ℝ c.Φ y‖ * ‖v‖ := (fderiv ℝ c.Φ y).le_opNorm v
        _ ≤ c.L := by rw [hv, mul_one]; exact c.norm_fderiv_Φ_le y hy
  have hv_diff : ∀ v : EuclideanSpace ℝ (Fin (m + 1)), ‖v‖ = 1 →
      ‖fderiv ℝ c.Φ y₁ v - fderiv ℝ c.Φ y₂ v‖ ≤ C2Φ * dist y₁ y₂ := fun v hv ↦ by
    have hsub : fderiv ℝ c.Φ y₁ v - fderiv ℝ c.Φ y₂ v =
        (fderiv ℝ c.Φ y₁ - fderiv ℝ c.Φ y₂) v := by simp [sub_apply]
    rw [hsub]
    calc _ ≤ ‖fderiv ℝ c.Φ y₁ - fderiv ℝ c.Φ y₂‖ * ‖v‖ :=
          (fderiv ℝ c.Φ y₁ - fderiv ℝ c.Φ y₂).le_opNorm v
      _ ≤ C2Φ * dist y₁ y₂ := by rw [hv, mul_one]; exact hDΦl
  have h1 := abs_sub_bilin_apply_le (D2φ (c.Φ y₁)) (D2φ (c.Φ y₂))
    (fderiv ℝ c.Φ y₁ ep) (fderiv ℝ c.Φ y₂ ep) (fderiv ℝ c.Φ y₁ eq_) (fderiv ℝ c.Φ y₂ eq_)
  have h1a : ‖D2φ (c.Φ y₁) - D2φ (c.Φ y₂)‖ * ‖fderiv ℝ c.Φ y₁ ep‖ * ‖fderiv ℝ c.Φ y₁ eq_‖ ≤
      Mφ * c.L ^ 3 * dist y₁ y₂ := by
    have ha : ‖D2φ (c.Φ y₁) - D2φ (c.Φ y₂)‖ ≤ Mφ * c.L * dist y₁ y₂ :=
      (hD2φ_l _ hy₁cl _ hy₂cl).trans (by
        calc Mφ * dist (c.Φ y₁) (c.Φ y₂) ≤ Mφ * (c.L * dist y₁ y₂) :=
              mul_le_mul_of_nonneg_left hΦl hMφ
          _ = Mφ * c.L * dist y₁ y₂ := by ring)
    have hb := hv_bnd y₁ hy₁R ep hep; have hc := hv_bnd y₁ hy₁R eq_ heq_
    calc _ ≤ (Mφ * c.L * dist y₁ y₂) * c.L * c.L := by gcongr
      _ = Mφ * c.L ^ 3 * dist y₁ y₂ := by ring
  have h1b : ‖D2φ (c.Φ y₂)‖ * ‖fderiv ℝ c.Φ y₁ ep - fderiv ℝ c.Φ y₂ ep‖ *
      ‖fderiv ℝ c.Φ y₁ eq_‖ ≤ Mφ * c.L * C2Φ * dist y₁ y₂ := by
    have ha := hD2φ_b _ hy₂cl; have hb := hv_diff ep hep; have hc := hv_bnd y₁ hy₁R eq_ heq_
    calc _ ≤ Mφ * (C2Φ * dist y₁ y₂) * c.L := by gcongr
      _ = Mφ * c.L * C2Φ * dist y₁ y₂ := by ring
  have h1c : ‖D2φ (c.Φ y₂)‖ * ‖fderiv ℝ c.Φ y₂ ep‖ *
      ‖fderiv ℝ c.Φ y₁ eq_ - fderiv ℝ c.Φ y₂ eq_‖ ≤ Mφ * c.L * C2Φ * dist y₁ y₂ := by
    have ha := hD2φ_b _ hy₂cl; have hb := hv_bnd y₂ hy₂R ep hep; have hc := hv_diff eq_ heq_
    calc _ ≤ Mφ * c.L * (C2Φ * dist y₁ y₂) := by gcongr
      _ = Mφ * c.L * C2Φ * dist y₁ y₂ := by ring
  have h2 := abs_sub_clm_apply_le (D1u (c.Φ y₁) - D1φ (c.Φ y₁)) (D1u (c.Φ y₂) - D1φ (c.Φ y₂))
    (fderiv ℝ (fderiv ℝ c.Φ) y₁ ep eq_) (fderiv ℝ (fderiv ℝ c.Φ) y₂ ep eq_)
  have h2_L1 : ‖(D1u (c.Φ y₁) - D1φ (c.Φ y₁)) - (D1u (c.Φ y₂) - D1φ (c.Φ y₂))‖ ≤
      (M₂ + Mφ) * c.L * dist y₁ y₂ := by
    have hrew : (D1u (c.Φ y₁) - D1φ (c.Φ y₁)) - (D1u (c.Φ y₂) - D1φ (c.Φ y₂)) =
        (D1u (c.Φ y₁) - D1u (c.Φ y₂)) - (D1φ (c.Φ y₁) - D1φ (c.Φ y₂)) := by abel
    rw [hrew]
    calc _ ≤ ‖D1u (c.Φ y₁) - D1u (c.Φ y₂)‖ + ‖D1φ (c.Φ y₁) - D1φ (c.Φ y₂)‖ := norm_sub_le _ _
      _ ≤ M₂ * dist (c.Φ y₁) (c.Φ y₂) + Mφ * dist (c.Φ y₁) (c.Φ y₂) :=
          add_le_add (hD1u_l _ hy₁cl _ hy₂cl) (hD1φ_l _ hy₁cl _ hy₂cl)
      _ = (M₂ + Mφ) * dist (c.Φ y₁) (c.Φ y₂) := by ring
      _ ≤ (M₂ + Mφ) * (c.L * dist y₁ y₂) :=
          mul_le_mul_of_nonneg_left hΦl (add_nonneg hM₂ hMφ)
      _ = (M₂ + Mφ) * c.L * dist y₁ y₂ := by ring
  have h2_L2 : ‖D1u (c.Φ y₂) - D1φ (c.Φ y₂)‖ ≤ M₂ + Mφ :=
    (norm_sub_le _ _).trans (add_le_add (hD1u_b _ hy₂cl) (hD1φ_b _ hy₂cl))
  have h2_v1 : ‖fderiv ℝ (fderiv ℝ c.Φ) y₁ ep eq_‖ ≤ C2Φ := by
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) y₁ ep‖ * ‖eq_‖ :=
          (fderiv ℝ (fderiv ℝ c.Φ) y₁ ep).le_opNorm eq_
      _ ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) y₁‖ * ‖ep‖ := by
          rw [heq_, mul_one]; exact (fderiv ℝ (fderiv ℝ c.Φ) y₁).le_opNorm ep
      _ ≤ C2Φ := by rw [hep, mul_one]; exact hΦ2 y₁ hy₁b
  have h2_vd : ‖fderiv ℝ (fderiv ℝ c.Φ) y₁ ep eq_ - fderiv ℝ (fderiv ℝ c.Φ) y₂ ep eq_‖ ≤
      C3Φ * dist y₁ y₂ := by
    have hsub : fderiv ℝ (fderiv ℝ c.Φ) y₁ ep eq_ - fderiv ℝ (fderiv ℝ c.Φ) y₂ ep eq_ =
        (fderiv ℝ (fderiv ℝ c.Φ) y₁ - fderiv ℝ (fderiv ℝ c.Φ) y₂) ep eq_ := by simp [sub_apply]
    rw [hsub]
    calc _ ≤ ‖(fderiv ℝ (fderiv ℝ c.Φ) y₁ - fderiv ℝ (fderiv ℝ c.Φ) y₂) ep‖ * ‖eq_‖ :=
          ((fderiv ℝ (fderiv ℝ c.Φ) y₁ - fderiv ℝ (fderiv ℝ c.Φ) y₂) ep).le_opNorm eq_
      _ ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) y₁ - fderiv ℝ (fderiv ℝ c.Φ) y₂‖ * ‖ep‖ := by
          rw [heq_, mul_one]
          exact (fderiv ℝ (fderiv ℝ c.Φ) y₁ - fderiv ℝ (fderiv ℝ c.Φ) y₂).le_opNorm ep
      _ ≤ C3Φ * dist y₁ y₂ := by rw [hep, mul_one]; exact hD2Φl
  have h2a : ‖(D1u (c.Φ y₁) - D1φ (c.Φ y₁)) - (D1u (c.Φ y₂) - D1φ (c.Φ y₂))‖ *
      ‖fderiv ℝ (fderiv ℝ c.Φ) y₁ ep eq_‖ ≤ (M₂ + Mφ) * c.L * C2Φ * dist y₁ y₂ := by
    calc _ ≤ ((M₂ + Mφ) * c.L * dist y₁ y₂) * C2Φ := by gcongr
      _ = (M₂ + Mφ) * c.L * C2Φ * dist y₁ y₂ := by ring
  have h2b : ‖D1u (c.Φ y₂) - D1φ (c.Φ y₂)‖ *
      ‖fderiv ℝ (fderiv ℝ c.Φ) y₁ ep eq_ - fderiv ℝ (fderiv ℝ c.Φ) y₂ ep eq_‖ ≤
      (M₂ + Mφ) * C3Φ * dist y₁ y₂ := by
    calc _ ≤ (M₂ + Mφ) * (C3Φ * dist y₁ y₂) := by gcongr
      _ = (M₂ + Mφ) * C3Φ * dist y₁ y₂ := by ring
  have hsplit : chartRem D1u D1φ D2φ c.Φ y₁ p q - chartRem D1u D1φ D2φ c.Φ y₂ p q =
      (D2φ (c.Φ y₁) (fderiv ℝ c.Φ y₁ ep) (fderiv ℝ c.Φ y₁ eq_) -
        D2φ (c.Φ y₂) (fderiv ℝ c.Φ y₂ ep) (fderiv ℝ c.Φ y₂ eq_)) -
      ((D1u (c.Φ y₁) - D1φ (c.Φ y₁)) (fderiv ℝ (fderiv ℝ c.Φ) y₁ ep eq_) -
        (D1u (c.Φ y₂) - D1φ (c.Φ y₂)) (fderiv ℝ (fderiv ℝ c.Φ) y₂ ep eq_)) := by
    dsimp only [chartRem, ep, eq_]; ring
  rw [hsplit]
  have hab := abs_sub
    (D2φ (c.Φ y₁) (fderiv ℝ c.Φ y₁ ep) (fderiv ℝ c.Φ y₁ eq_) -
      D2φ (c.Φ y₂) (fderiv ℝ c.Φ y₂ ep) (fderiv ℝ c.Φ y₂ eq_))
    ((D1u (c.Φ y₁) - D1φ (c.Φ y₁)) (fderiv ℝ (fderiv ℝ c.Φ) y₁ ep eq_) -
      (D1u (c.Φ y₂) - D1φ (c.Φ y₂)) (fderiv ℝ (fderiv ℝ c.Φ) y₂ ep eq_))
  dsimp only [chartRemLipConst]
  linarith only [hab, h1, h1a, h1b, h1c, h2, h2a, h2b]

/-- Tangential derivative `wp p` and its continuous first derivative `Dwp p` on a flattened chart
half-ball `closedHalfBall 0 0 R_h` (`R_h < c.R`). -/
@[expose] def chartWp {m : ℕ}
    (D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ))
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (p : Fin (m + 1)) (y : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  (D1u (Φ y) - D1φ (Φ y)) (fderiv ℝ Φ y (EuclideanSpace.single p 1))

/-- Continuous extension of `fderiv ℝ (chartWp D1u D1φ c.Φ p)` to `closedHalfBall 0 0 R_h`. -/
@[expose] def chartDwp {m : ℕ}
    (D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ))
    (D2u D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (p : Fin (m + 1)) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  ((D2u (Φ y) - D2φ (Φ y)) (fderiv ℝ Φ y (EuclideanSpace.single p 1))).comp (fderiv ℝ Φ y) +
    (D1u (Φ y) - D1φ (Φ y)).comp (fderiv ℝ (fderiv ℝ Φ) y (EuclideanSpace.single p 1))

theorem extChartHessian_eq_chartDwp_add_rem {m : ℕ}
    (D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ))
    (D2u D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    extChartHessian D2u Φ y p q =
      chartDwp D1u D1φ D2u D2φ Φ p y (EuclideanSpace.single q 1) +
        chartRem D1u D1φ D2φ Φ y p q := by
  simp only [extChartHessian_apply, chartDwp, chartRem, add_apply,
    ContinuousLinearMap.comp_apply, sub_apply]
  ring

/-- Complete package of regularity, vanishing, linear barrier, and normal-derivative trace
properties for `chartWp` and `chartDwp` on `closedHalfBall 0 0 R_h` (`r < R_h < c.R`). -/
theorem chart_wp_properties {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r R_h C2Φ M₂ Mφ : ℝ} (hr_lt : r < R_h) (hRh_lt : R_h < c.R)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    {u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    {D2u D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 4 u Ω)
    (hD1u_c : ContinuousOn D1u (closure Ω)) (hD1u_eq : ∀ x ∈ Ω, D1u x = fderiv ℝ u x)
    (hD2u_c : ContinuousOn D2u (closure Ω)) (hD2u_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x)
    (hD1u_b : ∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₂) (hD2u_b : ∀ x ∈ closure Ω, ‖D2u x‖ ≤ M₂)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 4 φ Ω)
    (hD1φ_c : ContinuousOn D1φ (closure Ω)) (hD1φ_eq : ∀ x ∈ Ω, D1φ x = fderiv ℝ φ x)
    (hD2φ_c : ContinuousOn D2φ (closure Ω)) (hD2φ_eq : ∀ x ∈ Ω, D2φ x = fderiv ℝ (fderiv ℝ φ) x)
    (hD1φ_b : ∀ x ∈ closure Ω, ‖D1φ x‖ ≤ Mφ) (hD2φ_b : ∀ x ∈ closure Ω, ‖D2φ x‖ ≤ Mφ)
    (hbdry : EqOn u φ (frontier Ω))
    {p : Fin (m + 1)} (hp : p ≠ 0) :
    let wp := chartWp D1u D1φ c.Φ p
    let Dwp := chartDwp D1u D1φ D2u D2φ c.Φ p
    ContinuousOn wp (closedHalfBall 0 0 R_h) ∧
    ContDiffOn ℝ 3 wp (halfBall 0 0 R_h) ∧
    (∀ y ∈ halfBall 0 0 R_h, wp y =
      fderiv ℝ (fun w ↦ u (c.Φ w) - φ (c.Φ w)) y (EuclideanSpace.single p 1)) ∧
    ContinuousOn Dwp (closedHalfBall 0 0 R_h) ∧
    (∀ y ∈ halfBall 0 0 R_h, Dwp y = fderiv ℝ wp y) ∧
    (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h, z 0 = 0 → wp z = 0) ∧
    (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h, z 0 = 0 →
      ∀ q : Fin (m + 1), q ≠ 0 → Dwp z (EuclideanSpace.single q 1) = 0) ∧
    (∀ y ∈ closedHalfBall 0 0 r, |wp y| ≤ (M₂ + Mφ) * (c.L ^ 2 + C2Φ) * y 0) ∧
    (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h, z 0 = 0 →
      HasDerivWithinAt (fun t : ℝ ↦ wp (z + t • EuclideanSpace.single 0 1))
        (Dwp z (EuclideanSpace.single 0 1)) (Ici 0) 0) := by
  intro wp Dwp
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  have hep : ‖ep‖ = 1 := by simp [ep, PiLp.norm_single]
  have hopen : IsOpen (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 R_h) :=
    isOpen_halfBall 0 0 R_h
  have hmaps_cl : MapsTo c.Φ (closedHalfBall 0 0 R_h) (closure Ω) := fun y hy ↦
    (c.mem_closure_iff (closedBall_subset_ball hRh_lt (mem_closedHalfBall.1 hy).1)).2
      (mem_closedHalfBall.1 hy).2
  have hmaps_op : MapsTo c.Φ (halfBall 0 0 R_h) Ω := fun y hy ↦
    (c.mem_Ω_iff y (ball_subset_ball hRh_lt.le (mem_halfBall.1 hy).1)).2 (mem_halfBall.1 hy).2
  have hΦ_cont : ContinuousOn c.Φ (closedHalfBall 0 0 R_h) :=
    c.contDiffOn_Φ.continuousOn.mono fun y hy ↦
      closedBall_subset_ball hRh_lt (mem_closedHalfBall.1 hy).1
  have hDΦ_cd : ContDiffOn ℝ 4 (fderiv ℝ c.Φ) (ball 0 c.R) :=
    c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)
  have hD2Φ_cd : ContDiffOn ℝ 3 (fderiv ℝ (fderiv ℝ c.Φ)) (ball 0 c.R) :=
    hDΦ_cd.fderiv_of_isOpen (m := 3) isOpen_ball (by norm_num)
  have hDΦ_cont : ContinuousOn (fderiv ℝ c.Φ) (closedHalfBall 0 0 R_h) :=
    hDΦ_cd.continuousOn.mono fun y hy ↦ closedBall_subset_ball hRh_lt (mem_closedHalfBall.1 hy).1
  have hD2Φ_cont : ContinuousOn (fderiv ℝ (fderiv ℝ c.Φ)) (closedHalfBall 0 0 R_h) :=
    hD2Φ_cd.continuousOn.mono fun y hy ↦ closedBall_subset_ball hRh_lt (mem_closedHalfBall.1 hy).1
  have hΦ4_op : ContDiffOn ℝ 4 c.Φ (halfBall 0 0 R_h) :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono fun y hy ↦
      ball_subset_ball hRh_lt.le (mem_halfBall.1 hy).1
  let h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun w ↦ u (c.Φ w) - φ (c.Φ w)
  let Dh : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
    fun w ↦ (D1u (c.Φ w) - D1φ (c.Φ w)).comp (fderiv ℝ c.Φ w)
  have hh_cont : ContinuousOn h (closedHalfBall 0 0 R_h) :=
    (hu_cont.comp hΦ_cont hmaps_cl).sub (hφ_cont.comp hΦ_cont hmaps_cl)
  have hh_cd : ContDiffOn ℝ 4 h (halfBall 0 0 R_h) :=
    (hu_cd.comp hΦ4_op hmaps_op).sub (hφ_cd.comp hΦ4_op hmaps_op)
  have hD1_diff_c : ContinuousOn (fun y ↦ D1u (c.Φ y) - D1φ (c.Φ y)) (closedHalfBall 0 0 R_h) :=
    (hD1u_c.comp hΦ_cont hmaps_cl).sub (hD1φ_c.comp hΦ_cont hmaps_cl)
  have hD2_diff_c : ContinuousOn (fun y ↦ D2u (c.Φ y) - D2φ (c.Φ y)) (closedHalfBall 0 0 R_h) :=
    (hD2u_c.comp hΦ_cont hmaps_cl).sub (hD2φ_c.comp hΦ_cont hmaps_cl)
  have hDh_cont : ContinuousOn Dh (closedHalfBall 0 0 R_h) :=
    isBoundedBilinearMap_comp.continuous.comp_continuousOn (hD1_diff_c.prodMk hDΦ_cont)
  have hDh_eq : ∀ y ∈ halfBall 0 0 R_h, Dh y = fderiv ℝ h y := fun y hy ↦ by
    have hyΩ : c.Φ y ∈ Ω := hmaps_op hy
    have hΦd := ((hΦ4_op.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have hud := ((hu_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hφd := ((hφ_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hsub_d : HasFDerivAt h ((fderiv ℝ u (c.Φ y) - fderiv ℝ φ (c.Φ y)).comp (fderiv ℝ c.Φ y))
        y := by
      have h1 := (hud.comp y hΦd).sub (hφd.comp y hΦd)
      refine h1.congr_fderiv ?_
      ext v; simp [ContinuousLinearMap.comp_apply, sub_apply]
    rw [hsub_d.fderiv, show Dh y = (fderiv ℝ u (c.Φ y) - fderiv ℝ φ (c.Φ y)).comp (fderiv ℝ c.Φ y)
      from by dsimp [Dh]; rw [hD1u_eq _ hyΩ, hD1φ_eq _ hyΩ]]
  have hh_zero : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h, w 0 = 0 → h w = 0 := by
    intro w hw hw0
    have hwR : w ∈ ball 0 c.R := ball_subset_ball hRh_lt.le hw
    have hw_fr : c.Φ w ∈ frontier Ω := (c.mem_frontier_iff hΩ_open hwR).2 hw0
    dsimp only [h]
    rw [hbdry hw_fr, sub_self]
  have hwp_cont : ContinuousOn wp (closedHalfBall 0 0 R_h) := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ep).continuous.comp_continuousOn hDh_cont
    exact h1.congr fun y _ ↦ rfl
  have hwp_eq : ∀ y ∈ halfBall 0 0 R_h, wp y = fderiv ℝ h y ep := fun y hy ↦ by
    change Dh y ep = fderiv ℝ h y ep; rw [hDh_eq y hy]
  have hwp_cd : ContDiffOn ℝ 3 wp (halfBall 0 0 R_h) := by
    have h1 : ContDiffOn ℝ 3 (fun y ↦ fderiv ℝ h y ep) (halfBall 0 0 R_h) :=
      (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
        (hh_cd.fderiv_of_isOpen (m := 3) hopen (by norm_num))
    exact h1.congr fun y hy ↦ hwp_eq y hy
  have hDwp_cont : ContinuousOn Dwp (closedHalfBall 0 0 R_h) := by
    have hvp : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y ep) (closedHalfBall 0 0 R_h) :=
      (ContinuousLinearMap.apply ℝ _ ep).continuous.comp_continuousOn hDΦ_cont
    have h1 : ContinuousOn (fun y ↦ (D2u (c.Φ y) - D2φ (c.Φ y)) (fderiv ℝ c.Φ y ep))
        (closedHalfBall 0 0 R_h) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn (hD2_diff_c.prodMk hvp)
    have ht1 : ContinuousOn
        (fun y ↦ ((D2u (c.Φ y) - D2φ (c.Φ y)) (fderiv ℝ c.Φ y ep)).comp (fderiv ℝ c.Φ y))
        (closedHalfBall 0 0 R_h) :=
      isBoundedBilinearMap_comp.continuous.comp_continuousOn (h1.prodMk hDΦ_cont)
    have h2 : ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ c.Φ) y ep) (closedHalfBall 0 0 R_h) :=
      (ContinuousLinearMap.apply ℝ _ ep).continuous.comp_continuousOn hD2Φ_cont
    have ht2 : ContinuousOn
        (fun y ↦ (D1u (c.Φ y) - D1φ (c.Φ y)).comp (fderiv ℝ (fderiv ℝ c.Φ) y ep))
        (closedHalfBall 0 0 R_h) :=
      isBoundedBilinearMap_comp.continuous.comp_continuousOn (hD1_diff_c.prodMk h2)
    exact ht1.add ht2
  have hDwp_eq : ∀ y ∈ halfBall 0 0 R_h, Dwp y = fderiv ℝ wp y := fun y hy ↦ by
    have hyΩ : c.Φ y ∈ Ω := hmaps_op hy
    have hΦd := ((hΦ4_op.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have hDΦd := (((hDΦ_cd.mono fun w hw ↦ ball_subset_ball hRh_lt.le (mem_halfBall.1 hw).1
      : ContDiffOn ℝ 4 _ (halfBall 0 0 R_h)).contDiffAt (hopen.mem_nhds hy)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hdu1 := (((hu_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num)).contDiffAt
      (hΩ_open.mem_nhds hyΩ)).differentiableAt (by norm_num)).hasFDerivAt
    have hdφ1 := (((hφ_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num)).contDiffAt
      (hΩ_open.mem_nhds hyΩ)).differentiableAt (by norm_num)).hasFDerivAt
    have hA : HasFDerivAt (fun w ↦ fderiv ℝ u (c.Φ w) - fderiv ℝ φ (c.Φ w))
        ((fderiv ℝ (fderiv ℝ u) (c.Φ y) - fderiv ℝ (fderiv ℝ φ) (c.Φ y)).comp (fderiv ℝ c.Φ y))
        y := by
      have h1 := (hdu1.comp y hΦd).sub (hdφ1.comp y hΦd)
      refine h1.congr_fderiv ?_
      ext v w; simp [ContinuousLinearMap.comp_apply, sub_apply]
    have hg : HasFDerivAt (fun w ↦ fderiv ℝ c.Φ w ep)
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) ep).comp
          (fderiv ℝ (fderiv ℝ c.Φ) y)) y :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) ep).hasFDerivAt.comp y hDΦd
    have hprod := hA.clm_apply hg
    have hev : wp =ᶠ[𝓝 y]
        fun w ↦ (fderiv ℝ u (c.Φ w) - fderiv ℝ φ (c.Φ w)) (fderiv ℝ c.Φ w ep) := by
      filter_upwards [hopen.mem_nhds hy] with w hw
      have hwΩ := hmaps_op hw
      dsimp only [wp, chartWp]
      rw [hD1u_eq _ hwΩ, hD1φ_eq _ hwΩ]
    rw [hev.fderiv_eq, hprod.fderiv]
    ext v
    simp only [Dwp, chartDwp, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply, sub_apply,
      hD1u_eq _ hyΩ, hD1φ_eq _ hyΩ, hD2u_eq _ hyΩ, hD2φ_eq _ hyΩ]
    have hsu := (hu_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).isSymmSndFDerivAt (by norm_num)
    have hsφ := (hφ_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).isSymmSndFDerivAt (by norm_num)
    have hsΦ := (hΦ4_op.contDiffAt (hopen.mem_nhds hy)).isSymmSndFDerivAt (by norm_num)
    rw [hsu.eq (fderiv ℝ c.Φ y ep) (fderiv ℝ c.Φ y v),
      hsφ.eq (fderiv ℝ c.Φ y ep) (fderiv ℝ c.Φ y v), hsΦ.eq ep v]
    ring
  have hwp_zero : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h, z 0 = 0 → wp z = 0 :=
    fun z hz hz0 ↦ halfBall_closure_tangential_deriv_zero hh_cont (hh_cd.of_le (by norm_num))
      hDh_cont hDh_eq hh_zero hz hz0 hp
  have hDwp_zero : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h, z 0 = 0 →
      ∀ q : Fin (m + 1), q ≠ 0 → Dwp z (EuclideanSpace.single q 1) = 0 :=
    fun z hz hz0 q hq ↦ halfBall_closure_tangential_deriv_zero hwp_cont (hwp_cd.of_le (by norm_num))
      hDwp_cont hDwp_eq hwp_zero hz hz0 hq
  have hwp_bar : ∀ y ∈ closedHalfBall 0 0 r, |wp y| ≤ (M₂ + Mφ) * (c.L ^ 2 + C2Φ) * y 0 := by
    intro y hy
    refine halfBall_closure_abs_le_mul_coord (by simp) hr_lt hwp_cont (hwp_cd.of_le (by norm_num))
      hDwp_cont hDwp_eq
      (fun w hw hw0 ↦ hwp_zero w (mem_ball.2 ((mem_closedHalfBall.1 hw).1.trans_lt hr_lt)) hw0)
      (fun w hw ↦ ?_) hy
    have hwb : w ∈ closedBall 0 r := (mem_closedHalfBall.1 hw).1
    have hwR : w ∈ ball 0 c.R := closedBall_subset_ball (hr_lt.trans hRh_lt) hwb
    have hwcl : c.Φ w ∈ closure Ω := (c.mem_closure_iff hwR).2 (mem_closedHalfBall.1 hw).2
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hL_nn : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
    have hDΦ_ep : ‖fderiv ℝ c.Φ w ep‖ ≤ c.L := by
      calc _ ≤ ‖fderiv ℝ c.Φ w‖ * ‖ep‖ := (fderiv ℝ c.Φ w).le_opNorm ep
        _ ≤ c.L := by rw [hep, mul_one]; exact c.norm_fderiv_Φ_le w hwR
    have hDΦ_e0 : ‖fderiv ℝ c.Φ w e₀‖ ≤ c.L := by
      calc _ ≤ ‖fderiv ℝ c.Φ w‖ * ‖e₀‖ := (fderiv ℝ c.Φ w).le_opNorm e₀
        _ ≤ c.L := by rw [he₀, mul_one]; exact c.norm_fderiv_Φ_le w hwR
    have hD2Φ_w : ‖fderiv ℝ (fderiv ℝ c.Φ) w ep e₀‖ ≤ C2Φ := by
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) w ep‖ * ‖e₀‖ :=
            (fderiv ℝ (fderiv ℝ c.Φ) w ep).le_opNorm e₀
        _ ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) w‖ * ‖ep‖ := by
            rw [he₀, mul_one]; exact (fderiv ℝ (fderiv ℝ c.Φ) w).le_opNorm ep
        _ ≤ C2Φ := by rw [hep, mul_one]; exact hΦ2 w hwb
    have hD2_b : ‖D2u (c.Φ w) - D2φ (c.Φ w)‖ ≤ M₂ + Mφ :=
      (norm_sub_le _ _).trans (add_le_add (hD2u_b _ hwcl) (hD2φ_b _ hwcl))
    have hD1_b : ‖D1u (c.Φ w) - D1φ (c.Φ w)‖ ≤ M₂ + Mφ :=
      (norm_sub_le _ _).trans (add_le_add (hD1u_b _ hwcl) (hD1φ_b _ hwcl))
    have hM_nn : 0 ≤ M₂ + Mφ := le_trans (norm_nonneg _) hD1_b
    have ht1 : |(D2u (c.Φ w) - D2φ (c.Φ w)) (fderiv ℝ c.Φ w ep) (fderiv ℝ c.Φ w e₀)| ≤
        (M₂ + Mφ) * c.L ^ 2 := by
      calc _ ≤ ‖(D2u (c.Φ w) - D2φ (c.Φ w)) (fderiv ℝ c.Φ w ep)‖ * ‖fderiv ℝ c.Φ w e₀‖ :=
            by simpa only [Real.norm_eq_abs] using ((D2u (c.Φ w) - D2φ (c.Φ w)) _).le_opNorm _
        _ ≤ (‖D2u (c.Φ w) - D2φ (c.Φ w)‖ * ‖fderiv ℝ c.Φ w ep‖) * ‖fderiv ℝ c.Φ w e₀‖ :=
            mul_le_mul_of_nonneg_right ((D2u (c.Φ w) - D2φ (c.Φ w)).le_opNorm _) (norm_nonneg _)
        _ ≤ ((M₂ + Mφ) * c.L) * c.L := by gcongr
        _ = (M₂ + Mφ) * c.L ^ 2 := by ring
    have ht2 : |(D1u (c.Φ w) - D1φ (c.Φ w)) (fderiv ℝ (fderiv ℝ c.Φ) w ep e₀)| ≤
        (M₂ + Mφ) * C2Φ := by
      calc _ ≤ ‖D1u (c.Φ w) - D1φ (c.Φ w)‖ * ‖fderiv ℝ (fderiv ℝ c.Φ) w ep e₀‖ :=
            by simpa only [Real.norm_eq_abs] using (D1u (c.Φ w) - D1φ (c.Φ w)).le_opNorm _
        _ ≤ (M₂ + Mφ) * C2Φ := mul_le_mul hD1_b hD2Φ_w (norm_nonneg _) hM_nn
    change |((D2u (c.Φ w) - D2φ (c.Φ w)) (fderiv ℝ c.Φ w ep)) (fderiv ℝ c.Φ w e₀) +
      (D1u (c.Φ w) - D1φ (c.Φ w)) (fderiv ℝ (fderiv ℝ c.Φ) w ep e₀)| ≤ _
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (M₂ + Mφ) * c.L ^ 2 + (M₂ + Mφ) * C2Φ := add_le_add ht1 ht2
      _ = (M₂ + Mφ) * (c.L ^ 2 + C2Φ) := by ring
  have hwp_deriv : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h, z 0 = 0 →
      HasDerivWithinAt (fun t : ℝ ↦ wp (z + t • EuclideanSpace.single 0 1))
        (Dwp z (EuclideanSpace.single 0 1)) (Ici 0) 0 :=
    fun z hz hz0 ↦ halfBall_closure_hasDerivWithinAt_normal hwp_cont (hwp_cd.of_le (by norm_num))
      hDwp_cont hDwp_eq hz hz0
  exact ⟨hwp_cont, hwp_cd, hwp_eq, hDwp_cont, hDwp_eq, hwp_zero, hDwp_zero, hwp_bar, hwp_deriv⟩

end ChartDataBounds

end TauCeti.PDE

end
