/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.NormalCone

import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic

/-!
# Fréchet Subdifferential Chain Rule Under Calmness

This module establishes the Fréchet subdifferential chain rule for compositions `I = J ∘ F`
between real normed spaces `X` and `Y` when `J : Y → ℝ` has Fréchet derivative `J'` at `F q` and
`F : X → Y` satisfies metric calmness at `q` (`VariationalAnalysis.IsMapCalmAt`), together with
specializations to locally Lipschitz and Fréchet differentiable maps `F` and a sharp continuous
non-calm radical counterexample on `ℝ`.

## Main definitions

This module introduces no new definitions; it builds on `VariationalAnalysis.LocallyLipschitzAt`,
`VariationalAnalysis.IsMapCalmAt`, and `VariationalAnalysis.frechetSubdiff`.

## Main results

- `PaperLib.VariationalAnalysis.LocallyLipschitzAt.isMapCalmAt`: local Lipschitz continuity
  implies pointwise mapping calmness.
- `PaperLib.VariationalAnalysis.IsMapCalmAt.continuousAt`: pointwise mapping calmness at `q`
  implies continuity at `q`.
- `PaperLib.VariationalAnalysis.mem_frechetSubdiff_comp_iff_scalarized_of_isMapCalmAt`,
  `PaperLib.VariationalAnalysis.frechetSubdiff_comp_eq_scalarized_of_isMapCalmAt`: Fréchet
  subdifferential chain rule under pointwise mapping calmness.
- `PaperLib.VariationalAnalysis.frechetSubdiff_comp_eq_scalarized_of_locallyLipschitzAt`,
  `PaperLib.VariationalAnalysis.frechetSubdiff_comp_eq_scalarized_of_hasFDerivAt`:
  specializations to locally Lipschitz and Fréchet differentiable inner maps.
- `PaperLib.VariationalAnalysis.exists_counterexample_frechetSubdiff_chain_without_calm`: sharp
  continuous non-calm radical counterexample on `ℝ`.

## References

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer-Verlag, Berlin, 1998, DOI: `10.1007/978-3-642-02431-3`.
- B. S. Mordukhovich, *Variational Analysis and Generalized Differentiation I*, Grundlehren der
  mathematischen Wissenschaften 330, Springer, 2006, DOI: `10.1007/3-540-31247-1`.
- A. Ya. Kruger, *On Fréchet Subdifferentials*, Journal of Mathematical Sciences (2003),
  DOI: `10.1023/a:1023673105317`.
- A. D. Ioffe and J. V. Outrata, *On Metric and Calmness Qualification Conditions in
  Subdifferential Calculus*, Set-Valued Analysis (2008), DOI: `10.1007/s11228-008-0076-x`.
- B. S. Mordukhovich and Y. Shao, *Nonsmooth sequential analysis in Asplund spaces*, Transactions
  of the American Mathematical Society (1996), DOI: `10.1090/s0002-9947-96-01543-7`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology

namespace PaperLib.VariationalAnalysis

section Calmness

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Local Lipschitz continuity implies pointwise mapping calmness `IsMapCalmAt`. -/
theorem LocallyLipschitzAt.isMapCalmAt {F : X → Y} {q : X} (hF : LocallyLipschitzAt F q) :
    IsMapCalmAt F q := by
  obtain ⟨K, U, hU, hlip⟩ := hF
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨K, K.coe_nonneg, ε, hε, fun x hx ↦ ?_⟩
  simpa [dist_eq_norm] using hlip.dist_le_mul x (hball hx) q (Metric.mem_ball_self hε |> hball)

/-- Pointwise mapping calmness at `q` implies continuity at `q`. -/
theorem IsMapCalmAt.continuousAt {F : X → Y} {q : X} (hF : IsMapCalmAt F q) :
    ContinuousAt F q := by
  obtain ⟨L, hL, r, hr, hball⟩ := hF
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (L + 1)), lt_min hr (div_pos hε (by positivity)), fun {y} hy ↦ ?_⟩
  have hle : ‖F y - F q‖ ≤ L * ‖y - q‖ :=
    hball y (Metric.mem_ball.mpr (hy.trans_le (min_le_left _ _)))
  rw [dist_eq_norm] at hy ⊢
  have hlt : ‖y - q‖ < ε / (L + 1) := hy.trans_le (min_le_right _ _)
  have hLpos : 0 < L + 1 := by positivity
  calc
    ‖F y - F q‖ ≤ L * ‖y - q‖ := hle
    _ ≤ (L + 1) * ‖y - q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt hLpos
    _ = ε := mul_div_cancel₀ ε hLpos.ne'

end Calmness

section ChainRule

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Fréchet subdifferential chain rule under calmness (membership form)**: if `J : Y → ℝ` has
Fréchet derivative `J'` at `F q` and `F : X → Y` is calm at `q`, then `ξ ∈ frechetSubdiff (J ∘ F) q`
if and only if `ξ ∈ frechetSubdiff (J' ∘ F) q`. -/
theorem mem_frechetSubdiff_comp_iff_scalarized_of_isMapCalmAt {F : X → Y} {J : Y → ℝ}
    {J' : Y →L[ℝ] ℝ} {q : X} {ξ : X →L[ℝ] ℝ}
    (hJ : HasFDerivAt J J' (F q)) (hF : IsMapCalmAt F q) :
    ξ ∈ frechetSubdiff (fun x ↦ (J (F x) : EReal)) q ↔
      ξ ∈ frechetSubdiff (fun x ↦ (J' (F x) : EReal)) q := by
  have hFcont : ContinuousAt F q := IsMapCalmAt.continuousAt hF
  obtain ⟨L, hL, r, hr, hball⟩ := hF
  have hcalm : ∀ᶠ p in 𝓝 q, ‖F p - F q‖ ≤ L * ‖p - q‖ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds q hr) hball
  set L₁ : ℝ := L + 1
  have hL₁ : 0 < L₁ := by positivity
  rw [mem_frechetSubdiff_coe_iff, mem_frechetSubdiff_coe_iff]
  constructor
  · intro h ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hJev := hFcont.tendsto.eventually (hJ.isLittleO.bound (div_pos hε2 hL₁))
    filter_upwards [h (ε / 2) hε2, hcalm, hJev] with p hp hcp hJp
    have herr : J (F p) - J (F q) - J' (F p - F q) ≤ (ε / 2) * ‖p - q‖ := by
      have h1 : J (F p) - J (F q) - J' (F p - F q) ≤ ‖J (F p) - J (F q) - J' (F p - F q)‖ :=
        Real.le_norm_self _
      have h2 : (ε / 2 / L₁) * ‖F p - F q‖ ≤ (ε / 2) * ‖p - q‖ := by
        calc
          (ε / 2 / L₁) * ‖F p - F q‖ ≤ (ε / 2 / L₁) * (L * ‖p - q‖) :=
            mul_le_mul_of_nonneg_left hcp (div_nonneg hε2.le hL₁.le)
          _ ≤ (ε / 2 / L₁) * (L₁ * ‖p - q‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith [show L ≤ L₁ by dsimp [L₁]; linarith])
                (norm_nonneg _)) (div_nonneg hε2.le hL₁.le)
          _ = (ε / 2) * ‖p - q‖ := by field_simp [hL₁.ne']
      exact h1.trans (hJp.trans h2)
    rw [map_sub] at herr
    linarith
  · intro h ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hJev := hFcont.tendsto.eventually (hJ.isLittleO.bound (div_pos hε2 hL₁))
    filter_upwards [h (ε / 2) hε2, hcalm, hJev] with p hp hcp hJp
    have herr : -(J (F p) - J (F q) - J' (F p - F q)) ≤ (ε / 2) * ‖p - q‖ := by
      have h1 : -(J (F p) - J (F q) - J' (F p - F q)) ≤
          ‖J (F p) - J (F q) - J' (F p - F q)‖ :=
        (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
      have h2 : (ε / 2 / L₁) * ‖F p - F q‖ ≤ (ε / 2) * ‖p - q‖ := by
        calc
          (ε / 2 / L₁) * ‖F p - F q‖ ≤ (ε / 2 / L₁) * (L * ‖p - q‖) :=
            mul_le_mul_of_nonneg_left hcp (div_nonneg hε2.le hL₁.le)
          _ ≤ (ε / 2 / L₁) * (L₁ * ‖p - q‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith [show L ≤ L₁ by dsimp [L₁]; linarith])
                (norm_nonneg _)) (div_nonneg hε2.le hL₁.le)
          _ = (ε / 2) * ‖p - q‖ := by field_simp [hL₁.ne']
      exact h1.trans (hJp.trans h2)
    rw [map_sub] at herr
    linarith

/-- **Fréchet subdifferential chain rule under calmness (set equality)**: if `J : Y → ℝ` has
Fréchet derivative `J'` at `F q` and `F : X → Y` is calm at `q`, then
`frechetSubdiff (fun x ↦ (J (F x) : EReal)) q = frechetSubdiff (fun x ↦ (J' (F x) : EReal)) q`. -/
theorem frechetSubdiff_comp_eq_scalarized_of_isMapCalmAt {F : X → Y} {J : Y → ℝ}
    {J' : Y →L[ℝ] ℝ} {q : X} (hJ : HasFDerivAt J J' (F q)) (hF : IsMapCalmAt F q) :
    frechetSubdiff (fun x ↦ (J (F x) : EReal)) q =
      frechetSubdiff (fun x ↦ (J' (F x) : EReal)) q :=
  Set.ext fun _ ↦ mem_frechetSubdiff_comp_iff_scalarized_of_isMapCalmAt hJ hF

/-- **Fréchet subdifferential chain rule for locally Lipschitz maps**: if `J` is Fréchet
differentiable at `F q` with derivative `J'` and `F` is locally Lipschitz at `q`, then
`frechetSubdiff (J ∘ F) q = frechetSubdiff (J' ∘ F) q`. -/
theorem frechetSubdiff_comp_eq_scalarized_of_locallyLipschitzAt {F : X → Y} {J : Y → ℝ}
    {J' : Y →L[ℝ] ℝ} {q : X} (hJ : HasFDerivAt J J' (F q)) (hF : LocallyLipschitzAt F q) :
    frechetSubdiff (fun x ↦ (J (F x) : EReal)) q =
      frechetSubdiff (fun x ↦ (J' (F x) : EReal)) q :=
  frechetSubdiff_comp_eq_scalarized_of_isMapCalmAt hJ (LocallyLipschitzAt.isMapCalmAt hF)

/-- **Fréchet subdifferential chain rule for Fréchet differentiable maps**: if `J` has Fréchet
derivative `J'` at `F q` and `F` has Fréchet derivative `F'` at `q`, then
`frechetSubdiff (J ∘ F) q = frechetSubdiff (J' ∘ F) q`. -/
theorem frechetSubdiff_comp_eq_scalarized_of_hasFDerivAt {F : X → Y} {J : Y → ℝ}
    {J' : Y →L[ℝ] ℝ} {F' : X →L[ℝ] Y} {q : X}
    (hJ : HasFDerivAt J J' (F q)) (hF : HasFDerivAt F F' q) :
    frechetSubdiff (fun x ↦ (J (F x) : EReal)) q =
      frechetSubdiff (fun x ↦ (J' (F x) : EReal)) q :=
  frechetSubdiff_comp_eq_scalarized_of_isMapCalmAt hJ hF.isMapCalmAt

end ChainRule

section Counterexample

/-- **Sharpness counterexample for calmness in the Fréchet subdifferential chain rule**: on `ℝ`,
let `F x = √|x|` (continuous) and `J y = y ^ 2` (`C^∞`, convex, `HasFDerivAt J 0 (F 0)`). Then
`(J ∘ F) x = |x|`, so `1 ∈ ∂_F(J ∘ F)(0)`, whereas `0 ∘ F = 0` has `1 ∉ ∂_F(0 ∘ F)(0) = {0}`. -/
theorem exists_counterexample_frechetSubdiff_chain_without_calm :
    ∃ (F : ℝ → ℝ) (J : ℝ → ℝ) (J' : ℝ →L[ℝ] ℝ),
      Continuous F ∧ ContDiff ℝ ⊤ J ∧ ConvexOn ℝ Set.univ J ∧
      HasFDerivAt J J' (F 0) ∧
      (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∈ frechetSubdiff (fun x ↦ (J (F x) : EReal)) 0 ∧
      (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∉ frechetSubdiff (fun x ↦ (J' (F x) : EReal)) 0 := by
  let F : ℝ → ℝ := fun x ↦ Real.sqrt |x|
  let J : ℝ → ℝ := fun y ↦ y ^ 2
  have hJ_contDiff : ContDiff ℝ ⊤ J := by
    change ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2)
    fun_prop
  have hJ_conv : ConvexOn ℝ Set.univ J := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [J, smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  refine ⟨F, J, 0, Real.continuous_sqrt.comp continuous_abs, hJ_contDiff, hJ_conv, ?_, ?_, ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0]
    simp only [J, zero_add, zero_pow two_ne_zero, sub_zero, zero_apply]
    have hsq : (fun h : ℝ ↦ h ^ 2) =o[𝓝 0] (fun h : ℝ ↦ h) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
      exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
    exact hsq
  · rw [mem_frechetSubdiff_coe_iff]
    intro ε hε
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hcomp : J (F p) = |p| := Real.sq_sqrt (abs_nonneg p)
    have h0 : J (F 0) = 0 := by simp [F, J]
    rw [hcomp, h0]
    simp only [sub_zero, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, one_mul, Real.norm_eq_abs, zero_add]
    linarith [le_abs_self p, mul_nonneg hε.le (abs_nonneg p)]
  · have hzero : (fun x : ℝ ↦ ((0 : ℝ →L[ℝ] ℝ) (F x) : EReal)) = fun _ : ℝ ↦ ((0 : ℝ) : EReal) :=
      funext fun _ ↦ rfl
    rw [hzero, (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).frechetSubdiff_coe_eq_singleton,
      Set.mem_singleton_iff]
    intro h
    have h1 := DFunLike.congr_fun h (1 : ℝ)
    simp at h1

end Counterexample

end PaperLib.VariationalAnalysis
