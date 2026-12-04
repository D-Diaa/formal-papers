/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.DuhamelHeat

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trace-Class Duhamel Differentiation along Bounded Perturbations

Constructs the canonical perturbation path `heatS`, `diracHeatS`, `sqHeatS`, `duhamelIntegrand`,
and `rawHeatChainSlot` along `perturbDirac D V s = D + s V`, establishing:

* Operator-norm `HasDerivAt` and joint continuity for `heatS` and `diracHeatS`;
* Uniform nuclear-norm bounds on `|s| ≤ 2` (so `[0, 1]` is strictly interior);
* Three-thirds trace-class differentiation `hasDerivAt_hilbertTrace_mul_heatS`;
* Inductive noncommutative chain differentiation `hasDerivAt_hilbertTrace_mul_rawHeatChainS`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder

namespace TauCeti
namespace ConnesMoscovici

section TraceDuhamel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 4. Canonical Path `heatS`, `diracHeatS`, `sqHeatS` & Trace Differentiation -/

/-- Chosen eigenbasis index type of `perturbDirac D V s`. -/
def perturbIdx {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) : Type :=
  (exists_eigenbasis_perturbDirac hD hcomp hV s).choose

/-- Chosen orthonormal eigenbasis of `perturbDirac D V s`. -/
def perturbBasis {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    HilbertBasis (perturbIdx hD hcomp hV s) ℂ H :=
  (exists_eigenbasis_perturbDirac hD hcomp hV s).choose_spec.choose

/-- Chosen eigenvalue sequence of `perturbDirac D V s`. -/
def perturbEig {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    perturbIdx hD hcomp hV s → ℝ :=
  (exists_eigenbasis_perturbDirac hD hcomp hV s).choose_spec.choose_spec.choose

/-- Eigenvalue equation for `(perturbBasis, perturbEig)` along `perturbDirac D V s`. -/
theorem perturbEig_spec {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) (j : perturbIdx hD hcomp hV s) :
    ∃ hj : perturbBasis hD hcomp hV s j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨perturbBasis hD hcomp hV s j, hj⟩ =
        (perturbEig hD hcomp hV s j : ℂ) • perturbBasis hD hcomp hV s j :=
  (exists_eigenbasis_perturbDirac hD hcomp hV s).choose_spec.choose_spec.choose_spec j

/-- Canonical heat operator `e^{-u D_s²}` along `D_s = perturbDirac D V s`. -/
def heatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s u : ℝ) : H →L[ℂ] H :=
  heatOp (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) u

/-- Canonical Dirac heat operator `D_s e^{-u D_s²}` along `D_s = perturbDirac D V s`. -/
def diracHeatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s u : ℝ) : H →L[ℂ] H :=
  diracHeat (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) u

/-- Canonical quadratic heat operator `|D_s|² e^{-u D_s²}` along `D_s = perturbDirac D V s`. -/
def sqHeatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s u : ℝ) : H →L[ℂ] H :=
  absDiracPowHeat (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) 2 u

/-- Operator-valued Duhamel integrand `DH_s(v) V H_s(u - v) + H_s(v) V DH_s(u - v)`. -/
def duhamelIntegrand {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s u v : ℝ) : H →L[ℂ] H :=
  diracHeatS hD hcomp hV s v * V * heatS hD hcomp hV s (u - v) +
    heatS hD hcomp hV s v * V * diracHeatS hD hcomp hV s (u - v)

@[simp] theorem heatS_zero_time {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    heatS hD hcomp hV s 0 = 1 :=
  heatOp_zero _ _

theorem heatS_eq_heatOp {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    (b' : HilbertBasis κ ℂ H) (lam' : κ → ℝ)
    (heig' : ∀ j, ∃ hj : b' j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨b' j, hj⟩ = (lam' j : ℂ) • b' j)
    {u : ℝ} (hu : 0 ≤ u) :
    heatS hD hcomp hV s u = heatOp b' lam' u :=
  heatOp_eq_of_same_dirac (isSelfAdjoint_perturbDirac hD hV s) _ _
    (perturbEig_spec hD hcomp hV s) b' lam' heig' hu

theorem diracHeatS_eq_diracHeat {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    (b' : HilbertBasis κ ℂ H) (lam' : κ → ℝ)
    (heig' : ∀ j, ∃ hj : b' j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨b' j, hj⟩ = (lam' j : ℂ) • b' j)
    {u : ℝ} (hu : 0 < u) :
    diracHeatS hD hcomp hV s u = diracHeat b' lam' u :=
  diracHeat_eq_of_same_dirac (isSelfAdjoint_perturbDirac hD hV s) _ _
    (perturbEig_spec hD hcomp hV s) b' lam' heig' hu

omit [CompleteSpace H] in
private lemma perturbDirac_eq_vadd {D : H →ₗ.[ℂ] H} (V : H →L[ℂ] H) (s r : ℝ) :
    perturbDirac D V r = ((((r - s) • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ perturbDirac D V s) := by
  refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
  simp only [perturbDirac_def, LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe,
    smul_apply, sub_smul, sub_apply]
  abel

theorem norm_heatS_sub_le {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s r : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖heatS hD hcomp hV r u - heatS hD hcomp hV s u‖ ≤
      8 * Real.sqrt u * ‖V‖ * |r - s| := by
  have heq := perturbDirac_eq_vadd (D := D) V s r
  have hD₁ := isSelfAdjoint_perturbDirac hD hV s
  have hD₂ : IsSelfAdjoint ((((r - s) • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ perturbDirac D V s) := by
    rw [← heq]; exact isSelfAdjoint_perturbDirac hD hV r
  have heig₂ : ∀ j, ∃ hj : perturbBasis hD hcomp hV r j ∈
      ((((r - s) • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ perturbDirac D V s).domain,
      ((((r - s) • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ perturbDirac D V s)
        ⟨perturbBasis hD hcomp hV r j, hj⟩ =
      (perturbEig hD hcomp hV r j : ℂ) • perturbBasis hD hcomp hV r j := by
    rw [← heq]; exact perturbEig_spec hD hcomp hV r
  have h := norm_heatOp_sub_le_of_perturb hD₁ ((r - s) • V) hD₂ _ _
    (perturbEig_spec hD hcomp hV s) _ _ heig₂ hu
  rw [norm_smul, Real.norm_eq_abs] at h
  calc ‖heatS hD hcomp hV r u - heatS hD hcomp hV s u‖
      ≤ 8 * Real.sqrt u * (|r - s| * ‖V‖) := h
    _ = 8 * Real.sqrt u * ‖V‖ * |r - s| := by ring

theorem norm_diracHeatS_sub_le {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s r : ℝ)
    {w : ℝ} (hw : 0 < w) :
    ‖diracHeatS hD hcomp hV r w - diracHeatS hD hcomp hV s w‖ ≤ 21 * ‖V‖ * |r - s| := by
  have heq := perturbDirac_eq_vadd (D := D) V s r
  have hD₁ := isSelfAdjoint_perturbDirac hD hV s
  have hD₂ : IsSelfAdjoint ((((r - s) • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ perturbDirac D V s) := by
    rw [← heq]; exact isSelfAdjoint_perturbDirac hD hV r
  have heig₂ : ∀ j, ∃ hj : perturbBasis hD hcomp hV r j ∈
      ((((r - s) • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ perturbDirac D V s).domain,
      ((((r - s) • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ perturbDirac D V s)
        ⟨perturbBasis hD hcomp hV r j, hj⟩ =
      (perturbEig hD hcomp hV r j : ℂ) • perturbBasis hD hcomp hV r j := by
    rw [← heq]; exact perturbEig_spec hD hcomp hV r
  have h := norm_diracHeat_sub_le_of_perturb hD₁ ((r - s) • V) hD₂ _ _
    (perturbEig_spec hD hcomp hV s) _ _ heig₂ hw
  rw [norm_smul, Real.norm_eq_abs] at h
  calc ‖diracHeatS hD hcomp hV r w - diracHeatS hD hcomp hV s w‖
      ≤ 21 * (|r - s| * ‖V‖) := h
    _ = 21 * ‖V‖ * |r - s| := by ring

/-- **Operator-norm `HasDerivAt` for `s ↦ heatS s u`** on all of `ℝ` for every `u > 0`. -/
theorem hasDerivAt_heatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun r ↦ heatS hD hcomp hV r u)
      (-(∫ v in (0 : ℝ)..u, duhamelIntegrand hD hcomp hV s u v)) s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set C : ℝ := 53 * u * ‖V‖ ^ 2
  have hC0 : 0 ≤ C := by positivity
  have hδ : 0 < ε / (C + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have heq := perturbDirac_eq_vadd (D := D) V s (s + h)
  rw [add_sub_cancel_left] at heq
  have hD₁ := isSelfAdjoint_perturbDirac hD hV s
  have hD₂ : IsSelfAdjoint (((h • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ perturbDirac D V s) := by
    rw [← heq]; exact isSelfAdjoint_perturbDirac hD hV (s + h)
  have heig₂ : ∀ j, ∃ hj : perturbBasis hD hcomp hV (s + h) j ∈
      (((h • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ perturbDirac D V s).domain,
      (((h • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ perturbDirac D V s)
        ⟨perturbBasis hD hcomp hV (s + h) j, hj⟩ =
      (perturbEig hD hcomp hV (s + h) j : ℂ) • perturbBasis hD hcomp hV (s + h) j := by
    rw [← heq]; exact perturbEig_spec hD hcomp hV (s + h)
  have hbd := norm_heatOp_sub_add_duhamel_le_of_perturb hD₁ (h • V) hD₂ _ _
    (perturbEig_spec hD hcomp hV s) _ _ heig₂ hu
  have hint_eq : (∫ v in (0 : ℝ)..u,
      (diracHeatS hD hcomp hV s v * (h • V) * heatS hD hcomp hV s (u - v) +
        heatS hD hcomp hV s v * (h • V) * diracHeatS hD hcomp hV s (u - v))) =
      h • ∫ v in (0 : ℝ)..u, duhamelIntegrand hD hcomp hV s u v := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    dsimp only [duhamelIntegrand]
    simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  change ‖heatS hD hcomp hV (s + h) u - heatS hD hcomp hV s u -
      h • -(∫ v in (0 : ℝ)..u, duhamelIntegrand hD hcomp hV s u v)‖ ≤ ε * ‖h‖
  rw [smul_neg, sub_neg_eq_add, ← hint_eq, Real.norm_eq_abs]
  have hnorm_hV : ‖h • V‖ ^ 2 = h ^ 2 * ‖V‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hCh : C * |h| ≤ ε := by
    have h1 : |h| * (C + 1) < ε := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hh
    nlinarith [abs_nonneg h]
  calc ‖heatS hD hcomp hV (s + h) u - heatS hD hcomp hV s u +
        ∫ v in (0 : ℝ)..u,
          (diracHeatS hD hcomp hV s v * (h • V) * heatS hD hcomp hV s (u - v) +
            heatS hD hcomp hV s v * (h • V) * diracHeatS hD hcomp hV s (u - v))‖
      ≤ 53 * u * ‖h • V‖ ^ 2 := hbd
    _ = C * |h| * |h| := by rw [hnorm_hV, ← sq_abs h]; dsimp only [C]; ring
    _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hCh (abs_nonneg h)

/-- Joint continuity of `(s, u) ↦ heatS s u` on `ℝ × (0, ∞)` in operator norm. -/
theorem continuousOn_heatS_prod {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) :
    ContinuousOn (fun p : ℝ × ℝ ↦ heatS hD hcomp hV p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  intro ⟨s₀, u₀⟩ hp₀
  have hu₀ : 0 < u₀ := hp₀.2
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_u := (hasDerivAt_heatOp (perturbBasis hD hcomp hV s₀)
    (perturbEig hD hcomp hV s₀) hu₀).continuousAt
  have hnhds_u := hcont_u.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hM : 0 < 8 * Real.sqrt (u₀ + 1) * ‖V‖ + 1 := by positivity
  have h2M : 0 < 2 * (8 * Real.sqrt (u₀ + 1) * ‖V‖ + 1) := by positivity
  have hnhds_s : Set.Ioo (s₀ - ε / (2 * (8 * Real.sqrt (u₀ + 1) * ‖V‖ + 1)))
      (s₀ + ε / (2 * (8 * Real.sqrt (u₀ + 1) * ‖V‖ + 1))) ∈ 𝓝 s₀ :=
    Ioo_mem_nhds (by linarith [div_pos hε h2M]) (by linarith [div_pos hε h2M])
  have hnhds_u2 : Set.Ioo (0 : ℝ) (u₀ + 1) ∈ 𝓝 u₀ := Ioo_mem_nhds hu₀ (by linarith)
  have hmem : Set.Ioo (s₀ - ε / (2 * (8 * Real.sqrt (u₀ + 1) * ‖V‖ + 1)))
      (s₀ + ε / (2 * (8 * Real.sqrt (u₀ + 1) * ‖V‖ + 1))) ×ˢ
      ((fun u ↦ heatS hD hcomp hV s₀ u) ⁻¹' Metric.ball (heatS hD hcomp hV s₀ u₀) (ε / 2) ∩
        Set.Ioo (0 : ℝ) (u₀ + 1)) ∈ 𝓝 (s₀, u₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hnhds_s (Filter.inter_mem hnhds_u hnhds_u2)
  filter_upwards [nhdsWithin_le_nhds hmem] with ⟨s, u⟩ ⟨hs, hu1, hu2⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hu1 ⊢
  have hlip := norm_heatS_sub_le hD hcomp hV s₀ s hu2.1
  have hsq : Real.sqrt u ≤ Real.sqrt (u₀ + 1) := Real.sqrt_le_sqrt hu2.2.le
  have hs_abs : |s - s₀| < ε / (2 * (8 * Real.sqrt (u₀ + 1) * ‖V‖ + 1)) :=
    abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hterm1 : ‖heatS hD hcomp hV s u - heatS hD hcomp hV s₀ u‖ < ε / 2 := by
    have hle : 8 * Real.sqrt u * ‖V‖ * |s - s₀| ≤
        (8 * Real.sqrt (u₀ + 1) * ‖V‖ + 1) * |s - s₀| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      nlinarith [norm_nonneg V]
    have hlt : (8 * Real.sqrt (u₀ + 1) * ‖V‖ + 1) * |s - s₀| < ε / 2 := by
      have h1 := (lt_div_iff₀ h2M).mp hs_abs
      linarith
    exact lt_of_le_of_lt (hlip.trans hle) hlt
  have hsplit : heatS hD hcomp hV s u - heatS hD hcomp hV s₀ u₀ =
      (heatS hD hcomp hV s u - heatS hD hcomp hV s₀ u) +
        (heatS hD hcomp hV s₀ u - heatS hD hcomp hV s₀ u₀) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Joint continuity of `(s, u) ↦ diracHeatS s u` on `ℝ × (0, ∞)` in operator norm. -/
theorem continuousOn_diracHeatS_prod {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) :
    ContinuousOn (fun p : ℝ × ℝ ↦ diracHeatS hD hcomp hV p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  intro ⟨s₀, u₀⟩ hp₀
  have hu₀ : 0 < u₀ := hp₀.2
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_u := (hasDerivAt_diracHeat (perturbBasis hD hcomp hV s₀)
    (perturbEig hD hcomp hV s₀) hu₀).continuousAt
  have hnhds_u := hcont_u.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hnhds_s : Set.Ioo (s₀ - ε / (2 * (21 * ‖V‖ + 1)))
      (s₀ + ε / (2 * (21 * ‖V‖ + 1))) ∈ 𝓝 s₀ :=
    Ioo_mem_nhds (by linarith [div_pos hε (by positivity : 0 < 2 * (21 * ‖V‖ + 1))])
      (by linarith [div_pos hε (by positivity : 0 < 2 * (21 * ‖V‖ + 1))])
  have hnhds_u2 : Set.Ioi (0 : ℝ) ∈ 𝓝 u₀ := Ioi_mem_nhds hu₀
  have hmem : Set.Ioo (s₀ - ε / (2 * (21 * ‖V‖ + 1)))
      (s₀ + ε / (2 * (21 * ‖V‖ + 1))) ×ˢ
      ((fun u ↦ diracHeatS hD hcomp hV s₀ u) ⁻¹'
          Metric.ball (diracHeatS hD hcomp hV s₀ u₀) (ε / 2) ∩
        Set.Ioi (0 : ℝ)) ∈ 𝓝 (s₀, u₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hnhds_s (Filter.inter_mem hnhds_u hnhds_u2)
  filter_upwards [nhdsWithin_le_nhds hmem] with ⟨s, u⟩ ⟨hs, hu1, hu2⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hu1 ⊢
  have hlip := norm_diracHeatS_sub_le hD hcomp hV s₀ s hu2
  have hs_abs : |s - s₀| < ε / (2 * (21 * ‖V‖ + 1)) :=
    abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hterm1 : ‖diracHeatS hD hcomp hV s u - diracHeatS hD hcomp hV s₀ u‖ < ε / 2 := by
    have hlt : (21 * ‖V‖ + 1) * |s - s₀| < ε / 2 := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * (21 * ‖V‖ + 1))).mp hs_abs
      linarith
    exact lt_of_le_of_lt hlip (by nlinarith [abs_nonneg (s - s₀)])
  have hsplit : diracHeatS hD hcomp hV s u - diracHeatS hD hcomp hV s₀ u₀ =
      (diracHeatS hD hcomp hV s u - diracHeatS hD hcomp hV s₀ u) +
        (diracHeatS hD hcomp hV s₀ u - diracHeatS hD hcomp hV s₀ u₀) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Uniform nuclear-norm bound for `heatS` on `|s| ≤ 2` (so `[0, 1]` is strictly interior). -/
theorem uniform_nuclearENorm_heatS_two {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s : ℝ} (hs : |s| ≤ 2) {u : ℝ} (hu : 0 < u) :
    let q₀ : ℝ := s₀ / 2 + 1
    let B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
        ((2 + 2 * ‖(2 : ℝ) • V‖ ^ 2) * 2) ^ (s₀ / 2))
    IsTraceClass (heatS hD hcomp hV s u) ∧
    (heatS hD hcomp hV s u).nuclearENorm.toReal ≤
      (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp u * u ^ (-q₀) := by
  have hs2 : |s / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpeq : perturbDirac D ((2 : ℝ) • V) (s / 2) = perturbDirac D V s := by
    refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
    simp only [perturbDirac_def, LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe,
      smul_apply, smul_smul]
    ring_nf
  have heig' : ∀ j, ∃ hj : perturbBasis hD hcomp hV s j ∈
      (perturbDirac D ((2 : ℝ) • V) (s / 2)).domain,
      perturbDirac D ((2 : ℝ) • V) (s / 2) ⟨perturbBasis hD hcomp hV s j, hj⟩ =
        (perturbEig hD hcomp hV s j : ℂ) • perturbBasis hD hcomp hV s j := by
    rw [hpeq]; exact perturbEig_spec hD hcomp hV s
  exact uniform_nuclearENorm_heatOp_perturbDirac hD b₀ lam₀ heig₀ hfin hs₀ hsumm hs2 _ _ heig' hu

/-- Uniform nuclear-norm bound for `diracHeatS` on `|s| ≤ 2`. -/
theorem uniform_nuclearENorm_diracHeatS_two {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s : ℝ} (hs : |s| ≤ 2) {u : ℝ} (hu : 0 < u) :
    let q₁ : ℝ := s₀ / 2 + 1 + 1 / 2
    let B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
        ((2 + 2 * ‖(2 : ℝ) • V‖ ^ 2) * 2) ^ (s₀ / 2))
    IsTraceClass (diracHeatS hD hcomp hV s u) ∧
    (diracHeatS hD hcomp hV s u).nuclearENorm.toReal ≤
      (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp u * u ^ (-q₁) := by
  have hs2 : |s / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpeq : perturbDirac D ((2 : ℝ) • V) (s / 2) = perturbDirac D V s := by
    refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
    simp only [perturbDirac_def, LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe,
      smul_apply, smul_smul]
    ring_nf
  have heig' : ∀ j, ∃ hj : perturbBasis hD hcomp hV s j ∈
      (perturbDirac D ((2 : ℝ) • V) (s / 2)).domain,
      perturbDirac D ((2 : ℝ) • V) (s / 2) ⟨perturbBasis hD hcomp hV s j, hj⟩ =
        (perturbEig hD hcomp hV s j : ℂ) • perturbBasis hD hcomp hV s j := by
    rw [hpeq]; exact perturbEig_spec hD hcomp hV s
  exact uniform_nuclearENorm_diracHeat_perturbDirac hD b₀ lam₀ heig₀ hfin hs₀ hsumm hs2 _ _ heig' hu

private def traceSandwichCLM (L R : H →L[ℂ] H) (hLR : IsTraceClass L ∨ IsTraceClass R) :
    (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ hilbertTrace (L * X * R)
      map_add' := fun X Y ↦ by
        have htc : ∀ Z, IsTraceClass (L * Z * R) := fun Z ↦ by
          rcases hLR with hL | hR
          · exact isTraceClass_mul_right (isTraceClass_mul_right hL Z) R
          · rw [mul_assoc]; exact isTraceClass_mul_left L (isTraceClass_mul_left Z hR)
        rw [mul_add, add_mul, hilbertTrace_add (htc X) (htc Y)]
      map_smul' := fun c X ↦ by
        simp [hilbertTrace_smul] }
    (L.nuclearENorm.toReal * ‖R‖ + ‖L‖ * R.nuclearENorm.toReal)
    fun X ↦ by
      have h1le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      rcases hLR with hL | hR
      · have htc : IsTraceClass (L * X * R) :=
          isTraceClass_mul_right (isTraceClass_mul_right hL X) R
        have h1 := norm_hilbertTrace_le htc
        have h2 := nuclearENorm_toReal_mul_le 1 L (X * R) hL
        rw [one_mul, ← mul_assoc] at h2
        have h2' : (L * X * R).nuclearENorm.toReal ≤ L.nuclearENorm.toReal * ‖X * R‖ := by
          calc (L * X * R).nuclearENorm.toReal
              ≤ ‖(1 : H →L[ℂ] H)‖ * L.nuclearENorm.toReal * ‖X * R‖ := h2
            _ ≤ 1 * L.nuclearENorm.toReal * ‖X * R‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1le ENNReal.toReal_nonneg) (norm_nonneg _)
            _ = L.nuclearENorm.toReal * ‖X * R‖ := by ring
        calc ‖hilbertTrace (L * X * R)‖
            ≤ L.nuclearENorm.toReal * ‖X * R‖ := h1.trans h2'
          _ ≤ L.nuclearENorm.toReal * (‖X‖ * ‖R‖) :=
              mul_le_mul_of_nonneg_left (norm_mul_le X R) ENNReal.toReal_nonneg
          _ ≤ (L.nuclearENorm.toReal * ‖R‖ + ‖L‖ * R.nuclearENorm.toReal) * ‖X‖ := by
              have hnn : 0 ≤ ‖L‖ * R.nuclearENorm.toReal * ‖X‖ := by
                have := ENNReal.toReal_nonneg (a := R.nuclearENorm)
                positivity
              linarith
      · have htc : IsTraceClass (L * X * R) := by
          rw [mul_assoc]; exact isTraceClass_mul_left L (isTraceClass_mul_left X hR)
        have h1 := norm_hilbertTrace_le htc
        have h2 := nuclearENorm_toReal_mul_le (L * X) R 1 hR
        rw [mul_one] at h2
        have h2' : (L * X * R).nuclearENorm.toReal ≤ ‖L * X‖ * R.nuclearENorm.toReal := by
          calc (L * X * R).nuclearENorm.toReal
              ≤ ‖L * X‖ * R.nuclearENorm.toReal * ‖(1 : H →L[ℂ] H)‖ := h2
            _ ≤ ‖L * X‖ * R.nuclearENorm.toReal * 1 :=
                mul_le_mul_of_nonneg_left h1le
                  (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
            _ = ‖L * X‖ * R.nuclearENorm.toReal := mul_one _
        calc ‖hilbertTrace (L * X * R)‖
            ≤ ‖L * X‖ * R.nuclearENorm.toReal := h1.trans h2'
          _ ≤ (‖L‖ * ‖X‖) * R.nuclearENorm.toReal :=
              mul_le_mul_of_nonneg_right (norm_mul_le L X) ENNReal.toReal_nonneg
          _ ≤ (L.nuclearENorm.toReal * ‖R‖ + ‖L‖ * R.nuclearENorm.toReal) * ‖X‖ := by
              have hnn : 0 ≤ L.nuclearENorm.toReal * ‖R‖ * ‖X‖ := by
                have := ENNReal.toReal_nonneg (a := L.nuclearENorm)
                positivity
              linarith

private lemma traceSandwichCLM_apply (L R : H →L[ℂ] H) (hLR : IsTraceClass L ∨ IsTraceClass R)
    (X : H →L[ℂ] H) :
    traceSandwichCLM L R hLR X = hilbertTrace (L * X * R) := rfl

private lemma duhamelIntegrand_shift_left {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V)
    (s a v : ℝ) {u : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    heatS hD hcomp hV s a * duhamelIntegrand hD hcomp hV s u v =
      duhamelIntegrand hD hcomp hV s (a + u) (a + v) := by
  dsimp only [duhamelIntegrand, heatS, diracHeatS]
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    heatOp_mul_diracHeat _ _ ha hv, heatOp_mul_heatOp _ _ ha hv.le,
    show a + u - (a + v) = u - v by ring]

private lemma duhamelIntegrand_shift_right {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V)
    (s a v : ℝ) {u : ℝ} (ha : 0 ≤ a) (hva : v < u) :
    duhamelIntegrand hD hcomp hV s u v * heatS hD hcomp hV s a =
      duhamelIntegrand hD hcomp hV s (u + a) v := by
  dsimp only [duhamelIntegrand, heatS, diracHeatS]
  have huv : 0 < u - v := sub_pos.mpr hva
  rw [add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    heatOp_mul_heatOp _ _ huv.le ha, diracHeat_mul_heatOp _ _ huv ha,
    show u - v + a = u + a - v by ring]
  simp only [mul_assoc]

/-- **Three-thirds trace-class Duhamel differentiation** for `r ↦ hilbertTrace (A * heatS r u)`
at any `s ∈ (-2, 2)` and `u > 0`. -/
theorem hasDerivAt_hilbertTrace_mul_heatS {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (A : H →L[ℂ] H)
    {s : ℝ} (hs : |s| < 2) {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (fun v ↦ hilbertTrace (A * duhamelIntegrand hD hcomp hV s u v))
        volume 0 u ∧
      HasDerivAt (fun r ↦ hilbertTrace (A * heatS hD hcomp hV r u))
        (-(∫ v in (0 : ℝ)..u, hilbertTrace (A * duhamelIntegrand hD hcomp hV s u v))) s := by
  set a : ℝ := u / 3
  have ha : 0 < a := by positivity
  have ha3 : a + a + a = u := by dsimp [a]; ring
  set H₀ : H →L[ℂ] H := heatS hD hcomp hV s a
  have hH₀_tc : IsTraceClass H₀ :=
    (uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs.le ha).1
  have hH₂_tc : IsTraceClass (H₀ * H₀) := isTraceClass_mul_left H₀ hH₀_tc
  let Φ₁ : (H →L[ℂ] H) →L[ℂ] ℂ :=
    traceSandwichCLM (A * (H₀ * H₀)) 1 (Or.inl (isTraceClass_mul_left A hH₂_tc))
  let Φ₂ : (H →L[ℂ] H) →L[ℂ] ℂ :=
    traceSandwichCLM (A * H₀) H₀ (Or.inr hH₀_tc)
  let Φ₃ : (H →L[ℂ] H) →L[ℂ] ℂ :=
    traceSandwichCLM A (H₀ * H₀) (Or.inr hH₂_tc)
  let Φ : (H →L[ℂ] H) →L[ℂ] ℂ := Φ₁ + Φ₂ + Φ₃
  have hint_op : IntervalIntegrable (duhamelIntegrand hD hcomp hV s a) volume 0 a :=
    intervalIntegrable_duhamel_op _ _ V ha
  have hΦ₁_int : IntervalIntegrable (fun v ↦ Φ₁ (duhamelIntegrand hD hcomp hV s a v)) volume 0 a :=
    ⟨Φ₁.integrable_comp hint_op.1, Φ₁.integrable_comp hint_op.2⟩
  have hΦ₂_int : IntervalIntegrable (fun v ↦ Φ₂ (duhamelIntegrand hD hcomp hV s a v)) volume 0 a :=
    ⟨Φ₂.integrable_comp hint_op.1, Φ₂.integrable_comp hint_op.2⟩
  have hΦ₃_int : IntervalIntegrable (fun v ↦ Φ₃ (duhamelIntegrand hD hcomp hV s a v)) volume 0 a :=
    ⟨Φ₃.integrable_comp hint_op.1, Φ₃.integrable_comp hint_op.2⟩
  let f : ℝ → ℂ := fun v ↦ hilbertTrace (A * duhamelIntegrand hD hcomp hV s u v)
  have hf_eq1 : Set.EqOn (fun v ↦ Φ₁ (duhamelIntegrand hD hcomp hV s a v))
      (fun v ↦ f (2 * a + v)) (Set.Ioo 0 a) := by
    intro v hv
    simp only [Φ₁, traceSandwichCLM_apply, mul_one, f]
    congr 1
    rw [mul_assoc, mul_assoc, duhamelIntegrand_shift_left hD hcomp hV s a v ha.le hv.1,
      duhamelIntegrand_shift_left hD hcomp hV s a (a + v) ha.le (by linarith [hv.1])]
    have h1 : a + (a + a) = u := by linarith [ha3]
    have h2 : a + (a + v) = 2 * a + v := by ring
    rw [h1, h2]
  have hf_eq2 : Set.EqOn (fun v ↦ Φ₂ (duhamelIntegrand hD hcomp hV s a v))
      (fun v ↦ f (a + v)) (Set.Ioo 0 a) := by
    intro v hv
    simp only [Φ₂, traceSandwichCLM_apply, f]
    congr 1
    rw [mul_assoc (A * H₀), duhamelIntegrand_shift_right hD hcomp hV s a v ha.le hv.2,
      mul_assoc A, duhamelIntegrand_shift_left hD hcomp hV s a v ha.le hv.1,
      show a + (a + a) = u by linarith [ha3]]
  have hf_eq3 : Set.EqOn (fun v ↦ Φ₃ (duhamelIntegrand hD hcomp hV s a v))
      f (Set.Ioo 0 a) := by
    intro v hv
    simp only [Φ₃, traceSandwichCLM_apply, f]
    congr 1
    rw [mul_assoc, ← mul_assoc (duhamelIntegrand hD hcomp hV s a v),
      duhamelIntegrand_shift_right hD hcomp hV s a v ha.le hv.2,
      duhamelIntegrand_shift_right hD hcomp hV s a v ha.le (by linarith [hv.2]),
      ha3]
  have hae_ioo : ∀ᵐ v ∂volume, v ∈ Set.uIoc 0 a → v ∈ Set.Ioo 0 a := by
    have hne : ∀ᵐ v ∂volume, v ≠ a := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with v hv hmem
    rw [Set.uIoc_of_le ha.le] at hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hv⟩
  have hae_res : ∀ᵐ v ∂(volume.restrict (Set.uIoc 0 a)), v ∈ Set.Ioo 0 a :=
    (ae_restrict_iff' measurableSet_uIoc).mpr hae_ioo
  have hf_int_0a : IntervalIntegrable f volume 0 a :=
    hΦ₃_int.congr_ae (by filter_upwards [hae_res] with v hv; exact hf_eq3 hv)
  have hf_int_a2a : IntervalIntegrable f volume a (2 * a) := by
    have h1 : IntervalIntegrable (fun v ↦ f (a + v)) volume 0 a :=
      hΦ₂_int.congr_ae (by filter_upwards [hae_res] with v hv; exact hf_eq2 hv)
    have h1' : IntervalIntegrable (fun v ↦ f (a + v)) volume (a - a) (2 * a - a) := by
      simpa [sub_self, show 2 * a - a = a by ring] using h1
    exact (IntervalIntegrable.comp_add_left_iff (f := f) (a := a) (b := 2 * a) (c := a)).mp h1'
  have hf_int_2a3a : IntervalIntegrable f volume (2 * a) u := by
    have h1 : IntervalIntegrable (fun v ↦ f (2 * a + v)) volume 0 a :=
      hΦ₁_int.congr_ae (by filter_upwards [hae_res] with v hv; exact hf_eq1 hv)
    have h1' : IntervalIntegrable (fun v ↦ f (2 * a + v)) volume (2 * a - 2 * a) (u - 2 * a) := by
      simpa [sub_self, show u - 2 * a = a by linarith [ha3]] using h1
    exact (IntervalIntegrable.comp_add_left_iff (f := f) (a := 2 * a) (b := u) (c := 2 * a)).mp h1'
  have hf_int_0u : IntervalIntegrable f volume 0 u := (hf_int_0a.trans hf_int_a2a).trans hf_int_2a3a
  refine ⟨hf_int_0u, ?_⟩
  -- Compute `Φ (-(∫_0^a duhamelIntegrand)) = -(∫_0^u f)`.
  have hΦ_val : Φ (-(∫ v in (0 : ℝ)..a, duhamelIntegrand hD hcomp hV s a v)) =
      -(∫ v in (0 : ℝ)..u, f v) := by
    rw [map_neg, ← Φ.intervalIntegral_comp_comm hint_op]
    congr 1
    have hsum : (∫ v in (0 : ℝ)..a, Φ (duhamelIntegrand hD hcomp hV s a v)) =
        (∫ v in (0 : ℝ)..a, Φ₁ (duhamelIntegrand hD hcomp hV s a v)) +
        (∫ v in (0 : ℝ)..a, Φ₂ (duhamelIntegrand hD hcomp hV s a v)) +
        (∫ v in (0 : ℝ)..a, Φ₃ (duhamelIntegrand hD hcomp hV s a v)) := by
      simp only [Φ, add_apply]
      rw [intervalIntegral.integral_add (hΦ₁_int.add hΦ₂_int) hΦ₃_int,
        intervalIntegral.integral_add hΦ₁_int hΦ₂_int]
    have hi1 : (∫ v in (0 : ℝ)..a, Φ₁ (duhamelIntegrand hD hcomp hV s a v)) =
        ∫ v in (0 : ℝ)..a, f (2 * a + v) :=
      intervalIntegral.integral_congr_ae
        (by filter_upwards [hae_ioo] with v hv hmem; exact hf_eq1 (hv hmem))
    have hi2 : (∫ v in (0 : ℝ)..a, Φ₂ (duhamelIntegrand hD hcomp hV s a v)) =
        ∫ v in (0 : ℝ)..a, f (a + v) :=
      intervalIntegral.integral_congr_ae
        (by filter_upwards [hae_ioo] with v hv hmem; exact hf_eq2 (hv hmem))
    have hi3 : (∫ v in (0 : ℝ)..a, Φ₃ (duhamelIntegrand hD hcomp hV s a v)) =
        ∫ v in (0 : ℝ)..a, f v :=
      intervalIntegral.integral_congr_ae
        (by filter_upwards [hae_ioo] with v hv hmem; exact hf_eq3 (hv hmem))
    rw [hsum, hi1, hi2, hi3,
      intervalIntegral.integral_comp_add_left f (2 * a),
      intervalIntegral.integral_comp_add_left f a,
      add_zero, add_zero, show 2 * a + a = u by linarith [ha3], show a + a = 2 * a by ring]
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals hf_int_0a hf_int_a2a
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hf_int_0a.trans hf_int_a2a)
      hf_int_2a3a
    linear_combination hadd1 + hadd2
  -- Decompose `hilbertTrace (A * heatS r u) - hilbertTrace (A * heatS s u) = Φ (Δ r) + R r`.
  let Δ : ℝ → (H →L[ℂ] H) := fun r ↦ heatS hD hcomp hV r a - H₀
  let R : ℝ → ℂ := fun r ↦
    hilbertTrace (A * heatS hD hcomp hV r u) - hilbertTrace (A * heatS hD hcomp hV s u) - Φ (Δ r)
  have hΦ_deriv : HasDerivAt (fun r ↦ hilbertTrace (A * heatS hD hcomp hV s u) + Φ (Δ r))
      (-(∫ v in (0 : ℝ)..u, f v)) s := by
    have hΔ : HasDerivAt Δ (-(∫ v in (0 : ℝ)..a, duhamelIntegrand hD hcomp hV s a v)) s :=
      (hasDerivAt_heatS hD hcomp hV s ha).sub_const H₀
    have h1 := ((Φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hΔ).const_add
      (hilbertTrace (A * heatS hD hcomp hV s u))
    change HasDerivAt (fun r ↦ hilbertTrace (A * heatS hD hcomp hV s u) + Φ (Δ r))
      (Φ (-(∫ v in (0 : ℝ)..a, duhamelIntegrand hD hcomp hV s a v))) s at h1
    rwa [hΦ_val] at h1
  -- Show `R(r) = O((r - s)²)` near `s`, so `HasDerivAt R 0 s`.
  have hR_deriv : HasDerivAt R 0 s := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    set q₀ : ℝ := s₀ / 2 + 1
    set B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
        ((2 + 2 * ‖(2 : ℝ) • V‖ ^ 2) * 2) ^ (s₀ / 2))
    set Ctr : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp a * a ^ (-q₀)
    have hCtr_nn : 0 ≤ Ctr := by
      have hbd0 := (uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
        hs.le ha).2
      exact ENNReal.toReal_nonneg.trans hbd0
    set M : ℝ := 5 * ‖A‖ * Ctr * (8 * Real.sqrt a * ‖V‖) ^ 2
    have hM0 : 0 ≤ M := by positivity
    have hδ : 0 < min (2 - |s|) (ε / (M + 1)) := lt_min (by linarith) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hsh : |s + h| ≤ 2 := by
      have h1 : |h| < 2 - |s| := hh.trans_le (min_le_left _ _)
      calc |s + h| ≤ |s| + |h| := abs_add_le s h
        _ ≤ 2 := by linarith
    have hsh_tc := uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hsh ha
    have hs_tc := uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs.le ha
    have h3r : heatS hD hcomp hV (s + h) u =
        heatS hD hcomp hV (s + h) a * heatS hD hcomp hV (s + h) a *
          heatS hD hcomp hV (s + h) a := by
      dsimp only [heatS]
      rw [heatOp_mul_heatOp _ _ ha.le ha.le, heatOp_mul_heatOp _ _ (by positivity) ha.le, ha3]
    have h3s : heatS hD hcomp hV s u = H₀ * H₀ * H₀ := by
      dsimp only [heatS, H₀]
      rw [heatOp_mul_heatOp _ _ ha.le ha.le, heatOp_mul_heatOp _ _ (by positivity) ha.le, ha3]
    have hcube : A * heatS hD hcomp hV (s + h) u - A * heatS hD hcomp hV s u =
        (A * (H₀ * H₀) * Δ (s + h) * 1 + A * H₀ * Δ (s + h) * H₀ + A * Δ (s + h) * (H₀ * H₀)) +
        (A * H₀ * Δ (s + h) * Δ (s + h) + A * Δ (s + h) * H₀ * Δ (s + h) +
          A * Δ (s + h) * Δ (s + h) * H₀ +
          A * Δ (s + h) * Δ (s + h) * heatS hD hcomp hV (s + h) a -
          A * Δ (s + h) * Δ (s + h) * H₀) := by
      rw [h3r, h3s]
      have hHr : heatS hD hcomp hV (s + h) a = H₀ + Δ (s + h) := by
        dsimp only [Δ]; abel
      rw [hHr]; noncomm_ring
    have htc1 : IsTraceClass (A * (H₀ * H₀) * Δ (s + h) * 1) :=
      isTraceClass_mul_right (isTraceClass_mul_right (isTraceClass_mul_left A hH₂_tc) _) 1
    have htc2 : IsTraceClass (A * H₀ * Δ (s + h) * H₀) :=
      isTraceClass_mul_left _ hH₀_tc
    have htc3 : IsTraceClass (A * Δ (s + h) * (H₀ * H₀)) :=
      isTraceClass_mul_left _ hH₂_tc
    have htc4 : IsTraceClass (A * H₀ * Δ (s + h) * Δ (s + h)) :=
      isTraceClass_mul_right (isTraceClass_mul_right (isTraceClass_mul_left A hH₀_tc) _) _
    have htc5 : IsTraceClass (A * Δ (s + h) * H₀ * Δ (s + h)) :=
      isTraceClass_mul_right (isTraceClass_mul_left _ hH₀_tc) _
    have htc6 : IsTraceClass (A * Δ (s + h) * Δ (s + h) * H₀) :=
      isTraceClass_mul_left _ hH₀_tc
    have htc7 : IsTraceClass (A * Δ (s + h) * Δ (s + h) * heatS hD hcomp hV (s + h) a) :=
      isTraceClass_mul_left _ hsh_tc.1
    have htc_u_r : IsTraceClass (A * heatS hD hcomp hV (s + h) u) := by
      rw [h3r, ← mul_assoc]; exact isTraceClass_mul_left _ hsh_tc.1
    have htc_u_s : IsTraceClass (A * heatS hD hcomp hV s u) := by
      rw [h3s, ← mul_assoc]; exact isTraceClass_mul_left _ hH₀_tc
    have hR0 : R s = 0 := by simp [R, Δ, H₀]
    have hR_eq : R (s + h) =
        hilbertTrace (A * H₀ * Δ (s + h) * Δ (s + h)) +
        hilbertTrace (A * Δ (s + h) * H₀ * Δ (s + h)) +
        hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀) +
        hilbertTrace (A * Δ (s + h) * Δ (s + h) * heatS hD hcomp hV (s + h) a) -
        hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀) := by
      dsimp only [R, Φ, Φ₁, Φ₂, Φ₃]
      simp only [add_apply, traceSandwichCLM_apply]
      rw [← hilbertTrace_sub htc_u_r htc_u_s, hcube,
        hilbertTrace_add (isTraceClass_add (isTraceClass_add htc1 htc2) htc3)
          (isTraceClass_sub
            (isTraceClass_add (isTraceClass_add (isTraceClass_add htc4 htc5) htc6) htc7) htc6),
        hilbertTrace_add (isTraceClass_add htc1 htc2) htc3, hilbertTrace_add htc1 htc2,
        hilbertTrace_sub
          (isTraceClass_add (isTraceClass_add (isTraceClass_add htc4 htc5) htc6) htc7) htc6,
        hilbertTrace_add (isTraceClass_add (isTraceClass_add htc4 htc5) htc6) htc7,
        hilbertTrace_add (isTraceClass_add htc4 htc5) htc6, hilbertTrace_add htc4 htc5]
      ring
    have hΔ_bd : ‖Δ (s + h)‖ ≤ 8 * Real.sqrt a * ‖V‖ * |h| := by
      have h1 := norm_heatS_sub_le hD hcomp hV s (s + h) ha
      simpa [Δ] using h1
    have htr_bd : ∀ (X Y : H →L[ℂ] H) (T : H →L[ℂ] H) (hT : IsTraceClass T),
        T.nuclearENorm.toReal ≤ Ctr →
        ‖hilbertTrace (X * T * Y)‖ ≤ ‖X‖ * Ctr * ‖Y‖ := fun X Y T hT hTC ↦ by
      calc ‖hilbertTrace (X * T * Y)‖
          ≤ (X * T * Y).nuclearENorm.toReal :=
            norm_hilbertTrace_le (isTraceClass_mul_right (isTraceClass_mul_left X hT) Y)
        _ ≤ ‖X‖ * T.nuclearENorm.toReal * ‖Y‖ := nuclearENorm_toReal_mul_le X T Y hT
        _ ≤ ‖X‖ * Ctr * ‖Y‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hTC (norm_nonneg _)) (norm_nonneg _)
    have h1le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hb4 : ‖hilbertTrace (A * H₀ * Δ (s + h) * Δ (s + h))‖ ≤
        ‖A‖ * Ctr * ‖Δ (s + h)‖ ^ 2 := by
      have h1 := htr_bd A (Δ (s + h) * Δ (s + h)) H₀ hH₀_tc hs_tc.2
      rw [← mul_assoc] at h1
      calc ‖hilbertTrace (A * H₀ * Δ (s + h) * Δ (s + h))‖
          ≤ ‖A‖ * Ctr * ‖Δ (s + h) * Δ (s + h)‖ := h1
        _ ≤ ‖A‖ * Ctr * (‖Δ (s + h)‖ * ‖Δ (s + h)‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
        _ = ‖A‖ * Ctr * ‖Δ (s + h)‖ ^ 2 := by ring
    have hb5 : ‖hilbertTrace (A * Δ (s + h) * H₀ * Δ (s + h))‖ ≤
        ‖A‖ * Ctr * ‖Δ (s + h)‖ ^ 2 := by
      have h1 := htr_bd (A * Δ (s + h)) (Δ (s + h)) H₀ hH₀_tc hs_tc.2
      calc ‖hilbertTrace (A * Δ (s + h) * H₀ * Δ (s + h))‖
          ≤ ‖A * Δ (s + h)‖ * Ctr * ‖Δ (s + h)‖ := h1
        _ ≤ (‖A‖ * ‖Δ (s + h)‖) * Ctr * ‖Δ (s + h)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) hCtr_nn) (norm_nonneg _)
        _ = ‖A‖ * Ctr * ‖Δ (s + h)‖ ^ 2 := by ring
    have hb6 : ‖hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀)‖ ≤
        ‖A‖ * Ctr * ‖Δ (s + h)‖ ^ 2 := by
      have h1 := htr_bd (A * Δ (s + h) * Δ (s + h)) 1 H₀ hH₀_tc hs_tc.2
      rw [mul_one] at h1
      have h1' : ‖hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀)‖ ≤
          ‖A * Δ (s + h) * Δ (s + h)‖ * Ctr :=
        h1.trans ((mul_le_mul_of_nonneg_left h1le (by positivity)).trans (mul_one _).le)
      calc ‖hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀)‖
          ≤ ‖A * Δ (s + h) * Δ (s + h)‖ * Ctr := h1'
        _ ≤ (‖A‖ * ‖Δ (s + h)‖ * ‖Δ (s + h)‖) * Ctr :=
            mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))) hCtr_nn
        _ = ‖A‖ * Ctr * ‖Δ (s + h)‖ ^ 2 := by ring
    have hb7 : ‖hilbertTrace (A * Δ (s + h) * Δ (s + h) * heatS hD hcomp hV (s + h) a)‖ ≤
        ‖A‖ * Ctr * ‖Δ (s + h)‖ ^ 2 := by
      have h1 := htr_bd (A * Δ (s + h) * Δ (s + h)) 1 (heatS hD hcomp hV (s + h) a)
        hsh_tc.1 hsh_tc.2
      rw [mul_one] at h1
      have h1' : ‖hilbertTrace (A * Δ (s + h) * Δ (s + h) * heatS hD hcomp hV (s + h) a)‖ ≤
          ‖A * Δ (s + h) * Δ (s + h)‖ * Ctr :=
        h1.trans ((mul_le_mul_of_nonneg_left h1le (by positivity)).trans (mul_one _).le)
      calc ‖hilbertTrace (A * Δ (s + h) * Δ (s + h) * heatS hD hcomp hV (s + h) a)‖
          ≤ ‖A * Δ (s + h) * Δ (s + h)‖ * Ctr := h1'
        _ ≤ (‖A‖ * ‖Δ (s + h)‖ * ‖Δ (s + h)‖) * Ctr :=
            mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))) hCtr_nn
        _ = ‖A‖ * Ctr * ‖Δ (s + h)‖ ^ 2 := by ring
    have hR_le : ‖R (s + h)‖ ≤ M * |h| ^ 2 := by
      have htri : ‖hilbertTrace (A * H₀ * Δ (s + h) * Δ (s + h)) +
          hilbertTrace (A * Δ (s + h) * H₀ * Δ (s + h)) +
          hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀) +
          hilbertTrace (A * Δ (s + h) * Δ (s + h) * heatS hD hcomp hV (s + h) a) -
          hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀)‖ ≤
          5 * (‖A‖ * Ctr * ‖Δ (s + h)‖ ^ 2) := by
        have h1 := norm_sub_le
          (hilbertTrace (A * H₀ * Δ (s + h) * Δ (s + h)) +
            hilbertTrace (A * Δ (s + h) * H₀ * Δ (s + h)) +
            hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀) +
            hilbertTrace (A * Δ (s + h) * Δ (s + h) * heatS hD hcomp hV (s + h) a))
          (hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀))
        have h2 := norm_add_le
          (hilbertTrace (A * H₀ * Δ (s + h) * Δ (s + h)) +
            hilbertTrace (A * Δ (s + h) * H₀ * Δ (s + h)) +
            hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀))
          (hilbertTrace (A * Δ (s + h) * Δ (s + h) * heatS hD hcomp hV (s + h) a))
        have h3 := norm_add_le
          (hilbertTrace (A * H₀ * Δ (s + h) * Δ (s + h)) +
            hilbertTrace (A * Δ (s + h) * H₀ * Δ (s + h)))
          (hilbertTrace (A * Δ (s + h) * Δ (s + h) * H₀))
        have h4 := norm_add_le
          (hilbertTrace (A * H₀ * Δ (s + h) * Δ (s + h)))
          (hilbertTrace (A * Δ (s + h) * H₀ * Δ (s + h)))
        linarith
      have hsq : ‖Δ (s + h)‖ ^ 2 ≤ (8 * Real.sqrt a * ‖V‖) ^ 2 * |h| ^ 2 := by
        calc ‖Δ (s + h)‖ ^ 2 ≤ (8 * Real.sqrt a * ‖V‖ * |h|) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hΔ_bd 2
          _ = (8 * Real.sqrt a * ‖V‖) ^ 2 * |h| ^ 2 := by ring
      calc ‖R (s + h)‖ ≤ 5 * (‖A‖ * Ctr * ‖Δ (s + h)‖ ^ 2) := by rwa [hR_eq]
        _ ≤ 5 * (‖A‖ * Ctr * ((8 * Real.sqrt a * ‖V‖) ^ 2 * |h| ^ 2)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
        _ = M * |h| ^ 2 := by dsimp [M]; ring
    rw [hR0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs]
    have hMh : M * |h| ≤ ε := by
      have h2 : |h| < ε / (M + 1) := hh.trans_le (min_le_right _ _)
      have h3 : |h| * (M + 1) < ε := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp h2
      nlinarith [abs_nonneg h]
    calc ‖R (s + h)‖ ≤ M * |h| ^ 2 := hR_le
      _ = (M * |h|) * |h| := by ring
      _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hMh (abs_nonneg h)
  have hsum := hΦ_deriv.add hR_deriv
  rw [add_zero] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
    change hilbertTrace (A * heatS hD hcomp hV r u) =
      hilbertTrace (A * heatS hD hcomp hV s u) + Φ (Δ r) + R r
    dsimp only [R]; ring)


/-- Noncommutative replacement of slot `j`'s heat kernel `heatOp b lam (u j)` with `M` inside
`rawHeatChain b lam X u`. -/
def rawHeatChainSlot {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ}, (Fin (m + 1) → (H →L[ℂ] H)) → (Fin (m + 1) → ℝ) →
      Fin (m + 1) → (H →L[ℂ] H) → (H →L[ℂ] H)
  | 0, X, _, _, M => X 0 * M
  | m + 1, X, u, j, M =>
      Fin.lastCases
        (rawHeatChain b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) *
          (X (Fin.last (m + 1)) * M))
        (fun j' ↦ rawHeatChainSlot b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) j' M *
          (X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))))
        j

@[simp] theorem rawHeatChainSlot_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (X : Fin 1 → (H →L[ℂ] H)) (u : Fin 1 → ℝ) (j : Fin 1) (M : H →L[ℂ] H) :
    rawHeatChainSlot b lam X u j M = X 0 * M := by
  simp [rawHeatChainSlot]

@[simp] theorem rawHeatChainSlot_last {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) (M : H →L[ℂ] H) :
    rawHeatChainSlot b lam X u (Fin.last (m + 1)) M =
      rawHeatChain b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) *
        (X (Fin.last (m + 1)) * M) := by
  simp [rawHeatChainSlot]

@[simp] theorem rawHeatChainSlot_castSucc {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) (j : Fin (m + 1))
    (M : H →L[ℂ] H) :
    rawHeatChainSlot b lam X u j.castSucc M =
      rawHeatChainSlot b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) j M *
        (X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))) := by
  simp [rawHeatChainSlot]

theorem rawHeatChainSlot_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)),
      rawHeatChainSlot b lam X u j (heatOp b lam (u j)) = rawHeatChain b lam X u
  | 0, X, u, j => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj; simp [rawHeatChain_zero]
  | m + 1, X, u, j => by
      refine Fin.lastCases ?_ ?_ j
      · rw [rawHeatChainSlot_last, rawHeatChain_succ]
      · intro j'
        rw [rawHeatChainSlot_castSucc, rawHeatChain_succ, rawHeatChainSlot_heatOp b lam _ _ j']

theorem rawHeatChainSlot_add {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
      (M₁ M₂ : H →L[ℂ] H),
      rawHeatChainSlot b lam X u j (M₁ + M₂) =
        rawHeatChainSlot b lam X u j M₁ + rawHeatChainSlot b lam X u j M₂
  | 0, X, _, _, M₁, M₂ => by simp [mul_add]
  | m + 1, X, u, j, M₁, M₂ => by
      refine Fin.lastCases ?_ ?_ j
      · simp [mul_add]
      · intro j'
        simp [rawHeatChainSlot_add b lam _ _ j' M₁ M₂, add_mul]

theorem rawHeatChainSlot_smul {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
      (c : ℂ) (M : H →L[ℂ] H),
      rawHeatChainSlot b lam X u j (c • M) = c • rawHeatChainSlot b lam X u j M
  | 0, X, _, _, c, M => by simp
  | m + 1, X, u, j, c, M => by
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro j'
        simp [rawHeatChainSlot_smul b lam _ _ j' c M]

/-- Canonical raw heat chain along `perturbDirac D V s`. -/
def rawHeatChainS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) : H →L[ℂ] H :=
  rawHeatChain (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) X u

/-- Canonical slot-replaced heat chain along `perturbDirac D V s`. -/
def rawHeatChainSlotS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    (M : H →L[ℂ] H) : H →L[ℂ] H :=
  rawHeatChainSlot (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) X u j M

@[simp] theorem rawHeatChainS_zero {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    (X : Fin 1 → (H →L[ℂ] H)) (u : Fin 1 → ℝ) :
    rawHeatChainS hD hcomp hV s X u = X 0 * heatS hD hcomp hV s (u 0) :=
  rawHeatChain_zero _ _ X u

theorem rawHeatChainS_succ {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) :
    rawHeatChainS hD hcomp hV s X u =
      rawHeatChainS hD hcomp hV s (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) *
        (X (Fin.last (m + 1)) * heatS hD hcomp hV s (u (Fin.last (m + 1)))) :=
  rawHeatChain_succ _ _ X u

theorem norm_rawHeatChainS_le {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ),
      ‖rawHeatChainS hD hcomp hV s X u‖ ≤ ∏ i : Fin (m + 1), ‖X i‖
  | 0, X, u => by
      rw [rawHeatChainS_zero, Fin.prod_univ_one]
      calc ‖X 0 * heatS hD hcomp hV s (u 0)‖
          ≤ ‖X 0‖ * ‖heatS hD hcomp hV s (u 0)‖ := norm_mul_le _ _
        _ ≤ ‖X 0‖ * 1 := mul_le_mul_of_nonneg_left (norm_heatOp_le_one _ _ _) (norm_nonneg _)
        _ = ‖X 0‖ := mul_one _
  | m + 1, X, u => by
      rw [rawHeatChainS_succ, Fin.prod_univ_castSucc]
      have h1 := norm_rawHeatChainS_le hD hcomp hV s
        (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc)
      have h2 : ‖X (Fin.last (m + 1)) * heatS hD hcomp hV s (u (Fin.last (m + 1)))‖ ≤
          ‖X (Fin.last (m + 1))‖ :=
        (norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_left (norm_heatOp_le_one _ _ _) (norm_nonneg _)).trans
            (mul_one _).le)
      exact (norm_mul_le _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

private lemma exists_lip_rawHeatChainS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (_ : ∀ i, 0 < u i),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s r : ℝ,
        ‖rawHeatChainS hD hcomp hV r X u - rawHeatChainS hD hcomp hV s X u‖ ≤ C * |r - s|
  | 0, X, u, hu => by
      refine ⟨‖X 0‖ * (8 * Real.sqrt (u 0) * ‖V‖), by positivity, fun s r ↦ ?_⟩
      rw [rawHeatChainS_zero, rawHeatChainS_zero, ← mul_sub]
      calc ‖X 0 * (heatS hD hcomp hV r (u 0) - heatS hD hcomp hV s (u 0))‖
          ≤ ‖X 0‖ * ‖heatS hD hcomp hV r (u 0) - heatS hD hcomp hV s (u 0)‖ := norm_mul_le _ _
        _ ≤ ‖X 0‖ * (8 * Real.sqrt (u 0) * ‖V‖ * |r - s|) :=
            mul_le_mul_of_nonneg_left (norm_heatS_sub_le hD hcomp hV s r (hu 0)) (norm_nonneg _)
        _ = ‖X 0‖ * (8 * Real.sqrt (u 0) * ‖V‖) * |r - s| := by ring
  | m + 1, X, u, hu => by
      obtain ⟨C₁, hC₁, hlip₁⟩ := exists_lip_rawHeatChainS hD hcomp hV
        (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) (fun i ↦ hu i.castSucc)
      set P : ℝ := ∏ i : Fin (m + 1), ‖X i.castSucc‖
      set C₂ : ℝ := ‖X (Fin.last (m + 1))‖ * (8 * Real.sqrt (u (Fin.last (m + 1))) * ‖V‖)
      refine ⟨C₁ * ‖X (Fin.last (m + 1))‖ + P * C₂, by
        have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        positivity, fun s r ↦ ?_⟩
      rw [rawHeatChainS_succ, rawHeatChainS_succ]
      set Ar := rawHeatChainS hD hcomp hV r (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc)
      set As := rawHeatChainS hD hcomp hV s (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc)
      set Br := X (Fin.last (m + 1)) * heatS hD hcomp hV r (u (Fin.last (m + 1)))
      set Bs := X (Fin.last (m + 1)) * heatS hD hcomp hV s (u (Fin.last (m + 1)))
      have hsplit : Ar * Br - As * Bs = (Ar - As) * Br + As * (Br - Bs) := by noncomm_ring
      have hBr : ‖Br‖ ≤ ‖X (Fin.last (m + 1))‖ :=
        (norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_left (norm_heatOp_le_one _ _ _) (norm_nonneg _)).trans
            (mul_one _).le)
      have hAs : ‖As‖ ≤ P := norm_rawHeatChainS_le hD hcomp hV s _ _
      have hBdiff : ‖Br - Bs‖ ≤ C₂ * |r - s| := by
        dsimp only [Br, Bs, C₂]
        rw [← mul_sub]
        calc ‖X (Fin.last (m + 1)) * (heatS hD hcomp hV r (u (Fin.last (m + 1))) -
              heatS hD hcomp hV s (u (Fin.last (m + 1))))‖
            ≤ ‖X (Fin.last (m + 1))‖ * ‖heatS hD hcomp hV r (u (Fin.last (m + 1))) -
                heatS hD hcomp hV s (u (Fin.last (m + 1)))‖ := norm_mul_le _ _
          _ ≤ ‖X (Fin.last (m + 1))‖ *
                (8 * Real.sqrt (u (Fin.last (m + 1))) * ‖V‖ * |r - s|) :=
              mul_le_mul_of_nonneg_left (norm_heatS_sub_le hD hcomp hV s r (hu _)) (norm_nonneg _)
          _ = ‖X (Fin.last (m + 1))‖ *
                (8 * Real.sqrt (u (Fin.last (m + 1))) * ‖V‖) * |r - s| := by ring
      rw [hsplit]
      calc ‖(Ar - As) * Br + As * (Br - Bs)‖
          ≤ ‖(Ar - As) * Br‖ + ‖As * (Br - Bs)‖ := norm_add_le _ _
        _ ≤ ‖Ar - As‖ * ‖Br‖ + ‖As‖ * ‖Br - Bs‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ (C₁ * |r - s|) * ‖X (Fin.last (m + 1))‖ + P * (C₂ * |r - s|) :=
            add_le_add
              (mul_le_mul (hlip₁ s r) hBr (norm_nonneg _) (by positivity))
              (mul_le_mul hAs hBdiff (norm_nonneg _)
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        _ = (C₁ * ‖X (Fin.last (m + 1))‖ + P * C₂) * |r - s| := by ring

/-- **Trace-class product rule for `r ↦ hilbertTrace (L * rawHeatChainS r X u)`** when every
time parameter `u i > 0` and `|s| < 2`. -/
theorem hasDerivAt_hilbertTrace_mul_rawHeatChainS {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s : ℝ} (hs : |s| < 2) :
    ∀ {m : ℕ} (L : H →L[ℂ] H) (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ),
      (∀ i, 0 < u i) →
      HasDerivAt (fun r ↦ hilbertTrace (L * rawHeatChainS hD hcomp hV r X u))
        (∑ j : Fin (m + 1),
          -(∫ v in (0 : ℝ)..(u j),
            hilbertTrace (L * rawHeatChainSlotS hD hcomp hV s X u j
              (duhamelIntegrand hD hcomp hV s (u j) v)))) s := by
  intro m
  induction m with
  | zero =>
      intro L X u hu
      have hd := (hasDerivAt_hilbertTrace_mul_heatS hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
        (L * X 0) hs (hu 0)).2
      rw [Fin.sum_univ_one]
      have hd' : HasDerivAt (fun r ↦ hilbertTrace (L * X 0 * heatS hD hcomp hV r (u 0)))
          (-(∫ v in (0 : ℝ)..(u 0),
            hilbertTrace (L * rawHeatChainSlotS hD hcomp hV s X u 0
              (duhamelIntegrand hD hcomp hV s (u 0) v)))) s := by
        simpa only [rawHeatChainSlotS, rawHeatChainSlot_zero, ← mul_assoc] using hd
      exact hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
        dsimp only
        rw [rawHeatChainS_zero, mul_assoc])
  | succ m ih =>
      intro L X u hu
      let X' : Fin (m + 1) → (H →L[ℂ] H) := fun i ↦ X i.castSucc
      let u' : Fin (m + 1) → ℝ := fun i ↦ u i.castSucc
      have hu' : ∀ i, 0 < u' i := fun i ↦ hu i.castSucc
      have huL : 0 < u (Fin.last (m + 1)) := hu (Fin.last (m + 1))
      set As := rawHeatChainS hD hcomp hV s X' u'
      set Bs := X (Fin.last (m + 1)) * heatS hD hcomp hV s (u (Fin.last (m + 1)))
      have hHs_tc : IsTraceClass (heatS hD hcomp hV s (u (Fin.last (m + 1)))) :=
        (uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs.le huL).1
      have hBs_tc : IsTraceClass Bs := isTraceClass_mul_left _ hHs_tc
      have h1 := ih (Bs * L) X' u' hu'
      have h2 := (hasDerivAt_hilbertTrace_mul_heatS hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
        (L * As * X (Fin.last (m + 1))) hs huL).2
      let Q : ℝ → ℂ := fun r ↦
        hilbertTrace (L * (rawHeatChainS hD hcomp hV r X' u' - As) * X (Fin.last (m + 1)) *
          (heatS hD hcomp hV r (u (Fin.last (m + 1))) -
            heatS hD hcomp hV s (u (Fin.last (m + 1)))))
      have hQ : HasDerivAt Q 0 s := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro ε hε
        obtain ⟨CA, hCA, hlipA⟩ := exists_lip_rawHeatChainS hD hcomp hV X' u' hu'
        set a : ℝ := u (Fin.last (m + 1)) / 2
        have ha : 0 < a := half_pos huL
        set q₀ : ℝ := s₀ / 2 + 1
        set B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
          (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
            ((2 + 2 * ‖(2 : ℝ) • V‖ ^ 2) * 2) ^ (s₀ / 2))
        set Ctr : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp a * a ^ (-q₀)
        have hCtr_nn : 0 ≤ Ctr :=
          ENNReal.toReal_nonneg.trans
            (uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs.le ha).2
        set M : ℝ := 2 * ‖L‖ * CA * ‖X (Fin.last (m + 1))‖ * (8 * Real.sqrt a * ‖V‖) * Ctr
        have hM0 : 0 ≤ M := by positivity
        have hδ : 0 < min (2 - |s|) (ε / (M + 1)) := lt_min (by linarith) (by positivity)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
        have hsh : |s + h| ≤ 2 := by
          have h1' : |h| < 2 - |s| := hh.trans_le (min_le_left _ _)
          calc |s + h| ≤ |s| + |h| := abs_add_le s h
            _ ≤ 2 := by linarith
        have hsh_tc := uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
          hsh ha
        have hs_tc := uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
          hs.le ha
        have hQ0 : Q s = 0 := by simp [Q, As]
        rw [hQ0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs]
        set W₀ := L * (rawHeatChainS hD hcomp hV (s + h) X' u' - As) * X (Fin.last (m + 1))
        set Δa := heatS hD hcomp hV (s + h) a - heatS hD hcomp hV s a
        have hhalf : heatS hD hcomp hV (s + h) (u (Fin.last (m + 1))) -
            heatS hD hcomp hV s (u (Fin.last (m + 1))) =
            Δa * heatS hD hcomp hV (s + h) a + heatS hD hcomp hV s a * Δa := by
          have hr2 : heatS hD hcomp hV (s + h) (u (Fin.last (m + 1))) =
              heatS hD hcomp hV (s + h) a * heatS hD hcomp hV (s + h) a := by
            dsimp only [heatS]; rw [heatOp_mul_heatOp _ _ ha.le ha.le, add_halves]
          have hs2 : heatS hD hcomp hV s (u (Fin.last (m + 1))) =
              heatS hD hcomp hV s a * heatS hD hcomp hV s a := by
            dsimp only [heatS]; rw [heatOp_mul_heatOp _ _ ha.le ha.le, add_halves]
          rw [hr2, hs2]; dsimp only [Δa]; noncomm_ring
        have htc_1 : IsTraceClass (W₀ * (Δa * heatS hD hcomp hV (s + h) a)) := by
          rw [← mul_assoc]; exact isTraceClass_mul_left _ hsh_tc.1
        have htc_2 : IsTraceClass (W₀ * (heatS hD hcomp hV s a * Δa)) := by
          rw [← mul_assoc]; exact isTraceClass_mul_right (isTraceClass_mul_left _ hs_tc.1) _
        have hQ_eq : Q (s + h) =
            hilbertTrace (W₀ * Δa * heatS hD hcomp hV (s + h) a) +
              hilbertTrace (W₀ * heatS hD hcomp hV s a * Δa) := by
          change hilbertTrace (W₀ * (heatS hD hcomp hV (s + h) (u (Fin.last (m + 1))) -
            heatS hD hcomp hV s (u (Fin.last (m + 1))))) = _
          rw [hhalf, mul_add, hilbertTrace_add htc_1 htc_2, ← mul_assoc, ← mul_assoc]
        have hW₀ : ‖W₀‖ ≤ ‖L‖ * CA * ‖X (Fin.last (m + 1))‖ * |h| := by
          have hA := hlipA s (s + h)
          rw [add_sub_cancel_left] at hA
          calc ‖W₀‖ ≤ ‖L‖ * ‖rawHeatChainS hD hcomp hV (s + h) X' u' - As‖ *
                ‖X (Fin.last (m + 1))‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ ‖L‖ * (CA * |h|) * ‖X (Fin.last (m + 1))‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) (norm_nonneg _)
            _ = ‖L‖ * CA * ‖X (Fin.last (m + 1))‖ * |h| := by ring
        have hΔa : ‖Δa‖ ≤ 8 * Real.sqrt a * ‖V‖ * |h| := by
          simpa [Δa] using norm_heatS_sub_le hD hcomp hV s (s + h) ha
        have h1le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have hb1 : ‖hilbertTrace (W₀ * Δa * heatS hD hcomp hV (s + h) a)‖ ≤
            ‖W₀‖ * ‖Δa‖ * Ctr := by
          have hn1 := norm_hilbertTrace_le (isTraceClass_mul_left (W₀ * Δa) hsh_tc.1)
          have hn2 := nuclearENorm_toReal_mul_le (W₀ * Δa)
            (heatS hD hcomp hV (s + h) a) 1 hsh_tc.1
          rw [mul_one] at hn2
          have hn2' : (W₀ * Δa * heatS hD hcomp hV (s + h) a).nuclearENorm.toReal ≤
              ‖W₀ * Δa‖ * (heatS hD hcomp hV (s + h) a).nuclearENorm.toReal :=
            hn2.trans ((mul_le_mul_of_nonneg_left h1le
              (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)).trans (mul_one _).le)
          calc ‖hilbertTrace (W₀ * Δa * heatS hD hcomp hV (s + h) a)‖
              ≤ ‖W₀ * Δa‖ * (heatS hD hcomp hV (s + h) a).nuclearENorm.toReal := hn1.trans hn2'
            _ ≤ (‖W₀‖ * ‖Δa‖) * Ctr :=
                mul_le_mul (norm_mul_le _ _) hsh_tc.2 ENNReal.toReal_nonneg (by positivity)
        have hb2 : ‖hilbertTrace (W₀ * heatS hD hcomp hV s a * Δa)‖ ≤
            ‖W₀‖ * ‖Δa‖ * Ctr := by
          have hn1 := norm_hilbertTrace_le
            (isTraceClass_mul_right (isTraceClass_mul_left W₀ hs_tc.1) Δa)
          have hn2 := nuclearENorm_toReal_mul_le W₀ (heatS hD hcomp hV s a) Δa hs_tc.1
          calc ‖hilbertTrace (W₀ * heatS hD hcomp hV s a * Δa)‖
              ≤ ‖W₀‖ * (heatS hD hcomp hV s a).nuclearENorm.toReal * ‖Δa‖ := hn1.trans hn2
            _ ≤ ‖W₀‖ * Ctr * ‖Δa‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hs_tc.2 (norm_nonneg _)) (norm_nonneg _)
            _ = ‖W₀‖ * ‖Δa‖ * Ctr := by ring
        have hQ_le : ‖Q (s + h)‖ ≤ M * |h| ^ 2 := by
          rw [hQ_eq]
          have h12 : ‖W₀‖ * ‖Δa‖ * Ctr ≤
              (‖L‖ * CA * ‖X (Fin.last (m + 1))‖ * (8 * Real.sqrt a * ‖V‖) * Ctr) * |h| ^ 2 := by
            calc ‖W₀‖ * ‖Δa‖ * Ctr
                ≤ (‖L‖ * CA * ‖X (Fin.last (m + 1))‖ * |h|) *
                    (8 * Real.sqrt a * ‖V‖ * |h|) * Ctr :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul hW₀ hΔa (norm_nonneg _) (by positivity)) hCtr_nn
              _ = _ := by ring
          calc ‖hilbertTrace (W₀ * Δa * heatS hD hcomp hV (s + h) a) +
                hilbertTrace (W₀ * heatS hD hcomp hV s a * Δa)‖
              ≤ _ + _ := norm_add_le _ _
            _ ≤ ‖W₀‖ * ‖Δa‖ * Ctr + ‖W₀‖ * ‖Δa‖ * Ctr := add_le_add hb1 hb2
            _ ≤ M * |h| ^ 2 := by dsimp [M]; linarith
        have hMh : M * |h| ≤ ε := by
          have h2' : |h| < ε / (M + 1) := hh.trans_le (min_le_right _ _)
          have h3' : |h| * (M + 1) < ε := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp h2'
          nlinarith [abs_nonneg h]
        calc ‖Q (s + h)‖ ≤ M * |h| ^ 2 := hQ_le
          _ = (M * |h|) * |h| := by ring
          _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hMh (abs_nonneg h)
      have hcomb := ((h1.add h2).add hQ).sub_const (hilbertTrace (L * As * Bs))
      rw [add_zero] at hcomb
      have hev : (fun r ↦ hilbertTrace (L * rawHeatChainS hD hcomp hV r X u)) =ᶠ[𝓝 s]
          (fun r ↦ hilbertTrace (Bs * L * rawHeatChainS hD hcomp hV r X' u') +
            hilbertTrace (L * As * X (Fin.last (m + 1)) *
              heatS hD hcomp hV r (u (Fin.last (m + 1)))) + Q r -
            hilbertTrace (L * As * Bs)) := by
        filter_upwards [Metric.ball_mem_nhds s (show 0 < 2 - |s| by linarith)] with r hr
        rw [Metric.mem_ball, Real.dist_eq] at hr
        have hr2 : |r| ≤ 2 := by
          calc |r| = |s + (r - s)| := by ring_nf
            _ ≤ |s| + |r - s| := abs_add_le _ _
            _ ≤ 2 := by linarith
        have hHr_tc : IsTraceClass (heatS hD hcomp hV r (u (Fin.last (m + 1)))) :=
          (uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hr2 huL).1
        have hBr_tc : IsTraceClass (X (Fin.last (m + 1)) *
            heatS hD hcomp hV r (u (Fin.last (m + 1)))) := isTraceClass_mul_left _ hHr_tc
        set Ar := rawHeatChainS hD hcomp hV r X' u'
        set Br := X (Fin.last (m + 1)) * heatS hD hcomp hV r (u (Fin.last (m + 1)))
        have htc_ArBs : IsTraceClass (L * Ar * Bs) := isTraceClass_mul_left _ hBs_tc
        have htc_AsBr : IsTraceClass (L * As * Br) := isTraceClass_mul_left _ hBr_tc
        have htc_AsBs : IsTraceClass (L * As * Bs) := isTraceClass_mul_left _ hBs_tc
        have htc_Q : IsTraceClass (L * (Ar - As) * X (Fin.last (m + 1)) *
            (heatS hD hcomp hV r (u (Fin.last (m + 1))) -
              heatS hD hcomp hV s (u (Fin.last (m + 1))))) :=
          isTraceClass_mul_left _ (isTraceClass_sub hHr_tc hHs_tc)
        have hcyc : hilbertTrace (Bs * L * Ar) = hilbertTrace (L * Ar * Bs) := by
          rw [mul_assoc, hilbertTrace_mul_comm (L * Ar) hBs_tc]
        have halg : L * rawHeatChainS hD hcomp hV r X u =
            L * Ar * Bs + L * As * Br +
              L * (Ar - As) * X (Fin.last (m + 1)) *
                (heatS hD hcomp hV r (u (Fin.last (m + 1))) -
                  heatS hD hcomp hV s (u (Fin.last (m + 1)))) -
              L * As * Bs := by
          rw [rawHeatChainS_succ]
          change L * (Ar * Br) = _
          dsimp only [Br, Bs]
          noncomm_ring
        rw [halg,
          hilbertTrace_sub (isTraceClass_add (isTraceClass_add htc_ArBs htc_AsBr) htc_Q) htc_AsBs,
          hilbertTrace_add (isTraceClass_add htc_ArBs htc_AsBr) htc_Q,
          hilbertTrace_add htc_ArBs htc_AsBr, ← hcyc]
        dsimp only [Q, Br]
        rw [← mul_assoc (L * As)]
      have hderiv_eq : (∑ j : Fin (m + 1),
            -(∫ v in (0 : ℝ)..(u' j),
              hilbertTrace (Bs * L * rawHeatChainSlotS hD hcomp hV s X' u' j
                (duhamelIntegrand hD hcomp hV s (u' j) v)))) +
          -(∫ v in (0 : ℝ)..(u (Fin.last (m + 1))),
            hilbertTrace (L * As * X (Fin.last (m + 1)) *
              duhamelIntegrand hD hcomp hV s (u (Fin.last (m + 1))) v)) =
          ∑ j : Fin (m + 2),
            -(∫ v in (0 : ℝ)..(u j),
              hilbertTrace (L * rawHeatChainSlotS hD hcomp hV s X u j
                (duhamelIntegrand hD hcomp hV s (u j) v))) := by
        symm
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          symm
          rw [mul_assoc Bs L, ← hilbertTrace_mul_comm (L * _) hBs_tc]
          simp only [rawHeatChainSlotS, rawHeatChainSlot_castSucc, mul_assoc, X', u', Bs, heatS]
        · congr 1
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          simp only [rawHeatChainSlotS, rawHeatChainSlot_last, mul_assoc, As, rawHeatChainS,
            X', u']
      rw [hderiv_eq] at hcomb
      exact hcomb.congr_of_eventuallyEq hev

/-- Specialized `L = 1` trace-class product rule for `r ↦ hilbertTrace (rawHeatChainS r X u)`. -/
theorem hasDerivAt_hilbertTrace_rawHeatChainS {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s : ℝ} (hs : |s| < 2)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (hu : ∀ i, 0 < u i) :
    HasDerivAt (fun r ↦ hilbertTrace (rawHeatChainS hD hcomp hV r X u))
      (∑ j : Fin (m + 1),
        -(∫ v in (0 : ℝ)..(u j),
          hilbertTrace (rawHeatChainSlotS hD hcomp hV s X u j
            (duhamelIntegrand hD hcomp hV s (u j) v)))) s := by
  simpa only [one_mul] using
    hasDerivAt_hilbertTrace_mul_rawHeatChainS hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs 1 X u hu

/-! ### 5. Public Bridge Lemmas for Downstream Transgression Modules -/

theorem heatS_def {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s u : ℝ) :
    heatS hD hcomp hV s u = heatOp (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) u := by
  rw [heatS]

theorem diracHeatS_def {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s u : ℝ) :
    diracHeatS hD hcomp hV s u =
      diracHeat (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) u := by
  rw [diracHeatS]

theorem sqHeatS_def {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s u : ℝ) :
    sqHeatS hD hcomp hV s u =
      absDiracPowHeat (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) 2 u := by
  rw [sqHeatS]

theorem duhamelIntegrand_def {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s u v : ℝ) :
    duhamelIntegrand hD hcomp hV s u v =
      diracHeatS hD hcomp hV s v * V * heatS hD hcomp hV s (u - v) +
        heatS hD hcomp hV s v * V * diracHeatS hD hcomp hV s (u - v) := by
  rw [duhamelIntegrand]

theorem rawHeatChainS_def {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) :
    rawHeatChainS hD hcomp hV s X u =
      rawHeatChain (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) X u := by
  rw [rawHeatChainS]

theorem rawHeatChainSlotS_def {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (M : H →L[ℂ] H) :
    rawHeatChainSlotS hD hcomp hV s X u j M =
      rawHeatChainSlot (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) X u j M := by
  rw [rawHeatChainSlotS]

theorem heatS_mul_heatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    heatS hD hcomp hV s a * heatS hD hcomp hV s c = heatS hD hcomp hV s (a + c) :=
  heatOp_mul_heatOp _ _ ha hc

theorem diracHeatS_mul_heatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    diracHeatS hD hcomp hV s a * heatS hD hcomp hV s c = diracHeatS hD hcomp hV s (a + c) :=
  diracHeat_mul_heatOp _ _ ha hc

theorem heatS_mul_diracHeatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    heatS hD hcomp hV s a * diracHeatS hD hcomp hV s c = diracHeatS hD hcomp hV s (a + c) :=
  heatOp_mul_diracHeat _ _ ha hc

theorem norm_heatS_le_one {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s u : ℝ) :
    ‖heatS hD hcomp hV s u‖ ≤ 1 :=
  norm_heatOp_le_one _ _ u

theorem norm_diracHeatS_le_two {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {u : ℝ} (hu : 0 < u) :
    ‖diracHeatS hD hcomp hV s u‖ ≤ 2 * u ^ (-(1 : ℝ) / 2) := by
  have h := norm_diracHeat_le (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) hu
  have hceil : Nat.ceil ((1 : ℝ) / 2) = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [hceil] at h
  norm_num at h
  simpa [diracHeatS, neg_div] using h

theorem hasDerivAt_heatS_time {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (heatS hD hcomp hV s) (-(sqHeatS hD hcomp hV s u)) u :=
  hasDerivAt_heatOp _ _ hu

theorem neg_sqHeatS_mul_add_heatS_mul_sqHeatS_comm {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {A K_A : H →L[ℂ] H}
    (hcomm : ∀ y : (perturbDirac D V s).domain, ∃ hAy : A y ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨A y, hAy⟩ - A (perturbDirac D V s y) = K_A y)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    -(sqHeatS hD hcomp hV s a * A * heatS hD hcomp hV s c) +
        heatS hD hcomp hV s a * A * sqHeatS hD hcomp hV s c =
      -(diracHeatS hD hcomp hV s a * K_A * heatS hD hcomp hV s c +
        heatS hD hcomp hV s a * K_A * diracHeatS hD hcomp hV s c) :=
  neg_sqHeat_mul_add_heat_mul_sqHeat_comm (isSelfAdjoint_perturbDirac hD hV s) _ _
    (perturbEig_spec hD hcomp hV s) hcomm ha hc

theorem diracHeatS_mul_grading_add_mul_diracHeatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {B C : H →L[ℂ] H}
    (hanti : ∀ y : (perturbDirac D V s).domain, ∃ hBy : B y ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨B y, hBy⟩ + B (perturbDirac D V s y) = C y)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    diracHeatS hD hcomp hV s a * B * heatS hD hcomp hV s c +
        heatS hD hcomp hV s a * B * diracHeatS hD hcomp hV s c =
      heatS hD hcomp hV s a * C * heatS hD hcomp hV s c :=
  diracHeat_mul_grading_add_mul_diracHeat (isSelfAdjoint_perturbDirac hD hV s) _ _
    (perturbEig_spec hD hcomp hV s) hanti ha hc

@[simp] theorem rawHeatChainSlotS_zero {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    (X : Fin 1 → (H →L[ℂ] H)) (u : Fin 1 → ℝ) (j : Fin 1) (M : H →L[ℂ] H) :
    rawHeatChainSlotS hD hcomp hV s X u j M = X 0 * M :=
  rawHeatChainSlot_zero _ _ X u j M

@[simp] theorem rawHeatChainSlotS_last {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) (M : H →L[ℂ] H) :
    rawHeatChainSlotS hD hcomp hV s X u (Fin.last (m + 1)) M =
      rawHeatChainS hD hcomp hV s (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) *
        (X (Fin.last (m + 1)) * M) :=
  rawHeatChainSlot_last _ _ X u M

@[simp] theorem rawHeatChainSlotS_castSucc {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) (j : Fin (m + 1)) (M : H →L[ℂ] H) :
    rawHeatChainSlotS hD hcomp hV s X u j.castSucc M =
      rawHeatChainSlotS hD hcomp hV s (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) j M *
        (X (Fin.last (m + 1)) * heatS hD hcomp hV s (u (Fin.last (m + 1)))) :=
  rawHeatChainSlot_castSucc _ _ X u j M

theorem rawHeatChainSlotS_heatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    rawHeatChainSlotS hD hcomp hV s X u j (heatS hD hcomp hV s (u j)) =
      rawHeatChainS hD hcomp hV s X u :=
  rawHeatChainSlot_heatOp _ _ X u j

theorem rawHeatChainSlotS_add {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    (M₁ M₂ : H →L[ℂ] H) :
    rawHeatChainSlotS hD hcomp hV s X u j (M₁ + M₂) =
      rawHeatChainSlotS hD hcomp hV s X u j M₁ + rawHeatChainSlotS hD hcomp hV s X u j M₂ :=
  rawHeatChainSlot_add _ _ X u j M₁ M₂

theorem rawHeatChainSlotS_smul {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    (c : ℂ) (M : H →L[ℂ] H) :
    rawHeatChainSlotS hD hcomp hV s X u j (c • M) =
      c • rawHeatChainSlotS hD hcomp hV s X u j M :=
  rawHeatChainSlot_smul _ _ X u j c M

end TraceDuhamel

end ConnesMoscovici
end TauCeti
end
