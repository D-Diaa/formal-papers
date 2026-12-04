/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fintype.BigOperators
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.Diffeomorph.Extend
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Local $C^2$ perturbations on manifolds

This module provides chart-supported $C^2$ diffeomorphism perturbation families and scalar $C^2$
function perturbation families on a Hausdorff boundaryless $C^\infty$ manifold $M$ modelled on a
finite-dimensional real normed space $E$, with continuity in the weak Whitney $C^2$ topology
(`Diffeomorph.weakWhitneyTopology` and `ContMDiffMap.manifoldWeakWhitneyTopology`), proved under
standard Lean axioms.

## Main results

* `Dynamics.exists_chart_translation_diffeomorph_family`: a weak-Whitney continuous family of
  compactly supported $C^2$ diffeomorphisms of a compact manifold translating a small coordinate
  ball near a given point.
* `Dynamics.exists_chart_linear_diffeomorph_family`: a weak-Whitney continuous one-parameter family
  of compactly supported $C^2$ diffeomorphisms fixing a point $x$ and realizing a prescribed
  first-order linear perturbation of the differential at $x$ in chart coordinates.
* `Dynamics.exists_contMDiffMap_zero_mfderiv_eq`: a $C^2$ real-valued function supported in a
  prescribed neighbourhood of $x$, vanishing at $x$, with prescribed manifold derivative at $x$.
* `Dynamics.exists_contMDiffMap_one_on_compact`: a $C^2$ cutoff function equal to $1$ on a compact
  set and vanishing outside an open neighbourhood.
* `Dynamics.exists_contMDiffMap_chartCoord_on_compact`: a $C^2$ function agreeing with a linear
  functional of chart coordinates on a compact subset of a chart domain and vanishing outside a
  prescribed open subset of the chart.
* `Dynamics.continuous_linearCombination_contMDiffMap`: weak-Whitney continuity of finite affine
  combinations of $C^2$ real-valued functions on $M$.
-/

public section

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff NNReal TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- Inside the extended chart at `x`, any open neighbourhood `U` of `x` contains the chart preimage
of a closed ball `closedBall (extChartAt 𝓘(ℝ, E) x x) r` of positive radius contained in the chart
target. -/
private theorem exists_closedBall_subset_chart_and_open (x : M) {U : Set M} (hU : IsOpen U)
    (hxU : x ∈ U) :
    ∃ r > 0, closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target ∧
      (extChartAt 𝓘(ℝ, E) x).symm '' closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆ U := by
  set φ := extChartAt 𝓘(ℝ, E) x
  have ht : φ.target ∈ 𝓝 (φ x) := extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x
  have hsymm : ContinuousAt φ.symm (φ x) := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x
  have hpre : φ.symm ⁻¹' U ∈ 𝓝 (φ x) := by
    refine hsymm.preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact hU.mem_nhds hxU
  obtain ⟨r, hr, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem ht hpre)
  refine ⟨r, hr, hsub.trans inter_subset_left, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (hsub hp).2

/-- **Local chart translation diffeomorphism family.** Given a point `x` in an open set `U` of a
compact Hausdorff boundaryless $C^\infty$ manifold `M`, there exist `r > 0`, `δ > 0`, and a
weak-Whitney continuous family `τ : E → (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)` of $C^2$ diffeomorphisms
supported in the chart preimage of `closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆ U`, with `τ 0 = id`,
such that for `‖d‖ < δ`, `τ d` translates by `d` in chart coordinates on the inner half-ball of
radius `r / 2`. -/
theorem exists_chart_translation_diffeomorph_family [CompactSpace M] (x : M) {U : Set M}
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ r > 0, ∃ δ > 0, ∃ τ : E → (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
      closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target ∧
      (extChartAt 𝓘(ℝ, E) x).symm '' closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆ U ∧
      Continuous τ ∧
      τ 0 = Diffeomorph.refl 𝓘(ℝ, E) M 2 ∧
      (∀ d, ∀ z ∉ (extChartAt 𝓘(ℝ, E) x).symm '' closedBall (extChartAt 𝓘(ℝ, E) x x) r,
        τ d z = z) ∧
      ∀ d, ‖d‖ < δ → ∀ z, z ∈ (extChartAt 𝓘(ℝ, E) x).source →
        extChartAt 𝓘(ℝ, E) x z ∈ closedBall (extChartAt 𝓘(ℝ, E) x x) (r / 2) →
        τ d z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
          extChartAt 𝓘(ℝ, E) x (τ d z) = extChartAt 𝓘(ℝ, E) x z + d := by
  set φ := extChartAt 𝓘(ℝ, E) x
  set c := φ x
  obtain ⟨r, hr, hrt, hrU⟩ := exists_closedBall_subset_chart_and_open (E := E) x hU hxU
  have hK : IsCompact (closedBall c r) := isCompact_closedBall c r
  have hKt : closedBall c r ⊆ interior φ.target := by
    rwa [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).interior_eq]
  let ρ : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport
    (ρ.contDiff (n := 1)) one_ne_zero
  set B : ℝ := min (1 / (2 * (L + 1))) (r / 2) with hB
  have hB0 : 0 < B := lt_min (by positivity) (by positivity)
  have hLB : (L : ℝ) * B < 1 := by
    calc (L : ℝ) * B ≤ (L : ℝ) * (1 / (2 * (L + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) L.coe_nonneg
      _ < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]
          linarith [L.coe_nonneg]
  have hBr : B ≤ r / 2 := min_le_right _ _
  let χ : ContDiffBump (0 : E) := ⟨B / 2, B, by positivity, by linarith⟩
  let κ : E → E := fun d ↦ χ d • d
  have hκ (d : E) : ‖κ d‖ < B ∨ κ d = 0 := by
    by_cases hd : ‖d‖ < B
    · left
      calc ‖κ d‖ = χ d * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        _ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg d)
        _ < B := by rwa [one_mul]
    · right
      simp [κ, χ.zero_of_le_dist (by simpa using hd)]
  have hlip (d : E) : LipschitzWith (L * ‖κ d‖₊) fun p ↦ ρ p • κ d := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hL.dist_le_mul p q) (norm_nonneg _)
  have hlt (d : E) : L * ‖κ d‖₊ < 1 := by
    rcases hκ d with h | h
    · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one]
      exact (mul_le_mul_of_nonneg_left h.le L.coe_nonneg).trans_lt hLB
    · simp [h]
  have hτ₀ (d : E) := ContDiff.exists_diffeomorph_apply_eq_add_of_lipschitzWith
    (u := fun p ↦ ρ p • κ d) (n := (2 : WithTop ℕ∞)) (ρ.contDiff.smul contDiff_const)
    (by decide) (hlip d) (hlt d)
  choose τ₀ hτ₀ using hτ₀
  have hτ₀_fix : ∀ d, ∀ p ∉ closedBall c r, τ₀ d p = p := fun d p hp ↦ by
    have hpb : p ∉ ball c r := fun h ↦ hp (ball_subset_closedBall h)
    rw [hτ₀, ρ.zero_of_le_dist (by simpa [mem_ball] using hpb), zero_smul, add_zero]
  have hτ₀_smooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 2
      (fun q : E × E ↦ τ₀ q.1 q.2) := by
    have hcd : ContDiff ℝ 2 (fun q : E × E ↦ τ₀ q.1 q.2) := by
      simp only [hτ₀]
      exact contDiff_snd.add ((ρ.contDiff.comp contDiff_snd).smul
        ((χ.contDiff.smul contDiff_id).comp contDiff_fst))
    exact hcd.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  let τ : E → (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :=
    fun d ↦ (τ₀ d).chartExtend x hK hKt (hτ₀_fix d)
  refine ⟨r, hr, B / 2, by positivity, τ, hrt, hrU, ?_, ?_, ?_, ?_⟩
  · exact (Diffeomorph.contMDiff_chartExtend (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (hK := hK) (hKt := hKt) hτ₀_smooth hτ₀_fix).continuous_diffeomorphWeakWhitney
  · ext z
    have h0 : (τ₀ 0 : E → E) = id := funext fun p ↦ by simp [hτ₀, κ]
    simp only [τ, Diffeomorph.coe_chartExtend, h0, TauCeti.chartExtend_id, id_eq,
      Diffeomorph.coe_refl]
  · intro d z hz
    exact Diffeomorph.chartExtend_eq_self hz
  · intro d hd z hzs hzb
    have hdB : d ∈ closedBall (0 : E) (B / 2) := mem_closedBall_zero_iff.2 hd.le
    have hτ₀p : τ₀ d (φ z) = φ z + d := by
      rw [hτ₀, ρ.one_of_mem_closedBall hzb, one_smul]
      simp only [κ, χ.one_of_mem_closedBall hdB, one_smul]
    have hmem : φ z + d ∈ closedBall c r := by
      rw [mem_closedBall] at hzb ⊢
      calc dist (φ z + d) c ≤ dist (φ z + d) (φ z) + dist (φ z) c := dist_triangle _ _ _
        _ = ‖d‖ + dist (φ z) c := by rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ B / 2 + r / 2 := add_le_add hd.le hzb
        _ ≤ r := by linarith
    have htarget : φ z + d ∈ φ.target := hrt hmem
    have hτz : τ d z = φ.symm (φ z + d) := by
      rw [show τ d z = TauCeti.chartExtend 𝓘(ℝ, E) (τ₀ d) x z by
        simp only [τ, Diffeomorph.coe_chartExtend]]
      rw [TauCeti.chartExtend_of_mem hzs, hτ₀p]
    rw [hτz]
    exact ⟨φ.map_target htarget, φ.right_inv htarget⟩

/-- **Local chart linear diffeomorphism family.** Given a point `x` in an open set `U` of a compact
Hausdorff boundaryless $C^\infty$ manifold `M` and a continuous linear endomorphism `L : E →L[ℝ] E`,
there exist `δ > 0` and a weak-Whitney continuous family
`σ : ℝ → (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)` of $C^2$ diffeomorphisms supported in `U`, fixing `x`, with
`σ 0 = id`, whose chart representation has Fréchet derivative `id + t • L` at `extChartAt x x` for
all `|t| < δ`. -/
theorem exists_chart_linear_diffeomorph_family [CompactSpace M] (x : M) {U : Set M}
    (hU : IsOpen U) (hxU : x ∈ U) (L : E →L[ℝ] E) :
    ∃ δ > 0, ∃ σ : ℝ → (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
      Continuous σ ∧
      σ 0 = Diffeomorph.refl 𝓘(ℝ, E) M 2 ∧
      (∀ t, ∀ z ∉ U, σ t z = z) ∧
      (∀ t, σ t x = x) ∧
      ∀ t, |t| < δ →
        fderiv ℝ (extChartAt 𝓘(ℝ, E) x ∘ σ t ∘ (extChartAt 𝓘(ℝ, E) x).symm)
          (extChartAt 𝓘(ℝ, E) x x) = ContinuousLinearMap.id ℝ E + t • L := by
  set φ := extChartAt 𝓘(ℝ, E) x
  set c := φ x
  obtain ⟨r, hr, hrt, hrU⟩ := exists_closedBall_subset_chart_and_open (E := E) x hU hxU
  have hK : IsCompact (closedBall c r) := isCompact_closedBall c r
  have hKt : closedBall c r ⊆ interior φ.target := by
    rwa [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).interior_eq]
  let ρ : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  let v : E → E := fun p ↦ ρ p • L (p - c)
  have hv_cd : ContDiff ℝ ∞ v :=
    ρ.contDiff.smul (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hv_cs : HasCompactSupport v := ρ.hasCompactSupport.smul_right
  obtain ⟨K, hKlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hv_cs
    (hv_cd.of_le (by decide) : ContDiff ℝ 1 v) one_ne_zero
  set B : ℝ := 1 / (2 * (K + 1)) with hB
  have hB0 : 0 < B := by positivity
  have hKB : (K : ℝ) * B < 1 := by
    rw [hB, mul_one_div, div_lt_one (by positivity)]
    linarith [K.coe_nonneg]
  let χ : ContDiffBump (0 : ℝ) := ⟨B / 2, B, by positivity, by linarith⟩
  let α : ℝ → ℝ := fun t ↦ χ t * t
  have hα (t : ℝ) : |α t| < B ∨ α t = 0 := by
    by_cases ht : |t| < B
    · left
      calc |α t| = χ t * |t| := by rw [abs_mul, abs_of_nonneg χ.nonneg]
        _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg t)
        _ < B := by rwa [one_mul]
    · right
      simp [α, χ.zero_of_le_dist (by simpa [Real.dist_eq] using ht)]
  have hlip (t : ℝ) : LipschitzWith (‖α t‖₊ * K) fun p ↦ α t • v p := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hKlip.dist_le_mul p q) (norm_nonneg _)
  have hlt (t : ℝ) : ‖α t‖₊ * K < 1 := by
    rcases hα t with h | h
    · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one,
        mul_comm]
      exact (mul_le_mul_of_nonneg_left h.le K.coe_nonneg).trans_lt hKB
    · simp [h]
  have hσ₀ (t : ℝ) := ContDiff.exists_diffeomorph_apply_eq_add_of_lipschitzWith
    (u := fun p ↦ α t • v p) (n := (2 : WithTop ℕ∞))
    (contDiff_const.smul (hv_cd.of_le (by decide))) (by decide) (hlip t) (hlt t)
  choose σ₀ hσ₀ using hσ₀
  have hσ₀_fix : ∀ t, ∀ p ∉ closedBall c r, σ₀ t p = p := fun t p hp ↦ by
    have hpb : p ∉ ball c r := fun h ↦ hp (ball_subset_closedBall h)
    rw [hσ₀, show v p = 0 by simp [v, ρ.zero_of_le_dist (by simpa [mem_ball] using hpb)],
      smul_zero, add_zero]
  have hσ₀_c : ∀ t, σ₀ t c = c := fun t ↦ by simp [hσ₀, v]
  have hσ₀_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 2
      (fun q : ℝ × E ↦ σ₀ q.1 q.2) := by
    have hcd : ContDiff ℝ 2 (fun q : ℝ × E ↦ σ₀ q.1 q.2) := by
      simp only [hσ₀]
      exact contDiff_snd.add
        (((χ.contDiff.mul contDiff_id).comp contDiff_fst).smul
          ((hv_cd.of_le (by decide)).comp contDiff_snd))
    exact hcd.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  let σ : ℝ → (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :=
    fun t ↦ (σ₀ t).chartExtend x hK hKt (hσ₀_fix t)
  refine ⟨B / 2, by positivity, σ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Diffeomorph.contMDiff_chartExtend (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ))
      (hK := hK) (hKt := hKt) hσ₀_smooth hσ₀_fix).continuous_diffeomorphWeakWhitney
  · ext z
    have h0 : (σ₀ 0 : E → E) = id := funext fun p ↦ by simp [hσ₀, α]
    simp only [σ, Diffeomorph.coe_chartExtend, h0, TauCeti.chartExtend_id, id_eq,
      Diffeomorph.coe_refl]
  · intro t z hz
    exact Diffeomorph.chartExtend_eq_self fun h ↦ hz (hrU h)
  · intro t
    have hx : x = φ.symm c := (φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) x)).symm
    have hc : c ∈ φ.target := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
    conv_lhs => rw [hx]
    rw [Diffeomorph.chartExtend_extChartAt_symm hc, hσ₀_c, ← hx]
  · intro t ht
    have htB : t ∈ closedBall (0 : ℝ) (B / 2) := by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact ht.le
    have hαt : α t = t := by simp [α, χ.one_of_mem_closedBall htB]
    have hW_mem : ball c (r / 2) ∩ (σ₀ t) ⁻¹' φ.target ∈ 𝓝 c := by
      refine Filter.inter_mem (ball_mem_nhds c (by positivity)) ?_
      refine (σ₀ t).continuous.continuousAt.preimage_mem_nhds ?_
      rw [hσ₀_c]
      exact extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x
    have hev : (φ ∘ σ t ∘ φ.symm) =ᶠ[𝓝 c] fun p ↦ p + t • L (p - c) := by
      filter_upwards [hW_mem] with p ⟨hp_ball, hp_tgt⟩
      have hp_cb : p ∈ closedBall c (r / 2) := ball_subset_closedBall hp_ball
      have hp_t : p ∈ φ.target := hrt (closedBall_subset_closedBall (by linarith) hp_cb)
      simp only [Function.comp_apply]
      rw [Diffeomorph.chartExtend_extChartAt_symm hp_t, φ.right_inv hp_tgt, hσ₀, hαt]
      simp only [v, ρ.one_of_mem_closedBall hp_cb, one_smul]
    have hfd : HasFDerivAt (fun p ↦ p + t • L (p - c)) (ContinuousLinearMap.id ℝ E + t • L) c := by
      have h1 : HasFDerivAt (fun p : E ↦ p - c) (ContinuousLinearMap.id ℝ E) c := by
        simpa only [Pi.sub_def, id_eq, sub_zero] using
          (hasFDerivAt_id c).sub (hasFDerivAt_const c c)
      have h2 : HasFDerivAt (fun p : E ↦ L (p - c)) L c := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using L.hasFDerivAt.comp c h1
      exact (hasFDerivAt_id c).add (h2.const_smul t)
    exact (hfd.congr_of_eventuallyEq hev).fderiv

/-- **Local $C^2$ function with prescribed differential.** Given a point `x` in an open set `U` of
a Hausdorff boundaryless $C^\infty$ manifold `M` and a continuous linear functional
`ℓ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ`, there exists `h : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` vanishing
outside `U` and at `x` with `mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h x = ℓ`. -/
theorem exists_contMDiffMap_zero_mfderiv_eq (x : M) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    (ℓ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    ∃ h : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ z ∉ U, h z = 0) ∧
      h x = 0 ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h x = ℓ := by
  set φ := extChartAt 𝓘(ℝ, E) x
  set c := φ x
  obtain ⟨r, hr, hrt, hrU⟩ := exists_closedBall_subset_chart_and_open (E := E) x hU hxU
  let ρ : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  let ℓ' : E →L[ℝ] ℝ := ℓ
  let w : E → ℝ := fun p ↦ ρ p * ℓ' (p - c)
  have hw_cd : ContDiff ℝ 2 w :=
    (ρ.contDiff (n := 2)).mul
      ((ℓ'.contDiff (n := 2)).comp (contDiff_id.sub contDiff_const))
  have hw_cs : HasCompactSupport w := ρ.hasCompactSupport.mul_right
  have hw_supp : tsupport w ⊆ closedBall c r :=
    (tsupport_mul_subset_left (f := ρ) (g := fun p ↦ ℓ' (p - c))).trans (by
      rw [ρ.tsupport_eq])
  obtain ⟨u, hu, _, hu_supp, hu_symm⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := 𝓘(ℝ, E)) (n := 2) (c := x)
      hw_cd hw_cs (hw_supp.trans hrt)
  refine ⟨⟨u, hu⟩, ?_, ?_, ?_⟩
  · intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hzu
    exact hz (hrU (Set.image_mono hw_supp (hu_supp hzu)))
  · have hc : c ∈ φ.target := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
    have hx : x = φ.symm c := (φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) x)).symm
    change u x = 0
    rw [hx, hu_symm c hc]
    simp [w]
  · have hev : (u ∘ φ.symm) =ᶠ[𝓝 c] fun p ↦ ℓ' (p - c) := by
      filter_upwards [ball_mem_nhds c (by positivity : 0 < r / 2)] with p hp
      have hpcb : p ∈ closedBall c (r / 2) := ball_subset_closedBall hp
      have hpt : p ∈ φ.target := hrt (closedBall_subset_closedBall (by linarith) hpcb)
      change u (φ.symm p) = ℓ' (p - c)
      rw [hu_symm p hpt]
      simp [w, ρ.one_of_mem_closedBall hpcb]
    have hfd : HasFDerivAt (fun p : E ↦ ℓ' (p - c)) ℓ' c := by
      have h1 : HasFDerivAt (fun p : E ↦ p - c) (ContinuousLinearMap.id ℝ E) c := by
        simpa only [Pi.sub_def, id_eq, sub_zero] using
          (hasFDerivAt_id c).sub (hasFDerivAt_const c c)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using ℓ'.hasFDerivAt.comp c h1
    have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x :=
      hu.contMDiffAt.mdifferentiableAt (by decide)
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x = ℓ
    rw [hmd.mfderiv_eq_fderiv_extChartAt_conj rfl]
    exact (hfd.congr_of_eventuallyEq hev).fderiv

/-- **Smooth cutoff on a compact set.** Given a compact set `K` contained in an open set `U` of a
Hausdorff boundaryless $C^\infty$ manifold `M`, there exists `β : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯`
equal to `1` on `K` and vanishing outside `U`. -/
theorem exists_contMDiffMap_one_on_compact {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ β : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ z ∈ K, β z = 1) ∧ (∀ z ∉ U, β z = 0) := by
  obtain ⟨σ, hσ, h1, _, hsupp, _⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E) hU hKU
  refine ⟨⟨σ, hσ.of_le (by decide)⟩, ?_, ?_⟩
  · intro z hz
    exact h1.self_of_nhdsSet z hz
  · intro z hz
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hz (hsupp h)

/-- **Chart-coordinate $C^2$ function on a compact set.** Given a chart center `x₀`, a compact set
`D` contained in an open subset `V ⊆ (extChartAt 𝓘(ℝ, E) x₀).source`, and a continuous linear
functional `ℓ : E →L[ℝ] ℝ`, there exists `ψ : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` vanishing outside `V`
and agreeing with `z ↦ ℓ (extChartAt 𝓘(ℝ, E) x₀ z)` on `D`. -/
theorem exists_contMDiffMap_chartCoord_on_compact (x₀ : M) {D V : Set M} (hD : IsCompact D)
    (hV : IsOpen V) (hDV : D ⊆ V) (hVs : V ⊆ (extChartAt 𝓘(ℝ, E) x₀).source) (ℓ : E →L[ℝ] ℝ) :
    ∃ ψ : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ z ∉ V, ψ z = 0) ∧
      (∀ z ∈ D, ψ z = ℓ (extChartAt 𝓘(ℝ, E) x₀ z)) := by
  obtain ⟨σ, hσ, h1, _, hsupp, _⟩ :=
    hD.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E) hV hDV
  let f : M → ℝ := fun z ↦ σ z * ℓ (extChartAt 𝓘(ℝ, E) x₀ z)
  have hf_supp : tsupport f ⊆ V :=
    (tsupport_mul_subset_left (f := σ) (g := fun z ↦ ℓ (extChartAt 𝓘(ℝ, E) x₀ z))).trans hsupp
  have hf_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f := by
    refine contMDiff_of_tsupport fun z hz ↦ ?_
    have hzs : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := hVs (hf_supp hz)
    refine (hσ.of_le (by decide)).contMDiffAt.mul ?_
    exact (ℓ.contDiff (n := 2)).contMDiff.contMDiffAt.comp z
      ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀)
        (by rwa [extChartAt_source] at hzs)).of_le (by decide))
  refine ⟨⟨f, hf_cd⟩, ?_, ?_⟩
  · intro z hz
    change σ z * ℓ (extChartAt 𝓘(ℝ, E) x₀ z) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hsupp h)), zero_mul]
  · intro z hz
    change σ z * ℓ (extChartAt 𝓘(ℝ, E) x₀ z) = _
    rw [h1.self_of_nhdsSet z hz, one_mul]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Continuity of finite affine combinations in the weak Whitney $C^2$ topology.** For any finite
family `ψ : ι → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` and base function `g`, the affine map
`a ↦ g + ∑ i, a i • ψ i` is continuous into the weak Whitney $C^2$ topology. -/
theorem continuous_linearCombination_contMDiffMap {ι : Type*} [Fintype ι]
    (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (ψ : ι → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    Continuous (fun a : ι → ℝ ↦ g + ∑ i : ι, a i • ψ i) := by
  have : ContinuousSMul ℝ C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ContMDiffMap.withSeminorms_manifoldWeakWhitney.continuousSMul
  have hsum : ∀ s : Finset ι, Continuous (fun a : ι → ℝ ↦ ∑ i ∈ s, a i • ψ i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert j s hj ih =>
      have hterm : Continuous (fun a : ι → ℝ ↦ a j • ψ j) :=
        (continuous_apply j).smul continuous_const
      have hstep : (fun a : ι → ℝ ↦ ∑ i ∈ insert j s, a i • ψ i) =
          fun a ↦ a j • ψ j + ∑ i ∈ s, a i • ψ i := funext fun a ↦ Finset.sum_insert hj
      rw [hstep]
      exact hterm.add ih
  exact continuous_const.add (hsum Finset.univ)

end Dynamics

end
end
