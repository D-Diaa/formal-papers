/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Geometry.Complex.KobayashiMetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Royden's Integral Theorem and Metric Topology of Kobayashi Domains

This module develops Royden's infinitesimal-to-global theory linking the infinitesimal
Kobayashi–Royden pseudometric `Complex.kobayashiMetric` and the global chain Kobayashi
pseudodistance `Complex.kobayashiDistOn` on open subsets of an arbitrary complex normed space `E`,
proved under standard Lean axioms:

1. **Analytic-chain connectivity (`Complex.nonempty_kobayashiChain_of_isOpen_isPreconnected`)**:
   every pair of points in an open preconnected set `U ⊆ E` is joined by a finite analytic chain.
2. **Hahn–Banach Euclidean lower bound (`Complex.div_le_kobayashiMetric_of_subset_ball`)**:
   if `U ⊆ ball c R`, then `‖v‖ / (2 * R) ≤ kobayashiMetric U z v` for all `z ∈ U` and `v ∈ E`.
3. **Upper semicontinuity and curve integrability
   (`Complex.upperSemicontinuousOn_kobayashiMetric`,
   `Complex.integrableOn_kobayashiMetric_comp_of_contDiffOn`)**:
   `(p, v) ↦ kobayashiMetric U p v` is upper semicontinuous on `U ×ˢ Set.univ`, hence Borel
   measurable and Lebesgue integrable along every `C¹` curve in `U`.
4. **Royden's integral theorem (`Complex.kobayashiDistOn_le_integral_kobayashiMetric`,
   `Complex.kobayashiDistOn_eq_iInf_integral_kobayashiMetric`)**:
   `kobayashiDistOn U p q` equals the infimum of the integrated Kobayashi–Royden length over all
   `C¹` curves joining `p` to `q` in an open preconnected set `U`.
5. **Infinitesimal comparison and bounded-domain metric topology
   (`Complex.kobayashiDistOn_le_mul_of_kobayashiMetric_le`, `Complex.kobayashiDomainMetricSpace`,
   `Complex.kobayashiDomainHomeomorphSubtype`)**:
   pointwise bounds on `kobayashiMetric` integrate to global bounds on `kobayashiDistOn`, and any
   bounded open preconnected set `U ⊆ E` carries a genuine Kobayashi metric space structure whose
   topology agrees with the ambient norm subspace topology, without any convexity hypothesis.

## Main declarations

* `Complex.nonempty_kobayashiChain_of_isOpen_isPreconnected`
* `Complex.div_le_kobayashiMetric_of_subset_ball`
* `Complex.upperSemicontinuousOn_kobayashiMetric`
* `Complex.integrableOn_kobayashiMetric_comp_of_contDiffOn`,
  `Complex.intervalIntegrable_kobayashiMetric_comp_of_contDiffOn`,
  `Complex.integrableOn_kobayashiMetric_comp_of_contDiff`,
  `Complex.intervalIntegrable_kobayashiMetric_comp_of_contDiff`
* `Complex.kobayashiDistOn_le_integral_kobayashiMetric`,
  `Complex.kobayashiDistOn_le_integral_kobayashiMetric_of_contDiff`,
  `Complex.kobayashiDistOn_eq_iInf_integral_kobayashiMetric`
* `Complex.kobayashiDistOn_le_mul_of_kobayashiMetric_le`
* `Complex.kobayashiDomainMetricSpace`, `Complex.kobayashiDomainMetricSpace_dist_eq`,
  `Complex.kobayashiDomainHomeomorphSubtype`, `Complex.kobayashiDomainHomeomorphSubtype_apply`,
  `Complex.kobayashiDomainHomeomorphSubtype_symm_apply`
* `Complex.sInf_integral_kobayashiMetric_unitDisc_zero_half`,
  `Complex.sInf_integral_kobayashiMetric_univ_zero_one`

## References

* H. L. Royden, *Remarks on the Kobayashi metric*, Lecture Notes in Math. **185** (1971), 125–137.
* T. J. Barth, *The Kobayashi distance induces the standard topology*, Proc. Amer. Math. Soc.
  **35** (1972), 439–441.
* S. Kobayashi, *Hyperbolic Complex Spaces*, Grundlehren Math. Wiss. **318**, Springer, 1998.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Complex

section ChainAndLowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On any open preconnected subset `U` of a complex normed space `E`, every pair of points
`x, y ∈ U` is joined by a finite analytic Kobayashi chain in `U`. -/
theorem nonempty_kobayashiChain_of_isOpen_isPreconnected {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    Nonempty (KobayashiChain U x y) := by
  let A : Set E := {w ∈ U | Nonempty (KobayashiChain U x w)}
  let B : Set E := {w ∈ U | ¬ Nonempty (KobayashiChain U x w)}
  have hA_open : IsOpen A := Metric.isOpen_iff.mpr fun w ⟨hwU, ⟨c₁⟩⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w hwU
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz,
      let ⟨c₂, _⟩ := exists_kobayashiChain_of_ball_subset hr hball hz; ⟨c₁.append c₂⟩⟩⟩
  have hB_open : IsOpen B := Metric.isOpen_iff.mpr fun w ⟨hwU, hnw⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w hwU
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz, fun ⟨c₁⟩ ↦ hnw
      (let ⟨c₂, _⟩ := exists_kobayashiChain_of_ball_subset hr hball hz
       ⟨c₁.append c₂.reverse⟩)⟩⟩
  have hcov : U ⊆ A ∪ B := fun w hw ↦ by
    by_cases h : Nonempty (KobayashiChain U x w)
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  have hdisj : U ∩ (A ∩ B) = ∅ := by
    ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨-, ⟨-, h₁⟩, ⟨-, h₂⟩⟩; exact h₂ h₁
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn A B hA_open hB_open hcov hdisj with
    hUA | hUB
  · exact (hUA hy).2
  · exact False.elim ((hUB hx).2 ⟨KobayashiChain.nil U x⟩)

/-- **Hahn–Banach Euclidean lower bound for `Complex.kobayashiMetric`**: if an open set `U ⊆ E`
satisfies `‖w - c‖ < R` for all `w ∈ U` (`0 < R`), then `‖v‖ / (2 * R) ≤ kobayashiMetric U z v`
for every `z ∈ U` and `v ∈ E`. -/
theorem div_le_kobayashiMetric_of_subset_ball {U : Set E} (hU : IsOpen U) {c : E} {R : ℝ}
    (hR : 0 < R) (hsub : ∀ w ∈ U, ‖w - c‖ < R) {z : E} (hz : z ∈ U) (v : E) :
    ‖v‖ / (2 * R) ≤ kobayashiMetric U z v := by
  by_cases hv : v = 0
  · subst hv; rw [norm_zero, zero_div]; exact kobayashiMetric_nonneg U z 0
  · obtain ⟨L, hL_norm, hL_val⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
    have h2R : 0 < 2 * R := by positivity
    let α : ℂ := ((2 * R : ℝ) : ℂ)⁻¹
    let f : E → ℂ := fun w ↦ α * L (w - z)
    have hf_at : ∀ w : E, HasFDerivAt f (α • L) w := fun w ↦ by
      simpa [f, smul_eq_mul] using
        (L.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const z)).const_mul α
    have hf_diff : DifferentiableOn ℂ f U :=
      fun w _ ↦ (hf_at w).differentiableAt.differentiableWithinAt
    have hf_maps : MapsTo f U (ball (0 : ℂ) 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      have hdist : ‖w - z‖ < 2 * R := by
        calc ‖w - z‖ = ‖(w - c) - (z - c)‖ := by congr 1; abel
          _ ≤ ‖w - c‖ + ‖z - c‖ := norm_sub_le _ _
          _ < R + R := add_lt_add (hsub w hw) (hsub z hz)
          _ = 2 * R := by ring
      have hLw : ‖L (w - z)‖ ≤ ‖w - z‖ := by simpa [hL_norm] using L.le_opNorm (w - z)
      dsimp only [f, α]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2R.le]
      calc (2 * R)⁻¹ * ‖L (w - z)‖ ≤ (2 * R)⁻¹ * ‖w - z‖ :=
            mul_le_mul_of_nonneg_left hLw (inv_nonneg.mpr h2R.le)
        _ < (2 * R)⁻¹ * (2 * R) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr h2R)
        _ = 1 := inv_mul_cancel₀ h2R.ne'
    have hcomp := kobayashiMetric_comp_le hU hz hf_diff hf_maps v
    have hfz : f z = 0 := by simp [f]
    have hfd : fderiv ℂ f z v = α * (‖v‖ : ℂ) := by
      rw [(hf_at z).fderiv]; simp [hL_val, smul_eq_mul]
    rw [hfz, hfd, kobayashiMetric_ball_zero_one_complex (mem_ball_self zero_lt_one)] at hcomp
    have hval : ‖α * (‖v‖ : ℂ)‖ / (1 - ‖(0 : ℂ)‖ ^ 2) = ‖v‖ / (2 * R) := by
      dsimp only [α]
      rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h2R.le,
        Real.norm_of_nonneg (norm_nonneg v), norm_zero, zero_pow two_ne_zero, sub_zero, div_one,
        inv_mul_eq_div]
    rwa [hval] at hcomp

end ChainAndLowerBound

section SemicontinuityAndIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Upper semicontinuity of `Complex.kobayashiMetric`** (Royden, 1971): for any open set
`U ⊆ E`, the map `(p, v) ↦ kobayashiMetric U p v` is upper semicontinuous on `U ×ˢ Set.univ`. -/
theorem upperSemicontinuousOn_kobayashiMetric {U : Set E} (hU : IsOpen U) :
    UpperSemicontinuousOn (fun pv : E × E ↦ kobayashiMetric U pv.1 pv.2) (U ×ˢ Set.univ) := by
  rintro ⟨p₀, v₀⟩ ⟨hp₀, -⟩ b hb
  dsimp only at hb
  rw [kobayashiMetric_def] at hb
  obtain ⟨α, ⟨hα_pos, g₀, hg₀_diff, hg₀_maps, hg₀_zero, hg₀_der⟩, hαb⟩ :=
    exists_lt_of_csInf_lt (kobayashiMetric_admissible_nonempty (hU.mem_nhds hp₀) v₀) hb
  have hb_pos : 0 < b := hα_pos.trans hαb
  have hdiv_pos : 0 < α / b := div_pos hα_pos hb_pos
  have hdiv_lt : α / b < 1 := (div_lt_one hb_pos).mpr hαb
  set s : ℝ := (1 + α / b) / 2 with hs_def
  have hs_pos : 0 < s := by linarith only [hdiv_pos, hs_def]
  have hs_lt_one : s < 1 := by linarith only [hdiv_lt, hs_def]
  have hαs_lt : α / s < b := by
    rw [div_lt_iff₀ hs_pos]
    exact ((div_lt_iff₀ hb_pos).mp (by linarith only [hdiv_lt, hs_def])).trans_eq (mul_comm s b)
  let K : Set E := g₀ '' closedBall (0 : ℂ) s
  have hK_sub_ball : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hs_lt_one
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
      (hg₀_diff.continuousOn.mono hK_sub_ball)
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    hK_comp.exists_thickening_subset_open hU (image_subset_iff.mpr fun ζ hζ ↦
      hg₀_maps (hK_sub_ball hζ))
  have hsa_pos : 0 < s / α := div_pos hs_pos hα_pos
  let δ : ℝ := min (η / 2) (η / (2 * (s / α)))
  have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) (div_pos hη_pos (by positivity))
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  filter_upwards [Metric.ball_mem_nhds (p₀, v₀) hδ_pos] with ⟨p, v⟩ hpv
  dsimp only
  rw [Metric.mem_ball, Prod.dist_eq] at hpv
  have hp_lt : ‖p - p₀‖ < η / 2 := by
    simpa [dist_eq_norm] using ((le_max_left _ _).trans_lt hpv).trans_le (min_le_left _ _)
  have hv_lt : s / α * ‖v - v₀‖ < η / 2 := by
    have hd' : ‖v - v₀‖ < η / (2 * (s / α)) := by
      simpa [dist_eq_norm] using ((le_max_right _ _).trans_lt hpv).trans_le (min_le_right _ _)
    have hmul := mul_lt_mul_of_pos_left hd' hsa_pos
    rwa [show s / α * (η / (2 * (s / α))) = η / 2 by field_simp [hsa_pos.ne']] at hmul
  let g : ℂ → E := fun ζ ↦ g₀ ((s : ℂ) * ζ) + (p - p₀) + (((s / α : ℝ) : ℂ) * ζ) • (v - v₀)
  have hscale_maps : MapsTo (fun ζ : ℂ ↦ (s : ℂ) * ζ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro ζ hζ; rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]; nlinarith
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ((hg₀_diff.comp (differentiable_id.const_mul (s : ℂ)).differentiableOn hscale_maps).add
      (differentiableOn_const (p - p₀))).add
      (((differentiable_id.const_mul (((s / α : ℝ) : ℂ))).smul_const (v - v₀)).differentiableOn)
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) U := fun ζ hζ ↦ hη_sub <| by
    rw [Metric.mem_thickening_iff]
    have hζ_norm : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hsζ_mem : (s : ℂ) * ζ ∈ closedBall (0 : ℂ) s := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      nlinarith [norm_nonneg ζ]
    refine ⟨g₀ ((s : ℂ) * ζ), mem_image_of_mem g₀ hsζ_mem, ?_⟩
    rw [dist_eq_norm, show g ζ - g₀ ((s : ℂ) * ζ) =
      (p - p₀) + (((s / α : ℝ) : ℂ) * ζ) • (v - v₀) by dsimp [g]; abel]
    have hterm : ‖(((s / α : ℝ) : ℂ) * ζ) • (v - v₀)‖ ≤ s / α * ‖v - v₀‖ := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsa_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) hζ_norm.le) hsa_pos.le
    calc ‖(p - p₀) + (((s / α : ℝ) : ℂ) * ζ) • (v - v₀)‖
        ≤ ‖p - p₀‖ + ‖(((s / α : ℝ) : ℂ) * ζ) • (v - v₀)‖ := norm_add_le _ _
      _ ≤ ‖p - p₀‖ + s / α * ‖v - v₀‖ := add_le_add_right hterm _
      _ < η / 2 + η / 2 := add_lt_add hp_lt hv_lt
      _ = η := add_halves η
  have hg_der : HasDerivAt g ((α / s)⁻¹ • v) 0 := by
    have hg₀_at : HasDerivAt g₀ (α⁻¹ • v₀) ((s : ℂ) * 0) := by
      rw [mul_zero, ← hg₀_der]
      exact (hg₀_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hd₁ : HasDerivAt (fun ζ : ℂ ↦ g₀ ((s : ℂ) * ζ)) ((s / α) • v₀) 0 := by
      have hcomp := hg₀_at.scomp 0 (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (s : ℂ))
      rwa [Complex.coe_smul, smul_smul, ← div_eq_mul_inv] at hcomp
    have hd₃ : HasDerivAt (fun ζ : ℂ ↦ (((s / α : ℝ) : ℂ) * ζ) • (v - v₀))
        ((s / α) • (v - v₀)) 0 := by
      have h := ((hasDerivAt_id (0 : ℂ)).const_mul (((s / α : ℝ) : ℂ))).smul_const (v - v₀)
      rwa [mul_one, Complex.coe_smul] at h
    have hsum := (hd₁.add (hasDerivAt_const 0 (p - p₀))).add hd₃
    refine hsum.congr_deriv ?_
    rw [add_zero, ← smul_add, add_sub_cancel, inv_div]
  have hbd : BddBelow {α' : ℝ | 0 < α' ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      MapsTo g (ball (0 : ℂ) 1) U ∧ g 0 = p ∧ deriv g 0 = α'⁻¹ • v} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  have hmem : α / s ∈ {α' : ℝ | 0 < α' ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      MapsTo g (ball (0 : ℂ) 1) U ∧ g 0 = p ∧ deriv g 0 = α'⁻¹ • v} :=
    ⟨div_pos hα_pos hs_pos, g, hg_diff, hg_maps, by simp [g, hg₀_zero], hg_der.deriv⟩
  rw [kobayashiMetric_def]
  exact (csInf_le hbd hmem).trans_lt hαs_lt

private lemma upperSemicontinuous_indicator_of_isClosed {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsClosed s) {f : X → ℝ} (hf_usc : UpperSemicontinuousOn f s)
    (hf_nn : ∀ x ∈ s, 0 ≤ f x) : UpperSemicontinuous (Set.indicator s f) := by
  intro x y hy
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs] at hy
    have hy_pos : 0 < y := (hf_nn x hxs).trans_lt hy
    filter_upwards [eventually_nhdsWithin_iff.mp (hf_usc x hxs y hy)] with z hz
    by_cases hzs : z ∈ s
    · rw [indicator_of_mem hzs]; exact hz hzs
    · rw [indicator_of_notMem hzs]; exact hy_pos
  · rw [indicator_of_notMem hxs] at hy
    filter_upwards [hs.isOpen_compl.mem_nhds hxs] with z hzs
    rw [indicator_of_notMem hzs]; exact hy

private lemma upperSemicontinuousOn_and_bdd_kobayashiMetric_comp {U : Set E} (hU : IsOpen U)
    {a b : ℝ} {γ v : ℝ → E} (hγ : ContinuousOn γ (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hmaps : MapsTo γ (Icc a b) U) :
    UpperSemicontinuousOn (fun t ↦ kobayashiMetric U (γ t) (v t)) (Icc a b) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, kobayashiMetric U (γ t) (v t) ≤ B := by
  have husc_prod := upperSemicontinuousOn_kobayashiMetric hU
  have husc : UpperSemicontinuousOn (fun t ↦ kobayashiMetric U (γ t) (v t)) (Icc a b) := by
    intro t₀ ht₀ y hy
    have htend : Tendsto (fun t ↦ (γ t, v t)) (𝓝[Icc a b] t₀)
        (𝓝[U ×ˢ Set.univ] (γ t₀, v t₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hγ t₀ ht₀).prodMk (hv t₀ ht₀),
        eventually_nhdsWithin_of_forall fun _ ht ↦ ⟨hmaps ht, trivial⟩⟩
    exact htend.eventually (husc_prod (γ t₀, v t₀) ⟨hmaps ht₀, trivial⟩ y hy)
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    (isCompact_Icc.image_of_continuousOn hγ).exists_thickening_subset_open
      hU (image_subset_iff.mpr hmaps)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  refine ⟨husc, max C 0 / r, div_nonneg (le_max_right C 0) hr_pos.le, fun t ht ↦ ?_⟩
  have hball : ball (γ t) r ⊆ U :=
    (Metric.ball_subset_thickening (mem_image_of_mem γ ht) r).trans hr_sub
  exact (kobayashiMetric_le_of_ball_subset hr_pos hball _).trans
    (div_le_div_of_nonneg_right ((hC t ht).trans (le_max_left C 0)) hr_pos.le)

private lemma integrableOn_kobayashiMetric_comp_of_continuousOn {U : Set E} (hU : IsOpen U)
    {a b : ℝ} {γ v : ℝ → E} (hγ : ContinuousOn γ (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hmaps : MapsTo γ (Icc a b) U) :
    IntegrableOn (fun t ↦ kobayashiMetric U (γ t) (v t)) (Icc a b) := by
  obtain ⟨husc, B, -, hB⟩ := upperSemicontinuousOn_and_bdd_kobayashiMetric_comp hU hγ hv hmaps
  let ψ : ℝ → ℝ := fun t ↦ kobayashiMetric U (γ t) (v t)
  have hmeas : Measurable (Set.indicator (Icc a b) ψ) :=
    (upperSemicontinuous_indicator_of_isClosed isClosed_Icc husc
      (fun _ _ ↦ kobayashiMetric_nonneg U _ _)).measurable
  have haesm : AEStronglyMeasurable ψ (volume.restrict (Icc a b)) :=
    hmeas.aestronglyMeasurable.congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using indicator_of_mem ht ψ
  refine IntegrableOn.of_bound measure_Icc_lt_top haesm B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (kobayashiMetric_nonneg U _ _)]
  exact hB t ht

/-- Along any `ContDiffOn ℝ 1` curve `γ : ℝ → E` mapping `Icc a b` (`a ≤ b`) into an open set `U`,
the infinitesimal Kobayashi–Royden speed `t ↦ kobayashiMetric U (γ t) (derivWithin γ (Icc a b) t)`
is Lebesgue integrable on `Icc a b`. -/
theorem integrableOn_kobayashiMetric_comp_of_contDiffOn {U : Set E} (hU : IsOpen U) {γ : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hmaps : Set.MapsTo γ (Set.Icc a b) U) :
    MeasureTheory.IntegrableOn
      (fun t ↦ kobayashiMetric U (γ t) (derivWithin γ (Set.Icc a b) t)) (Set.Icc a b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Set.Icc_self]; exact integrableOn_singleton (hx := by simp)
  · exact integrableOn_kobayashiMetric_comp_of_continuousOn hU hγ.continuousOn
      (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl) hmaps

/-- Interval integrability of `t ↦ kobayashiMetric U (γ t) (derivWithin γ (Icc a b) t)` on `a..b`
(`a ≤ b`) for a `ContDiffOn ℝ 1` curve in `U`. -/
theorem intervalIntegrable_kobayashiMetric_comp_of_contDiffOn {U : Set E} (hU : IsOpen U)
    {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hmaps : Set.MapsTo γ (Set.Icc a b) U) :
    IntervalIntegrable
      (fun t ↦ kobayashiMetric U (γ t) (derivWithin γ (Icc a b) t)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_kobayashiMetric_comp_of_contDiffOn hU hab hγ hmaps)

/-- Along any globally `ContDiff ℝ 1` curve `γ : ℝ → E` mapping `Icc a b` into an open set `U`,
`t ↦ kobayashiMetric U (γ t) (deriv γ t)` is Lebesgue integrable on `Icc a b`. -/
theorem integrableOn_kobayashiMetric_comp_of_contDiff {U : Set E} (hU : IsOpen U) {γ : ℝ → E}
    {a b : ℝ} (hγ : ContDiff ℝ 1 γ) (hmaps : Set.MapsTo γ (Set.Icc a b) U) :
    MeasureTheory.IntegrableOn (fun t ↦ kobayashiMetric U (γ t) (deriv γ t)) (Set.Icc a b) :=
  integrableOn_kobayashiMetric_comp_of_continuousOn hU hγ.continuous.continuousOn
    (hγ.continuous_deriv le_rfl).continuousOn hmaps

/-- Interval integrability of `t ↦ kobayashiMetric U (γ t) (deriv γ t)` on `a..b` (`a ≤ b`) for a
globally `ContDiff ℝ 1` curve in `U`. -/
theorem intervalIntegrable_kobayashiMetric_comp_of_contDiff {U : Set E} (hU : IsOpen U)
    {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hγ : ContDiff ℝ 1 γ)
    (hmaps : Set.MapsTo γ (Set.Icc a b) U) :
    IntervalIntegrable (fun t ↦ kobayashiMetric U (γ t) (deriv γ t)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_kobayashiMetric_comp_of_contDiff hU hγ hmaps)

end SemicontinuityAndIntegrability

section RoydenIntegralTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma artanh_le_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    Real.artanh x ≤ x + x ^ 2 := by
  have hden_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hderiv : ∀ u ∈ Icc (0 : ℝ) x,
      HasDerivWithinAt Real.artanh ((1 - u ^ 2)⁻¹ * 1) (Icc (0 : ℝ) x) u := fun u hu ↦ by
    have hu_mem : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ((hasDerivAt_id u).artanh hu_mem).hasDerivWithinAt
  have hbound : ∀ u ∈ Ico (0 : ℝ) x, ‖(1 - u ^ 2)⁻¹ * 1‖ ≤ (1 - x ^ 2)⁻¹ := fun u hu ↦ by
    have hu_den : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    rw [mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hu_den.le)]
    exact inv_anti₀ hden_pos (by nlinarith [hu.1, hu.2])
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound x ⟨hx0, le_rfl⟩
  rw [Real.artanh_zero, sub_zero, sub_zero, Real.norm_of_nonneg (Real.artanh_nonneg hx0),
    inv_mul_eq_div] at hmvt
  refine hmvt.trans ((div_le_iff₀ hden_pos).mpr ?_)
  have hid : (x + x ^ 2) * (1 - x ^ 2) - x = x ^ 2 * (1 - x - x ^ 2) := by ring
  have hfac : 0 ≤ x ^ 2 * (1 - x - x ^ 2) :=
    mul_nonneg (sq_nonneg x) (by nlinarith [sq_nonneg x])
  linarith

private lemma local_kobayashiDistOn_le_integral_of_lt {U : Set E} (hU : IsOpen U) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1)) (hmaps : MapsTo γ (Icc (0 : ℝ) 1) U) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Icc (0 : ℝ) 1))
    (hh_gt : ∀ t ∈ Icc (0 : ℝ) 1,
      kobayashiMetric U (γ t) (derivWithin γ (Icc (0 : ℝ) 1) t) < h t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      s ∈ ball t₀ δ → t ∈ ball t₀ δ →
        Nonempty (KobayashiChain U (γ s) (γ t)) ∧
          kobayashiDistOn U (γ s) (γ t) ≤ ∫ u in s..t, h u := by
  let I : Set ℝ := Icc (0 : ℝ) 1
  let v₀ : E := derivWithin γ I t₀
  have hψ_lt_h : kobayashiMetric U (γ t₀) v₀ < h t₀ := hh_gt t₀ ht₀
  have hψ_nn : 0 ≤ kobayashiMetric U (γ t₀) v₀ := kobayashiMetric_nonneg U _ _
  set β : ℝ := (kobayashiMetric U (γ t₀) v₀ + h t₀) / 2 with hβ_def
  have hψ_lt_β : kobayashiMetric U (γ t₀) v₀ < β := by linarith only [hψ_lt_h, hβ_def]
  have hβ_lt_h : β < h t₀ := by linarith only [hψ_lt_h, hβ_def]
  have hβ_pos : 0 < β := by linarith only [hψ_nn, hψ_lt_β]
  rw [kobayashiMetric_def] at hψ_lt_β
  obtain ⟨α, ⟨hα_pos, g₀, hg₀_diff, hg₀_maps, hg₀_zero, hg₀_der⟩, hα_lt_β⟩ :=
    exists_lt_of_csInf_lt (kobayashiMetric_admissible_nonempty (hU.mem_nhds (hmaps ht₀)) v₀)
      hψ_lt_β
  have hdiv_pos : 0 < α / β := div_pos hα_pos hβ_pos
  have hdiv_lt : α / β < 1 := (div_lt_one hβ_pos).mpr hα_lt_β
  set r₀ : ℝ := (1 + α / β) / 2 with hr₀_def
  have hr₀_pos : 0 < r₀ := by linarith only [hdiv_pos, hr₀_def]
  have hr₀_lt_one : r₀ < 1 := by linarith only [hdiv_lt, hr₀_def]
  set α' : ℝ := α / r₀
  have hα'_pos : 0 < α' := div_pos hα_pos hr₀_pos
  have hα'_lt_β : α' < β := by
    dsimp only [α']; rw [div_lt_iff₀ hr₀_pos]
    exact ((div_lt_iff₀ hβ_pos).mp (by linarith only [hdiv_lt, hr₀_def])).trans_eq (mul_comm r₀ β)
  set gap : ℝ := β - α'
  have hgap_pos : 0 < gap := sub_pos.mpr hα'_lt_β
  let K₀ : Set E := g₀ '' closedBall (0 : ℂ) r₀
  have hK₀_ball : closedBall (0 : ℂ) r₀ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr₀_lt_one
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    ((isCompact_closedBall (0 : ℂ) r₀).image_of_continuousOn
      (hg₀_diff.continuousOn.mono hK₀_ball)).exists_thickening_subset_open hU
      (image_subset_iff.mpr fun ζ hζ ↦ hg₀_maps (hK₀_ball hζ))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hh_cont t₀ ht₀) (h t₀ - β) (sub_pos.mpr hβ_lt_h)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hγ.continuousOn t₀ ht₀) (η / 2) (half_pos hη_pos)
  set ε₁ : ℝ := η * gap / 32
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousWithinAt_iff.mp
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc (zero_lt_one (α := ℝ))) le_rfl t₀ ht₀)
    ε₁ hε₁_pos
  have hg₀_at : HasDerivAt g₀ (α⁻¹ • v₀) 0 := by
    rw [← hg₀_der]
    exact (hg₀_diff.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  obtain ⟨ρ₄, hρ₄_pos, hρ₄⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hasDerivAt_iff_isLittleO.mp hg₀_at).bound (div_pos hε₁_pos hα_pos))
  let Δmax : ℝ := min (min (1 / (2 * α')) (gap / (2 * α' ^ 2))) (min (ρ₄ / α) (4 / gap))
  have hΔmax_pos : 0 < Δmax :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ (Δmax / 2))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hδ₃_pos (half_pos hΔmax_pos))
  refine ⟨δ, hδ_pos, fun s hs t ht hst hs_ball ht_ball ↦ ?_⟩
  rcases hst.eq_or_lt with rfl | hlt
  · refine ⟨⟨KobayashiChain.nil U (γ s)⟩, ?_⟩
    rw [kobayashiDistOn_self, intervalIntegral.integral_same]
  · set Δ : ℝ := t - s
    have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
    have hs_d1 : dist s t₀ < δ₁ :=
      (Metric.mem_ball.mp hs_ball).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hs_d2 : dist s t₀ < δ₂ :=
      (Metric.mem_ball.mp hs_ball).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hΔ_lt : Δ < Δmax := by
      have hs4 : |s - t₀| < Δmax / 2 := by
        simpa [Real.dist_eq] using
          (Metric.mem_ball.mp hs_ball).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have ht4 : |t - t₀| < Δmax / 2 := by
        simpa [Real.dist_eq] using
          (Metric.mem_ball.mp ht_ball).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_lt] at hs4 ht4; dsimp only [Δ]; linarith only [hs4.1, ht4.2]
    have hΔ_le1 : α' * Δ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (hΔ_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))) hα'_pos.le
      rwa [show α' * (1 / (2 * α')) = 1 / 2 by field_simp [hα'_pos.ne']] at hmul
    have hΔ_le2 : (α' * Δ) ^ 2 ≤ gap / 2 * Δ := by
      have hmul := mul_le_mul_of_nonneg_left
        (hΔ_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))) (pow_nonneg hα'_pos.le 2)
      rw [show α' ^ 2 * (gap / (2 * α' ^ 2)) = gap / 2 by field_simp [hα'_pos.ne']] at hmul
      calc (α' * Δ) ^ 2 = (α' ^ 2 * Δ) * Δ := by ring
        _ ≤ (gap / 2) * Δ := mul_le_mul_of_nonneg_right hmul hΔ_pos.le
    have hΔ_le3 : α * Δ < ρ₄ :=
      ((lt_div_iff₀ hα_pos).mp
        (hΔ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).trans_eq' (mul_comm _ _)
    have hΔ_le4 : gap / 8 * Δ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (hΔ_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (by positivity : (0 : ℝ) ≤ gap / 8)
      rwa [show gap / 8 * (4 / gap) = 1 / 2 by field_simp [hgap_pos.ne']; norm_num] at hmul
    have hγs_close : ‖γ s - γ t₀‖ < η / 2 := by simpa [dist_eq_norm] using hδ₂ hs hs_d2
    let φ_s : ℂ → E := fun ζ ↦ g₀ ((r₀ : ℂ) * ζ) + (γ s - γ t₀)
    have hφ_diff : DifferentiableOn ℂ φ_s (ball (0 : ℂ) 1) := by
      have hsc : MapsTo (fun ζ : ℂ ↦ (r₀ : ℂ) * ζ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
        intro ζ hζ; rw [mem_ball_zero_iff] at hζ ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]; nlinarith
      exact (hg₀_diff.comp (differentiable_id.const_mul (r₀ : ℂ)).differentiableOn hsc).add
        (differentiableOn_const _)
    have hφ_maps : MapsTo φ_s (ball (0 : ℂ) 1) U := fun ζ hζ ↦ hη_sub <| by
      rw [Metric.mem_thickening_iff]
      have hζ_norm : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      have hrζ : (r₀ : ℂ) * ζ ∈ closedBall (0 : ℂ) r₀ := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
        nlinarith [norm_nonneg ζ]
      refine ⟨g₀ ((r₀ : ℂ) * ζ), mem_image_of_mem g₀ hrζ, ?_⟩
      simpa [φ_s, dist_eq_norm] using hγs_close.trans (half_lt_self hη_pos)
    let ξ : ℝ := α' * Δ
    have hξ_nn : 0 ≤ ξ := mul_nonneg hα'_pos.le hΔ_pos.le
    let step₁ : KobayashiStep U := ⟨φ_s, ξ, ⟨hφ_diff, hφ_maps⟩, hξ_nn, by linarith [hΔ_le1]⟩
    let w : E := φ_s (ξ : ℂ)
    have hstep₁_start : step₁.start = γ s := by
      simp [step₁, KobayashiStep.start_def, φ_s, hg₀_zero]
    let c₁ : KobayashiChain U (γ s) w := ⟨[step₁], ⟨hstep₁_start, rfl⟩⟩
    have hc₁_len : c₁.totalLength = Real.artanh ξ := by
      simp [c₁, KobayashiChain.totalLength_def, KobayashiStep.length_def, step₁]
    have hIcc_sub : Icc s t ⊆ I := Icc_subset_Icc hs.1 ht.2
    have hγ_mvt : ‖(γ t - γ s) - Δ • v₀‖ ≤ ε₁ * Δ := by
      have hf_der : ∀ u ∈ Icc s t,
          HasDerivWithinAt (fun u ↦ γ u - u • v₀) (derivWithin γ I u - v₀) (Icc s t) u :=
        fun u hu ↦ (((hγ.differentiableOn one_ne_zero u (hIcc_sub hu)).hasDerivWithinAt.mono
          hIcc_sub).sub (by simpa using ((hasDerivAt_id u).smul_const v₀).hasDerivWithinAt))
      have hf_bd : ∀ u ∈ Ico s t, ‖derivWithin γ I u - v₀‖ ≤ ε₁ := fun u hu ↦ by
        have hs3 : |s - t₀| < δ₃ := by
          simpa [Real.dist_eq] using
            (Metric.mem_ball.mp hs_ball).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have ht3 : |t - t₀| < δ₃ := by
          simpa [Real.dist_eq] using
            (Metric.mem_ball.mp ht_ball).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        rw [abs_lt] at hs3 ht3
        have hu_d3 : dist u t₀ < δ₃ := by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact le_of_lt (by simpa [dist_eq_norm] using hδ₃ (hIcc_sub ⟨hu.1, hu.2.le⟩) hu_d3)
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hf_der hf_bd t ⟨hlt.le, le_rfl⟩
      rwa [show (γ t - t • v₀) - (γ s - s • v₀) = (γ t - γ s) - Δ • v₀ by
        dsimp only [Δ]; rw [sub_smul]; abel] at hmvt
    have hg₀_est : ‖(g₀ ((α * Δ : ℝ) : ℂ) - g₀ 0) - Δ • v₀‖ ≤ ε₁ * Δ := by
      have hz_mem : ((α * Δ : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ₄ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact hΔ_le3
      have hest := hρ₄ ((α * Δ : ℝ) : ℂ) hz_mem
      have hsmul : (((α * Δ : ℝ) : ℂ) - 0) • (α⁻¹ • v₀) = Δ • v₀ := by
        rw [sub_zero, Complex.coe_smul, smul_smul]
        congr 1; field_simp [hα_pos.ne']
      have hrhs : ε₁ / α * ‖((α * Δ : ℝ) : ℂ) - 0‖ = ε₁ * Δ := by
        rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        field_simp [hα_pos.ne']
      rwa [hsmul, hrhs] at hest
    have hw_eq : w - γ s = g₀ ((α * Δ : ℝ) : ℂ) - g₀ 0 := by
      have hrξ : (r₀ : ℂ) * (ξ : ℂ) = ((α * Δ : ℝ) : ℂ) := by
        dsimp only [ξ, α']; push_cast; field_simp [hr₀_pos.ne']
      dsimp only [w, φ_s]; rw [hrξ, hg₀_zero]; abel
    have hdiff_w : ‖γ t - w‖ ≤ 2 * ε₁ * Δ := by
      rw [show γ t - w = ((γ t - γ s) - Δ • v₀) - ((w - γ s) - Δ • v₀) by abel, hw_eq]
      exact (norm_sub_le _ _).trans (by linarith only [hγ_mvt, hg₀_est])
    have hw_ball_sub : ball w (η / 2) ⊆ U := fun z hz ↦ hη_sub <| by
      rw [Metric.mem_thickening_iff]
      have hrζ : (r₀ : ℂ) * (ξ : ℂ) ∈ closedBall (0 : ℂ) r₀ := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hr₀_pos.le, Real.norm_of_nonneg hξ_nn]
        nlinarith [hΔ_le1]
      refine ⟨g₀ ((r₀ : ℂ) * (ξ : ℂ)), mem_image_of_mem g₀ hrζ, ?_⟩
      have hzw : ‖z - w‖ < η / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      rw [dist_eq_norm, show z - g₀ ((r₀ : ℂ) * (ξ : ℂ)) = (z - w) + (γ s - γ t₀) by
        dsimp only [w, φ_s]; abel]
      exact (norm_add_le _ _).trans_lt (by linarith only [hzw, hγs_close])
    have hquot_le : ‖γ t - w‖ / (η / 2) ≤ gap / 8 * Δ := by
      rw [div_le_iff₀ (half_pos hη_pos)]
      have hε_eq : 2 * ε₁ * Δ = gap / 8 * Δ * (η / 2) := by dsimp only [ε₁]; ring
      linarith only [hdiff_w, hε_eq]
    have hγt_mem_ball : γ t ∈ ball w (η / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (div_lt_one (half_pos hη_pos)).mp (by linarith only [hquot_le, hΔ_le4])
    obtain ⟨c₂, hc₂_len⟩ :=
      exists_kobayashiChain_of_ball_subset (half_pos hη_pos) hw_ball_sub hγt_mem_ball
    refine ⟨⟨c₁.append c₂⟩, ?_⟩
    have hc₁_bd : kobayashiDistOn U (γ s) w ≤ (α' + gap / 2) * Δ :=
      (kobayashiDistOn_le_totalLength c₁).trans <|
        hc₁_len ▸ (artanh_le_add_sq hξ_nn hΔ_le1).trans (by
          have : ξ + ξ ^ 2 ≤ (α' + gap / 2) * Δ := by dsimp only [ξ]; linarith only [hΔ_le2]
          exact this)
    have hc₂_bd : kobayashiDistOn U w (γ t) ≤ gap / 2 * Δ := by
      have hq_nn : 0 ≤ ‖γ t - w‖ / (η / 2) := div_nonneg (norm_nonneg _) (half_pos hη_pos).le
      have hnn : 0 ≤ gap / 8 * Δ := by positivity
      have hsq : (gap / 8 * Δ) ^ 2 ≤ 1 / 2 * (gap / 8 * Δ) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hΔ_le4 hnn
      have hmid : gap / 8 * Δ + (gap / 8 * Δ) ^ 2 ≤ gap / 2 * Δ := by
        linarith only [hsq, hnn]
      calc kobayashiDistOn U w (γ t) ≤ c₂.totalLength := kobayashiDistOn_le_totalLength c₂
        _ = Real.artanh (‖γ t - w‖ / (η / 2)) := hc₂_len
        _ ≤ Real.artanh (gap / 8 * Δ) :=
          Real.artanh_le_artanh (by linarith only [hq_nn]) (by linarith only [hΔ_le4]) hquot_le
        _ ≤ gap / 8 * Δ + (gap / 8 * Δ) ^ 2 := artanh_le_add_sq hnn hΔ_le4
        _ ≤ gap / 2 * Δ := hmid
    have hβ_le_int : β * Δ ≤ ∫ u in s..t, h u := by
      have hh_low : ∀ u ∈ Icc s t, β ≤ h u := fun u hu ↦ by
        have hs1 : |s - t₀| < δ₁ := by simpa [Real.dist_eq] using hs_d1
        have ht1 : |t - t₀| < δ₁ := by
          simpa [Real.dist_eq] using
            (Metric.mem_ball.mp ht_ball).trans_le ((min_le_left _ _).trans (min_le_left _ _))
        rw [abs_lt] at hs1 ht1
        have hu_d1 : dist u t₀ < δ₁ := by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [hu.1, hs1.1],
            by linarith only [hu.2, ht1.2]⟩
        have hlt_h : |h u - h t₀| < h t₀ - β := by
          simpa [Real.dist_eq] using hδ₁ (hIcc_sub hu) hu_d1
        linarith only [(abs_lt.mp hlt_h).1]
      have hint_h : IntervalIntegrable h volume s t :=
        (hh_cont.mono hIcc_sub).intervalIntegrable_of_Icc hlt.le
      rw [show β * Δ = ∫ _ in s..t, β by simp [Δ, mul_comm]]
      exact intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const hint_h hh_low
    calc kobayashiDistOn U (γ s) (γ t)
        ≤ kobayashiDistOn U (γ s) w + kobayashiDistOn U w (γ t) :=
          kobayashiDistOn_triangle ⟨c₁⟩ ⟨c₂⟩
      _ ≤ (α' + gap / 2) * Δ + gap / 2 * Δ := add_le_add hc₁_bd hc₂_bd
      _ = β * Δ := by dsimp only [gap]; ring
      _ ≤ ∫ u in s..t, h u := hβ_le_int

private lemma kobayashiDistOn_le_integral_of_continuous_gt {U : Set E} (hU : IsOpen U)
    {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1))
    (hmaps : MapsTo γ (Icc (0 : ℝ) 1) U) {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Icc (0 : ℝ) 1))
    (hh_gt : ∀ t ∈ Icc (0 : ℝ) 1,
      kobayashiMetric U (γ t) (derivWithin γ (Icc (0 : ℝ) 1) t) < h t) :
    kobayashiDistOn U (γ 0) (γ 1) ≤ ∫ t in (0 : ℝ)..1, h t := by
  let I : Set ℝ := Icc (0 : ℝ) 1
  choose δ hδ_pos hδ_est using
    fun t₀ : I ↦ local_kobayashiDistOn_le_integral_of_lt hU hγ hmaps hh_cont hh_gt t₀.2
  obtain ⟨δ_glob, hδg_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun t₀ : I ↦ ball (t₀ : ℝ) (δ t₀)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  set N : ℕ := ⌊1 / δ_glob⌋₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let p : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hp_mem : ∀ k ≤ N, p k ∈ I := fun k hk ↦
    ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)⟩
  have hstep : ∀ k < N, Nonempty (KobayashiChain U (γ (p k)) (γ (p (k + 1)))) ∧
      kobayashiDistOn U (γ (p k)) (γ (p (k + 1))) ≤ ∫ u in p k..p (k + 1), h u := fun k hk ↦ by
    obtain ⟨t₀, ht₀_sub⟩ := hleb (p k) (hp_mem k hk.le)
    have hp_le : p k ≤ p (k + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le
    have hpk1_ball : p (k + 1) ∈ ball (t₀ : ℝ) (δ t₀) := ht₀_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, show p (k + 1) - p k = 1 / (N : ℝ) by
        dsimp only [p]; push_cast; ring, abs_of_pos (one_div_pos.mpr hN_pos), div_lt_iff₀ hN_pos]
      have hfl : 1 / δ_glob < (N : ℝ) := by
        dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
      exact ((div_lt_iff₀ hδg_pos).mp hfl).trans_eq (mul_comm _ _)
    exact hδ_est t₀ (p k) (hp_mem k hk.le) (p (k + 1)) (hp_mem (k + 1) hk) hp_le
      (ht₀_sub (mem_ball_self hδg_pos)) hpk1_ball
  have hind : ∀ k ≤ N, Nonempty (KobayashiChain U (γ 0) (γ (p k))) ∧
      kobayashiDistOn U (γ 0) (γ (p k)) ≤ ∫ u in (0 : ℝ)..p k, h u := fun k ↦ by
    induction k with
    | zero =>
      intro _
      rw [show p 0 = 0 by simp [p], kobayashiDistOn_self, intervalIntegral.integral_same]
      exact ⟨⟨KobayashiChain.nil U (γ 0)⟩, le_rfl⟩
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨⟨c₁⟩, hle₁⟩ := ih hk_le
      obtain ⟨⟨c₂⟩, hle₂⟩ := hstep k hk
      refine ⟨⟨c₁.append c₂⟩, ?_⟩
      have hint1 : IntervalIntegrable h volume 0 (p k) :=
        (hh_cont.mono (Icc_subset_Icc le_rfl (hp_mem k hk_le).2)).intervalIntegrable_of_Icc
          (hp_mem k hk_le).1
      have hp_le : p k ≤ p (k + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le
      have hint2 : IntervalIntegrable h volume (p k) (p (k + 1)) :=
        (hh_cont.mono (Icc_subset_Icc (hp_mem k hk_le).1
          (hp_mem (k + 1) hk).2)).intervalIntegrable_of_Icc hp_le
      linarith only [kobayashiDistOn_triangle ⟨c₁⟩ ⟨c₂⟩, hle₁, hle₂,
        intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  simpa [show p N = 1 from div_self hN_pos.ne'] using (hind N le_rfl).2

/-- **Royden's integral upper bound (`ContDiffOn` version)**: along any `C¹` curve
`γ : ℝ → E` mapping `[0, 1]` into an open set `U ⊆ E`, the chain Kobayashi pseudodistance between
`γ 0` and `γ 1` is bounded above by the integral of `Complex.kobayashiMetric` along `γ`. -/
theorem kobayashiDistOn_le_integral_kobayashiMetric {U : Set E} (hU : IsOpen U) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1)) (hmaps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) U) :
    kobayashiDistOn U (γ 0) (γ 1) ≤
      ∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (derivWithin γ (Set.Icc (0 : ℝ) 1) t) := by
  let I : Set ℝ := Icc (0 : ℝ) 1
  let ψ : ℝ → ℝ := fun t ↦ kobayashiMetric U (γ t) (derivWithin γ I t)
  obtain ⟨husc, B, -, hB⟩ := upperSemicontinuousOn_and_bdd_kobayashiMetric_comp hU hγ.continuousOn
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc (zero_lt_one (α := ℝ))) le_rfl) hmaps
  have : Nonempty I := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (⨆ x : I, (ψ x.1 - (n : ℝ) * |t - x.1|)) + 1 / ((n : ℝ) + 1)
  have hbdd_sup : ∀ (n : ℕ) (t : ℝ), BddAbove (range fun x : I ↦ ψ x.1 - (n : ℝ) * |t - x.1|) :=
    fun n t ↦ ⟨B, by
      rintro _ ⟨x, rfl⟩
      have hnn : 0 ≤ (n : ℝ) * |t - x.1| := mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)
      linarith [hB x.1 x.2]⟩
  have hψ_lt_F : ∀ (n : ℕ), ∀ t ∈ I, ψ t < F n t := fun n t ht ↦ by
    have hle : ψ t ≤ ⨆ x : I, (ψ x.1 - (n : ℝ) * |t - x.1|) := by
      have h0 : ψ t = ψ (⟨t, ht⟩ : I).1 - (n : ℝ) * |t - (⟨t, ht⟩ : I).1| := by simp
      exact h0 ▸ le_ciSup (hbdd_sup n t) ⟨t, ht⟩
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    dsimp only [F]; linarith
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦ Metric.continuous_iff.mpr fun t₁ ε hε ↦ by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨ε / ((n : ℝ) + 1), div_pos hε hn1_pos, fun t₂ ht₂ ↦ ?_⟩
    have hle_dir : ∀ a b : ℝ,
        (⨆ x : I, (ψ x.1 - (n : ℝ) * |a - x.1|)) -
          (⨆ x : I, (ψ x.1 - (n : ℝ) * |b - x.1|)) ≤ (n : ℝ) * |a - b| := fun a b ↦ by
      rw [sub_le_iff_le_add]
      refine ciSup_le fun x ↦ ?_
      have htri : |b - x.1| - |a - x.1| ≤ |a - b| := by
        have h := abs_sub_abs_le_abs_sub (b - x.1) (a - x.1)
        rw [show (b - x.1) - (a - x.1) = b - a by ring, abs_sub_comm b a] at h
        exact h
      linarith [mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg n), le_ciSup (hbdd_sup n b) x]
    have habs : |F n t₂ - F n t₁| ≤ (n : ℝ) * |t₂ - t₁| := by
      rw [show F n t₂ - F n t₁ = (⨆ x : I, (ψ x.1 - (n : ℝ) * |t₂ - x.1|)) -
        (⨆ x : I, (ψ x.1 - (n : ℝ) * |t₁ - x.1|)) by dsimp only [F]; ring, abs_le]
      exact ⟨by have h := hle_dir t₁ t₂; rw [abs_sub_comm] at h; linarith only [h], hle_dir t₂ t₁⟩
    rw [Real.dist_eq] at ht₂ ⊢
    calc |F n t₂ - F n t₁| ≤ ((n : ℝ) + 1) * |t₂ - t₁| :=
          habs.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      _ < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left ht₂ hn1_pos
      _ = ε := mul_div_cancel₀ ε hn1_pos.ne'
  have hF_bound : ∀ (n : ℕ), ∀ t ∈ I, ‖F n t‖ ≤ B + 1 := fun n t ht ↦ by
    rw [Real.norm_of_nonneg ((kobayashiMetric_nonneg U _ _).trans (hψ_lt_F n t ht).le)]
    have hsup_le : (⨆ x : I, (ψ x.1 - (n : ℝ) * |t - x.1|)) ≤ B :=
      ciSup_le fun x ↦ by
        have hnn : 0 ≤ (n : ℝ) * |t - x.1| := mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)
        linarith [hB x.1 x.2]
    have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    dsimp only [F]; linarith
  have hF_tendsto : ∀ t ∈ I, Tendsto (fun n ↦ F n t) atTop (𝓝 (ψ t)) := fun t ht ↦
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
        (husc t ht (ψ t + ε / 2) (by linarith))
      refine ⟨max (⌈B / δ⌉₊ + 1) (⌈2 / ε⌉₊ + 1), fun n hn ↦ ?_⟩
      have hn_left : ⌈B / δ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn
      have hn_right : ⌈2 / ε⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
      have hsup_le : (⨆ x : I, (ψ x.1 - (n : ℝ) * |t - x.1|)) ≤ ψ t + ε / 2 :=
        ciSup_le fun x ↦ by
          by_cases hxd : dist x.1 t < δ
          · have hlt : ψ x.1 < ψ t + ε / 2 := hδ ⟨hxd, x.2⟩
            linarith [mul_nonneg (Nat.cast_nonneg n) (abs_nonneg (t - x.1))]
          · push Not at hxd; rw [Real.dist_eq, abs_sub_comm] at hxd
            have hB_le : B ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp <|
              (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn_left)
            linarith [hB x.1 x.2, kobayashiMetric_nonneg U (γ t) (derivWithin γ I t),
              mul_le_mul_of_nonneg_left hxd (Nat.cast_nonneg n)]
      have hinv_lt : 1 / ((n : ℝ) + 1) < ε / 2 := by
        have hceil : 2 / ε < (n : ℝ) + 1 := by
          have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈2 / ε⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_right
          linarith
        rw [div_lt_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ hε).mp hceil]
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hψ_lt_F n t ht).le)]
      dsimp only [F]; linarith
  have hdct : Tendsto (fun n ↦ ∫ t in I, F n t) atTop (𝓝 (∫ t in I, ψ t)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (μ := volume.restrict I)
      (fun _ ↦ B + 1) (fun n ↦ (hF_cont n).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hF_bound n t ht)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hF_tendsto t ht)
  have hint_eq : ∀ f : ℝ → ℝ, (∫ t in (0 : ℝ)..1, f t) = ∫ t in I, f t := fun f ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hint_eq ψ]
  refine ge_of_tendsto hdct (Eventually.of_forall fun n ↦ ?_)
  rw [← hint_eq (F n)]
  exact kobayashiDistOn_le_integral_of_continuous_gt hU hγ hmaps
    (hF_cont n).continuousOn (hψ_lt_F n)

/-- **Royden's integral upper bound (`ContDiff` version)**: along any globally `C¹` curve
`γ : ℝ → E` mapping `[0, 1]` into an open set `U ⊆ E`,
`kobayashiDistOn U (γ 0) (γ 1) ≤ ∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t)`. -/
theorem kobayashiDistOn_le_integral_kobayashiMetric_of_contDiff {U : Set E} (hU : IsOpen U)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hmaps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) U) :
    kobayashiDistOn U (γ 0) (γ 1) ≤
      ∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t) := by
  refine (kobayashiDistOn_le_integral_kobayashiMetric hU hγ.contDiffOn hmaps).trans_eq ?_
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
  have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton 1)
  filter_upwards [hne1] with t ht1 ht_mem
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht_mem.1 (lt_of_le_of_ne ht_mem.2 ht1))]

private noncomputable def smoothTransition (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

private noncomputable def smoothTransitionDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 6 * t - 6 * t ^ 2

private lemma smoothTransition_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothTransition t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

private lemma smoothTransition_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothTransition t = 1 := by
  have h0 : ¬ t ≤ 0 := by linarith
  simp [smoothTransition, h0, ht]

private lemma smoothTransition_mem_Icc (t : ℝ) : smoothTransition t ∈ Icc (0 : ℝ) 1 := by
  dsimp only [smoothTransition]; split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h0 h1; exact ⟨by nlinarith, by nlinarith [sq_nonneg (1 - t)]⟩

private lemma smoothTransitionDeriv_nonneg (t : ℝ) : 0 ≤ smoothTransitionDeriv t := by
  dsimp only [smoothTransitionDeriv]; split_ifs with h0 h1
  · exact le_rfl
  · exact le_rfl
  · push Not at h0 h1; nlinarith

private lemma continuous_smoothTransitionDeriv : Continuous smoothTransitionDeriv := by
  have h1 : Continuous (fun t : ℝ ↦ if 1 ≤ t then (0 : ℝ) else 6 * t - 6 * t ^ 2) :=
    continuous_if_le continuous_const continuous_id continuous_const.continuousOn
      (((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn)
      (by intro t ht; subst ht; norm_num)
  exact continuous_if_le continuous_id continuous_const continuous_const.continuousOn
    h1.continuousOn (by intro t ht; subst ht; norm_num)

private lemma hasDerivAt_smoothTransition (t : ℝ) :
    HasDerivAt smoothTransition (smoothTransitionDeriv t) t := by
  have hpoly_der : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3)
      (6 * x - 6 * x ^ 2) x := fun x ↦
    (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)).congr_deriv
      (by ring)
  have heq_Icc : EqOn smoothTransition (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (Icc 0 1) := by
    intro s hs; dsimp only [smoothTransition]; split_ifs with h0 h1
    · rw [le_antisymm h0 hs.1]; ring
    · rw [le_antisymm hs.2 h1]; ring
    · rfl
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [show smoothTransitionDeriv t = 0 by simp [smoothTransitionDeriv, ht_neg.le]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht_neg) fun s hs ↦ smoothTransition_of_nonpos hs.le)
  · rw [show smoothTransitionDeriv 0 = 0 by simp [smoothTransitionDeriv]]
    have hleft : HasDerivWithinAt smoothTransition 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun s hs ↦ smoothTransition_of_nonpos hs) (smoothTransition_of_nonpos le_rfl)
    have hright_Icc : HasDerivWithinAt smoothTransition 0 (Icc 0 1) 0 := by
      have hd := (hpoly_der 0).hasDerivWithinAt (s := Icc 0 1)
      rw [show (6 : ℝ) * 0 - 6 * 0 ^ 2 = 0 by ring] at hd
      exact hd.congr heq_Icc (heq_Icc ⟨le_rfl, zero_le_one⟩)
    have hright : HasDerivWithinAt smoothTransition 0 (Ici 0) 0 :=
      hright_Icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (zero_lt_one (α := ℝ)))
    exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := (0 : ℝ)) ▸ hleft.union hright)
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · rw [show smoothTransitionDeriv t = 6 * t - 6 * t ^ 2 by
        simp [smoothTransitionDeriv, not_le.mpr ht_pos, not_le.mpr ht_lt1]]
      exact (hpoly_der t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht_pos ht_lt1) fun s hs ↦
          heq_Icc ⟨hs.1.le, hs.2.le⟩)
    · rw [show smoothTransitionDeriv 1 = 0 by simp [smoothTransitionDeriv]]
      have hleft_Icc : HasDerivWithinAt smoothTransition 0 (Icc 0 1) 1 := by
        have hd := (hpoly_der 1).hasDerivWithinAt (s := Icc 0 1)
        rw [show (6 : ℝ) * 1 - 6 * 1 ^ 2 = 0 by ring] at hd
        exact hd.congr heq_Icc (heq_Icc ⟨zero_le_one, le_rfl⟩)
      have hleft : HasDerivWithinAt smoothTransition 0 (Iic 1) 1 :=
        hleft_Icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (zero_lt_one (α := ℝ)))
      have hright : HasDerivWithinAt smoothTransition 0 (Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
          (fun s hs ↦ smoothTransition_of_one_le hs) (smoothTransition_of_one_le le_rfl)
      exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := (1 : ℝ)) ▸ hleft.union hright)
    · rw [show smoothTransitionDeriv t = 0 by
        simp [smoothTransitionDeriv, show ¬ t ≤ 0 by linarith, ht_gt1.le]]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht_gt1) fun s hs ↦
          smoothTransition_of_one_le hs.le)

private lemma contDiff_smoothTransition : ContDiff ℝ 1 smoothTransition := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothTransition t).differentiableAt, ?_⟩
  rw [show deriv smoothTransition = smoothTransitionDeriv from
    funext fun t ↦ (hasDerivAt_smoothTransition t).deriv]
  exact continuous_smoothTransitionDeriv

private lemma continuousOn_deriv_of_differentiableOn {V : Set ℂ} (hV : IsOpen V) {φ : ℂ → E}
    (hφ : DifferentiableOn ℂ φ V) : ContinuousOn (deriv φ) V := by
  let ι : E →ₗᵢ[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  have hc1 : ContDiffOn ℂ 1 (ι ∘ φ) V :=
    (ι.toContinuousLinearMap.differentiable.comp_differentiableOn hφ).contDiffOn hV
  have hcont_d : ContinuousOn (ι ∘ deriv φ) V :=
    ((hc1.continuousOn_derivWithin hV.uniqueDiffOn le_rfl).congr fun z hz ↦
      (derivWithin_of_isOpen hV hz).symm).congr fun z hz ↦
      ((ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z
        ((hφ.differentiableAt (hV.mem_nhds hz)).hasDerivAt)).deriv).symm
  refine Metric.continuousOn_iff.mpr fun z hz ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont_d z hz ε hε
  exact ⟨δ, hδ_pos, fun w hw hzw ↦ by simpa [ι.isometry.dist_eq] using hδ w hw hzw⟩

private lemma exists_clamped_curve_of_step {U : Set E} (hU : IsOpen U) (s : KobayashiStep U) :
    ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ (∀ t : ℝ, γ t ∈ U) ∧
      (∀ t ≤ 0, γ t = s.start) ∧ (∀ t ≥ 1, γ t = s.stop) ∧
      (∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t)) ≤ s.length := by
  let w : ℝ → ℂ := fun t ↦ ((smoothTransition t * s.r : ℝ) : ℂ)
  have hw_lt : ∀ t : ℝ, smoothTransition t * s.r < 1 := fun t ↦
    (mul_le_of_le_one_left s.hr0 (smoothTransition_mem_Icc t).2).trans_lt s.hr1
  have hw_ball : ∀ t : ℝ, w t ∈ ball (0 : ℂ) 1 := fun t ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (smoothTransition_mem_Icc t).1 s.hr0)]
    exact hw_lt t
  have hw_der : ∀ t : ℝ, HasDerivAt w (((smoothTransitionDeriv t * s.r : ℝ) : ℂ)) t := fun t ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_smoothTransition t).mul_const s.r)).congr_deriv (by simp)
  let γ : ℝ → E := fun t ↦ s.φ (w t)
  have hγ_der : ∀ t : ℝ,
      HasDerivAt γ ((smoothTransitionDeriv t * s.r) • deriv s.φ (w t)) t := fun t ↦ by
    have hφ_c : HasDerivAt s.φ (deriv s.φ (w t)) (w t) :=
      (s.hφ.1.differentiableAt (isOpen_ball.mem_nhds (hw_ball t))).hasDerivAt
    have hcomp := (hφ_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hw_der t)
    refine hcomp.congr_deriv ?_
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Complex.coe_smul]
  have hγ_c1 : ContDiff ℝ 1 γ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hγ_der t).differentiableAt, ?_⟩
    rw [show deriv γ = fun t ↦ (smoothTransitionDeriv t * s.r) • deriv s.φ (w t) from
      funext fun t ↦ (hγ_der t).deriv]
    have hw_cont : Continuous w :=
      Complex.continuous_ofReal.comp (contDiff_smoothTransition.continuous.mul continuous_const)
    exact (continuous_smoothTransitionDeriv.mul continuous_const).smul
      ((continuousOn_deriv_of_differentiableOn isOpen_ball s.hφ.1).comp_continuous hw_cont
        hw_ball)
  refine ⟨γ, hγ_c1, fun t ↦ s.hφ.2 (hw_ball t),
    fun t ht ↦ by simp [γ, w, smoothTransition_of_nonpos ht, KobayashiStep.start_def],
    fun t ht ↦ by simp [γ, w, smoothTransition_of_one_le ht, KobayashiStep.stop_def], ?_⟩
  let major : ℝ → ℝ := fun t ↦ (1 - (smoothTransition t * s.r) ^ 2)⁻¹ *
    (smoothTransitionDeriv t * s.r)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, kobayashiMetric U (γ t) (deriv γ t) ≤ major t := fun t _ ↦ by
    have hφ_c : HasDerivAt s.φ (deriv s.φ (w t)) (w t) :=
      (s.hφ.1.differentiableAt (isOpen_ball.mem_nhds (hw_ball t))).hasDerivAt
    have hfd_eq : deriv γ t =
        fderiv ℂ s.φ (w t) (((smoothTransitionDeriv t * s.r : ℝ) : ℂ)) := by
      rw [(hγ_der t).deriv, hφ_c.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
        Complex.coe_smul]
    rw [hfd_eq]
    have hle := kobayashiMetric_comp_le isOpen_ball (hw_ball t) s.hφ.1 s.hφ.2
      (((smoothTransitionDeriv t * s.r : ℝ) : ℂ))
    rw [kobayashiMetric_ball_zero_one_complex (hw_ball t), Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (smoothTransitionDeriv_nonneg t) s.hr0),
      show ‖w t‖ ^ 2 = (smoothTransition t * s.r) ^ 2 by
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (smoothTransition_mem_Icc t).1
          s.hr0)], div_eq_inv_mul] at hle
    exact hle
  have hmajor_cont : Continuous major := by
    have hden_ne : ∀ t : ℝ, 1 - (smoothTransition t * s.r) ^ 2 ≠ 0 := fun t ↦ by
      have hlt := hw_lt t
      have hnn : 0 ≤ smoothTransition t * s.r := mul_nonneg (smoothTransition_mem_Icc t).1 s.hr0
      nlinarith
    exact ((continuous_const.sub
      ((contDiff_smoothTransition.continuous.mul continuous_const).pow 2)).inv₀ hden_ne).mul
      (continuous_smoothTransitionDeriv.mul continuous_const)
  have hftc_der : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ Real.artanh (smoothTransition x * s.r)) (major t) t := fun t _ ↦
    ((hasDerivAt_smoothTransition t).mul_const s.r).artanh
      ⟨by linarith [mul_nonneg (smoothTransition_mem_Icc t).1 s.hr0], hw_lt t⟩
  have hint_lhs : IntervalIntegrable (fun t ↦ kobayashiMetric U (γ t) (deriv γ t)) volume 0 1 :=
    intervalIntegrable_kobayashiMetric_comp_of_contDiff hU zero_le_one hγ_c1
      (fun t _ ↦ s.hφ.2 (hw_ball t))
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lhs
    (hmajor_cont.intervalIntegrable 0 1) hpt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_der
    (hmajor_cont.intervalIntegrable 0 1),
    smoothTransition_of_one_le le_rfl, smoothTransition_of_nonpos le_rfl, one_mul, zero_mul,
    Real.artanh_zero, sub_zero, ← KobayashiStep.length_def] at hmono
  exact hmono

private lemma exists_clamped_curve_append {U : Set E} (hU : IsOpen U) {x y z : E} {L₁ L₂ : ℝ}
    {γ₁ γ₂ : ℝ → E}
    (hγ₁_c1 : ContDiff ℝ 1 γ₁) (hγ₁_mem : ∀ t : ℝ, γ₁ t ∈ U)
    (hγ₁_0 : ∀ t ≤ 0, γ₁ t = x) (hγ₁_1 : ∀ t ≥ 1, γ₁ t = y)
    (hγ₁_len : (∫ t in (0 : ℝ)..1, kobayashiMetric U (γ₁ t) (deriv γ₁ t)) ≤ L₁)
    (hγ₂_c1 : ContDiff ℝ 1 γ₂) (hγ₂_mem : ∀ t : ℝ, γ₂ t ∈ U)
    (hγ₂_0 : ∀ t ≤ 0, γ₂ t = y) (hγ₂_1 : ∀ t ≥ 1, γ₂ t = z)
    (hγ₂_len : (∫ t in (0 : ℝ)..1, kobayashiMetric U (γ₂ t) (deriv γ₂ t)) ≤ L₂) :
    ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ (∀ t : ℝ, γ t ∈ U) ∧
      (∀ t ≤ 0, γ t = x) ∧ (∀ t ≥ 1, γ t = z) ∧
      (∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t)) ≤ L₁ + L₂ := by
  have hd₁_one : deriv γ₁ 1 = 0 := by
    have hu := uniqueDiffOn_Ici (1 : ℝ) 1 self_mem_Ici
    have h₁ := ((hγ₁_c1.differentiable one_ne_zero 1).hasDerivAt.hasDerivWithinAt
      (s := Ici 1)).derivWithin hu
    have h₂ := ((hasDerivAt_const (1 : ℝ) y).hasDerivWithinAt.congr (fun t ht ↦ hγ₁_1 t ht)
      (hγ₁_1 1 le_rfl)).derivWithin hu
    exact h₁.symm.trans h₂
  have hd₂_zero : deriv γ₂ 0 = 0 := by
    have hu := uniqueDiffOn_Iic (0 : ℝ) 0 self_mem_Iic
    have h₁ := ((hγ₂_c1.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt
      (s := Iic 0)).derivWithin hu
    have h₂ := ((hasDerivAt_const (0 : ℝ) y).hasDerivWithinAt.congr (fun t ht ↦ hγ₂_0 t ht)
      (hγ₂_0 0 le_rfl)).derivWithin hu
    exact h₁.symm.trans h₂
  let γ : ℝ → E := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  let γ' : ℝ → E := fun t ↦
    if t ≤ 1 / 2 then (2 : ℝ) • deriv γ₁ (2 * t) else (2 : ℝ) • deriv γ₂ (2 * t - 1)
  have hγ'_cont : Continuous γ' :=
    continuous_if_le continuous_id continuous_const
      ((continuous_const.smul ((hγ₁_c1.continuous_deriv le_rfl).comp
        (continuous_const.mul continuous_id))).continuousOn)
      ((continuous_const.smul
        ((hγ₂_c1.continuous_deriv le_rfl).comp
          ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn)
      (by intro t ht; subst ht; norm_num [hd₁_one, hd₂_zero])
  have hcomp₁_der : ∀ t : ℝ, HasDerivAt (fun s ↦ γ₁ (2 * s)) ((2 : ℝ) • deriv γ₁ (2 * t)) t :=
    fun t ↦ ((hγ₁_c1.differentiable one_ne_zero (2 * t)).hasDerivAt.scomp t
      (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)))
  have hcomp₂_der : ∀ t : ℝ,
      HasDerivAt (fun s ↦ γ₂ (2 * s - 1)) ((2 : ℝ) • deriv γ₂ (2 * t - 1)) t :=
    fun t ↦ ((hγ₂_c1.differentiable one_ne_zero (2 * t - 1)).hasDerivAt.scomp t
      (by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1))
  have hγ_der : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t ↦ by
    rcases lt_trichotomy t (1 / 2) with ht_lt | rfl | ht_gt
    · rw [show γ' t = (2 : ℝ) • deriv γ₁ (2 * t) from
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ht_lt.le)]
      exact (hcomp₁_der t).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht_lt)
        fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hs.le))
    · rw [show γ' (1 / 2) = 0 by norm_num [γ', hd₁_one]]
      have hleft : HasDerivWithinAt γ 0 (Iic (1 / 2)) (1 / 2) := by
        have hd := (hcomp₁_der (1 / 2)).hasDerivWithinAt (s := Iic (1 / 2))
        rw [show (2 : ℝ) * (1 / 2) = 1 by ring, hd₁_one, smul_zero] at hd
        exact hd.congr (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hs))
          (ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl))
      have hright : HasDerivWithinAt γ 0 (Ici (1 / 2)) (1 / 2) := by
        have hd := (hcomp₂_der (1 / 2)).hasDerivWithinAt (s := Ici (1 / 2))
        rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by ring, hd₂_zero, smul_zero] at hd
        refine hd.congr (fun s hs ↦ ?_) (by norm_num [γ, hγ₁_1 1 le_rfl, hγ₂_0 0 le_rfl])
        rcases hs.eq_or_lt with rfl | hgt
        · norm_num [γ, hγ₁_1 1 le_rfl, hγ₂_0 0 le_rfl]
        · exact ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hgt) h)
      exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := (1 / 2 : ℝ)) ▸ hleft.union hright)
    · rw [show γ' t = (2 : ℝ) • deriv γ₂ (2 * t - 1) from
        ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr ht_gt) h)]
      exact (hcomp₂_der t).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht_gt)
        fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hs) h))
  have hγ_c1 : ContDiff ℝ 1 γ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hγ_der t).differentiableAt, ?_⟩
    rwa [show deriv γ = γ' from funext fun t ↦ (hγ_der t).deriv]
  have hγ_mem : ∀ t : ℝ, γ t ∈ U := fun t ↦ by
    dsimp only [γ]; split_ifs <;> [exact hγ₁_mem _; exact hγ₂_mem _]
  refine ⟨γ, hγ_c1, hγ_mem,
    fun t ht ↦ by
      rw [show γ t = γ₁ (2 * t) from ite_eq_left_iff.mpr fun h ↦ False.elim (h (by linarith))]
      exact hγ₁_0 (2 * t) (by linarith),
    fun t ht ↦ by
      rw [show γ t = γ₂ (2 * t - 1) from
        ite_eq_right_iff.mpr fun h ↦ False.elim ((show ¬ t ≤ 1 / 2 by linarith) h)]
      exact hγ₂_1 (2 * t - 1) (by linarith), ?_⟩
  have hint_first := intervalIntegrable_kobayashiMetric_comp_of_contDiff hU
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hγ_c1 (fun t _ ↦ hγ_mem t)
  have hint_second := intervalIntegrable_kobayashiMetric_comp_of_contDiff hU
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hγ_c1 (fun t _ ↦ hγ_mem t)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_first hint_second]
  have hfirst_eq : (∫ t in (0 : ℝ)..(1 / 2), kobayashiMetric U (γ t) (deriv γ t)) =
      ∫ u in (0 : ℝ)..1, kobayashiMetric U (γ₁ u) (deriv γ₁ u) := by
    let f₁ : ℝ → ℝ := fun u ↦ kobayashiMetric U (γ₁ u) (deriv γ₁ u)
    have hcongr : (∫ t in (0 : ℝ)..(1 / 2), kobayashiMetric U (γ t) (deriv γ t)) =
        ∫ t in (0 : ℝ)..(1 / 2), 2 * f₁ (2 * t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        rw [(hγ_der t).deriv,
          show γ t = γ₁ (2 * t) from ite_eq_left_iff.mpr fun h ↦ False.elim (h ht.2),
          show γ' t = (2 : ℝ) • deriv γ₁ (2 * t) from
            ite_eq_left_iff.mpr fun h ↦ False.elim (h ht.2),
          ← Complex.coe_smul, kobayashiMetric_smul (hU.mem_nhds (hγ₁_mem (2 * t))),
          Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [hcongr, intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left (f := f₁)]
    norm_num
    rfl
  have hsecond_eq : (∫ t in (1 / 2 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t)) =
      ∫ u in (0 : ℝ)..1, kobayashiMetric U (γ₂ u) (deriv γ₂ u) := by
    let f₂ : ℝ → ℝ := fun u ↦ kobayashiMetric U (γ₂ u) (deriv γ₂ u)
    have hcongr : (∫ t in (1 / 2 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t)) =
        ∫ t in (1 / 2 : ℝ)..1, 2 * f₂ (2 * t - 1) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        rcases ht.1.eq_or_lt with rfl | hgt
        · rw [(hγ_der (1 / 2)).deriv,
            show γ (1 / 2) = γ₂ (2 * (1 / 2) - 1) by norm_num [γ, hγ₁_1 1 le_rfl, hγ₂_0 0 le_rfl],
            show γ' (1 / 2) = 0 by norm_num [γ', hd₁_one],
            show f₂ (2 * (1 / 2 : ℝ) - 1) = 0 by
              dsimp only [f₂]
              rw [show deriv γ₂ (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num [hd₂_zero],
                kobayashiMetric_zero (hγ₂_mem _)],
            kobayashiMetric_zero (hγ₂_mem _), mul_zero]
        · rw [(hγ_der t).deriv,
            show γ t = γ₂ (2 * t - 1) from
              ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hgt) h),
            show γ' t = (2 : ℝ) • deriv γ₂ (2 * t - 1) from
              ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hgt) h),
            ← Complex.coe_smul, kobayashiMetric_smul (hU.mem_nhds (hγ₂_mem _)),
            Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [hcongr, intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_sub (f := f₂)]
    norm_num
    rfl
  linarith only [hfirst_eq, hsecond_eq, hγ₁_len, hγ₂_len]

private lemma exists_clamped_curve_of_chainList {U : Set E} (hU : IsOpen U) :
    ∀ {l : List (KobayashiStep U)} {p q : E}, p ∈ U → q ∈ U → IsKobayashiChainList l p q →
      ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ (∀ t : ℝ, γ t ∈ U) ∧
        (∀ t ≤ 0, γ t = p) ∧ (∀ t ≥ 1, γ t = q) ∧
        (∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t)) ≤
          (l.map KobayashiStep.length).sum
  | [], p, _, hp, _, hvalid => by
    subst hvalid
    refine ⟨fun _ ↦ p, contDiff_const, fun _ ↦ hp, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
    simp [deriv_const, kobayashiMetric_zero hp]
  | s :: l, _, q, _, hq, ⟨hsp, hl⟩ => by
    subst hsp
    obtain ⟨γ₁, hγ₁_c1, hγ₁_mem, hγ₁_0, hγ₁_1, hγ₁_len⟩ := exists_clamped_curve_of_step hU s
    obtain ⟨γ₂, hγ₂_c1, hγ₂_mem, hγ₂_0, hγ₂_1, hγ₂_len⟩ :=
      exists_clamped_curve_of_chainList hU s.stop_mem hq hl
    obtain ⟨γ, hγ_c1, hγ_mem, hγ_0, hγ_1, hγ_len⟩ :=
      exists_clamped_curve_append hU hγ₁_c1 hγ₁_mem hγ₁_0 hγ₁_1 hγ₁_len
        hγ₂_c1 hγ₂_mem hγ₂_0 hγ₂_1 hγ₂_len
    exact ⟨γ, hγ_c1, hγ_mem, hγ_0, hγ_1, by simpa [List.map_cons, List.sum_cons] using hγ_len⟩

/-- **Royden's Integral Theorem (1971)**: on any open preconnected subset `U` of a complex normed
space `E`, the chain Kobayashi pseudodistance `Complex.kobayashiDistOn U p q` between `p, q ∈ U`
equals the infimum of the integrated Kobayashi–Royden speed over all globally `C¹` curves in `U`
joining `p` to `q`. -/
theorem kobayashiDistOn_eq_iInf_integral_kobayashiMetric {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) {p q : E} (hp : p ∈ U) (hq : q ∈ U) :
    kobayashiDistOn U p q =
      sInf {L : ℝ | ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ Set.MapsTo γ (Set.Icc (0 : ℝ) 1) U ∧
        γ 0 = p ∧ γ 1 = q ∧ (∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t)) = L} := by
  let S : Set ℝ := {L : ℝ | ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ Set.MapsTo γ (Set.Icc (0 : ℝ) 1) U ∧
    γ 0 = p ∧ γ 1 = q ∧ (∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t)) = L}
  obtain ⟨c₀⟩ := nonempty_kobayashiChain_of_isOpen_isPreconnected hU hconn hp hq
  have hchain_to_S : ∀ c : KobayashiChain U p q, ∃ L ∈ S, L ≤ c.totalLength := fun c ↦ by
    obtain ⟨γ, hγ_c1, hγ_mem, hγ_0, hγ_1, hγ_len⟩ :=
      exists_clamped_curve_of_chainList hU hp hq c.valid
    refine ⟨∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t),
      ⟨γ, hγ_c1, fun t _ ↦ hγ_mem t, hγ_0 0 le_rfl, hγ_1 1 le_rfl, rfl⟩, ?_⟩
    rwa [← KobayashiChain.totalLength_def] at hγ_len
  obtain ⟨L₀, hL₀_mem, -⟩ := hchain_to_S c₀
  have hS_low : ∀ L ∈ S, kobayashiDistOn U p q ≤ L := by
    rintro _ ⟨γ, hγ_c1, hmaps, rfl, rfl, rfl⟩
    exact kobayashiDistOn_le_integral_kobayashiMetric_of_contDiff hU hγ_c1 hmaps
  refine le_antisymm (le_csInf ⟨L₀, hL₀_mem⟩ hS_low) (le_kobayashiDistOn ⟨c₀⟩ fun c ↦ ?_)
  obtain ⟨L, hL_mem, hL_le⟩ := hchain_to_S c
  exact (csInf_le ⟨kobayashiDistOn U p q, hS_low⟩ hL_mem).trans hL_le

end RoydenIntegralTheorem

section ComparisonAndMetricTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Infinitesimal-to-global comparison for Kobayashi pseudodistances**: if `U ⊆ V` are open sets
with `U` preconnected and `kobayashiMetric V z v ≤ c * kobayashiMetric U z v` (`0 ≤ c`) for all
`z ∈ U` and `v ∈ E`, then `kobayashiDistOn V p q ≤ c * kobayashiDistOn U p q` for all `p, q ∈ U`.
-/
theorem kobayashiDistOn_le_mul_of_kobayashiMetric_le {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hconn : IsPreconnected U) (hUV : U ⊆ V) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ U, ∀ v : E, kobayashiMetric V z v ≤ c * kobayashiMetric U z v)
    {p q : E} (hp : p ∈ U) (hq : q ∈ U) :
    kobayashiDistOn V p q ≤ c * kobayashiDistOn U p q := by
  let S : Set ℝ := {L : ℝ | ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ Set.MapsTo γ (Set.Icc (0 : ℝ) 1) U ∧
    γ 0 = p ∧ γ 1 = q ∧ (∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t)) = L}
  have heq := kobayashiDistOn_eq_iInf_integral_kobayashiMetric hU hconn hp hq
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc1_pos : 0 < c + 1 := by linarith
  obtain ⟨c₀⟩ := nonempty_kobayashiChain_of_isOpen_isPreconnected hU hconn hp hq
  obtain ⟨γ₀, hγ₀_c1, hγ₀_mem, hγ₀_0, hγ₀_1, -⟩ :=
    exists_clamped_curve_of_chainList hU hp hq c₀.valid
  have hS_ne : S.Nonempty := ⟨_, γ₀, hγ₀_c1, fun t _ ↦ hγ₀_mem t, hγ₀_0 0 le_rfl, hγ₀_1 1 le_rfl,
    rfl⟩
  have hlt : sInf S < kobayashiDistOn U p q + ε / (c + 1) := by
    rw [← heq]; linarith [div_pos hε hc1_pos]
  obtain ⟨_, ⟨γ, hγ_c1, hmaps, rfl, rfl, rfl⟩, hγ_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
  have hmapsV : MapsTo γ (Icc (0 : ℝ) 1) V := hmaps.mono_right hUV
  have hV_le := kobayashiDistOn_le_integral_kobayashiMetric_of_contDiff hV hγ_c1 hmapsV
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_kobayashiMetric_comp_of_contDiff hV zero_le_one hγ_c1 hmapsV)
    ((intervalIntegrable_kobayashiMetric_comp_of_contDiff hU zero_le_one hγ_c1 hmaps).const_mul c)
    (fun t ht ↦ h (γ t) (hmaps ht) (deriv γ t))
  rw [intervalIntegral.integral_const_mul] at hmono
  have hmul_lt : c * (∫ t in (0 : ℝ)..1, kobayashiMetric U (γ t) (deriv γ t)) ≤
      c * (kobayashiDistOn U (γ 0) (γ 1) + ε / (c + 1)) :=
    mul_le_mul_of_nonneg_left hγ_lt.le hc
  have hrem_le : c * (ε / (c + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hc1_pos]; linarith
  linarith only [hV_le, hmono, hmul_lt, hrem_le]

private lemma exists_norm_sub_le_mul_kobayashiDistOn {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hbdd : Bornology.IsBounded U) {x : E} (hx : x ∈ U) :
    ∃ R > 0, ∀ y ∈ U, ‖x - y‖ / R ≤ kobayashiDistOn U x y := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall x
  let R : ℝ := max C 0 + 1
  have hR : 0 < R := by positivity
  have hU_R : ∀ u ∈ U, ‖u - x‖ < R := fun u hu ↦ by
    have hmem : ‖u - x‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hu
    linarith [le_max_left C 0]
  refine ⟨R, hR, fun y hy ↦ ?_⟩
  have hlow := artanh_div_le_kobayashiDistOn hR hU_R hx hy
    (nonempty_kobayashiChain_of_isOpen_isPreconnected hU hconn hx hy)
  have hdiv_lt : ‖x - y‖ / R < 1 := (div_lt_one hR).mpr (by rw [norm_sub_rev]; exact hU_R y hy)
  exact (Real.self_le_artanh (div_nonneg (norm_nonneg _) hR.le) hdiv_lt).trans hlow

/-- Explicit `MetricSpace` structure on `Complex.KobayashiDomain U` for any bounded open
preconnected domain `U ⊆ E` (Barth, 1972), removing any convexity assumption. -/
@[instance_reducible]
noncomputable def kobayashiDomainMetricSpace {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hbdd : Bornology.IsBounded U) :
    MetricSpace (KobayashiDomain U) where
  dist x y := kobayashiDistOn U x.val y.val
  dist_self x := kobayashiDistOn_self U x.val
  dist_comm x y := kobayashiDistOn_comm U x.val y.val
  dist_triangle x y z := kobayashiDistOn_triangle
    (nonempty_kobayashiChain_of_isOpen_isPreconnected hU hconn x.property y.property)
    (nonempty_kobayashiChain_of_isOpen_isPreconnected hU hconn y.property z.property)
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨R, hR, hlow⟩ := exists_norm_sub_le_mul_kobayashiDistOn hU hconn hbdd x.property
    have hle : ‖x.val - y.val‖ / R ≤ 0 := (hlow y.val y.property).trans_eq h
    have hnorm0 : ‖x.val - y.val‖ = 0 :=
      le_antisymm (by nlinarith [hR, (div_le_iff₀ hR).mp hle]) (norm_nonneg _)
    exact KobayashiDomain.ext (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)))

/-- Distance in `Complex.kobayashiDomainMetricSpace` is `Complex.kobayashiDistOn`. -/
@[simp]
theorem kobayashiDomainMetricSpace_dist_eq {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hbdd : Bornology.IsBounded U) (x y : KobayashiDomain U) :
    @dist _ (kobayashiDomainMetricSpace hU hconn hbdd).toDist x y =
      kobayashiDistOn U x.val y.val := by
  rfl

/-- **Barth's Theorem on Bounded Open Connected Domains**: the identity bijection
`Complex.KobayashiDomain U ≃ₜ ↥U` is a homeomorphism between the Kobayashi metric topology and the
ambient norm subspace topology for any bounded open preconnected domain `U ⊆ E`. -/
noncomputable def kobayashiDomainHomeomorphSubtype {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hbdd : Bornology.IsBounded U) :
    let _ : MetricSpace (KobayashiDomain U) := kobayashiDomainMetricSpace hU hconn hbdd
    KobayashiDomain U ≃ₜ ↥U := by
  let _ : MetricSpace (KobayashiDomain U) := kobayashiDomainMetricSpace hU hconn hbdd
  refine { toEquiv := KobayashiDomain.equivSubtype U, continuous_toFun := ?_,
           continuous_invFun := ?_ }
  · refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    obtain ⟨R, hR, hlow⟩ := exists_norm_sub_le_mul_kobayashiDistOn hU hconn hbdd x.property
    refine ⟨ε / R, div_pos hε hR, fun y hy ↦ ?_⟩
    have hle : ‖x.val - y.val‖ / R ≤ dist y x := by
      rw [dist_comm]; exact hlow y.val y.property
    have hnorm_lt : ‖y.val - x.val‖ < ε := by
      rw [norm_sub_rev]
      exact (div_lt_div_iff_of_pos_right hR).mp (hle.trans_lt hy)
    change dist (KobayashiDomain.equivSubtype U y) (KobayashiDomain.equivSubtype U x) < ε
    rw [KobayashiDomain.equivSubtype_apply, KobayashiDomain.equivSubtype_apply, Subtype.dist_eq,
      dist_eq_norm]
    exact hnorm_lt
  · refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x.1 x.2
    let δ : ℝ := r * Real.tanh (min ε 1) / 2
    have htanh_pos : 0 < Real.tanh (min ε 1) := by
      rw [← Real.tanh_zero]; exact Real.tanh_strictMono (lt_min hε zero_lt_one)
    refine ⟨δ, by positivity, fun y hy ↦ ?_⟩
    have hy_norm : ‖y.1 - x.1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hy
    have htanh_lt : Real.tanh (min ε 1) < 1 := Real.tanh_lt_one _
    have hy_ball : y.1 ∈ Metric.ball x.1 r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hy_norm.trans (by dsimp only [δ]; nlinarith)
    have hupp := kobayashiDistOn_le_artanh_div hr_pos hr_sub hy_ball
    have hquot_lt : ‖y.1 - x.1‖ / r < Real.tanh (min ε 1) := by
      rw [div_lt_iff₀ hr_pos]; dsimp only [δ] at hy_norm; nlinarith
    have hartanh_lt : Real.artanh (‖y.1 - x.1‖ / r) < min ε 1 := by
      have hq_nn : 0 ≤ ‖y.1 - x.1‖ / r := div_nonneg (norm_nonneg _) hr_pos.le
      have hlt := Real.artanh_lt_artanh (by linarith only [hq_nn]) htanh_lt hquot_lt
      rwa [Real.artanh_tanh] at hlt
    change dist ((KobayashiDomain.equivSubtype U).symm y)
      ((KobayashiDomain.equivSubtype U).symm x) < ε
    rw [KobayashiDomain.equivSubtype_symm_apply, KobayashiDomain.equivSubtype_symm_apply]
    change kobayashiDistOn U (KobayashiDomain.ofSubtype y).val
      (KobayashiDomain.ofSubtype x).val < ε
    rw [KobayashiDomain.val_ofSubtype, KobayashiDomain.val_ofSubtype, kobayashiDistOn_comm]
    exact (hupp.trans_lt hartanh_lt).trans_le (min_le_left _ _)

@[simp]
theorem kobayashiDomainHomeomorphSubtype_apply {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hbdd : Bornology.IsBounded U) (x : KobayashiDomain U) :
    kobayashiDomainHomeomorphSubtype hU hconn hbdd x = x.toSubtype := by
  change KobayashiDomain.equivSubtype U x = x.toSubtype
  exact KobayashiDomain.equivSubtype_apply x

@[simp]
theorem kobayashiDomainHomeomorphSubtype_symm_apply {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hbdd : Bornology.IsBounded U) (x : ↥U) :
    (@Homeomorph.symm _ _
      (kobayashiDomainMetricSpace hU hconn hbdd).toUniformSpace.toTopologicalSpace
      _ (kobayashiDomainHomeomorphSubtype hU hconn hbdd)) x = KobayashiDomain.ofSubtype x := by
  change (KobayashiDomain.equivSubtype U).symm x = KobayashiDomain.ofSubtype x
  exact KobayashiDomain.equivSubtype_symm_apply x

end ComparisonAndMetricTopology

section BenchmarksAndSharpness

/-- **Concrete benchmark on the planar unit disc**: Royden's `C¹` curve-length infimum on
`Metric.ball (0 : ℂ) 1` between `0` and `1 / 2` evaluates to `Real.artanh (1 / 2) > 0`, while the
Hahn–Banach Euclidean lower bound gives `1 / 4 ≤ kobayashiMetric (ball (0 : ℂ) 1) 0 (1 / 2)`. -/
theorem sInf_integral_kobayashiMetric_unitDisc_zero_half :
    sInf {L : ℝ | ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (Metric.ball (0 : ℂ) 1) ∧ γ 0 = 0 ∧ γ 1 = (1 / 2 : ℂ) ∧
      (∫ t in (0 : ℝ)..1, kobayashiMetric (Metric.ball (0 : ℂ) 1) (γ t) (deriv γ t)) = L} =
        Real.artanh (1 / 2) ∧
      (1 / 4 : ℝ) ≤ kobayashiMetric (Metric.ball (0 : ℂ) 1) 0 (1 / 2 : ℂ) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hconn : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isPreconnected
  rw [← kobayashiDistOn_eq_iInf_integral_kobayashiMetric isOpen_ball hconn h0 hhalf]
  refine ⟨kobayashiDistOn_unitDisc_zero_half.1, ?_⟩
  have hlow := div_le_kobayashiMetric_of_subset_ball isOpen_ball zero_lt_one
    (c := (0 : ℂ)) (fun w hw ↦ by simpa [mem_ball_zero_iff] using hw) h0 (1 / 2 : ℂ)
  rwa [show ‖(1 / 2 : ℂ)‖ / (2 * 1) = (1 / 4 : ℝ) by norm_num] at hlow

/-- **Sharpness of boundedness in `Complex.kobayashiDomainMetricSpace`**: on the open connected
unbounded domain `Set.univ : Set ℂ`, Royden's `C¹` curve-length infimum and
`Complex.kobayashiDistOn` between the distinct points `0` and `1` both vanish (`= 0`), so
`kobayashiDistOn (Set.univ : Set ℂ)` fails to separate distinct points. -/
theorem sInf_integral_kobayashiMetric_univ_zero_one :
    (0 : ℂ) ≠ 1 ∧
      sInf {L : ℝ | ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (Set.univ : Set ℂ) ∧ γ 0 = 0 ∧ γ 1 = 1 ∧
        (∫ t in (0 : ℝ)..1, kobayashiMetric (Set.univ : Set ℂ) (γ t) (deriv γ t)) = L} = 0 ∧
      kobayashiDistOn (Set.univ : Set ℂ) 0 1 = 0 := by
  refine ⟨zero_ne_one, ?_, kobayashiDistOn_univ_zero_one⟩
  rw [← kobayashiDistOn_eq_iInf_integral_kobayashiMetric isOpen_univ isPreconnected_univ
    (mem_univ 0) (mem_univ 1)]
  exact kobayashiDistOn_univ_zero_one

end BenchmarksAndSharpness

end Complex
