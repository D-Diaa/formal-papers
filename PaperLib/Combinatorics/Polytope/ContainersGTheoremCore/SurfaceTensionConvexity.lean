module

public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexity, Exact Hessian, and Global Maximum of the Lozenge Surface Tension

This module establishes the global continuity, exact directional Hessian calculus, strict concavity,
positivity, and unique global maximization of the lozenge-tiling surface tension
`Combinatorics.LozengeTiling.lozengeSurfaceTension` under standard Lean axioms:

1. **Global continuity**: `continuous_lozengeSurfaceTension` proves continuity on all of `ℝ × ℝ`
   by showing continuity of `HyperbolicSurface.lobachevsky` via
   `intervalIntegral.continuous_primitive` and pasting on the closed sets `closedSlopeTriangle`
   and `liquidSlopeTriangleᶜ`.
2. **Trigonometric Hessian identities and directional derivatives**: for `p ∈ liquidSlopeTriangle`
   with angles `α = π(1 - p.1)`, `β = -π p.2`, `γ = π(p.1 + p.2)` summing to `π`, proves the exact
   cotangent identities `cot α + cot γ = sin β / (sin α * sin γ) > 0`,
   `cot β + cot γ = sin α / (sin β * sin γ) > 0`, and
   `(cot α + cot γ) * (cot β + cot γ) - cot γ ^ 2 = 1`, yielding positive definiteness of the
   Hessian quadratic form `lozengeHessianQuadForm` and exact first and second directional
   derivatives along lines inside `liquidSlopeTriangle`.
3. **Strict concavity and closed-triangle concavity**: derives
   `strictConcaveOn_lozengeSurfaceTension`, `strictConvexOn_neg_lozengeSurfaceTension`, and
   `concaveOn_lozengeSurfaceTension_closedSlopeTriangle`.
4. **Positivity, nonnegativity, unique global maximum, and midpoint dichotomy**: proves
   `lozengeSurfaceTension_nonneg`, `lozengeSurfaceTension_pos_of_mem_liquidSlopeTriangle`,
   `lozengeSurfaceTension_le_barycenter`, `lozengeSurfaceTension_eq_barycenter_iff`, and the
   boundary-midpoint equality characterization `lozengeSurfaceTension_midpoint_strict_or_same_edge`.
5. **Non-degenerate witnesses**: explicit strict interior midpoint concavity witness and boundary
   edge equality witness.

## Main declarations

- `Combinatorics.LozengeTiling.continuous_lozengeSurfaceTension`: global continuity on `ℝ × ℝ`.
- `Combinatorics.LozengeTiling.lozengeHessianQuadForm`,
  `Combinatorics.LozengeTiling.lozengeHessianQuadForm_pos`: positive-definite Hessian quadratic
  form on `liquidSlopeTriangle`.
- `Combinatorics.LozengeTiling.hasDerivAt_lozengeSurfaceTension_line`,
  `Combinatorics.LozengeTiling.hasDerivAt_deriv_lozengeSurfaceTension_line`: exact directional
  first and second derivatives inside `liquidSlopeTriangle`.
- `Combinatorics.LozengeTiling.strictConcaveOn_lozengeSurfaceTension`,
  `Combinatorics.LozengeTiling.strictConvexOn_neg_lozengeSurfaceTension`,
  `Combinatorics.LozengeTiling.concaveOn_lozengeSurfaceTension_closedSlopeTriangle`: strict
  concavity on `liquidSlopeTriangle` and concavity on `closedSlopeTriangle`.
- `Combinatorics.LozengeTiling.lozengeSurfaceTension_nonneg`,
  `Combinatorics.LozengeTiling.lozengeSurfaceTension_pos_of_mem_liquidSlopeTriangle`,
  `Combinatorics.LozengeTiling.lozengeSurfaceTension_le_barycenter`,
  `Combinatorics.LozengeTiling.lozengeSurfaceTension_eq_barycenter_iff`,
  `Combinatorics.LozengeTiling.lozengeSurfaceTension_midpoint_strict_or_same_edge`: positivity,
  unique global maximum at `(2 / 3, -1 / 3)`, and boundary midpoint dichotomy.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Filter HyperbolicSurface MeasureTheory Real Set Topology

/-! ### 1. Global Continuity of `lozengeSurfaceTension` -/

private lemma intervalIntegrable_log_two_sin (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.log |2 * Real.sin t|) volume a b := by
  rw [show (fun t ↦ Real.log |2 * Real.sin t|) = fun t ↦ Real.log (2 * Real.sin t) from
    funext fun _ ↦ Real.log_abs _]
  exact (AnalyticOnNhd.mul (analyticOnNhd_const (v := (2 : ℝ)))
    Real.analyticOnNhd_sin).meromorphicOn.intervalIntegrable_log

private lemma continuous_lobachevsky : Continuous lobachevsky := by
  have hfun : lobachevsky = fun θ ↦ -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin t| :=
    funext lobachevsky_def
  rw [hfun]
  exact (intervalIntegral.continuous_primitive intervalIntegrable_log_two_sin 0).neg

/-- Surface tension vanishes everywhere outside the open liquid slope triangle
`liquidSlopeTriangle`. -/
theorem lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle {p : ℝ × ℝ}
    (hp : p ∉ liquidSlopeTriangle) : lozengeSurfaceTension p = 0 := by
  by_cases hcl : p ∈ closedSlopeTriangle
  · exact lozengeSurfaceTension_eq_zero_of_boundary ⟨hcl, hp⟩
  · exact lozengeSurfaceTension_of_notMem hcl

/-- Global continuity of the lozenge surface tension `lozengeSurfaceTension` on `ℝ × ℝ`. -/
theorem continuous_lozengeSurfaceTension : Continuous lozengeSurfaceTension := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    (Real.pi)⁻¹ *
      (lobachevsky (Real.pi * (1 - p.1)) + lobachevsky (-Real.pi * p.2) +
        lobachevsky (Real.pi * (p.1 + p.2)))
  have hF : Continuous F := by
    refine continuous_const.mul (((continuous_lobachevsky.comp ?_).add
      (continuous_lobachevsky.comp ?_)).add (continuous_lobachevsky.comp ?_))
    · exact continuous_const.mul (continuous_const.sub continuous_fst)
    · exact continuous_const.mul continuous_snd
    · exact continuous_const.mul (continuous_fst.add continuous_snd)
  have hcont_cl : ContinuousOn lozengeSurfaceTension closedSlopeTriangle :=
    hF.continuousOn.congr fun _ hp ↦ lozengeSurfaceTension_of_mem hp
  have hcont_compl : ContinuousOn lozengeSurfaceTension liquidSlopeTriangleᶜ :=
    continuousOn_const.congr fun _ hp ↦
      lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle hp
  have hunion : closedSlopeTriangle ∪ liquidSlopeTriangleᶜ = Set.univ := by
    ext p
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hp : p ∈ liquidSlopeTriangle
    · exact Or.inl (liquidSlopeTriangle_subset_closedSlopeTriangle hp)
    · exact Or.inr hp
  have hcont_univ : ContinuousOn lozengeSurfaceTension Set.univ := by
    rw [← hunion]
    exact (continuousOn_union_iff_of_isClosed isClosed_closedSlopeTriangle
      isOpen_liquidSlopeTriangle.isClosed_compl).mpr ⟨hcont_cl, hcont_compl⟩
  exact continuousOn_univ.mp hcont_univ

/-! ### 2. Exact Trigonometric Hessian Identities and Directional Derivatives -/

/-- Cotangent sum identity for angles `α, β, γ ∈ (0, π)` summing to `π`:
`cot α + cot γ = sin β / (sin α * sin γ)`. -/
theorem cot_add_cot_eq_sin_div {α β γ : ℝ} (hα : α ∈ Ioo 0 Real.pi) (hγ : γ ∈ Ioo 0 Real.pi)
    (hsum : α + β + γ = Real.pi) :
    Real.cot α + Real.cot γ = Real.sin β / (Real.sin α * Real.sin γ) := by
  have hsinα : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  have hsinγ : Real.sin γ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2).ne'
  have hsinβ : Real.sin β = Real.sin (α + γ) := by
    rw [show α + γ = Real.pi - β by linarith, Real.sin_pi_sub]
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, hsinβ, Real.sin_add]
  field_simp [hsinα, hsinγ]
  ring

/-- Positivity of `cot α + cot γ` for triangle angles `α, β, γ ∈ (0, π)` summing to `π`. -/
theorem cot_add_cot_pos {α β γ : ℝ} (hα : α ∈ Ioo 0 Real.pi) (hβ : β ∈ Ioo 0 Real.pi)
    (hγ : γ ∈ Ioo 0 Real.pi) (hsum : α + β + γ = Real.pi) :
    0 < Real.cot α + Real.cot γ := by
  rw [cot_add_cot_eq_sin_div hα hγ hsum]
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
  positivity

/-- Exact determinant identity `(cot α + cot γ) * (cot β + cot γ) - cot γ ^ 2 = 1` for triangle
angles `α, β, γ ∈ (0, π)` summing to `π`. -/
theorem cot_hessian_det_eq_one {α β γ : ℝ} (hα : α ∈ Ioo 0 Real.pi) (hβ : β ∈ Ioo 0 Real.pi)
    (hγ : γ ∈ Ioo 0 Real.pi) (hsum : α + β + γ = Real.pi) :
    (Real.cot α + Real.cot γ) * (Real.cot β + Real.cot γ) - Real.cot γ ^ 2 = 1 := by
  have hsinα : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  have hsinβ : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).ne'
  have hsinγ : Real.sin γ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2).ne'
  have h1 := cot_add_cot_eq_sin_div hα hγ hsum
  have h2 := cot_add_cot_eq_sin_div (α := β) (β := α) (γ := γ) hβ hγ (by linarith)
  rw [h1, h2, Real.cot_eq_cos_div_sin]
  field_simp [hsinα, hsinβ, hsinγ]
  have hpyth := Real.sin_sq_add_cos_sq γ
  linarith

/-- Positive-definite Hessian quadratic form of `-π⁻¹ σ` at `p` in direction `v`:
`Q(p, v) = (cot α + cot γ) * v.1 ^ 2 + 2 * cot γ * v.1 * v.2 + (cot β + cot γ) * v.2 ^ 2`,
where `α = π(1 - p.1)`, `β = -π p.2`, `γ = π(p.1 + p.2)`. -/
noncomputable def lozengeHessianQuadForm (p v : ℝ × ℝ) : ℝ :=
  (Real.cot (Real.pi * (1 - p.1)) + Real.cot (Real.pi * (p.1 + p.2))) * v.1 ^ 2 +
    2 * Real.cot (Real.pi * (p.1 + p.2)) * v.1 * v.2 +
    (Real.cot (-Real.pi * p.2) + Real.cot (Real.pi * (p.1 + p.2))) * v.2 ^ 2

theorem lozengeHessianQuadForm_def (p v : ℝ × ℝ) :
    lozengeHessianQuadForm p v =
      (Real.cot (Real.pi * (1 - p.1)) + Real.cot (Real.pi * (p.1 + p.2))) * v.1 ^ 2 +
        2 * Real.cot (Real.pi * (p.1 + p.2)) * v.1 * v.2 +
        (Real.cot (-Real.pi * p.2) + Real.cot (Real.pi * (p.1 + p.2))) * v.2 ^ 2 := by
  rfl

private lemma liquidSlopeTriangle_angles {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) :
    Real.pi * (1 - p.1) ∈ Ioo 0 Real.pi ∧
      -Real.pi * p.2 ∈ Ioo 0 Real.pi ∧
      Real.pi * (p.1 + p.2) ∈ Ioo 0 Real.pi ∧
      Real.pi * (1 - p.1) + (-Real.pi * p.2) + Real.pi * (p.1 + p.2) = Real.pi := by
  rcases hp with ⟨hs0, hs1, ht1, ht0, hst⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩, by ring⟩

/-- Strict positive definiteness of `lozengeHessianQuadForm p v` for every `p ∈ liquidSlopeTriangle`
and every nonzero direction `v ≠ 0`. -/
theorem lozengeHessianQuadForm_pos {p v : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) (hv : v ≠ 0) :
    0 < lozengeHessianQuadForm p v := by
  obtain ⟨hα, hβ, hγ, hsum⟩ := liquidSlopeTriangle_angles hp
  set a := Real.cot (Real.pi * (1 - p.1)) + Real.cot (Real.pi * (p.1 + p.2))
  set b := Real.cot (Real.pi * (p.1 + p.2))
  set c := Real.cot (-Real.pi * p.2) + Real.cot (Real.pi * (p.1 + p.2))
  have ha : 0 < a := cot_add_cot_pos hα hβ hγ hsum
  have hdet : a * c - b ^ 2 = 1 := cot_hessian_det_eq_one hα hβ hγ hsum
  have hid : a * lozengeHessianQuadForm p v = (a * v.1 + b * v.2) ^ 2 + v.2 ^ 2 := by
    rw [lozengeHessianQuadForm_def]
    calc a * (a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2)
        = (a * v.1 + b * v.2) ^ 2 + (a * c - b ^ 2) * v.2 ^ 2 := by ring
      _ = (a * v.1 + b * v.2) ^ 2 + v.2 ^ 2 := by rw [hdet, one_mul]
  have hpos : 0 < (a * v.1 + b * v.2) ^ 2 + v.2 ^ 2 := by
    by_cases hv2 : v.2 = 0
    · have hv1 : v.1 ≠ 0 := by
        intro h1
        apply hv
        ext <;> assumption
      rw [hv2]
      have hne : a * v.1 + b * 0 ≠ 0 := by simp [ha.ne', hv1]
      positivity
    · have hsq1 : 0 ≤ (a * v.1 + b * v.2) ^ 2 := sq_nonneg _
      have hsq2 : 0 < v.2 ^ 2 := sq_pos_of_ne_zero hv2
      linarith
  nlinarith

private lemma hasDerivAt_line_angles (p v : ℝ × ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.pi * (1 - (p + t • v).1)) (-Real.pi * v.1) r ∧
      HasDerivAt (fun t : ℝ ↦ -Real.pi * (p + t • v).2) (-Real.pi * v.2) r ∧
      HasDerivAt (fun t : ℝ ↦ Real.pi * ((p + t • v).1 + (p + t • v).2))
        (Real.pi * (v.1 + v.2)) r := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ ↦ (1 - p.1) - t * v.1) (-v.1) r := by
      simpa using ((hasDerivAt_id r).mul_const v.1).const_sub (1 - p.1)
    have h2 : (fun t : ℝ ↦ Real.pi * (1 - (p + t • v).1)) =
        fun t : ℝ ↦ Real.pi * ((1 - p.1) - t * v.1) := by
      ext t; simp [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    rw [h2]
    exact (h1.const_mul Real.pi).congr_deriv (by ring)
  · have h1 : HasDerivAt (fun t : ℝ ↦ p.2 + t * v.2) v.2 r := by
      simpa using ((hasDerivAt_id r).mul_const v.2).const_add p.2
    have h2 : (fun t : ℝ ↦ -Real.pi * (p + t • v).2) =
        fun t : ℝ ↦ -Real.pi * (p.2 + t * v.2) := by
      ext t; simp [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [h2]
    exact h1.const_mul (-Real.pi)
  · have h1 : HasDerivAt (fun t : ℝ ↦ (p.1 + p.2) + t * (v.1 + v.2)) (v.1 + v.2) r := by
      simpa using ((hasDerivAt_id r).mul_const (v.1 + v.2)).const_add (p.1 + p.2)
    have h2 : (fun t : ℝ ↦ Real.pi * ((p + t • v).1 + (p + t • v).2)) =
        fun t : ℝ ↦ Real.pi * ((p.1 + p.2) + t * (v.1 + v.2)) := by
      ext t; simp [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [h2]
    exact h1.const_mul Real.pi

/-- Directional derivative formula of `lozengeSurfaceTension` along a line `t ↦ p + t • v` at any
parameter `r` with `p + r • v ∈ liquidSlopeTriangle`. -/
theorem hasDerivAt_lozengeSurfaceTension_line {p v : ℝ × ℝ} {r : ℝ}
    (hr : p + r • v ∈ liquidSlopeTriangle) :
    HasDerivAt (fun t ↦ lozengeSurfaceTension (p + t • v))
      (v.1 * Real.log (Real.sin (Real.pi * (1 - (p + r • v).1)) /
          Real.sin (Real.pi * ((p + r • v).1 + (p + r • v).2))) +
        v.2 * Real.log (Real.sin (-Real.pi * (p + r • v).2) /
          Real.sin (Real.pi * ((p + r • v).1 + (p + r • v).2)))) r := by
  obtain ⟨hα, hβ, hγ, _⟩ := liquidSlopeTriangle_angles hr
  obtain ⟨ha1, ha2, ha3⟩ := hasDerivAt_line_angles p v r
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd1 := (hasDerivAt_lobachevsky hα).comp r ha1
  have hd2 := (hasDerivAt_lobachevsky hβ).comp r ha2
  have hd3 := (hasDerivAt_lobachevsky hγ).comp r ha3
  have hsum := ((hd1.add hd2).add hd3).const_mul (Real.pi)⁻¹
  have hev : (fun t : ℝ ↦ lozengeSurfaceTension (p + t • v)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (Real.pi)⁻¹ *
        (lobachevsky (Real.pi * (1 - (p + t • v).1)) +
          lobachevsky (-Real.pi * (p + t • v).2) +
          lobachevsky (Real.pi * ((p + t • v).1 + (p + t • v).2))) := by
    have hnhd : {t : ℝ | p + t • v ∈ liquidSlopeTriangle} ∈ 𝓝 r :=
      (isOpen_liquidSlopeTriangle.preimage
        (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds hr
    filter_upwards [hnhd] with t ht
    exact lozengeSurfaceTension_of_mem (liquidSlopeTriangle_subset_closedSlopeTriangle ht)
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsin1 : 0 < Real.sin (Real.pi * (1 - (p + r • v).1)) :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsin2 : 0 < Real.sin (-Real.pi * (p + r • v).2) :=
    Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have hsin3 : 0 < Real.sin (Real.pi * ((p + r • v).1 + (p + r • v).2)) :=
    Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
  rw [Real.log_mul two_ne_zero hsin1.ne', Real.log_mul two_ne_zero hsin2.ne',
    Real.log_mul two_ne_zero hsin3.ne', Real.log_div hsin1.ne' hsin3.ne',
    Real.log_div hsin2.ne' hsin3.ne']
  field_simp [hpi.ne']
  ring

private lemma hasDerivAt_log_sin_comp {a : ℝ → ℝ} {a' r : ℝ}
    (ha : HasDerivAt a a' r) (hmem : a r ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun t ↦ Real.log (Real.sin (a t))) (Real.cot (a r) * a') r := by
  have hsin : Real.sin (a r) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2).ne'
  have h1 : HasDerivAt (fun t ↦ Real.sin (a t)) (Real.cos (a r) * a') r :=
    (Real.hasDerivAt_sin (a r)).comp r ha
  refine (h1.log hsin).congr_deriv ?_
  rw [Real.cot_eq_cos_div_sin]
  ring

/-- Exact directional second derivative of `lozengeSurfaceTension` along a line `t ↦ p + t • v` at
any parameter `r` with `p + r • v ∈ liquidSlopeTriangle`:
`(d²/dt²) σ(p + t • v)|_{t = r} = -π * lozengeHessianQuadForm (p + r • v) v`. -/
theorem hasDerivAt_deriv_lozengeSurfaceTension_line {p v : ℝ × ℝ} {r : ℝ}
    (hr : p + r • v ∈ liquidSlopeTriangle) :
    HasDerivAt (deriv (fun t ↦ lozengeSurfaceTension (p + t • v)))
      (-Real.pi * lozengeHessianQuadForm (p + r • v) v) r := by
  obtain ⟨hα, hβ, hγ, _⟩ := liquidSlopeTriangle_angles hr
  obtain ⟨ha1, ha2, ha3⟩ := hasDerivAt_line_angles p v r
  have hd1 := hasDerivAt_log_sin_comp ha1 hα
  have hd2 := hasDerivAt_log_sin_comp ha2 hβ
  have hd3 := hasDerivAt_log_sin_comp ha3 hγ
  have hcomb := ((hd1.sub hd3).const_mul v.1).add ((hd2.sub hd3).const_mul v.2)
  have hev : deriv (fun t ↦ lozengeSurfaceTension (p + t • v)) =ᶠ[𝓝 r]
      fun t ↦ v.1 * (Real.log (Real.sin (Real.pi * (1 - (p + t • v).1))) -
          Real.log (Real.sin (Real.pi * ((p + t • v).1 + (p + t • v).2)))) +
        v.2 * (Real.log (Real.sin (-Real.pi * (p + t • v).2)) -
          Real.log (Real.sin (Real.pi * ((p + t • v).1 + (p + t • v).2)))) := by
    have hnhd : {t : ℝ | p + t • v ∈ liquidSlopeTriangle} ∈ 𝓝 r :=
      (isOpen_liquidSlopeTriangle.preimage
        (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds hr
    filter_upwards [hnhd] with t ht
    obtain ⟨hαt, hβt, hγt, _⟩ := liquidSlopeTriangle_angles ht
    have hs1 : Real.sin (Real.pi * (1 - (p + t • v).1)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hαt.1 hαt.2).ne'
    have hs2 : Real.sin (-Real.pi * (p + t • v).2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hβt.1 hβt.2).ne'
    have hs3 : Real.sin (Real.pi * ((p + t • v).1 + (p + t • v).2)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hγt.1 hγt.2).ne'
    rw [(hasDerivAt_lozengeSurfaceTension_line ht).deriv, Real.log_div hs1 hs3,
      Real.log_div hs2 hs3]
  refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [lozengeHessianQuadForm_def]
  ring

/-! ### 3. Strict Concavity on `liquidSlopeTriangle` and Concavity on `closedSlopeTriangle` -/

/-- Convexity of the open liquid slope triangle `liquidSlopeTriangle`. -/
theorem convex_liquidSlopeTriangle : Convex ℝ liquidSlopeTriangle := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
  rw [mem_liquidSlopeTriangle]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Convexity of the closed slope triangle `closedSlopeTriangle`. -/
theorem convex_closedSlopeTriangle : Convex ℝ closedSlopeTriangle := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
  rw [mem_closedSlopeTriangle]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Any convex combination of a point in `closedSlopeTriangle` with a strictly positive weight on a
point in `liquidSlopeTriangle` lies in `liquidSlopeTriangle`. -/
theorem convex_comb_mem_liquidSlopeTriangle {p q : ℝ × ℝ} (hp : p ∈ closedSlopeTriangle)
    (hq : q ∈ liquidSlopeTriangle) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1) :
    a • p + b • q ∈ liquidSlopeTriangle := by
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp5⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4, hq5⟩
  rw [mem_liquidSlopeTriangle]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Strict concavity of `lozengeSurfaceTension` on the open liquid slope triangle
`liquidSlopeTriangle`. -/
theorem strictConcaveOn_lozengeSurfaceTension :
    StrictConcaveOn ℝ liquidSlopeTriangle lozengeSurfaceTension := by
  refine ⟨convex_liquidSlopeTriangle, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let v : ℝ × ℝ := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  let g : ℝ → ℝ := fun t ↦ lozengeSurfaceTension (x + t • v)
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (continuous_lozengeSurfaceTension.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ liquidSlopeTriangle := by
    intro t ht
    have heq : x + t • v = (1 - t) • x + t • y := by
      ext <;> simp [v, smul_eq_mul] <;> ring
    rw [heq]
    exact convex_liquidSlopeTriangle hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hderiv2 : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv^[2] g t < 0 := by
    intro t ht
    have hmem : x + t • v ∈ liquidSlopeTriangle := hseg t (interior_subset ht)
    change deriv (deriv g) t < 0
    rw [(hasDerivAt_deriv_lozengeSurfaceTension_line hmem).deriv]
    have hQ := lozengeHessianQuadForm_pos hmem hv
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hsc : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) g :=
    strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) hcont hderiv2
  have hlt := hsc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one
    ha hb hab
  have hg0 : g 0 = lozengeSurfaceTension x := by simp [g]
  have hg1 : g 1 = lozengeSurfaceTension y := by simp [g, v]
  have hgb : g (a • (0 : ℝ) + b • (1 : ℝ)) = lozengeSurfaceTension (a • x + b • y) := by
    dsimp only [g]
    congr 1
    have ha_eq : a = 1 - b := by linarith
    ext <;> simp [v, smul_eq_mul, ha_eq] <;> ring
  rw [hg0, hg1, hgb] at hlt
  exact hlt

/-- Strict convexity of `-lozengeSurfaceTension` on `liquidSlopeTriangle`. -/
theorem strictConvexOn_neg_lozengeSurfaceTension :
    StrictConvexOn ℝ liquidSlopeTriangle (-lozengeSurfaceTension) :=
  strictConcaveOn_lozengeSurfaceTension.neg

private lemma barycenter_mem_liquidSlopeTriangle :
    ((2 / 3 : ℝ), (-1 / 3 : ℝ)) ∈ liquidSlopeTriangle := by
  rw [mem_liquidSlopeTriangle]
  norm_num

/-- Concavity of `lozengeSurfaceTension` on the closed slope triangle `closedSlopeTriangle`,
obtained by interior approximation from `strictConcaveOn_lozengeSurfaceTension` and global
continuity. -/
theorem concaveOn_lozengeSurfaceTension_closedSlopeTriangle :
    ConcaveOn ℝ closedSlopeTriangle lozengeSurfaceTension := by
  refine ⟨convex_closedSlopeTriangle, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let q₀ : ℝ × ℝ := (2 / 3, -1 / 3)
  have hq₀ : q₀ ∈ liquidSlopeTriangle := barycenter_mem_liquidSlopeTriangle
  let xε : ℝ → ℝ × ℝ := fun ε ↦ (1 - ε) • x + ε • q₀
  let yε : ℝ → ℝ × ℝ := fun ε ↦ (1 - ε) • y + ε • q₀
  let zε : ℝ → ℝ × ℝ := fun ε ↦ a • xε ε + b • yε ε
  have hlim0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim0
  have hx_tend : Tendsto xε (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa [xε] using (hlim1.smul_const x).add (hlim0.smul_const q₀)
  have hy_tend : Tendsto yε (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    simpa [yε] using (hlim1.smul_const y).add (hlim0.smul_const q₀)
  have hz_tend : Tendsto zε (𝓝[>] (0 : ℝ)) (𝓝 (a • x + b • y)) :=
    (tendsto_const_nhds.smul hx_tend).add (tendsto_const_nhds.smul hy_tend)
  have hlhs : Tendsto (fun ε ↦ a • lozengeSurfaceTension (xε ε) + b • lozengeSurfaceTension (yε ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (a • lozengeSurfaceTension x + b • lozengeSurfaceTension y)) :=
    (tendsto_const_nhds.smul
      (continuous_lozengeSurfaceTension.continuousAt.tendsto.comp hx_tend)).add
      (tendsto_const_nhds.smul
        (continuous_lozengeSurfaceTension.continuousAt.tendsto.comp hy_tend))
  have hrhs : Tendsto (fun ε ↦ lozengeSurfaceTension (zε ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (lozengeSurfaceTension (a • x + b • y))) :=
    continuous_lozengeSurfaceTension.continuousAt.tendsto.comp hz_tend
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  have hmem_Ioo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hmem_Ioo] with ε hε
  have hxε : xε ε ∈ liquidSlopeTriangle :=
    convex_comb_mem_liquidSlopeTriangle hx hq₀ (by linarith [hε.2]) hε.1 (by ring)
  have hyε : yε ε ∈ liquidSlopeTriangle :=
    convex_comb_mem_liquidSlopeTriangle hy hq₀ (by linarith [hε.2]) hε.1 (by ring)
  exact strictConcaveOn_lozengeSurfaceTension.concaveOn.2 hxε hyε ha hb hab

/-! ### 4. Positivity, Nonnegativity, Unique Global Maximum, and Midpoint Dichotomy -/

/-- Global nonnegativity of `lozengeSurfaceTension` on `ℝ × ℝ`. -/
theorem lozengeSurfaceTension_nonneg (p : ℝ × ℝ) : 0 ≤ lozengeSurfaceTension p := by
  by_cases hp : p ∈ liquidSlopeTriangle
  · rcases hp with ⟨hs0, hs1, ht1, ht0, hst⟩
    let pL : ℝ × ℝ := (-p.2, p.2)
    let pR : ℝ × ℝ := (1, p.2)
    have hpL_cl : pL ∈ closedSlopeTriangle := by
      rw [mem_closedSlopeTriangle]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hpL_nliq : pL ∉ liquidSlopeTriangle := by
      rw [mem_liquidSlopeTriangle]; intro h; linarith [h.2.2.2.2]
    have hpR_cl : pR ∈ closedSlopeTriangle := by
      rw [mem_closedSlopeTriangle]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hpR_nliq : pR ∉ liquidSlopeTriangle := by
      rw [mem_liquidSlopeTriangle]; intro h; linarith [h.2.1]
    have hL_pos : 0 < 1 + p.2 := by linarith
    let a : ℝ := (1 - p.1) / (1 + p.2)
    let b : ℝ := (p.1 + p.2) / (1 + p.2)
    have ha : 0 ≤ a := div_nonneg (by linarith) hL_pos.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hL_pos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hL_pos.ne']
      ring
    have hcomb : a • pL + b • pR = p := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, pL, pR, a, b]
        field_simp [hL_pos.ne']
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, pL, pR, a, b]
        field_simp [hL_pos.ne']
        ring
    have hineq := concaveOn_lozengeSurfaceTension_closedSlopeTriangle.2 hpL_cl hpR_cl ha hb hab
    rw [hcomb, lozengeSurfaceTension_eq_zero_of_boundary ⟨hpL_cl, hpL_nliq⟩,
      lozengeSurfaceTension_eq_zero_of_boundary ⟨hpR_cl, hpR_nliq⟩] at hineq
    simpa using hineq
  · rw [lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle hp]

/-- Strict positivity of `lozengeSurfaceTension` throughout `liquidSlopeTriangle`. -/
theorem lozengeSurfaceTension_pos_of_mem_liquidSlopeTriangle {p : ℝ × ℝ}
    (hp : p ∈ liquidSlopeTriangle) : 0 < lozengeSurfaceTension p := by
  rcases hp with ⟨hs0, hs1, ht1, ht0, hst⟩
  let δ : ℝ := min (p.1 + p.2) (1 - p.1) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hm : 0 < min (p.1 + p.2) (1 - p.1) := lt_min hst (by linarith)
    linarith
  have hδ1 : δ < p.1 + p.2 := by
    have hm : min (p.1 + p.2) (1 - p.1) ≤ p.1 + p.2 := min_le_left _ _
    dsimp only [δ]; linarith
  have hδ2 : δ < 1 - p.1 := by
    have hm : min (p.1 + p.2) (1 - p.1) ≤ 1 - p.1 := min_le_right _ _
    dsimp only [δ]; linarith
  let p₁ : ℝ × ℝ := (p.1 - δ, p.2)
  let p₂ : ℝ × ℝ := (p.1 + δ, p.2)
  have hp₁ : p₁ ∈ liquidSlopeTriangle := by
    rw [mem_liquidSlopeTriangle]
    exact ⟨by linarith, by linarith, ht1, ht0, by linarith⟩
  have hp₂ : p₂ ∈ liquidSlopeTriangle := by
    rw [mem_liquidSlopeTriangle]
    exact ⟨by linarith, by linarith, ht1, ht0, by linarith⟩
  have hne : p₁ ≠ p₂ := by
    intro h
    have h1 := congrArg Prod.fst h
    dsimp only [p₁, p₂] at h1
    linarith
  have hmid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = p := by
    ext <;> simp [p₁, p₂, smul_eq_mul] <;> ring
  have hlt := strictConcaveOn_lozengeSurfaceTension.2 hp₁ hp₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [hmid] at hlt
  have hnn1 := lozengeSurfaceTension_nonneg p₁
  have hnn2 := lozengeSurfaceTension_nonneg p₂
  simp only [smul_eq_mul] at hlt
  linarith

private lemma lozengeSurfaceTension_lt_barycenter_of_ne {p : ℝ × ℝ}
    (hne : p ≠ (2 / 3, -1 / 3)) :
    lozengeSurfaceTension p < lozengeSurfaceTension (2 / 3, -1 / 3) := by
  let q₀ : ℝ × ℝ := (2 / 3, -1 / 3)
  have hq₀ : q₀ ∈ liquidSlopeTriangle := barycenter_mem_liquidSlopeTriangle
  by_cases hp : p ∈ liquidSlopeTriangle
  · let v : ℝ × ℝ := p - q₀
    have hv : v ≠ 0 := sub_ne_zero.mpr hne
    let g : ℝ → ℝ := fun t ↦ lozengeSurfaceTension (q₀ + t • v)
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, q₀ + t • v ∈ liquidSlopeTriangle := by
      intro t ht
      have heq : q₀ + t • v = (1 - t) • q₀ + t • p := by
        ext <;> simp [v, smul_eq_mul] <;> ring
      rw [heq]
      exact convex_liquidSlopeTriangle hq₀ hp (by linarith [ht.2]) ht.1 (by ring)
    have hcont_g : ContinuousOn g (Icc (0 : ℝ) 1) :=
      (continuous_lozengeSurfaceTension.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hcont_dg : ContinuousOn (deriv g) (Icc (0 : ℝ) 1) := fun t ht ↦
      (hasDerivAt_deriv_lozengeSurfaceTension_line (hseg t ht)).continuousAt.continuousWithinAt
    have hanti_dg : StrictAntiOn (deriv g) (Icc (0 : ℝ) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont_dg fun t ht ↦ ?_
      have hmem := hseg t (interior_subset ht)
      rw [(hasDerivAt_deriv_lozengeSurfaceTension_line hmem).deriv]
      have hQ := lozengeHessianQuadForm_pos hmem hv
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hdg0 : deriv g 0 = 0 := by
      have h0 : q₀ + (0 : ℝ) • v ∈ liquidSlopeTriangle := by simpa using hq₀
      rw [(hasDerivAt_lozengeSurfaceTension_line h0).deriv]
      have h1 : Real.pi * (1 - (q₀ + (0 : ℝ) • v).1) = Real.pi / 3 := by
        simp [q₀]; ring
      have h2 : -Real.pi * (q₀ + (0 : ℝ) • v).2 = Real.pi / 3 := by
        simp [q₀]; ring
      have h3 : Real.pi * ((q₀ + (0 : ℝ) • v).1 + (q₀ + (0 : ℝ) • v).2) = Real.pi / 3 := by
        simp [q₀]; ring
      have hsin_pos : 0 < Real.sin (Real.pi / 3) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      rw [h1, h2, h3, div_self hsin_pos.ne', Real.log_one]
      ring
    have hanti_g : StrictAntiOn g (Icc (0 : ℝ) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont_g fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hlt : deriv g t < deriv g 0 :=
        hanti_dg (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1
      linarith
    have hlt := hanti_g (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
    have hg0 : g 0 = lozengeSurfaceTension q₀ := by simp [g]
    have hg1 : g 1 = lozengeSurfaceTension p := by simp [g, v]
    rw [hg0, hg1] at hlt
    exact hlt
  · rw [lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle hp]
    exact lozengeSurfaceTension_pos_of_mem_liquidSlopeTriangle hq₀

/-- Global maximum bound: `lozengeSurfaceTension` attains its maximum at the barycenter
`(2 / 3, -1 / 3)`. -/
theorem lozengeSurfaceTension_le_barycenter (p : ℝ × ℝ) :
    lozengeSurfaceTension p ≤ lozengeSurfaceTension (2 / 3, -1 / 3) := by
  by_cases h : p = (2 / 3, -1 / 3)
  · rw [h]
  · exact (lozengeSurfaceTension_lt_barycenter_of_ne h).le

/-- Uniqueness of the global maximizer:
`lozengeSurfaceTension p = lozengeSurfaceTension (2 / 3, -1 / 3)` iff `p = (2 / 3, -1 / 3)`. -/
theorem lozengeSurfaceTension_eq_barycenter_iff {p : ℝ × ℝ} :
    lozengeSurfaceTension p = lozengeSurfaceTension (2 / 3, -1 / 3) ↔ p = (2 / 3, -1 / 3) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  exact (lozengeSurfaceTension_lt_barycenter_of_ne hne).ne h

/-- Strict concavity across `closedSlopeTriangle` whenever a strict convex combination of two
distinct points lands in `liquidSlopeTriangle`. -/
theorem lozengeSurfaceTension_strict_concave_of_comb_mem_liquidSlopeTriangle {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ closedSlopeTriangle) (hp₂ : p₂ ∈ closedSlopeTriangle) (hne : p₁ ≠ p₂)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hmid : a • p₁ + b • p₂ ∈ liquidSlopeTriangle) :
    a * lozengeSurfaceTension p₁ + b * lozengeSurfaceTension p₂ <
      lozengeSurfaceTension (a • p₁ + b • p₂) := by
  let m : ℝ × ℝ := a • p₁ + b • p₂
  let q₁ : ℝ × ℝ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • m
  let q₂ : ℝ × ℝ := (1 / 2 : ℝ) • p₂ + (1 / 2 : ℝ) • m
  have hq₁ : q₁ ∈ liquidSlopeTriangle :=
    convex_comb_mem_liquidSlopeTriangle hp₁ hmid (by norm_num) (by norm_num) (by norm_num)
  have hq₂ : q₂ ∈ liquidSlopeTriangle :=
    convex_comb_mem_liquidSlopeTriangle hp₂ hmid (by norm_num) (by norm_num) (by norm_num)
  have hqne : q₁ ≠ q₂ := by
    intro h
    apply hne
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [q₁, q₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h1 h2
    ext <;> linarith
  have hcomb : a • q₁ + b • q₂ = m := by
    have ha_eq : a = 1 - b := by linarith
    ext <;> simp only [q₁, q₂, m, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, ha_eq] <;> ring
  have hc1 := concaveOn_lozengeSurfaceTension_closedSlopeTriangle.2 hp₁
    (liquidSlopeTriangle_subset_closedSlopeTriangle hmid)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hc2 := concaveOn_lozengeSurfaceTension_closedSlopeTriangle.2 hp₂
    (liquidSlopeTriangle_subset_closedSlopeTriangle hmid)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsc := strictConcaveOn_lozengeSurfaceTension.2 hq₁ hq₂ hqne ha hb hab
  rw [hcomb] at hsc
  simp only [smul_eq_mul] at hc1 hc2 hsc
  change (1 / 2 : ℝ) * lozengeSurfaceTension p₁ + (1 / 2 : ℝ) * lozengeSurfaceTension m ≤
    lozengeSurfaceTension q₁ at hc1
  change (1 / 2 : ℝ) * lozengeSurfaceTension p₂ + (1 / 2 : ℝ) * lozengeSurfaceTension m ≤
    lozengeSurfaceTension q₂ at hc2
  have h1 := mul_le_mul_of_nonneg_left hc1 ha.le
  have h2 := mul_le_mul_of_nonneg_left hc2 hb.le
  have hsum_le : (1 / 2 : ℝ) * (a * lozengeSurfaceTension p₁ + b * lozengeSurfaceTension p₂) +
      (1 / 2 : ℝ) * lozengeSurfaceTension m ≤
      a * lozengeSurfaceTension q₁ + b * lozengeSurfaceTension q₂ := by
    have hEq : (1 / 2 : ℝ) * (a * lozengeSurfaceTension p₁ + b * lozengeSurfaceTension p₂) +
        (1 / 2 : ℝ) * lozengeSurfaceTension m =
        a * ((1 / 2 : ℝ) * lozengeSurfaceTension p₁ + (1 / 2 : ℝ) * lozengeSurfaceTension m) +
        b * ((1 / 2 : ℝ) * lozengeSurfaceTension p₂ + (1 / 2 : ℝ) * lozengeSurfaceTension m) := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; ring
    linarith
  change a * lozengeSurfaceTension p₁ + b * lozengeSurfaceTension p₂ < lozengeSurfaceTension m
  linarith

/-- Midpoint equality dichotomy on `closedSlopeTriangle`: if two distinct points
`p₁, p₂ ∈ closedSlopeTriangle` satisfy midpoint equality for `lozengeSurfaceTension`, then their
midpoint lies outside `liquidSlopeTriangle` and `lozengeSurfaceTension` vanishes at `p₁`, `p₂`,
and their midpoint. -/
theorem lozengeSurfaceTension_midpoint_strict_or_same_edge {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ closedSlopeTriangle) (hp₂ : p₂ ∈ closedSlopeTriangle)
    (heq : lozengeSurfaceTension ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) =
      (1 / 2 : ℝ) * lozengeSurfaceTension p₁ + (1 / 2 : ℝ) * lozengeSurfaceTension p₂)
    (hne : p₁ ≠ p₂) :
    ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ∉ liquidSlopeTriangle ∧
      lozengeSurfaceTension p₁ = 0 ∧
      lozengeSurfaceTension p₂ = 0 ∧
      lozengeSurfaceTension ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) = 0 := by
  have hnot : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ∉ liquidSlopeTriangle := by
    intro hmem
    have hlt := lozengeSurfaceTension_strict_concave_of_comb_mem_liquidSlopeTriangle
      hp₁ hp₂ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) hmem
    linarith
  have hmid0 : lozengeSurfaceTension ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) = 0 :=
    lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle hnot
  have hnn1 := lozengeSurfaceTension_nonneg p₁
  have hnn2 := lozengeSurfaceTension_nonneg p₂
  exact ⟨hnot, by linarith, by linarith, hmid0⟩

/-! ### 5. Non-Degenerate Positive and Boundary Witnesses -/

/-- Positive non-degenerate witness: distinct interior slopes `(1 / 2, -1 / 4)` and
`(3 / 4, -1 / 4)` in `liquidSlopeTriangle` satisfy strict midpoint concavity and strictly
sub-maximal surface tension compared to the barycenter `(2 / 3, -1 / 3)`. -/
private theorem lozengeSurfaceTension_interior_strict_midpoint_witness :
    ((1 / 2 : ℝ), (-1 / 4 : ℝ)) ∈ liquidSlopeTriangle ∧
      ((3 / 4 : ℝ), (-1 / 4 : ℝ)) ∈ liquidSlopeTriangle ∧
      (1 / 2 : ℝ) * lozengeSurfaceTension (1 / 2, -1 / 4) +
        (1 / 2 : ℝ) * lozengeSurfaceTension (3 / 4, -1 / 4) <
        lozengeSurfaceTension ((1 / 2 : ℝ) • ((1 / 2 : ℝ), (-1 / 4 : ℝ)) +
          (1 / 2 : ℝ) • ((3 / 4 : ℝ), (-1 / 4 : ℝ))) ∧
      lozengeSurfaceTension (1 / 2, -1 / 4) < lozengeSurfaceTension (2 / 3, -1 / 3) := by
  have hp₁ : ((1 / 2 : ℝ), (-1 / 4 : ℝ)) ∈ liquidSlopeTriangle := by
    rw [mem_liquidSlopeTriangle]; norm_num
  have hp₂ : ((3 / 4 : ℝ), (-1 / 4 : ℝ)) ∈ liquidSlopeTriangle := by
    rw [mem_liquidSlopeTriangle]; norm_num
  have hne : ((1 / 2 : ℝ), (-1 / 4 : ℝ)) ≠ ((3 / 4 : ℝ), (-1 / 4 : ℝ)) := by
    intro h; have := congrArg Prod.fst h; norm_num at this
  have hsc := strictConcaveOn_lozengeSurfaceTension.2 hp₁ hp₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hlt_bary : lozengeSurfaceTension (1 / 2, -1 / 4) < lozengeSurfaceTension (2 / 3,
    -1 / 3) := by
    refine lozengeSurfaceTension_lt_barycenter_of_ne ?_
    intro h; have := congrArg Prod.fst h; norm_num at this
  exact ⟨hp₁, hp₂, by simpa [smul_eq_mul] using hsc, hlt_bary⟩

/-- Negative/sharpness boundary witness: distinct points `(1 / 4, 0)` and `(3 / 4, 0)` on the top
boundary edge of `closedSlopeTriangle` achieve exact midpoint equality (`0 = 0`), showing that
strict concavity fails on `closedSlopeTriangle`. -/
private theorem lozengeSurfaceTension_boundary_edge_equality_witness :
    ((1 / 4 : ℝ), (0 : ℝ)) ∈ closedSlopeTriangle ∧
      ((3 / 4 : ℝ), (0 : ℝ)) ∈ closedSlopeTriangle ∧
      ((1 / 4 : ℝ), (0 : ℝ)) ≠ ((3 / 4 : ℝ), (0 : ℝ)) ∧
      lozengeSurfaceTension ((1 / 2 : ℝ) • ((1 / 4 : ℝ), (0 : ℝ)) +
          (1 / 2 : ℝ) • ((3 / 4 : ℝ), (0 : ℝ))) =
        (1 / 2 : ℝ) * lozengeSurfaceTension (1 / 4, 0) +
          (1 / 2 : ℝ) * lozengeSurfaceTension (3 / 4, 0) := by
  have hp₁ : ((1 / 4 : ℝ), (0 : ℝ)) ∈ closedSlopeTriangle := by
    rw [mem_closedSlopeTriangle]; norm_num
  have hp₂ : ((3 / 4 : ℝ), (0 : ℝ)) ∈ closedSlopeTriangle := by
    rw [mem_closedSlopeTriangle]; norm_num
  have hne : ((1 / 4 : ℝ), (0 : ℝ)) ≠ ((3 / 4 : ℝ), (0 : ℝ)) := by
    intro h; have := congrArg Prod.fst h; norm_num at this
  have h1 : lozengeSurfaceTension (1 / 4, 0) = 0 :=
    lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle
      (by rw [mem_liquidSlopeTriangle]; norm_num)
  have h2 : lozengeSurfaceTension (3 / 4, 0) = 0 :=
    lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle
      (by rw [mem_liquidSlopeTriangle]; norm_num)
  have hm : lozengeSurfaceTension ((1 / 2 : ℝ) • ((1 / 4 : ℝ), (0 : ℝ)) +
      (1 / 2 : ℝ) • ((3 / 4 : ℝ), (0 : ℝ))) = 0 :=
    lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle (by
      rw [mem_liquidSlopeTriangle]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      norm_num)
  exact ⟨hp₁, hp₂, hne, by rw [hm, h1, h2]; ring⟩

end PaperLib.Combinatorics.LozengeTiling
