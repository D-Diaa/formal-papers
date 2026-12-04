/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Quadratic Growth and Gradient Error Bounds Under the Polyak–Łojasiewicz Condition

On a complete real inner product space `E`, every everywhere Fréchet-differentiable objective
`f : E → ℝ` with gradient field `g : E → E` satisfying `TauCeti.IsPolyakLojasiewicz μ fStar f g`
attains its target value `fStar` on a nonempty closed critical-point set
`{z : E | f z = fStar} = {z : E | g z = 0}`, has global infimum `sInf (Set.range f) = fStar`, and
satisfies both the global quadratic growth inequality and the global linear gradient error bound
without convexity or Lipschitz continuity of `g`. The proof applies Ekeland's variational
principle to the square-root suboptimality potential `x ↦ √(f x - fStar)`, following Karimi,
Nutini, and Schmidt (2016), *Linear Convergence of Gradient and Proximal-Gradient Methods Under
the Polyak–Łojasiewicz Condition*, Lecture Notes in Computer Science, vol. 9851, pp. 795–811.

## Main declarations

* `Optimization.apply_eq_iff_grad_eq_zero_of_isPolyakLojasiewicz`,
  `Optimization.setOf_apply_eq_eq_setOf_grad_eq_zero_of_isPolyakLojasiewicz`,
  `Optimization.isClosed_argmin_of_isPolyakLojasiewicz`: coincidence of the `fStar`-sublevel
  minimizer set with the critical-point locus `{z : E | g z = 0}` and closedness on real inner
  product spaces.
* `Optimization.nonempty_argmin_of_isPolyakLojasiewicz`,
  `Optimization.sInf_range_eq_of_isPolyakLojasiewicz`: global minimizer existence and infimum
  attainment on Hilbert spaces via Ekeland's variational principle.
* `Optimization.sqrt_mul_infDist_le_sqrt_sub_of_isPolyakLojasiewicz`,
  `Optimization.quadratic_growth_of_isPolyakLojasiewicz`: global square-root and quadratic growth
  bounds `μ / 2 * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ f x - fStar`.
* `Optimization.error_bound_sq_of_isPolyakLojasiewicz`,
  `Optimization.error_bound_of_isPolyakLojasiewicz`: global squared and linear gradient error
  bounds `μ * Metric.infDist x {z : E | f z = fStar} ≤ ‖g x‖`.
* `Optimization.quadratic_growth_of_isPolyakLojasiewicz_unique`,
  `Optimization.norm_sub_sq_le_of_isPolyakLojasiewicz_unique`,
  `Optimization.norm_sub_le_of_isPolyakLojasiewicz_unique`: specializations when the minimizer set
  is a singleton `{xStar}`.
* `Optimization.setOf_plNonconvexWitness_eq_zero`,
  `Optimization.plNonconvexWitness_quadratic_growth`,
  `Optimization.plNonconvexWitness_error_bound`,
  `Optimization.eq_empty_argmin_exp_neg`,
  `Optimization.not_quadratic_growth_pow_four`,
  `Optimization.not_error_bound_pow_four`: nonconvex witness instantiation on
  `TauCeti.plNonconvexWitness` and sharpness counterexamples (`t ↦ exp (-t)` and `t ↦ t ^ 4`).
-/

public section

open Filter Set TauCeti Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Stationarity equivalence and closedness on real inner product spaces -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ fStar : ℝ} {f : E → ℝ} {g : E → E}

/-- Under `IsPolyakLojasiewicz μ fStar f g` and Fréchet differentiability of `f` with gradient
field `g`, a point `x` achieves the target value `fStar` if and only if `g x = 0`. -/
theorem apply_eq_iff_grad_eq_zero_of_isPolyakLojasiewicz
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (x : E) :
    f x = fStar ↔ g x = 0 := by
  refine ⟨fun hx ↦ ?_, hpl.apply_eq_of_eq_zero⟩
  have hloc : IsLocalMin f x :=
    Filter.Eventually.of_forall fun y ↦ hx.symm ▸ hpl.le_apply y
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero hloc (hd x)
  exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)

/-- Under `IsPolyakLojasiewicz μ fStar f g` and Fréchet differentiability of `f` with gradient
field `g`, the `fStar`-minimizer set coincides with the critical-point set `{z : E | g z = 0}`. -/
theorem setOf_apply_eq_eq_setOf_grad_eq_zero_of_isPolyakLojasiewicz
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    {z : E | f z = fStar} = {z : E | g z = 0} :=
  Set.ext (apply_eq_iff_grad_eq_zero_of_isPolyakLojasiewicz hpl hd)

/-- For an everywhere Fréchet-differentiable objective `f : E → ℝ`, the level set
`{z : E | f z = fStar}` is closed. -/
theorem isClosed_argmin_of_isPolyakLojasiewicz
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (fStar : ℝ) :
    IsClosed {z : E | f z = fStar} := by
  have hcont : Continuous f := Differentiable.continuous fun z ↦ (hd z).differentiableAt
  exact isClosed_eq hcont continuous_const

end InnerProduct

/-! ### Ekeland variational principle, quadratic growth, and gradient error bounds -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ fStar : ℝ} {f : E → ℝ} {g : E → E}

private lemma exists_apply_eq_and_mul_dist_le_sqrt
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < Real.sqrt (μ / 2)) (x : E) :
    ∃ y : E, f y = fStar ∧ ε * dist x y ≤ Real.sqrt (f x - fStar) := by
  let φ : E → ℝ := fun z ↦ Real.sqrt (f z - fStar)
  have hf_cont : Continuous f := Differentiable.continuous fun z ↦ (hd z).differentiableAt
  have hφ_lsc : LowerSemicontinuous φ :=
    (Real.continuous_sqrt.comp (hf_cont.sub continuous_const)).lowerSemicontinuous
  have hφ_bdd : BddBelow (range φ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact Real.sqrt_nonneg _⟩
  obtain ⟨y, hle, hlt⟩ := hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hε₀ x
  have hfy : f y = fStar := by
    by_contra hne
    have hpos : 0 < f y - fStar :=
      sub_pos.mpr (lt_of_le_of_ne (hpl.le_apply y) (Ne.symm hne))
    have hdom : 2 * μ * (f y - fStar) ≤ ‖g y‖ ^ 2 := hpl.two_mul_sub_le_norm_sq y
    have hgnz_sq : 0 < ‖g y‖ ^ 2 :=
      lt_of_lt_of_le (mul_pos (mul_pos two_pos hpl.pos) hpos) hdom
    have hg_pos : 0 < ‖g y‖ := by nlinarith [norm_nonneg (g y)]
    have hg_ne : ‖g y‖ ≠ 0 := hg_pos.ne'
    let u : E := -((‖g y‖)⁻¹ • g y)
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hg_ne]
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    have hf_line : HasDerivAt (fun t : ℝ ↦ f (y + t • u) - fStar) (-‖g y‖) 0 := by
      have hy0 : HasFDerivAt f (innerSL ℝ (g y)) (y + (0 : ℝ) • u) := by simpa using hd y
      have hcomp : HasDerivAt (fun t : ℝ ↦ f (y + t • u)) (innerSL ℝ (g y) u) 0 :=
        hy0.comp_hasDerivAt 0 hline
      have hinn : innerSL ℝ (g y) u = -‖g y‖ := by
        simp only [u, innerSL_apply_apply, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp
      exact (hinn ▸ hcomp).sub_const fStar
    have hφ_deriv :
        HasDerivAt (fun t : ℝ ↦ φ (y + t • u)) (-‖g y‖ / (2 * Real.sqrt (f y - fStar))) 0 := by
      have hsub0 : f (y + (0 : ℝ) • u) - fStar ≠ 0 := by simpa using hpos.ne'
      simpa [φ] using hf_line.sqrt hsub0
    have hdenom_pos : 0 < 2 * Real.sqrt (f y - fStar) :=
      mul_pos two_pos (Real.sqrt_pos.mpr hpos)
    have hsqrt_le : Real.sqrt (μ / 2) * (2 * Real.sqrt (f y - fStar)) ≤ ‖g y‖ := by
      have hsq_eq : (Real.sqrt (μ / 2) * (2 * Real.sqrt (f y - fStar))) ^ 2 =
          2 * μ * (f y - fStar) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (half_pos hpl.pos).le, Real.sq_sqrt hpos.le]
        ring
      have hnonneg : 0 ≤ Real.sqrt (μ / 2) * (2 * Real.sqrt (f y - fStar)) :=
        mul_nonneg (Real.sqrt_nonneg _) hdenom_pos.le
      nlinarith [norm_nonneg (g y)]
    have hderiv_lt : -‖g y‖ / (2 * Real.sqrt (f y - fStar)) < -ε := by
      rw [div_lt_iff₀ hdenom_pos]
      nlinarith
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • (φ (y + (0 + t) • u) - φ (y + (0 : ℝ) • u)) ∈ Iio (-ε) :=
      hφ_deriv.tendsto_slope_zero_right.eventually (Iio_mem_nhds hderiv_lt)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hδ_pos
    have hslope : t⁻¹ * (φ (y + t • u) - φ y) < -ε := by
      simpa [smul_eq_mul] using hδ ht_dist ht_pos
    have hstep_lt : φ (y + t • u) + ε * t < φ y := by
      have hm := mul_lt_mul_of_pos_left hslope ht_pos
      rw [mul_inv_cancel_left₀ ht_pos.ne'] at hm
      linarith
    have hne_yt : y + t • u ≠ y := by
      intro heq
      have htu : t • u = 0 := by simpa using congrArg (fun w ↦ w - y) heq
      have hnorm0 : ‖t • u‖ = 0 := by rw [htu, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one] at hnorm0
      exact ht_pos.ne' hnorm0
    have hdist_yt : dist (y + t • u) y = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm,
        mul_one]
    have hek := hlt (y + t • u) hne_yt
    rw [hdist_yt] at hek
    linarith
  refine ⟨y, hfy, ?_⟩
  have hφy : φ y = 0 := by simp [φ, hfy]
  rw [hφy, zero_add, dist_comm] at hle
  exact hle

/-- On a complete real inner product space, every everywhere Fréchet-differentiable function `f`
satisfying `IsPolyakLojasiewicz μ fStar f g` attains the value `fStar`. -/
theorem nonempty_argmin_of_isPolyakLojasiewicz
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    {z : E | f z = fStar}.Nonempty := by
  have hsqrt_pos : 0 < Real.sqrt (μ / 2) := Real.sqrt_pos.mpr (half_pos hpl.pos)
  obtain ⟨y, hy, _⟩ := exists_apply_eq_and_mul_dist_le_sqrt hpl hd
    (half_pos hsqrt_pos) (half_lt_self hsqrt_pos) 0
  exact ⟨y, hy⟩

/-- On a complete real inner product space, `IsPolyakLojasiewicz μ fStar f g` and Fréchet
differentiability of `f` identify `fStar` with the global infimum `sInf (Set.range f)`. -/
theorem sInf_range_eq_of_isPolyakLojasiewicz
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    sInf (Set.range f) = fStar := by
  obtain ⟨y, hy⟩ := nonempty_argmin_of_isPolyakLojasiewicz hpl hd
  exact IsLeast.csInf_eq ⟨⟨y, hy⟩, by rintro _ ⟨z, rfl⟩; exact hpl.le_apply z⟩

/-- Square-root suboptimality bound `√(μ / 2) * infDist x {z | f z = fStar} ≤ √(f x - fStar)`
for a Fréchet-differentiable Polyak–Łojasiewicz objective on a complete real inner product
space. -/
theorem sqrt_mul_infDist_le_sqrt_sub_of_isPolyakLojasiewicz
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (x : E) :
    Real.sqrt (μ / 2) * Metric.infDist x {z : E | f z = fStar} ≤ Real.sqrt (f x - fStar) := by
  set S : Set E := {z : E | f z = fStar}
  set d : ℝ := Metric.infDist x S
  have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
  rcases eq_or_lt_of_le hd_nonneg with hd_zero | hd_pos
  · rw [← hd_zero, mul_zero]
    exact Real.sqrt_nonneg _
  · by_contra hlt
    push Not at hlt
    let r : ℝ := Real.sqrt (f x - fStar) / d
    have hr_nonneg : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) hd_pos.le
    have hr_lt : r < Real.sqrt (μ / 2) := (div_lt_iff₀ hd_pos).mpr hlt
    have hsqrt_pos : 0 < Real.sqrt (μ / 2) := Real.sqrt_pos.mpr (half_pos hpl.pos)
    have hε₀ : 0 < (r + Real.sqrt (μ / 2)) / 2 := by linarith
    have hε_lt : (r + Real.sqrt (μ / 2)) / 2 < Real.sqrt (μ / 2) := by linarith
    have hr_eps : r < (r + Real.sqrt (μ / 2)) / 2 := by linarith
    obtain ⟨y, hy, hy_dist⟩ := exists_apply_eq_and_mul_dist_le_sqrt hpl hd hε₀ hε_lt x
    have hd_le : d ≤ dist x y := Metric.infDist_le_dist_of_mem hy
    have hmul_le : (r + Real.sqrt (μ / 2)) / 2 * d ≤ Real.sqrt (f x - fStar) :=
      (mul_le_mul_of_nonneg_left hd_le hε₀.le).trans hy_dist
    have hrd : r * d = Real.sqrt (f x - fStar) := div_mul_cancel₀ _ hd_pos.ne'
    nlinarith

/-- **Global quadratic growth from the Polyak–Łojasiewicz condition**: on a complete real inner
product space, every Fréchet-differentiable function satisfying `IsPolyakLojasiewicz μ fStar f g`
obeys `μ / 2 * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ f x - fStar` for all `x : E`. -/
theorem quadratic_growth_of_isPolyakLojasiewicz
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (x : E) :
    μ / 2 * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ f x - fStar := by
  have hsqrt := sqrt_mul_infDist_le_sqrt_sub_of_isPolyakLojasiewicz hpl hd x
  have hnonneg : 0 ≤ Real.sqrt (μ / 2) * Metric.infDist x {z : E | f z = fStar} :=
    mul_nonneg (Real.sqrt_nonneg _) Metric.infDist_nonneg
  have hsq : (Real.sqrt (μ / 2) * Metric.infDist x {z : E | f z = fStar}) ^ 2 ≤
      Real.sqrt (f x - fStar) ^ 2 :=
    pow_le_pow_left₀ hnonneg hsqrt 2
  rwa [mul_pow, Real.sq_sqrt (half_pos hpl.pos).le, Real.sq_sqrt (hpl.sub_nonneg x)] at hsq

/-- **Squared gradient error bound from the Polyak–Łojasiewicz condition**: on a complete real
inner product space, `μ ^ 2 * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ ‖g x‖ ^ 2`. -/
theorem error_bound_sq_of_isPolyakLojasiewicz
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (x : E) :
    μ ^ 2 * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ ‖g x‖ ^ 2 := by
  have hqg := quadratic_growth_of_isPolyakLojasiewicz hpl hd x
  have hdom := hpl.two_mul_sub_le_norm_sq x
  have hμ := hpl.pos
  nlinarith

/-- **Global linear gradient error bound from the Polyak–Łojasiewicz condition**: on a complete
real inner product space, `μ * Metric.infDist x {z : E | f z = fStar} ≤ ‖g x‖` for all `x : E`. -/
theorem error_bound_of_isPolyakLojasiewicz
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (x : E) :
    μ * Metric.infDist x {z : E | f z = fStar} ≤ ‖g x‖ := by
  have hsq := error_bound_sq_of_isPolyakLojasiewicz hpl hd x
  have hnonneg : 0 ≤ μ * Metric.infDist x {z : E | f z = fStar} :=
    mul_nonneg hpl.pos.le Metric.infDist_nonneg
  nlinarith [norm_nonneg (g x)]

/-! ### Specializations to unique global minimizers -/

/-- Quadratic growth `μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - fStar` when `{z : E | f z = fStar}` is the
singleton `{xStar}`. -/
theorem quadratic_growth_of_isPolyakLojasiewicz_unique
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {xStar : E} (huniq : {z : E | f z = fStar} = {xStar}) (x : E) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - fStar := by
  have hqg := quadratic_growth_of_isPolyakLojasiewicz hpl hd x
  rwa [huniq, Metric.infDist_singleton, dist_eq_norm] at hqg

/-- Squared gradient error bound `μ ^ 2 * ‖x - xStar‖ ^ 2 ≤ ‖g x‖ ^ 2` when
`{z : E | f z = fStar}` is the singleton `{xStar}`. -/
theorem norm_sub_sq_le_of_isPolyakLojasiewicz_unique
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {xStar : E} (huniq : {z : E | f z = fStar} = {xStar}) (x : E) :
    μ ^ 2 * ‖x - xStar‖ ^ 2 ≤ ‖g x‖ ^ 2 := by
  have heb := error_bound_sq_of_isPolyakLojasiewicz hpl hd x
  rwa [huniq, Metric.infDist_singleton, dist_eq_norm] at heb

/-- Linear gradient error bound `μ * ‖x - xStar‖ ≤ ‖g x‖` when `{z : E | f z = fStar}` is the
singleton `{xStar}`. -/
theorem norm_sub_le_of_isPolyakLojasiewicz_unique
    (hpl : IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {xStar : E} (huniq : {z : E | f z = fStar} = {xStar}) (x : E) :
    μ * ‖x - xStar‖ ≤ ‖g x‖ := by
  have heb := error_bound_of_isPolyakLojasiewicz hpl hd x
  rwa [huniq, Metric.infDist_singleton, dist_eq_norm] at heb

end Hilbert

/-! ### Nonconvex Polyak–Łojasiewicz witness and sharpness counterexamples -/

section Witnesses

private lemma hasFDerivAt_innerSL_of_hasDerivAt {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) :
    HasFDerivAt f (innerSL ℝ d) t := by
  have hclm : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d = innerSL ℝ d := by
    ext
    simp [mul_comm]
  exact hclm ▸ h.hasFDerivAt

/-- The nonconvex Polyak–Łojasiewicz potential `plNonconvexWitness t = t ^ 2 + 3 * sin t ^ 2` has
unique global minimizer `{0}` at level `0`. -/
theorem setOf_plNonconvexWitness_eq_zero : {z : ℝ | plNonconvexWitness z = 0} = {0} := by
  ext z
  simp only [mem_ofPred_eq, mem_singleton_iff, plNonconvexWitness_def]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
  nlinarith [sq_nonneg z, sq_nonneg (Real.sin z)]

/-- Global quadratic growth `(1 / 64) * |t| ^ 2 ≤ plNonconvexWitness t` for the nonconvex
Polyak–Łojasiewicz scalar potential `TauCeti.plNonconvexWitness`, obtained by instantiating
`quadratic_growth_of_isPolyakLojasiewicz_unique`. -/
theorem plNonconvexWitness_quadratic_growth (t : ℝ) :
    (1 / 64 : ℝ) * |t| ^ 2 ≤ plNonconvexWitness t := by
  have hqg := quadratic_growth_of_isPolyakLojasiewicz_unique
    isPolyakLojasiewicz_plNonconvexWitness
    (fun s ↦ hasFDerivAt_innerSL_of_hasDerivAt (hasDerivAt_plNonconvexWitness s))
    setOf_plNonconvexWitness_eq_zero t
  rw [sub_zero, sub_zero, Real.norm_eq_abs] at hqg
  linarith

/-- Global linear gradient error bound `(1 / 32) * |t| ≤ |2 * t + 3 * sin (2 * t)|` for the
nonconvex Polyak–Łojasiewicz scalar potential `TauCeti.plNonconvexWitness`, obtained by
instantiating `norm_sub_le_of_isPolyakLojasiewicz_unique`. -/
theorem plNonconvexWitness_error_bound (t : ℝ) :
    (1 / 32 : ℝ) * |t| ≤ |2 * t + 3 * Real.sin (2 * t)| := by
  have heb := norm_sub_le_of_isPolyakLojasiewicz_unique
    isPolyakLojasiewicz_plNonconvexWitness
    (fun s ↦ hasFDerivAt_innerSL_of_hasDerivAt (hasDerivAt_plNonconvexWitness s))
    setOf_plNonconvexWitness_eq_zero t
  simpa [Real.norm_eq_abs] using heb

/-- Sharpness of minimizer existence: the smooth strictly positive potential `t ↦ exp (-t)` has
global infimum `0` yet empty `0`-minimizer set `{z : ℝ | exp (-z) = 0} = ∅` when the
Polyak–Łojasiewicz inequality is omitted. -/
theorem eq_empty_argmin_exp_neg :
    (∀ t : ℝ, HasFDerivAt (fun s : ℝ ↦ Real.exp (-s)) (innerSL ℝ (-Real.exp (-t))) t) ∧
      sInf (Set.range fun s : ℝ ↦ Real.exp (-s)) = 0 ∧
      {z : ℝ | Real.exp (-z) = 0} = ∅ := by
  refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    exact hasFDerivAt_innerSL_of_hasDerivAt hd
  · apply le_antisymm
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rw [zero_add]
      refine csInf_lt_of_lt ⟨0, by rintro _ ⟨s, rfl⟩; exact (Real.exp_pos _).le⟩
        ⟨-(Real.log (ε / 2)), rfl⟩ ?_
      have hε2 : 0 < ε / 2 := half_pos hε
      simpa [Real.exp_log hε2] using half_lt_self hε
    · exact le_csInf ⟨Real.exp 0, 0, by simp⟩ (by rintro _ ⟨s, rfl⟩; exact (Real.exp_pos _).le)
  · ext z
    simp

/-- Sharpness of quadratic growth: the smooth convex quartic `t ↦ t ^ 4` attains its unique global
minimum `{0}` at infimum `0`, yet violates `(μ / 2) * infDist t {z | z ^ 4 = 0} ^ 2 ≤ t ^ 4` for
every `μ > 0`. -/
theorem not_quadratic_growth_pow_four :
    (∀ t : ℝ, HasFDerivAt (fun s : ℝ ↦ s ^ 4) (innerSL ℝ (4 * t ^ 3)) t) ∧
      {z : ℝ | z ^ 4 = 0} = {0} ∧
      ∀ μ : ℝ, 0 < μ → ∃ t : ℝ, ¬ (μ / 2 * Metric.infDist t {z : ℝ | z ^ 4 = 0} ^ 2 ≤ t ^ 4) := by
  have hset : {z : ℝ | z ^ 4 = 0} = {0} := by
    ext z
    simp
  refine ⟨fun t ↦ ?_, hset, fun μ hμ ↦ ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by
      simpa using hasDerivAt_pow 4 t
    exact hasFDerivAt_innerSL_of_hasDerivAt hd
  · let t : ℝ := Real.sqrt (μ / 4)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
    have ht_sq : t ^ 2 = μ / 4 := Real.sq_sqrt (by linarith)
    refine ⟨t, ?_⟩
    rw [hset, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    have ht4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [ht4, ht_sq]
    nlinarith

/-- Sharpness of the linear gradient error bound: the smooth convex quartic `t ↦ t ^ 4` attains
its unique global minimum `{0}` at infimum `0`, yet violates
`μ * infDist t {z | z ^ 4 = 0} ≤ ‖4 * t ^ 3‖` for every `μ > 0`. -/
theorem not_error_bound_pow_four :
    (∀ t : ℝ, HasFDerivAt (fun s : ℝ ↦ s ^ 4) (innerSL ℝ (4 * t ^ 3)) t) ∧
      {z : ℝ | z ^ 4 = 0} = {0} ∧
      ∀ μ : ℝ, 0 < μ →
        ∃ t : ℝ, ¬ (μ * Metric.infDist t {z : ℝ | z ^ 4 = 0} ≤ ‖4 * t ^ 3‖) := by
  obtain ⟨hd, hset, _⟩ := not_quadratic_growth_pow_four
  refine ⟨hd, hset, fun μ hμ ↦ ?_⟩
  let t : ℝ := Real.sqrt (μ / 8)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : t ^ 2 = μ / 8 := Real.sq_sqrt (by linarith)
  refine ⟨t, ?_⟩
  rw [hset, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos ht_pos, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 4 * t ^ 3)]
  have ht3 : 4 * t ^ 3 = 4 * t * t ^ 2 := by ring
  rw [ht3, ht_sq]
  nlinarith

end Witnesses

end Optimization
