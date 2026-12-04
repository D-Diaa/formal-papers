/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Quasiconvex
public import TauCeti.Analysis.Convex.Midpoint

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv

/-!
# Midpoint Concavity, Directional Taylor Expansion, and Second-Order Quasiconcavity

Reusable convex and quasiconcave differential calculus on real topological vector spaces and real
normed spaces:

1. **Midpoint and symmetric-difference concavity**: transferring Jensen's semicontinuous midpoint
   theorem (`TauCeti.convexOn_of_midpoint`) to lower semicontinuous and continuous concave
   functions, including full midpoint and symmetric second-difference characterizations on convex
   sets and closed real intervals.
2. **Directional second-order calculus**: first and second derivatives along affine lines in terms
   of `fderiv ℝ f` and `fderiv ℝ (fderiv ℝ f)`, together with the one-dimensional second-derivative
   test at local extrema.
3. **Second-order differential criterion for quasiconcavity**: on an open convex subset `Q` of a
   real normed space, a `C²` function `f : E → ℝ` with nowhere-vanishing Fréchet derivative whose
   second Fréchet derivative is nonpositive on `ker (fderiv ℝ f q)` at every `q ∈ Q` is
   quasiconcave on `Q`, and all strict superlevel sets `{q ∈ Q | α < f q}` are convex.
4. **Directional second-order Lagrange Taylor expansion**: coordinate-free normed-space Lagrange
   remainder for `C²` scalar functions along segments and scaled rays.
5. **Non-vacuity and sharpness witnesses**: a genuinely non-concave quasiconcave `C²` function
   (`x ↦ x ^ 3 + x`), and sharpness counterexamples demonstrating that neither nonvanishing
   derivative (`x ↦ x ^ 4`) nor domain convexity (`id` on `ℝ \ {0}`) may be dropped.

## Main declarations

* Midpoint concavity: `Convex.concaveOn_of_midpoint`,
  `Convex.concaveOn_of_continuousOn_midpoint`,
  `Convex.concaveOn_iff_midpoint_of_continuousOn`,
  `Convex.concaveOn_iff_symm_diff_of_continuousOn`,
  `Convex.concaveOn_Icc_of_continuousOn_symm_diff`
* Line derivatives and local extrema: `Convex.hasDerivAt_line_fderiv`,
  `Convex.hasDerivAt_deriv_line_fderiv`, `Convex.deriv_deriv_line_eq_fderiv_fderiv`,
  `Convex.isLocalMin_second_deriv_nonneg`, `Convex.isLocalMax_second_deriv_nonpos`
* Second-order quasiconcavity:
  `Convex.quasiconcaveOn_of_fderiv_ne_zero_of_second_fderiv_nonpos`,
  `Convex.convex_setOf_lt_of_fderiv_ne_zero_of_second_fderiv_nonpos`
* Second-order Lagrange Taylor: `Convex.exists_taylor_lagrange_second_fderiv`,
  `Convex.exists_taylor_lagrange_second_fderiv_smul`
* Witnesses: `Convex.quasiconcaveOn_cubic_add_id_not_concaveOn`,
  `Convex.not_quasiconcaveOn_pow_four_despite_second_fderiv_nonpos`,
  `Convex.not_convex_setOf_lt_id_punctured_real`
-/

public section

open Filter Set
open scoped Topology

namespace Convex

/-! ### 1. Midpoint and symmetric-difference concavity -/

section MidpointConcavity

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- On a convex subset of a real topological vector space, a lower semicontinuous function
satisfying the midpoint concavity inequality is concave. -/
theorem concaveOn_of_midpoint {s : Set E} {f : E → ℝ} (hs : Convex ℝ s)
    (hf : LowerSemicontinuousOn f s)
    (h : ∀ x ∈ s, ∀ y ∈ s, (f x + f y) / 2 ≤ f (midpoint ℝ x y)) :
    ConcaveOn ℝ s f := by
  refine neg_convexOn_iff.mp (TauCeti.convexOn_of_midpoint hs hf.neg fun x hx y hy ↦ ?_)
  have hxy := h x hx y hy
  simp only [Pi.neg_apply]
  linarith

/-- On a convex subset of a real topological vector space, a continuous function satisfying the
midpoint concavity inequality is concave. -/
theorem concaveOn_of_continuousOn_midpoint {s : Set E} {f : E → ℝ} (hs : Convex ℝ s)
    (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, ∀ y ∈ s, (f x + f y) / 2 ≤ f (midpoint ℝ x y)) :
    ConcaveOn ℝ s f :=
  hs.concaveOn_of_midpoint hf.lowerSemicontinuousOn h

/-- A continuous real-valued function on a convex subset of a real topological vector space is
concave if and only if it satisfies the midpoint concavity inequality. -/
theorem concaveOn_iff_midpoint_of_continuousOn {s : Set E} {f : E → ℝ} (hs : Convex ℝ s)
    (hf : ContinuousOn f s) :
    ConcaveOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, (f x + f y) / 2 ≤ f (midpoint ℝ x y) := by
  refine ⟨fun hconv x hx y hy ↦ ?_, hs.concaveOn_of_continuousOn_midpoint hf⟩
  have hmid := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hpt : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = midpoint ℝ x y := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add, one_div]
  rw [hpt] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- A continuous real-valued function on a convex subset of a real topological vector space is
concave if and only if every symmetric second difference `f (p + η) - 2 * f p + f (p - η)` is
nonpositive whenever `p ± η` lie in the set. -/
theorem concaveOn_iff_symm_diff_of_continuousOn {s : Set E} {f : E → ℝ} (hs : Convex ℝ s)
    (hf : ContinuousOn f s) :
    ConcaveOn ℝ s f ↔
      ∀ p η : E, p + η ∈ s → p - η ∈ s → f (p + η) - 2 * f p + f (p - η) ≤ 0 := by
  rw [hs.concaveOn_iff_midpoint_of_continuousOn hf]
  refine ⟨fun h p η hplus hminus ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have hmid : midpoint ℝ (p + η) (p - η) = p := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have hle := h (p + η) hplus (p - η) hminus
    rw [hmid] at hle
    linarith
  · set p : E := midpoint ℝ x y
    set η : E := (1 / 2 : ℝ) • (x - y)
    have hplus : p + η = x := by
      simp only [p, η, midpoint_eq_smul_add, invOf_eq_inv, one_div]
      module
    have hminus : p - η = y := by
      simp only [p, η, midpoint_eq_smul_add, invOf_eq_inv, one_div]
      module
    have hle := h p η (hplus.symm ▸ hx) (hminus.symm ▸ hy)
    rw [hplus, hminus] at hle
    linarith

/-- On a closed real interval `[a, b]`, a continuous function with nonpositive symmetric second
differences is concave. -/
theorem concaveOn_Icc_of_continuousOn_symm_diff {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (h : ∀ p η : ℝ, p + η ∈ Set.Icc a b → p - η ∈ Set.Icc a b →
      g (p + η) - 2 * g p + g (p - η) ≤ 0) :
    ConcaveOn ℝ (Set.Icc a b) g :=
  ((convex_Icc a b).concaveOn_iff_symm_diff_of_continuousOn hg).2 h

end MidpointConcavity

/-! ### 2. Directional second derivatives and 1D local extrema -/

section LineSecondDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First derivative of a function along an affine line `s ↦ f (x + s • v)` at `t`. -/
theorem hasDerivAt_line_fderiv {f : E → ℝ} {x v : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • v)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v |>.const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t hline

/-- Second derivative of a `C²` scalar function along an affine line `s ↦ f (x + s • v)` at `t`. -/
theorem hasDerivAt_deriv_line_fderiv {f : E → ℝ} {x v : E} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (x + t • v)) :
    HasDerivAt (deriv (fun s : ℝ ↦ f (x + s • v)))
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v v) t := by
  have hline_cont : Continuous (fun s : ℝ ↦ x + s • v) := by fun_prop
  have hev_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f (x + s • v) := by
    have hnear : ∀ᶠ z in 𝓝 (x + t • v), ContDiffAt ℝ 2 f z :=
      hf.eventually (by norm_num)
    exact (hline_cont.continuousAt.eventually hnear).mono fun s hs ↦
      hs.differentiableAt (by norm_num)
  have heq : deriv (fun s : ℝ ↦ f (x + s • v)) =ᶠ[𝓝 t] fun s : ℝ ↦ fderiv ℝ f (x + s • v) v :=
    hev_diff.mono fun s hs ↦ (hasDerivAt_line_fderiv hs).deriv
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) (x + t • v) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v |>.const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • v))
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v) t :=
    hf'.hasFDerivAt.comp_hasDerivAt t hline
  have heval : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v v) t :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp
  exact heval.congr_of_eventuallyEq heq

/-- At `t = 0`, the second derivative of `t ↦ f (x + t • v)` equals
`fderiv ℝ (fderiv ℝ f) x v v`. -/
theorem deriv_deriv_line_eq_fderiv_fderiv {f : E → ℝ} {x v : E}
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hf0 : ContDiffAt ℝ 2 f (x + (0 : ℝ) • v) := by simpa using hf
  simpa using (hasDerivAt_deriv_line_fderiv hf0).deriv

/-- Second-order necessary condition at a local minimum of a 1D `C²` function. -/
theorem isLocalMin_second_deriv_nonneg {g : ℝ → ℝ} {a : ℝ}
    (hg : ContDiffAt ℝ 2 g a) (hmin : IsLocalMin g a) :
    0 ≤ deriv (deriv g) a := by
  by_contra hlt
  push Not at hlt
  have hg1 : deriv g a = 0 := hmin.deriv_eq_zero
  have hg' : ContDiffAt ℝ 1 (deriv g) a := hg.derivWithin (m := 1) (by norm_num)
  have hderiv2 : HasDerivAt (deriv g) (deriv (deriv g) a) a :=
    (hg'.differentiableAt (by norm_num)).hasDerivAt
  have hshift : Tendsto (fun t : ℝ ↦ t - a) (𝓝[>] a) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ t - a) ?_
      (eventually_nhdsWithin_of_forall fun t (ht : a < t) ↦ sub_pos.mpr ht)
    have hcont : ContinuousAt (fun t : ℝ ↦ t - a) a := continuousAt_id.sub continuousAt_const
    have htend : Tendsto (fun t : ℝ ↦ t - a) (𝓝 a) (𝓝 0) := by
      simpa [sub_self] using hcont.tendsto
    exact htend.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ ↦ (t - a)⁻¹ * (deriv g t - deriv g a)) (𝓝[>] a)
      (𝓝 (deriv (deriv g) a)) := by
    convert hderiv2.tendsto_slope_zero_right.comp hshift using 1
    ext t
    simp [smul_eq_mul, add_sub_cancel]
  have hneg_right : ∀ᶠ t in 𝓝[>] a, deriv g t < 0 := by
    filter_upwards [hslope.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with t ht ha_lt
    have hpos : 0 < t - a := sub_pos.mpr ha_lt
    rw [hg1, sub_zero] at ht
    nlinarith [inv_pos.mpr hpos, mul_inv_cancel₀ hpos.ne']
  have hnear_diff : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ g t :=
    (hg.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hcomb : ∀ᶠ t in 𝓝[>] a, g a ≤ g t ∧ DifferentiableAt ℝ g t ∧ deriv g t < 0 := by
    filter_upwards [nhdsWithin_le_nhds hmin, nhdsWithin_le_nhds hnear_diff, hneg_right]
      with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ, hδ_prop⟩ := hcomb
  have hcont : ContinuousOn g (Set.Icc a (a + δ / 2)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt_t
    · exact hg.continuousAt.continuousWithinAt
    · have hdist : dist t a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt_t)]
        linarith [ht.2]
      exact (hδ_prop hdist hlt_t).2.1.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn g (Set.Icc a (a + δ / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a (a + δ / 2)) hcont ?_
    intro t ht
    rw [interior_Icc] at ht
    have hdist : dist t a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    exact (hδ_prop hdist ht.1).2.2
  have hgt : g (a + δ / 2) < g a :=
    hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hle : g a ≤ g (a + δ / 2) := by
    have hdist : dist (a + δ / 2) a < δ := by
      rw [Real.dist_eq, show a + δ / 2 - a = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      linarith
    exact (hδ_prop hdist (show a < a + δ / 2 by linarith)).1
  linarith

/-- Second-order necessary condition at a local maximum of a 1D `C²` function. -/
theorem isLocalMax_second_deriv_nonpos {g : ℝ → ℝ} {a : ℝ}
    (hg : ContDiffAt ℝ 2 g a) (hmax : IsLocalMax g a) :
    deriv (deriv g) a ≤ 0 := by
  have hmin : IsLocalMin (fun t : ℝ ↦ -g t) a := hmax.neg
  have hneg := isLocalMin_second_deriv_nonneg hg.neg hmin
  have hderiv_neg : deriv (fun t : ℝ ↦ -g t) = fun t : ℝ ↦ -(deriv g t) := by
    ext t
    exact deriv.neg
  rw [hderiv_neg] at hneg
  have hderiv2_neg : deriv (fun t : ℝ ↦ -(deriv g t)) a = -deriv (deriv g) a := deriv.neg
  linarith

end LineSecondDeriv

/-! ### 3. Second-order differential criterion for quasiconcavity -/

section SecondOrderQuasiconcave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear endomorphism of `ℝ` sending `1` to a nonzero scalar is invertible. -/
private lemma isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  let c : ℝ := L 1
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun s ↦ c * s
      invFun := fun s ↦ c⁻¹ * s
      left_inv := fun s ↦ by simp [c, hL]
      right_inv := fun s ↦ by simp [c, hL]
      map_add' := fun x y ↦ mul_add c x y
      map_smul' := fun r x ↦ by simp [smul_eq_mul]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e, ?_⟩
  ext
  simp [e, c]

/-- Along a `C²` level curve `f (q₀ + t • v + φ t • w) = m` on an open interval `I`, the
second-order kernel condition and `Df(p(t))(w) > 0` force `φ''(t) ≥ 0` on `I`. -/
private lemma second_deriv_nonneg_of_level_curve
    {Q : Set E} (hQopen : IsOpen Q) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Q)
    (hhess : ∀ q ∈ Q, ∀ ξ : E, fderiv ℝ f q ξ = 0 →
      fderiv ℝ (fderiv ℝ f) q ξ ξ ≤ 0)
    {q₀ v w : E} {m : ℝ} {I : Set ℝ} (hIopen : IsOpen I) {φ : ℝ → ℝ}
    (hQmem : ∀ t ∈ I, q₀ + t • v + φ t • w ∈ Q)
    (hw_pos : ∀ t ∈ I, 0 < fderiv ℝ f (q₀ + t • v + φ t • w) w)
    (hlevel : ∀ t ∈ I, f (q₀ + t • v + φ t • w) = m)
    (hφ_C2 : ∀ t ∈ I, ContDiffAt ℝ 2 φ t) :
    ∀ t ∈ I, 0 ≤ deriv (deriv φ) t := by
  let p : ℝ → E := fun u ↦ q₀ + u • v + φ u • w
  have hp_deriv : ∀ t ∈ I, HasDerivAt p (v + deriv φ t • w) t := by
    intro t ht
    have hφd : HasDerivAt φ (deriv φ t) t :=
      ((hφ_C2 t ht).differentiableAt (by norm_num)).hasDerivAt
    have h1 : HasDerivAt (fun u : ℝ ↦ q₀ + u • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add q₀
    exact h1.add (hφd.smul_const w)
  have hfirst_zero : ∀ t ∈ I, fderiv ℝ f (p t) (v + deriv φ t • w) = 0 := by
    intro t ht
    have hfd : HasFDerivAt f (fderiv ℝ f (p t)) (p t) :=
      ((hf.contDiffAt (hQopen.mem_nhds (hQmem t ht))).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasDerivAt (fun u : ℝ ↦ f (p u)) (fderiv ℝ f (p t) (v + deriv φ t • w)) t :=
      hfd.comp_hasDerivAt t (hp_deriv t ht)
    have hconst : HasDerivAt (fun u : ℝ ↦ f (p u)) 0 t := by
      refine (hasDerivAt_const t m).congr_of_eventuallyEq ?_
      filter_upwards [hIopen.mem_nhds ht] with u hu
      exact hlevel u hu
    exact hcomp.unique hconst
  intro t ht
  have hf_C2_t : ContDiffAt ℝ 2 f (p t) := hf.contDiffAt (hQopen.mem_nhds (hQmem t ht))
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) (p t) :=
    (hf_C2_t.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : HasDerivAt (fun u : ℝ ↦ fderiv ℝ f (p u))
      (fderiv ℝ (fderiv ℝ f) (p t) (v + deriv φ t • w)) t :=
    hf'_diff.hasFDerivAt.comp_hasDerivAt t (hp_deriv t ht)
  have hφ'_diff : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
    (((hφ_C2 t ht).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hB : HasDerivAt (fun u : ℝ ↦ v + deriv φ u • w) (deriv (deriv φ) t • w) t := by
    simpa using (hφ'_diff.smul_const w).const_add v
  have hprod : HasDerivAt (fun u : ℝ ↦ fderiv ℝ f (p u) (v + deriv φ u • w))
      (fderiv ℝ (fderiv ℝ f) (p t) (v + deriv φ t • w) (v + deriv φ t • w) +
        fderiv ℝ f (p t) (deriv (deriv φ) t • w)) t :=
    hA.clm_apply hB
  have hzero : HasDerivAt (fun u : ℝ ↦ fderiv ℝ f (p u) (v + deriv φ u • w)) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hIopen.mem_nhds ht] with u hu
    exact hfirst_zero u hu
  have hsum_zero : fderiv ℝ (fderiv ℝ f) (p t) (v + deriv φ t • w) (v + deriv φ t • w) +
      fderiv ℝ f (p t) (deriv (deriv φ) t • w) = 0 :=
    hprod.unique hzero
  rw [map_smul, smul_eq_mul] at hsum_zero
  have hhess_le : fderiv ℝ (fderiv ℝ f) (p t) (v + deriv φ t • w) (v + deriv φ t • w) ≤ 0 :=
    hhess (p t) (hQmem t ht) (v + deriv φ t • w) (hfirst_zero t ht)
  have hw_t : 0 < fderiv ℝ f (p t) w := hw_pos t ht
  nlinarith

/-- Local constancy of the minimum set along a segment inside an open convex set under the
second-order quasiconcavity condition. -/
private lemma eventually_eq_min_along_segment
    {Q : Set E} (hQopen : IsOpen Q) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Q)
    (hne : ∀ q ∈ Q, fderiv ℝ f q ≠ 0)
    (hhess : ∀ q ∈ Q, ∀ ξ : E, fderiv ℝ f q ξ = 0 →
      fderiv ℝ (fderiv ℝ f) q ξ ξ ≤ 0)
    {q₀ v : E} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, q₀ + t • v ∈ Q)
    {m t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ≤ f (q₀ + t • v))
    (hm : f (q₀ + t₀ • v) = m) :
    ∃ δ > 0, Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ {t ∈ Set.Ioo (0 : ℝ) 1 | f (q₀ + t • v) = m} := by
  let γ : ℝ → E := fun t ↦ q₀ + t • v
  have hp₀ : γ t₀ ∈ Q := hseg t₀ ⟨ht₀.1.le, ht₀.2.le⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E, fderiv ℝ f (γ t₀) w₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (γ t₀) hp₀ (ContinuousLinearMap.ext h)
  let w : E := if 0 < fderiv ℝ f (γ t₀) w₀ then w₀ else -w₀
  have hw_pos : 0 < fderiv ℝ f (γ t₀) w := by
    by_cases hpos : 0 < fderiv ℝ f (γ t₀) w₀
    · simp [w, hpos]
    · have hlt : fderiv ℝ f (γ t₀) w₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw₀
      simp only [w, hpos, ↓reduceIte, map_neg]
      linarith
  let P : ℝ × ℝ → E := fun z ↦ γ z.1 + z.2 • w
  let F : ℝ × ℝ → ℝ := fun z ↦ f (P z)
  have hP_t₀ : P (t₀, 0) = γ t₀ := by simp [P]
  have hP_cont : Continuous P := by fun_prop
  have hP_C2 : ContDiff ℝ 2 P :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
  have hf_at : ContDiffAt ℝ 2 f (P (t₀, 0)) := hP_t₀.symm ▸ hf.contDiffAt (hQopen.mem_nhds hp₀)
  have hF_C2 : ContDiffAt ℝ 2 F (t₀, 0) := hf_at.comp (t₀, 0) hP_C2.contDiffAt
  have hF_inr_one : (fderiv ℝ F (t₀, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      fderiv ℝ f (γ t₀) w := by
    have hP_deriv : HasDerivAt (fun s : ℝ ↦ P (t₀, s)) w 0 := by
      simpa [P] using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add (γ t₀)
    have hcomp_s : HasDerivAt (fun s : ℝ ↦ F (t₀, s)) (fderiv ℝ f (γ t₀) w) 0 := by
      have hfd : HasFDerivAt f (fderiv ℝ f (γ t₀)) (P (t₀, 0)) :=
        hP_t₀.symm ▸ ((hf.contDiffAt (hQopen.mem_nhds hp₀)).differentiableAt
          (by norm_num)).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hP_deriv
    have hinr : HasDerivAt (fun s : ℝ ↦ (t₀, s)) (0, (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t₀).prodMk (hasDerivAt_id (0 : ℝ))
    have hcomp_s2 : HasDerivAt (fun s : ℝ ↦ F (t₀, s)) (fderiv ℝ F (t₀, 0) (0, 1)) 0 :=
      (hF_C2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hinr
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      hcomp_s2.unique hcomp_s
  have hinv : (fderiv ℝ F (t₀, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    isInvertible_of_apply_one_ne_zero (hF_inr_one.symm ▸ hw_pos.ne')
  let φ : ℝ → ℝ := hF_C2.implicitFunction (by norm_num) hinv
  have hφ0 : φ t₀ = 0 := hF_C2.implicitFunction_apply_self (by norm_num) hinv
  have hφ_eq : ∀ᶠ t in 𝓝 t₀, F (t, φ t) = m := by
    filter_upwards [hF_C2.eventually_apply_implicitFunction (by norm_num) hinv] with t ht
    have hFm : F (t₀, 0) = m := by
      change f (P (t₀, 0)) = m
      rw [hP_t₀]
      exact hm
    exact ht.trans hFm
  have hφ_C2 : ContDiffAt ℝ 2 φ t₀ := hF_C2.contDiffAt_implicitFunction (by norm_num) hinv
  have hderiv_cont : ContinuousAt (fun z : ℝ × ℝ ↦ fderiv ℝ f (P z) w) (t₀, 0) :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp
      ((hf_at.fderiv_right (m := 1) (by norm_num)).continuousAt.comp hP_cont.continuousAt)
  have hrect_ev : ∀ᶠ z in 𝓝 (t₀, (0 : ℝ)), P z ∈ Q ∧ 0 < fderiv ℝ f (P z) w :=
    (hP_cont.continuousAt.eventually (hQopen.mem_nhds (hP_t₀.symm ▸ hp₀))).and
      (hderiv_cont.eventually (lt_mem_nhds (by simpa [hP_t₀] using hw_pos)))
  rw [Metric.eventually_nhds_iff] at hrect_ev
  obtain ⟨r, hr, hr_prop⟩ := hrect_ev
  let η : ℝ := r / 2
  have hη : 0 < η := half_pos hr
  have hI_ev : ∀ᶠ t in 𝓝 t₀,
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ |t - t₀| < η ∧ F (t, φ t) = m ∧
        ContDiffAt ℝ 2 φ t ∧ |φ t| < η := by
    have h2 : ∀ᶠ t in 𝓝 t₀, |t - t₀| < η :=
      Filter.Eventually.mono (Metric.ball_mem_nhds t₀ hη) fun t ht ↦ by
        simpa [Metric.mem_ball, Real.dist_eq] using ht
    have h5 : ∀ᶠ t in 𝓝 t₀, |φ t| < η :=
      (continuous_abs.continuousAt.comp hφ_C2.continuousAt).eventually
        (gt_mem_nhds (by simpa [hφ0] using hη))
    filter_upwards [isOpen_Ioo.mem_nhds ht₀, h2, hφ_eq, hφ_C2.eventually (by norm_num), h5]
      with t h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rw [Metric.eventually_nhds_iff] at hI_ev
  obtain ⟨δ, hδ, hδ_prop⟩ := hI_ev
  refine ⟨δ, hδ, ?_⟩
  let I : Set ℝ := Set.Ioo (t₀ - δ) (t₀ + δ)
  have hI_mem : ∀ t ∈ I,
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ |t - t₀| < η ∧ F (t, φ t) = m ∧
        ContDiffAt ℝ 2 φ t ∧ |φ t| < η := fun t ht ↦
    hδ_prop (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hrect_mem : ∀ t ∈ I, ∀ s ∈ Set.Icc (-η) η, P (t, s) ∈ Q ∧ 0 < fderiv ℝ f (P (t, s)) w := by
    intro t ht s hs
    have htη : |t - t₀| < η := (hI_mem t ht).2.1
    refine hr_prop ?_
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    have hs_le : |s| ≤ η := abs_le.mpr hs
    have hη_eq : η = r / 2 := rfl
    exact max_lt (by linarith) (by linarith)
  have hφ_nonpos : ∀ t ∈ I, φ t ≤ 0 := by
    intro t ht
    have hφ_abs : |φ t| < η := (hI_mem t ht).2.2.2.2
    have hφ_eq_t : F (t, φ t) = m := (hI_mem t ht).2.2.1
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := (hI_mem t ht).1
    have hmono : StrictMonoOn (fun s : ℝ ↦ F (t, s)) (Set.Icc (-η) η) := by
      have hdiff : ∀ s ∈ Set.Icc (-η) η,
          HasDerivAt (fun u : ℝ ↦ F (t, u)) (fderiv ℝ f (P (t, s)) w) s := fun s hs ↦
        hasDerivAt_line_fderiv
          ((hf.contDiffAt (hQopen.mem_nhds (hrect_mem t ht s hs).1)).differentiableAt (by norm_num))
      refine strictMonoOn_of_deriv_pos (convex_Icc (-η) η)
        (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
      rw [(hdiff s (interior_subset hs)).deriv]
      exact (hrect_mem t ht s (interior_subset hs)).2
    by_contra hpos
    push Not at hpos
    have hlt : F (t, 0) < F (t, φ t) :=
      hmono ⟨by linarith, by linarith⟩ ⟨by linarith [(abs_lt.mp hφ_abs).1],
        (abs_lt.mp hφ_abs).2.le⟩ hpos
    have hge : m ≤ F (t, 0) := by
      simpa [F, P, γ] using hmin t ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
    linarith
  have hφ_deriv2_nonneg : ∀ t ∈ I, 0 ≤ deriv (deriv φ) t :=
    second_deriv_nonneg_of_level_curve hQopen hf hhess isOpen_Ioo
      (fun t ht ↦ (hrect_mem t ht (φ t) (abs_le.mp (hI_mem t ht).2.2.2.2.le)).1)
      (fun t ht ↦ (hrect_mem t ht (φ t) (abs_le.mp (hI_mem t ht).2.2.2.2.le)).2)
      (fun t ht ↦ (hI_mem t ht).2.2.1)
      (fun t ht ↦ (hI_mem t ht).2.2.2.1)
  have hφ_conv : ConvexOn ℝ I φ :=
    convexOn_of_deriv2_nonneg' (convex_Ioo (t₀ - δ) (t₀ + δ))
      (fun t ht ↦ ((hI_mem t ht).2.2.2.1.differentiableAt (by norm_num)).differentiableWithinAt)
      (fun t ht ↦ (((hI_mem t ht).2.2.2.1.derivWithin (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).differentiableWithinAt)
      (fun t ht ↦ by simpa [Function.iterate_succ_apply'] using hφ_deriv2_nonneg t ht)
  intro t ht
  have ht_symm : 2 * t₀ - t ∈ I := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmid : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (2 * t₀ - t) = t₀ := by
    simp only [smul_eq_mul]
    ring
  have hconv_le := hφ_conv.2 ht ht_symm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, hφ0] at hconv_le
  simp only [smul_eq_mul] at hconv_le
  have hφt_zero : φ t = 0 := by linarith [hφ_nonpos t ht, hφ_nonpos (2 * t₀ - t) ht_symm]
  refine ⟨(hI_mem t ht).1, ?_⟩
  have hFeq : F (t, φ t) = m := (hI_mem t ht).2.2.1
  simpa [F, P, γ, hφt_zero] using hFeq

/-- **Second-order differential criterion for quasiconcavity**: on an open convex subset `Q` of a
real normed space, a `C²` scalar function `f` with nowhere-vanishing Fréchet derivative whose
second Fréchet derivative is nonpositive on `ker (fderiv ℝ f q)` at every `q ∈ Q` is quasiconcave
on `Q`. -/
theorem quasiconcaveOn_of_fderiv_ne_zero_of_second_fderiv_nonpos
    {Q : Set E} (hQconv : Convex ℝ Q) (hQopen : IsOpen Q)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Q)
    (hne : ∀ q ∈ Q, fderiv ℝ f q ≠ 0)
    (hhess : ∀ q ∈ Q, ∀ ξ : E, fderiv ℝ f q ξ = 0 →
      fderiv ℝ (fderiv ℝ f) q ξ ξ ≤ 0) :
    QuasiconcaveOn ℝ Q f := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨hQconv, fun q₀ hq₀ q₁ hq₁ a b ha hb hab ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let v : E := q₁ - q₀
  let g : ℝ → ℝ := fun t ↦ f (q₀ + t • v)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, q₀ + t • v ∈ Q := by
    intro t ht
    have hpt : q₀ + t • v = (1 - t) • q₀ + t • q₁ := by
      simp only [v]
      module
    rw [hpt]
    exact hQconv hq₀ hq₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp (by fun_prop) (fun t ht ↦ hseg t ht)
  obtain ⟨t_star, ht_star_mem, ht_star_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hg_cont
  let m : ℝ := g t_star
  have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hgb_eq : g b = f (a • q₀ + b • q₁) := by
    have ha_eq : a = 1 - b := by linarith
    change f (q₀ + b • (q₁ - q₀)) = f (a • q₀ + b • q₁)
    rw [ha_eq]
    congr 1
    module
  have hm_lt_min : m < min (f q₀) (f q₁) := (ht_star_min hb_Icc).trans_lt (hgb_eq.symm ▸ hlt)
  have hm_lt0 : m < g 0 := by
    have h0 : g 0 = f q₀ := by
      change f (q₀ + (0 : ℝ) • v) = f q₀
      simp
    rw [h0]
    exact hm_lt_min.trans_le (min_le_left _ _)
  have hm_lt1 : m < g 1 := by
    have h1 : g 1 = f q₁ := by
      change f (q₀ + (1 : ℝ) • (q₁ - q₀)) = f q₁
      rw [one_smul, add_sub_cancel]
    rw [h1]
    exact hm_lt_min.trans_le (min_le_right _ _)
  have ht_star_Ioo : t_star ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht_star_mem.1 ?_, lt_of_le_of_ne ht_star_mem.2 ?_⟩
    · rintro rfl
      exact hm_lt0.ne rfl
    · rintro rfl
      exact hm_lt1.ne rfl
  let S : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | g t = m}
  let V : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | g t ≠ m}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    obtain ⟨δ, hδ, hsub⟩ := eventually_eq_min_along_segment hQopen hf hne hhess hseg
      ht₀.1 (fun t ht ↦ ht_star_min ht) ht₀.2
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) hsub
  have hV_open : IsOpen V := by
    have hcont_Ioo : ContinuousOn g (Set.Ioo (0 : ℝ) 1) := hg_cont.mono Ioo_subset_Icc_self
    have hne_open : IsOpen ({m}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    exact hcont_Ioo.isOpen_inter_preimage isOpen_Ioo hne_open
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ S := by
    intro t ht
    by_contra htS
    have htV : t ∈ V := ⟨ht, fun hgm ↦ htS ⟨ht, hgm⟩⟩
    have hcover : Set.Ioo (0 : ℝ) 1 ⊆ S ∪ V := fun u hu ↦ by
      by_cases hgu : g u = m
      · exact Or.inl ⟨hu, hgu⟩
      · exact Or.inr ⟨hu, hgu⟩
    have hneS : (Set.Ioo (0 : ℝ) 1 ∩ S).Nonempty := ⟨t_star, ht_star_Ioo, ht_star_Ioo, rfl⟩
    have hneV : (Set.Ioo (0 : ℝ) 1 ∩ V).Nonempty := ⟨t, ht, htV⟩
    obtain ⟨u, _, huS, huV⟩ := isPreconnected_Ioo S V hS_open hV_open hcover hneS hneV
    exact huV.2 huS.2
  -- By continuity at `0`, `g ≡ m` on `(0, 1)` forces `g 0 = m`, contradicting `m < g 0`.
  have h0_closure : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have htend : Tendsto g (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (g 0)) :=
    (hg_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have htend_const : Tendsto g (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 m) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hIoo_sub ht).2.symm)
  have : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_closure
  have hg0_eq : g 0 = m := tendsto_nhds_unique htend htend_const
  linarith

/-- Strict superlevel sets `{q ∈ Q | α < f q}` of a `C²` function satisfying the second-order
quasiconcavity criterion on an open convex set `Q` are convex. -/
theorem convex_setOf_lt_of_fderiv_ne_zero_of_second_fderiv_nonpos
    {Q : Set E} (hQconv : Convex ℝ Q) (hQopen : IsOpen Q)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Q)
    (hne : ∀ q ∈ Q, fderiv ℝ f q ≠ 0)
    (hhess : ∀ q ∈ Q, ∀ ξ : E, fderiv ℝ f q ξ = 0 →
      fderiv ℝ (fderiv ℝ f) q ξ ξ ≤ 0) (α : ℝ) :
    Convex ℝ {q ∈ Q | α < f q} :=
  (hQconv.quasiconcaveOn_of_fderiv_ne_zero_of_second_fderiv_nonpos hQopen hf hne hhess).convex_gt α

end SecondOrderQuasiconcave

/-! ### 4. Directional second-order Lagrange Taylor expansion -/

section LagrangeTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Directional second-order Lagrange Taylor expansion**: for a `C²` scalar function `f` on an
open subset `Q` of a real normed space and `x, q ∈ E` with `segment ℝ x (x + q) ⊆ Q`, there exists
`τ ∈ (0, 1)` such that
`f (x + q) = f x + fderiv ℝ f x q + (1 / 2) * fderiv ℝ (fderiv ℝ f) (x + τ • q) q q`. -/
theorem exists_taylor_lagrange_second_fderiv {Q : Set E} (hQ : IsOpen Q) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f Q) {x q : E} (hseg : segment ℝ x (x + q) ⊆ Q) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
      f (x + q) = f x + fderiv ℝ f x q +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (x + τ • q) q q := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • q)
  have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • q ∈ segment ℝ x (x + q) := by
    intro t ht
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
    module
  have hφ_C2_at : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ t := by
    intro t ht
    have hline : ContDiffAt ℝ 2 (fun s : ℝ ↦ x + s • q) t :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact (hf.contDiffAt (hQ.mem_nhds (hseg (hmem_seg t ht)))).comp t hline
  have hφ_C2_on : ContDiffOn ℝ (1 + 1 : ℕ) φ (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    exact (hφ_C2_at t ht).contDiffWithinAt
  obtain ⟨τ, hτ_uIoo, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := φ) (x := (1 : ℝ)) (x₀ := (0 : ℝ)) (n := 1)
      zero_ne_one hφ_C2_on
  rw [Set.uIoo_of_le zero_le_one] at hτ_uIoo
  refine ⟨τ, hτ_uIoo, ?_⟩
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ_uIoo
  have hderiv0 : derivWithin φ (Set.uIcc (0 : ℝ) 1) 0 = fderiv ℝ f x q := by
    have hu : UniqueDiffWithinAt ℝ (Set.uIcc (0 : ℝ) 1) 0 :=
      (uniqueDiffOn_uIcc (zero_ne_one (α := ℝ))) 0
        (by rw [Set.uIcc_of_le zero_le_one]; exact h0_Icc)
    have hdiff0 : DifferentiableAt ℝ φ 0 := (hφ_C2_at 0 h0_Icc).differentiableAt (by norm_num)
    rw [hdiff0.derivWithin hu]
    have hfx : DifferentiableAt ℝ f (x + (0 : ℝ) • q) := by
      simpa using (hf.contDiffAt (hQ.mem_nhds (hseg (hmem_seg 0 h0_Icc)))).differentiableAt
        (by norm_num)
    simpa [φ] using (hasDerivAt_line_fderiv hfx).deriv
  have hiter2 : iteratedDeriv 2 φ τ = fderiv ℝ (fderiv ℝ f) (x + τ • q) q q := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_line_fderiv
      (hf.contDiffAt (hQ.mem_nhds (hseg (hmem_seg τ hτ_Icc))))).deriv
  have htaylor1 : taylorWithinEval φ 1 (Set.uIcc (0 : ℝ) 1) 0 1 = f x + fderiv ℝ f x q := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hderiv0]
    simp [φ]
  rw [htaylor1, hiter2] at hrem
  have hφ1 : φ 1 = f (x + q) := by simp [φ]
  rw [hφ1] at hrem
  norm_num [Nat.factorial] at hrem
  linarith

/-- Scaled-ray form of the directional second-order Lagrange Taylor expansion. -/
theorem exists_taylor_lagrange_second_fderiv_smul {Q : Set E} (hQ : IsOpen Q) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f Q) {x q : E} {t : ℝ} (hseg : segment ℝ x (x + t • q) ⊆ Q) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
      f (x + t • q) = f x + t * fderiv ℝ f x q +
        (t ^ 2 / 2) * fderiv ℝ (fderiv ℝ f) (x + (t * τ) • q) q q := by
  obtain ⟨τ, hτ, hEq⟩ := exists_taylor_lagrange_second_fderiv hQ hf hseg
  refine ⟨τ, hτ, ?_⟩
  rw [hEq, map_smul, smul_eq_mul, smul_smul, mul_comm τ t]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

end LagrangeTaylor

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma hasDerivAt_cubic_add_id (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 3 + t) (3 * x ^ 2 + 1) x := by
  have h := (hasDerivAt_pow 3 x).add (hasDerivAt_id x)
  convert h using 1
  ext t
  rfl

/-- Positive non-vacuity witness: `x ↦ x ^ 3 + x` satisfies the hypotheses of
`Convex.quasiconcaveOn_of_fderiv_ne_zero_of_second_fderiv_nonpos` on `ℝ` and is therefore
quasiconcave, while failing to be concave on `ℝ`. -/
theorem quasiconcaveOn_cubic_add_id_not_concaveOn :
    QuasiconcaveOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x ^ 3 + x) ∧
      ¬ ConcaveOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x ^ 3 + x) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + x
  have hf_C2 : ContDiffOn ℝ 2 f Set.univ :=
    ((contDiff_id.pow 3).add contDiff_id).contDiffOn
  have hfd : ∀ x : ℝ, ∀ ξ : ℝ, fderiv ℝ f x ξ = (3 * x ^ 2 + 1) * ξ := by
    intro x ξ
    rw [(hasDerivAt_cubic_add_id x).hasFDerivAt.fderiv]
    simp [mul_comm]
  have hne : ∀ x ∈ (Set.univ : Set ℝ), fderiv ℝ f x ≠ 0 := by
    intro x _ hx
    have h1 := DFunLike.congr_fun hx 1
    rw [hfd x 1] at h1
    simp only [zero_apply, mul_one] at h1
    nlinarith [sq_nonneg x]
  have hhess : ∀ x ∈ (Set.univ : Set ℝ), ∀ ξ : ℝ, fderiv ℝ f x ξ = 0 →
      fderiv ℝ (fderiv ℝ f) x ξ ξ ≤ 0 := by
    intro x _ ξ hξ
    rw [hfd x ξ] at hξ
    have hpos : 0 < 3 * x ^ 2 + 1 := by nlinarith [sq_nonneg x]
    have hξ0 : ξ = 0 := (mul_eq_zero.mp hξ).resolve_left hpos.ne'
    simp [hξ0]
  refine ⟨convex_univ.quasiconcaveOn_of_fderiv_ne_zero_of_second_fderiv_nonpos
    isOpen_univ hf_C2 hne hhess, fun hconc ↦ ?_⟩
  have hmid := hconc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [f] at hmid

/-- Sharpness witness (nonvanishing derivative is essential): `x ↦ x ^ 4` is `C²` on `ℝ` and
satisfies the kernel second-derivative condition everywhere on `ℝ`, yet is not quasiconcave. -/
theorem not_quasiconcaveOn_pow_four_despite_second_fderiv_nonpos :
    ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ 4) Set.univ ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∀ ξ : ℝ,
        fderiv ℝ (fun t : ℝ ↦ t ^ 4) x ξ = 0 →
          fderiv ℝ (fderiv ℝ (fun t : ℝ ↦ t ^ 4)) x ξ ξ ≤ 0) ∧
      ¬ QuasiconcaveOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x ^ 4) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 4
  have hf_C2 : ContDiffOn ℝ 2 f Set.univ := (contDiff_id.pow 4).contDiffOn
  have hfd : ∀ x : ℝ, ∀ ξ : ℝ, fderiv ℝ f x ξ = (4 * x ^ 3) * ξ := by
    intro x ξ
    have hd : HasDerivAt f (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    rw [hd.hasFDerivAt.fderiv]
    simp [mul_comm]
  refine ⟨hf_C2, fun x _ ξ hξ ↦ ?_, fun hqc ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx
      have hline : deriv (deriv (fun t : ℝ ↦ f (0 + t • ξ))) 0 =
          fderiv ℝ (fderiv ℝ f) 0 ξ ξ :=
        deriv_deriv_line_eq_fderiv_fderiv (hf_C2.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ 0)))
      have hderiv1 : deriv (fun t : ℝ ↦ f (0 + t • ξ)) = fun t : ℝ ↦ 4 * ξ ^ 4 * t ^ 3 := by
        ext t
        have hd : HasDerivAt (fun s : ℝ ↦ (s * ξ) ^ 4) (4 * ξ ^ 4 * t ^ 3) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 4 * ξ ^ 4) ((4 * t ^ 3) * ξ ^ 4) t :=
            (hasDerivAt_pow 4 t).mul_const (ξ ^ 4)
          convert h1 using 1
          · ext s; ring
          · ring
        simpa [f, smul_eq_mul] using hd.deriv
      have hderiv2 : deriv (deriv (fun t : ℝ ↦ f (0 + t • ξ))) 0 = 0 := by
        rw [hderiv1]
        have hd2 : HasDerivAt (fun t : ℝ ↦ 4 * ξ ^ 4 * t ^ 3)
            (4 * ξ ^ 4 * (3 * (0 : ℝ) ^ 2)) 0 :=
          (hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * ξ ^ 4)
        simp [hd2.deriv]
      linarith
    · rw [hfd x ξ] at hξ
      have hx3 : 4 * x ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hx)
      have hξ0 : ξ = 0 := (mul_eq_zero.mp hξ).resolve_left hx3
      simp [hξ0]
  · rw [quasiconcaveOn_iff_min_le] at hqc
    have hmid := hqc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [f] at hmid

/-- Sharpness witness (convexity of `Q` is essential): on the punctured line `Q = {x : ℝ | x ≠ 0}`,
the identity map satisfies every differential hypothesis of
`Convex.convex_setOf_lt_of_fderiv_ne_zero_of_second_fderiv_nonpos`, yet `{q ∈ Q | -2 < q}` is not
convex. -/
theorem not_convex_setOf_lt_id_punctured_real :
    IsOpen {x : ℝ | x ≠ 0} ∧
      ContDiffOn ℝ 2 (id : ℝ → ℝ) {x : ℝ | x ≠ 0} ∧
      (∀ q ∈ {x : ℝ | x ≠ 0}, fderiv ℝ (id : ℝ → ℝ) q ≠ 0) ∧
      (∀ q ∈ {x : ℝ | x ≠ 0}, ∀ ξ : ℝ, fderiv ℝ (id : ℝ → ℝ) q ξ = 0 →
        fderiv ℝ (fderiv ℝ (id : ℝ → ℝ)) q ξ ξ ≤ 0) ∧
      ¬ Convex ℝ {q ∈ {x : ℝ | x ≠ 0} | (-2 : ℝ) < id q} := by
  refine ⟨isOpen_ne, contDiff_id.contDiffOn, fun q _ h0 ↦ ?_, fun q _ ξ hξ ↦ ?_, fun hconv ↦ ?_⟩
  · have h1 := DFunLike.congr_fun h0 1
    simp [fderiv_id] at h1
  · simp [fderiv_id] at hξ
    simp [hξ]
  · have hmem := hconv (x := (-1 : ℝ)) ⟨by norm_num, by norm_num⟩
      (y := (1 : ℝ)) ⟨by norm_num, by norm_num⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at hmem

end Witnesses

end Convex
