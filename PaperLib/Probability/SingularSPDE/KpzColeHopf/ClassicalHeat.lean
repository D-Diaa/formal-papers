/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.HeatFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Classical Multiplicative Heat Equation on $\mathbb{T}^1$

This module establishes the classical parabolic well-posedness theory on
$[0, T] \times \mathbb{T}^1$ for the linear multiplicative heat equation
$\partial_t w = \partial_{xx} w + (\xi - c) w$ with smooth potential
$\xi \in C^\infty(\mathbb{R} \times \mathbb{T}^1)$ and smooth initial datum
$w_0 \in C^\infty(\mathbb{T}^1)$:

1. **Parabolic maximum principle and comparison**: a supersolution minimum principle yielding
   nonnegativity, explicit strict positivity lower bounds $w(t, x) \ge e^{-Kt} \inf w_0$,
   comparison/monotonicity, and uniqueness for both `IsClassicalLinearHeatSolution` and
   `IsClassicalKpzSolution`.
2. **Duhamel operator and spatial derivatives**: periodic iterated derivatives `torusIterDeriv`,
   commutation with `torusHeatFlow1D`, the integral heat equation, and the Duhamel convolution
   operator `duhamelStep` with joint continuity, spatial differentiation, and Fubini–FTC PDE
   identity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory

/-! ### Section 1: Parabolic maximum principle, positivity, comparison, and uniqueness -/

section MaximumPrinciple

private lemma deriv_nonpos_of_isMinOn_Icc {f : ℝ → ℝ} {a b t₀ d : ℝ}
    (ht₀ : t₀ ∈ Ioc a b) (hmin : IsMinOn f (Icc a b) t₀)
    (hd : HasDerivWithinAt f d (Ioc a b) t₀) : d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hmem : Ioi (0 : ℝ) ∈ 𝓝 d := isOpen_Ioi.mem_nhds hpos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hslope.eventually hmem)
  let δ : ℝ := min (r / 2) ((t₀ - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos (sub_pos.mpr ht₀.1))
  have hs_mem : t₀ - δ ∈ Ioc a b \ {t₀} := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : δ ≤ (t₀ - a) / 2 := min_le_right _ _
      linarith [ht₀.1]
    · linarith [ht₀.2]
    · simp only [mem_singleton_iff]; linarith
  have hs_dist : t₀ - δ ∈ Metric.ball t₀ r := by
    rw [Metric.mem_ball, Real.dist_eq, show t₀ - δ - t₀ = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hpos_slope : 0 < slope f t₀ (t₀ - δ) := hball ⟨hs_dist, hs_mem⟩
  rw [slope_def_field, show t₀ - δ - t₀ = -δ by ring] at hpos_slope
  have hle : f t₀ ≤ f (t₀ - δ) := hmin ⟨hs_mem.1.1.le, hs_mem.1.2⟩
  have hdiv : (f (t₀ - δ) - f t₀) / (-δ) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (neg_nonpos.mpr hδ_pos.le)
  linarith

private lemma deriv_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ} {a : ℝ}
    (hg : ContDiff ℝ ∞ g) (hmin : IsLocalMin g a) : 0 ≤ deriv (deriv g) a := by
  have hd0 : deriv g a = 0 := hmin.deriv_eq_zero
  by_contra hneg
  push Not at hneg
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) a) a := by
    have hdiff : DifferentiableAt ℝ (deriv g) a := by
      rw [← iteratedDeriv_one]; exact hg.differentiable_iteratedDeriv 1 (by simp) a
    exact hdiff.hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd2
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hslope.eventually (isOpen_Iio.mem_nhds hneg))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hmin
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hlt_deriv : ∀ x ∈ Ioo a (a + r), deriv g x < 0 := fun x hx ↦ by
    have hdist : x ∈ Metric.ball a r₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      exact (by linarith [hx.2] : x - a < r).trans_le (min_le_left _ _)
    have hsl : slope (deriv g) a x < 0 := hball₁ ⟨hdist, ne_of_gt hx.1⟩
    rw [slope_def_field, hd0, sub_zero] at hsl
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    nlinarith [div_mul_cancel₀ (deriv g x) hxa.ne']
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g (show a < a + r / 2 by linarith)
    (hg.continuous.continuousOn) (fun x _ ↦ (hg.differentiable (by simp) x).differentiableWithinAt)
  have hc_mem : c ∈ Ioo a (a + r) := ⟨hc.1, by linarith [hc.2]⟩
  have hderiv_neg : deriv g c < 0 := hlt_deriv c hc_mem
  have hge : g a ≤ g (a + r / 2) := by
    refine hball₂ ?_
    rw [Real.dist_eq, show a + r / 2 - a = r / 2 by ring, abs_of_pos (half_pos hr)]
    exact (half_lt_self hr).trans_le (min_le_right _ _)
  have hpos_slope : 0 ≤ (g (a + r / 2) - g a) / (a + r / 2 - a) :=
    div_nonneg (sub_nonneg.mpr hge) (by linarith)
  linarith

private lemma torusFunLaplacian_nonneg_of_isMin {g : UnitAddTorus (Fin 1) → ℝ}
    (hg : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ g (torusQuotient 1 y))
    {x : UnitAddTorus (Fin 1)} (hmin : ∀ y, g x ≤ g y) :
    0 ≤ torusFunLaplacian g x := by
  let s : ℝ → ℝ := fun r ↦ g (Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ))))
  have hs_eq : s = fun r ↦ g (torusQuotient 1 (torusLift x + fun _ : Fin 1 ↦ r)) :=
    funext fun r ↦ congrArg g (funext fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [Function.update_self, torusQuotient_add, torusQuotient_torusLift, Pi.add_apply,
        torusQuotient_apply])
  have hs_cd : ContDiff ℝ ∞ s := by
    rw [hs_eq]
    exact hg.comp (contDiff_const.add (contDiff_pi.mpr fun _ ↦ contDiff_id))
  have hs_min : IsLocalMin s 0 :=
    Filter.Eventually.of_forall fun r ↦ by
      change s 0 ≤ s r
      simpa only [s, QuotientAddGroup.mk_zero, add_zero, Function.update_eq_self] using hmin _
  have hs_deriv : ∀ r : ℝ,
      torusPartialDeriv 0 g (Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ)))) =
        deriv s r := fun r ↦ by
    rw [torusPartialDeriv_apply]
    have hcomp : (fun u : ℝ ↦ g (Function.update (Function.update x 0
        (x 0 + (r : AddCircle (1 : ℝ)))) 0 ((Function.update x 0
        (x 0 + (r : AddCircle (1 : ℝ)))) 0 + (u : AddCircle (1 : ℝ))))) =
        fun u : ℝ ↦ s (r + u) := funext fun u ↦ by
      dsimp only [s]
      congr 1; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simp only [Function.update_self, QuotientAddGroup.mk_add, add_assoc]
    rw [hcomp]
    have hlin : HasDerivAt (fun u : ℝ ↦ r + u) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add r
    have hd : HasDerivAt (fun u : ℝ ↦ s (r + u)) (deriv s (r + 0) * 1) 0 :=
      ((hs_cd.differentiable (by simp) (r + 0)).hasDerivAt).comp 0 hlin
    simpa only [add_zero, mul_one] using hd.deriv
  rw [torusFunLaplacian_apply, Fin.sum_univ_one, torusPartialDeriv_apply]
  simp_rw [hs_deriv]
  exact deriv_deriv_nonneg_of_isLocalMin hs_cd hs_min

/-- **Parabolic maximum principle for supersolutions** on $[0, T] \times \mathbb{T}^1$: if
$\partial_t u \ge \partial_{xx} u + V u$ on $(0, T] \times \mathbb{T}^1$ with bounded potential
$V$ and $u(0, \cdot) \ge 0$, then $u \ge 0$ everywhere on $[0, T] \times \mathbb{T}^1$. -/
theorem parabolic_supersolution_nonneg {T K : ℝ} (hT : 0 ≤ T)
    {V u : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hV : ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin 1))), |V z| ≤ K)
    (hcont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hcd : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 1 → ℝ) ↦ u (z.1, torusQuotient 1 z.2))
      (Ioc 0 T ×ˢ univ))
    (hinit : ∀ x : UnitAddTorus (Fin 1), 0 ≤ u (0, x))
    (hsuper : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1),
      ∃ d : ℝ, HasDerivWithinAt (fun s : ℝ ↦ u (s, x)) d (Ioc 0 T) t ∧
        torusFunLaplacian (fun y ↦ u (t, y)) x + V (t, x) * u (t, x) ≤ d) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), 0 ≤ u (t, x) := by
  let lam : ℝ := max K 0 + 1
  have hlam_gt : ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin 1))), V z < lam :=
    fun z hz ↦ by
      have h1 : V z ≤ K := (le_abs_self _).trans (hV z hz)
      have h2 : K ≤ max K 0 := le_max_left _ _
      linarith
  suffices hδ : ∀ δ > 0, ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin 1))),
      0 < Real.exp (-lam * z.1) * u z + δ * (1 + z.1) by
    intro t ht x
    by_contra hneg
    push Not at hneg
    let δ : ℝ := -Real.exp (-lam * t) * u (t, x) / (2 * (1 + t))
    have hδ_pos : 0 < δ := by
      have h1 : 0 < -Real.exp (-lam * t) * u (t, x) := by
        have hexp : 0 < Real.exp (-lam * t) := Real.exp_pos _
        nlinarith
      have h2 : 0 < 2 * (1 + t) := by linarith [ht.1]
      exact div_pos h1 h2
    have hlt := hδ δ hδ_pos (t, x) ⟨ht, mem_univ x⟩
    have hcalc : Real.exp (-lam * t) * u (t, x) + δ * (1 + t) =
        Real.exp (-lam * t) * u (t, x) / 2 := by
      dsimp only [δ]
      have h1t : (1 + t) ≠ 0 := by linarith [ht.1]
      field_simp [h1t]
      ring
    have hexp : 0 < Real.exp (-lam * t) := Real.exp_pos _
    nlinarith
  intro δ hδ
  let v : ℝ × UnitAddTorus (Fin 1) → ℝ :=
    fun z ↦ Real.exp (-lam * z.1) * u z + δ * (1 + z.1)
  have hv_cont : ContinuousOn v (Icc 0 T ×ˢ univ) := by
    have h1 : ContinuousOn (fun z : ℝ × UnitAddTorus (Fin 1) ↦ Real.exp (-lam * z.1))
        (Icc 0 T ×ˢ univ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
    have h2 : ContinuousOn (fun z : ℝ × UnitAddTorus (Fin 1) ↦ δ * (1 + z.1))
        (Icc 0 T ×ˢ univ) :=
      (continuous_const.mul (continuous_const.add continuous_fst)).continuousOn
    exact (h1.mul hcont).add h2
  have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    isCompact_Icc.prod isCompact_univ
  have hne : (Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin 1)))).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hT⟩, mem_univ 0⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn hne hv_cont
  suffices hpos : 0 < v z₀ from fun z hz ↦ hpos.trans_le (hmin hz)
  by_contra hle
  push Not at hle
  have ht₀_pos : 0 < z₀.1 := by
    by_contra h0
    have hz0 : z₀.1 = 0 := le_antisymm (not_lt.mp h0) hz₀.1.1
    have hv0 : 0 < v z₀ := by
      dsimp only [v]
      rw [hz0, mul_zero, Real.exp_zero, one_mul, add_zero, mul_one]
      have hprod : z₀ = (0, z₀.2) := Prod.ext hz0 rfl
      rw [hprod]
      linarith [hinit z₀.2]
    linarith
  have ht₀_mem : z₀.1 ∈ Ioc (0 : ℝ) T := ⟨ht₀_pos, hz₀.1.2⟩
  have hu_neg : u z₀ < 0 := by
    have hexp : 0 < Real.exp (-lam * z₀.1) := Real.exp_pos _
    have hδt : 0 < δ * (1 + z₀.1) := mul_pos hδ (by linarith [hz₀.1.1])
    dsimp only [v] at hle
    nlinarith
  have hsp_cd : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ u (z₀.1, torusQuotient 1 y) :=
    hcd.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht₀_mem, mem_univ _⟩
  have hsp_min : ∀ y : UnitAddTorus (Fin 1), u (z₀.1, z₀.2) ≤ u (z₀.1, y) := fun y ↦ by
    have hmy : v z₀ ≤ v (z₀.1, y) := hmin ⟨hz₀.1, mem_univ y⟩
    dsimp only [v] at hmy
    have hexp : 0 < Real.exp (-lam * z₀.1) := Real.exp_pos _
    nlinarith
  have hlap_nn : 0 ≤ torusFunLaplacian (fun y ↦ u (z₀.1, y)) z₀.2 :=
    torusFunLaplacian_nonneg_of_isMin hsp_cd hsp_min
  obtain ⟨d, hd, hsup⟩ := hsuper z₀.1 ht₀_mem z₀.2
  have hdv : HasDerivWithinAt (fun s : ℝ ↦ v (s, z₀.2))
      (Real.exp (-lam * z₀.1) * (d - lam * u z₀) + δ) (Ioc 0 T) z₀.1 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s))
        (Real.exp (-lam * z₀.1) * (-lam)) z₀.1 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) z₀.1 := by
        simpa only [mul_one] using (hasDerivAt_id' z₀.1).const_mul (-lam)
      exact hlin.exp
    have h2 : HasDerivAt (fun s : ℝ ↦ δ * (1 + s)) δ z₀.1 := by
      simpa only [mul_one] using ((hasDerivAt_id' z₀.1).const_add 1).const_mul δ
    have hmul := (h1.hasDerivWithinAt (s := Ioc 0 T)).mul hd
    refine (hmul.add (h2.hasDerivWithinAt (s := Ioc 0 T))).congr_deriv ?_
    ring
  have htime_min : IsMinOn (fun s : ℝ ↦ v (s, z₀.2)) (Icc 0 T) z₀.1 :=
    fun s hs ↦ hmin ⟨hs, mem_univ z₀.2⟩
  have hdv_nonpos : Real.exp (-lam * z₀.1) * (d - lam * u z₀) + δ ≤ 0 :=
    deriv_nonpos_of_isMinOn_Icc ht₀_mem htime_min hdv
  have hVlt : V z₀ < lam := hlam_gt z₀ hz₀
  have hterm : 0 < d - lam * u z₀ := by
    have h1 : V z₀ * u z₀ > lam * u z₀ := mul_lt_mul_of_neg_right hVlt hu_neg
    linarith [hsup, hlap_nn]
  have hexp : 0 < Real.exp (-lam * z₀.1) := Real.exp_pos _
  nlinarith

/-- Nonnegativity preservation for classical solutions of
$\partial_t w = \partial_{xx} w + (\xi - c) w$ when $\xi$ is continuous on
$[0, T] \times \mathbb{T}^1$ and $w_0 \ge 0$. -/
theorem isClassicalLinearHeatSolution_nonneg {T c : ℝ} (hT : 0 ≤ T)
    {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hξ : ContinuousOn ξ (Icc 0 T ×ˢ univ))
    {w₀ : UnitAddTorus (Fin 1) → ℝ} {w : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hw : IsClassicalLinearHeatSolution T c ξ w₀ w) (hnonneg : ∀ x, 0 ≤ w₀ x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), 0 ≤ w (t, x) := by
  have hV_cont : ContinuousOn (fun z ↦ ξ z - c) (Icc 0 T ×ˢ univ) :=
    hξ.sub continuousOn_const
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hV_cont
  exact parabolic_supersolution_nonneg hT
    (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hK z hz)
    hw.1 hw.2.1 (fun x ↦ by rw [hw.2.2.1 x]; exact hnonneg x)
    (fun t ht x ↦ ⟨_, hw.2.2.2 t ht x, le_rfl⟩)

/-- **Comparison principle** for classical solutions of
$\partial_t w = \partial_{xx} w + (\xi - c) w$: if $w_1(0, \cdot) \le w_2(0, \cdot)$, then
$w_1 \le w_2$ on $[0, T] \times \mathbb{T}^1$. -/
theorem isClassicalLinearHeatSolution_mono {T c : ℝ} (hT : 0 ≤ T)
    {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hξ : ContinuousOn ξ (Icc 0 T ×ˢ univ))
    {w₁₀ w₂₀ : UnitAddTorus (Fin 1) → ℝ} {w₁ w₂ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hw₁ : IsClassicalLinearHeatSolution T c ξ w₁₀ w₁)
    (hw₂ : IsClassicalLinearHeatSolution T c ξ w₂₀ w₂) (hle : ∀ x, w₁₀ x ≤ w₂₀ x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), w₁ (t, x) ≤ w₂ (t, x) := by
  have hdiff : IsClassicalLinearHeatSolution T c ξ (fun x ↦ w₂₀ x - w₁₀ x)
      (fun z ↦ w₂ z - w₁ z) := by
    refine ⟨hw₂.1.sub hw₁.1, hw₂.2.1.sub hw₁.2.1,
      fun x ↦ by dsimp only; rw [hw₂.2.2.1 x, hw₁.2.2.1 x], fun t ht x ↦ ?_⟩
    have hsub := (hw₂.2.2.2 t ht x).sub (hw₁.2.2.2 t ht x)
    have hsp₁ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₁ (t, torusQuotient 1 y) :=
      hw₁.2.1.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, mem_univ _⟩
    have hsp₂ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₂ (t, torusQuotient 1 y) :=
      hw₂.2.1.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, mem_univ _⟩
    have hlap_sub : torusFunLaplacian (fun y ↦ w₂ (t, y) - w₁ (t, y)) x =
        torusFunLaplacian (fun y ↦ w₂ (t, y)) x - torusFunLaplacian (fun y ↦ w₁ (t, y)) x := by
      let s₁ : ℝ → ℝ := fun r ↦ w₁ (t, Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ))))
      let s₂ : ℝ → ℝ := fun r ↦ w₂ (t, Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ))))
      have hs_cd : ∀ (f : UnitAddTorus (Fin 1) → ℝ),
          (ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ f (torusQuotient 1 y)) →
          ContDiff ℝ ∞ fun r : ℝ ↦
            f (Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ)))) := fun f hf ↦ by
        have hrew : (fun r : ℝ ↦ f (Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ))))) =
            fun r ↦ f (torusQuotient 1 (torusLift x + fun _ : Fin 1 ↦ r)) :=
          funext fun r ↦ congrArg f (funext fun i ↦ by
            have hi : i = 0 := Subsingleton.elim i 0; subst hi
            rw [Function.update_self, torusQuotient_add, torusQuotient_torusLift, Pi.add_apply,
              torusQuotient_apply])
        rw [hrew]
        exact hf.comp (contDiff_const.add (contDiff_pi.mpr fun _ ↦ contDiff_id))
      have hs₁_cd : ContDiff ℝ ∞ s₁ := hs_cd (fun y ↦ w₁ (t, y)) hsp₁
      have hs₂_cd : ContDiff ℝ ∞ s₂ := hs_cd (fun y ↦ w₂ (t, y)) hsp₂
      have hpd_eq : ∀ (f : UnitAddTorus (Fin 1) → ℝ),
          (ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ f (torusQuotient 1 y)) →
          ∀ r : ℝ, torusPartialDeriv 0 f (Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ)))) =
            deriv (fun u : ℝ ↦ f (Function.update x 0 (x 0 + (u : AddCircle (1 : ℝ))))) r :=
        fun f hf r ↦ by
          rw [torusPartialDeriv_apply]
          have hcomp : (fun u : ℝ ↦ f (Function.update (Function.update x 0
              (x 0 + (r : AddCircle (1 : ℝ)))) 0 ((Function.update x 0
              (x 0 + (r : AddCircle (1 : ℝ)))) 0 + (u : AddCircle (1 : ℝ))))) =
              fun u : ℝ ↦ f (Function.update x 0 (x 0 + ((r + u : ℝ) : AddCircle (1 : ℝ)))) :=
            funext fun u ↦ by
              congr 1; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
              simp only [Function.update_self, QuotientAddGroup.mk_add, add_assoc]
          rw [hcomp]
          have hlin : HasDerivAt (fun u : ℝ ↦ r + u) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add r
          have hd := ((hs_cd f hf).differentiable (by simp) (r + 0)).hasDerivAt.comp 0 hlin
          simpa only [Function.comp_def, add_zero, mul_one] using hd.deriv
      have hlap_eq : ∀ (f : UnitAddTorus (Fin 1) → ℝ),
          (ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ f (torusQuotient 1 y)) →
          torusFunLaplacian f x =
            deriv (deriv fun u : ℝ ↦ f (Function.update x 0 (x 0 + (u : AddCircle (1 : ℝ))))) 0 :=
        fun f hf ↦ by
          rw [torusFunLaplacian_apply, Fin.sum_univ_one, torusPartialDeriv_apply]
          simp_rw [hpd_eq f hf]
      rw [hlap_eq (fun y ↦ w₂ (t, y) - w₁ (t, y)) (hsp₂.sub hsp₁),
        hlap_eq (fun y ↦ w₂ (t, y)) hsp₂, hlap_eq (fun y ↦ w₁ (t, y)) hsp₁]
      have hderiv_sub : deriv (fun u : ℝ ↦ s₂ u - s₁ u) = fun u ↦ deriv s₂ u - deriv s₁ u :=
        funext fun u ↦ deriv_sub (hs₂_cd.differentiable (by simp) u)
          (hs₁_cd.differentiable (by simp) u)
      change deriv (deriv fun u ↦ s₂ u - s₁ u) 0 = deriv (deriv s₂) 0 - deriv (deriv s₁) 0
      rw [hderiv_sub]
      have hs₂' : DifferentiableAt ℝ (deriv s₂) 0 := by
        rw [← iteratedDeriv_one]; exact hs₂_cd.differentiable_iteratedDeriv 1 (by simp) 0
      have hs₁' : DifferentiableAt ℝ (deriv s₁) 0 := by
        rw [← iteratedDeriv_one]; exact hs₁_cd.differentiable_iteratedDeriv 1 (by simp) 0
      exact deriv_sub hs₂' hs₁'
    refine hsub.congr_deriv ?_
    rw [hlap_sub]
    ring
  intro t ht x
  have hnn := isClassicalLinearHeatSolution_nonneg hT hξ hdiff (fun y ↦ sub_nonneg.mpr (hle y))
    t ht x
  linarith

/-- Explicit strict positivity lower bound $w(t, x) \ge m e^{-Kt}$ for classical solutions of
$\partial_t w = \partial_{xx} w + (\xi - c) w$ with $w_0 \ge m > 0$ and $|\xi - c| \le K$. -/
theorem isClassicalLinearHeatSolution_lower_bound {T c K m : ℝ} (hT : 0 ≤ T) (hm : 0 ≤ m)
    {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hV : ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin 1))), |ξ z - c| ≤ K)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} {w : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hw : IsClassicalLinearHeatSolution T c ξ w₀ w) (hinit : ∀ x, m ≤ w₀ x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), m * Real.exp (-K * t) ≤ w (t, x) := by
  let u : ℝ × UnitAddTorus (Fin 1) → ℝ := fun z ↦ w z - m * Real.exp (-K * z.1)
  have hu_nn : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), 0 ≤ u (t, x) := by
    refine parabolic_supersolution_nonneg hT (V := fun z ↦ ξ z - c) hV
      (hw.1.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).continuousOn)
      (hw.2.1.sub (contDiffOn_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn))
      (fun x ↦ by
        dsimp only [u]; rw [hw.2.2.1 x, mul_zero, Real.exp_zero, mul_one]; linarith [hinit x])
      (fun t ht x ↦ ?_)
    have hde : HasDerivAt (fun s : ℝ ↦ m * Real.exp (-K * s))
        (m * (Real.exp (-K * t) * (-K))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -K * s) (-K) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-K)
      exact hlin.exp.const_mul m
    refine ⟨_, (hw.2.2.2 t ht x).sub (hde.hasDerivWithinAt (s := Ioc 0 T)), ?_⟩
    have hlap_u : torusFunLaplacian (fun y ↦ u (t, y)) x =
        torusFunLaplacian (fun y ↦ w (t, y)) x := by
      have hpd : ∀ y : UnitAddTorus (Fin 1),
          torusPartialDeriv 0 (fun z ↦ u (t, z)) y =
            torusPartialDeriv 0 (fun z ↦ w (t, z)) y := fun y ↦ by
        rw [torusPartialDeriv_apply, torusPartialDeriv_apply]
        exact deriv_sub_const (m * Real.exp (-K * t))
      rw [torusFunLaplacian_apply, torusFunLaplacian_apply, Fin.sum_univ_one, Fin.sum_univ_one,
        torusPartialDeriv_apply, torusPartialDeriv_apply]
      simp_rw [hpd]
    rw [hlap_u]
    have hVK : -K ≤ ξ (t, x) - c := neg_le_of_abs_le (hV (t, x) ⟨⟨ht.1.le, ht.2⟩, mem_univ x⟩)
    have hme : 0 ≤ m * Real.exp (-K * t) := mul_nonneg hm (Real.exp_pos _).le
    dsimp only [u]
    nlinarith
  intro t ht x
  linarith [hu_nn t ht x]

/-- Uniqueness of classical solutions to $\partial_t w = \partial_{xx} w + (\xi - c) w$ on
$[0, T] \times \mathbb{T}^1$. -/
theorem isClassicalLinearHeatSolution_unique {T c : ℝ} (hT : 0 ≤ T)
    {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hξ : ContinuousOn ξ (Icc 0 T ×ˢ univ))
    {w₀ : UnitAddTorus (Fin 1) → ℝ} {w₁ w₂ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hw₁ : IsClassicalLinearHeatSolution T c ξ w₀ w₁)
    (hw₂ : IsClassicalLinearHeatSolution T c ξ w₀ w₂) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), w₁ (t, x) = w₂ (t, x) :=
  fun t ht x ↦ le_antisymm
    (isClassicalLinearHeatSolution_mono hT hξ hw₁ hw₂ (fun _ ↦ le_rfl) t ht x)
    (isClassicalLinearHeatSolution_mono hT hξ hw₂ hw₁ (fun _ ↦ le_rfl) t ht x)

/-- Uniqueness of classical solutions to the renormalized 1D KPZ equation on
$[0, T] \times \mathbb{T}^1$, via the Cole–Hopf transformation. -/
theorem isClassicalKpzSolution_unique {T c : ℝ} (hT : 0 ≤ T)
    {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hξ : ContinuousOn ξ (Icc 0 T ×ˢ univ))
    {h₀ : UnitAddTorus (Fin 1) → ℝ} {h₁ h₂ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hh₁ : IsClassicalKpzSolution T c ξ h₀ h₁)
    (hh₂ : IsClassicalKpzSolution T c ξ h₀ h₂) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), h₁ (t, x) = h₂ (t, x) := by
  have hw₁ := isClassicalKpzSolution_iff_exp_heat.mp hh₁
  have hw₂ := isClassicalKpzSolution_iff_exp_heat.mp hh₂
  intro t ht x
  exact Real.exp_injective (isClassicalLinearHeatSolution_unique hT hξ hw₁ hw₂ t ht x)

end MaximumPrinciple

/-! ### Section 2: Spatial derivatives, Duhamel operator, and Picard series -/

section DuhamelAndPicard

/-- The $m$-th spatial derivative of $f : \mathbb{T}^1 \to \mathbb{R}$ evaluated via the canonical
torus lift `torusLift`. -/
noncomputable def torusIterDeriv (m : ℕ) (f : UnitAddTorus (Fin 1) → ℝ)
    (x : UnitAddTorus (Fin 1)) : ℝ :=
  iteratedDeriv m (fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r)) (torusLift x 0)

private lemma iteratedDeriv_periodic {g : ℝ → ℝ} {c : ℝ} (hc : ∀ u, g (u + c) = g u) :
    ∀ (m : ℕ) (u : ℝ), iteratedDeriv m g (u + c) = iteratedDeriv m g u := by
  intro m
  induction m with
  | zero => intro u; simp only [iteratedDeriv_zero]; exact hc u
  | succ m ih =>
    intro u
    rw [iteratedDeriv_succ]
    have hfun : (fun v : ℝ ↦ iteratedDeriv m g (v + c)) = iteratedDeriv m g :=
      funext ih
    have hd := deriv_comp_add_const (iteratedDeriv m g) c u
    rw [hfun] at hd
    exact hd.symm

/-- Evaluating `torusIterDeriv m f` at a lifted coordinate `torusQuotient 1 (fun _ ↦ r)` recovers
the ordinary 1D iterated derivative at `r`. -/
lemma torusIterDeriv_torusQuotient (m : ℕ) (f : UnitAddTorus (Fin 1) → ℝ) (r : ℝ) :
    torusIterDeriv m f (torusQuotient 1 fun _ ↦ r) =
      iteratedDeriv m (fun u : ℝ ↦ f (torusQuotient 1 fun _ ↦ u)) r := by
  dsimp only [torusIterDeriv]
  let r₀ : ℝ := torusLift (torusQuotient 1 fun _ ↦ r) 0
  let c : ℝ := r₀ - r
  have hc0 : (c : AddCircle (1 : ℝ)) = 0 := by
    have hq := congrFun (torusQuotient_torusLift (torusQuotient 1 fun _ ↦ r)) (0 : Fin 1)
    simp only [torusQuotient_apply] at hq
    change ((r₀ - r : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [QuotientAddGroup.mk_sub, hq, sub_self]
  have hper : ∀ u : ℝ,
      f (torusQuotient 1 fun _ ↦ u + c) = f (torusQuotient 1 fun _ ↦ u) := fun u ↦ by
    congr 1; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [torusQuotient_apply, torusQuotient_apply, QuotientAddGroup.mk_add, hc0, add_zero]
  have hr₀ : r₀ = r + c := by dsimp only [c]; ring
  rw [show torusLift (torusQuotient 1 fun _ ↦ r) 0 = r + c from hr₀]
  exact iteratedDeriv_periodic hper m r

/-- Zeroth spatial derivative `torusIterDeriv 0 f` equals `f`. -/
lemma torusIterDeriv_zero (f : UnitAddTorus (Fin 1) → ℝ) (x : UnitAddTorus (Fin 1)) :
    torusIterDeriv 0 f x = f x := by
  dsimp only [torusIterDeriv]
  rw [iteratedDeriv_zero]
  congr 1
  ext i
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  simpa only [torusQuotient_apply] using congrFun (torusQuotient_torusLift x) (0 : Fin 1)

/-- Lifting $r \mapsto f(\text{torusQuotient } 1 (\text{fun } \_ \mapsto r))$ is $C^\infty$ iff
$y \mapsto f(\text{torusQuotient } 1\, y)$ is $C^\infty$. -/
lemma contDiff_torus1D_iff {f : UnitAddTorus (Fin 1) → ℝ} :
    (ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ f (torusQuotient 1 y)) ↔
      ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r) := by
  constructor
  · intro h; exact h.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  · intro h
    have hrew : (fun y : Fin 1 → ℝ ↦ f (torusQuotient 1 y)) =
        fun y ↦ f (torusQuotient 1 fun _ ↦ y 0) :=
      funext fun y ↦ congrArg f (congrArg (torusQuotient 1)
        (funext fun i ↦ by have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl))
    rw [hrew]
    exact h.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))

private lemma iteratedDeriv_comp_iteratedDeriv (g : ℝ → ℝ) (k m : ℕ) :
    iteratedDeriv k (iteratedDeriv m g) = iteratedDeriv (k + m) g := by
  induction k with
  | zero => simp only [iteratedDeriv_zero, zero_add]
  | succ k ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma contDiff_iteratedDeriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m g) :=
  contDiff_of_differentiable_iteratedDeriv fun k _ ↦ by
    rw [iteratedDeriv_comp_iteratedDeriv]
    exact hg.differentiable_iteratedDeriv (k + m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))

private lemma torusIterDeriv_contDiff {f : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r)) (m : ℕ) :
    ContDiff ℝ ∞ fun r : ℝ ↦ torusIterDeriv m f (torusQuotient 1 fun _ ↦ r) := by
  have hrew : (fun r : ℝ ↦ torusIterDeriv m f (torusQuotient 1 fun _ ↦ r)) =
      iteratedDeriv m (fun u : ℝ ↦ f (torusQuotient 1 fun _ ↦ u)) :=
    funext fun r ↦ torusIterDeriv_torusQuotient m f r
  rw [hrew]
  exact contDiff_iteratedDeriv_infty hf m

private lemma torusIterDeriv_continuous {f : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r)) (m : ℕ) :
    Continuous (torusIterDeriv m f) := by
  have hq := (isOpenQuotientMap_torusQuotient 1).isQuotientMap
  exact hq.continuous_iff.mpr (contDiff_torus1D_iff.mpr (torusIterDeriv_contDiff hf m)).continuous

private lemma hasDerivAt_torusIterDeriv {f : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r)) (m : ℕ) (r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ torusIterDeriv m f (torusQuotient 1 fun _ ↦ u))
      (torusIterDeriv (m + 1) f (torusQuotient 1 fun _ ↦ r)) r := by
  have hrew : (fun u : ℝ ↦ torusIterDeriv m f (torusQuotient 1 fun _ ↦ u)) =
      iteratedDeriv m (fun u : ℝ ↦ f (torusQuotient 1 fun _ ↦ u)) :=
    funext fun u ↦ torusIterDeriv_torusQuotient m f u
  rw [hrew, torusIterDeriv_torusQuotient, iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv m
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) r).hasDerivAt

/-- On smooth functions on $\mathbb{T}^1$, `torusFunLaplacian f` coincides with
`torusIterDeriv 2 f`. -/
lemma torusFunLaplacian_eq_torusIterDeriv_two {f : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r))
    (x : UnitAddTorus (Fin 1)) :
    torusFunLaplacian f x = torusIterDeriv 2 f x := by
  let g : ℝ → ℝ := fun r ↦ f (torusQuotient 1 fun _ ↦ r)
  have hupd : ∀ (y : UnitAddTorus (Fin 1)) (u : ℝ),
      Function.update y 0 (y 0 + (u : AddCircle (1 : ℝ))) =
        torusQuotient 1 fun _ ↦ torusLift y 0 + u := fun y u ↦ by
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [Function.update_self, torusQuotient_apply, QuotientAddGroup.mk_add]
    have h0 : y 0 = (torusLift y 0 : AddCircle (1 : ℝ)) := by
      simpa only [torusQuotient_apply] using congrFun (torusQuotient_torusLift y).symm (0 : Fin 1)
    rw [h0]
  have hpd1 : ∀ y : UnitAddTorus (Fin 1),
      torusPartialDeriv 0 f y = torusIterDeriv 1 f y := fun y ↦ by
    rw [torusPartialDeriv_apply]
    have hfun : (fun u : ℝ ↦ f (Function.update y 0 (y 0 + (u : AddCircle (1 : ℝ))))) =
        fun u ↦ g (torusLift y 0 + u) := funext fun u ↦ by rw [hupd y u]
    rw [hfun, torusIterDeriv, iteratedDeriv_one]
    have hlin : HasDerivAt (fun u : ℝ ↦ torusLift y 0 + u) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add (torusLift y 0)
    have hd := ((hf.differentiable (by simp) (torusLift y 0 + 0)).hasDerivAt).comp 0 hlin
    simpa only [Function.comp_def, add_zero, mul_one] using hd.deriv
  rw [torusFunLaplacian_apply, Fin.sum_univ_one, torusPartialDeriv_apply]
  simp_rw [hpd1]
  have hfun2 : (fun u : ℝ ↦ torusIterDeriv 1 f
      (Function.update x 0 (x 0 + (u : AddCircle (1 : ℝ))))) =
      fun u ↦ deriv g (torusLift x 0 + u) := funext fun u ↦ by
    rw [hupd x u, torusIterDeriv_torusQuotient, iteratedDeriv_one]
  rw [hfun2, torusIterDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  have hf' : ContDiff ℝ ∞ (deriv g) := by
    rw [← iteratedDeriv_one]; exact contDiff_iteratedDeriv_infty hf 1
  have hlin : HasDerivAt (fun u : ℝ ↦ torusLift x 0 + u) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add (torusLift x 0)
  have hd := ((hf'.differentiable (by simp) (torusLift x 0 + 0)).hasDerivAt).comp 0 hlin
  simpa only [Function.comp_def, add_zero, mul_one] using hd.deriv

/-- Leibniz product rule for `torusIterDeriv m (f * g)`. -/
lemma torusIterDeriv_mul {f g : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r))
    (hg : ContDiff ℝ ∞ fun r : ℝ ↦ g (torusQuotient 1 fun _ ↦ r))
    (m : ℕ) (x : UnitAddTorus (Fin 1)) :
    torusIterDeriv m (fun y ↦ f y * g y) x =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * torusIterDeriv i f x * torusIterDeriv (m - i) g x := by
  dsimp only [torusIterDeriv]
  have hmul : (fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r) * g (torusQuotient 1 fun _ ↦ r)) =
      (fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r)) *
        (fun r : ℝ ↦ g (torusQuotient 1 fun _ ↦ r)) := rfl
  rw [hmul, iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]

private lemma torusHeatFlow1D_eq_integral_add (f : UnitAddTorus (Fin 1) → ℝ)
    {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin 1)) :
    torusHeatFlow1D f t x =
      ∫ z : UnitAddTorus (Fin 1), torusHeatKernel1D t z * f (x + z) := by
  rw [torusHeatFlow1D_of_pos f ht x]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin 1))))
    (fun z : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t z * f (x + z)) (-x)
  rw [← hshift]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [show y + -x = -(x - y) by abel, torusHeatKernel1D_neg, show x + -(x - y) = y by abel]

private lemma hasDerivAt_torusHeatFlow1D_space {f : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r)) (t r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ torusHeatFlow1D f t (torusQuotient 1 fun _ ↦ u))
      (torusHeatFlow1D (torusIterDeriv 1 f) t (torusQuotient 1 fun _ ↦ r)) r := by
  by_cases ht : t ≤ 0
  · have hrew : (fun u : ℝ ↦ torusHeatFlow1D f t (torusQuotient 1 fun _ ↦ u)) =
        fun u ↦ f (torusQuotient 1 fun _ ↦ u) :=
      funext fun u ↦ torusHeatFlow1D_of_nonpos f ht _
    rw [hrew, torusHeatFlow1D_of_nonpos _ ht, torusIterDeriv_torusQuotient, iteratedDeriv_one]
    exact (hf.differentiable (by simp) r).hasDerivAt
  · have htp : 0 < t := not_le.mp ht
    have hrew : (fun u : ℝ ↦ torusHeatFlow1D f t (torusQuotient 1 fun _ ↦ u)) =
        fun u ↦ ∫ z : UnitAddTorus (Fin 1),
          torusHeatKernel1D t z * f ((torusQuotient 1 fun _ ↦ u) + z) :=
      funext fun u ↦ torusHeatFlow1D_eq_integral_add f htp _
    rw [hrew, torusHeatFlow1D_eq_integral_add _ htp]
    have hf_cont : Continuous f := by
      have hq := (isOpenQuotientMap_torusQuotient 1).isQuotientMap
      exact hq.continuous_iff.mpr (contDiff_torus1D_iff.mpr hf).continuous
    have hf1_cont : Continuous (torusIterDeriv 1 f) := torusIterDeriv_continuous hf 1
    obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hf1_cont.continuousOn
    have hM₁nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 (mem_univ 0))
    have hK_cont : Continuous (torusHeatKernel1D t) := continuous_torusHeatKernel1D htp
    have hK_int : Integrable (torusHeatKernel1D t) volume :=
      hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (x₀ := r)
      (F := fun u z ↦ torusHeatKernel1D t z * f ((torusQuotient 1 fun _ ↦ u) + z))
      (F' := fun u z ↦
        torusHeatKernel1D t z * torusIterDeriv 1 f ((torusQuotient 1 fun _ ↦ u) + z))
      (bound := fun z ↦ torusHeatKernel1D t z * M₁)
      (s := univ) univ_mem
      (.of_forall fun u ↦ (hK_cont.mul (hf_cont.comp
        (continuous_const.add continuous_id))).aestronglyMeasurable)
      ((hK_cont.mul (hf_cont.comp
        (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hK_cont.mul (hf1_cont.comp
        (continuous_const.add continuous_id))).aestronglyMeasurable)
      (.of_forall fun z u _ ↦ by
        rw [norm_mul, Real.norm_of_nonneg (torusHeatKernel1D_nonneg t z)]
        exact mul_le_mul_of_nonneg_left (hM₁ _ (mem_univ _)) (torusHeatKernel1D_nonneg t z))
      (hK_int.mul_const M₁)
      (.of_forall fun z u _ ↦ by
        have hcomp : (fun v : ℝ ↦ f ((torusQuotient 1 fun _ ↦ v) + z)) =
            fun v ↦ f (torusQuotient 1 fun _ ↦ v + torusLift z 0) := funext fun v ↦ by
          congr 1; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
          rw [Pi.add_apply, torusQuotient_apply, torusQuotient_apply, QuotientAddGroup.mk_add]
          have h0 : z 0 = (torusLift z 0 : AddCircle (1 : ℝ)) := by
            simpa only [torusQuotient_apply] using
              congrFun (torusQuotient_torusLift z).symm (0 : Fin 1)
          rw [h0]
        have hlin : HasDerivAt (fun v : ℝ ↦ v + torusLift z 0) 1 u :=
          (hasDerivAt_id' u).add_const (torusLift z 0)
        have hd0 := ((hf.differentiable (by simp) (u + torusLift z 0)).hasDerivAt).comp u hlin
        have hd1 : HasDerivAt (fun v : ℝ ↦ f ((torusQuotient 1 fun _ ↦ v) + z))
            (torusIterDeriv 1 f ((torusQuotient 1 fun _ ↦ u) + z)) u := by
          rw [hcomp]
          refine hd0.congr_deriv ?_
          rw [mul_one, ← iteratedDeriv_one, ← torusIterDeriv_torusQuotient]
          congr 1; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
          rw [Pi.add_apply, torusQuotient_apply, torusQuotient_apply, QuotientAddGroup.mk_add]
          have h0 : z 0 = (torusLift z 0 : AddCircle (1 : ℝ)) := by
            simpa only [torusQuotient_apply] using
              congrFun (torusQuotient_torusLift z).symm (0 : Fin 1)
          rw [h0]
        exact hd1.const_mul (torusHeatKernel1D t z))
    exact hmain.2

/-- Spatial derivatives commute with the periodic heat semigroup `torusHeatFlow1D`. -/
theorem torusIterDeriv_torusHeatFlow1D {f : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r))
    (m : ℕ) (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    torusIterDeriv m (torusHeatFlow1D f t) x =
      torusHeatFlow1D (torusIterDeriv m f) t x := by
  induction m generalizing f x with
  | zero =>
    rw [torusIterDeriv_zero]
    congr 1; exact funext fun y ↦ (torusIterDeriv_zero f y).symm
  | succ m ih =>
    have hq : x = torusQuotient 1 fun _ ↦ torusLift x 0 := by
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simpa only [torusQuotient_apply] using congrFun (torusQuotient_torusLift x).symm (0 : Fin 1)
    rw [hq, torusIterDeriv_torusQuotient, iteratedDeriv_succ]
    have hrew : iteratedDeriv m
        (fun u : ℝ ↦ torusHeatFlow1D f t (torusQuotient 1 fun _ ↦ u)) =
        fun u ↦ torusHeatFlow1D (torusIterDeriv m f) t (torusQuotient 1 fun _ ↦ u) :=
      funext fun u ↦ by rw [← torusIterDeriv_torusQuotient, ih hf]
    rw [hrew]
    have hd := hasDerivAt_torusHeatFlow1D_space (torusIterDeriv_contDiff hf m) t (torusLift x 0)
    rw [hd.deriv]
    congr 1
    exact funext fun y ↦ by
      have hy : y = torusQuotient 1 fun _ ↦ torusLift y 0 := by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simpa only [torusQuotient_apply] using
          congrFun (torusQuotient_torusLift y).symm (0 : Fin 1)
      rw [hy, torusIterDeriv_torusQuotient, torusIterDeriv_torusQuotient, iteratedDeriv_one]
      have hf' : (fun u : ℝ ↦ torusIterDeriv m f (torusQuotient 1 fun _ ↦ u)) =
          iteratedDeriv m (fun u : ℝ ↦ f (torusQuotient 1 fun _ ↦ u)) :=
        funext fun u ↦ torusIterDeriv_torusQuotient m f u
      rw [hf', iteratedDeriv_succ]

/-- Integral form of the linear heat equation for `torusHeatFlow1D`: for smooth $f$ on
$\mathbb{T}^1$ and $a \ge 0$, $\int_0^a P_s (\partial_{xx} f)(x)\,ds = P_a f(x) - f(x)$. -/
theorem integral_torusHeatFlow1D_laplacian {f : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r))
    {a : ℝ} (ha : 0 ≤ a) (x : UnitAddTorus (Fin 1)) :
    ∫ s in (0 : ℝ)..a, torusHeatFlow1D (torusIterDeriv 2 f) s x =
      torusHeatFlow1D f a x - f x := by
  have hf_cont : Continuous f := by
    have hq := (isOpenQuotientMap_torusQuotient 1).isQuotientMap
    exact hq.continuous_iff.mpr (contDiff_torus1D_iff.mpr hf).continuous
  have hf_int : Integrable f volume :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_cont : Continuous (torusIterDeriv 2 f) := torusIterDeriv_continuous hf 2
  have hcont_flow : ContinuousOn (fun s : ℝ ↦ torusHeatFlow1D f s x) (Icc 0 a) :=
    (continuousOn_torusHeatFlow1D hf_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs.1, mem_univ x⟩
  have hcont_lap : ContinuousOn (fun s : ℝ ↦ torusHeatFlow1D (torusIterDeriv 2 f) s x)
      (Icc 0 a) :=
    (continuousOn_torusHeatFlow1D hf2_cont).comp
      (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs.1, mem_univ x⟩
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) a,
      HasDerivAt (fun r : ℝ ↦ torusHeatFlow1D f r x)
        (torusHeatFlow1D (torusIterDeriv 2 f) s x) s := fun s hs ↦ by
    have hd := hasDerivAt_torusHeatFlow1D hf_int hs.1 x
    have hcd_s : ContDiff ℝ ∞ fun r : ℝ ↦ torusHeatFlow1D f s (torusQuotient 1 fun _ ↦ r) :=
      contDiff_torus1D_iff.mp (torusHeatFlow1D_contDiff_space hf_int hs.1)
    rw [torusFunLaplacian_eq_torusIterDeriv_two hcd_s x,
      torusIterDeriv_torusHeatFlow1D hf 2 s x] at hd
    exact hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hcont_flow hderiv
    (hcont_lap.intervalIntegrable_of_Icc ha)
  simpa only [torusHeatFlow1D_of_nonpos f le_rfl x] using hftc

/-- Duhamel convolution operator $(Dg)(t, x) = \int_0^t (P_{t-s} g(s, \cdot))(x)\,ds$ for
$t > 0$, extended by $0$ for $t \le 0$. -/
noncomputable def duhamelStep (g : ℝ × UnitAddTorus (Fin 1) → ℝ)
    (z : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  if z.1 ≤ 0 then 0
  else ∫ s in (0 : ℝ)..z.1, torusHeatFlow1D (fun y ↦ g (s, y)) (z.1 - s) z.2

lemma duhamelStep_of_nonpos (g : ℝ × UnitAddTorus (Fin 1) → ℝ) {t : ℝ} (ht : t ≤ 0)
    (x : UnitAddTorus (Fin 1)) : duhamelStep g (t, x) = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

lemma duhamelStep_of_pos (g : ℝ × UnitAddTorus (Fin 1) → ℝ) {t : ℝ} (ht : 0 < t)
    (x : UnitAddTorus (Fin 1)) :
    duhamelStep g (t, x) =
      ∫ s in (0 : ℝ)..t, torusHeatFlow1D (fun y ↦ g (s, y)) (t - s) x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

lemma duhamelStep_of_nonneg (g : ℝ × UnitAddTorus (Fin 1) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : UnitAddTorus (Fin 1)) :
    duhamelStep g (t, x) =
      ∫ s in (0 : ℝ)..t, torusHeatFlow1D (fun y ↦ g (s, y)) (t - s) x := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [duhamelStep_of_nonpos g le_rfl, intervalIntegral.integral_same]
  · exact duhamelStep_of_pos g hpos x

/-- Joint continuity of $(s, u, x) \mapsto (P_u g(s, \cdot))(x)$ on $[0, \infty)^2 \times
\mathbb{T}^1$ whenever $g$ is continuous on $[0, \infty) \times \mathbb{T}^1$. -/
theorem continuousOn_torusHeatFlow1D_param {g : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hg : ContinuousOn g (Ici (0 : ℝ) ×ˢ univ)) :
    ContinuousOn (fun p : (ℝ × ℝ) × UnitAddTorus (Fin 1) ↦
      torusHeatFlow1D (fun y ↦ g (p.1.1, y)) p.1.2 p.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ) := by
  intro p₀ hp₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := max p₀.1.1 p₀.1.2 + 1
  have hcomp : IsCompact (Icc (0 : ℝ) R ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    isCompact_Icc.prod isCompact_univ
  have huc : UniformContinuousOn g (Icc (0 : ℝ) R ×ˢ univ) :=
    hcomp.uniformContinuousOn_of_continuous (hg.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
  have hcont_t : ContinuousOn (fun p : (ℝ × ℝ) × UnitAddTorus (Fin 1) ↦
      torusHeatFlow1D (fun y ↦ g (p₀.1.1, y)) p.1.2 p.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ) := by
    have hg0 : Continuous fun y : UnitAddTorus (Fin 1) ↦ g (p₀.1.1, y) := by
      have hsub : ContinuousOn (fun y : UnitAddTorus (Fin 1) ↦ g (p₀.1.1, y)) univ :=
        hg.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨hp₀.1.1, mem_univ _⟩
      exact continuousOn_univ.mp hsub
    exact (continuousOn_torusHeatFlow1D hg0).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨hp.1.2, mem_univ p.2⟩
  have hnhds1 : ∀ᶠ p in 𝓝[(Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ] p₀,
      dist (torusHeatFlow1D (fun y ↦ g (p₀.1.1, y)) p.1.2 p.2)
        (torusHeatFlow1D (fun y ↦ g (p₀.1.1, y)) p₀.1.2 p₀.2) < ε / 2 :=
    (Metric.tendsto_nhds.mp (hcont_t p₀ hp₀)) (ε / 2) (half_pos hε)
  have hnhds2 : ∀ᶠ p in 𝓝[(Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ] p₀,
      |p.1.1 - p₀.1.1| < min δ 1 := by
    have hopen : IsOpen {p : (ℝ × ℝ) × UnitAddTorus (Fin 1) |
        |p.1.1 - p₀.1.1| < min δ 1} :=
      isOpen_lt (((continuous_fst.comp continuous_fst).sub continuous_const).abs) continuous_const
    refine nhdsWithin_le_nhds (hopen.mem_nhds ?_)
    simp only [mem_ofPred_eq, sub_self, abs_zero]
    exact lt_min hδ zero_lt_one
  filter_upwards [hnhds1, hnhds2, self_mem_nhdsWithin] with p h1 h2 hp
  have hsub_le : ∀ y : UnitAddTorus (Fin 1), |g (p.1.1, y) - g (p₀.1.1, y)| ≤ ε / 2 := fun y ↦ by
    have hp_mem : (p.1.1, y) ∈ Icc (0 : ℝ) R ×ˢ (univ : Set (UnitAddTorus (Fin 1))) := by
      refine ⟨⟨hp.1.1, ?_⟩, mem_univ y⟩
      have : p.1.1 - p₀.1.1 < 1 := ((le_abs_self _).trans_lt h2).trans_le (min_le_right _ _)
      have : p₀.1.1 ≤ max p₀.1.1 p₀.1.2 := le_max_left _ _
      dsimp only [R]; linarith
    have hp₀_mem : (p₀.1.1, y) ∈ Icc (0 : ℝ) R ×ˢ (univ : Set (UnitAddTorus (Fin 1))) :=
      ⟨⟨hp₀.1.1, by have : p₀.1.1 ≤ max p₀.1.1 p₀.1.2 := le_max_left _ _; dsimp only [R]; linarith⟩,
        mem_univ y⟩
    have hdist : dist (p.1.1, y) (p₀.1.1, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact h2.trans_le (min_le_left _ _)
    exact (Real.dist_eq _ _ ▸ (hδ_uc _ hp_mem _ hp₀_mem hdist)).le
  have hgp : Integrable (fun y ↦ g (p.1.1, y)) volume := by
    have hc : Continuous fun y ↦ g (p.1.1, y) :=
      continuousOn_univ.mp
        (hg.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨hp.1.1, mem_univ _⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgp₀ : Integrable (fun y ↦ g (p₀.1.1, y)) volume := by
    have hc : Continuous fun y ↦ g (p₀.1.1, y) :=
      continuousOn_univ.mp
        (hg.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨hp₀.1.1, mem_univ _⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_eq : torusHeatFlow1D (fun y ↦ g (p.1.1, y)) p.1.2 p.2 -
      torusHeatFlow1D (fun y ↦ g (p₀.1.1, y)) p.1.2 p.2 =
      torusHeatFlow1D (fun y ↦ g (p.1.1, y) - g (p₀.1.1, y)) p.1.2 p.2 := by
    have hadd := torusHeatFlow1D_add (hgp.sub hgp₀) hgp₀ p.1.2 p.2
    rw [sub_add_cancel] at hadd
    change torusHeatFlow1D (fun y ↦ g (p.1.1, y)) p.1.2 p.2 =
      torusHeatFlow1D (fun y ↦ g (p.1.1, y) - g (p₀.1.1, y)) p.1.2 p.2 +
        torusHeatFlow1D (fun y ↦ g (p₀.1.1, y)) p.1.2 p.2 at hadd
    linarith
  have hdiff_le : |torusHeatFlow1D (fun y ↦ g (p.1.1, y)) p.1.2 p.2 -
      torusHeatFlow1D (fun y ↦ g (p₀.1.1, y)) p.1.2 p.2| ≤ ε / 2 := by
    rw [hdiff_eq]
    exact abs_torusHeatFlow1D_le (hgp.sub hgp₀) hsub_le p.1.2 p.2
  rw [Real.dist_eq] at h1 ⊢
  calc |torusHeatFlow1D (fun y ↦ g (p.1.1, y)) p.1.2 p.2 -
        torusHeatFlow1D (fun y ↦ g (p₀.1.1, y)) p₀.1.2 p₀.2|
      ≤ |torusHeatFlow1D (fun y ↦ g (p.1.1, y)) p.1.2 p.2 -
          torusHeatFlow1D (fun y ↦ g (p₀.1.1, y)) p.1.2 p.2| +
        |torusHeatFlow1D (fun y ↦ g (p₀.1.1, y)) p.1.2 p.2 -
          torusHeatFlow1D (fun y ↦ g (p₀.1.1, y)) p₀.1.2 p₀.2| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff_le h1
    _ = ε := add_halves ε

/-- Joint continuity of `duhamelStep g` on $[0, \infty) \times \mathbb{T}^1$ whenever $g$ is
continuous on $[0, \infty) \times \mathbb{T}^1$. -/
theorem continuousOn_duhamelStep {g : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hg : ContinuousOn g (Ici (0 : ℝ) ×ˢ univ)) :
    ContinuousOn (duhamelStep g) (Ici (0 : ℝ) ×ˢ univ) := by
  intro z₀ hz₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := z₀.1 + 1
  have hR_nn : 0 ≤ R := by have h0 : 0 ≤ z₀.1 := hz₀.1; dsimp only [R]; linarith
  have hcomp : IsCompact (Icc (0 : ℝ) R ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (hg.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, hR_nn⟩, mem_univ 0⟩)
  have huc : UniformContinuousOn g (Icc (0 : ℝ) R ×ˢ univ) :=
    hcomp.uniformContinuousOn_of_continuous (hg.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at huc
  let η : ℝ := ε / (2 * (R + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := huc η hη
  let δ : ℝ := min (min δ₁ 1) (ε / (2 * (M + 1)))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ zero_lt_one) (div_pos hε (by linarith))
  have hnhds : Metric.ball z₀ δ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz_ball hz_mem
  have hz_dist : max (dist z.1 z₀.1) (dist z.2 z₀.2) < δ := by
    rw [← Prod.dist_eq]
    exact Metric.mem_ball.mp hz_ball
  have hdt : |z.1 - z₀.1| < δ := by
    have h1 : dist z.1 z₀.1 < δ := (le_max_left _ _).trans_lt hz_dist
    rwa [Real.dist_eq] at h1
  have hdx : dist z.2 z₀.2 < δ := (le_max_right _ _).trans_lt hz_dist
  have hz_leR : z.1 ≤ R := by
    have : z.1 - z₀.1 < 1 :=
      ((le_abs_self _).trans_lt hdt).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hsub_cov : ∀ (t : ℝ) (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)),
      duhamelStep g (t, x) =
        ∫ u in (0 : ℝ)..t, torusHeatFlow1D (fun y ↦ g (t - u, y)) u x := fun t ht x ↦ by
    rw [duhamelStep_of_nonneg g ht x]
    simpa only [sub_zero, sub_self, sub_sub_cancel] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
        (fun s ↦ torusHeatFlow1D (fun y ↦ g (s, y)) (t - s) x) t).symm
  rw [Real.dist_eq, hsub_cov z.1 hz_mem.1 z.2, hsub_cov z₀.1 hz₀.1 z₀.2]
  have hint_fn : ∀ (t : ℝ) (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)),
      ContinuousOn (fun u : ℝ ↦ torusHeatFlow1D (fun y ↦ g (t - u, y)) u x) (Icc 0 t) :=
    fun t _ x ↦ (continuousOn_torusHeatFlow1D_param hg).comp
      (((continuous_const.sub continuous_id).prodMk continuous_id).prodMk
        continuous_const).continuousOn
      fun u hu ↦ ⟨⟨mem_Ici.mpr (show 0 ≤ t - u by linarith [hu.2]), mem_Ici.mpr hu.1⟩,
        mem_univ x⟩
  let m : ℝ := min z.1 z₀.1
  have hm_nn : 0 ≤ m := le_min hz_mem.1 hz₀.1
  have hm_z : m ≤ z.1 := min_le_left _ _
  have hm_z₀ : m ≤ z₀.1 := min_le_right _ _
  have hsplit_z : ∫ u in (0 : ℝ)..z.1, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2 =
      (∫ u in (0 : ℝ)..m, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2) +
        ∫ u in m..z.1, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hint_fn z.1 hz_mem.1 z.2).mono (Icc_subset_Icc_right hm_z)
        |>.intervalIntegrable_of_Icc hm_nn)
      ((hint_fn z.1 hz_mem.1 z.2).mono (Icc_subset_Icc_left hm_nn)
        |>.intervalIntegrable_of_Icc hm_z)).symm
  have hsplit_z₀ : ∫ u in (0 : ℝ)..z₀.1, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2 =
      (∫ u in (0 : ℝ)..m, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2) +
        ∫ u in m..z₀.1, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hint_fn z₀.1 hz₀.1 z₀.2).mono (Icc_subset_Icc_right hm_z₀)
        |>.intervalIntegrable_of_Icc hm_nn)
      ((hint_fn z₀.1 hz₀.1 z₀.2).mono (Icc_subset_Icc_left hm_nn)
        |>.intervalIntegrable_of_Icc hm_z₀)).symm
  have hbound_flow : ∀ (t : ℝ) (ht : 0 ≤ t) (htR : t ≤ R) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t)
      (x : UnitAddTorus (Fin 1)), |torusHeatFlow1D (fun y ↦ g (t - u, y)) u x| ≤ M := by
    intro t _ htR u hu x
    have hcont_y : Continuous fun y ↦ g (t - u, y) :=
      continuousOn_univ.mp
        (hg.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨mem_Ici.mpr (by linarith [hu.2]), mem_univ _⟩)
    refine abs_torusHeatFlow1D_le
      (hcont_y.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun y ↦ ?_) u x
    simpa only [Real.norm_eq_abs] using hM (t - u, y)
      ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, mem_univ y⟩
  have hmain_diff : |∫ u in (0 : ℝ)..m,
      (torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2 -
        torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2)| ≤ m * η := by
    have hle : ∀ u ∈ Ioc (0 : ℝ) m,
        ‖torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2 -
          torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2‖ ≤ η := fun u hu ↦ by
      rw [Real.norm_eq_abs, torusHeatFlow1D_eq_integral_add _ hu.1 z.2,
        torusHeatFlow1D_eq_integral_add _ hu.1 z₀.2]
      have hK_cont : Continuous (torusHeatKernel1D u) := continuous_torusHeatKernel1D hu.1
      have hI1 : Integrable (fun w ↦ torusHeatKernel1D u w * g (z.1 - u, z.2 + w)) volume := by
        have hc : Continuous fun w ↦ g (z.1 - u, z.2 + w) :=
          continuousOn_univ.mp
            (hg.comp (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
              fun _ _ ↦ ⟨mem_Ici.mpr (by linarith [hu.2, hm_z]), mem_univ _⟩)
        exact (hK_cont.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun w ↦ torusHeatKernel1D u w * g (z₀.1 - u, z₀.2 + w)) volume := by
        have hc : Continuous fun w ↦ g (z₀.1 - u, z₀.2 + w) :=
          continuousOn_univ.mp
            (hg.comp (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
              fun _ _ ↦ ⟨mem_Ici.mpr (by linarith [hu.2, hm_z₀]), mem_univ _⟩)
        exact (hK_cont.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hI1 hI2]
      refine (abs_integral_le_integral_abs).trans ?_
      have hpt : ∀ w : UnitAddTorus (Fin 1),
          |torusHeatKernel1D u w * g (z.1 - u, z.2 + w) -
            torusHeatKernel1D u w * g (z₀.1 - u, z₀.2 + w)| ≤
            torusHeatKernel1D u w * η := fun w ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg (torusHeatKernel1D_nonneg u w)]
        refine mul_le_mul_of_nonneg_left ?_ (torusHeatKernel1D_nonneg u w)
        have hm1 : (z.1 - u, z.2 + w) ∈ Icc (0 : ℝ) R ×ˢ (univ : Set (UnitAddTorus (Fin 1))) :=
          ⟨⟨by linarith [hu.2, hm_z], by linarith [hu.1, hz_leR]⟩, mem_univ _⟩
        have hm2 : (z₀.1 - u, z₀.2 + w) ∈ Icc (0 : ℝ) R ×ˢ (univ : Set (UnitAddTorus (Fin 1))) :=
          ⟨⟨by linarith [hu.2, hm_z₀], by linarith [hu.1]⟩, mem_univ _⟩
        have hd : dist (z.1 - u, z.2 + w) (z₀.1 - u, z₀.2 + w) < δ₁ := by
          rw [Prod.dist_eq, dist_add_right, Real.dist_eq, show z.1 - u - (z₀.1 - u) = z.1 - z₀.1 by
            ring]
          exact max_lt (hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
            (hdx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        exact (Real.dist_eq _ _ ▸ (hδ₁_uc _ hm1 _ hm2 hd)).le
      have hK_int : Integrable (torusHeatKernel1D u) volume :=
        hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ∫ w, |torusHeatKernel1D u w * g (z.1 - u, z.2 + w) -
              torusHeatKernel1D u w * g (z₀.1 - u, z₀.2 + w)|
          ≤ ∫ w, torusHeatKernel1D u w * η :=
            integral_mono (hI1.sub hI2).abs (hK_int.mul_const η) hpt
        _ = (∫ w, torusHeatKernel1D u w) * η := integral_mul_const η _
        _ = η := by rw [integral_torusHeatKernel1D hu.1, one_mul]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := m)
      (C := η) (fun u hu ↦ hle u (by rwa [uIoc_of_le hm_nn] at hu))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_nn), sub_zero] at hnorm
    linarith
  have htail : |∫ u in m..z.1, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2| +
      |∫ u in m..z₀.1, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2| ≤
      M * |z.1 - z₀.1| := by
    have h1 : |∫ u in m..z.1, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2| ≤
        M * (z.1 - m) := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := z.1) (C := M)
        (fun u hu ↦ by
          rw [uIoc_of_le hm_z] at hu
          rw [Real.norm_eq_abs]
          exact hbound_flow z.1 hz_mem.1 hz_leR u ⟨hm_nn.trans hu.1.le, hu.2⟩ z.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_z)] at hn
      linarith
    have h2 : |∫ u in m..z₀.1, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2| ≤
        M * (z₀.1 - m) := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := z₀.1) (C := M)
        (fun u hu ↦ by
          rw [uIoc_of_le hm_z₀] at hu
          rw [Real.norm_eq_abs]
          exact hbound_flow z₀.1 hz₀.1 (by linarith) u ⟨hm_nn.trans hu.1.le, hu.2⟩ z₀.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_z₀)] at hn
      linarith
    have hsum_m : (z.1 - m) + (z₀.1 - m) = |z.1 - z₀.1| := by
      dsimp only [m]
      rcases le_total z.1 z₀.1 with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    nlinarith
  have hsub_int : (∫ u in (0 : ℝ)..m, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2) -
      (∫ u in (0 : ℝ)..m, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2) =
      ∫ u in (0 : ℝ)..m, (torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2 -
        torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2) :=
    (intervalIntegral.integral_sub
      ((hint_fn z.1 hz_mem.1 z.2).mono (Icc_subset_Icc_right hm_z)
        |>.intervalIntegrable_of_Icc hm_nn)
      ((hint_fn z₀.1 hz₀.1 z₀.2).mono (Icc_subset_Icc_right hm_z₀)
        |>.intervalIntegrable_of_Icc hm_nn)).symm
  rw [hsplit_z, hsplit_z₀]
  have hcalc : ((∫ u in (0 : ℝ)..m, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2) +
        ∫ u in m..z.1, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2) -
      ((∫ u in (0 : ℝ)..m, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2) +
        ∫ u in m..z₀.1, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2) =
      ((∫ u in (0 : ℝ)..m, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2) -
        ∫ u in (0 : ℝ)..m, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2) +
      ((∫ u in m..z.1, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2) -
        ∫ u in m..z₀.1, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2) := by ring
  rw [hcalc]
  have h1 : |((∫ u in (0 : ℝ)..m, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2) -
        ∫ u in (0 : ℝ)..m, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2) +
      ((∫ u in m..z.1, torusHeatFlow1D (fun y ↦ g (z.1 - u, y)) u z.2) -
        ∫ u in m..z₀.1, torusHeatFlow1D (fun y ↦ g (z₀.1 - u, y)) u z₀.2)| ≤
      m * η + M * |z.1 - z₀.1| := by
    refine (abs_add_le _ _).trans (add_le_add (hsub_int ▸ hmain_diff) ?_)
    exact (abs_sub _ _).trans htail
  have hm_lt : m * η < ε / 2 := by
    have hm_le : m ≤ R := hm_z₀.trans (by linarith)
    have hR1 : 0 < R + 1 := by linarith [hz₀.1]
    have hlt : m < R + 1 := by linarith
    calc m * η < (R + 1) * η := mul_lt_mul_of_pos_right hlt hη
      _ = ε / 2 := by dsimp only [η]; field_simp [hR1.ne']
  have hM_lt : M * |z.1 - z₀.1| < ε / 2 := by
    have hlt : |z.1 - z₀.1| < ε / (2 * (M + 1)) := hdt.trans_le (min_le_right _ _)
    have hM1 : 0 < M + 1 := by linarith
    calc M * |z.1 - z₀.1| ≤ (M + 1) * |z.1 - z₀.1| := by nlinarith [abs_nonneg (z.1 - z₀.1)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hlt hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  linarith

/-- Integral-bound estimate on `duhamelStep g`: if $|g(s, y)| \le B(s)$ on $[0, t] \times
\mathbb{T}^1$, then $|(Dg)(t, x)| \le \int_0^t B(s)\,ds$. -/
theorem abs_duhamelStep_le_integral {g : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hg : ContinuousOn g (Ici (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 ≤ t) {B : ℝ → ℝ} (hB_int : IntervalIntegrable B volume 0 t)
    (hbound : ∀ s ∈ Icc (0 : ℝ) t, ∀ y : UnitAddTorus (Fin 1), |g (s, y)| ≤ B s)
    (x : UnitAddTorus (Fin 1)) :
    |duhamelStep g (t, x)| ≤ ∫ s in (0 : ℝ)..t, B s := by
  rw [duhamelStep_of_nonneg g ht x]
  have hcont : ContinuousOn (fun s : ℝ ↦ torusHeatFlow1D (fun y ↦ g (s, y)) (t - s) x) (Icc 0 t) :=
    (continuousOn_torusHeatFlow1D_param hg).comp
      ((continuous_id.prodMk (continuous_const.sub continuous_id)).prodMk
        continuous_const).continuousOn
      fun s hs ↦ ⟨⟨mem_Ici.mpr hs.1, mem_Ici.mpr (show 0 ≤ t - s by linarith [hs.2])⟩, mem_univ x⟩
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
  refine intervalIntegral.integral_mono_on ht (hcont.abs.intervalIntegrable_of_Icc ht) hB_int
    fun s hs ↦ ?_
  have hc_y : Continuous fun y ↦ g (s, y) :=
    continuousOn_univ.mp
      (hg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨mem_Ici.mpr hs.1, mem_univ _⟩)
  exact abs_torusHeatFlow1D_le
    (hc_y.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hbound s hs) (t - s) x

/-- Uniform constant bound on `duhamelStep g`: if $|g| \le M$ on $[0, t] \times \mathbb{T}^1$, then
$|(Dg)(t, x)| \le M t$. -/
theorem abs_duhamelStep_le {g : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hg : ContinuousOn g (Ici (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 ≤ t) {M : ℝ}
    (hbound : ∀ s ∈ Icc (0 : ℝ) t, ∀ y : UnitAddTorus (Fin 1), |g (s, y)| ≤ M)
    (x : UnitAddTorus (Fin 1)) :
    |duhamelStep g (t, x)| ≤ M * t := by
  have h := abs_duhamelStep_le_integral hg ht intervalIntegrable_const hbound x
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h

private lemma torusIterDeriv_succ_eq (f : UnitAddTorus (Fin 1) → ℝ) (m : ℕ)
    (x : UnitAddTorus (Fin 1)) :
    torusIterDeriv (m + 1) f x = torusIterDeriv 1 (torusIterDeriv m f) x := by
  have hx : x = torusQuotient 1 fun _ ↦ torusLift x 0 := by
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simpa only [torusQuotient_apply] using congrFun (torusQuotient_torusLift x).symm (0 : Fin 1)
  rw [hx, torusIterDeriv_torusQuotient, torusIterDeriv_torusQuotient, iteratedDeriv_one]
  have hrew : (fun u : ℝ ↦ torusIterDeriv m f (torusQuotient 1 fun _ ↦ u)) =
      iteratedDeriv m (fun u : ℝ ↦ f (torusQuotient 1 fun _ ↦ u)) :=
    funext fun u ↦ torusIterDeriv_torusQuotient m f u
  rw [hrew, iteratedDeriv_succ]

private lemma hasDerivAt_duhamelStep_space {g : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hg_smooth : ∀ s : ℝ, 0 ≤ s →
      ContDiff ℝ ∞ fun r : ℝ ↦ g (s, torusQuotient 1 fun _ ↦ r))
    (hg0 : ContinuousOn g (Ici (0 : ℝ) ×ˢ univ))
    (hg1 : ContinuousOn
      (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv 1 (fun y ↦ g (z.1, y)) z.2)
      (Ici (0 : ℝ) ×ˢ univ))
    (t r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ duhamelStep g (t, torusQuotient 1 fun _ ↦ u))
      (duhamelStep (fun z ↦ torusIterDeriv 1 (fun y ↦ g (z.1, y)) z.2)
        (t, torusQuotient 1 fun _ ↦ r)) r := by
  by_cases ht : t ≤ 0
  · have hrew : (fun u : ℝ ↦ duhamelStep g (t, torusQuotient 1 fun _ ↦ u)) = fun _ ↦ 0 :=
      funext fun u ↦ duhamelStep_of_nonpos g ht _
    rw [hrew, duhamelStep_of_nonpos _ ht]
    exact hasDerivAt_const r 0
  · have htp : 0 < t := not_le.mp ht
    let g₁ : ℝ × UnitAddTorus (Fin 1) → ℝ :=
      fun z ↦ torusIterDeriv 1 (fun y ↦ g (z.1, y)) z.2
    have hrew : (fun u : ℝ ↦ duhamelStep g (t, torusQuotient 1 fun _ ↦ u)) =
        fun u ↦ ∫ s in Ioc (0 : ℝ) t,
          torusHeatFlow1D (fun y ↦ g (s, y)) (t - s) (torusQuotient 1 fun _ ↦ u) :=
      funext fun u ↦ by
        rw [duhamelStep_of_pos g htp, intervalIntegral.integral_of_le htp.le]
    rw [hrew, duhamelStep_of_pos g₁ htp, intervalIntegral.integral_of_le htp.le]
    have hcomp : IsCompact (Icc (0 : ℝ) t ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn
      (hg1.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
    have hcont_F : ∀ u : ℝ, ContinuousOn
        (fun s : ℝ ↦ torusHeatFlow1D (fun y ↦ g (s, y)) (t - s) (torusQuotient 1 fun _ ↦ u))
        (Icc 0 t) := fun u ↦
      (continuousOn_torusHeatFlow1D_param hg0).comp
        ((continuous_id.prodMk (continuous_const.sub continuous_id)).prodMk
          continuous_const).continuousOn
        fun s hs ↦ ⟨⟨mem_Ici.mpr hs.1, mem_Ici.mpr (show 0 ≤ t - s by linarith [hs.2])⟩,
          mem_univ _⟩
    have hcont_F' : ContinuousOn
        (fun s : ℝ ↦ torusHeatFlow1D (fun y ↦ g₁ (s, y)) (t - s) (torusQuotient 1 fun _ ↦ r))
        (Icc 0 t) :=
      (continuousOn_torusHeatFlow1D_param hg1).comp
        ((continuous_id.prodMk (continuous_const.sub continuous_id)).prodMk
          continuous_const).continuousOn
        fun s hs ↦ ⟨⟨mem_Ici.mpr hs.1, mem_Ici.mpr (show 0 ≤ t - s by linarith [hs.2])⟩,
          mem_univ _⟩
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc (0 : ℝ) t)) (x₀ := r)
      (F := fun u s ↦ torusHeatFlow1D (fun y ↦ g (s, y)) (t - s) (torusQuotient 1 fun _ ↦ u))
      (F' := fun u s ↦ torusHeatFlow1D (fun y ↦ g₁ (s, y)) (t - s) (torusQuotient 1 fun _ ↦ u))
      (bound := fun _ ↦ M₁) (s := univ) univ_mem
      (.of_forall fun u ↦
        ((hcont_F u).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hcont_F r).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hcont_F'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs u _ ↦ by
        rw [Real.norm_eq_abs]
        have hc_y : Continuous fun y ↦ g₁ (s, y) :=
          continuousOn_univ.mp
            (hg1.comp (continuous_const.prodMk continuous_id).continuousOn
              fun _ _ ↦ ⟨mem_Ici.mpr hs.1.le, mem_univ _⟩)
        refine abs_torusHeatFlow1D_le
          (hc_y.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (fun y ↦ ?_) (t - s) _
        simpa only [Real.norm_eq_abs] using hM₁ (s, y) ⟨⟨hs.1.le, hs.2⟩, mem_univ y⟩))
      (integrableOn_const measure_Ioc_lt_top.ne)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs u _ ↦
        hasDerivAt_torusHeatFlow1D_space (hg_smooth s hs.1.le) (t - s) u))
    exact hmain.2

/-- Spatial derivatives commute with `duhamelStep` on spatially smooth space-time fields. -/
theorem torusIterDeriv_duhamelStep {g : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hg_smooth : ∀ s : ℝ, 0 ≤ s →
      ContDiff ℝ ∞ fun r : ℝ ↦ g (s, torusQuotient 1 fun _ ↦ r))
    (hg_cont : ∀ m : ℕ, ContinuousOn
      (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv m (fun y ↦ g (z.1, y)) z.2)
      (Ici (0 : ℝ) ×ˢ univ))
    (m : ℕ) (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    torusIterDeriv m (fun y ↦ duhamelStep g (t, y)) x =
      duhamelStep (fun z ↦ torusIterDeriv m (fun y ↦ g (z.1, y)) z.2) (t, x) := by
  induction m generalizing x with
  | zero =>
    rw [torusIterDeriv_zero]
    have hfun : (fun z : ℝ × UnitAddTorus (Fin 1) ↦
        torusIterDeriv 0 (fun y ↦ g (z.1, y)) z.2) = g :=
      funext fun z ↦ torusIterDeriv_zero (fun y ↦ g (z.1, y)) z.2
    rw [hfun]
  | succ m ih =>
    have hx : x = torusQuotient 1 fun _ ↦ torusLift x 0 := by
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simpa only [torusQuotient_apply] using congrFun (torusQuotient_torusLift x).symm (0 : Fin 1)
    rw [hx, torusIterDeriv_torusQuotient, iteratedDeriv_succ]
    let gm : ℝ × UnitAddTorus (Fin 1) → ℝ :=
      fun z ↦ torusIterDeriv m (fun y ↦ g (z.1, y)) z.2
    have hrew : iteratedDeriv m
        (fun u : ℝ ↦ duhamelStep g (t, torusQuotient 1 fun _ ↦ u)) =
        fun u ↦ duhamelStep gm (t, torusQuotient 1 fun _ ↦ u) :=
      funext fun u ↦ by
        rw [← torusIterDeriv_torusQuotient m (fun y ↦ duhamelStep g (t, y)) u, ih]
    rw [hrew]
    have hgm_smooth : ∀ s : ℝ, 0 ≤ s →
        ContDiff ℝ ∞ fun r : ℝ ↦ gm (s, torusQuotient 1 fun _ ↦ r) := fun s hs ↦ by
      dsimp only [gm]
      exact torusIterDeriv_contDiff (hg_smooth s hs) m
    have hgm1_eq : (fun z : ℝ × UnitAddTorus (Fin 1) ↦
        torusIterDeriv 1 (fun y ↦ gm (z.1, y)) z.2) =
        fun z ↦ torusIterDeriv (m + 1) (fun y ↦ g (z.1, y)) z.2 :=
      funext fun z ↦ (torusIterDeriv_succ_eq (fun y ↦ g (z.1, y)) m z.2).symm
    have hgm1_cont : ContinuousOn
        (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv 1 (fun y ↦ gm (z.1, y)) z.2)
        (Ici (0 : ℝ) ×ˢ univ) := by
      rw [hgm1_eq]; exact hg_cont (m + 1)
    have hd := hasDerivAt_duhamelStep_space hgm_smooth (hg_cont m) hgm1_cont t (torusLift x 0)
    rw [hd.deriv, hgm1_eq]

/-- For spatially smooth $g$ with jointly continuous spatial derivatives on $[0, \infty) \times
\mathbb{T}^1$, `duhamelStep g (t, ·)` is spatially $C^\infty$ for every $t \in \mathbb{R}$. -/
theorem contDiff_duhamelStep_space {g : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hg_smooth : ∀ s : ℝ, 0 ≤ s →
      ContDiff ℝ ∞ fun r : ℝ ↦ g (s, torusQuotient 1 fun _ ↦ r))
    (hg_cont : ∀ m : ℕ, ContinuousOn
      (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv m (fun y ↦ g (z.1, y)) z.2)
      (Ici (0 : ℝ) ×ˢ univ))
    (t : ℝ) :
    ContDiff ℝ ∞ fun r : ℝ ↦ duhamelStep g (t, torusQuotient 1 fun _ ↦ r) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  let gm : ℝ × UnitAddTorus (Fin 1) → ℝ := fun z ↦ torusIterDeriv m (fun y ↦ g (z.1, y)) z.2
  have hrew : iteratedDeriv m (fun r : ℝ ↦ duhamelStep g (t, torusQuotient 1 fun _ ↦ r)) =
      fun r ↦ duhamelStep gm (t, torusQuotient 1 fun _ ↦ r) :=
    funext fun r ↦ by
      rw [← torusIterDeriv_torusQuotient m (fun y ↦ duhamelStep g (t, y)) r,
        torusIterDeriv_duhamelStep hg_smooth hg_cont]
  rw [hrew]
  have hgm_smooth : ∀ s : ℝ, 0 ≤ s →
      ContDiff ℝ ∞ fun r : ℝ ↦ gm (s, torusQuotient 1 fun _ ↦ r) := fun s hs ↦ by
    dsimp only [gm]
    exact torusIterDeriv_contDiff (hg_smooth s hs) m
  have hgm1_eq : (fun z : ℝ × UnitAddTorus (Fin 1) ↦
      torusIterDeriv 1 (fun y ↦ gm (z.1, y)) z.2) =
      fun z ↦ torusIterDeriv (m + 1) (fun y ↦ g (z.1, y)) z.2 :=
    funext fun z ↦ (torusIterDeriv_succ_eq (fun y ↦ g (z.1, y)) m z.2).symm
  have hgm1_cont : ContinuousOn
      (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv 1 (fun y ↦ gm (z.1, y)) z.2)
      (Ici (0 : ℝ) ×ˢ univ) := by
    rw [hgm1_eq]; exact hg_cont (m + 1)
  intro r
  exact (hasDerivAt_duhamelStep_space hgm_smooth (hg_cont m) hgm1_cont t r).differentiableAt

/-- Fubini swap on the simplex $0 \le r \le s \le t$ for a globally continuous kernel $F(s, r)$. -/
theorem integral_triangle_swap {F : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF : Continuous (Function.uncurry F)) :
    ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, F s r =
      ∫ r in (0 : ℝ)..t, ∫ s in r..t, F s r := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hF.continuousOn.mono (subset_univ _) : ContinuousOn (Function.uncurry F)
        (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t))
  have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, ht⟩, ⟨le_rfl, ht⟩⟩)
  let μt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
  have hμt_fin : IsFiniteMeasure μt :=
    ⟨by dsimp only [μt]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hF_int : Integrable (Function.uncurry fun s r ↦ S.indicator (Function.uncurry F) (s, r))
      (μt.prod μt) := by
    refine Integrable.of_bound (hF.measurable.indicator hS_meas).aestronglyMeasurable M ?_
    have hae : ∀ᵐ p ∂(μt.prod μt), p ∈ Ioc (0 : ℝ) t ×ˢ Ioc (0 : ℝ) t := by
      dsimp only [μt]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with p hp
    by_cases hpS : p ∈ S
    · rw [Function.uncurry_apply_pair, Set.indicator_of_mem hpS]
      exact hM p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    · rw [Function.uncurry_apply_pair, Set.indicator_of_notMem hpS, norm_zero]
      exact hMnn
  have hswap := integral_integral_swap hF_int
  have hlhs : ∫ s in Ioc (0 : ℝ) t, ∫ r in Ioc (0 : ℝ) t, S.indicator (Function.uncurry F) (s, r) =
      ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, F s r := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hslice : (fun r : ℝ ↦ S.indicator (Function.uncurry F) (s, r)) =
        (Iic s).indicator (F s) := funext fun r ↦ by
      by_cases hr : r ≤ s
      · rw [Set.indicator_of_mem (show (s, r) ∈ S from hr),
          Set.indicator_of_mem (show r ∈ Iic s from hr), Function.uncurry_apply_pair]
      · rw [Set.indicator_of_notMem (show (s, r) ∉ S from hr),
          Set.indicator_of_notMem (show r ∉ Iic s from hr)]
    rw [hslice, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hs.2,
      intervalIntegral.integral_of_le hs.1.le]
  have hrhs : ∫ r in Ioc (0 : ℝ) t, ∫ s in Ioc (0 : ℝ) t, S.indicator (Function.uncurry F) (s, r) =
      ∫ r in (0 : ℝ)..t, ∫ s in r..t, F s r := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hslice : (fun s : ℝ ↦ S.indicator (Function.uncurry F) (s, r)) =
        (Ici r).indicator (fun s ↦ F s r) := funext fun s ↦ by
      by_cases hs : r ≤ s
      · rw [Set.indicator_of_mem (show (s, r) ∈ S from hs),
          Set.indicator_of_mem (show s ∈ Ici r from hs), Function.uncurry_apply_pair]
      · rw [Set.indicator_of_notMem (show (s, r) ∉ S from hs),
          Set.indicator_of_notMem (show s ∉ Ici r from hs)]
    have hinter : Ioc (0 : ℝ) t ∩ Ici r = Icc r t := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, hst⟩, hrs⟩ ↦ ⟨hrs, hst⟩, fun ⟨hrs, hst⟩ ↦ ⟨⟨hr.1.trans_le hrs, hst⟩, hrs⟩⟩
    rw [hslice, setIntegral_indicator measurableSet_Ici, hinter,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le hr.2]
  rw [← hlhs, ← hrhs]
  exact hswap

/-- Integral PDE identity for the Duhamel operator: for spatially smooth $g$ with jointly
continuous derivatives on $[0, \infty) \times \mathbb{T}^1$ and $t \ge 0$,
$(Dg)(t, x) = \int_0^t (\partial_{xx} (Dg)(s, x) + g(s, x))\,ds$. -/
theorem duhamelStep_integral_pde {g : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hg_smooth : ∀ s : ℝ, 0 ≤ s →
      ContDiff ℝ ∞ fun r : ℝ ↦ g (s, torusQuotient 1 fun _ ↦ r))
    (hg_cont : ∀ m : ℕ, ContinuousOn
      (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv m (fun y ↦ g (z.1, y)) z.2)
      (Ici (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    duhamelStep g (t, x) =
      ∫ s in (0 : ℝ)..t,
        (torusIterDeriv 2 (fun y ↦ duhamelStep g (s, y)) x + g (s, x)) := by
  have hg0 : ContinuousOn g (Ici (0 : ℝ) ×ˢ univ) := by
    have heq : (fun z : ℝ × UnitAddTorus (Fin 1) ↦
        torusIterDeriv 0 (fun y ↦ g (z.1, y)) z.2) = g :=
      funext fun z ↦ torusIterDeriv_zero (fun y ↦ g (z.1, y)) z.2
    rw [← heq]; exact hg_cont 0
  let g₂ : ℝ × UnitAddTorus (Fin 1) → ℝ := fun z ↦ torusIterDeriv 2 (fun y ↦ g (z.1, y)) z.2
  let F : ℝ → ℝ → ℝ := fun s r ↦
    torusHeatFlow1D (fun y ↦ g₂ (max 0 r, y)) (max 0 (s - r)) x
  have hF_cont : Continuous (Function.uncurry F) := by
    have hmap : Continuous fun p : ℝ × ℝ ↦ ((max 0 p.2, max 0 (p.1 - p.2)), x) :=
      ((continuous_const.max continuous_snd).prodMk
        (continuous_const.max (continuous_fst.sub continuous_snd))).prodMk continuous_const
    have hcomp := (continuousOn_torusHeatFlow1D_param (g := g₂) (hg_cont 2)).comp
      (hmap.continuousOn (s := univ)) fun p _ ↦ ⟨⟨mem_Ici.mpr (le_max_left 0 p.2),
        mem_Ici.mpr (le_max_left 0 (p.1 - p.2))⟩, mem_univ x⟩
    exact continuousOn_univ.mp hcomp
  have hswap := integral_triangle_swap ht hF_cont
  have hlhs : ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, F s r =
      ∫ s in (0 : ℝ)..t, torusIterDeriv 2 (fun y ↦ duhamelStep g (s, y)) x := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [torusIterDeriv_duhamelStep hg_smooth hg_cont 2 s x, duhamelStep_of_nonneg _ hs.1 x]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr
    dsimp only [F, g₂]
    rw [max_eq_right hr.1, max_eq_right (sub_nonneg.mpr hr.2)]
  have hrhs : ∫ r in (0 : ℝ)..t, ∫ s in r..t, F s r =
      duhamelStep g (t, x) - ∫ s in (0 : ℝ)..t, g (s, x) := by
    have hinner : ∫ r in (0 : ℝ)..t, ∫ s in r..t, F s r =
        ∫ r in (0 : ℝ)..t, (torusHeatFlow1D (fun y ↦ g (r, y)) (t - r) x - g (r, x)) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht] at hr
      have hcongr : ∫ s in r..t, F s r =
          ∫ s in r..t, torusHeatFlow1D (torusIterDeriv 2 fun y ↦ g (r, y)) (s - r) x := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.2] at hs
        dsimp only [F, g₂]
        rw [max_eq_right hr.1, max_eq_right (sub_nonneg.mpr hs.1)]
      rw [hcongr]
      have hshift := intervalIntegral.integral_comp_sub_right
        (a := r) (b := t) (fun u ↦ torusHeatFlow1D (torusIterDeriv 2 fun y ↦ g (r, y)) u x) r
      rw [sub_self] at hshift
      rw [hshift]
      exact integral_torusHeatFlow1D_laplacian (hg_smooth r hr.1) (sub_nonneg.mpr hr.2) x
    rw [hinner]
    have hcont1 : ContinuousOn (fun r : ℝ ↦ torusHeatFlow1D (fun y ↦ g (r, y)) (t - r) x)
        (Icc 0 t) :=
      (continuousOn_torusHeatFlow1D_param hg0).comp
        ((continuous_id.prodMk (continuous_const.sub continuous_id)).prodMk
          continuous_const).continuousOn
        fun r hr ↦ ⟨⟨mem_Ici.mpr hr.1, mem_Ici.mpr (show 0 ≤ t - r by linarith [hr.2])⟩,
          mem_univ x⟩
    have hcont2 : ContinuousOn (fun r : ℝ ↦ g (r, x)) (Icc 0 t) :=
      hg0.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨mem_Ici.mpr hr.1, mem_univ x⟩
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable_of_Icc ht)
      (hcont2.intervalIntegrable_of_Icc ht), ← duhamelStep_of_nonneg g ht x]
  have heq : ∫ s in (0 : ℝ)..t, torusIterDeriv 2 (fun y ↦ duhamelStep g (s, y)) x =
      duhamelStep g (t, x) - ∫ s in (0 : ℝ)..t, g (s, x) := by
    rw [← hlhs, ← hrhs]; exact hswap
  have hcont_d2 : ContinuousOn (fun s : ℝ ↦ torusIterDeriv 2 (fun y ↦ duhamelStep g (s, y)) x)
      (Icc 0 t) := by
    have hrew : (fun s : ℝ ↦ torusIterDeriv 2 (fun y ↦ duhamelStep g (s, y)) x) =
        fun s ↦ duhamelStep (fun z ↦ torusIterDeriv 2 (fun y ↦ g (z.1, y)) z.2) (s, x) :=
      funext fun s ↦ torusIterDeriv_duhamelStep hg_smooth hg_cont 2 s x
    rw [hrew]
    exact (continuousOn_duhamelStep (hg_cont 2)).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨mem_Ici.mpr hs.1, mem_univ x⟩
  have hcont_g : ContinuousOn (fun s : ℝ ↦ g (s, x)) (Icc 0 t) :=
    hg0.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨mem_Ici.mpr hs.1, mem_univ x⟩
  rw [intervalIntegral.integral_add (hcont_d2.intervalIntegrable_of_Icc ht)
    (hcont_g.intervalIntegrable_of_Icc ht), heq]
  ring

end DuhamelAndPicard

end ProbabilityTheory

