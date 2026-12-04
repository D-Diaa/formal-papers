/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BonnetMyers
public import PaperLib.Geometry.Riemannian.ParallelTransport
public import PaperLib.Geometry.Riemannian.SecondVariation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric

/-!
# Toponogov's Hinge Comparison Theorem for `K ≥ 1`

This module under standard Lean axioms proves Toponogov's global hinge comparison theorem for
complete boundaryless
smooth Riemannian manifolds of dimension `n ≥ 2` with sectional curvature `K ≥ 1`: for every
unit-speed minimizing geodesic hinge `(γ, σ)` starting at `x` with lengths `a, b` and endpoints
`p = γ(a)`, `q = σ(b)`, the spherical law of cosines holds in the comparison direction

`cos a * cos b + sin a * sin b * ⟪u, v⟫ ≤ cos (dist p q)`.

The proof uses a `κ ∈ (0, 1)` regularization of the Bonnet–Myers diameter bound `dist ≤ π` so that
`0 ≤ √κ * dist ≤ √κ * π < π`, avoiding the conjugate-point singularity at distance `π`. For each
`κ ∈ (0, 1)`, the comparison defect `w(s) = cos(√κ * dist(p, σ(s))) - h₀(s)` vanishes at `0`,
admits a smooth lower support at `0` with vanishing derivative via the first variation of energy,
and admits at every interior point `s₀ ∈ (0, b)` a smooth lower support `ψ` satisfying
`ψ''(0) + κ ψ(0) ≥ 0` via the second variation of energy along a minimizing geodesic from `p` to
`σ(s₀)` (and directly `u ↦ cos(√κ u)` when `p = σ(s₀)`). A 1D Sturm–Liouville barrier maximum
principle then yields `0 ≤ w(b)`, and letting `κ → 1⁻` concludes the theorem.

## Main declarations

* `TauCeti.Manifold.toponogov_hinge_cos_le_riemannianExp`: Toponogov's hinge comparison theorem for
  minimizing radial geodesics `exp_x (t • u)` and `exp_x (s • v)`.
* `TauCeti.Manifold.toponogov_hinge_cos_le_of_isGeodesicCurveOnFrom`: Toponogov's hinge comparison
  theorem for unit-speed minimizing geodesic segments with prescribed initial data `(x, u)` and
  `(x, v)`.
* `TauCeti.Manifold.toponogov_hinge_cos_le_of_sectionalCurvature_ge_one`: Toponogov's hinge
  comparison theorem for arbitrary unit-speed minimizing geodesic segments `γ` on `[0, a]` and `σ`
  on `[0, b]` starting at `x`.
* `TauCeti.Manifold.exists_hinge_cos_gt_riemannianExp_euclideanSpace`: sharpness witness on flat
  `EuclideanSpace ℝ (Fin 2)` showing the `K ≥ 1` hypothesis cannot be dropped.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. One-dimensional Sturm–Liouville lower-support comparison principle -/

section BarrierODE

private theorem hasDerivAt_nonpos_of_eventually_nonpos_nhdsGT {f : ℝ → ℝ} {d : ℝ}
    (hf0 : f 0 = 0) (hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≤ 0) (hd : HasDerivAt f d 0) :
    d ≤ 0 := by
  have hmax : IsLocalMaxOn f (Ici 0) 0 := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    rw [eventually_nhdsWithin_iff] at hle
    filter_upwards [hle] with s hs hge
    rcases eq_or_lt_of_le (mem_Ici.mp hge) with rfl | hpos
    · exact le_rfl
    · rw [hf0]; exact hs hpos
  exact hmax.hasDerivWithinAt_Ici_nonpos hd.hasDerivWithinAt

private theorem hasDerivAt_sin_affine (μ c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (μ * (t + c))) (μ * Real.cos (μ * (s + c))) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ μ * (t + c)) μ s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).add_const c).const_mul μ
  exact ((Real.hasDerivAt_sin (μ * (s + c))).comp s h1).congr_deriv (mul_comm _ _)

private theorem hasDerivAt_cos_affine (μ c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (μ * (t + c))) (-μ * Real.sin (μ * (s + c))) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ μ * (t + c)) μ s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).add_const c).const_mul μ
  have h2 := (Real.hasDerivAt_cos (μ * (s + c))).comp s h1
  exact h2.congr_deriv (by ring)

private theorem hasDerivAt_sin_mul (μ s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (μ * t)) (μ * Real.cos (μ * s)) s := by
  simpa only [add_zero] using hasDerivAt_sin_affine μ 0 s

private theorem hasDerivAt_cos_mul (μ s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (μ * t)) (-μ * Real.sin (μ * s)) s := by
  simpa only [add_zero] using hasDerivAt_cos_affine μ 0 s

private theorem nonneg_of_lower_support_second_deriv_add_mul_nonneg {κ b : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (hκb : Real.sqrt κ * b < Real.pi) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 b)) (hw0 : w 0 = 0)
    (hsupp0 : ∃ ψ₀ : ℝ → ℝ, ψ₀ 0 = 0 ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ψ₀ s ≤ w s) ∧
      HasDerivAt ψ₀ 0 0)
    (hsupp : ∀ s₀ ∈ Ioo 0 b, ∃ (ψ : ℝ → ℝ) (d₁ d₂ : ℝ),
      ψ 0 = w s₀ ∧ (∀ᶠ u in 𝓝 (0 : ℝ), ψ u ≤ w (s₀ + u)) ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ u) ∧
      HasDerivAt ψ d₁ 0 ∧ HasDerivAt (deriv ψ) d₂ 0 ∧ 0 ≤ d₂ + κ * ψ 0) :
    0 ≤ w b := by
  set α := Real.sqrt κ
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hκ
  have hα_sq : α ^ 2 = κ := Real.sq_sqrt hκ.le
  have hsin_pos : 0 < Real.sin (α * b) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos hb) hκb
  set μ := (α + Real.pi / b) / 2
  have hα_lt_div : α < Real.pi / b := (lt_div_iff₀ hb).mpr hκb
  have hα_lt_μ : α < μ := by dsimp only [μ]; linarith
  have hμ_pos : 0 < μ := hα_pos.trans hα_lt_μ
  have hμb_lt : μ * b < Real.pi := by
    have hμ_lt : μ < Real.pi / b := by dsimp only [μ]; linarith
    exact (lt_div_iff₀ hb).mp hμ_lt
  set κ₁ := μ ^ 2
  have hκ_lt_κ₁ : κ < κ₁ := by
    rw [← hα_sq]; exact sq_lt_sq' (by linarith) hα_lt_μ
  let v : ℝ → ℝ := fun s ↦ (w b / Real.sin (α * b)) * Real.sin (α * s)
  let g : ℝ → ℝ := fun s ↦ Real.cos (μ * (s - b / 2))
  have hg_pos : ∀ s ∈ Icc 0 b, 0 < g s := fun s hs ↦ by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : -(b / 2) ≤ s - b / 2 := by linarith [hs.1]
      nlinarith [mul_le_mul_of_nonneg_left this hμ_pos.le]
    · have : s - b / 2 ≤ b / 2 := by linarith [hs.2]
      nlinarith [mul_le_mul_of_nonneg_left this hμ_pos.le]
  have hv0 : v 0 = 0 := by simp [v]
  have hvb : v b = w b := by
    dsimp only [v]; exact div_mul_cancel₀ (w b) hsin_pos.ne'
  have hv_le : ∀ s ∈ Icc 0 b, w s ≤ v s := by
    let q : ℝ → ℝ := fun s ↦ (w s - v s) / g s
    have hq_cont : ContinuousOn q (Icc 0 b) := by
      have hv_cont : Continuous v := by fun_prop
      have hg_cont : Continuous g := by fun_prop
      exact (hw_cont.sub hv_cont.continuousOn).div hg_cont.continuousOn
        fun s hs ↦ (hg_pos s hs).ne'
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.le) hq_cont
    have hq_nonpos : q s₀ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set c := q s₀
      have hs₀_ne0 : s₀ ≠ 0 := by
        intro h
        have hc0 : c = 0 := by dsimp only [c, q]; rw [h, hw0, hv0, sub_self, zero_div]
        linarith
      have hs₀_neb : s₀ ≠ b := by
        intro h
        have hc0 : c = 0 := by dsimp only [c, q]; rw [h, hvb, sub_self, zero_div]
        linarith
      have hs₀_ioo : s₀ ∈ Ioo 0 b :=
        ⟨lt_of_le_of_ne hs₀_mem.1 hs₀_ne0.symm, lt_of_le_of_ne hs₀_mem.2 hs₀_neb⟩
      obtain ⟨ψ, d₁, d₂, hψ0, hψ_le, hψ_diff, hψ_d1, hψ_d2, hψ_ineq⟩ := hsupp s₀ hs₀_ioo
      have hw_le_bar : ∀ s ∈ Icc 0 b, w s ≤ v s + c * g s := fun s hs ↦ by
        have hqs : q s ≤ c := hs₀_max hs
        have hmul := (div_le_iff₀ (hg_pos s hs)).mp hqs
        linarith
      have hw_eq_bar : w s₀ = v s₀ + c * g s₀ := by
        have : (w s₀ - v s₀) / g s₀ = c := rfl
        have hmul := (div_eq_iff (hg_pos s₀ hs₀_mem).ne').mp this
        linarith
      let Φ : ℝ → ℝ := fun u ↦ ψ u - v (s₀ + u) - c * g (s₀ + u)
      have hΦ0 : Φ 0 = 0 := by dsimp only [Φ]; rw [hψ0, add_zero, hw_eq_bar]; ring
      have hΦ_max : IsLocalMax Φ 0 := by
        rw [IsLocalMax, IsMaxFilter]
        have hmem_ev : ∀ᶠ u in 𝓝 (0 : ℝ), s₀ + u ∈ Icc 0 b := by
          have hcont : ContinuousAt (fun u : ℝ ↦ s₀ + u) 0 :=
            (continuous_const.add continuous_id).continuousAt
          have hmem : Icc 0 b ∈ 𝓝 ((fun u : ℝ ↦ s₀ + u) 0) := by
            simpa only [add_zero] using Icc_mem_nhds hs₀_ioo.1 hs₀_ioo.2
          exact hcont.eventually hmem
        filter_upwards [hψ_le, hmem_ev] with u hu hmem
        rw [hΦ0]
        linarith [hw_le_bar (s₀ + u) hmem]
      have hv_d1 : ∀ u : ℝ, HasDerivAt (fun t ↦ v (s₀ + t))
          ((w b / Real.sin (α * b)) * (α * Real.cos (α * (u + s₀)))) u := fun u ↦ by
        have h1 : (fun t ↦ v (s₀ + t)) =
            fun t ↦ (w b / Real.sin (α * b)) * Real.sin (α * (t + s₀)) := by
          funext t; dsimp only [v]; ring_nf
        rw [h1]
        exact (hasDerivAt_sin_affine α s₀ u).const_mul (w b / Real.sin (α * b))
      have hg_d1 : ∀ u : ℝ, HasDerivAt (fun t ↦ g (s₀ + t))
          (-μ * Real.sin (μ * (u + (s₀ - b / 2)))) u := fun u ↦ by
        have h1 : (fun t ↦ g (s₀ + t)) = fun t ↦ Real.cos (μ * (t + (s₀ - b / 2))) := by
          funext t; dsimp only [g]; ring_nf
        rw [h1]
        exact hasDerivAt_cos_affine μ (s₀ - b / 2) u
      have hΦ_d1_ev : deriv Φ =ᶠ[𝓝 (0 : ℝ)] fun u ↦
          deriv ψ u - (w b / Real.sin (α * b)) * (α * Real.cos (α * (u + s₀))) -
            c * (-μ * Real.sin (μ * (u + (s₀ - b / 2)))) := by
        filter_upwards [hψ_diff] with u hu
        exact ((hu.hasDerivAt.sub (hv_d1 u)).sub ((hg_d1 u).const_mul c)).deriv
      have hv_d2 : HasDerivAt
          (fun u ↦ (w b / Real.sin (α * b)) * (α * Real.cos (α * (u + s₀))))
          (-κ * v s₀) 0 := by
        have h1 := ((hasDerivAt_cos_affine α s₀ 0).const_mul α).const_mul
          (w b / Real.sin (α * b))
        refine h1.congr_deriv ?_
        dsimp only [v]; rw [zero_add, ← hα_sq]; ring
      have hg_d2 : HasDerivAt
          (fun u ↦ c * (-μ * Real.sin (μ * (u + (s₀ - b / 2))))) (-c * κ₁ * g s₀) 0 := by
        have h1 := ((hasDerivAt_sin_affine μ (s₀ - b / 2) 0).const_mul (-μ)).const_mul c
        refine h1.congr_deriv ?_
        dsimp only [g, κ₁]; rw [zero_add]; ring
      have hΦ_d2 : HasDerivAt (deriv Φ) (d₂ - (-κ * v s₀) - (-c * κ₁ * g s₀)) 0 :=
        ((hψ_d2.sub hv_d2).sub hg_d2).congr_of_eventuallyEq hΦ_d1_ev
      have hΦ_cont : ContinuousAt Φ 0 :=
        ((hψ_d1.continuousAt.sub (hv_d1 0).continuousAt).sub
          ((hg_d1 0).continuousAt.const_mul c))
      have hnonpos : deriv (deriv Φ) 0 ≤ 0 :=
        TauCeti.deriv_deriv_nonpos_of_isLocalMax hΦ_cont hΦ_max
      rw [hΦ_d2.deriv] at hnonpos
      have hid : d₂ - (-κ * v s₀) - (-c * κ₁ * g s₀) =
          (d₂ + κ * ψ 0) + c * (κ₁ - κ) * g s₀ := by
        rw [hψ0, hw_eq_bar]; ring
      have hgt : 0 < c * (κ₁ - κ) * g s₀ :=
        mul_pos (mul_pos hpos (sub_pos.mpr hκ_lt_κ₁)) (hg_pos s₀ hs₀_mem)
      linarith
    intro s hs
    have hqs : q s ≤ 0 := (hs₀_max hs).trans hq_nonpos
    have hmul := (div_le_iff₀ (hg_pos s hs)).mp hqs
    linarith
  obtain ⟨ψ₀, hψ₀0, hψ₀_le, hψ₀_d⟩ := hsupp0
  let L : ℝ → ℝ := fun s ↦ ψ₀ s - v s
  have hL0 : L 0 = 0 := by dsimp only [L]; rw [hψ₀0, hv0, sub_zero]
  have hL_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), L s ≤ 0 := by
    have hioo : Ioo 0 b ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hb
    filter_upwards [hψ₀_le, hioo] with s hs hs_mem
    dsimp only [L]
    linarith [hv_le s (Ioo_subset_Icc_self hs_mem)]
  have hv_d0 : HasDerivAt v ((w b / Real.sin (α * b)) * α) 0 := by
    have h1 := (hasDerivAt_sin_mul α 0).const_mul (w b / Real.sin (α * b))
    refine h1.congr_deriv ?_
    rw [mul_zero, Real.cos_zero, mul_one]
  have hL_d : HasDerivAt L (0 - (w b / Real.sin (α * b)) * α) 0 := hψ₀_d.sub hv_d0
  have hd_le : 0 - (w b / Real.sin (α * b)) * α ≤ 0 :=
    hasDerivAt_nonpos_of_eventually_nonpos_nhdsGT hL0 hL_le hL_d
  have hdiv_nn : 0 ≤ w b / Real.sin (α * b) := by
    have h1 : 0 ≤ (w b / Real.sin (α * b)) * α := by linarith
    exact nonneg_of_mul_nonneg_left h1 hα_pos
  exact (div_nonneg_iff.mp hdiv_nn).resolve_right (fun h ↦ hsin_pos.not_ge h.2) |>.1

end BarrierODE

/-! ### 2. Riemannian variational support functions -/

section BasicHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem inner_eq_of_totalSpace_eq [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x y : M} {u₁ u₂ : TangentSpace I x} {v₁ v₂ : TangentSpace I y}
    (h₁ : TotalSpace.mk' E x u₁ = TotalSpace.mk' E y v₁)
    (h₂ : TotalSpace.mk' E x u₂ = TotalSpace.mk' E y v₂) :
    inner ℝ u₁ u₂ = inner ℝ v₁ v₂ := by
  have hxy : x = y := congrArg TotalSpace.proj h₁
  subst hxy
  rw [TotalSpace.mk_inj.mp h₁, TotalSpace.mk_inj.mp h₂]

private theorem totalSpace_smul_tangentSpaceCast {x y : M} (hxy : x = y)
    (s : ℝ) (v : TangentSpace I x) :
    TotalSpace.mk' E y (s • tangentSpaceCast I x y v) = TotalSpace.mk' E x (s • v) := by
  subst hxy; rfl

private theorem hasDerivAt_energy_exponentialVariation_geodesic [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} (hγ : IsGeodesicCurve I γ)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t))) (a b : ℝ) :
    HasDerivAt (fun s ↦ energy I (exponentialVariation I γ V s) a b)
      (inner ℝ (V b) (curveVelocity I γ b) - inner ℝ (V a) (curveVelocity I γ a)) 0 := by
  have hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2
      (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.1 z.2) (0, t) := fun t _ ↦
    (contMDiffAt_exponentialVariation_zero γ V (hV t)).of_le (by simp)
  have h := hasDerivAt_energy hF
  have hacc : ∀ t,
      acceleration (leviCivitaConnection I M) (exponentialVariation I γ V 0) t = 0 := fun t ↦ by
    rw [exponentialVariation_zero]
    exact (isGeodesicCurve_iff.mp hγ).2 t
  have hint : (∫ t in a..b, inner ℝ (variationField I (exponentialVariation I γ V) t)
      (acceleration (leviCivitaConnection I M) (exponentialVariation I γ V 0) t)) = 0 := by
    simp only [hacc, inner_zero_right, intervalIntegral.integral_zero]
  refine h.congr_deriv ?_
  rw [hint, sub_zero, exponentialVariation_zero, variationField_exponentialVariation,
    variationField_exponentialVariation]

end BasicHelpers

section MetricHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem dist_le_sqrt_two_mul_energy_of_contMDiff {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {L : ℝ} (hL : 0 ≤ L) :
    dist (c 0) (c L) ≤ Real.sqrt (2 * L * energy I c 0 L) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hc1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c univ := (hc.of_le (by simp)).contMDiffOn
  have hle : ENNReal.ofReal (dist (c 0) (c L)) ≤
      ENNReal.ofReal (Real.sqrt (2 * L * energy I c 0 L)) :=
    calc ENNReal.ofReal (dist (c 0) (c L))
        = edist (c 0) (c L) := (edist_dist _ _).symm
      _ ≤ pathELength I c 0 L :=
          IsRiemannianManifold.edist_le_pathELength (hc1.mono (subset_univ _)) hL
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * (L - 0) * energy I c 0 L)) :=
          hc1.pathELength_le_ofReal_sqrt_energy (subset_univ _)
      _ = ENNReal.ofReal (Real.sqrt (2 * L * energy I c 0 L)) := by rw [sub_zero]
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hle

end MetricHelpers

section VariationalSupport

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem dist_le_pi_of_sectionalCurvature_ge_one
    (hn : 2 ≤ Module.finrank ℝ E)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    (p q : M) :
    dist p q ≤ Real.pi := by
  have hRic : ∀ (y : M) (v : TangentSpace I y),
      ((Module.finrank ℝ E : ℝ) - 1) * 1 * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor y v v := fun y v ↦
    (leviCivitaConnection I M).le_ricciTensor_of_le_sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (hK y) v
  have h := dist_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge hn zero_lt_one hRic p q
  rwa [Real.sqrt_one, div_one] at h

private theorem geodesicInterval_eq_univ_of_completeSpace (p : M) (v : TangentSpace I p) :
    geodesicInterval I M p v = univ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace (I := I) p,
    preimage_univ]

private theorem isGeodesicCurve_maximalGeodesic_of_completeSpace (p : M) (v : TangentSpace I p) :
    IsGeodesicCurve I (maximalGeodesic I M p v) := by
  have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) p v
  exact isGeodesicCurveOn_univ.mp
    (hJ ▸ (isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn)

private theorem norm_curveVelocity_maximalGeodesic_of_completeSpace (p : M) (v : TangentSpace I p)
    (t : ℝ) : ‖curveVelocity I (maximalGeodesic I M p v) t‖ = ‖v‖ := by
  have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) p v
  have h := norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v) (hJ ▸ mem_univ t)
  rwa [hJ, curveVelocityWithin_univ] at h

private theorem curveVelocity_maximalGeodesic_zero_of_completeSpace (p : M) (v : TangentSpace I p) :
    TotalSpace.mk' E (maximalGeodesic I M p v 0) (curveVelocity I (maximalGeodesic I M p v) 0) =
      TotalSpace.mk' E p v := by
  have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) p v
  have hinit := (isGeodesicCurveOnFrom_maximalGeodesic (I := I) p v).initial_eq
  rwa [hJ, curveVelocityWithin_univ] at hinit

private theorem energy_unit_speed_maximalGeodesic (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {L : ℝ} : energy I (maximalGeodesic I M p v) 0 L = L / 2 := by
  rw [energy_def]
  have h : (fun t ↦ ‖curveVelocity I (maximalGeodesic I M p v) t‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext t; rw [norm_curveVelocity_maximalGeodesic_of_completeSpace, hv, one_pow]
  rw [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

private theorem contMDiff_exponentialVariation_of_completeSpace {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.1 z.2) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  intro z
  exact contMDiffAt_exponentialVariation γ V (hV z.2)
    (by rw [expDomain_eq_univ_of_completeSpace (I := I)]; exact mem_univ _)

private theorem exists_lower_support_at_zero {x : M} {u v : TangentSpace I x} {a κ : ℝ}
    (hu : ‖u‖ = 1) (ha : 0 < a) (hκ : 0 < κ) (hκa : Real.sqrt κ * a < Real.pi) :
    ∃ ψ₀ : ℝ → ℝ, ψ₀ 0 = 0 ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ),
        ψ₀ s ≤ Real.cos (Real.sqrt κ * dist (riemannianExp I M x (a • u))
          (riemannianExp I M x (s • v))) -
          (Real.cos (Real.sqrt κ * a) * Real.cos (Real.sqrt κ * s) +
            Real.sin (Real.sqrt κ * a) * Real.sin (Real.sqrt κ * s) * inner ℝ u v)) ∧
      HasDerivAt ψ₀ 0 0 := by
  let γ := maximalGeodesic I M x u
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_maximalGeodesic_of_completeSpace x u
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  let v₀ : TangentSpace I (γ 0) := tangentSpaceCast I x (γ 0) v
  obtain ⟨P, hP0, hP_smooth, _, _⟩ := hγ_geo.exists_parallelSection_univ 0 v₀
  let V₀ : ∀ t, TangentSpace I (γ t) := fun t ↦ (1 - t / a) • P t
  have hV₀_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V₀ t)) :=
    ((contDiff_const.sub (contDiff_id.div_const a)).contMDiff).smul_totalSpace hP_smooth
  let F₀ := exponentialVariation I γ V₀
  have hF₀_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F₀ z.1 z.2) :=
    contMDiff_exponentialVariation_of_completeSpace hV₀_smooth
  have hF₀_left : ∀ s : ℝ, F₀ s 0 = riemannianExp I M x (s • v) := fun s ↦ by
    change exponentialVariation I γ V₀ s 0 = riemannianExp I M x (s • v)
    rw [exponentialVariation_apply]
    dsimp only [V₀]
    rw [zero_div, sub_zero, one_smul, hP0]
    exact congrArg (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2)
      (totalSpace_smul_tangentSpaceCast hγ0.symm s v)
  have hF₀_right : ∀ s : ℝ, F₀ s a = riemannianExp I M x (a • u) := fun s ↦ by
    change exponentialVariation I γ V₀ s a = riemannianExp I M x (a • u)
    rw [exponentialVariation_apply]
    dsimp only [V₀]
    rw [div_self ha.ne', sub_self, zero_smul, smul_zero, riemannianExp_zero]
    exact (riemannianExp_smul x u a).symm
  let E₀ : ℝ → ℝ := fun s ↦ energy I (F₀ s) 0 a
  let G₀ : ℝ → ℝ := fun s ↦ Real.sqrt (2 * a * E₀ s)
  have hE₀0 : E₀ 0 = a / 2 := by
    dsimp only [E₀, F₀]; rw [exponentialVariation_zero]
    exact energy_unit_speed_maximalGeodesic x hu
  have hG₀0 : G₀ 0 = a := by
    dsimp only [G₀]; rw [hE₀0]
    have : 2 * a * (a / 2) = a ^ 2 := by ring
    rw [this, Real.sqrt_sq ha.le]
  have hdist_le : ∀ s : ℝ, dist (riemannianExp I M x (a • u)) (riemannianExp I M x (s • v)) ≤
      G₀ s := fun s ↦ by
    rw [dist_comm, ← hF₀_left s, ← hF₀_right s]
    have hFs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (F₀ s) :=
      hF₀_smooth.comp (contDiff_prodMk_right s).contMDiff
    exact dist_le_sqrt_two_mul_energy_of_contMDiff hFs ha.le
  have hE₀_d : HasDerivAt E₀ (-inner ℝ u v) 0 := by
    have h := hasDerivAt_energy_exponentialVariation_geodesic hγ_geo hV₀_smooth 0 a
    refine h.congr_deriv ?_
    have hVa : V₀ a = 0 := by dsimp only [V₀]; rw [div_self ha.ne', sub_self, zero_smul]
    have hV0 : V₀ 0 = v₀ := by dsimp only [V₀]; rw [zero_div, sub_zero, one_smul, hP0]
    rw [hVa, inner_zero_left, zero_sub, hV0]
    have hvel0 := curveVelocity_maximalGeodesic_zero_of_completeSpace (I := I) x u
    have hinner : inner ℝ v₀ (curveVelocity I γ 0) = inner ℝ v u :=
      inner_eq_of_totalSpace_eq (TotalSpace.ext hγ0 (TauCeti.heq_tangentSpaceCast hγ0.symm v)) hvel0
    rw [hinner, real_inner_comm]
  have hG₀_d : HasDerivAt G₀ (-inner ℝ u v) 0 := by
    have hmul : HasDerivAt (fun s ↦ 2 * a * E₀ s) (2 * a * (-inner ℝ u v)) 0 :=
      hE₀_d.const_mul (2 * a)
    have hne : 2 * a * E₀ 0 ≠ 0 := by rw [hE₀0]; positivity
    have hsq := hmul.sqrt hne
    refine hsq.congr_deriv ?_
    change 2 * a * (-inner ℝ u v) / (2 * G₀ 0) = -inner ℝ u v
    rw [hG₀0]; field_simp
  let α := Real.sqrt κ
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hκ
  let h₀ : ℝ → ℝ := fun s ↦
    Real.cos (α * a) * Real.cos (α * s) + Real.sin (α * a) * Real.sin (α * s) * inner ℝ u v
  let ψ₀ : ℝ → ℝ := fun s ↦ Real.cos (α * G₀ s) - h₀ s
  refine ⟨ψ₀, ?_, ?_, ?_⟩
  · dsimp only [ψ₀, h₀]; rw [hG₀0]; simp
  · have hG₀_lt : ∀ᶠ s in 𝓝 (0 : ℝ), α * G₀ s ≤ Real.pi := by
      have hcont : ContinuousAt (fun s ↦ α * G₀ s) 0 := continuousAt_const.mul hG₀_d.continuousAt
      have hlt : α * G₀ 0 < Real.pi := by rw [hG₀0]; exact hκa
      exact (hcont.eventually (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le
    filter_upwards [nhdsWithin_le_nhds hG₀_lt] with s hs
    dsimp only [ψ₀, h₀]
    have hd_nn : 0 ≤ α * dist (riemannianExp I M x (a • u)) (riemannianExp I M x (s • v)) :=
      mul_nonneg hα_pos.le dist_nonneg
    have hd_le : α * dist (riemannianExp I M x (a • u)) (riemannianExp I M x (s • v)) ≤ α * G₀ s :=
      mul_le_mul_of_nonneg_left (hdist_le s) hα_pos.le
    have hcos_le : Real.cos (α * G₀ s) ≤
        Real.cos (α * dist (riemannianExp I M x (a • u)) (riemannianExp I M x (s • v))) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hd_nn, hd_le.trans hs⟩ ⟨hd_nn.trans hd_le, hs⟩ hd_le
    linarith
  · have hcos_d : HasDerivAt (fun s ↦ Real.cos (α * G₀ s))
        (α * Real.sin (α * a) * inner ℝ u v) 0 := by
      have h1 := (Real.hasDerivAt_cos (α * G₀ 0)).comp (0 : ℝ) (hG₀_d.const_mul α)
      refine h1.congr_deriv ?_
      rw [hG₀0]; ring
    have hh₀_d : HasDerivAt h₀ (α * Real.sin (α * a) * inner ℝ u v) 0 := by
      have hc := (hasDerivAt_cos_mul α 0).const_mul (Real.cos (α * a))
      have hs := ((hasDerivAt_sin_mul α 0).const_mul (Real.sin (α * a))).mul_const (inner ℝ u v)
      refine (hc.add hs).congr_deriv ?_
      rw [mul_zero, Real.sin_zero, Real.cos_zero]; ring
    exact (hcos_d.sub hh₀_d).congr_deriv (sub_self _)

end VariationalSupport

section IndexFormHelper

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem geodesicIndexForm_sin_tan_le
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {η : ℝ → M} (hη : IsGeodesicCurve I η)
    (hη_unit : ∀ t : ℝ, ‖curveVelocity I η t‖ = 1)
    {r₀ κ c : ℝ} (hr₀ : 0 < r₀) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hκr₀ : Real.sqrt κ * r₀ < Real.pi)
    {E_perp : ∀ t, TangentSpace I (η t)}
    (hE_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (E_perp t)))
    (hE_par : ∀ t : ℝ, alongCurve (leviCivitaConnection I M) η E_perp t = 0)
    (hE_orth : ∀ t : ℝ, inner ℝ (E_perp t) (curveVelocity I η t) = 0)
    (hE_norm : ∀ t : ℝ, ‖E_perp t‖ ^ 2 = 1 - c ^ 2) :
    geodesicIndexForm I η
      (fun t ↦ (Real.sin (Real.sqrt κ * t) / Real.sin (Real.sqrt κ * r₀)) • E_perp t +
        ((c / r₀) * t) • curveVelocity I η t)
      (fun t ↦ (Real.sin (Real.sqrt κ * t) / Real.sin (Real.sqrt κ * r₀)) • E_perp t +
        ((c / r₀) * t) • curveVelocity I η t) 0 r₀ ≤
      (Real.sqrt κ * Real.cos (Real.sqrt κ * r₀) / Real.sin (Real.sqrt κ * r₀)) * (1 - c ^ 2) +
        c ^ 2 / r₀ := by
  set α := Real.sqrt κ
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hκ
  have hα_sq : α ^ 2 = κ := Real.sq_sqrt hκ.le
  have hsin_pos : 0 < Real.sin (α * r₀) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos hr₀) hκr₀
  let f : ℝ → ℝ := fun t ↦ Real.sin (α * t) / Real.sin (α * r₀)
  let f' : ℝ → ℝ := fun t ↦ α * Real.cos (α * t) / Real.sin (α * r₀)
  let g : ℝ → ℝ := fun t ↦ (c / r₀) * t
  let T : ∀ t, TangentSpace I (η t) := fun t ↦ curveVelocity I η t
  let V : ∀ t, TangentSpace I (η t) := fun t ↦ f t • E_perp t + g t • T t
  have hT_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (T t)) := by
    have h1 := (isGeodesicCurveOn_univ.mpr hη).contMDiffOn_curveVelocityLiftWithin_infty
    rw [contMDiffOn_univ] at h1
    exact h1.congr fun t ↦ by rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
  have hV_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (V t)) :=
    (((Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id)).div_const _).contMDiff.smul_totalSpace
      hE_smooth).add_sectionAlong
      ((contDiff_const.mul contDiff_id).contMDiff.smul_totalSpace hT_smooth)
  have hf_d : ∀ t, HasDerivAt f (f' t) t := fun t ↦
    (hasDerivAt_sin_mul α t).div_const (Real.sin (α * r₀))
  have hg_d : ∀ t, HasDerivAt g (c / r₀) t := fun t ↦ by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (c / r₀)
  have hcoord : ∀ (W : ∀ t, TangentSpace I (η t)),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (W t)) →
      ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) η W (η t)) t := fun W hW t ↦
    differentiableAt_sectionCoord η W ((hW t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hDV : ∀ t : ℝ, alongCurve (leviCivitaConnection I M) η V t =
      f' t • E_perp t + (c / r₀) • T t := fun t ↦ by
    have h1 := hcoord (fun s ↦ f s • E_perp s)
      (((Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id)).div_const _).contMDiff.smul_totalSpace hE_smooth) t
    have h2 := hcoord (fun s ↦ g s • T s)
      ((contDiff_const.mul contDiff_id).contMDiff.smul_totalSpace hT_smooth) t
    dsimp only [V]
    rw [alongCurve_add (leviCivitaConnection I M) η _ _ h1 h2,
      alongCurve_smul (leviCivitaConnection I M) η E_perp f (hf_d t).differentiableAt
        (hcoord E_perp hE_smooth t),
      alongCurve_smul (leviCivitaConnection I M) η T g (hg_d t).differentiableAt
        (hcoord T hT_smooth t),
      (hf_d t).deriv, (hg_d t).deriv, hE_par t, smul_zero, add_zero]
    have hT_par : alongCurve (leviCivitaConnection I M) η T t = 0 := by
      simpa only [acceleration_def] using (isGeodesicCurve_iff.mp hη).2 t
    rw [hT_par, smul_zero, add_zero]
  have hDV_norm_sq : ∀ t : ℝ, ‖alongCurve (leviCivitaConnection I M) η V t‖ ^ 2 =
      f' t ^ 2 * (1 - c ^ 2) + (c / r₀) ^ 2 := fun t ↦ by
    have horth' : inner ℝ (T t) (E_perp t) = 0 := by
      rw [real_inner_comm]; exact hE_orth t
    rw [hDV t, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hE_norm t, hη_unit t,
      hE_orth t, horth']
    ring
  have hcurv_eq : ∀ t : ℝ,
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (V t) (T t) (T t)) (V t) =
        f t ^ 2 * inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (E_perp t) (T t) (T t))
          (E_perp t) := fun t ↦ by
    have hself : (leviCivitaConnection I M).curvatureTensor (η t) (T t) (T t) (T t) = 0 := by
      rw [(leviCivitaConnection I M).curvatureTensor_self]; simp
    have hskew : inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (E_perp t) (T t) (T t))
        (T t) = 0 := by
      have h := (isMetricCompatible_leviCivitaConnection I (M := M)).inner_curvatureTensor_eq_neg
        (η t) (E_perp t) (T t) (T t) (T t)
      rw [real_inner_comm] at h
      rw [real_inner_comm]; linarith
    dsimp only [V]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hself, smul_zero,
      add_zero, inner_add_right, real_inner_smul_left, real_inner_smul_right, hskew, mul_zero]
    ring
  have hcurv_ge : ∀ t : ℝ,
      κ * (1 - c ^ 2) ≤
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (E_perp t) (T t) (T t))
          (E_perp t) := fun t ↦ by
    have hnum := ((leviCivitaConnection I M).forall_le_sectionalCurvature_fixed_iff
      (isMetricCompatible_leviCivitaConnection I) (η t) (T t) 1).mp
      (fun u huv ↦ hK (η t) u (T t) huv) (E_perp t)
    have hdet : (Matrix.gram ℝ ![E_perp t, T t]).det = 1 - c ^ 2 := by
      rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hE_norm t, hη_unit t, hE_orth t]
      ring
    rw [hdet, one_mul] at hnum
    have hnn : 0 ≤ 1 - c ^ 2 := by rw [← hE_norm t]; exact sq_nonneg _
    nlinarith
  have hpt_le : ∀ t : ℝ,
      inner ℝ (alongCurve (leviCivitaConnection I M) η V t)
          (alongCurve (leviCivitaConnection I M) η V t) -
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (V t) (T t) (T t)) (V t) ≤
        (f' t ^ 2 - κ * f t ^ 2) * (1 - c ^ 2) + (c / r₀) ^ 2 := fun t ↦ by
    rw [real_inner_self_eq_norm_sq, hDV_norm_sq t, hcurv_eq t]
    have h1 := mul_le_mul_of_nonneg_left (hcurv_ge t) (sq_nonneg (f t))
    linarith
  rw [geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
    (hV_smooth.of_le (by simp)).contMDiffOn (hV_smooth.of_le (by simp)).contMDiffOn]
  have hR_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (η t)
        ((leviCivitaConnection I M).curvatureTensor (η t) (V t) (T t) (T t))) univ :=
    contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
      hV_smooth.contMDiffOn hT_smooth.contMDiffOn hT_smooth.contMDiffOn
  have hDV_cont : Continuous (fun t ↦ f' t ^ 2 * (1 - c ^ 2) + (c / r₀) ^ 2) := by
    dsimp only [f']; fun_prop
  have hlhs_int : IntervalIntegrable (fun t ↦
      inner ℝ (alongCurve (leviCivitaConnection I M) η V t)
          (alongCurve (leviCivitaConnection I M) η V t) -
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (V t) (T t) (T t)) (V t))
      volume 0 r₀ := by
    have h1 : ContinuousOn (fun t ↦
        inner ℝ (alongCurve (leviCivitaConnection I M) η V t)
          (alongCurve (leviCivitaConnection I M) η V t)) (Icc 0 r₀) :=
      hDV_cont.continuousOn.congr fun t _ ↦ by
        rw [real_inner_self_eq_norm_sq, hDV_norm_sq t]
    have h2 : ContinuousOn (fun t ↦
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (V t) (T t) (T t)) (V t))
        (Icc 0 r₀) :=
      (continuousOn_inner_sectionAlong hR_smooth.continuousOn
        hV_smooth.continuous.continuousOn).mono (subset_univ _)
    exact (h1.sub h2).intervalIntegrable_of_Icc hr₀.le
  have hrhs_int : IntervalIntegrable
      (fun t ↦ (f' t ^ 2 - κ * f t ^ 2) * (1 - c ^ 2) + (c / r₀) ^ 2) volume 0 r₀ := by
    dsimp only [f, f']; exact (Continuous.intervalIntegrable (by fun_prop) 0 r₀)
  refine (intervalIntegral.integral_mono_on hr₀.le hlhs_int hrhs_int
    fun t _ ↦ hpt_le t).trans_eq ?_
  have hff'_d : ∀ t : ℝ, HasDerivAt (fun s ↦ f s * f' s) (f' t ^ 2 - κ * f t ^ 2) t := fun t ↦ by
    have hf'_d : HasDerivAt f' (-κ * f t) t := by
      have h2 := ((hasDerivAt_cos_mul α t).const_mul α).div_const (Real.sin (α * r₀))
      refine h2.congr_deriv ?_
      dsimp only [f]; rw [← hα_sq]; ring
    refine ((hf_d t).mul hf'_d).congr_deriv ?_
    ring
  have hint_ff' : ∫ t in (0 : ℝ)..r₀, (f' t ^ 2 - κ * f t ^ 2) =
      α * Real.cos (α * r₀) / Real.sin (α * r₀) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hff'_d t)
      (Continuous.intervalIntegrable (by dsimp only [f, f']; fun_prop) 0 r₀)]
    dsimp only [f, f']
    rw [div_self hsin_pos.ne', one_mul, mul_zero, Real.sin_zero, zero_div, zero_mul, sub_zero]
  have hint1 : IntervalIntegrable (fun t ↦ (f' t ^ 2 - κ * f t ^ 2) * (1 - c ^ 2)) volume 0 r₀ :=
    Continuous.intervalIntegrable (by dsimp only [f, f']; fun_prop) 0 r₀
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (c / r₀) ^ 2) volume 0 r₀ :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    hint_ff', intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hcr : r₀ * (c / r₀) ^ 2 = c ^ 2 / r₀ := by field_simp
  rw [hcr]

end IndexFormHelper

section VariationalSupportInterior

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem exists_lower_support_interior
    (hn : 2 ≤ Module.finrank ℝ E)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x : M} {u v : TangentSpace I x} {a κ : ℝ}
    (hv : ‖v‖ = 1) (hκ : 0 < κ) (hκ1 : κ < 1) (s₀ : ℝ) :
    ∃ (ψ : ℝ → ℝ) (d₁ d₂ : ℝ),
      ψ 0 = Real.cos (Real.sqrt κ * dist (riemannianExp I M x (a • u))
        (riemannianExp I M x (s₀ • v))) ∧
      (∀ᶠ u' in 𝓝 (0 : ℝ), ψ u' ≤ Real.cos (Real.sqrt κ * dist (riemannianExp I M x (a • u))
        (riemannianExp I M x ((s₀ + u') • v)))) ∧
      (∀ᶠ u' in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ u') ∧
      HasDerivAt ψ d₁ 0 ∧ HasDerivAt (deriv ψ) d₂ 0 ∧ 0 ≤ d₂ + κ * ψ 0 := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  set α := Real.sqrt κ
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hκ
  have hα_lt_one : α < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hκ.le hκ1
  have hα_sq : α ^ 2 = κ := Real.sq_sqrt hκ.le
  set p := riemannianExp I M x (a • u)
  let σ := maximalGeodesic I M x v
  have hσ_exp : ∀ t, riemannianExp I M x (t • v) = σ t := fun t ↦ riemannianExp_smul x v t
  simp_rw [hσ_exp]
  by_cases hp : p = σ s₀
  · let ψ : ℝ → ℝ := fun t ↦ Real.cos (α * t)
    have hψ_d1 : ∀ t, HasDerivAt ψ (-α * Real.sin (α * t)) t := fun t ↦ hasDerivAt_cos_mul α t
    have hψ_d2 : HasDerivAt (deriv ψ) (-κ * Real.cos (α * 0)) 0 := by
      have heq : deriv ψ = fun t ↦ -α * Real.sin (α * t) := funext fun t ↦ (hψ_d1 t).deriv
      rw [heq]
      have h2 := (hasDerivAt_sin_mul α 0).const_mul (-α)
      refine h2.congr_deriv ?_; rw [← hα_sq]; ring
    refine ⟨ψ, -α * Real.sin (α * 0), -κ * Real.cos (α * 0), ?_, ?_,
      Eventually.of_forall fun t ↦ (hψ_d1 t).differentiableAt, hψ_d1 0, hψ_d2, ?_⟩
    · simp [ψ, hp]
    · have hball : ∀ᶠ t in 𝓝 (0 : ℝ), α * |t| ≤ Real.pi := by
        have hcont : ContinuousAt (fun t : ℝ ↦ α * |t|) 0 :=
          continuousAt_const.mul continuous_abs.continuousAt
        have h0 : (fun t : ℝ ↦ α * |t|) 0 < Real.pi := by simpa using Real.pi_pos
        exact (hcont.eventually (Iio_mem_nhds h0)).mono fun _ h ↦ h.le
      filter_upwards [hball] with t ht
      have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) x v
      have hσ_add : σ (s₀ + t) = riemannianExp I M (σ s₀) (t • curveVelocity I σ s₀) := by
        rw [riemannianExp_smul]
        have h := maximalGeodesic_add (I := I) (M := M) (p := x) (v := v)
          (hJ ▸ mem_univ s₀) (hJ ▸ mem_univ (s₀ + t))
        simpa only [σ, hJ, curveVelocityWithin_univ] using h
      have hdist_t : dist (σ s₀) (σ (s₀ + t)) ≤ |t| := by
        rw [hσ_add]
        calc dist (σ s₀) (riemannianExp I M (σ s₀) (t • curveVelocity I σ s₀))
            ≤ ‖t • curveVelocity I σ s₀‖ := dist_riemannianExp_le _ _
          _ = |t| := by
              rw [norm_smul, Real.norm_eq_abs,
                norm_curveVelocity_maximalGeodesic_of_completeSpace, hv, mul_one]
      have hle : α * dist p (σ (s₀ + t)) ≤ α * |t| := by
        rw [hp]; exact mul_le_mul_of_nonneg_left hdist_t hα_pos.le
      have hcos := Real.strictAntiOn_cos.antitoneOn
        ⟨mul_nonneg hα_pos.le dist_nonneg, hle.trans ht⟩
        ⟨mul_nonneg hα_pos.le (abs_nonneg t), ht⟩ hle
      have habs_cos : Real.cos (α * |t|) = Real.cos (α * t) := by
        rw [← abs_of_pos hα_pos, ← abs_mul, Real.cos_abs, abs_of_pos hα_pos]
      rwa [habs_cos] at hcos
    · dsimp only [ψ]; linarith
  · set r₀ := dist p (σ s₀)
    have hr₀ : 0 < r₀ := dist_pos.mpr hp
    have hr₀_le : r₀ ≤ Real.pi := dist_le_pi_of_sectionalCurvature_ge_one hn hK p (σ s₀)
    have hαr₀_lt : α * r₀ < Real.pi := by nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (α * r₀) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos hr₀) hαr₀_lt
    obtain ⟨w_init, hw_exp, hw_norm⟩ :=
      exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) p)
        (σ s₀)
    set e_init : TangentSpace I p := r₀⁻¹ • w_init
    have he_unit : ‖e_init‖ = 1 := by
      dsimp only [e_init]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀, hw_norm, inv_mul_cancel₀ hr₀.ne']
    let η := maximalGeodesic I M p e_init
    have hη_geo : IsGeodesicCurve I η := isGeodesicCurve_maximalGeodesic_of_completeSpace p e_init
    have hη_unit : ∀ t, ‖curveVelocity I η t‖ = 1 := fun t ↦
      (norm_curveVelocity_maximalGeodesic_of_completeSpace p e_init t).trans he_unit
    have hη0 : η 0 = p := maximalGeodesic_zero p e_init
    have hηr₀ : η r₀ = σ s₀ := by
      dsimp only [η]
      rw [← riemannianExp_smul, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, hw_exp]
    let ξ_σ : TangentSpace I (σ s₀) := curveVelocity I σ s₀
    have hξσ_unit : ‖ξ_σ‖ = 1 :=
      (norm_curveVelocity_maximalGeodesic_of_completeSpace x v s₀).trans hv
    let ξ : TangentSpace I (η r₀) := tangentSpaceCast I (σ s₀) (η r₀) ξ_σ
    have hξ_unit : ‖ξ‖ = 1 := by
      have h1 : HEq ξ ξ_σ := TauCeti.heq_tangentSpaceCast hηr₀.symm ξ_σ
      have htot : TotalSpace.mk' E (η r₀) ξ = TotalSpace.mk' E (σ s₀) ξ_σ :=
        TotalSpace.ext hηr₀ h1
      simpa only [← hξσ_unit] using congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) htot
    set c := inner ℝ ξ (curveVelocity I η r₀)
    let w_perp : TangentSpace I (η r₀) := ξ - c • curveVelocity I η r₀
    have hw_orth : inner ℝ w_perp (curveVelocity I η r₀) = 0 := by
      dsimp only [w_perp, c]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη_unit r₀,
        one_pow, mul_one, sub_self]
    have hw_norm_sq : ‖w_perp‖ ^ 2 = 1 - c ^ 2 := by
      dsimp only [w_perp, c]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hξ_unit, hη_unit r₀,
        real_inner_comm (curveVelocity I η r₀) ξ]
      ring
    obtain ⟨E_perp, hE_r₀, hE_smooth, hE_par, _⟩ :=
      hη_geo.exists_parallelSection_univ r₀ w_perp
    have hT_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (η t) (curveVelocity I η t)) := by
      have h1 := (isGeodesicCurveOn_univ.mpr hη_geo).contMDiffOn_curveVelocityLiftWithin_infty
      rw [contMDiffOn_univ] at h1
      exact h1.congr fun t ↦ by rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
    have hE_coord :
        ∀ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) η E_perp (η s)) univ s :=
      fun s ↦ (differentiableAt_sectionCoord η E_perp ((hE_smooth s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt
    have hT_coord : ∀ s, DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) η (curveVelocity I η) (η s)) univ s := fun s ↦
      (differentiableAt_sectionCoord η (curveVelocity I η)
        ((hT_smooth s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt
    have hη_mdiff : ∀ s ∈ (univ : Set ℝ), MDifferentiableWithinAt 𝓘(ℝ, ℝ) I η univ s := fun s _ ↦
      ((hη_geo.contMDiff_infty s).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    have hE_orth : ∀ t, inner ℝ (E_perp t) (curveVelocity I η t) = 0 := fun t ↦ by
      have hconst :=
        (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
          isPreconnected_univ hη_mdiff (fun s _ ↦ hE_coord s) (fun s _ ↦ hT_coord s)
          (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hE_par s)
          (fun s _ ↦ by
            rw [alongCurveWithin_univ]
            simpa only [acceleration_def] using (isGeodesicCurve_iff.mp hη_geo).2 s)
          (mem_univ t) (mem_univ r₀)
      rw [hconst, hE_r₀, hw_orth]
    have hE_norm_sq : ∀ t, ‖E_perp t‖ ^ 2 = 1 - c ^ 2 := fun t ↦ by
      have hconst :=
        (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
          isPreconnected_univ hη_mdiff (fun s _ ↦ hE_coord s) (fun s _ ↦ hE_coord s)
          (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hE_par s)
          (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hE_par s)
          (mem_univ t) (mem_univ r₀)
      rw [← real_inner_self_eq_norm_sq, hconst, hE_r₀, real_inner_self_eq_norm_sq, hw_norm_sq]
    let V : ∀ t, TangentSpace I (η t) := fun t ↦
      (Real.sin (α * t) / Real.sin (α * r₀)) • E_perp t + ((c / r₀) * t) • curveVelocity I η t
    have hV_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (V t)) :=
      (((Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id)).div_const _).contMDiff.smul_totalSpace
        hE_smooth).add_sectionAlong
        ((contDiff_const.mul contDiff_id).contMDiff.smul_totalSpace hT_smooth)
    let F := exponentialVariation I η V
    have hF_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) :=
      contMDiff_exponentialVariation_of_completeSpace hV_smooth
    have hV0 : V 0 = 0 := by simp [V]
    have hVr₀ : V r₀ = ξ := by
      dsimp only [V]
      rw [div_self hsin_pos.ne', one_smul, div_mul_cancel₀ c hr₀.ne', hE_r₀]
      dsimp only [w_perp]; abel
    have hF_left : ∀ u' : ℝ, F u' 0 = p := fun u' ↦ by
      change exponentialVariation I η V u' 0 = p
      rw [exponentialVariation_apply, hV0, smul_zero, riemannianExp_zero, hη0]
    have hF_right : ∀ u' : ℝ, F u' r₀ = σ (s₀ + u') := fun u' ↦ by
      change exponentialVariation I η V u' r₀ = σ (s₀ + u')
      rw [exponentialVariation_apply, hVr₀]
      have hexp : riemannianExp I M (η r₀) (u' • ξ) = riemannianExp I M (σ s₀) (u' • ξ_σ) :=
        congrArg (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2)
          (totalSpace_smul_tangentSpaceCast hηr₀.symm u' ξ_σ)
      rw [hexp, riemannianExp_smul]
      have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) x v
      have h := maximalGeodesic_add (I := I) (M := M) (p := x) (v := v)
        (hJ ▸ mem_univ s₀) (hJ ▸ mem_univ (s₀ + u'))
      simpa only [σ, ξ_σ, hJ, curveVelocityWithin_univ] using h.symm
    let E_var : ℝ → ℝ := fun u' ↦ energy I (F u') 0 r₀
    let G : ℝ → ℝ := fun u' ↦ Real.sqrt (2 * r₀ * E_var u')
    have hE0 : E_var 0 = r₀ / 2 := by
      dsimp only [E_var, F]; rw [exponentialVariation_zero]
      exact energy_unit_speed_maximalGeodesic p he_unit
    have hG0 : G 0 = r₀ := by
      dsimp only [G]; rw [hE0]
      have : 2 * r₀ * (r₀ / 2) = r₀ ^ 2 := by ring
      rw [this, Real.sqrt_sq hr₀.le]
    have hdist_le : ∀ u' : ℝ, dist p (σ (s₀ + u')) ≤ G u' := fun u' ↦ by
      rw [← hF_left u', ← hF_right u']
      have hFu : ContMDiff 𝓘(ℝ, ℝ) I ∞ (F u') :=
        hF_smooth.comp (contDiff_prodMk_right u').contMDiff
      exact dist_le_sqrt_two_mul_energy_of_contMDiff hFu hr₀.le
    have hE_d1 : HasDerivAt E_var c 0 := by
      have h := hasDerivAt_energy_exponentialVariation_geodesic hη_geo hV_smooth 0 r₀
      refine h.congr_deriv ?_
      rw [hV0, hVr₀, inner_zero_left, sub_zero]
    have hE_diff_ev : ∀ᶠ u' in 𝓝 (0 : ℝ), DifferentiableAt ℝ E_var u' :=
      eventually_differentiableAt_energy (a := 0) (b := r₀) (u := 0)
        (fun t _ ↦ (hF_smooth (0, t)).of_le (by simp))
    have hE_d2 : HasDerivAt (deriv E_var) (geodesicIndexForm I η V V 0 r₀) 0 :=
      hasDerivAt_deriv_energy_exponentialVariation
        ((isGeodesicCurveOn_univ.mpr hη_geo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _))
        (fun t _ ↦ (hV_smooth t).of_le (by simp))
    set I₀ := geodesicIndexForm I η V V 0 r₀
    have hI₀_le : I₀ ≤ (α * Real.cos (α * r₀) / Real.sin (α * r₀)) * (1 - c ^ 2) + c ^ 2 / r₀ :=
      geodesicIndexForm_sin_tan_le hK hη_geo hη_unit hr₀ hκ hκ1.le hαr₀_lt hE_smooth hE_par
        hE_orth hE_norm_sq
    have hG_pos_ev : ∀ᶠ u' in 𝓝 (0 : ℝ), 0 < 2 * r₀ * E_var u' := by
      have hcont : ContinuousAt (fun u' ↦ 2 * r₀ * E_var u') 0 :=
        continuousAt_const.mul hE_d1.continuousAt
      have h0 : (0 : ℝ) < (fun u' ↦ 2 * r₀ * E_var u') 0 := by
        dsimp only; rw [hE0]; positivity
      exact hcont.eventually (Ioi_mem_nhds h0)
    have hG_d1_ev : ∀ᶠ u' in 𝓝 (0 : ℝ),
        HasDerivAt G (r₀ * deriv E_var u' / G u') u' := by
      filter_upwards [hE_diff_ev, hG_pos_ev] with u' hu' hpos
      have h := (hu'.hasDerivAt.const_mul (2 * r₀)).sqrt hpos.ne'
      refine h.congr_deriv ?_
      change 2 * r₀ * deriv E_var u' / (2 * G u') = r₀ * deriv E_var u' / G u'
      ring
    have hG_d1_0 : HasDerivAt G c 0 := by
      have h := hG_d1_ev.self_of_nhds
      refine h.congr_deriv ?_
      rw [hE_d1.deriv, hG0, mul_div_cancel_left₀ c hr₀.ne']
    have hG_d2 : HasDerivAt (deriv G) (I₀ - c ^ 2 / r₀) 0 := by
      have hnum : HasDerivAt (fun u' ↦ r₀ * deriv E_var u') (r₀ * I₀) 0 :=
        hE_d2.const_mul r₀
      have hdiv := hnum.div hG_d1_0 (by rw [hG0]; exact hr₀.ne')
      have hev : deriv G =ᶠ[𝓝 (0 : ℝ)] fun u' ↦ r₀ * deriv E_var u' / G u' :=
        hG_d1_ev.mono fun _ h ↦ h.deriv
      refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hE_d1.deriv, hG0]; field_simp
    let ψ : ℝ → ℝ := fun u' ↦ Real.cos (α * G u')
    have hψ_d1_ev : ∀ᶠ u' in 𝓝 (0 : ℝ),
        HasDerivAt ψ (-α * Real.sin (α * G u') * deriv G u') u' := by
      filter_upwards [hG_d1_ev] with u' hu'
      have h := (Real.hasDerivAt_cos (α * G u')).comp u' (hu'.const_mul α)
      refine h.congr_deriv ?_
      rw [hu'.deriv]; ring
    have hψ_d2 : HasDerivAt (deriv ψ)
        (-κ * Real.cos (α * r₀) * c ^ 2 - α * Real.sin (α * r₀) * (I₀ - c ^ 2 / r₀)) 0 := by
      have hsin_d : HasDerivAt (fun u' ↦ -α * Real.sin (α * G u'))
          (-κ * Real.cos (α * r₀) * c) 0 := by
        have h := ((Real.hasDerivAt_sin (α * G 0)).comp (0 : ℝ) (hG_d1_0.const_mul α)).const_mul
          (-α)
        refine h.congr_deriv ?_
        rw [hG0, ← hα_sq]; ring
      have hprod := hsin_d.mul hG_d2
      have hev : deriv ψ =ᶠ[𝓝 (0 : ℝ)] fun u' ↦ -α * Real.sin (α * G u') * deriv G u' :=
        hψ_d1_ev.mono fun _ h ↦ h.deriv
      refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hG0, hG_d1_0.deriv]; ring
    refine ⟨ψ, -α * Real.sin (α * G 0) * deriv G 0,
      -κ * Real.cos (α * r₀) * c ^ 2 - α * Real.sin (α * r₀) * (I₀ - c ^ 2 / r₀),
      ?_, ?_, hψ_d1_ev.mono fun _ h ↦ h.differentiableAt, hψ_d1_ev.self_of_nhds, hψ_d2, ?_⟩
    · dsimp only [ψ]; rw [hG0]
    · have hG_lt : ∀ᶠ u' in 𝓝 (0 : ℝ), α * G u' ≤ Real.pi := by
        have hcont : ContinuousAt (fun u' ↦ α * G u') 0 :=
          continuousAt_const.mul hG_d1_0.continuousAt
        have h0 : (fun u' ↦ α * G u') 0 < Real.pi := by dsimp only; rw [hG0]; exact hαr₀_lt
        exact (hcont.eventually (Iio_mem_nhds h0)).mono fun _ h ↦ h.le
      filter_upwards [hG_lt] with u' hu'
      dsimp only [ψ]
      have hd_nn : 0 ≤ α * dist p (σ (s₀ + u')) := mul_nonneg hα_pos.le dist_nonneg
      have hd_le : α * dist p (σ (s₀ + u')) ≤ α * G u' :=
        mul_le_mul_of_nonneg_left (hdist_le u') hα_pos.le
      exact Real.strictAntiOn_cos.antitoneOn ⟨hd_nn, hd_le.trans hu'⟩ ⟨hd_nn.trans hd_le, hu'⟩ hd_le
    · dsimp only [ψ]
      rw [hG0]
      have hI_sub : I₀ - c ^ 2 / r₀ ≤ (α * Real.cos (α * r₀) / Real.sin (α * r₀)) * (1 - c ^ 2) :=
        by linarith
      have hmul : α * Real.sin (α * r₀) * (I₀ - c ^ 2 / r₀) ≤
          α * Real.sin (α * r₀) *
            ((α * Real.cos (α * r₀) / Real.sin (α * r₀)) * (1 - c ^ 2)) :=
        mul_le_mul_of_nonneg_left hI_sub (mul_nonneg hα_pos.le hsin_pos.le)
      have hsimp : α * Real.sin (α * r₀) *
          ((α * Real.cos (α * r₀) / Real.sin (α * r₀)) * (1 - c ^ 2)) =
          κ * Real.cos (α * r₀) * (1 - c ^ 2) := by
        rw [← hα_sq]; field_simp [hsin_pos.ne']
      linarith

private theorem toponogov_hinge_cos_le_riemannianExp_kappa
    (hn : 2 ≤ Module.finrank ℝ E)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x : M} {u v : TangentSpace I x} {a b κ : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ha : 0 < a) (hb : 0 < b)
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hmin_a : dist x (riemannianExp I M x (a • u)) = a)
    (hmin_b : dist x (riemannianExp I M x (b • v)) = b) :
    Real.cos (Real.sqrt κ * a) * Real.cos (Real.sqrt κ * b) +
        Real.sin (Real.sqrt κ * a) * Real.sin (Real.sqrt κ * b) * inner ℝ u v ≤
      Real.cos (Real.sqrt κ *
        dist (riemannianExp I M x (a • u)) (riemannianExp I M x (b • v))) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  set α := Real.sqrt κ
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hκ
  have hα_lt_one : α < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hκ.le hκ1
  have hα_sq : α ^ 2 = κ := Real.sq_sqrt hκ.le
  have ha_le : a ≤ Real.pi := hmin_a ▸ dist_le_pi_of_sectionalCurvature_ge_one hn hK x _
  have hb_le : b ≤ Real.pi := hmin_b ▸ dist_le_pi_of_sectionalCurvature_ge_one hn hK x _
  have hαa_lt : α * a < Real.pi := by nlinarith [Real.pi_pos]
  have hαb_lt : α * b < Real.pi := by nlinarith [Real.pi_pos]
  let h₀ : ℝ → ℝ := fun s ↦
    Real.cos (α * a) * Real.cos (α * s) + Real.sin (α * a) * Real.sin (α * s) * inner ℝ u v
  let φ : ℝ → ℝ := fun s ↦
    Real.cos (α * dist (riemannianExp I M x (a • u)) (riemannianExp I M x (s • v)))
  let w : ℝ → ℝ := fun s ↦ φ s - h₀ s
  have hw_cont : ContinuousOn w (Icc 0 b) := by
    have hexp_cont : Continuous (fun s : ℝ ↦ riemannianExp I M x (s • v)) := by
      have h1 : Continuous (riemannianExp I M x) := by
        rw [← continuousOn_univ, ← expDomain_eq_univ_of_completeSpace (I := I) x]
        exact continuousOn_riemannianExp x
      exact h1.comp (continuous_id.smul continuous_const)
    have hφ_cont : Continuous φ :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.dist hexp_cont))
    have hh₀_cont : Continuous h₀ := by dsimp only [h₀]; fun_prop
    exact (hφ_cont.sub hh₀_cont).continuousOn
  have hw0 : w 0 = 0 := by
    dsimp only [w, φ, h₀]
    rw [zero_smul, riemannianExp_zero, dist_comm, hmin_a]
    simp
  have hsupp0 := exists_lower_support_at_zero (v := v) hu ha hκ hαa_lt
  have hsupp : ∀ s₀ ∈ Ioo 0 b, ∃ (ψ : ℝ → ℝ) (d₁ d₂ : ℝ),
      ψ 0 = w s₀ ∧ (∀ᶠ u' in 𝓝 (0 : ℝ), ψ u' ≤ w (s₀ + u')) ∧
      (∀ᶠ u' in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ u') ∧
      HasDerivAt ψ d₁ 0 ∧ HasDerivAt (deriv ψ) d₂ 0 ∧ 0 ≤ d₂ + κ * ψ 0 := fun s₀ _ ↦ by
    obtain ⟨ψφ, d₁, d₂, h0, hle, hdiff, hd1, hd2, hineq⟩ :=
      exists_lower_support_interior hn hK (u := u) (a := a) hv hκ hκ1 s₀
    let ψ : ℝ → ℝ := fun u' ↦ ψφ u' - h₀ (s₀ + u')
    have hh_shift_d1 : ∀ u', HasDerivAt (fun t ↦ h₀ (s₀ + t))
        (Real.cos (α * a) * (-α * Real.sin (α * (u' + s₀))) +
          Real.sin (α * a) * (α * Real.cos (α * (u' + s₀))) * inner ℝ u v) u' := fun u' ↦ by
      have heq : (fun t ↦ h₀ (s₀ + t)) = fun t ↦
          Real.cos (α * a) * Real.cos (α * (t + s₀)) +
            Real.sin (α * a) * Real.sin (α * (t + s₀)) * inner ℝ u v := by
        funext t; dsimp only [h₀]; ring_nf
      rw [heq]
      exact ((hasDerivAt_cos_affine α s₀ u').const_mul (Real.cos (α * a))).add
        (((hasDerivAt_sin_affine α s₀ u').const_mul (Real.sin (α * a))).mul_const (inner ℝ u v))
    have hh_shift_d2 : HasDerivAt
        (fun u' ↦ Real.cos (α * a) * (-α * Real.sin (α * (u' + s₀))) +
          Real.sin (α * a) * (α * Real.cos (α * (u' + s₀))) * inner ℝ u v) (-κ * h₀ s₀) 0 := by
      have hc := ((hasDerivAt_sin_affine α s₀ 0).const_mul (-α)).const_mul (Real.cos (α * a))
      have hs := (((hasDerivAt_cos_affine α s₀ 0).const_mul α).const_mul
        (Real.sin (α * a))).mul_const (inner ℝ u v)
      refine (hc.add hs).congr_deriv ?_
      dsimp only [h₀]; rw [zero_add, ← hα_sq]; ring
    have hψ_deriv_ev : deriv ψ =ᶠ[𝓝 (0 : ℝ)] fun u' ↦
        deriv ψφ u' - (Real.cos (α * a) * (-α * Real.sin (α * (u' + s₀))) +
          Real.sin (α * a) * (α * Real.cos (α * (u' + s₀))) * inner ℝ u v) := by
      filter_upwards [hdiff] with u' hu'
      exact (hu'.hasDerivAt.sub (hh_shift_d1 u')).deriv
    refine ⟨ψ, d₁ - (Real.cos (α * a) * (-α * Real.sin (α * (0 + s₀))) +
        Real.sin (α * a) * (α * Real.cos (α * (0 + s₀))) * inner ℝ u v),
      d₂ - (-κ * h₀ s₀),
      by dsimp only [ψ, w]; rw [h0, add_zero],
      hle.mono fun u' hu' ↦ by dsimp only [ψ, w]; linarith,
      hdiff.mono fun u' hu' ↦ hu'.sub (hh_shift_d1 u').differentiableAt,
      hd1.sub (hh_shift_d1 0),
      (hd2.sub hh_shift_d2).congr_of_eventuallyEq hψ_deriv_ev,
      ?_⟩
    dsimp only [ψ]; rw [add_zero]; linarith
  have hwb := nonneg_of_lower_support_second_deriv_add_mul_nonneg hκ hb hαb_lt hw_cont hw0
    hsupp0 hsupp
  dsimp only [w, φ, h₀] at hwb
  linarith

end VariationalSupportInterior

/-! ### 3. Main Toponogov hinge comparison theorems -/

section Toponogov

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Toponogov's hinge comparison theorem for `K ≥ 1` (exponential-map form).** On a complete
boundaryless smooth Riemannian manifold `(M, g)` of dimension `n ≥ 2` with sectional curvature
`≥ 1` everywhere, every hinge formed by two unit-speed minimizing radial geodesics
`t ↦ exp_x (t • u)` on `[0, a]` and `s ↦ exp_x (s • v)` on `[0, b]` (`0 ≤ a`, `0 ≤ b`) satisfies
`cos a * cos b + sin a * sin b * ⟪u, v⟫ ≤ cos (dist (exp_x (a • u)) (exp_x (b • v)))`. -/
theorem toponogov_hinge_cos_le_riemannianExp
    (hn : 2 ≤ Module.finrank ℝ E)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x : M} {u v : TangentSpace I x} {a b : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmin_a : dist x (riemannianExp I M x (a • u)) = a)
    (hmin_b : dist x (riemannianExp I M x (b • v)) = b) :
    Real.cos a * Real.cos b + Real.sin a * Real.sin b * inner ℝ u v ≤
      Real.cos (dist (riemannianExp I M x (a • u)) (riemannianExp I M x (b • v))) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [hmin_b]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [dist_comm, hmin_a]
  set d := dist (riemannianExp I M x (a • u)) (riemannianExp I M x (b • v))
  let F : ℝ → ℝ := fun κ ↦
    Real.cos (Real.sqrt κ * a) * Real.cos (Real.sqrt κ * b) +
      Real.sin (Real.sqrt κ * a) * Real.sin (Real.sqrt κ * b) * inner ℝ u v
  let G : ℝ → ℝ := fun κ ↦ Real.cos (Real.sqrt κ * d)
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop
  have hG_cont : Continuous G := by dsimp only [G]; fun_prop
  have hle_ev : ∀ᶠ κ in 𝓝[<] (1 : ℝ), F κ ≤ G κ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with κ hκ
    exact toponogov_hinge_cos_le_riemannianExp_kappa hn hK hu hv ha_pos hb_pos hκ.1 hκ.2
      hmin_a hmin_b
  have hle1 : F 1 ≤ G 1 :=
    le_of_tendsto_of_tendsto (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hle_ev
  simpa only [F, G, Real.sqrt_one, one_mul] using hle1

/-- **Toponogov's hinge comparison theorem for `K ≥ 1` (initial-data geodesic form).** For
unit-speed minimizing geodesic segments `γ` on `[0, a]` and `σ` on `[0, b]` (`0 < a`, `0 < b`) with
initial data `(x, u)` and `(x, v)`,
`cos a * cos b + sin a * sin b * ⟪u, v⟫ ≤ cos (dist (γ a) (σ b))`. -/
theorem toponogov_hinge_cos_le_of_isGeodesicCurveOnFrom
    (hn : 2 ≤ Module.finrank ℝ E)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x : M} {u v : TangentSpace I x} {γ σ : ℝ → M} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hγ : IsGeodesicCurveOnFrom I γ (Icc 0 a) x u) (hu : ‖u‖ = 1)
    (hγ_min : pathELength I γ 0 a = ENNReal.ofReal (dist x (γ a)))
    (hσ : IsGeodesicCurveOnFrom I σ (Icc 0 b) x v) (hv : ‖v‖ = 1)
    (hσ_min : pathELength I σ 0 b = ENNReal.ofReal (dist x (σ b))) :
    Real.cos a * Real.cos b + Real.sin a * Real.sin b * inner ℝ u v ≤
      Real.cos (dist (γ a) (σ b)) := by
  have hJ_u := geodesicInterval_eq_univ_of_completeSpace (I := I) x u
  have hJ_v := geodesicInterval_eq_univ_of_completeSpace (I := I) x v
  have hγ_eq : EqOn (maximalGeodesic I M x u) γ (Icc 0 a) :=
    hγ.eqOn_maximalGeodesic_of_subset isPreconnected_Icc (hJ_u ▸ subset_univ _)
  have hσ_eq : EqOn (maximalGeodesic I M x v) σ (Icc 0 b) :=
    hσ.eqOn_maximalGeodesic_of_subset isPreconnected_Icc (hJ_v ▸ subset_univ _)
  have hγa : γ a = riemannianExp I M x (a • u) :=
    (hγ_eq ⟨ha.le, le_rfl⟩).symm.trans (riemannianExp_smul x u a).symm
  have hσb : σ b = riemannianExp I M x (b • v) :=
    (hσ_eq ⟨hb.le, le_rfl⟩).symm.trans (riemannianExp_smul x v b).symm
  have hmin_a : dist x (riemannianExp I M x (a • u)) = a := by
    have hlen : pathELength I γ 0 a = ENNReal.ofReal a := by
      have hvel : ‖curveVelocityWithin I γ (Icc 0 a) 0‖ = 1 := by
        simpa only [hu] using congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hγ.initial_eq
      rw [hγ.isGeodesicCurveOn.pathELength_eq isPreconnected_Icc ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩
        ⟨le_rfl, ha.le⟩, ← ofReal_norm, hvel, ENNReal.ofReal_one, one_mul, sub_zero]
    rw [← hγa]
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg ha.le).mp (hγ_min.symm.trans hlen)
  have hmin_b : dist x (riemannianExp I M x (b • v)) = b := by
    have hlen : pathELength I σ 0 b = ENNReal.ofReal b := by
      have hvel : ‖curveVelocityWithin I σ (Icc 0 b) 0‖ = 1 := by
        simpa only [hv] using congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hσ.initial_eq
      rw [hσ.isGeodesicCurveOn.pathELength_eq isPreconnected_Icc ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩
        ⟨le_rfl, hb.le⟩, ← ofReal_norm, hvel, ENNReal.ofReal_one, one_mul, sub_zero]
    rw [← hσb]
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg hb.le).mp (hσ_min.symm.trans hlen)
  rw [hγa, hσb]
  exact toponogov_hinge_cos_le_riemannianExp hn hK hu hv ha.le hb.le hmin_a hmin_b

/-- **Toponogov's hinge comparison theorem for `K ≥ 1` (geodesic-segment form).** On a complete
boundaryless smooth Riemannian manifold `(M, g)` of dimension `n ≥ 2` with sectional curvature
`≥ 1` everywhere, let `γ` on `[0, a]` (`0 < a`) and `σ` on `[0, b]` (`0 < b`) be unit-speed
minimizing geodesics starting at `x` with endpoints `p = γ a` and `q = σ b`. Then
`cos a * cos b + sin a * sin b * ⟪u₀, v₀⟫ ≤ cos (dist p q)`, where `u₀` and `v₀` are the initial
velocities of `γ` and `σ` cast to `TangentSpace I x`. -/
theorem toponogov_hinge_cos_le_of_sectionalCurvature_ge_one
    (hn : 2 ≤ Module.finrank ℝ E)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x p q : M} {γ σ : ℝ → M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : IsGeodesicCurveOn I γ (Icc 0 a)) (hγ0 : γ 0 = x) (hγa : γ a = p)
    (hγ_unit : ‖curveVelocityWithin I γ (Icc 0 a) 0‖ = 1)
    (hγ_min : pathELength I γ 0 a = ENNReal.ofReal (dist x p))
    (hσ : IsGeodesicCurveOn I σ (Icc 0 b)) (hσ0 : σ 0 = x) (hσb : σ b = q)
    (hσ_unit : ‖curveVelocityWithin I σ (Icc 0 b) 0‖ = 1)
    (hσ_min : pathELength I σ 0 b = ENNReal.ofReal (dist x q)) :
    Real.cos a * Real.cos b + Real.sin a * Real.sin b *
        inner ℝ (tangentSpaceCast I (γ 0) x (curveVelocityWithin I γ (Icc 0 a) 0))
          (tangentSpaceCast I (σ 0) x (curveVelocityWithin I σ (Icc 0 b) 0)) ≤
      Real.cos (dist p q) := by
  let u : TangentSpace I x := tangentSpaceCast I (γ 0) x (curveVelocityWithin I γ (Icc 0 a) 0)
  let v : TangentSpace I x := tangentSpaceCast I (σ 0) x (curveVelocityWithin I σ (Icc 0 b) 0)
  have hγ_from : IsGeodesicCurveOnFrom I γ (Icc 0 a) x u :=
    ⟨hγ, ⟨le_rfl, ha.le⟩, TotalSpace.ext hγ0 (TauCeti.heq_tangentSpaceCast hγ0 _).symm⟩
  have hσ_from : IsGeodesicCurveOnFrom I σ (Icc 0 b) x v :=
    ⟨hσ, ⟨le_rfl, hb.le⟩, TotalSpace.ext hσ0 (TauCeti.heq_tangentSpaceCast hσ0 _).symm⟩
  have hu : ‖u‖ = 1 := by
    have h := congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hγ_from.initial_eq
    simpa only [hγ_unit] using h.symm
  have hv : ‖v‖ = 1 := by
    have h := congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hσ_from.initial_eq
    simpa only [hσ_unit] using h.symm
  rw [← hγa, ← hσb]
  exact toponogov_hinge_cos_le_of_isGeodesicCurveOnFrom hn hK ha hb hγ_from hu
    (hγa ▸ hγ_min) hσ_from hv (hσb ▸ hσ_min)

end Toponogov

/-! ### 4. Flat Euclidean sharpness witness -/

section SharpnessWitness

/-- **Sharpness of the `K ≥ 1` hypothesis in Toponogov's hinge comparison theorem.** In flat
`EuclideanSpace ℝ (Fin 2)` (`K ≡ 0`), the orthogonal hinge of side lengths `π / 2` violates the
`K ≥ 1` hinge comparison bound
`cos (dist (exp_0 ((π/2) • e₀)) (exp_0 ((π/2) • e₁))) < cos (π/2)^2 + sin (π/2)^2 * ⟪e₀, e₁⟫`. -/
theorem exists_hinge_cos_gt_riemannianExp_euclideanSpace :
    ∃ (x : EuclideanSpace ℝ (Fin 2))
      (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) (a b : ℝ),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < a ∧ 0 < b ∧
      dist x
        (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x (a • u)) = a ∧
      dist x
        (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x (b • v)) = b ∧
      Real.cos (dist
        (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x (a • u))
        (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x (b • v))) <
        Real.cos a * Real.cos b + Real.sin a * Real.sin b * inner ℝ u v := by
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := EuclideanSpace.single 0 (1 : ℝ)
  let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := EuclideanSpace.single 1 (1 : ℝ)
  have hs (i j : Fin 2) :
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
  have hs' (i j : Fin 2) :
      @inner ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) _
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then (1 : ℝ) else 0 := hs i j
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, one_pow]
    simpa only [↓reduceIte] using hs' 0 0
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, one_pow]
    simpa only [↓reduceIte] using hs' 1 1
  have huv : inner ℝ u v = 0 := by
    simpa only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] using hs' 0 1
  have hfu : NormedSpace.fromTangentSpace x ((Real.pi / 2) • u) =
      (Real.pi / 2) • EuclideanSpace.single 0 (1 : ℝ) := rfl
  have hfv : NormedSpace.fromTangentSpace x ((Real.pi / 2) • v) =
      (Real.pi / 2) • EuclideanSpace.single 1 (1 : ℝ) := rfl
  have hnorm0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, one_pow]
    simpa only [↓reduceIte] using hs 0 0
  have hnorm1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, one_pow]
    simpa only [↓reduceIte] using hs 1 1
  refine ⟨x, u, v, Real.pi / 2, Real.pi / 2, hu, hv, half_pos Real.pi_pos, half_pos Real.pi_pos,
    ?_, ?_, ?_⟩
  · rw [riemannianExp_model_space, hfu, dist_zero_left, zero_add, norm_smul, hnorm0, mul_one,
      Real.norm_of_nonneg (half_pos Real.pi_pos).le]
  · rw [riemannianExp_model_space, hfv, dist_zero_left, zero_add, norm_smul, hnorm1, mul_one,
      Real.norm_of_nonneg (half_pos Real.pi_pos).le]
  · rw [riemannianExp_model_space, riemannianExp_model_space, hfu, hfv, zero_add, zero_add,
      Real.cos_pi_div_two, huv]
    simp only [mul_zero, add_zero]
    have hdist : dist ((Real.pi / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        ((Real.pi / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
          Real.sqrt 2 * (Real.pi / 2) := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (half_pos Real.pi_pos).le,
        mul_comm]
      congr 1
      have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          hs 0 0, hs 0 1, hs 1 0, hs 1 1]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hdist]
    have hgt : Real.pi / 2 < Real.sqrt 2 * (Real.pi / 2) := by
      have h1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      nlinarith [Real.pi_pos]
    have hlt : Real.sqrt 2 * (Real.pi / 2) < Real.pi := by
      have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
      nlinarith [Real.pi_pos]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])

end SharpnessWitness

end TauCeti.Manifold

end
