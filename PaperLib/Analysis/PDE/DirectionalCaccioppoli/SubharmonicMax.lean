/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.VariationalPDE

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Subharmonic Maximum Principle and Radial Caccioppoli Energy Bounds

Non-divergence linearized second-order operators, subharmonicity of convex compositions,
maximum principles on bounded open domains, and localized cutoff Caccioppoli energy pairing
identities for classical `C²` solutions `u` of `variationalDivOp f u = 0` on
`EuclideanSpace ℝ (Fin n)`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.DirectionalCaccioppoli.ellipticHessianOp`: non-divergence linearized operator
  `L_u w(x) = ∑ᵢⱼ D²f(∇ u x)(eᵢ, eⱼ) D²w(x)(eᵢ, eⱼ)` associated with `f` and `u`.

## Main results

* `PaperLib.DirectionalCaccioppoli.ellipticHessianOp_eq_zero_of_variationalDivOp_eq_zero`:
  harmonicity `L_u u = 0` for classical solutions of `variationalDivOp f u = 0`.
* `PaperLib.DirectionalCaccioppoli.ellipticHessianOp_comp_convex`: subharmonicity
  `0 ≤ L_u(χ ∘ u)` with explicit formula `χ''(u x) D²f(∇ u x)(∇ u x, ∇ u x)` for convex
  `C²` functions `χ : ℝ → ℝ`.
* `PaperLib.DirectionalCaccioppoli.le_sup_frontier_of_ellipticHessianOp_nonneg`: weak maximum
  principle `w x ≤ sSup (w '' frontier Ω)` on nonempty bounded open domains `Ω ⊆ ℝⁿ` (`n ≥ 1`).
* `PaperLib.DirectionalCaccioppoli.integral_cutoff_inner_gradient_sub`: Caccioppoli energy
  pairing identity against compactly supported `C¹` cutoffs `η`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 2001, doi:10.1007/978-3-642-61798-0.
* E. Giusti, *Direct Methods in the Calculus of Variations*, World Scientific, River Edge, NJ,
  2003, doi:10.1142/5002.
* O. A. Ladyzhenskaya and N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*,
  Academic Press, New York, 1968.
* J. Moser, *A new proof of de Giorgi's theorem concerning the regularity problem for elliptic
  differential equations*, Comm. Pure Appl. Math. **13** (1960), 457–468,
  doi:10.1002/cpa.3160130308.
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  **14** (1961), 577–591, doi:10.1002/cpa.3160140329.
* E. Bombieri, E. De Giorgi, and M. Miranda, *Una maggiorazione a priori relativa alle
  ipersuperfici minimali non parametriche*, Arch. Rational Mech. Anal. **32** (1969), 255–267,
  doi:10.1007/bf00281503.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient Pointwise RealInnerProductSpace Topology

open DirectionalCaccioppoli

namespace PaperLib.DirectionalCaccioppoli

variable {n : ℕ}

/-- Linearized second-order non-divergence operator
`L_u w(x) = ∑ᵢ ∑ⱼ D²f(∇ u x)(eᵢ, eⱼ) D²w(x)(eᵢ, eⱼ)` associated with `f` and `u`. -/
noncomputable def ellipticHessianOp (f u w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    fderiv ℝ (fderiv ℝ f) (∇ u x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Function-level unfolding identity for `PaperLib.DirectionalCaccioppoli.ellipticHessianOp`. -/
theorem ellipticHessianOp_def (f u w : EuclideanSpace ℝ (Fin n) → ℝ) :
    ellipticHessianOp f u w = fun x ↦
      ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fderiv ℝ f) (∇ u x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  ext x; rw [ellipticHessianOp]

/-- Pointwise evaluation formula for `PaperLib.DirectionalCaccioppoli.ellipticHessianOp`. -/
theorem ellipticHessianOp_apply (f u w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipticHessianOp f u w x =
      ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fderiv ℝ f) (∇ u x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [ellipticHessianOp]

/-- When `u` solves `variationalDivOp f u = 0`, `u` is `L_u`-harmonic:
`ellipticHessianOp f u u x = 0`. -/
theorem ellipticHessianOp_eq_zero_of_variationalDivOp_eq_zero
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin n)) (hsol : variationalDivOp f u x = 0) :
    ellipticHessianOp f u u x = 0 := by
  rw [ellipticHessianOp_apply, ← variationalDivOp_eq_sum_hessian hf hu x]; exact hsol

private theorem fderiv_fderiv_comp_scalar {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (x v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ χ (g y))) x v w =
      deriv (deriv χ) (g x) * (fderiv ℝ g x v * fderiv ℝ g x w) +
        deriv χ (g x) * fderiv ℝ (fderiv ℝ g) x v w := by
  let D1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun y ↦ (deriv χ (g y)) • fderiv ℝ g y
  have hD1 : fderiv ℝ (fun y ↦ χ (g y)) = D1 := by
    ext y z
    have hc := (hχ.differentiable two_ne_zero (g y)).hasDerivAt.comp_hasFDerivAt y
      (hg.differentiable two_ne_zero y).hasFDerivAt
    simp only [D1, smul_apply, smul_eq_mul]; exact hc.fderiv ▸ rfl
  have hderiv_χ_fd : HasFDerivAt (fun y ↦ deriv χ (g y))
      ((deriv (deriv χ) (g x)) • fderiv ℝ g x) x :=
    (hχ.differentiable_deriv_two (g x)).hasDerivAt.comp_hasFDerivAt x
      (hg.differentiable two_ne_zero x).hasFDerivAt
  have hfd_g : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have hD1_fd := hderiv_χ_fd.smul hfd_g
  have hD1_eq : D1 = (fun y ↦ deriv χ (g y)) • fderiv ℝ g := rfl
  rw [hD1, hD1_eq, hD1_fd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

private theorem euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, ⟪v, EuclideanSpace.single i 1⟫_ℝ • EuclideanSpace.single i 1 := by
  ext m
  have hm : v m = ⟪v, EuclideanSpace.single m (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hm]
  simp [Pi.single_apply]

private theorem clm_bilinear_sum_smul
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : Fin n → ℝ) :
    B (∑ i : Fin n, c i • EuclideanSpace.single i 1)
        (∑ j : Fin n, c j • EuclideanSpace.single j 1) =
      ∑ i : Fin n, ∑ j : Fin n,
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * (c i * c j) := by
  have h1 : B (∑ i : Fin n, c i • EuclideanSpace.single i 1) =
      ∑ i : Fin n, c i • B (EuclideanSpace.single i 1) := by
    simp only [map_sum, map_smul]
  rw [h1, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- Convex composition subharmonicity: if `u` solves `variationalDivOp f u = 0` and `χ : ℝ → ℝ`
is `C²` and convex (`0 ≤ χ''`), then `χ ∘ u` is `L_u`-subharmonic
(`0 ≤ ellipticHessianOp f u (χ ∘ u) x`) with explicit formula
`L_u(χ ∘ u)(x) = χ''(u x) D²f(∇ u x)(∇ u x, ∇ u x)`. -/
theorem ellipticHessianOp_comp_convex {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hnonneg : ∀ p q : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (hsol : ∀ x, variationalDivOp f u x = 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ_conv : ∀ t : ℝ, 0 ≤ deriv (deriv χ) t)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipticHessianOp f u (fun y ↦ χ (u y)) x =
        deriv (deriv χ) (u x) * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ u x) (∇ u x) ∧
      0 ≤ ellipticHessianOp f u (fun y ↦ χ (u y)) x := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let A := fderiv ℝ (fderiv ℝ f) (∇ u x)
  -- Step 1: Expand `L_u(χ ∘ u)(x)` via the chain rule for `D²(χ ∘ u)`.
  have hsum : ellipticHessianOp f u (fun y ↦ χ (u y)) x =
      deriv (deriv χ) (u x) *
          (∑ i : Fin n, ∑ j : Fin n, A (e i) (e j) * (fderiv ℝ u x (e i) * fderiv ℝ u x (e j))) +
        deriv χ (u x) * ellipticHessianOp f u u x := by
    rw [ellipticHessianOp_apply, ellipticHessianOp_apply]
    simp_rw [fderiv_fderiv_comp_scalar hu hχ x]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
        A (e i) (e j) * (deriv (deriv χ) (u x) * (fderiv ℝ u x (e i) * fderiv ℝ u x (e j)) +
          deriv χ (u x) * fderiv ℝ (fderiv ℝ u) x (e i) (e j))) =
        (∑ i : Fin n, ∑ j : Fin n,
          deriv (deriv χ) (u x) * (A (e i) (e j) * (fderiv ℝ u x (e i) * fderiv ℝ u x (e j)))) +
        ∑ i : Fin n, ∑ j : Fin n,
          deriv χ (u x) * (A (e i) (e j) * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
  -- Step 2: Reassemble the quadratic form as `D²f(∇ u x)(∇ u x, ∇ u x)` and cancel `L_u u = 0`.
  have hgrad_decomp : ∇ u x = ∑ i : Fin n, fderiv ℝ u x (e i) • e i := by
    conv_lhs => rw [euclideanSpace_eq_sum_single (∇ u x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left]
  have hbilin :
      (∑ i : Fin n, ∑ j : Fin n, A (e i) (e j) * (fderiv ℝ u x (e i) * fderiv ℝ u x (e j))) =
        A (∇ u x) (∇ u x) := by
    rw [hgrad_decomp, clm_bilinear_sum_smul]
  have hLu_zero : ellipticHessianOp f u u x = 0 :=
    ellipticHessianOp_eq_zero_of_variationalDivOp_eq_zero hf hu x (hsol x)
  rw [hsum, hbilin, hLu_zero, mul_zero, add_zero]
  exact ⟨rfl, mul_nonneg (hχ_conv (u x)) (hnonneg (∇ u x) (∇ u x))⟩

private theorem second_directional_deriv_nonpos_of_isLocalMax
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g x₀) (hmax : IsLocalMax g x₀) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ g) x₀ v v ≤ 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  -- Step 1: Assume `D²g(x₀)(v, v) > 0` and choose a symmetric segment `[-t₀, t₀]` where
  -- `g` is `C²`, `x₀` is maximal, and the directional second derivative stays `≥ c > 0`.
  by_contra hpos; push Not at hpos
  obtain ⟨s, hs_mem, hs_cd⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hs_mem
  obtain ⟨r₂, hr₂_pos, hr₂_max⟩ := Metric.eventually_nhds_iff_ball.mp hmax
  have hcont2 : ContinuousAt (fun p ↦ fderiv ℝ (fderiv ℝ g) p v v) x₀ :=
    (((hg.fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).clm_apply continuousAt_const
  obtain ⟨r₃, hr₃_pos, hr₃_eps⟩ := Metric.continuousAt_iff.mp hcont2
    (fderiv ℝ (fderiv ℝ g) x₀ v v / 2) (by linarith)
  let r : ℝ := min r₁ (min r₂ r₃)
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t₀ : ℝ := r / (2 * ‖v‖)
  have ht₀_pos : 0 < t₀ := by positivity
  have hpt_ball : ∀ t ∈ Set.Icc (-t₀) t₀, x₀ + t • v ∈ Metric.ball x₀ r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have habs : |t| ≤ t₀ := abs_le.mpr ⟨ht.1, ht.2⟩
    calc |t| * ‖v‖ ≤ t₀ * ‖v‖ := mul_le_mul_of_nonneg_right habs hv_pos.le
      _ = r / 2 := by dsimp [t₀]; field_simp
      _ < r := half_lt_self hr_pos
  have hpt_cd : ∀ t ∈ Set.Icc (-t₀) t₀, ContDiffAt ℝ 2 g (x₀ + t • v) := fun t ht ↦
    hs_cd.contDiffAt (mem_of_superset
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left r₁ _) (hpt_ball t ht)))
      hr₁_sub)
  -- Step 2: Differentiate the 1D slice `φ(t) = g(x₀ + t • v)` twice along `[-t₀, t₀]`.
  have hline : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ x₀ + u • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
  let φ : ℝ → ℝ := fun t ↦ g (x₀ + t • v)
  let dφ : ℝ → ℝ := fun t ↦ fderiv ℝ g (x₀ + t • v) v
  have hφ_deriv : ∀ t ∈ Set.Icc (-t₀) t₀, HasDerivAt φ (dφ t) t := fun t ht ↦
    ((hpt_cd t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hφ_deriv2 : ∀ t ∈ Set.Icc (-t₀) t₀,
      HasDerivAt dφ (fderiv ℝ (fderiv ℝ g) (x₀ + t • v) v v) t := fun t ht ↦ by
    have hfd := (((hpt_cd t ht).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hline t)
    simpa [dφ] using hfd.clm_apply (hasDerivAt_const t v)
  let c : ℝ := fderiv ℝ (fderiv ℝ g) x₀ v v / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hhess_lower : ∀ t ∈ Set.Icc (-t₀) t₀,
      c ≤ fderiv ℝ (fderiv ℝ g) (x₀ + t • v) v v := fun t ht ↦ by
    have hmem3 : x₀ + t • v ∈ Metric.ball x₀ r₃ :=
      Metric.ball_subset_ball ((min_le_right r₁ _).trans (min_le_right r₂ r₃)) (hpt_ball t ht)
    have hdist := hr₃_eps (Metric.mem_ball.mp hmem3)
    rw [Real.dist_eq, abs_lt] at hdist; dsimp [c]; linarith
  have hhess_cont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ g) (x₀ + t • v) v v)
      (Set.Icc (-t₀) t₀) := fun t ht ↦ by
    have h1 : ContinuousAt (fun p ↦ fderiv ℝ (fderiv ℝ g) p v v) (x₀ + t • v) :=
      ((((hpt_cd t ht).fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).clm_apply continuousAt_const
    have h2 : ContinuousAt (fun u : ℝ ↦ x₀ + u • v) t :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact (ContinuousAt.comp (f := fun u : ℝ ↦ x₀ + u • v)
      (g := fun p ↦ fderiv ℝ (fderiv ℝ g) p v v) h1 h2).continuousWithinAt
  -- Step 3: Integrate `φ'' ≥ c` twice to obtain a positive second-difference contradiction.
  have hdφ_sub : ∀ a b : ℝ, -t₀ ≤ a → a ≤ b → b ≤ t₀ →
      c * (b - a) ≤ dφ b - dφ a := fun a b ha hab hb ↦ by
    have hsub_uicc : Set.uIcc a b ⊆ Set.Icc (-t₀) t₀ := by
      rw [Set.uIcc_of_le hab]; exact fun u hu ↦ ⟨ha.trans hu.1, hu.2.trans hb⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hφ_deriv2 u (hsub_uicc hu))
      ((hhess_cont.mono hsub_uicc).intervalIntegrable)
    rw [← hftc]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const
      ((hhess_cont.mono hsub_uicc).intervalIntegrable)
      fun u hu ↦ hhess_lower u ⟨ha.trans hu.1, hu.2.trans hb⟩
    simpa [smul_eq_mul, mul_comm] using hmono
  have hcont_dφ : ContinuousOn dφ (Set.Icc (-t₀) t₀) := fun u hu ↦
    (hφ_deriv2 u hu).continuousAt.continuousWithinAt
  have hderiv_F : ∀ u : ℝ,
      HasDerivAt (fun s : ℝ ↦ dφ 0 * s + c * (s ^ 2 / 2)) (dφ 0 + c * u) u := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ dφ 0 * s) (dφ 0) u := by
      simpa using (hasDerivAt_id u).const_mul (dφ 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ c * (s ^ 2 / 2)) (c * u) u := by
      convert ((hasDerivAt_pow 2 u).div_const 2).const_mul c using 1; ring
    exact h1.add h2
  have hpos_step : dφ 0 * t₀ + c * (t₀ ^ 2 / 2) ≤ φ t₀ - φ 0 := by
    have hsub_uicc : Set.uIcc 0 t₀ ⊆ Set.Icc (-t₀) t₀ := by
      rw [Set.uIcc_of_le ht₀_pos.le]; exact fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hφ_deriv u (hsub_uicc hu))
      ((hcont_dφ.mono hsub_uicc).intervalIntegrable)
    have hlin : IntervalIntegrable (fun u : ℝ ↦ dφ 0 + c * u) volume 0 t₀ :=
      (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 t₀
    have hmono := intervalIntegral.integral_mono_on ht₀_pos.le hlin
      ((hcont_dφ.mono hsub_uicc).intervalIntegrable) fun u hu ↦ by
      have hinc := hdφ_sub 0 u (by linarith) hu.1 hu.2
      linarith
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv_F u) hlin
    have hcalc : (dφ 0 * t₀ + c * (t₀ ^ 2 / 2)) - (dφ 0 * 0 + c * ((0 : ℝ) ^ 2 / 2)) =
        dφ 0 * t₀ + c * (t₀ ^ 2 / 2) := by ring
    change (∫ u in (0 : ℝ)..t₀, dφ 0 + c * u) ≤ ∫ u in (0 : ℝ)..t₀, dφ u at hmono
    rw [hF, hcalc, hftc] at hmono; exact hmono
  have hneg_step : -dφ 0 * t₀ + c * (t₀ ^ 2 / 2) ≤ φ (-t₀) - φ 0 := by
    have hsub_uicc : Set.uIcc (-t₀) 0 ⊆ Set.Icc (-t₀) t₀ := by
      rw [Set.uIcc_of_le (by linarith)]; exact fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hφ_deriv u (hsub_uicc hu))
      ((hcont_dφ.mono hsub_uicc).intervalIntegrable)
    have hlin : IntervalIntegrable (fun u : ℝ ↦ dφ 0 + c * u) volume (-t₀) 0 :=
      (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable (-t₀) 0
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      ((hcont_dφ.mono hsub_uicc).intervalIntegrable) hlin fun u hu ↦ by
      have hinc := hdφ_sub u 0 hu.1 hu.2 ht₀_pos.le
      linarith
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv_F u) hlin
    have hcalc : (dφ 0 * 0 + c * ((0 : ℝ) ^ 2 / 2)) - (dφ 0 * (-t₀) + c * ((-t₀) ^ 2 / 2)) =
        dφ 0 * t₀ - c * (t₀ ^ 2 / 2) := by ring
    change (∫ u in (-t₀)..0, dφ u) ≤ ∫ u in (-t₀)..0, dφ 0 + c * u at hmono
    rw [hF, hcalc, hftc] at hmono; linarith
  have hmem_pos : x₀ + t₀ • v ∈ Metric.ball x₀ r₂ :=
    Metric.ball_subset_ball ((min_le_right r₁ _).trans (min_le_left r₂ r₃))
      (hpt_ball t₀ ⟨by linarith, le_rfl⟩)
  have hmem_neg : x₀ + (-t₀) • v ∈ Metric.ball x₀ r₂ :=
    Metric.ball_subset_ball ((min_le_right r₁ _).trans (min_le_left r₂ r₃))
      (hpt_ball (-t₀) ⟨le_rfl, by linarith⟩)
  have hle1 : φ t₀ ≤ φ 0 := by simpa [φ] using hr₂_max (x₀ + t₀ • v) hmem_pos
  have hle2 : φ (-t₀) ≤ φ 0 := by simpa [φ] using hr₂_max (x₀ + (-t₀) • v) hmem_neg
  have hct_pos : 0 < c * (t₀ ^ 2 / 2) := mul_pos hc_pos (half_pos (sq_pos_of_pos ht₀_pos))
  linarith

private theorem ellipticHessianOp_nonpos_of_isLocalMax
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hAsymm : ∀ v w, A v w = A w v) (hAnonneg : ∀ q, 0 ≤ A q q)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g x₀) (hmax : IsLocalMax g x₀) :
    ∑ i : Fin n, ∑ j : Fin n,
      A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        fderiv ℝ (fderiv ℝ g) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  -- Step 1: Diagonalize the symmetric positive-semidefinite operator representing `A`.
  let T : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ (toDual ℝ E).symm (A v),
      map_add' := fun v w ↦ by rw [map_add, map_add],
      map_smul' := fun c v ↦ by rw [map_smul, map_smul, RingHom.id_apply] }
  have hT_inner : ∀ v w : E, ⟪T v, w⟫_ℝ = A v w := fun v w ↦ by
    change ⟪(toDual ℝ E).symm (A v), w⟫_ℝ = A v w
    rw [← toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hT_symm : T.IsSymmetric := fun v w ↦ by
    rw [hT_inner v w, real_inner_comm, hT_inner w v, hAsymm v w]
  have hfin : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin n) ℝ E := hT_symm.eigenvectorBasis hfin
  let lam : Fin n → ℝ := hT_symm.eigenvalues hfin
  have hlam_nonneg : ∀ k : Fin n, 0 ≤ lam k := fun k ↦ by
    have hev := hT_symm.apply_eigenvectorBasis hfin k
    have h1 : ⟪T (b k), b k⟫_ℝ = lam k := by
      change ⟪T (hT_symm.eigenvectorBasis hfin k), b k⟫_ℝ = hT_symm.eigenvalues hfin k
      rw [hev, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 k]
      simp
    rw [← h1, hT_inner (b k) (b k)]
    exact hAnonneg (b k)
  -- Step 2: Expand `tr(A · D²g(x₀)) = ∑_k lam_k · D²g(x₀)(b_k, b_k)` in the eigenbasis.
  let e : Fin n → E := fun i ↦ EuclideanSpace.single i 1
  have hA_expand : ∀ i j : Fin n,
      A (e i) (e j) = ∑ k : Fin n, lam k * (⟪b k, e i⟫_ℝ * ⟪b k, e j⟫_ℝ) := fun i j ↦ by
    rw [← hT_inner (e i) (e j)]
    have hei : e i = ∑ k : Fin n, ⟪b k, e i⟫_ℝ • b k := (b.sum_repr' (e i)).symm
    conv_lhs => rw [hei, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, real_inner_smul_left]
    change ⟪b k, e i⟫_ℝ * ⟪T (hT_symm.eigenvectorBasis hfin k), e j⟫_ℝ = _
    rw [hT_symm.apply_eigenvectorBasis hfin k, real_inner_smul_left]
    change ⟪b k, e i⟫_ℝ * (lam k * ⟪b k, e j⟫_ℝ) = _
    ring
  let H := fderiv ℝ (fderiv ℝ g) x₀
  have hH_expand : ∀ k : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, (⟪b k, e i⟫_ℝ * ⟪b k, e j⟫_ℝ) * H (e i) (e j)) =
        H (b k) (b k) := fun k ↦ by
    conv_rhs => rw [euclideanSpace_eq_sum_single (b k), clm_bilinear_sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htotal : (∑ i : Fin n, ∑ j : Fin n, A (e i) (e j) * H (e i) (e j)) =
      ∑ k : Fin n, lam k * H (b k) (b k) := by
    have hstep1 : (∑ i : Fin n, ∑ j : Fin n, A (e i) (e j) * H (e i) (e j)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          lam k * (⟪b k, e i⟫_ℝ * ⟪b k, e j⟫_ℝ) * H (e i) (e j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hA_expand i j, Finset.sum_mul]
    rw [hstep1, Finset.sum_comm]
    have hstep2 : (∑ y : Fin n, ∑ x : Fin n, ∑ k : Fin n,
        lam k * (⟪b k, e x⟫_ℝ * ⟪b k, e y⟫_ℝ) * H (e x) (e y)) =
        ∑ y : Fin n, ∑ k : Fin n, ∑ x : Fin n,
          lam k * (⟪b k, e x⟫_ℝ * ⟪b k, e y⟫_ℝ) * H (e x) (e y) :=
      Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    rw [hstep2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hH_expand k, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  -- Step 3: Apply the second-derivative test along each eigenvector `b k`.
  rw [htotal]
  refine Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg k)
    (second_directional_deriv_nonpos_of_isLocalMax hg hmax (b k))

private theorem frontier_nonempty_of_isOpen_isBounded {m : ℕ} (hm : 0 < m)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ_ne : Ω.Nonempty)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    (frontier Ω).Nonempty := by
  by_contra hfr; rw [Set.not_nonempty_iff_eq_empty] at hfr
  have hcl : closure Ω = Ω := by
    have h := hΩ_open.frontier_eq
    rw [hfr, eq_comm, Set.sdiff_eq_empty] at h
    exact subset_antisymm h subset_closure
  have hΩ_closed : IsClosed Ω := hcl ▸ isClosed_closure
  have hclopen : IsClopen Ω := ⟨hΩ_closed, hΩ_open⟩
  have hΩ_univ : Ω = Set.univ := hclopen.eq_univ hΩ_ne
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball 0
  let i0 : Fin m := ⟨0, hm⟩
  let x : EuclideanSpace ℝ (Fin m) := (max R 1) • EuclideanSpace.single i0 1
  have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R :=
    hR (hΩ_univ.symm ▸ Set.mem_univ x)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at hx_mem
  have hsingle_norm : ‖(EuclideanSpace.single i0 (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
    simp
  rw [hsingle_norm, mul_one] at hx_mem
  linarith [le_max_left R 1]

private theorem fderiv_fderiv_norm_sq (x₀ v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)) x₀ v w = 2 * ⟪v, w⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin n)
  let q : E → ℝ := fun y ↦ ‖y‖ ^ 2
  have hq_fd : ∀ y : E, HasFDerivAt q ((2 : ℝ) • toDual ℝ E y) y := fun y ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have heq : (fun h : E ↦ q (y + h) - q y - ((2 : ℝ) • toDual ℝ E y) h) =
        fun h ↦ ‖h‖ * ‖h‖ := by
      ext h
      simp only [q, norm_add_sq_real, smul_apply, smul_eq_mul, toDual_apply_apply]
      ring
    rw [heq, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    simp only [Real.norm_eq_abs, abs_mul, abs_norm]
    nlinarith [norm_nonneg h]
  let L₂ : E →L[ℝ] (E →L[ℝ] ℝ) :=
    ((2 : ℝ) • (toDual ℝ E).toLinearEquiv.toLinearMap).toContinuousLinearMap
  have hfd_eq : fderiv ℝ q = L₂ := funext fun y ↦ (hq_fd y).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ q) x₀ = L₂ := by
    rw [hfd_eq]; exact L₂.fderiv
  rw [show (fun y : E ↦ ‖y‖ ^ 2) = q from rfl, hfd2]
  rfl

/-- Maximum principle on bounded open domains `Ω ⊆ ℝⁿ` (`n ≥ 1`): if `w` is `C²` on `Ω`,
continuous on `closure Ω`, and satisfies `0 ≤ ellipticHessianOp f u w x` for all `x ∈ Ω`
(where `D²f(p) > 0`), then `frontier Ω` is nonempty and `w x ≤ sSup (w '' frontier Ω)` for all
`x ∈ closure Ω`. -/
theorem le_sup_frontier_of_ellipticHessianOp_nonneg (hn : 0 < n)
    {f w : EuclideanSpace ℝ (Fin n) → ℝ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ 2 f)
    (hpos : ∀ p q : EuclideanSpace ℝ (Fin n), q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_ne : Ω.Nonempty)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hw_cd : ContDiffOn ℝ 2 w Ω) (hw_cont : ContinuousOn w (closure Ω))
    (hsub : ∀ x ∈ Ω, 0 ≤ ellipticHessianOp f u w x) :
    (frontier Ω).Nonempty ∧ ∀ x ∈ closure Ω, w x ≤ sSup (w '' frontier Ω) := by
  -- Step 1: Establish nonemptiness and compactness of `frontier Ω`, and bound `closure Ω` in `B_R`.
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isOpen_isBounded hn hΩ_ne hΩ_open hΩ_bdd
  refine ⟨hfr_ne, fun x hx ↦ ?_⟩
  have hfr_sub : frontier Ω ⊆ closure Ω := frontier_subset_closure
  have hfr_cpct : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier hfr_sub
  have hbdd_above : BddAbove (w '' frontier Ω) :=
    (hfr_cpct.image_of_continuousOn (hw_cont.mono hfr_sub)).bddAbove
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball 0
  have hR_pos : 0 < R := by
    obtain ⟨y, hy⟩ := hΩ_ne
    have hyb := Metric.mem_ball.mp (hR hy)
    exact (norm_nonneg y).trans_lt (by simpa [dist_zero_right] using hyb)
  have hcl_norm : ∀ y ∈ closure Ω, ‖y‖ ≤ R := fun y hy ↦ by
    have hsub_cl : closure Ω ⊆ Metric.closedBall 0 R :=
      closure_minimal (hR.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub_cl hy
  -- Step 2: Perturb `w` by `ε' ‖y‖²` and attain a maximum `x₀ ∈ closure Ω`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := ε / (R ^ 2 + 1)
  have hε' : 0 < ε' := by positivity
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hq_cd : ContDiff ℝ 2 q :=
    ContDiff.norm_sq ℝ (contDiff_id : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ y))
  let wε : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w y + ε' * q y
  have hwε_cont : ContinuousOn wε (closure Ω) :=
    hw_cont.add (continuous_const.mul hq_cd.continuous).continuousOn
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn
    (hΩ_ne.mono subset_closure) hwε_cont
  -- Step 3: Rule out an interior maximum `x₀ ∈ Ω` using strict positivity of `tr(D²f(∇ u x₀))`.
  have hx₀_not_Ω : x₀ ∉ Ω := fun hx₀_Ω ↦ by
    have hcd_w : ContDiffAt ℝ 2 w x₀ := hw_cd.contDiffAt (hΩ_open.mem_nhds hx₀_Ω)
    have hcd_wε : ContDiffAt ℝ 2 wε x₀ :=
      hcd_w.add (contDiffAt_const.mul hq_cd.contDiffAt)
    have hmax_loc : IsLocalMax wε x₀ :=
      eventually_nhds_iff.mpr ⟨Ω, fun y hy ↦ hx₀_max (subset_closure hy), hΩ_open, hx₀_Ω⟩
    have hAnonneg : ∀ ξ : EuclideanSpace ℝ (Fin n),
        0 ≤ fderiv ℝ (fderiv ℝ f) (∇ u x₀) ξ ξ := fun ξ ↦ by
      by_cases hξ : ξ = 0
      · simp [hξ]
      · exact (hpos (∇ u x₀) ξ hξ).le
    have hnonpos := ellipticHessianOp_nonpos_of_isLocalMax
      ((hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq) hAnonneg hcd_wε hmax_loc
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
    have hwε_hess : ∀ i j : Fin n,
        fderiv ℝ (fderiv ℝ wε) x₀ (e i) (e j) =
          fderiv ℝ (fderiv ℝ w) x₀ (e i) (e j) + ε' * (2 * ⟪e i, e j⟫_ℝ) := fun i j ↦ by
      have hfd_add : fderiv ℝ wε =ᶠ[𝓝 x₀] fun y ↦ fderiv ℝ w y + ε' • fderiv ℝ q y := by
        filter_upwards [hΩ_open.mem_nhds hx₀_Ω] with y hy
        have hdw : DifferentiableAt ℝ w y :=
          (hw_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt (by norm_num)
        have hdq : DifferentiableAt ℝ q y := hq_cd.differentiable two_ne_zero y
        change fderiv ℝ (fun z ↦ w z + (ε' • q) z) y = _
        rw [fderiv_fun_add hdw (hdq.const_smul ε'), fderiv_const_smul hdq]
      rw [hfd_add.fderiv_eq]
      have hdw1 : DifferentiableAt ℝ (fderiv ℝ w) x₀ :=
        (hcd_w.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hdq1 : DifferentiableAt ℝ (fderiv ℝ q) x₀ :=
        (hq_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x₀
      change fderiv ℝ (fun z ↦ fderiv ℝ w z + (ε' • fderiv ℝ q) z) x₀ (e i) (e j) = _
      rw [fderiv_fun_add hdw1 (hdq1.const_smul ε'), fderiv_const_smul hdq1]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [fderiv_fderiv_norm_sq x₀ (e i) (e j)]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fderiv ℝ f) (∇ u x₀) (e i) (e j) * fderiv ℝ (fderiv ℝ wε) x₀ (e i) (e j)) =
        ellipticHessianOp f u w x₀ +
          2 * ε' * ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) (∇ u x₀) (e i) (e i) := by
      simp_rw [hwε_hess, mul_add, Finset.sum_add_distrib]
      rw [← ellipticHessianOp_apply f u w x₀]; congr 1
      have hdiag : (∑ i : Fin n, ∑ j : Fin n,
          fderiv ℝ (fderiv ℝ f) (∇ u x₀) (e i) (e j) * (ε' * (2 * ⟪e i, e j⟫_ℝ))) =
          ∑ i : Fin n, 2 * ε' * fderiv ℝ (fderiv ℝ f) (∇ u x₀) (e i) (e i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinner_j : ∀ j : Fin n, ⟪e i, e j⟫_ℝ = if j = i then 1 else 0 := fun j ↦ by
          dsimp [e]; rw [EuclideanSpace.inner_single_right]; simp [eq_comm]
        simp_rw [hinner_j, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        ring
      rw [hdiag]; simp_rw [← Finset.mul_sum]
    have htrace_pos : 0 < ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) (∇ u x₀) (e i) (e i) := by
      let i0 : Fin n := ⟨0, hn⟩
      have he0_ne : e i0 ≠ 0 := by
        intro h0
        have h1 : (e i0) i0 = 0 := by simp [h0]
        simp [e] at h1
      have h0_pos : 0 < fderiv ℝ (fderiv ℝ f) (∇ u x₀) (e i0) (e i0) :=
        hpos (∇ u x₀) (e i0) he0_ne
      exact Finset.sum_pos' (fun i _ ↦ hAnonneg (e i)) ⟨i0, Finset.mem_univ i0, h0_pos⟩
    have hw_nn : 0 ≤ ellipticHessianOp f u w x₀ := hsub x₀ hx₀_Ω
    have hpos_sum : 0 < ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fderiv ℝ f) (∇ u x₀) (e i) (e j) * fderiv ℝ (fderiv ℝ wε) x₀ (e i) (e j) := by
      rw [hsplit]; nlinarith
    linarith
  -- Step 4: Conclude `x₀ ∈ frontier Ω` and bound `w x ≤ sSup (w '' frontier Ω) + ε`.
  have hx₀_fr : x₀ ∈ frontier Ω := by
    rw [hΩ_open.frontier_eq]
    exact ⟨hx₀_cl, hx₀_not_Ω⟩
  have hle_sup : w x₀ ≤ sSup (w '' frontier Ω) :=
    le_csSup hbdd_above ⟨x₀, hx₀_fr, rfl⟩
  have hwx_le : w x ≤ wε x := by
    have hnn : 0 ≤ ε' * q x := mul_nonneg hε'.le (sq_nonneg _)
    dsimp [wε]; linarith
  have hwε_le : wε x ≤ wε x₀ := hx₀_max hx
  have hnorm_x₀ : q x₀ ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x₀]) (hcl_norm x₀ hx₀_cl)
  have hε'_bound : ε' * q x₀ ≤ ε := by
    calc ε' * q x₀ ≤ ε' * R ^ 2 := mul_le_mul_of_nonneg_left hnorm_x₀ hε'.le
      _ = ε * (R ^ 2 / (R ^ 2 + 1)) := by dsimp [ε']; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by positivity)) hε.le
      _ = ε := mul_one ε
  dsimp [wε] at hwε_le
  linarith

/-- Caccioppoli energy pairing identity against any compactly supported `C¹` cutoff `η`:
if `u` solves `variationalDivOp f u = 0`, then for any constant `c : ℝ`,
`∫ x, η x * ⟪∇ f (∇ u x) - ∇ f 0, ∇ u x⟫_ℝ = - ∫ x, (u x - c) * ⟪∇ f (∇ u x) - ∇ f 0, ∇ η x⟫_ℝ`. -/
theorem integral_cutoff_inner_gradient_sub {f u η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, variationalDivOp f u x = 0)
    (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) (c : ℝ) :
    (∫ x, η x * ⟪∇ f (∇ u x) - ∇ f 0, ∇ u x⟫_ℝ) =
      - ∫ x, (u x - c) * ⟪∇ f (∇ u x) - ∇ f 0, ∇ η x⟫_ℝ := by
  -- Step 1: Test the weak Euler–Lagrange equation against `φ(x) = η(x) (u(x) - c)`.
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ η x * (u x - c)
  have hφ : ContDiff ℝ 1 φ := hη.mul ((hu.of_le (by norm_num)).sub contDiff_const)
  have hφ_supp : HasCompactSupport φ := hη_supp.mul_right
  have hweak : (∫ x, ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ) = 0 :=
    ((isWeakVariationalSolution_def f u).mp
      ((isWeakVariationalSolution_iff_variationalDivOp_eq_zero hf hu).mpr hsol)) φ hφ hφ_supp
  have hgrad_φ : ∀ x, ∇ φ x = η x • ∇ u x + (u x - c) • ∇ η x := fun x ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    have hdu : HasFDerivAt (fun y ↦ u y - c) (fderiv ℝ u x) x :=
      (hu.differentiable two_ne_zero x).hasFDerivAt.sub_const c
    have hdφ : HasFDerivAt φ (η x • fderiv ℝ u x + (u x - c) • fderiv ℝ η x) x :=
      (hη.differentiable one_ne_zero x).hasFDerivAt.mul hdu
    rw [inner_gradient_left, hdφ.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      inner_add_left, real_inner_smul_left, inner_gradient_left]
  -- Step 2: Subtract the constant vector field `∇ f 0` (whose divergence vanishes identically).
  have hconst_grad : (∫ x, ⟪∇ f 0, ∇ φ x⟫_ℝ) = 0 := by
    let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ ⟪∇ f 0, p⟫_ℝ
    have hf₀_cd : ContDiff ℝ 2 f₀ := (toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f 0)).contDiff
    have hf₀_grad : ∀ p, ∇ f₀ p = ∇ f 0 := fun p ↦ by
      refine ext_inner_right ℝ fun w ↦ ?_
      let L₀ := (toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f 0)).toContinuousLinearMap
      have hd : HasFDerivAt f₀ L₀ p := L₀.hasFDerivAt
      rw [inner_gradient_left, hd.fderiv]
      rfl
    have hf₀_sol : ∀ x, variationalDivOp f₀ u x = 0 := fun x ↦ by
      rw [variationalDivOp_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hc : (fun y ↦ (∇ f₀ (∇ u y)) i) = fun _ ↦ (∇ f 0) i := funext fun y ↦ by rw [hf₀_grad]
      rw [hc]; simp
    have h0 : (∫ x, ⟪∇ f₀ (∇ u x), ∇ φ x⟫_ℝ) = 0 :=
      ((isWeakVariationalSolution_def f₀ u).mp
        ((isWeakVariationalSolution_iff_variationalDivOp_eq_zero hf₀_cd hu).mpr hf₀_sol))
        φ hφ hφ_supp
    simpa [hf₀_grad] using h0
  have hsub_int : (∫ x, ⟪∇ f (∇ u x) - ∇ f 0, ∇ φ x⟫_ℝ) = 0 := by
    have hsupp_inner : ∀ (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        HasCompactSupport (fun x ↦ ⟪V x, ∇ φ x⟫_ℝ) := fun V ↦
      HasCompactSupport.of_support_subset_isCompact hφ_supp.gradient.isCompact fun x hx ↦
        subset_tsupport (∇ φ) fun h0 ↦ hx (by simp [h0])
    have hc1 : Continuous (fun x ↦ ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ) :=
      Continuous.inner ((hf.continuous_gradient two_ne_zero).comp
        (hu.continuous_gradient two_ne_zero)) (hφ.continuous_gradient one_ne_zero)
    have hc2 : Continuous (fun x ↦ ⟪∇ f 0, ∇ φ x⟫_ℝ) :=
      Continuous.inner continuous_const (hφ.continuous_gradient one_ne_zero)
    have hi1 : Integrable (fun x ↦ ⟪∇ f (∇ u x), ∇ φ x⟫_ℝ) :=
      hc1.integrable_of_hasCompactSupport (hsupp_inner fun x ↦ ∇ f (∇ u x))
    have hi2 : Integrable (fun x ↦ ⟪∇ f 0, ∇ φ x⟫_ℝ) :=
      hc2.integrable_of_hasCompactSupport (hsupp_inner fun _ ↦ ∇ f 0)
    simp_rw [inner_sub_left]
    rw [integral_sub hi1 hi2, hweak, hconst_grad, sub_zero]
  -- Step 3: Split `∇ φ = η ∇ u + (u - c) ∇ η` and isolate the two integrals.
  have hsplit_eq : ∀ x, ⟪∇ f (∇ u x) - ∇ f 0, ∇ φ x⟫_ℝ =
      η x * ⟪∇ f (∇ u x) - ∇ f 0, ∇ u x⟫_ℝ +
        (u x - c) * ⟪∇ f (∇ u x) - ∇ f 0, ∇ η x⟫_ℝ := fun x ↦ by
    rw [hgrad_φ x, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp_rw [hsplit_eq] at hsub_int
  have hV_cont : Continuous (fun x ↦ ∇ f (∇ u x) - ∇ f 0) :=
    ((hf.continuous_gradient two_ne_zero).comp (hu.continuous_gradient two_ne_zero)).sub
      continuous_const
  have ha_int : Integrable (fun x ↦ η x * ⟪∇ f (∇ u x) - ∇ f 0, ∇ u x⟫_ℝ) :=
    (hη.continuous.mul (Continuous.inner hV_cont
      (hu.continuous_gradient two_ne_zero))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun x hx ↦
        subset_tsupport η (left_ne_zero_of_mul hx))
  have hb_int : Integrable (fun x ↦ (u x - c) * ⟪∇ f (∇ u x) - ∇ f 0, ∇ η x⟫_ℝ) :=
    ((hu.continuous.sub continuous_const).mul (Continuous.inner hV_cont
      (hη.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hη_supp.gradient.isCompact fun x hx ↦
        subset_tsupport (∇ η) fun h0 ↦ by
          dsimp [Function.support] at hx
          rw [h0, inner_zero_right, mul_zero] at hx
          exact hx rfl)
  rw [integral_add ha_int hb_int] at hsub_int
  exact eq_neg_of_add_eq_zero_left hsub_int

end PaperLib.DirectionalCaccioppoli
