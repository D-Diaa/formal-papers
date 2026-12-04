module

public import PaperLib.Analysis.PDE.MongeAmpere.BarrierEstimate
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Quantitative Uniformly Convex Domain Geometry and `C³` Boundary Taylor Bounds

This module provides reusable domain-geometry and analytic infrastructure for global
Monge–Ampère boundary regularity on a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ`:

* `taylor_segment_of_contDiffOn_three`: 2nd- and 3rd-order Lagrange Taylor identities along a
  segment inside an open set for a `C³` scalar function;
* `exists_grad_hess_extension_of_contDiffOn_three`: `Mφ`-Lipschitz extensions of `∇ φ` and
  `D² φ` to `closure Ω` together with symmetry and 1st- and 2nd-order Taylor remainder bounds;
* `exists_uniformConvex_geometry`: uniform quantitative bounds on a `C³` uniformly convex
  defining function `ρ`, including interior tangent discs `{z₀ + δ e₁ + y' | ‖y'‖ ≤ c √δ} ⊆ Ω`;
* `exists_boundary_curve_point`: IVT construction of boundary points `z₀ + s v + t e₁ ∈ frontier Ω`
  along any unit tangent direction `v ⊥ ∇ ρ z₀` with `0 < t < (M_H / c_g) s²`;
* `measure_boundary_strip_le`: homothety bound `volume {y ∈ Ω | -r < ρ y} ≤ C_vol * r`;
* `integral_mul_laplacian_eq_neg_integral_inner_gradient_on`: Green's first identity on `Ω` for
  compactly supported `C¹` test functions with `tsupport ψ ⊆ Ω`.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace Laplacian MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

/-! ### 1D Rolle–Taylor helpers and `C³` extension of `φ` to `closure Ω` -/

section TaylorAndExtension

/-- Second-order Lagrange Taylor identity on `[0, 1]` from two applications of Rolle's theorem. -/
private lemma taylor_order_two_unit {g g' g'' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hg' : ContinuousOn g' (Icc 0 1))
    (hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g' (g'' t) t) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1, g 1 - g 0 - g' 0 = (1 / 2) * g'' ξ := by
  set R : ℝ := g 1 - g 0 - g' 0
  set h : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t - R * t ^ 2
  set h' : ℝ → ℝ := fun t ↦ g' t - g' 0 - 2 * R * t
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    ((hg.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hh'_cont : ContinuousOn h' (Icc 0 1) :=
    (hg'.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
  have hh_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ g s - g 0 - g' 0 * s) (g' t - g' 0 * 1) t :=
      ((hd1 t (Ioo_subset_Icc_self ht)).sub_const (g 0)).sub
        ((hasDerivAt_id t).const_mul (g' 0))
    have h2 : HasDerivAt (fun s ↦ R * s ^ 2) (R * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul R
    exact (h1.sub h2).congr_deriv (by dsimp only [h']; norm_num; ring)
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : h 1 = 0 := by simp [h, R]
  obtain ⟨c₁, hc₁, hhc₁⟩ := exists_hasDerivAt_eq_zero zero_lt_one hh_cont (hh0.trans hh1.symm)
    hh_deriv
  have hh'_deriv : ∀ t ∈ Ioo (0 : ℝ) c₁, HasDerivAt h' (g'' t - 2 * R) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ g' s - g' 0) (g'' t) t :=
      (hd2 t ⟨ht.1, ht.2.trans hc₁.2⟩).sub_const (g' 0)
    have h2 : HasDerivAt (fun s ↦ 2 * R * s) (2 * R * 1) t :=
      (hasDerivAt_id t).const_mul (2 * R)
    exact (h1.sub h2).congr_deriv (by ring)
  have hh'0 : h' 0 = 0 := by simp [h']
  obtain ⟨ξ, hξ, hh''ξ⟩ := exists_hasDerivAt_eq_zero hc₁.1
    (hh'_cont.mono (Icc_subset_Icc_right hc₁.2.le)) (hh'0.trans hhc₁.symm) hh'_deriv
  exact ⟨ξ, ⟨hξ.1, hξ.2.trans hc₁.2⟩, by dsimp only [R] at hh''ξ ⊢; linarith⟩

/-- Third-order Lagrange Taylor identity on `[0, 1]` from three applications of Rolle's theorem. -/
private lemma taylor_order_three_unit {g g' g'' g''' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hg' : ContinuousOn g' (Icc 0 1))
    (hg'' : ContinuousOn g'' (Icc 0 1))
    (hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hd3 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g'' (g''' t) t) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1, g 1 - g 0 - g' 0 - (1 / 2) * g'' 0 = (1 / 6) * g''' ξ := by
  set R : ℝ := g 1 - g 0 - g' 0 - (1 / 2) * g'' 0
  set h : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t - (1 / 2) * g'' 0 * t ^ 2 - R * t ^ 3
  set h' : ℝ → ℝ := fun t ↦ g' t - g' 0 - g'' 0 * t - 3 * R * t ^ 2
  set h'' : ℝ → ℝ := fun t ↦ g'' t - g'' 0 - 6 * R * t
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    (((hg.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))).sub
      (continuousOn_const.mul (continuousOn_id.pow 3))
  have hh'_cont : ContinuousOn h' (Icc 0 1) :=
    ((hg'.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hh''_cont : ContinuousOn h'' (Icc 0 1) :=
    (hg''.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
  have hh_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have h1 := (((hd1 t (Ioo_subset_Icc_self ht)).sub_const (g 0)).sub
      ((hasDerivAt_id t).const_mul (g' 0))).sub
      ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * g'' 0))
    have h2 := (hasDerivAt_pow 3 t).const_mul R
    exact (h1.sub h2).congr_deriv (by dsimp only [h']; norm_num; ring)
  have hh'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have h1 := ((hd2 t (Ioo_subset_Icc_self ht)).sub_const (g' 0)).sub
      ((hasDerivAt_id t).const_mul (g'' 0))
    have h2 := (hasDerivAt_pow 2 t).const_mul (3 * R)
    exact (h1.sub h2).congr_deriv (by dsimp only [h'']; norm_num; ring)
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : h 1 = 0 := by simp [h, R]
  obtain ⟨c₁, hc₁, hhc₁⟩ := exists_hasDerivAt_eq_zero zero_lt_one hh_cont (hh0.trans hh1.symm)
    hh_deriv
  have hh'0 : h' 0 = 0 := by simp [h']
  obtain ⟨c₂, hc₂, hhc₂⟩ := exists_hasDerivAt_eq_zero hc₁.1
    (hh'_cont.mono (Icc_subset_Icc_right hc₁.2.le)) (hh'0.trans hhc₁.symm)
    (fun t ht ↦ hh'_deriv t ⟨ht.1, ht.2.trans hc₁.2⟩)
  have hh''0 : h'' 0 = 0 := by simp [h'']
  have hh''_deriv : ∀ t ∈ Ioo (0 : ℝ) c₂, HasDerivAt h'' (g''' t - 6 * R) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ g'' s - g'' 0) (g''' t) t :=
      (hd3 t ⟨ht.1, ht.2.trans (hc₂.2.trans hc₁.2)⟩).sub_const (g'' 0)
    have h2 : HasDerivAt (fun s ↦ 6 * R * s) (6 * R * 1) t :=
      (hasDerivAt_id t).const_mul (6 * R)
    exact (h1.sub h2).congr_deriv (by ring)
  obtain ⟨ξ, hξ, hh'''ξ⟩ := exists_hasDerivAt_eq_zero hc₂.1
    (hh''_cont.mono (Icc_subset_Icc_right (hc₂.2.le.trans hc₁.2.le))) (hh''0.trans hhc₂.symm)
    hh''_deriv
  exact ⟨ξ, ⟨hξ.1, hξ.2.trans (hc₂.2.trans hc₁.2)⟩, by dsimp only [R] at hh'''ξ ⊢; linarith⟩

/-- Second- and third-order Lagrange Taylor identities along a segment inside an open set
for a `C³` scalar function on `EuclideanSpace ℝ (Fin n)`. -/
theorem taylor_segment_of_contDiffOn_three {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hUo : IsOpen U) (hf : ContDiffOn ℝ 3 f U)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    (∃ ξ ∈ Ioo (0 : ℝ) 1,
      f y - f x - ⟪∇ f x, y - x⟫_ℝ =
        (1 / 2) * ⟪fderiv ℝ (∇ f) (x + ξ • (y - x)) (y - x), y - x⟫_ℝ) ∧
    (∃ ξ ∈ Ioo (0 : ℝ) 1,
      f y - f x - ⟪∇ f x, y - x⟫_ℝ - (1 / 2) * ⟪fderiv ℝ (∇ f) x (y - x), y - x⟫_ℝ =
        (1 / 6) * iteratedFDeriv ℝ 3 f (x + ξ • (y - x)) ![y - x, y - x, y - x]) := by
  set v : EuclideanSpace ℝ (Fin n) := y - x
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  have hγ_d : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  set g : ℝ → ℝ := fun t ↦ f (γ t)
  set g' : ℝ → ℝ := fun t ↦ ⟪∇ f (γ t), v⟫_ℝ
  set g'' : ℝ → ℝ := fun t ↦ ⟪fderiv ℝ (∇ f) (γ t) v, v⟫_ℝ
  set g''' : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 3 f (γ t) ![v, v, v]
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hdf := (hf.contDiffAt (hUo.mem_nhds (hseg t ht))).differentiableAt (by norm_num)
    have hcomp := hdf.hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    simpa only [g, g', Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have hcd := hf.contDiffAt (hUo.mem_nhds (hseg t ht))
    have hdg : DifferentiableAt ℝ (∇ f) (γ t) :=
      ((hcd.of_le (by norm_num)).eventually_differentiableAt_gradient le_rfl).self_of_nhds
    have hcomp := hdg.hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, v⟫_ℝ)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) v) (∇ f (γ t)) := by
      convert ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) v).hasFDerivAt
        (x := ∇ f (γ t)) using 1
      ext w
      simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simpa only [g', g'', Function.comp_def, InnerProductSpace.toDual_apply_apply,
      real_inner_comm] using hlin.comp_hasDerivAt t hcomp
  have hd3 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g'' (g''' t) t := fun t ht ↦ by
    have hcd := hf.contDiffAt (hUo.mem_nhds (hseg t ht))
    have hg''_eq : g'' =ᶠ[𝓝 t] fun s ↦ iteratedFDeriv ℝ 2 f (γ s) ![v, v] := by
      have hev : ∀ᶠ s in 𝓝 t, γ s ∈ U :=
        (hγ_d t).continuousAt.eventually (hUo.mem_nhds (hseg t ht))
      filter_upwards [hev] with s _
      dsimp only [g'']
      rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left,
        iteratedFDeriv_two_apply]
      rfl
    have hcd2 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 f) (γ t) :=
      hcd.iteratedFDeriv_right (m := 1) (by norm_num)
    have hd_it2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) (γ t) :=
      hcd2.differentiableAt one_ne_zero
    have hcomp := hd_it2.hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have heval := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ ![v, v]).hasFDerivAt.comp_hasDerivAt t hcomp
    have hderiv_val : (fderiv ℝ (iteratedFDeriv ℝ 2 f) (γ t) v) ![v, v] = g''' t := by
      dsimp only [g''']
      have hsucc := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (n := 2) (x := γ t)
        (m := ![v, v, v])
      rw [hsucc]
      congr 1
    rw [← hderiv_val]
    exact heval.congr_of_eventuallyEq hg''_eq
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    fun t ht ↦ (hd1 t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Icc 0 1) :=
    fun t ht ↦ (hd2 t ht).continuousAt.continuousWithinAt
  have hg''_cont : ContinuousOn g'' (Icc 0 1) :=
    fun t ht ↦ (hd3 t ht).continuousAt.continuousWithinAt
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ, v]
  refine ⟨?_, ?_⟩
  · obtain ⟨ξ, hξ, hEq⟩ := taylor_order_two_unit hg_cont hg'_cont hd1
      (fun t ht ↦ hd2 t (Ioo_subset_Icc_self ht))
    exact ⟨ξ, hξ, by simpa only [g, g', g'', hγ0, hγ1] using hEq⟩
  · obtain ⟨ξ, hξ, hEq⟩ := taylor_order_three_unit hg_cont hg'_cont hg''_cont hd1 hd2
      (fun t ht ↦ hd3 t (Ioo_subset_Icc_self ht))
    exact ⟨ξ, hξ, by simpa only [g, g', g'', g''', hγ0, hγ1] using hEq⟩

/-- Every Lipschitz function on a set into a complete metric space extends to a Lipschitz function
on the closure with the same Lipschitz constant. -/
private lemma exists_lipschitzOn_closure_extension {E F : Type*} [PseudoMetricSpace E]
    [MetricSpace F] [CompleteSpace F] [Nonempty F] {s : Set E} {K : ℝ≥0} {f : E → F}
    (hf : LipschitzOnWith K f s) :
    ∃ g : E → F, Set.EqOn g f s ∧ LipschitzOnWith K g (closure s) := by
  let g : E → F := fun x ↦ limUnder (𝓝[s] x) f
  have htend : ∀ x ∈ closure s, Tendsto f (𝓝[s] x) (𝓝 (g x)) := fun x hx ↦ by
    have hnb : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hcauchy : Cauchy (Filter.map f (𝓝[s] x)) := by
      rw [Metric.cauchy_iff]
      refine ⟨hnb.map f, fun ε hε ↦ ?_⟩
      set δ : ℝ := ε / ((K : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      refine ⟨f '' (s ∩ ball x (δ / 2)), image_mem_map
        (inter_mem_nhdsWithin s (ball_mem_nhds x (half_pos hδ))), ?_⟩
      rintro _ ⟨a, ⟨has, haB⟩, rfl⟩ _ ⟨b, ⟨hbs, hbB⟩, rfl⟩
      calc dist (f a) (f b) ≤ (K : ℝ) * dist a b := hf.dist_le_mul a has b hbs
        _ ≤ (K : ℝ) * (dist a x + dist x b) :=
            mul_le_mul_of_nonneg_left (dist_triangle a x b) K.coe_nonneg
        _ < ((K : ℝ) + 1) * δ := by
            have hax : dist a x < δ / 2 := mem_ball.1 haB
            have hxb : dist x b < δ / 2 := by rw [dist_comm]; exact mem_ball.1 hbB
            nlinarith [K.coe_nonneg]
        _ = ε := mul_div_cancel₀ ε (by positivity)
    obtain ⟨y, hy⟩ := CompleteSpace.complete hcauchy
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  have heq : Set.EqOn g f s := fun x hx ↦ by
    have h1 := htend x (subset_closure hx)
    have h2 : Tendsto f (𝓝[s] x) (𝓝 (f x)) := hf.continuousOn.continuousWithinAt hx
    have hnb : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
    exact tendsto_nhds_unique h1 h2
  have hlip : LipschitzOnWith K g (closure s) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hnbx : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hnby : (𝓝[s] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
    have hnb : ((𝓝[s] x) ×ˢ (𝓝[s] y)).NeBot := hnbx.prod hnby
    have h1 : Tendsto (fun p : E × E ↦ dist (f p.1) (f p.2)) ((𝓝[s] x) ×ˢ (𝓝[s] y))
        (𝓝 (dist (g x) (g y))) :=
      ((htend x hx).comp tendsto_fst).dist ((htend y hy).comp tendsto_snd)
    have h2 : Tendsto (fun p : E × E ↦ (K : ℝ) * dist p.1 p.2) ((𝓝[s] x) ×ˢ (𝓝[s] y))
        (𝓝 ((K : ℝ) * dist x y)) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_fst).dist
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_snd) |>.const_mul (K : ℝ)
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    exact hf.dist_le_mul p.1 hp.1 p.2 hp.2
  exact ⟨g, heq, hlip⟩

/-- `Mφ`-Lipschitz extensions of `∇ φ` and `fderiv ℝ (∇ φ)` from an open convex set `Ω` to
`closure Ω`, with symmetry of the extended Hessian and 1st- and 2nd-order Taylor bounds on
`closure Ω`. -/
theorem exists_grad_hess_extension_of_contDiffOn_three {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hMφ : 0 ≤ Mφ)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 3 φ Ω)
    (hφ_b : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) :
    ∃ (g_φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (H_φ : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ Ω, g_φ x = ∇ φ x ∧ H_φ x = fderiv ℝ (∇ φ) x) ∧
      (∀ x ∈ closure Ω, ‖g_φ x‖ ≤ Mφ ∧ ‖H_φ x‖ ≤ Mφ) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        ‖g_φ y - g_φ x‖ ≤ Mφ * ‖y - x‖ ∧ ‖H_φ y - H_φ x‖ ≤ Mφ * ‖y - x‖) ∧
      (∀ x ∈ closure Ω, ∀ v w, ⟪H_φ x v, w⟫_ℝ = ⟪v, H_φ x w⟫_ℝ) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |φ y - φ x - ⟪g_φ x, y - x⟫_ℝ| ≤ (Mφ / 2) * ‖y - x‖ ^ 2) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |φ y - φ x - ⟪g_φ x, y - x⟫_ℝ - (1 / 2) * ⟪H_φ x (y - x), y - x⟫_ℝ| ≤
          (Mφ / 6) * ‖y - x‖ ^ 3) := by
  let E := EuclideanSpace ℝ (Fin n)
  let toD := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have htoD_le : ‖toD‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp [toD]
  have hnorm_H : ∀ x ∈ Ω, ‖fderiv ℝ (∇ φ) x‖ ≤ Mφ := fun x hx ↦ by
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x :=
      ((hφ_cd.contDiffAt (hΩo.mem_nhds hx)).of_le (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)
    have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x := hcd1.differentiableAt one_ne_zero
    have hfd_eq : fderiv ℝ (∇ φ) x = toD.comp (fderiv ℝ (fderiv ℝ φ) x) :=
      (toD.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    rw [hfd_eq]
    calc ‖toD.comp (fderiv ℝ (fderiv ℝ φ) x)‖
        ≤ ‖toD‖ * ‖fderiv ℝ (fderiv ℝ φ) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ φ) x‖ :=
          mul_le_mul_of_nonneg_right htoD_le (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 2 φ x‖ := by
          rw [one_mul, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      _ ≤ Mφ := hφ_b 2 (by omega) x hx
  have hnorm_DH : ∀ x ∈ Ω, ‖fderiv ℝ (fderiv ℝ (∇ φ)) x‖ ≤ Mφ := fun x hx ↦ by
    have hfd_eq : fderiv ℝ (∇ φ) =ᶠ[𝓝 x] fun y ↦ toD.comp (fderiv ℝ (fderiv ℝ φ) y) := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      have hdf : DifferentiableAt ℝ (fderiv ℝ φ) y :=
        (((hφ_cd.contDiffAt (hΩo.mem_nhds hy)).of_le (m := 2) (by norm_num)).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact (toD.hasFDerivAt.comp y hdf.hasFDerivAt).fderiv
    have hdf2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) x := by
      have hcd2 : ContDiffAt ℝ 2 (fderiv ℝ φ) x :=
        (hφ_cd.contDiffAt (hΩo.mem_nhds hx)).fderiv_right (m := 2) (by norm_num)
      exact (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfd2_eq : fderiv ℝ (fderiv ℝ (∇ φ)) x =
        ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) toD).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x) := by
      rw [hfd_eq.fderiv_eq]
      exact (((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) toD).hasFDerivAt.comp x
        hdf2.hasFDerivAt).fderiv
    rw [hfd2_eq]
    have hcomp_norm : ‖(ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) toD‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
      rw [one_mul]
      calc ‖toD.comp L‖ ≤ ‖toD‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖L‖ := mul_le_mul_of_nonneg_right htoD_le (norm_nonneg _)
        _ = ‖L‖ := one_mul _
    calc ‖((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) toD).comp
            (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x)‖
        ≤ ‖(ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) toD‖ *
            ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x‖ :=
          mul_le_mul_of_nonneg_right hcomp_norm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 3 φ x‖ := by
          rw [one_mul, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv,
            norm_iteratedFDeriv_fderiv]
      _ ≤ Mφ := hφ_b 3 (by omega) x hx
  have hlip_g : LipschitzOnWith Mφ.toNNReal (∇ φ) Ω := by
    refine hΩc.lipschitzOnWith_of_nnNorm_fderivWithin_le (𝕜 := ℝ) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hdg := (((hφ_cd.contDiffAt (hΩo.mem_nhds hx)).of_le (m := 2)
        (by norm_num)).eventually_differentiableAt_gradient le_rfl).self_of_nhds
      exact hdg.differentiableWithinAt
    · rw [fderivWithin_of_isOpen hΩo hx, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.coe_toNNReal Mφ hMφ]
      exact hnorm_H x hx
  have hlip_H : LipschitzOnWith Mφ.toNNReal (fderiv ℝ (∇ φ)) Ω := by
    refine hΩc.lipschitzOnWith_of_nnNorm_fderivWithin_le (𝕜 := ℝ) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hfd_eq : fderiv ℝ (∇ φ) =ᶠ[𝓝 x] fun y ↦ toD.comp (fderiv ℝ (fderiv ℝ φ) y) := by
        filter_upwards [hΩo.mem_nhds hx] with y hy
        have hdf : DifferentiableAt ℝ (fderiv ℝ φ) y :=
          (((hφ_cd.contDiffAt (hΩo.mem_nhds hy)).of_le (m := 2) (by norm_num)).fderiv_right
            (m := 1) (by norm_num)).differentiableAt one_ne_zero
        exact (toD.hasFDerivAt.comp y hdf.hasFDerivAt).fderiv
      have hdf2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) x := by
        have hcd2 : ContDiffAt ℝ 2 (fderiv ℝ φ) x :=
          (hφ_cd.contDiffAt (hΩo.mem_nhds hx)).fderiv_right (m := 2) (by norm_num)
        exact (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact (((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) toD).differentiableAt.comp x
        hdf2).congr_of_eventuallyEq hfd_eq |>.differentiableWithinAt
    · rw [fderivWithin_of_isOpen hΩo hx, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.coe_toNNReal Mφ hMφ]
      exact hnorm_DH x hx
  obtain ⟨g_φ, hg_eq, hg_lip⟩ := exists_lipschitzOn_closure_extension hlip_g
  obtain ⟨H_φ, hH_eq, hH_lip⟩ := exists_lipschitzOn_closure_extension hlip_H
  have hg_cont : ContinuousOn g_φ (closure Ω) := hg_lip.continuousOn
  have hH_cont : ContinuousOn H_φ (closure Ω) := hH_lip.continuousOn
  have hbd_cl : ∀ x ∈ closure Ω, ‖g_φ x‖ ≤ Mφ ∧ ‖H_φ x‖ ≤ Mφ := fun x hx ↦ by
    have hnb : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have ht1 : Tendsto (fun y ↦ ‖g_φ y‖) (𝓝[Ω] x) (𝓝 ‖g_φ x‖) :=
      ((hg_cont x hx).mono_left (nhdsWithin_mono x subset_closure)).norm
    have ht2 : Tendsto (fun y ↦ ‖H_φ y‖) (𝓝[Ω] x) (𝓝 ‖H_φ x‖) :=
      ((hH_cont x hx).mono_left (nhdsWithin_mono x subset_closure)).norm
    refine ⟨le_of_tendsto ht1 ?_, le_of_tendsto ht2 ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hg_eq hy, norm_gradient_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
      exact hφ_b 1 (by omega) y hy
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hH_eq hy]; exact hnorm_H y hy
  have hlip_cl : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖g_φ y - g_φ x‖ ≤ Mφ * ‖y - x‖ ∧ ‖H_φ y - H_φ x‖ ≤ Mφ * ‖y - x‖ := fun x hx y hy ↦ by
    have h1 := hg_lip.dist_le_mul y hy x hx
    have h2 := hH_lip.dist_le_mul y hy x hx
    simp only [dist_eq_norm, Real.coe_toNNReal Mφ hMφ] at h1 h2
    exact ⟨h1, h2⟩
  have hsym_cl : ∀ x ∈ closure Ω, ∀ v w, ⟪H_φ x v, w⟫_ℝ = ⟪v, H_φ x w⟫_ℝ := fun x hx v w ↦ by
    have hnb : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hH_t : Tendsto H_φ (𝓝[Ω] x) (𝓝 (H_φ x)) :=
      (hH_cont x hx).mono_left (nhdsWithin_mono x subset_closure)
    have ht1 : Tendsto (fun y ↦ ⟪H_φ y v, w⟫_ℝ) (𝓝[Ω] x) (𝓝 ⟪H_φ x v, w⟫_ℝ) :=
      (((ContinuousLinearMap.apply ℝ E v).continuous.tendsto (H_φ x)).comp hH_t).inner
        tendsto_const_nhds
    have ht2 : Tendsto (fun y ↦ ⟪v, H_φ y w⟫_ℝ) (𝓝[Ω] x) (𝓝 ⟪v, H_φ x w⟫_ℝ) :=
      tendsto_const_nhds.inner
        (((ContinuousLinearMap.apply ℝ E w).continuous.tendsto (H_φ x)).comp hH_t)
    refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hH_eq hy, TauCeti.fderiv_gradient]
    exact (((hφ_cd.contDiffAt (hΩo.mem_nhds hy)).of_le (m := 2)
      (by norm_num)).isSelfAdjoint_hessianOperator.isSymmetric v w).symm
  have htay_Ω : ∀ x ∈ Ω, ∀ y ∈ Ω,
      |φ y - φ x - ⟪g_φ x, y - x⟫_ℝ| ≤ (Mφ / 2) * ‖y - x‖ ^ 2 ∧
      |φ y - φ x - ⟪g_φ x, y - x⟫_ℝ - (1 / 2) * ⟪H_φ x (y - x), y - x⟫_ℝ| ≤
        (Mφ / 6) * ‖y - x‖ ^ 3 := fun x hx y hy ↦ by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht ↦ by
      have hc := hΩc hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
      have hid : (1 - t) • x + t • y = x + t • (y - x) := by module
      rwa [hid] at hc
    obtain ⟨⟨ξ₂, hξ₂, hEq₂⟩, ⟨ξ₃, hξ₃, hEq₃⟩⟩ :=
      taylor_segment_of_contDiffOn_three hΩo hφ_cd hseg
    rw [hg_eq hx, hH_eq hx]
    refine ⟨?_, ?_⟩
    · rw [hEq₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hξΩ : x + ξ₂ • (y - x) ∈ Ω := hseg ξ₂ (Ioo_subset_Icc_self hξ₂)
      have h1 : |⟪fderiv ℝ (∇ φ) (x + ξ₂ • (y - x)) (y - x), y - x⟫_ℝ| ≤
          Mφ * ‖y - x‖ ^ 2 := by
        calc |⟪fderiv ℝ (∇ φ) (x + ξ₂ • (y - x)) (y - x), y - x⟫_ℝ|
            ≤ ‖fderiv ℝ (∇ φ) (x + ξ₂ • (y - x)) (y - x)‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖fderiv ℝ (∇ φ) (x + ξ₂ • (y - x))‖ * ‖y - x‖) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (Mφ * ‖y - x‖) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hnorm_H _ hξΩ) (norm_nonneg _)) (norm_nonneg _)
          _ = Mφ * ‖y - x‖ ^ 2 := by ring
      linarith
    · rw [hEq₃, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      have hξΩ : x + ξ₃ • (y - x) ∈ Ω := hseg ξ₃ (Ioo_subset_Icc_self hξ₃)
      have h1 : |iteratedFDeriv ℝ 3 φ (x + ξ₃ • (y - x)) ![y - x, y - x, y - x]| ≤
          Mφ * ‖y - x‖ ^ 3 := by
        calc |iteratedFDeriv ℝ 3 φ (x + ξ₃ • (y - x)) ![y - x, y - x, y - x]|
            ≤ ‖iteratedFDeriv ℝ 3 φ (x + ξ₃ • (y - x))‖ *
                ∏ k : Fin 3, ‖(![y - x, y - x, y - x] : Fin 3 → E) k‖ :=
              (iteratedFDeriv ℝ 3 φ _).le_opNorm _
          _ = ‖iteratedFDeriv ℝ 3 φ (x + ξ₃ • (y - x))‖ * ‖y - x‖ ^ 3 := by
              simp [Fin.prod_univ_three, pow_three, mul_assoc]
          _ ≤ Mφ * ‖y - x‖ ^ 3 :=
              mul_le_mul_of_nonneg_right (hφ_b 3 (by omega) _ hξΩ) (pow_nonneg (norm_nonneg _) 3)
      linarith
  have htay_cl : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |φ y - φ x - ⟪g_φ x, y - x⟫_ℝ| ≤ (Mφ / 2) * ‖y - x‖ ^ 2 ∧
      |φ y - φ x - ⟪g_φ x, y - x⟫_ℝ - (1 / 2) * ⟪H_φ x (y - x), y - x⟫_ℝ| ≤
        (Mφ / 6) * ‖y - x‖ ^ 3 := fun x hx y hy ↦ by
    have hnb : ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)).NeBot :=
      (mem_closure_iff_nhdsWithin_neBot.1 hx).prod (mem_closure_iff_nhdsWithin_neBot.1 hy)
    have htx : Tendsto (fun p : E × E ↦ p.1) ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝[closure Ω] x) :=
      (tendsto_id.mono_left (nhdsWithin_mono x subset_closure)).comp tendsto_fst
    have hty : Tendsto (fun p : E × E ↦ p.2) ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝[closure Ω] y) :=
      (tendsto_id.mono_left (nhdsWithin_mono y subset_closure)).comp tendsto_snd
    have ht_diff : Tendsto (fun p : E × E ↦ p.2 - p.1) ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝 (y - x)) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_snd).sub
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_fst)
    have ht_φx : Tendsto (fun p : E × E ↦ φ p.1) ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝 (φ x)) :=
      Tendsto.comp (hφ_c x hx) htx
    have ht_φy : Tendsto (fun p : E × E ↦ φ p.2) ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝 (φ y)) :=
      Tendsto.comp (hφ_c y hy) hty
    have ht_gx : Tendsto (fun p : E × E ↦ g_φ p.1) ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝 (g_φ x)) :=
      Tendsto.comp (hg_cont x hx) htx
    have ht_Hx : Tendsto (fun p : E × E ↦ H_φ p.1) ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝 (H_φ x)) :=
      Tendsto.comp (hH_cont x hx) htx
    refine ⟨?_, ?_⟩
    · have hl : Tendsto (fun p : E × E ↦ |φ p.2 - φ p.1 - ⟪g_φ p.1, p.2 - p.1⟫_ℝ|)
          ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝 |φ y - φ x - ⟪g_φ x, y - x⟫_ℝ|) :=
        ((ht_φy.sub ht_φx).sub (ht_gx.inner ht_diff)).abs
      have hr : Tendsto (fun p : E × E ↦ (Mφ / 2) * ‖p.2 - p.1‖ ^ 2)
          ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝 ((Mφ / 2) * ‖y - x‖ ^ 2)) :=
        (ht_diff.norm.pow 2).const_mul (Mφ / 2)
      refine le_of_tendsto_of_tendsto hl hr ?_
      filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      exact (htay_Ω p.1 hp.1 p.2 hp.2).1
    · have ht_apply : Tendsto (fun p : E × E ↦ H_φ p.1 (p.2 - p.1))
          ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝 (H_φ x (y - x))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto
          (H_φ x, y - x)).comp (ht_Hx.prodMk_nhds ht_diff)
      have hl : Tendsto (fun p : E × E ↦
            |φ p.2 - φ p.1 - ⟪g_φ p.1, p.2 - p.1⟫_ℝ -
              (1 / 2) * ⟪H_φ p.1 (p.2 - p.1), p.2 - p.1⟫_ℝ|)
          ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y))
          (𝓝 |φ y - φ x - ⟪g_φ x, y - x⟫_ℝ - (1 / 2) * ⟪H_φ x (y - x), y - x⟫_ℝ|) :=
        (((ht_φy.sub ht_φx).sub (ht_gx.inner ht_diff)).sub
          ((ht_apply.inner ht_diff).const_mul (1 / 2))).abs
      have hr : Tendsto (fun p : E × E ↦ (Mφ / 6) * ‖p.2 - p.1‖ ^ 3)
          ((𝓝[Ω] x) ×ˢ (𝓝[Ω] y)) (𝓝 ((Mφ / 6) * ‖y - x‖ ^ 3)) :=
        (ht_diff.norm.pow 3).const_mul (Mφ / 6)
      refine le_of_tendsto_of_tendsto hl hr ?_
      filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      exact (htay_Ω p.1 hp.1 p.2 hp.2).2
  exact ⟨g_φ, H_φ, fun x hx ↦ ⟨hg_eq hx, hH_eq hx⟩, hbd_cl, hlip_cl, hsym_cl,
    fun x hx y hy ↦ (htay_cl x hx y hy).1, fun x hx y hy ↦ (htay_cl x hx y hy).2⟩

end TaylorAndExtension

/-! ### Quantitative geometry of a `C³` uniformly convex defining function -/

section UniformConvexGeometry

/-- Quantitative geometry of a `C³` uniformly convex defining function `ρ` on `closure Ω`:
gradient bounds on `frontier Ω` and `closure Ω`, Hessian/3rd-derivative bounds on a uniform
neighborhood `closedBall x δ_W ⊆ W`, quadratic upper/lower Taylor bounds along `closure Ω`,
tangent interior discs `{z₀ + δ e₁ + y' | y' ⊥ e₁, ‖y'‖ ≤ c_slice √δ} ⊆ Ω`, and `C³` Taylor. -/
theorem exists_uniformConvex_geometry {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hn : 0 < n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hΩc : Convex ℝ Ω) (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfrρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) :
    ∃ (c_g M_g M_H M_3 δ_W r_slice c_slice : ℝ),
      0 < c_g ∧ c_g ≤ M_g ∧ 0 < M_H ∧ 0 < M_3 ∧ 0 < δ_W ∧ 0 < r_slice ∧ 0 < c_slice ∧
      (∀ z ∈ frontier Ω, c_g ≤ ‖∇ ρ z‖) ∧
      (∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M_g) ∧
      (∀ x ∈ closure Ω, closedBall x δ_W ⊆ W ∧
        ∀ y ∈ closedBall x δ_W, ‖fderiv ℝ (∇ ρ) y‖ ≤ M_H ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M_3) ∧
      (∀ z₀ ∈ frontier Ω,
        let e₁ := -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)
        (∀ y ∈ closure Ω,
          (c / 2) * ‖y - z₀‖ ^ 2 ≤ ρ y + ‖∇ ρ z₀‖ * ⟪y - z₀, e₁⟫_ℝ ∧
          ρ y + ‖∇ ρ z₀‖ * ⟪y - z₀, e₁⟫_ℝ ≤ (M_H / 2) * ‖y - z₀‖ ^ 2 ∧
          -ρ y ≤ M_g * ⟪y - z₀, e₁⟫_ℝ ∧
          (c / (2 * M_g)) * ‖y - z₀‖ ^ 2 ≤ ⟪y - z₀, e₁⟫_ℝ ∧
          |ρ y + ‖∇ ρ z₀‖ * ⟪y - z₀, e₁⟫_ℝ -
              (1 / 2) * ⟪fderiv ℝ (∇ ρ) z₀ (y - z₀), y - z₀⟫_ℝ| ≤ (M_3 / 6) * ‖y - z₀‖ ^ 3) ∧
        (∀ z ∈ frontier Ω, ⟪z - z₀, e₁⟫_ℝ ≤ (M_H / (2 * c_g)) * ‖z - z₀‖ ^ 2) ∧
        (∀ δ ∈ Ioc (0 : ℝ) r_slice, ∀ y' : EuclideanSpace ℝ (Fin n),
          ⟪y', e₁⟫_ℝ = 0 → ‖y'‖ ≤ c_slice * Real.sqrt δ → z₀ + δ • e₁ + y' ∈ Ω)) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hcomp_cl : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hcomp_fr : IsCompact (frontier Ω) := hcomp_cl.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hfr_ne : (frontier Ω).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΩne
    obtain ⟨t, _, hfr, _⟩ := exists_ray_hit_frontier hΩo hΩb hx₀
      (v := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) (by simp)
    exact ⟨_, hfr⟩
  have hgradρ_cont : ContinuousOn (∇ ρ) W :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hρ3.continuousOn_fderiv_of_isOpen hWo (by norm_num))
  have hhessρ_cont : ContinuousOn (fderiv ℝ (∇ ρ)) W := by
    have hcd1 : ContDiffOn ℝ 2 (∇ ρ) W :=
      (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
        (hρ3.fderiv_of_isOpen hWo (by norm_num))
    exact hcd1.continuousOn_fderiv_of_isOpen hWo (by norm_num)
  have h3ρ_cont : ContinuousOn (iteratedFDeriv ℝ 3 ρ) W := fun x hx ↦
    ((hρ3.contDiffAt (hWo.mem_nhds hx)).iteratedFDeriv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨zmin, hzmin_mem, hzmin⟩ := hcomp_fr.exists_isMinOn hfr_ne
    (hgradρ_cont.norm.mono (frontier_subset_closure.trans hclW))
  set c_g : ℝ := ‖∇ ρ zmin‖
  have hcg_pos : 0 < c_g := norm_pos_iff.2 (hfrρ zmin hzmin_mem).2
  have hcg_le : ∀ z ∈ frontier Ω, c_g ≤ ‖∇ ρ z‖ := fun z hz ↦ hzmin hz
  obtain ⟨M_g0, hMg0⟩ := hcomp_cl.exists_bound_of_continuousOn (hgradρ_cont.mono hclW)
  set M_g : ℝ := max c_g M_g0
  have hcg_Mg : c_g ≤ M_g := le_max_left _ _
  have hMg_le : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M_g := fun x hx ↦ (hMg0 x hx).trans (le_max_right _ _)
  obtain ⟨δ_W, hδW_pos, hδW_sub⟩ : ∃ δ > 0, ∀ x ∈ closure Ω, closedBall x δ ⊆ W := by
    by_cases hWc : Wᶜ.Nonempty
    · have hinf_cont : Continuous (fun x ↦ infDist x Wᶜ) := continuous_infDist_pt Wᶜ
      obtain ⟨xmin, hxmin_mem, hxmin⟩ := hcomp_cl.exists_isMinOn (hΩne.mono subset_closure)
        hinf_cont.continuousOn
      have hpos : 0 < infDist xmin Wᶜ :=
        (hWo.isClosed_compl.notMem_iff_infDist_pos hWc).1 (fun h ↦ h (hclW hxmin_mem))
      refine ⟨infDist xmin Wᶜ / 2, half_pos hpos, fun x hx y hy ↦ ?_⟩
      have hdist : dist y x < infDist x Wᶜ :=
        lt_of_le_of_lt (mem_closedBall.1 hy) (lt_of_lt_of_le (half_lt_self hpos) (hxmin hx))
      rw [dist_comm] at hdist
      exact by_contra fun hyW ↦ not_lt_of_ge (infDist_le_dist_of_mem hyW) hdist
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hWc
      exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by rw [hWc]; trivial⟩
  set K_W : Set (EuclideanSpace ℝ (Fin n)) := {y | infDist y (closure Ω) ≤ δ_W}
  have hKW_sub : K_W ⊆ W := fun y hy ↦ by
    obtain ⟨x, hx, hdist⟩ := hcomp_cl.exists_infDist_eq_dist (hΩne.mono subset_closure) y
    have hmem : y ∈ closedBall x δ_W := by
      rw [mem_closedBall, ← hdist]; exact hy
    exact hδW_sub x hx hmem
  have hKW_bdd : Bornology.IsBounded K_W := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R + δ_W)).subset
      fun y hy ↦ ?_
    obtain ⟨x, hx, hdist⟩ := hcomp_cl.exists_infDist_eq_dist (hΩne.mono subset_closure) y
    have hxR : dist x 0 ≤ R := mem_closedBall.1
      ((closure_minimal hR isClosed_closedBall) hx)
    rw [mem_closedBall]
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
      _ ≤ δ_W + R := add_le_add (by rw [← hdist]; exact hy) hxR
      _ = R + δ_W := add_comm _ _
  have hKW_cpt : IsCompact K_W := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_infDist_pt (closure Ω)) continuous_const) hKW_bdd
  obtain ⟨M_H0, hMH0⟩ := hKW_cpt.exists_bound_of_continuousOn (hhessρ_cont.mono hKW_sub)
  obtain ⟨M_30, hM30⟩ := hKW_cpt.exists_bound_of_continuousOn (h3ρ_cont.mono hKW_sub)
  set M_H : ℝ := max 1 M_H0
  set M_3 : ℝ := max 1 M_30
  have hMH_pos : 0 < M_H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM3_pos : 0 < M_3 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hball_bds : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W ∧
      ∀ y ∈ closedBall x δ_W, ‖fderiv ℝ (∇ ρ) y‖ ≤ M_H ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M_3 :=
    fun x hx ↦ ⟨hδW_sub x hx, fun y hy ↦ by
      have hyK : y ∈ K_W := (infDist_le_dist_of_mem hx).trans (mem_closedBall.1 hy)
      exact ⟨(hMH0 y hyK).trans (le_max_right _ _), (hM30 y hyK).trans (le_max_right _ _)⟩⟩
  set c_slice : ℝ := Real.sqrt (c_g / (2 * M_H))
  have hc_slice_pos : 0 < c_slice := Real.sqrt_pos.2 (by positivity)
  set r_slice : ℝ := min (min (c_g / (2 * M_H)) (δ_W / 2))
    (δ_W ^ 2 / (4 * (c_slice ^ 2 + 1)))
  have hr_slice_pos : 0 < r_slice := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨c_g, M_g, M_H, M_3, δ_W, r_slice, c_slice, hcg_pos, hcg_Mg, hMH_pos, hM3_pos,
    hδW_pos, hr_slice_pos, hc_slice_pos, hcg_le, hMg_le, hball_bds, fun z₀ hz₀ ↦ ?_⟩
  set g₀ := ∇ ρ z₀
  set e₁ := -(‖g₀‖⁻¹ • g₀)
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.2 (hfrρ z₀ hz₀).2
  have hρz₀ : ρ z₀ = 0 := (hfrρ z₀ hz₀).1
  have hinner_g₀ : ∀ v : EuclideanSpace ℝ (Fin n), ⟪g₀, v⟫_ℝ = -(‖g₀‖ * ⟪v, e₁⟫_ℝ) := fun v ↦ by
    dsimp only [e₁]
    rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
    field_simp [hg₀_pos.ne']
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg₀_pos.ne']
  have hcl_conv : Convex ℝ (closure Ω) := hΩc.closure
  have hz₀_cl : z₀ ∈ closure Ω := frontier_subset_closure hz₀
  have hcl_prop : ∀ y ∈ closure Ω,
      (c / 2) * ‖y - z₀‖ ^ 2 ≤ ρ y + ‖g₀‖ * ⟪y - z₀, e₁⟫_ℝ ∧
      ρ y + ‖g₀‖ * ⟪y - z₀, e₁⟫_ℝ ≤ (M_H / 2) * ‖y - z₀‖ ^ 2 ∧
      -ρ y ≤ M_g * ⟪y - z₀, e₁⟫_ℝ ∧
      (c / (2 * M_g)) * ‖y - z₀‖ ^ 2 ≤ ⟪y - z₀, e₁⟫_ℝ ∧
      |ρ y + ‖g₀‖ * ⟪y - z₀, e₁⟫_ℝ -
          (1 / 2) * ⟪fderiv ℝ (∇ ρ) z₀ (y - z₀), y - z₀⟫_ℝ| ≤ (M_3 / 6) * ‖y - z₀‖ ^ 3 :=
    fun y hy ↦ by
      have hseg_cl : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (y - z₀) ∈ closure Ω := fun t ht ↦ by
        have h1 := hcl_conv hz₀_cl hy (sub_nonneg.2 ht.2) ht.1 (by ring)
        have hid : (1 - t) • z₀ + t • y = z₀ + t • (y - z₀) := by module
        rwa [hid] at h1
      obtain ⟨⟨ξ₂, hξ₂, hEq₂⟩, ⟨ξ₃, hξ₃, hEq₃⟩⟩ :=
        taylor_segment_of_contDiffOn_three hWo hρ3 (fun t ht ↦ hclW (hseg_cl t ht))
      rw [hρz₀, sub_zero, hinner_g₀ (y - z₀), sub_neg_eq_add] at hEq₂ hEq₃
      have hξ₂_cl : z₀ + ξ₂ • (y - z₀) ∈ closure Ω := hseg_cl ξ₂ (Ioo_subset_Icc_self hξ₂)
      have hξ₃_cl : z₀ + ξ₃ • (y - z₀) ∈ closure Ω := hseg_cl ξ₃ (Ioo_subset_Icc_self hξ₃)
      have hlo : (c / 2) * ‖y - z₀‖ ^ 2 ≤ ρ y + ‖g₀‖ * ⟪y - z₀, e₁⟫_ℝ := by
        rw [hEq₂]
        have h1 := hhessρ _ (hclW hξ₂_cl) (y - z₀)
        linarith
      have hhi : ρ y + ‖g₀‖ * ⟪y - z₀, e₁⟫_ℝ ≤ (M_H / 2) * ‖y - z₀‖ ^ 2 := by
        rw [hEq₂]
        have hHb := ((hball_bds _ hξ₂_cl).2 _ (mem_closedBall_self hδW_pos.le)).1
        have h1 : ⟪fderiv ℝ (∇ ρ) (z₀ + ξ₂ • (y - z₀)) (y - z₀), y - z₀⟫_ℝ ≤
            M_H * ‖y - z₀‖ ^ 2 := by
          calc ⟪fderiv ℝ (∇ ρ) (z₀ + ξ₂ • (y - z₀)) (y - z₀), y - z₀⟫_ℝ
              ≤ |⟪fderiv ℝ (∇ ρ) (z₀ + ξ₂ • (y - z₀)) (y - z₀), y - z₀⟫_ℝ| := le_abs_self _
            _ ≤ ‖fderiv ℝ (∇ ρ) (z₀ + ξ₂ • (y - z₀)) (y - z₀)‖ * ‖y - z₀‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ (M_H * ‖y - z₀‖) * ‖y - z₀‖ :=
                mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hHb (norm_nonneg _))) (norm_nonneg _)
            _ = M_H * ‖y - z₀‖ ^ 2 := by ring
        linarith
      have hρy_nonpos : ρ y ≤ 0 := by
        by_cases hyΩ : y ∈ Ω
        · exact ((hsign y (hclW hy)).1 hyΩ).le
        · exact (hfrρ y ⟨hy, by rwa [hΩo.interior_eq]⟩).1.le
      have hinner_nonneg : 0 ≤ ⟪y - z₀, e₁⟫_ℝ := by
        have : 0 ≤ ‖g₀‖ * ⟪y - z₀, e₁⟫_ℝ := by nlinarith [sq_nonneg ‖y - z₀‖]
        exact nonneg_of_mul_nonneg_right this hg₀_pos
      have hneg_ρ : -ρ y ≤ M_g * ⟪y - z₀, e₁⟫_ℝ := by
        have h1 : -ρ y ≤ ‖g₀‖ * ⟪y - z₀, e₁⟫_ℝ := by nlinarith [sq_nonneg ‖y - z₀‖]
        exact h1.trans (mul_le_mul_of_nonneg_right (hMg_le z₀ hz₀_cl) hinner_nonneg)
      have hquad_lo : (c / (2 * M_g)) * ‖y - z₀‖ ^ 2 ≤ ⟪y - z₀, e₁⟫_ℝ := by
        have h1 : (c / 2) * ‖y - z₀‖ ^ 2 ≤ M_g * ⟪y - z₀, e₁⟫_ℝ := by
          have h2 : (c / 2) * ‖y - z₀‖ ^ 2 ≤ ‖g₀‖ * ⟪y - z₀, e₁⟫_ℝ := by linarith
          exact h2.trans (mul_le_mul_of_nonneg_right (hMg_le z₀ hz₀_cl) hinner_nonneg)
        have hMg_pos : 0 < M_g := lt_of_lt_of_le hcg_pos hcg_Mg
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      have h3bd : |ρ y + ‖g₀‖ * ⟪y - z₀, e₁⟫_ℝ -
          (1 / 2) * ⟪fderiv ℝ (∇ ρ) z₀ (y - z₀), y - z₀⟫_ℝ| ≤ (M_3 / 6) * ‖y - z₀‖ ^ 3 := by
        rw [hEq₃, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
        have h3b := ((hball_bds _ hξ₃_cl).2 _ (mem_closedBall_self hδW_pos.le)).2
        have h1 : |iteratedFDeriv ℝ 3 ρ (z₀ + ξ₃ • (y - z₀)) ![y - z₀, y - z₀, y - z₀]| ≤
            M_3 * ‖y - z₀‖ ^ 3 := by
          calc |iteratedFDeriv ℝ 3 ρ (z₀ + ξ₃ • (y - z₀)) ![y - z₀, y - z₀, y - z₀]|
              ≤ ‖iteratedFDeriv ℝ 3 ρ (z₀ + ξ₃ • (y - z₀))‖ *
                  ∏ k : Fin 3, ‖(![y - z₀, y - z₀, y - z₀] : Fin 3 → _) k‖ :=
                (iteratedFDeriv ℝ 3 ρ _).le_opNorm _
            _ = ‖iteratedFDeriv ℝ 3 ρ (z₀ + ξ₃ • (y - z₀))‖ * ‖y - z₀‖ ^ 3 := by
                simp [Fin.prod_univ_three, pow_three, mul_assoc]
            _ ≤ M_3 * ‖y - z₀‖ ^ 3 :=
                mul_le_mul_of_nonneg_right h3b (pow_nonneg (norm_nonneg _) 3)
        linarith
      exact ⟨hlo, hhi, hneg_ρ, hquad_lo, h3bd⟩
  refine ⟨hcl_prop, fun z hz ↦ ?_, fun δ hδ y' hy'orth hy'norm ↦ ?_⟩
  · have hhi := (hcl_prop z (frontier_subset_closure hz)).2.1
    rw [(hfrρ z hz).1, zero_add] at hhi
    have h1 : c_g * ⟪z - z₀, e₁⟫_ℝ ≤ (M_H / 2) * ‖z - z₀‖ ^ 2 := by
      have hnn : 0 ≤ ⟪z - z₀, e₁⟫_ℝ :=
        le_trans (by positivity) (hcl_prop z (frontier_subset_closure hz)).2.2.2.1
      exact (mul_le_mul_of_nonneg_right (hcg_le z₀ hz₀) hnn).trans hhi
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  · set v := δ • e₁ + y'
    have hv_norm_sq : ‖v‖ ^ 2 = δ ^ 2 + ‖y'‖ ^ 2 := by
      dsimp only [v]
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hδ.1.le, he₁_norm, mul_one,
        real_inner_smul_left, real_inner_comm, hy'orth, mul_zero, mul_zero, add_zero]
    have hδ_le1 : δ ≤ c_g / (2 * M_H) := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_le2 : δ ≤ δ_W / 2 := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hδ_le3 : δ ≤ δ_W ^ 2 / (4 * (c_slice ^ 2 + 1)) := hδ.2.trans (min_le_right _ _)
    have hv_le_δW : ‖v‖ ≤ δ_W := by
      have hy'sq : ‖y'‖ ^ 2 ≤ c_slice ^ 2 * δ := by
        calc ‖y'‖ ^ 2 ≤ (c_slice * Real.sqrt δ) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hy'norm 2
          _ = c_slice ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.1.le]
      have h1 : c_slice ^ 2 * δ ≤ δ_W ^ 2 / 4 := by
        have h2 : δ * (c_slice ^ 2 + 1) ≤ δ_W ^ 2 / 4 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (c_slice ^ 2 + 1))).1 hδ_le3
          linarith
        nlinarith [hδ.1]
      have h2 : ‖v‖ ^ 2 ≤ δ_W ^ 2 := by nlinarith [hv_norm_sq, hδ_le2, hδ.1]
      nlinarith [norm_nonneg v, hδW_pos]
    have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • v ∈ closedBall z₀ δ_W := fun t ht ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv_le_δW
    obtain ⟨⟨ξ, hξ, hEq⟩, -⟩ := taylor_segment_of_contDiffOn_three hWo hρ3 (x := z₀) (y := z₀ + v)
      (fun t ht ↦ by
        rw [add_sub_cancel_left]
        exact (hball_bds z₀ hz₀_cl).1 (hseg_ball t ht))
    rw [add_sub_cancel_left, hρz₀, sub_zero, hinner_g₀ v, sub_neg_eq_add] at hEq
    have hv_e1 : ⟪v, e₁⟫_ℝ = δ := by
      dsimp only [v]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm, hy'orth]
      ring
    have hHb := ((hball_bds z₀ hz₀_cl).2 _ (hseg_ball ξ (Ioo_subset_Icc_self hξ))).1
    have hquad : ⟪fderiv ℝ (∇ ρ) (z₀ + ξ • v) v, v⟫_ℝ ≤ M_H * ‖v‖ ^ 2 := by
      calc ⟪fderiv ℝ (∇ ρ) (z₀ + ξ • v) v, v⟫_ℝ
          ≤ |⟪fderiv ℝ (∇ ρ) (z₀ + ξ • v) v, v⟫_ℝ| := le_abs_self _
        _ ≤ ‖fderiv ℝ (∇ ρ) (z₀ + ξ • v) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (M_H * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hHb (norm_nonneg _))) (norm_nonneg _)
        _ = M_H * ‖v‖ ^ 2 := by ring
    have hcsq : c_slice ^ 2 = c_g / (2 * M_H) := Real.sq_sqrt (by positivity)
    have hy'sq : ‖y'‖ ^ 2 ≤ (c_g / (2 * M_H)) * δ := by
      calc ‖y'‖ ^ 2 ≤ (c_slice * Real.sqrt δ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hy'norm 2
        _ = c_slice ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.1.le]
        _ = (c_g / (2 * M_H)) * δ := by rw [hcsq]
    have hρ_neg : ρ (z₀ + v) < 0 := by
      have hterm1 : (M_H / 2) * δ ^ 2 ≤ (c_g / 4) * δ := by
        have h1 : M_H * δ ≤ c_g / 2 :=
          (le_div_iff₀ (by positivity)).1 hδ_le1 |> fun h ↦ by linarith
        nlinarith [hδ.1]
      have hterm2 : (M_H / 2) * ‖y'‖ ^ 2 ≤ (c_g / 4) * δ := by
        have h1 : M_H * (c_g / (2 * M_H)) = c_g / 2 := by field_simp [hMH_pos.ne']
        have h2 : M_H * ‖y'‖ ^ 2 ≤ (c_g / 2) * δ := by
          calc M_H * ‖y'‖ ^ 2 ≤ M_H * ((c_g / (2 * M_H)) * δ) :=
                mul_le_mul_of_nonneg_left hy'sq hMH_pos.le
            _ = (c_g / 2) * δ := by rw [← mul_assoc, h1]
        linarith
      have hge : c_g * δ ≤ ‖g₀‖ * δ := mul_le_mul_of_nonneg_right (hcg_le z₀ hz₀) hδ.1.le
      rw [hv_e1] at hEq
      have hle : ρ (z₀ + v) + ‖g₀‖ * δ ≤ (M_H / 2) * (δ ^ 2 + ‖y'‖ ^ 2) := by
        rw [← hv_norm_sq]; linarith
      nlinarith [hcg_pos, hδ.1]
    have hmemW : z₀ + v ∈ W := (hball_bds z₀ hz₀_cl).1 (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hv_le_δW)
    simpa only [v, add_assoc] using (hsign (z₀ + v) hmemW).2 hρ_neg

/-- Along any unit tangent direction `v ⊥ ∇ ρ z₀` at `z₀ ∈ frontier Ω`, for all sufficiently small
`s > 0` there is `t ∈ (0, (M_H / c_g) s²)` with `z₀ + s • v + t • e₁ ∈ frontier Ω`. -/
theorem exists_boundary_curve_point {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c c_g M_H δ_W : ℝ}
    (hΩo : IsOpen Ω) (hWo : IsOpen W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hcg_pos : 0 < c_g) (hMH_pos : 0 < M_H) (hδW_pos : 0 < δ_W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hρz₀ : ρ z₀ = 0) (hcg : c_g ≤ ‖∇ ρ z₀‖)
    (hball : closedBall z₀ δ_W ⊆ W)
    (hHb : ∀ y ∈ closedBall z₀ δ_W, ‖fderiv ℝ (∇ ρ) y‖ ≤ M_H)
    {v : EuclideanSpace ℝ (Fin n)} (hv_norm : ‖v‖ = 1) (hv_orth : ⟪v, ∇ ρ z₀⟫_ℝ = 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∃ t ∈ Ioo (0 : ℝ) ((M_H / c_g) * s ^ 2),
        z₀ + s • v + t • (-(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)) ∈ frontier Ω := by
  set g₀ := ∇ ρ z₀
  set e₁ := -(‖g₀‖⁻¹ • g₀)
  have hg₀_pos : 0 < ‖g₀‖ := lt_of_lt_of_le hcg_pos hcg
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg₀_pos.ne']
  have hv_e1 : ⟪v, e₁⟫_ℝ = 0 := by
    dsimp only [e₁]; rw [inner_neg_right, real_inner_smul_right, hv_orth, mul_zero, neg_zero]
  have hinner_g₀ : ∀ w : EuclideanSpace ℝ (Fin n), ⟪g₀, w⟫_ℝ = -(‖g₀‖ * ⟪w, e₁⟫_ℝ) := fun w ↦ by
    dsimp only [e₁]; rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
    field_simp [hg₀_pos.ne']
  have hgradρ_cont : ContinuousAt (∇ ρ) z₀ :=
    ((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hρ3.continuousOn_fderiv_of_isOpen hWo (by norm_num))).continuousAt
      (hWo.mem_nhds (hball (mem_closedBall_self hδW_pos.le)))
  have hdir_cont : ContinuousAt (fun y ↦ ⟪∇ ρ y, e₁⟫_ℝ) z₀ :=
    hgradρ_cont.inner continuousAt_const
  have hdir_z₀ : ⟪∇ ρ z₀, e₁⟫_ℝ < 0 := by
    rw [hinner_g₀ e₁, real_inner_self_eq_norm_sq, he₁_norm]; nlinarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁_neg⟩ := Metric.continuousAt_iff.1 hdir_cont (-⟪∇ ρ z₀, e₁⟫_ℝ / 2)
    (by linarith)
  set δ₀ : ℝ := min δ_W (min (δ₁ / 2) (c_g / (2 * M_H)))
  have hδ₀_pos : 0 < δ₀ := lt_min hδW_pos (lt_min (half_pos hδ₁_pos) (by positivity))
  set s_max : ℝ := min (δ₀ / 2) (Real.sqrt (δ₀ * c_g / (2 * M_H)))
  have hs_max_pos : 0 < s_max := lt_min (half_pos hδ₀_pos) (Real.sqrt_pos.2 (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hs_max_pos] with s hs
  have hs_pos : 0 < s := hs.1
  set T : ℝ := (M_H / c_g) * s ^ 2
  have hT_pos : 0 < T := by positivity
  have hs_le : s ≤ δ₀ / 2 := hs.2.le.trans (min_le_left _ _)
  have hT_le : T ≤ δ₀ / 2 := by
    have h1 : s ≤ Real.sqrt (δ₀ * c_g / (2 * M_H)) := hs.2.le.trans (min_le_right _ _)
    have h2 : s ^ 2 ≤ δ₀ * c_g / (2 * M_H) := by
      calc s ^ 2 ≤ (Real.sqrt (δ₀ * c_g / (2 * M_H))) ^ 2 :=
            pow_le_pow_left₀ hs.1.le h1 2
        _ = δ₀ * c_g / (2 * M_H) := Real.sq_sqrt (by positivity)
    dsimp only [T]
    have h3 : (M_H / c_g) * (δ₀ * c_g / (2 * M_H)) = δ₀ / 2 := by
      field_simp [hcg_pos.ne', hMH_pos.ne']
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq h3
  have hball_pt : ∀ t ∈ Icc (0 : ℝ) T, z₀ + s • v + t • e₁ ∈ closedBall z₀ δ₀ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, add_assoc, add_sub_cancel_left]
    calc ‖s • v + t • e₁‖ ≤ ‖s • v‖ + ‖t • e₁‖ := norm_add_le _ _
      _ = s + t := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1.le, Real.norm_of_nonneg ht.1,
            hv_norm, he₁_norm, mul_one, mul_one]
      _ ≤ δ₀ := by linarith [ht.2]
  have hδ₀_δW : δ₀ ≤ δ_W := min_le_left _ _
  have hρ0_pos : 0 < ρ (z₀ + s • v) := by
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, z₀ + τ • (s • v) ∈ closedBall z₀ δ_W := fun τ hτ ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1,
        norm_smul, Real.norm_of_nonneg hs.1.le, hv_norm, mul_one]
      linarith [hτ.2, hs_le, hδ₀_δW, mul_le_of_le_one_left hs.1.le hτ.2]
    obtain ⟨⟨ξ, hξ, hEq⟩, -⟩ := taylor_segment_of_contDiffOn_three hWo hρ3 (x := z₀)
      (y := z₀ + s • v) (fun τ hτ ↦ by rw [add_sub_cancel_left]; exact hball (hseg τ hτ))
    rw [add_sub_cancel_left, hρz₀, sub_zero, real_inner_smul_right, real_inner_comm, hv_orth,
      mul_zero, sub_zero] at hEq
    have hlo := hhessρ _ (hball (hseg ξ (Ioo_subset_Icc_self hξ))) (s • v)
    rw [norm_smul, Real.norm_of_nonneg hs.1.le, hv_norm, mul_one] at hlo
    have hsp : 0 < c * s ^ 2 := by positivity
    linarith
  have hρT_neg : ρ (z₀ + s • v + T • e₁) < 0 := by
    set w := s • v + T • e₁
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, z₀ + τ • w ∈ closedBall z₀ δ_W := fun τ hτ ↦ by
      have hw_le : ‖w‖ ≤ δ₀ := by
        have := mem_closedBall.1 (hball_pt T ⟨hT_pos.le, le_rfl⟩)
        simpa only [dist_eq_norm, add_assoc, add_sub_cancel_left] using this
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hw_le).trans hδ₀_δW
    obtain ⟨⟨ξ, hξ, hEq⟩, -⟩ := taylor_segment_of_contDiffOn_three hWo hρ3 (x := z₀)
      (y := z₀ + w) (fun τ hτ ↦ by rw [add_sub_cancel_left]; exact hball (hseg τ hτ))
    rw [add_sub_cancel_left, hρz₀, sub_zero, hinner_g₀ w, sub_neg_eq_add] at hEq
    have hw_e1 : ⟪w, e₁⟫_ℝ = T := by
      dsimp only [w]
      rw [inner_add_left, real_inner_smul_left, hv_e1, mul_zero, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
    have hw_sq : ‖w‖ ^ 2 = s ^ 2 + T ^ 2 := by
      dsimp only [w]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs.1.le,
        Real.norm_of_nonneg hT_pos.le, hv_norm, he₁_norm, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hv_e1, mul_zero, mul_zero, mul_zero, add_zero]
    have hHb' := hHb _ (hseg ξ (Ioo_subset_Icc_self hξ))
    have hquad : ⟪fderiv ℝ (∇ ρ) (z₀ + ξ • w) w, w⟫_ℝ ≤ M_H * ‖w‖ ^ 2 := by
      calc ⟪fderiv ℝ (∇ ρ) (z₀ + ξ • w) w, w⟫_ℝ
          ≤ |⟪fderiv ℝ (∇ ρ) (z₀ + ξ • w) w, w⟫_ℝ| := le_abs_self _
        _ ≤ ‖fderiv ℝ (∇ ρ) (z₀ + ξ • w) w‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ ≤ (M_H * ‖w‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hHb' (norm_nonneg _))) (norm_nonneg _)
        _ = M_H * ‖w‖ ^ 2 := by ring
    have hT_small : M_H * T ≤ c_g / 2 := by
      have h1 : δ₀ ≤ c_g / (2 * M_H) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : M_H * δ₀ ≤ c_g / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_H)).1 h1; linarith
      nlinarith [hT_le, hMH_pos]
    have hterm1 : (M_H / 2) * s ^ 2 = (c_g / 2) * T := by
      dsimp only [T]; field_simp [hcg_pos.ne']
    have hterm2 : (M_H / 2) * T ^ 2 ≤ (c_g / 4) * T := by nlinarith [hT_pos, hT_small]
    have hge : c_g * T ≤ ‖g₀‖ * T := mul_le_mul_of_nonneg_right hcg hT_pos.le
    rw [hw_e1] at hEq
    have hlt : ρ (z₀ + w) < 0 := by
      nlinarith [hw_sq, hEq, hquad, hterm1, hterm2, hge, hcg_pos, hT_pos]
    simpa only [w, add_assoc] using hlt
  set φ_t : ℝ → ℝ := fun t ↦ ρ (z₀ + s • v + t • e₁)
  have hφ_cont : ContinuousOn φ_t (Icc 0 T) := fun t ht ↦ by
    have hlin : Continuous (fun τ : ℝ ↦ z₀ + s • v + τ • e₁) := by fun_prop
    have hρc : ContinuousAt ρ (z₀ + s • v + t • e₁) :=
      hρ3.continuousOn.continuousAt
        (hWo.mem_nhds (hball (closedBall_subset_closedBall hδ₀_δW (hball_pt t ht))))
    exact (ContinuousAt.comp (g := ρ) (f := fun τ : ℝ ↦ z₀ + s • v + τ • e₁)
      hρc hlin.continuousAt).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (φ_t T) (φ_t 0) :=
    ⟨hρT_neg.le, by simpa only [φ_t, zero_smul, add_zero] using hρ0_pos.le⟩
  obtain ⟨t, ht_Icc, ht_zero⟩ := intermediate_value_Icc' hT_pos.le hφ_cont h0_mem
  have ht_ne0 : t ≠ 0 := by
    intro h0; rw [h0] at ht_zero
    simp only [φ_t, zero_smul, add_zero] at ht_zero; linarith
  have ht_neT : t ≠ T := by
    intro hT; rw [hT] at ht_zero; linarith
  have ht_Ioo : t ∈ Ioo 0 T := ⟨lt_of_le_of_ne ht_Icc.1 ht_ne0.symm, lt_of_le_of_ne ht_Icc.2 ht_neT⟩
  set p := z₀ + s • v + t • e₁
  have hp_ball : p ∈ closedBall z₀ δ₀ := hball_pt t ht_Icc
  have hp_W : p ∈ W := hball (closedBall_subset_closedBall hδ₀_δW hp_ball)
  have hp_notΩ : p ∉ Ω := by
    rw [hsign p hp_W]; exact not_lt.2 ht_zero.ge
  have hp_cl : p ∈ closure Ω := by
    have hdir_p : ⟪∇ ρ p, e₁⟫_ℝ < 0 := by
      have hdist : dist p z₀ < δ₁ := by
        calc dist p z₀ ≤ δ₀ := mem_closedBall.1 hp_ball
          _ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          _ < δ₁ := half_lt_self hδ₁_pos
      have h1 := hδ₁_neg hdist
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.1 h1).2]
    have hd_p : HasDerivAt (fun τ : ℝ ↦ ρ (p + τ • e₁)) ⟪∇ ρ p, e₁⟫_ℝ 0 := by
      have hρd := (hρ3.contDiffAt (hWo.mem_nhds hp_W)).differentiableAt (by norm_num)
      have hl : HasDerivAt (fun τ : ℝ ↦ p + τ • e₁) e₁ 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add p
      have hρf : HasFDerivAt ρ ((InnerProductSpace.toDual ℝ _) (∇ ρ p)) (p + (0 : ℝ) • e₁) := by
        simpa only [zero_smul, add_zero] using hρd.hasGradientAt.hasFDerivAt
      have hcomp := hρf.comp_hasDerivAt 0 hl
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hslope : Tendsto (fun τ : ℝ ↦ (ρ (p + τ • e₁) - ρ p) / τ) (𝓝[>] 0)
        (𝓝 ⟪∇ ρ p, e₁⟫_ℝ) := by
      simpa only [smul_eq_mul, zero_add, zero_smul, add_zero, div_eq_inv_mul] using
        hd_p.tendsto_slope_zero_right
    have hev_neg : ∀ᶠ τ : ℝ in 𝓝[>] 0, ρ (p + τ • e₁) < 0 := by
      filter_upwards [hslope.eventually (gt_mem_nhds hdir_p), self_mem_nhdsWithin] with τ hτ hτpos
      rw [show ρ p = 0 from ht_zero, sub_zero, div_lt_iff₀ hτpos] at hτ
      linarith
    have hev_W : ∀ᶠ τ : ℝ in 𝓝[>] 0, p + τ • e₁ ∈ W := by
      have hcont : ContinuousAt (fun τ : ℝ ↦ p + τ • e₁) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      exact (hcont.eventually (by simpa using hWo.mem_nhds hp_W)).filter_mono nhdsWithin_le_nhds
    have hev_Ω : ∀ᶠ τ : ℝ in 𝓝[>] 0, p + τ • e₁ ∈ Ω := by
      filter_upwards [hev_W, hev_neg] with τ hWτ hnegτ
      exact (hsign _ hWτ).2 hnegτ
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨τ, hτΩ, hτIoo⟩ := (hev_Ω.and (Ioo_mem_nhdsGT hε)).exists
    refine ⟨p + τ • e₁, hτΩ, ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hτIoo.1.le,
      he₁_norm, mul_one]
    exact hτIoo.2
  exact ⟨t, ht_Ioo, hp_cl, by rwa [hΩo.interior_eq]⟩

end UniformConvexGeometry

/-! ### Boundary strip volume bound and Green's identity on `Ω` -/

section StripVolumeAndGreen

/-- Homothety volume bound for the boundary strip `{y ∈ Ω | -r < ρ y}`:
using convexity of `ρ` around a fixed interior point `p₀ ∈ Ω`,
`volume {y ∈ Ω | -r < ρ y} ≤ ENNReal.ofReal (C_vol * r)` for all `r ≥ 0`. -/
theorem measure_boundary_strip_le {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hn : 0 < n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hΩc : Convex ℝ Ω) (hclW : closure Ω ⊆ W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hc : 0 < c) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) :
    ∃ C_vol : ℝ, 0 < C_vol ∧
      ∀ r : ℝ, 0 ≤ r →
        volume {y ∈ Ω | -r < ρ y} ≤ ENNReal.ofReal (C_vol * r) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨p₀, hp₀⟩ := hΩne
  set δ₀ : ℝ := -ρ p₀
  have hδ₀_pos : 0 < δ₀ := neg_pos.2 ((hsign p₀ (hclW (subset_closure hp₀))).1 hp₀)
  have hΩ_fin : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hΩ_pos : 0 < volume Ω := hΩo.measure_pos volume ⟨p₀, hp₀⟩
  set V₀ : ℝ := (volume Ω).toReal
  have hV₀_pos : 0 < V₀ := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin
  have hρ_conv : ConvexOn ℝ Ω ρ :=
    convexOn_of_hessian_nonneg hΩo hΩc (hρ2.mono (subset_closure.trans hclW))
      fun x hx v ↦ le_trans (by positivity) (hhessρ x (hclW (subset_closure hx)) v)
  set C_vol : ℝ := max ((n : ℝ) * V₀ / δ₀) (V₀ / δ₀) + 1
  refine ⟨C_vol, by positivity, fun r hr ↦ ?_⟩
  by_cases hr_big : δ₀ ≤ r
  · refine (measure_mono (show {y ∈ Ω | -r < ρ y} ⊆ Ω from fun _ hx ↦ hx.1)).trans ?_
    rw [← ENNReal.ofReal_toReal hΩ_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : V₀ / δ₀ ≤ C_vol := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    calc V₀ = (V₀ / δ₀) * δ₀ := by field_simp [hδ₀_pos.ne']
      _ ≤ C_vol * r := mul_le_mul h1 hr_big hδ₀_pos.le (by positivity)
  have hr_lt : r < δ₀ := lt_of_not_ge hr_big
  set lam : ℝ := 1 - r / δ₀
  have hlam_pos : 0 < lam := sub_pos.2 ((div_lt_one hδ₀_pos).2 hr_lt)
  have hlam_le1 : lam ≤ 1 := sub_le_self 1 (by positivity)
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ p₀ + lam • (x - p₀)
  set S_lam : Set (EuclideanSpace ℝ (Fin n)) := f '' Ω
  have hSlam_sub : S_lam ⊆ {y ∈ Ω | ρ y ≤ -r} := by
    rintro _ ⟨x, hx, rfl⟩
    have hid : f x = (1 - lam) • p₀ + lam • x := by dsimp only [f]; module
    have hmem : f x ∈ Ω := by
      rw [hid]; exact hΩc hp₀ hx (sub_nonneg.2 hlam_le1) hlam_pos.le (by ring)
    have hcv := hρ_conv.2 hp₀ hx (sub_nonneg.2 hlam_le1) hlam_pos.le (by ring)
    rw [← hid] at hcv
    simp only [smul_eq_mul] at hcv
    have hρx_neg : ρ x < 0 := (hsign x (hclW (subset_closure hx))).1 hx
    have hle : ρ (f x) ≤ -r := by
      have h1 : (1 - lam) * ρ p₀ = -r := by
        have h1m : 1 - lam = r / δ₀ := by dsimp only [lam]; ring
        have hρp : ρ p₀ = -δ₀ := by dsimp only [δ₀]; ring
        rw [h1m, hρp]; field_simp [hδ₀_pos.ne']
      nlinarith
    exact ⟨hmem, hle⟩
  have hstrip_sub : {y ∈ Ω | -r < ρ y} ⊆ Ω \ S_lam := fun y hy ↦
    ⟨hy.1, fun hyS ↦ not_le_of_gt hy.2 (hSlam_sub hyS).2⟩
  have hSlam_meas : MeasurableSet S_lam := by
    have hopen : IsOpen S_lam := by
      have hmap : S_lam = (fun x ↦ (p₀ - lam • p₀) + x) '' ((fun x ↦ lam • x) '' Ω) := by
        ext y; simp only [S_lam, f, mem_image, smul_sub]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨lam • x, ⟨x, hx, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by abel⟩
      rw [hmap]
      exact (isOpenMap_add_left _ _ ((isOpenMap_smul₀ hlam_pos.ne') Ω hΩo))
    exact hopen.measurableSet
  have hSlam_vol : volume S_lam = ENNReal.ofReal (lam ^ n) * volume Ω := by
    have hmap : S_lam = (fun x ↦ (p₀ - lam • p₀) + x) '' (lam • Ω) := by
      ext y; simp only [S_lam, f, mem_image, mem_smul_set, smul_sub]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨lam • x, ⟨x, hx, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by abel⟩
    rw [hmap, image_add_left, measure_preimage_add, Measure.addHaar_smul, finrank_euclideanSpace,
      Fintype.card_fin, abs_of_pos (pow_pos hlam_pos n)]
  have hdiff_vol : volume (Ω \ S_lam) = ENNReal.ofReal ((1 - lam ^ n) * V₀) := by
    have hsubΩ : S_lam ⊆ Ω := fun y hy ↦ (hSlam_sub hy).1
    rw [measure_sdiff hsubΩ hSlam_meas.nullMeasurableSet
        (ne_top_of_le_ne_top hΩ_fin (measure_mono hsubΩ)),
      hSlam_vol, ← ENNReal.ofReal_toReal hΩ_fin,
      ← ENNReal.ofReal_mul (pow_nonneg hlam_pos.le n),
      ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hlam_pos.le n) hV₀_pos.le)]
    congr 1; dsimp only [V₀]; ring
  have hbern : 1 - lam ^ n ≤ (n : ℝ) * (1 - lam) := by
    have h1 : 1 + (n : ℝ) * (lam - 1) ≤ lam ^ n := by
      have := one_add_mul_sub_le_pow (a := lam) (by linarith : (-1 : ℝ) ≤ lam) n
      linarith
    linarith
  calc volume {y ∈ Ω | -r < ρ y} ≤ volume (Ω \ S_lam) := measure_mono hstrip_sub
    _ = ENNReal.ofReal ((1 - lam ^ n) * V₀) := hdiff_vol
    _ ≤ ENNReal.ofReal (C_vol * r) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 - lam = r / δ₀ := by dsimp only [lam]; ring
        have h2 : (1 - lam ^ n) * V₀ ≤ ((n : ℝ) * V₀ / δ₀) * r := by
          calc (1 - lam ^ n) * V₀ ≤ ((n : ℝ) * (1 - lam)) * V₀ :=
                mul_le_mul_of_nonneg_right hbern hV₀_pos.le
            _ = ((n : ℝ) * V₀ / δ₀) * r := by rw [h1]; ring
        have h3 : (n : ℝ) * V₀ / δ₀ ≤ C_vol :=
          (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
        exact h2.trans (mul_le_mul_of_nonneg_right h3 hr)

/-- Green's first identity on an open domain `Ω` for a `C²` function `u` on `Ω` and a compactly
supported `C¹` test function `ψ` with `tsupport ψ ⊆ Ω`. -/
theorem integral_mul_laplacian_eq_neg_integral_inner_gradient_on {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩo : IsOpen Ω) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cpt : HasCompactSupport ψ) (htsupp : tsupport ψ ⊆ Ω) :
    ∫ x in Ω, ψ x * Δ u x = -∫ x in Ω, ⟪∇ u x, ∇ ψ x⟫_ℝ := by
  classical
  obtain ⟨η, hη_cd, -, hη_one, -, hη_supp⟩ :=
    hψ_cpt.exists_contDiff_cutoff_eventuallyEq_one hΩo htsupp
  set u_ext : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ Ω then η x * u x else 0
  have hu_ext_cd : ContDiff ℝ 2 u_ext := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · have heq : u_ext =ᶠ[𝓝 x] fun y ↦ η y * u y :=
        Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy ↦ by simp only [u_ext, hy, ↓reduceIte]
      exact ((hη_cd.of_le (by norm_num)).contDiffAt.mul
        (hu_cd.contDiffAt (hΩo.mem_nhds hx))).congr_of_eventuallyEq heq
    · have hxnot : x ∈ (tsupport η)ᶜ := fun h ↦ hx (hη_supp h)
      have heq : u_ext =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_tsupport η |>.isOpen_compl.mem_nhds hxnot) fun y hy ↦ by
          by_cases hyΩ : y ∈ Ω
          · have hη0 : η y = 0 := by
              by_contra hne; exact hy (subset_closure hne)
            simp only [u_ext, hyΩ, ↓reduceIte, hη0, zero_mul]
          · simp only [u_ext, hyΩ, ↓reduceIte]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hu_eq_nhds : ∀ x ∈ tsupport ψ, u_ext =ᶠ[𝓝 x] u := fun x hx ↦ by
    filter_upwards [hΩo.mem_nhds (htsupp hx), hη_one x hx] with y hyΩ hy1
    simp only [u_ext, hyΩ, ↓reduceIte, hy1, one_mul]
  have hgreen : ∫ x, ψ x * Δ u_ext x = -∫ x, ⟪∇ u_ext x, ∇ ψ x⟫_ℝ := by
    have h := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
      hu_ext_cd hψ_cd hψ_cpt
    linarith
  have hL : ∫ x in Ω, ψ x * Δ u x = ∫ x, ψ x * Δ u_ext x := by
    rw [← integral_indicator hΩo.measurableSet]
    congr 1; ext x
    by_cases hxt : x ∈ tsupport ψ
    · rw [indicator_of_mem (htsupp hxt), laplacian_eq_traceL, laplacian_eq_traceL,
        (hu_eq_nhds x hxt).fderiv.fderiv_eq]
    · have hψ0 : ψ x = 0 := (notMem_tsupport_iff_eventuallyEq.1 hxt).self_of_nhds
      by_cases hxΩ : x ∈ Ω
      · rw [indicator_of_mem hxΩ, hψ0, zero_mul, zero_mul]
      · rw [indicator_of_notMem hxΩ, hψ0, zero_mul]
  have hR : ∫ x in Ω, ⟪∇ u x, ∇ ψ x⟫_ℝ = ∫ x, ⟪∇ u_ext x, ∇ ψ x⟫_ℝ := by
    rw [← integral_indicator hΩo.measurableSet]
    congr 1; ext x
    by_cases hxt : x ∈ tsupport ψ
    · rw [indicator_of_mem (htsupp hxt), (hu_eq_nhds x hxt).gradient_eq]
    · have hψ0 : ψ =ᶠ[𝓝 x] Function.const _ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hxt
      have hg0 : ∇ ψ x = 0 := by rw [hψ0.gradient_eq, gradient_const]
      by_cases hxΩ : x ∈ Ω
      · rw [indicator_of_mem hxΩ, hg0, inner_zero_right, inner_zero_right]
      · rw [indicator_of_notMem hxΩ, hg0, inner_zero_right]
  rw [hL, hR, hgreen]

/-- Householder orthogonal reflection sending a unit vector `u` to a unit vector `w`. -/
theorem exists_linearIsometryEquiv_map_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : ∃ R : E ≃ₗᵢ[ℝ] E, R u = w := by
  by_cases huw : u = w
  · exact ⟨LinearIsometryEquiv.refl ℝ E, huw⟩
  let a : E := u - w
  have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huw)
  let f : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a
      map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]; congr 2; ring }
  have hinv : ∀ x : E, f (f x) = x := fun x ↦ by
    have hinner : ⟪a, f x⟫_ℝ = -⟪a, x⟫_ℝ := by
      change ⟪a, x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a⟫_ℝ = -⟪a, x⟫_ℝ
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ha_ne]; ring
    change f x - (2 * ⟪a, f x⟫_ℝ / ‖a‖ ^ 2) • a = x
    rw [hinner, show 2 * -⟪a, x⟫_ℝ / ‖a‖ ^ 2 = -(2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) by ring, neg_smul,
      sub_neg_eq_add]
    exact sub_add_cancel x _
  have hnorm : ∀ x : E, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x a, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ha_ne]; ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  refine ⟨LinearIsometryEquiv.mk
    { toLinearMap := f, invFun := f, left_inv := hinv, right_inv := hinv } hnorm, ?_⟩
  change u - (2 * ⟪a, u⟫_ℝ / ‖a‖ ^ 2) • a = w
  have hnum : 2 * ⟪a, u⟫_ℝ = ‖a‖ ^ 2 := by
    dsimp only [a]
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hu, hw, real_inner_comm w u]
    ring
  rw [hnum, div_self (pow_ne_zero 2 ha_ne), one_smul]; dsimp only [a]; abel

end StripVolumeAndGreen

end TauCeti.PDE.MongeAmpere
