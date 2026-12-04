module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import TauCeti.Analysis.Convex.Section.Basic
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Meta.Megatheorem
import PaperLib.Analysis.PDE.MongeAmpere
import PaperLib.Analysis.PDE.MongeAmpere.GlobalHolder
import PaperLib.Analysis.PDE.MongeAmpere.GlobalRegularity
import PaperLib.Analysis.PDE.MongeAmpere.Sb.SbvpContinuation
import PaperLib.Analysis.PDE.MongeAmpere.Sb.SchurW4sRecover
import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sContinuation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Global Monge–Ampère Boundary Regularity and Continuation Principles

Global boundary regularity and Leray–Schauder continuation principles for real Monge–Ampère
equations on bounded uniformly convex domains in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`):
unconditional global `C^{1,α}`, `W^{2,1+ε}`, `W^{4,s}` (`s > n`), and `C^{4,β}` boundary
regularity and fourth-order second boundary value problem continuation theorems proved under
standard Lean axioms; canonical published literature `megatheorem` pillars for global `C^{2,β₀}`
boundary regularity (Trudinger–Wang 2008; Savin 2013) and tangent-section ellipsoid localization
(Savin 2012, 2013; Le–Savin 2013); derived regularity corollaries; and internal radial, 1D, and
degenerate sharpness witnesses under standard Lean axioms.

## Main results

* `PaperLib.PDE.leSavin_mongeAmpere_global_c1alpha`,
  `PaperLib.PDE.leSavin_mongeAmpere_global_c1alpha_ball`: global `C^{1,α}` Monge–Ampère boundary
  regularity on uniformly convex `C³` domains and Euclidean balls.
* `PaperLib.PDE.savinTrudingerWang_mongeAmpere_global_c2alpha`,
  `PaperLib.PDE.savinTrudingerWang_mongeAmpere_uniformlyElliptic`: global `C^{2,β₀}` boundary
  regularity (`megatheorem`) and its uniform ellipticity corollary for both Hessian and cofactor.
* `PaperLib.PDE.savin_mongeAmpere_global_w2_one_plus_eps`,
  `PaperLib.PDE.savin_mongeAmpere_global_laplacian_memLp`: global `W^{2,1+ε}` Hessian and
  `L^q` (`q > 1`) Laplacian regularity on uniformly convex `C³` domains.
* `PaperLib.PDE.mongeAmpere_global_w4p_regularity`,
  `PaperLib.PDE.mongeAmpere_global_c4beta_regularity`: global `W^{4,s}` (`s > n`) and `C^{4,β}`
  regularity on uniformly convex `C⁵` domains.
* `PaperLib.PDE.TangentSectionLocalization`, `PaperLib.PDE.savin_tangent_section_localization`:
  tangent-section ellipsoid localization predicate and Savin boundary localization theorem
  (`megatheorem`).
* `PaperLib.PDE.mongeAmpere_sbvp_leraySchauder_continuation_c4beta`,
  `PaperLib.PDE.mongeAmpere_sbvp_leraySchauder_continuation_w4p`: classical `C^{4,β}` and strong
  `W^{4,s}` Leray–Schauder continuation for fourth-order Monge–Ampère second boundary value
  problems.

## References

* L. A. Caffarelli, *A localization property of viscosity solutions to the Monge–Ampère equation
  and their strict convexity*, Ann. of Math. (2) **131** (1990), no. 1, 129–134,
  `doi:10.2307/1971509`.
* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second-order
  elliptic equations I. Monge–Ampère equation*, Comm. Pure Appl. Math. **37** (1984), no. 3,
  369–402, `doi:10.1002/cpa.3160370306`.
* G. De Philippis, A. Figalli, and O. Savin, *A note on interior `W^{2,1+ε}` estimates for the
  Monge–Ampère equation*, Math. Ann. **357** (2013), no. 1, 11–22,
  `doi:10.1007/s00208-012-0895-9`.
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2017, `doi:10.4171/170`, `ISBN 978-3-03719-170-5`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, 2001, `doi:10.1007/978-3-642-61798-0`.
* N. Q. Le and O. Savin, *Boundary regularity for solutions to the linearized Monge–Ampère
  equations*, Arch. Ration. Mech. Anal. **210** (2013), no. 3, 813–836,
  `doi:10.1007/s00205-013-0653-5`.
* O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère equation*,
  J. Amer. Math. Soc. **26** (2013), no. 1, 63–99, `doi:10.1090/s0894-0347-2012-00747-4`.
* O. Savin, *Global `W^{2,p}` estimates for the Monge–Ampère equation*, Proc. Amer. Math. Soc.
  **141** (2013), no. 10, 3573–3578, `doi:10.1090/s0002-9939-2013-11748-x`.
* T. Schmidt, *`W^{2,1+ε}` estimates for the Monge–Ampère equation*, Adv. Math. **240** (2013),
  672–689, `doi:10.1016/j.aim.2012.07.034`.
* N. S. Trudinger and X.-J. Wang, *The affine Plateau problem*, J. Amer. Math. Soc. **18**
  (2005), no. 2, 253–289, `doi:10.1090/s0894-0347-05-00475-3`.
* N. S. Trudinger and X.-J. Wang, *Boundary regularity for the Monge–Ampère and affine maximal
  surface equations*, Ann. of Math. (2) **167** (2008), no. 3, 993–1028,
  `doi:10.4007/annals.2008.167.993`.

## Tags

Monge–Ampère equation, boundary regularity, Schauder estimates, Sobolev regularity,
tangent section, Leray–Schauder continuation
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open TauCeti (Wkp convexSection contDiff_mongeAmpereParaboloid convexOn_mongeAmpereParaboloid
  fderiv_gradient_mongeAmpereParaboloid gradient_mongeAmpereParaboloid mem_convexSection_iff
  mongeAmpereBowl mongeAmpereBowl_apply mongeAmpereBowl_eq_mongeAmpereParaboloid
  mongeAmpereBowl_eq_zero_of_mem_sphere mongeAmpereParaboloid mongeAmpereParaboloid_apply)
open TauCeti.PDE (LocalCkHolder UniformlyEllipticOn
  existsUnique_mongeAmpere_dirichlet_c4alpha exists_domainCkHolder_of_localCkHolder
  holderOnWith_congr mongeAmpere_dirichlet_c4alpha_bound_uniform mongeAmpere_dirichlet_unique
  mongeAmpere_global_c1alpha_proved mongeAmpere_global_w4p_regularity_sb
  mongeAmpere_sbvp_leraySchauder_continuation_w4p_impl nonDivergenceOp strongNonDivergenceOp
  uniformlyEllipticOn_smul_one)
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

/-! ### Section 1: Base-case (under standard Lean axioms) witnesses and sharpness counterexamples -/

section Witnesses

/-- The second Fréchet derivative of a quadratic paraboloid is spatially constant. -/
private lemma iteratedFDeriv_two_mongeAmpereParaboloid_const {n : ℕ} (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 (mongeAmpereParaboloid α x₀ ℓ c) x =
      iteratedFDeriv ℝ 2 (mongeAmpereParaboloid α x₀ ℓ c) y := by
  ext m
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    ← TauCeti.inner_hessianOperator_left, ← TauCeti.inner_hessianOperator_left,
    ← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    fderiv_gradient_mongeAmpereParaboloid, fderiv_gradient_mongeAmpereParaboloid]

/-- Under standard Lean axioms, global regularity and exact tangent-section localization witness
for the radial Dirichlet bowl `TauCeti.mongeAmpereBowl α x₀ R` on `ball x₀ R ⊆ ℝⁿ`
(`n ≥ 1`, `R > 0`, `α > 0`). -/
private theorem mongeAmpereBowl_global_regularity_witness {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R α : ℝ} (hR : 0 < R) (hα : 0 < α) (β : ℝ≥0) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ R
    let u : EuclideanSpace ℝ (Fin n) → ℝ := mongeAmpereBowl α x₀ R
    IsUniformlyConvexDomainOfClass ⊤ Ω ∧
      ContinuousOn u (closure Ω) ∧ ContDiff ℝ ⊤ u ∧ ConvexOn ℝ Ω u ∧
      (∀ z ∈ frontier Ω, u z = 0) ∧
      (∀ x ∈ Ω, mongeAmpereDet u x = α ^ n) ∧
      UniformlyEllipticOn Ω (mongeAmpereHessian u) α α ∧
      UniformlyEllipticOn Ω (mongeAmpereCofactor u) (α ^ (n - 1)) (α ^ (n - 1)) ∧
      HolderOnWith 0 β (iteratedFDeriv ℝ 2 u) Ω ∧
      HolderOnWith 0 β (iteratedFDeriv ℝ 4 u) Ω ∧
      ∀ y ∈ Ω,
        let d : ℝ := R - ‖y - x₀‖
        let h : ℝ := (α / 2) * d ^ 2
        let S : Set (EuclideanSpace ℝ (Fin n)) :=
          convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
        0 < d ∧ 0 < h ∧ S = ball y d ∧ (frontier Ω ∩ closure S).Nonempty ∧
        (fun z ↦ (Real.sqrt h)⁻¹ • ContinuousLinearEquiv.refl ℝ _ (z - y)) '' S =
          ball 0 (Real.sqrt (2 / α)) := by
  intro Ω u
  have hu_eq : u = mongeAmpereParaboloid α x₀ 0 (-(α / 2 * R ^ 2)) :=
    mongeAmpereBowl_eq_mongeAmpereParaboloid α x₀ R
  have hu_cd : ContDiff ℝ ⊤ u := hu_eq ▸ contDiff_mongeAmpereParaboloid α x₀ 0 _
  have hu_conv : ConvexOn ℝ Ω u :=
    hu_eq ▸ (convexOn_mongeAmpereParaboloid hα.le x₀ 0 _).subset (subset_univ Ω) (convex_ball x₀ R)
  have hu_grad : ∀ y, ∇ u y = α • (y - x₀) := fun y ↦ by
    rw [hu_eq, gradient_mongeAmpereParaboloid]; simp
  have hD2_const : ∀ x y, iteratedFDeriv ℝ 2 u x = iteratedFDeriv ℝ 2 u y :=
    hu_eq ▸ iteratedFDeriv_two_mongeAmpereParaboloid_const α x₀ 0 _
  have hD4_zero : ∀ x, iteratedFDeriv ℝ 4 u x = 0 := fun x ↦ by
    have hD3 : iteratedFDeriv ℝ 3 u = fun _ ↦ 0 := funext fun y ↦ by
      rw [iteratedFDeriv_succ_eq_comp_left, show iteratedFDeriv ℝ 2 u = fun _ ↦
        iteratedFDeriv ℝ 2 u 0 from funext fun z ↦ hD2_const z 0, Function.comp_apply,
        fderiv_const_apply]
      exact LinearIsometryEquiv.map_zero _
    rw [iteratedFDeriv_succ_eq_comp_left, hD3, Function.comp_apply, fderiv_const_apply]
    exact LinearIsometryEquiv.map_zero _
  refine ⟨isUniformlyConvexDomainOfClass_ball hn ⊤ x₀ hR, hu_cd.continuous.continuousOn, hu_cd,
    hu_conv, fun z hz ↦ mongeAmpereBowl_eq_zero_of_mem_sphere (frontier_ball x₀ hR.ne' ▸ hz),
    fun x _ ↦ mongeAmpereDet_mongeAmpereBowl α x₀ R x,
    (uniformlyEllipticOn_smul_one (Ω := Ω) (fun _ ↦ α) hα le_rfl
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)).congr (fun x _ ↦ mongeAmpereHessian_mongeAmpereBowl α x₀ R x),
    (uniformlyEllipticOn_smul_one (Ω := Ω) (fun _ ↦ α ^ (n - 1)) (pow_pos hα (n - 1)) le_rfl
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)).congr (fun x _ ↦ mongeAmpereCofactor_mongeAmpereBowl α x₀ R x),
    fun x _ y _ ↦ by rw [hD2_const x y, edist_self]; simp,
    fun x _ y _ ↦ by rw [hD4_zero x, hD4_zero y, edist_self]; simp, fun y hy ↦ ?_⟩
  intro d h S
  have hd_pos : 0 < d := sub_pos.mpr (by simpa [Ω, mem_ball, dist_eq_norm] using hy)
  have hh_pos : 0 < h := by positivity
  have hquad_id : ∀ z, u z - (u y + ⟪∇ u y, z - y⟫_ℝ) = (α / 2) * ‖z - y‖ ^ 2 := fun z ↦ by
    rw [hu_grad y, real_inner_smul_left, real_inner_comm (z - y) (y - x₀)]
    simp only [u, mongeAmpereBowl_apply, show z - x₀ = (z - y) + (y - x₀) by abel, norm_add_sq_real]
    ring
  have hS_eq : S = ball y d := by
    ext z; simp only [S, mem_convexSection_iff, innerₗ_apply_apply, mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨-, hlt⟩
      have hsq : ‖z - y‖ ^ 2 < d ^ 2 := lt_of_mul_lt_mul_left
        (by have := hquad_id z; dsimp only [h] at hlt; linarith :
          (α / 2) * ‖z - y‖ ^ 2 < (α / 2) * d ^ 2) (by positivity)
      nlinarith [norm_nonneg (z - y), hd_pos]
    · intro hz
      have hzΩ : z ∈ Ω := by
        rw [mem_ball, dist_eq_norm, show z - x₀ = (z - y) + (y - x₀) by abel]
        linarith [norm_add_le (z - y) (y - x₀)]
      have hsq : ‖z - y‖ ^ 2 < d ^ 2 := by nlinarith [norm_nonneg (z - y), hd_pos]
      exact ⟨hzΩ, by
        have := mul_lt_mul_of_pos_left hsq (half_pos hα)
        have := hquad_id z; dsimp only [h]; linarith⟩
  have htouch : (frontier Ω ∩ closure S).Nonempty := by
    rw [hS_eq, frontier_ball x₀ hR.ne', closure_ball y hd_pos.ne']
    by_cases hyx : y = x₀
    · refine ⟨x₀ + R • EuclideanSpace.single ⟨0, hn⟩ 1, by simp [norm_smul, abs_of_pos hR],
        by simp [hyx, d, mem_closedBall, dist_eq_norm, norm_smul, abs_of_pos hR]⟩
    · have hyn : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      refine ⟨x₀ + (R / ‖y - x₀‖) • (y - x₀), ?_, ?_⟩
      · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hR hyn), div_mul_cancel₀ R hyn.ne']
      · have hdiff : x₀ + (R / ‖y - x₀‖) • (y - x₀) - y = (d / ‖y - x₀‖) • (y - x₀) := by
          have : R / ‖y - x₀‖ - 1 = d / ‖y - x₀‖ := by dsimp only [d]; field_simp [hyn.ne']
          rw [← this, sub_smul, one_smul]; abel
        rw [mem_closedBall, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hd_pos hyn), div_mul_cancel₀ d hyn.ne']
  have hsqrt_h : Real.sqrt h = Real.sqrt (α / 2) * d := by
    dsimp only [h]; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd_pos.le]
  have himg : (fun z ↦ (Real.sqrt h)⁻¹ • ContinuousLinearEquiv.refl ℝ _ (z - y)) '' S =
      ball 0 (Real.sqrt (2 / α)) := by
    rw [hS_eq]; ext w
    simp only [mem_image, mem_ball, dist_eq_norm, sub_zero, ContinuousLinearEquiv.refl_apply]
    have hpos : 0 < Real.sqrt (α / 2) * d := mul_pos (Real.sqrt_pos.mpr (by positivity)) hd_pos
    have hrad : (Real.sqrt (α / 2) * d)⁻¹ * d = Real.sqrt (2 / α) := by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one, ← Real.sqrt_inv, inv_div]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hh_pos)), hsqrt_h,
        ← hrad]
      exact mul_lt_mul_of_pos_left hz (inv_pos.mpr hpos)
    · intro hw
      refine ⟨y + Real.sqrt h • w, ?_, by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hh_pos).ne',
          one_smul]⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hh_pos),
        hsqrt_h]
      have hmul : Real.sqrt (α / 2) * d * Real.sqrt (2 / α) = d := by
        rw [← hrad, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      exact (mul_lt_mul_of_pos_left hw hpos).trans_eq hmul
  exact ⟨hd_pos, hh_pos, hS_eq, htouch, himg⟩

/-- Under standard Lean axioms, one-dimensional base-case witness on an open interval `(a, b) ⊆ ℝ¹`:
the convex quadratic potential `u(x) = (c / 2) x₀²` (`c > 0`) satisfies `mongeAmpereDet u = c` with
explicit global `C^{1,α}` and `C^{2,β}` Hölder bounds. -/
private theorem mongeAmpere_oneDim_regularity_witness {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {α : ℝ≥0} (hα : α ≤ 1) (β : ℝ≥0) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | a < x 0 ∧ x 0 < b}
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (c / 2) * (x 0) ^ 2
    IsUniformlyConvexDomainOfClass ⊤ Ω ∧
      ContinuousOn u (closure Ω) ∧ ContDiff ℝ ⊤ u ∧ ConvexOn ℝ Ω u ∧
      (∀ x ∈ Ω, mongeAmpereDet u x = c) ∧
      HolderOnWith (c.toNNReal * (b - a).toNNReal ^ ((1 : ℝ≥0) - α : ℝ)) α (∇ u) Ω ∧
      HolderOnWith 0 β (iteratedFDeriv ℝ 2 u) Ω := by
  intro Ω u
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ((a + b) / 2)
  have hR : 0 < (b - a) / 2 := by linarith
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg v, abs_nonneg (v 0)]
  have hΩ_ball : Ω = ball x₀ ((b - a) / 2) := by
    have hx₀ : x₀ 0 = (a + b) / 2 := by simp [x₀]
    ext x
    simp only [Ω, mem_ofPred_eq, mem_ball, dist_eq_norm, hnorm1, PiLp.sub_apply, hx₀, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith
  have hu_eq : u = mongeAmpereParaboloid c 0 0 0 := by
    ext x; simp [u, mongeAmpereParaboloid_apply, hnorm1]
  have hu_cd : ContDiff ℝ ⊤ u := hu_eq ▸ contDiff_mongeAmpereParaboloid c 0 0 0
  have hu_conv : ConvexOn ℝ Ω u := hu_eq ▸ hΩ_ball ▸
    (convexOn_mongeAmpereParaboloid hc.le 0 0 0).subset (subset_univ _) (convex_ball _ _)
  have hlip : LipschitzOnWith c.toNNReal (∇ u) Ω := fun x _ y _ ↦ by
    have hgrad : ∀ z, ∇ u z = c • z := fun z ↦ by rw [hu_eq, gradient_mongeAmpereParaboloid]; simp
    rw [hgrad x, hgrad y, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos hc, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), Real.coe_toNNReal c hc.le]
  have hhol_grad : HolderOnWith (c.toNNReal * (b - a).toNNReal ^ ((1 : ℝ≥0) - α : ℝ))
      α (∇ u) Ω :=
    hlip.holderOnWith.of_le (D := (b - a).toNNReal) (fun x hx y hy ↦ by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ((?_ : dist x y ≤ b - a).trans (Real.le_coe_toNNReal _))
      rw [dist_eq_norm, hnorm1, PiLp.sub_apply, abs_le]
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) hα
  refine ⟨hΩ_ball ▸ isUniformlyConvexDomainOfClass_ball zero_lt_one ⊤ x₀ hR,
    hu_cd.continuous.continuousOn, hu_cd, hu_conv,
    fun x _ ↦ by rw [hu_eq, mongeAmpereDet_mongeAmpereParaboloid, pow_one], hhol_grad,
    fun x _ y _ ↦ by
      rw [hu_eq, iteratedFDeriv_two_mongeAmpereParaboloid_const c 0 0 0 x y, edist_self]; simp⟩

/-- Sharpness counterexamples (under standard Lean axioms) on `ball 0 1 ⊆ ℝ²` when strict
positivity `0 < λ` of the Monge–Ampère determinant is dropped:
1. `u(x) = (x₀)² / 2` is smooth and convex with `det D²u = 0`, yet its cofactor matrix is neither
   positive definite at `0` nor uniformly elliptic on `ball 0 1` for any constants `λ, Λ`.
2. `v(x) = max 0 (x₀)` is continuous and convex on `closure (ball 0 1)` with `det D²v = 0` on
   `{x₀ ≠ 0}`, yet fails differentiability at `0` (hence fails `C^{1,α}` and `C²` regularity). -/
private theorem mongeAmpere_degenerate_sharpness_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 / 2
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max 0 (x 0)
    IsUniformlyConvexDomainOfClass ⊤ Ω ∧
      ContDiff ℝ ⊤ u ∧ ConvexOn ℝ Ω u ∧
      (∀ x ∈ Ω, mongeAmpereDet u x = 0) ∧
      ¬ (mongeAmpereCofactor u 0).PosDef ∧
      (∀ lam Lam : ℝ, ¬ UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam Lam) ∧
      ContinuousOn v (closure Ω) ∧ ConvexOn ℝ Ω v ∧
      (∀ x ∈ Ω, x 0 ≠ 0 → mongeAmpereDet v x = 0) ∧
      ¬ DifferentiableAt ℝ v 0 := by
  intro Ω u v
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hu_cd : ContDiff ℝ ⊤ u := ((p₀.contDiff.pow 2).div_const 2)
  have hu_conv : ConvexOn ℝ Ω u := by
    have hsq : ConvexOn ℝ (univ : Set ℝ) (fun t : ℝ ↦ t ^ 2 / 2) := by
      simpa [div_eq_inv_mul] using (even_two.convexOn_pow).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact (hsq.comp_linearMap p₀.toLinearMap).subset (subset_univ Ω) (convex_ball 0 1)
  have hu_fderiv : fderiv ℝ u = fun x ↦ (x 0) • p₀ := funext fun x ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (p₀ y) ^ 2) ((2 * p₀ x) • p₀) x := by
      simpa [Function.comp_def, pow_one] using
        (hasDerivAt_pow 2 (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
    have hd : HasFDerivAt u _ x := (h1.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [u, p₀]; ring)
    rw [hd.fderiv]; ext w; simp [p₀]; ring
  have hu_hess : ∀ x, mongeAmpereHessian u x =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := fun x ↦ by
    have hd2 : fderiv ℝ (fderiv ℝ u) x = p₀.smulRight p₀ := by
      rw [hu_fderiv]; exact (p₀.hasFDerivAt.smul_const p₀).fderiv
    ext i j; rw [mongeAmpereHessian_apply, hd2, ContinuousLinearMap.smulRight_apply]
    simp only [smul_apply, smul_eq_mul, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [p₀]
  have hu_cof : ∀ x, mongeAmpereCofactor u x =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0 := fun x ↦ by
    ext i j; rw [mongeAmpereCofactor_apply, hu_hess x]
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have hnot_posDef : ¬ (mongeAmpereCofactor u 0).PosDef := fun hpd ↦ by
    have hne : WithLp.ofLp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 0) h0
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
    rw [hu_cof 0] at hpos; simp [dotProduct, Matrix.mulVec, Pi.single_apply] at hpos
  have hnot_ell : ∀ lam Lam : ℝ, ¬ UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam Lam :=
    fun _ _ hEll ↦ by
      have hlb := hEll.lower_bound (mem_ball_self zero_lt_one) (EuclideanSpace.single (0 : Fin 2) 1)
      rw [hu_cof 0] at hlb
      simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Pi.single_apply] at hlb
      linarith [hEll.pos]
  have hv_det : ∀ x ∈ Ω, x 0 ≠ 0 → mongeAmpereDet v x = 0 := fun x _ hx0 ↦ by
    have hzero_of_const_grad : ∀ c : EuclideanSpace ℝ (Fin 2),
        (∇ v =ᶠ[𝓝 x] fun _ ↦ c) → mongeAmpereDet v x = 0 := fun c hgrad ↦ by
      rw [mongeAmpereDet_apply, hgrad.fderiv_eq, fderiv_const_apply]; simp [ContinuousLinearMap.det]
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have hev : v =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt p₀.continuous continuous_const).mem_nhds hlt] with y hy
        exact max_eq_left (le_of_lt hy)
      exact hzero_of_const_grad 0 <| by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        rw [hy.gradient_eq]; simp [gradient]
    · have hev : v =ᶠ[𝓝 x] p₀ := by
        filter_upwards [(isOpen_lt continuous_const p₀.continuous).mem_nhds hgt] with y hy
        exact max_eq_right (le_of_lt hy)
      exact hzero_of_const_grad (∇ p₀ x) <| by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        rw [hy.gradient_eq]; simp only [gradient, p₀.fderiv]
  have hv_not_diff : ¬ DifferentiableAt ℝ v 0 := fun hdiff ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • EuclideanSpace.single 0 1
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ max 0 t) 0 := by
      have h1 := ((by simp [γ] : γ 0 = 0) ▸ hdiff).comp 0
        ((differentiableAt_id (𝕜 := ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      rwa [show v ∘ γ = fun t : ℝ ↦ max 0 t from funext fun t ↦ by simp [v, γ]] at h1
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ max 0 t) 1 (Ici 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ ht ↦ max_eq_right ht)
        (max_eq_right le_rfl)
    have h0 : HasDerivWithinAt (fun t : ℝ ↦ max 0 t) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun _ ht ↦ max_eq_left ht)
        (max_eq_left le_rfl)
    have hd1 := h1.derivWithin (uniqueDiffWithinAt_Ici 0)
    have hd0 := h0.derivWithin (uniqueDiffWithinAt_Iic 0)
    rw [hcomp.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)] at hd1
    rw [hcomp.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)] at hd0
    linarith
  exact ⟨isUniformlyConvexDomainOfClass_ball (by norm_num) ⊤ 0 zero_lt_one, hu_cd, hu_conv,
    fun x _ ↦ by rw [← det_mongeAmpereHessian, hu_hess x, Matrix.det_fin_two]; simp,
    hnot_posDef, hnot_ell, (continuous_const.max p₀.continuous).continuousOn,
    (convexOn_const 0 (convex_ball 0 1)).sup
      ((p₀.toLinearMap.convexOn convex_univ).subset (subset_univ Ω) (convex_ball 0 1)),
    hv_det, hv_not_diff⟩

end Witnesses

/-! ### Section 2: Global Monge–Ampère boundary regularity theorems and published pillars -/

section Megatheorems

/-- **Global `C^{1,α}` Monge–Ampère boundary regularity** (Caffarelli 1990, *Ann. of Math.* 131;
Savin 2012, 2013, *Adv. Lect. Math.* 21 & *J. Amer. Math. Soc.* 26; Le–Savin 2013,
*Arch. Ration. Mech. Anal.* 210).
On a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), given `0 < lam ≤ Lam` and `Mφ ≥ 0`,
there exist a universal exponent `α₀ ∈ (0, 1)` and constant `C₁ > 0` such that every convex
`u ∈ C(closure Ω) ∩ C²(Ω)` satisfying `lam ≤ det D²u ≤ Lam` on `Ω` and agreeing on `frontier Ω`
with a `C³` boundary datum `φ` bounded by `Mφ` satisfies uniform `L∞`, gradient, and `C^{0,α₀}`
gradient bounds with constant `C₁`. -/
theorem leSavin_mongeAmpere_global_c1alpha
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (α₀ : ℝ≥0) (C₁ : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 < C₁ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₁ ∧ ‖∇ u x‖ ≤ C₁) ∧ HolderOnWith C₁.toNNReal α₀ (∇ u) Ω := by
  rw [isUniformlyConvexDomainOfClass_def] at hΩ
  rcases hΩ with ⟨hn, hopen, hbdd, hne, hconv, W, ρ, c, hW, hclW, _, hρ3, hc, hsign, hfr, hhess⟩
  simpa only [mongeAmpereDet_apply] using
    mongeAmpere_global_c1alpha_proved hn hopen hbdd hne hconv hW hclW hρ3 hc hlam hlamLam hMφ
      hsign hfr hhess

/-- **Global `C^{2,β₀}` Monge–Ampère boundary regularity**
(N. S. Trudinger and X.-J. Wang, *Boundary regularity for the Monge–Ampère and affine maximal
surface equations*, *Ann. of Math.* (2) **167** (2008), no. 3, 993–1028, Theorem 1.1,
`doi:10.4007/annals.2008.167.993`; O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for
the Monge–Ampère equation*, *J. Amer. Math. Soc.* **26** (2013), no. 1, 63–99, Theorem 1.1,
`doi:10.1090/s0894-0347-2012-00747-4`).
On a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), given `0 < lam ≤ Lam`,
`β₀ ∈ (0, 1)`, `Kf ≥ 0`, `Mφ ≥ 0`, and a modulus of continuity `ωφ` (`ωφ(t) → 0` as `t → 0⁺`),
there exists `C₃ > 0` such that every convex `u ∈ C(closure Ω) ∩ C²(Ω)` satisfying
`lam ≤ det D²u ≤ Lam` with `β₀`-Hölder determinant (constant `Kf`) and agreeing on `frontier Ω`
with a `C³` boundary datum `φ` bounded by `Mφ` whose third Fréchet derivative admits modulus of
continuity `ωφ` on `Ω` satisfies global `C^{2,β₀}(Ω)` bounds with constant `C₃`. -/
megatheorem savinTrudingerWang_mongeAmpere_global_c2alpha
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Kf Mφ : ℝ} {β₀ : ℝ≥0}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hβ₀ : 0 < β₀) (hβ₀1 : β₀ < 1)
    (hKf : 0 ≤ Kf) (hMφ : 0 ≤ Mφ)
    {ωφ : ℝ → ℝ} (hω : Filter.Tendsto ωφ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        HolderOnWith Kf.toNNReal β₀ (mongeAmpereDet u) Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        (∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
          ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ ωφ ‖x - y‖) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) ∧
          HolderOnWith C₃.toNNReal β₀ (iteratedFDeriv ℝ 2 u) Ω

/-- **Global `W^{2, 1+ε}` Monge–Ampère boundary regularity** (De Philippis–Figalli–Savin 2013,
*Math. Ann.* 357; Schmidt 2013, *Adv. Math.* 240; Savin 2013, *Proc. Amer. Math. Soc.* 141).
On a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), given `0 < lam ≤ Lam` and `Mφ ≥ 0`,
there exist a universal exponent `q ∈ (1, ∞)` and constant `C₀ > 0` such that every convex
`u ∈ C(closure Ω) ∩ C²(Ω)` with `lam ≤ det D²u ≤ Lam` and `C³` boundary datum `φ` bounded by `Mφ`
has `iteratedFDeriv ℝ 2 u ∈ L^q(Ω)` with `eLpNorm ≤ ENNReal.ofReal C₀`, and admits a strong
`W^{2,q}(Ω)` representative agreeing a.e. with `u` of Sobolev norm at most `C₀`. -/
theorem savin_mongeAmpere_global_w2_one_plus_eps
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (q : ℝ≥0∞) (C₀ : ℝ), 1 < q ∧ q ≠ ⊤ ∧ 0 < C₀ ∧
      ∀ [Fact (1 ≤ q)], ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        MemLp (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ∧
          eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ≤ ENNReal.ofReal C₀ ∧
          ∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q 2,
            (Wkp.value 2 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
            ‖uW‖ ≤ C₀ := by
  rw [isUniformlyConvexDomainOfClass_def] at hΩ
  obtain ⟨hn, hΩo, hΩb, hΩne, hΩc, W, ρ, c, hWo, hclW, _, hρ3, hc, hsign, hfrρ, hhessρ⟩ := hΩ
  simpa only [mongeAmpereDet_apply] using
    TauCeti.PDE.MongeAmpere.exists_global_w2_one_plus_eps hn hΩo hΩb hΩne hΩc hWo hclW hρ3 hc
      hsign hfrρ hhessρ hlam hlamLam hMφ

/-- **Global `W^{4,s}` (`s > n`) Monge–Ampère regularity** (Caffarelli–Nirenberg–Spruck 1984,
*Comm. Pure Appl. Math.* 37; Trudinger–Wang 2008, *Ann. of Math.* 167; Gilbarg–Trudinger 2001).
On a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), for `n < s < ∞`, `0 < lam ≤ Lam`,
`Mg ≥ 0`, and `Mφ ≥ 0`, there exists `C > 0` such that every convex `u ∈ C(closure Ω) ∩ C²(Ω)`
with `lam ≤ det D²u ≤ Lam`, a strong `W^{2,s}(Ω)` determinant representative bounded in norm by
`Mg`, and a `C⁵` boundary datum `φ` bounded by `Mφ`, is `C³` on `Ω` with derivatives up to order
`3` bounded by `C` and admits a strong `W^{4,s}(Ω)` representative of norm at most `C`. -/
theorem mongeAmpere_global_w4p_regularity
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {lam Lam Mg Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ} (gW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] mongeAmpereDet u →
        ‖gW‖ ≤ Mg →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ContDiffOn ℝ 3 u Ω ∧ (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ C) ∧
          ∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
            (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
            ‖uW‖ ≤ C :=
  mongeAmpere_global_w4p_regularity_sb hΩ hs hs_top hlam hlamLam hMg hMφ

/-- **Global `C^{4,β}` Monge–Ampère regularity** (Caffarelli–Nirenberg–Spruck 1984,
*Comm. Pure Appl. Math.* 37; Trudinger–Wang 2008, *Ann. of Math.* 167; Gilbarg–Trudinger 2001).
On a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), given `β ∈ (0, 1)`, `0 < lam ≤ Lam`,
`Kf ≥ 0`, and `Mφ ≥ 0`, there exists `C₄ > 0` such that every convex `u ∈ C(closure Ω) ∩ C²(Ω)`
with `lam ≤ det D²u ≤ Lam`, `C^{2,β}(Ω)` determinant bounded by `Kf`, and `C⁵` boundary datum `φ`
bounded by `Mφ` belongs to `C^{4,β}(Ω)` with all derivative and Hölder bounds controlled by
`C₄`. -/
theorem mongeAmpere_global_c4beta_regularity
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {lam Lam Kf Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hKf : 0 ≤ Kf) (hMφ : 0 ≤ Mφ) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContDiffOn ℝ 2 (mongeAmpereDet u) Ω →
        (∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m (mongeAmpereDet u) x‖ ≤ Kf) →
        HolderOnWith Kf.toNNReal β (iteratedFDeriv ℝ 2 (mongeAmpereDet u)) Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ContDiffOn ℝ 4 u Ω ∧ (∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ C₄) ∧
          HolderOnWith C₄.toNNReal β (iteratedFDeriv ℝ 4 u) Ω := by
  have _ := hlamLam
  rcases n with _ | m
  · exact absurd hΩ.dim_pos (Nat.not_lt_zero 0)
  obtain ⟨C₄, hC₄, hbound⟩ := mongeAmpere_dirichlet_c4alpha_bound_uniform hΩ hβ hβ1 hlam
    (by positivity : 0 ≤ 4 * Kf) hMφ
  refine ⟨C₄, hC₄, fun {u φ} hu_c hu_cd hu_conv hdet hdet_cd hdet_bdd hdet_hol
      hφ_c hφ_cd hφ_bdd hbdry ↦ ?_⟩
  have hg_loc : LocalCkHolder 2 β Kf.toNNReal Kf.toNNReal (mongeAmpereDet u) Ω :=
    { contDiffOn := hdet_cd
      norm_le := fun r hr x hx ↦ by
        rw [Real.coe_toNNReal Kf hKf]
        exact hdet_bdd r hr x hx
      holder := hdet_hol }
  obtain ⟨g, hg_eq, hg_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hβ hg_loc
  have hg_norm' : ‖g‖ ≤ 4 * Kf := hg_norm.trans_eq (by
    rw [Real.coe_toNNReal Kf hKf]
    norm_num
    ring)
  have hg_low : ∀ x (hx : x ∈ Ω), lam ≤ g ⟨x, subset_closure hx⟩ := fun x hx ↦ by
    rw [hg_eq x hx]
    exact (hdet x hx).1
  obtain ⟨u₄, ⟨hu4_conv, hu4_bdry, hu4_det⟩, -⟩ :=
    existsUnique_mongeAmpere_dirichlet_c4alpha hΩ hβ hβ1 hMφ hφ_c hφ_cd hφ_bdd g hlam hg_low
  have hu4_norm : ‖u₄‖ ≤ C₄ :=
    hbound u₄ g hu4_conv hg_norm' hg_low hu4_det hφ_c hφ_cd hφ_bdd hu4_bdry
  have heq_cl := mongeAmpere_dirichlet_unique hΩ.dim_pos hΩ.isOpen hΩ.isBounded
    hu_c u₄.continuousOn_closure hu_cd (u₄.contDiffOn.of_le (by norm_num)) hu_conv hu4_conv
    (fun z hz ↦ by
      rw [hbdry hz, ← hu4_bdry z hz, u₄.toAmbientFun_of_mem (frontier_subset_closure hz),
        DomainCkHolderSpace.toFun_eq_coe])
    (fun x hx ↦ by rw [hu4_det x hx, hg_eq x hx])
  have heq_Ω : Set.EqOn u u₄.toAmbientFun Ω := fun x hx ↦ heq_cl x (subset_closure hx)
  have heq_iter : ∀ r : ℕ, ∀ x ∈ Ω,
      iteratedFDeriv ℝ r u x = iteratedFDeriv ℝ r u₄.toAmbientFun x := fun r x hx ↦
    (Filter.EventuallyEq.iteratedFDeriv ℝ
      (Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) heq_Ω) r).self_of_nhds
  refine ⟨u₄.contDiffOn.congr heq_Ω, ?_, ?_⟩
  · intro r hr x hx
    rw [heq_iter r x hx]
    exact (u₄.norm_iteratedFDeriv_apply_le hr hx).trans hu4_norm
  · refine (holderOnWith_congr u₄.holderOnWith_iteratedFDeriv
      fun x hx ↦ heq_iter 4 x hx).mono_const ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C₄ hC₄.le]
    exact hu4_norm

/-- Transparent `Prop`-valued conclusion predicate bundling the ten Savin tangent-section
ellipsoid localization conditions for a convex function `u` on `Ω ⊆ ℝⁿ` at an interior point
`y ∈ Ω`, with section height `h`, normalizing unimodular linear equivalence `A`, radius bounds
`r₁, r₂`, quadratic distance bounds `c₁, C₁`, and logarithmic shear constant `K₀`. -/
structure TangentSectionLocalization {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (r₁ r₂ c₁ C₁ K₀ h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Positivity of the tangent section height `h`. -/
  height_pos : 0 < h
  /-- Quadratic lower bound `c₁ * dist(y, ∂Ω)² ≤ h` on the section height. -/
  height_lower : c₁ * (Metric.infDist y (frontier Ω)) ^ 2 ≤ h
  /-- Quadratic upper bound `h ≤ C₁ * dist(y, ∂Ω)²` on the section height. -/
  height_upper : h ≤ C₁ * (Metric.infDist y (frontier Ω)) ^ 2
  /-- Tangency of the closure of the `h`-section to the boundary `frontier Ω`. -/
  touches_frontier :
    (frontier Ω ∩ closure (convexSection Ω u y
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h)).Nonempty
  /-- Strict interior containment of all smaller sections `0 < h' < h`. -/
  strictly_interior_lt :
    ∀ h' : ℝ, 0 < h' → h' < h →
      closure (convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆ Ω
  /-- Unimodularity (`det A = 1`) of the normalizing linear equivalence `A`. -/
  det_eq_one : A.toLinearMap.det = 1
  /-- Logarithmic shear upper bound on the operator norm `‖A‖`. -/
  norm_le :
    ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      K₀ * (1 + |Real.log h|)
  /-- Logarithmic shear upper bound on the inverse operator norm `‖A⁻¹‖`. -/
  norm_symm_le :
    ‖(A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      K₀ * (1 + |Real.log h|)
  /-- Inner Euclidean ball containment `B_{r₁}(0) ⊆ h^{-1/2} A (S_u(y, h) - y)`. -/
  ball_subset_image :
    ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
      (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
        convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
  /-- Outer Euclidean ball containment `h^{-1/2} A (S_u(y, h) - y) ⊆ B_{r₂}(0)`. -/
  image_subset_ball :
    (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
        convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) r₂

/-- **Savin tangent-section ellipsoid localization**
(O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère equation*,
*J. Amer. Math. Soc.* **26** (2013), no. 1, 63–99, `doi:10.1090/s0894-0347-2012-00747-4`;
O. Savin, *Global `W^{2,p}` estimates for the Monge–Ampère equation*, *Proc. Amer. Math. Soc.*
**141** (2013), no. 10, 3573–3578, `doi:10.1090/s0002-9939-2013-11748-x`; N. Q. Le and O. Savin,
*Boundary regularity for solutions to the linearized Monge–Ampère equations*,
*Arch. Ration. Mech. Anal.* **210** (2013), no. 3, 813–836, Proposition 3.2,
`doi:10.1007/s00205-013-0653-5`).
On a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), given `0 < lam ≤ Lam`,
`Mφ ≥ 0`, and a modulus of continuity `ωφ` (`ωφ(t) → 0` as `t → 0⁺`), for every convex
`u ∈ C(closure Ω) ∩ C²(Ω)` with `lam ≤ det D²u ≤ Lam` and `C³` boundary datum `φ`
bounded by `Mφ` whose third Fréchet derivative admits modulus of continuity `ωφ` on `Ω`,
and every interior point `y ∈ Ω`, the maximal interior section
`S_u(y, h) = convexSection Ω u y (innerₗ _ (∇ u y)) h` tangent to `frontier Ω` has height
`h ≍ Metric.infDist y (frontier Ω) ^ 2` and admits a unimodular linear equivalence `A` with
logarithmic shear control `‖A‖, ‖A⁻¹‖ ≤ K₀ * (1 + |log h|)` normalizing
`h^{-1/2} A (S_u(y, h) - y)` between universal Euclidean balls `ball 0 r₁` and `ball 0 r₂`. -/
megatheorem savin_tangent_section_localization
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    {ωφ : ℝ → ℝ} (hω : Filter.Tendsto ωφ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ (r₁ r₂ c₁ C₁ K₀ : ℝ), 0 < r₁ ∧ r₁ ≤ r₂ ∧ 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < K₀ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        (∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
          ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ ωφ ‖x - y‖) →
        Set.EqOn u φ (frontier Ω) →
        ∀ y ∈ Ω,
          ∃ (h : ℝ) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
            TangentSectionLocalization Ω u y r₁ r₂ c₁ C₁ K₀ h A

/-- **Classical `C^{4,β}` Leray–Schauder continuation for fourth-order Monge–Ampère second boundary
value problems** (Trudinger–Wang 2005, 2008, *J. Amer. Math. Soc.* 18 & *Ann. of Math.* 167;
Gilbarg–Trudinger 2001, *Elliptic Partial Differential Equations of Second Order*, Ch. 11).
On a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), given `β ∈ (0, 1)`, `C⁵` boundary
datum `φ`, strictly positive `C³` determinant-reciprocal datum `ψ`, and a locally `C^{0,β}`-bounded,
`C⁰`-continuous forcing `F_rhs`, if every classical `C^{4,β}` convex solution of the homotopy
`U_u^{ij} D_{ij}((det D²u)⁻¹) = t · F_rhs(x, u, ∇u, D²u)` (`t ∈ [0, 1]`) with `u = φ` and
`(det D²u)⁻¹ = (1 - t) + t · ψ` on `frontier Ω` obeys uniform a priori `[lam_ap, Lam_ap]`
determinant and `C³` bounds, then a classical `C^{4,β}` convex solution exists at `t = 1`. -/
theorem mongeAmpere_sbvp_leraySchauder_continuation_c4beta
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ Mψ cψ lam_ap Lam_ap M_ap : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ) (hcψ : 0 < cψ)
    (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap) (hM_ap : 0 < M_ap)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ)
    (hψ_pos : ∀ z ∈ frontier Ω, cψ ≤ ψ z)
    (F_rhs : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
    (hF_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KF : ℝ, 0 ≤ KF ∧
        ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
          (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m v x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
          (∀ x ∈ Ω, |F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)| ≤ KF) ∧
            HolderOnWith KF.toNNReal β
              (fun x ↦ F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)) Ω)
    (hF_cont : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∀ (v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (v_lim : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, ContinuousOn (v j) (closure Ω) ∧ ContDiffOn ℝ 3 (v j) Ω ∧ ConvexOn ℝ Ω (v j) ∧
          (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m (v j) x‖ ≤ R) ∧
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet (v j) x ∧ mongeAmpereDet (v j) x ≤ δ₂)) →
        ContinuousOn v_lim (closure Ω) → ContDiffOn ℝ 3 v_lim Ω → ConvexOn ℝ Ω v_lim →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m v_lim x‖ ≤ R) →
        (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v_lim x ∧ mongeAmpereDet v_lim x ≤ δ₂) →
        (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ m ≤ 2, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ m (v j) x - iteratedFDeriv ℝ m v_lim x‖ ≤ ε) →
        ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ Ω,
          |F_rhs x (v j x) (∇ (v j) x) (fderiv ℝ (∇ (v j)) x) -
            F_rhs x (v_lim x) (∇ v_lim x) (fderiv ℝ (∇ v_lim) x)| ≤ ε)
    (hApriori : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
      (∃ K : ℝ≥0, HolderOnWith K β (iteratedFDeriv ℝ 4 u) Ω) →
      (∃ c C : ℝ, 0 < c ∧ ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      Set.EqOn u φ (frontier Ω) →
      (∀ z ∈ frontier Ω, Filter.Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (nhds ((1 - t) + t * ψ z))) →
      (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0
        (fun y ↦ (mongeAmpereDet u y)⁻¹) x = t * F_rhs x (u x) (∇ u x) (fderiv ℝ (∇ u) x)) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M_ap)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 4 u Ω ∧ ConvexOn ℝ Ω u ∧
      (∃ K : ℝ≥0, HolderOnWith K β (iteratedFDeriv ℝ 4 u) Ω) ∧
      (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M_ap) ∧
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
      Set.EqOn u φ (frontier Ω) ∧
      (∀ z ∈ frontier Ω, Filter.Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (nhds (ψ z))) ∧
      (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0
        (fun y ↦ (mongeAmpereDet u y)⁻¹) x = F_rhs x (u x) (∇ u x) (fderiv ℝ (∇ u) x)) := by
  exact PaperLib.Analysis.PDE.MongeAmpere.Sb.mongeAmpere_sbvp_leraySchauder_continuation_c4beta
    hΩ hβ hβ1 hMφ hMψ hcψ hlam_ap hlamLam_ap hM_ap hφ_cont hφ_cd hφ_bdd hψ_cont hψ_cd hψ_bdd
    hψ_pos F_rhs hF_bdd hF_cont hApriori

/-- **Strong `W^{4,s}` (`s > n`) Leray–Schauder continuation for fourth-order Monge–Ampère second
boundary value problems** (Trudinger–Wang 2005, 2008, *J. Amer. Math. Soc.* 18 &
*Ann. of Math.* 167; Gilbarg–Trudinger 2001,
*Elliptic Partial Differential Equations of Second Order*, Ch. 11).
On a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), for `n < s < ∞`, given `C⁵` boundary
datum `φ`, strictly positive `C³` determinant-reciprocal datum `ψ`, and an `L^s(Ω)`-bounded,
`C³ → L^s(Ω)`-continuous forcing operator `G`, if every strong `W^{4,s}(Ω)` convex solution of the
homotopy `strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW = t · G u` (`t ∈ [0, 1]`) with
`u = φ` and `wW = (det D²u)⁻¹ = (1 - t) + t · ψ` on `frontier Ω` obeys uniform a priori
`[lam_ap, Lam_ap]` determinant and `C³` bounds, then a strong `W^{4,s}(Ω)` convex solution exists
at `t = 1` (solving the equation in both strong `L^s` and weak divergence form). -/
theorem mongeAmpere_sbvp_leraySchauder_continuation_w4p
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ Mψ cψ lam_ap Lam_ap M_ap : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ) (hcψ : 0 < cψ)
    (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap) (hM_ap : 0 < M_ap)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ)
    (hψ_pos : ∀ z ∈ frontier Ω, cψ ≤ ψ z)
    (G : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hG_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KG : ℝ, 0 ≤ KG ∧
        ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
          (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m v x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
          MemLp (G v) s (volume.restrict Ω) ∧
            eLpNorm (G v) s (volume.restrict Ω) ≤ ENNReal.ofReal KG)
    (hG_cont : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∀ (v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (v_lim : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, ContinuousOn (v j) (closure Ω) ∧ ContDiffOn ℝ 3 (v j) Ω ∧ ConvexOn ℝ Ω (v j) ∧
          (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m (v j) x‖ ≤ R) ∧
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet (v j) x ∧ mongeAmpereDet (v j) x ≤ δ₂)) →
        ContinuousOn v_lim (closure Ω) → ContDiffOn ℝ 3 v_lim Ω → ConvexOn ℝ Ω v_lim →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m v_lim x‖ ≤ R) →
        (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v_lim x ∧ mongeAmpereDet v_lim x ≤ δ₂) →
        (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ m ≤ 3, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ m (v j) x - iteratedFDeriv ℝ m v_lim x‖ ≤ ε) →
        Filter.Tendsto
          (fun j ↦ eLpNorm (fun x ↦ G (v j) x - G v_lim x) s (volume.restrict Ω))
          Filter.atTop (nhds 0))
    (hApriori : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 3 u Ω → ConvexOn ℝ Ω u →
      (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
        (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) →
      (∃ c C : ℝ, 0 < c ∧ ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      Set.EqOn u φ (frontier Ω) →
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) →
      (∀ z ∈ frontier Ω, Filter.Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (nhds ((1 - t) + t * ψ z))) →
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω]
        (fun x ↦ t * G u x) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M_ap)) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 3 u Ω ∧ ConvexOn ℝ Ω u ∧
      (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
      (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M_ap) ∧
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
      Set.EqOn u φ (frontier Ω) ∧
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) ∧
      (∀ z ∈ frontier Ω, Filter.Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (nhds (ψ z))) ∧
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] G u ∧
      (∀ η : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
        ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (∇ (fun y ↦ (mongeAmpereDet u y)⁻¹) x), ∇ η x⟫_ℝ = - ∫ x in Ω, G u x * η x) := by
  exact mongeAmpere_sbvp_leraySchauder_continuation_w4p_impl hΩ hs hs_top hMφ hMψ hcψ
    hlam_ap hlamLam_ap hM_ap hφ_cont hφ_cd hφ_bdd hψ_cont hψ_cd hψ_bdd hψ_pos G
    hG_bdd hG_cont hApriori

end Megatheorems

/-! ### Section 3: Regularity corollaries -/

section Corollaries

/-- Global `L^q` (`q > 1`) integrability and uniform norm estimate for the Euclidean Laplacian
`Δ u` of a convex Monge–Ampère solution on a uniformly convex `C³` domain, derived directly from
`savin_mongeAmpere_global_w2_one_plus_eps`. -/
theorem savin_mongeAmpere_global_laplacian_memLp
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (q : ℝ≥0∞) (CΔ : ℝ), 1 < q ∧ q ≠ ⊤ ∧ 0 < CΔ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        MemLp (Δ u) q (volume.restrict Ω) ∧
          eLpNorm (Δ u) q (volume.restrict Ω) ≤ ENNReal.ofReal CΔ := by
  obtain ⟨q, C₀, hq1, hqtop, hC₀, hEst⟩ :=
    savin_mongeAmpere_global_w2_one_plus_eps hΩ hlam hlamLam hMφ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hΩ.dim_pos
  refine ⟨q, (n : ℝ) * C₀, hq1, hqtop, mul_pos hn_pos hC₀,
    fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  obtain ⟨hMem, hNorm, -⟩ := @hEst ⟨hq1.le⟩ u φ hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
      ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i,
        stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i]
  have hΔ_eq : Δ u = L ∘ iteratedFDeriv ℝ 2 u :=
    funext fun x ↦ TauCeti.laplacian_eq_traceL_iteratedFDeriv u x
  have hΔ_mem : MemLp (Δ u) q (volume.restrict Ω) := hΔ_eq ▸ L.comp_memLp' hMem
  have hpt : ∀ x, ‖Δ u x‖ ≤ ‖(n : ℝ) • iteratedFDeriv ℝ 2 u x‖ := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg hn_pos.le, TauCeti.laplacian_eq_traceL_iteratedFDeriv]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousMultilinearMap.apply_apply]
    calc ‖∑ i, iteratedFDeriv ℝ 2 u x ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i,
            stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i]‖
        ≤ ∑ i, ‖iteratedFDeriv ℝ 2 u x ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i,
            stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i]‖ := norm_sum_le _ _
      _ ≤ ∑ _i, ‖iteratedFDeriv ℝ 2 u x‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa [Fin.prod_univ_two, (stdOrthonormalBasis ℝ _).norm_eq_one] using
            (iteratedFDeriv ℝ 2 u x).le_opNorm
              ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i,
                stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i]
      _ = (n : ℝ) * ‖iteratedFDeriv ℝ 2 u x‖ := by simp [finrank_euclideanSpace]
  refine ⟨hΔ_mem, ?_⟩
  calc eLpNorm (Δ u) q (volume.restrict Ω)
      ≤ eLpNorm (fun x ↦ (n : ℝ) • iteratedFDeriv ℝ 2 u x) q (volume.restrict Ω) :=
        eLpNorm_mono hΔ_mem.aestronglyMeasurable hpt
    _ = ‖(n : ℝ)‖ₑ * eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) :=
        eLpNorm_const_smul (n : ℝ) (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω)
    _ ≤ ENNReal.ofReal (n : ℝ) * ENNReal.ofReal C₀ := by
        rw [Real.eNorm_eq_ofReal hn_pos.le]
        gcongr
    _ = ENNReal.ofReal ((n : ℝ) * C₀) := (ENNReal.ofReal_mul hn_pos.le).symm

/-- Global uniform ellipticity of both the Hessian `mongeAmpereHessian u` and the cofactor matrix
`mongeAmpereCofactor u` under `C^{0,β₀}` Monge–Ampère density on a uniformly convex `C³` domain
with `C³` boundary data having a uniform third-derivative modulus of continuity `ωφ`, derived from
`savinTrudingerWang_mongeAmpere_global_c2alpha` and spectral determinant bounds. -/
@[megatheorem_corollary]
theorem savinTrudingerWang_mongeAmpere_uniformlyElliptic
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Kf Mφ : ℝ} {β₀ : ℝ≥0}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hβ₀ : 0 < β₀) (hβ₀1 : β₀ < 1)
    (hKf : 0 ≤ Kf) (hMφ : 0 ≤ Mφ)
    {ωφ : ℝ → ℝ} (hω : Filter.Tendsto ωφ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ (lamH LamH lamU LamU : ℝ), 0 < lamH ∧ lamH ≤ LamH ∧ 0 < lamU ∧ lamU ≤ LamU ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        HolderOnWith Kf.toNNReal β₀ (mongeAmpereDet u) Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        (∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
          ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ ωφ ‖x - y‖) →
        Set.EqOn u φ (frontier Ω) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lamH LamH ∧
          UniformlyEllipticOn Ω (mongeAmpereCofactor u) lamU LamU := by
  obtain ⟨C₃, hC₃, hEst⟩ :=
    savinTrudingerWang_mongeAmpere_global_c2alpha hΩ hlam hlamLam hβ₀ hβ₀1 hKf hMφ hω
  let M : ℝ := max C₃ (max lam 1)
  have hM1 : 1 ≤ M := (le_max_right lam 1).trans (le_max_right C₃ _)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hC₃M : C₃ ≤ M := le_max_left _ _
  have hlamM : lam ≤ M := (le_max_left lam 1).trans (le_max_right C₃ _)
  have hlamMn : lam ≤ M ^ n := hlamM.trans (le_self_pow₀ hM1 hΩ.dim_pos.ne')
  have hMpow_pos : 0 < M ^ (n - 1) := pow_pos hM_pos (n - 1)
  have hMn_eq : M * M ^ (n - 1) = M ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hΩ.dim_pos, pow_succ']
  refine ⟨lam / M ^ (n - 1), M, lam / M, M ^ (n - 1),
    div_pos hlam hMpow_pos, (div_le_iff₀ hMpow_pos).mpr (by linarith),
    div_pos hlam hM_pos, (div_le_iff₀ hM_pos).mpr (by linarith),
    fun {u φ} hu_c hu_cd hu_conv hdet hhol hφ_c hφ_cd hφ_b hφ_mod hbdry ↦ ?_⟩
  have hC := (hEst hu_c hu_cd hu_conv hdet hhol hφ_c hφ_cd hφ_b hφ_mod hbdry).1
  exact uniformlyEllipticOn_hessian_and_cofactor_of_bounds hΩ.dim_pos hlam hM_pos hlamMn
    (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ.isOpen hu_conv hu_cd hx)
    (fun x hx ↦ (hdet x hx).1) (fun x hx ↦ (hC x hx).2.2.trans hC₃M)

/-- Global `C^{1,α}` Monge–Ampère boundary regularity specialized to Euclidean balls `ball x₀ R`
(`n ≥ 1`, `R > 0`) with sphere boundary data. -/
theorem leSavin_mongeAmpere_global_c1alpha_ball
    {n : ℕ} (hn : 0 < n) (x₀ : EuclideanSpace ℝ (Fin n)) {R lam Lam Mφ : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (α₀ : ℝ≥0) (C₁ : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 < C₁ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closedBall x₀ R) → ContDiffOn ℝ 2 u (ball x₀ R) →
        ConvexOn ℝ (ball x₀ R) u →
        (∀ x ∈ ball x₀ R, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ (closedBall x₀ R) → ContDiffOn ℝ 3 φ (ball x₀ R) →
        (∀ m ≤ 3, ∀ x ∈ ball x₀ R, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (sphere x₀ R) →
        (∀ x ∈ ball x₀ R, |u x| ≤ C₁ ∧ ‖∇ u x‖ ≤ C₁) ∧
          HolderOnWith C₁.toNNReal α₀ (∇ u) (ball x₀ R) := by
  obtain ⟨α₀, C₁, hα₀, hα₀1, hC₁, hEst⟩ :=
    leSavin_mongeAmpere_global_c1alpha (isUniformlyConvexDomainOfClass_ball hn 3 x₀ hR)
      hlam hlamLam hMφ
  refine ⟨α₀, C₁, hα₀, hα₀1, hC₁, fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  rw [← closure_ball x₀ hR.ne'] at hu_c hφ_c
  rw [← frontier_ball x₀ hR.ne'] at hbdry
  exact hEst hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry

end Corollaries

end PaperLib.PDE
