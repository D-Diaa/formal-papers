module

public import PaperLib.Optimization.NonlinearProgramming.CubicPolynomial.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Local Minima and Trichotomy for Multivariate Cubic Polynomials

Characterizes strict and non-strict local minima of multivariate cubic polynomials
$p(x) = \frac{1}{6} \sum_i x_i (x^\top H_i x) + \frac{1}{2} x^\top Q x + b^\top x + c$
on `EuclideanSpace ℝ (Fin n)`:
positive-definite Hessian characterization of strict local minima, uniqueness against arbitrary
second-order stationary points, and the Ahmadi--Zhang 3-way local-minimum trichotomy.

## Main declarations

* `PaperLib.Optimization.CubicPolynomial.IsStrictLocalMin`: strict local minimum predicate on
  `EuclideanSpace ℝ (Fin n)`.
* `PaperLib.Optimization.CubicPolynomial.isStrictLocalMin_iff_grad_eq_zero_and_posDef`,
  `PaperLib.Optimization.CubicPolynomial.isStrictLocalMin_iff_isLocalMin_and_posDef`:
  strict local minimum equivalence with `p.grad x = 0 ∧ (p.hessian x).PosDef` and with
  `IsLocalMin p.eval x ∧ (p.hessian x).PosDef`.
* `PaperLib.Optimization.CubicPolynomial.eq_of_isStrictLocalMin_of_isSecondOrderPoint`,
  `PaperLib.Optimization.CubicPolynomial.eq_of_isStrictLocalMin_of_isLocalMin`:
  uniqueness of a strict local minimum against any second-order stationary point (and any local
  minimum).
* `PaperLib.Optimization.CubicPolynomial.localMin_trichotomy`: mutually exclusive 3-way
  classification of every `n`-variate cubic polynomial into no local minima, a unique strict
  local minimum, or no strict local minima and infinitely many non-strict local minima.

## References

* A. A. Ahmadi and J. Zhang, *On the complexity of finding a local minimizer of a quadratic
  function over a polytope*, Mathematical Programming (2022),
  DOI: `10.1007/s10107-021-01714-2`.
* Y. E. Nesterov and B. T. Polyak, *Cubic regularization of Newton method and its global
  performance*, Mathematical Programming (2006), DOI: `10.1007/s10107-006-0706-8`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer, New York (2006),
  DOI: `10.1007/978-0-387-40065-5`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  DOI: `10.1017/cbo9780511804441`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace PaperLib.Optimization

namespace CubicPolynomial

section LocalMin

variable {n : ℕ}

private lemma inner_toEuclideanLin_hessian_eq_dotProduct_mulVec (p : CubicPolynomial n)
    (x d : EuclideanSpace ℝ (Fin n)) :
    ⟪d, (p.hessian x).toEuclideanLin d⟫_ℝ = d.ofLp ⬝ᵥ (p.hessian x *ᵥ d.ofLp) := by
  rw [real_inner_comm]
  simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct]

/-- `x` is a strict local minimum of `p : CubicPolynomial n` if `p.eval x < p.eval y` for all
`y ≠ x` in a neighborhood of `x`. -/
@[expose]
def IsStrictLocalMin (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ᶠ y in 𝓝[≠] x, p.eval x < p.eval y

lemma isStrictLocalMin_def (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    p.IsStrictLocalMin x = (∀ᶠ y in 𝓝[≠] x, p.eval x < p.eval y) := rfl

@[grind =]
lemma isStrictLocalMin_iff (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    p.IsStrictLocalMin x ↔ ∀ᶠ y in 𝓝[≠] x, p.eval x < p.eval y := Iff.rfl

theorem isStrictLocalMin_iff_nhds (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    p.IsStrictLocalMin x ↔ ∀ᶠ y in 𝓝 x, y ≠ x → p.eval x < p.eval y :=
  eventually_nhdsWithin_iff

theorem IsStrictLocalMin.isLocalMin {p : CubicPolynomial n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : p.IsStrictLocalMin x) : IsLocalMin p.eval x := by
  rw [isStrictLocalMin_iff_nhds] at hx
  exact hx.mono fun y hy ↦ by
    by_cases hne : y = x
    · simp [hne]
    · exact (hy hne).le

theorem IsStrictLocalMin.grad_eq_zero {p : CubicPolynomial n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : p.IsStrictLocalMin x) : p.grad x = 0 := by
  have hf : fderiv ℝ p.eval x = 0 := hx.isLocalMin.fderiv_eq_zero
  rw [(p.hasFDerivAt_eval x).fderiv] at hf
  exact norm_eq_zero.mp (by rw [← innerSL_apply_norm (𝕜 := ℝ), hf, norm_zero])

theorem IsLocalMin.isSecondOrderPoint {p : CubicPolynomial n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsLocalMin p.eval x) : p.IsSecondOrderPoint x := by
  have hgrad : p.grad x = 0 := by
    have hf : fderiv ℝ p.eval x = 0 := hx.fderiv_eq_zero
    rw [(p.hasFDerivAt_eval x).fderiv] at hf
    exact norm_eq_zero.mp (by rw [← innerSL_apply_norm (𝕜 := ℝ), hf, norm_zero])
  have hpsd : (p.hessian x).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨p.isHermitian_hessian x, fun v ↦ ?_⟩
    set ve : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p.eval y :=
      Filter.Eventually.of_forall fun y ↦
        (p.contDiff_eval.differentiable (by simp)).differentiableAt
    have hnn := TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin hdiff hx ve
    have hgd : fderiv ℝ p.eval = (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))) ∘ p.grad := by
      ext y w; rw [Function.comp_apply, (p.hasFDerivAt_eval y).fderiv]
    have hcomp : fderiv ℝ (fderiv ℝ p.eval) x =
        (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).comp (fderiv ℝ p.grad x) := by
      rw [hgd]
      exact ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp x
        (p.hasFDerivAt_grad x)).fderiv.trans (by rw [(p.hasFDerivAt_grad x).fderiv])
    have hquad : fderiv ℝ (fderiv ℝ p.eval) x ve ve =
        star v ⬝ᵥ (p.hessian x *ᵥ v) := by
      rw [hcomp, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        (p.hasFDerivAt_grad x).fderiv, Matrix.toEuclideanCLM_apply, real_inner_comm]
      have h1 := p.inner_toEuclideanLin_hessian_eq_dotProduct_mulVec x ve
      simpa [ve, star_trivial] using h1
    linarith [hquad]
  exact ⟨hgrad, hpsd⟩

theorem IsStrictLocalMin.isSecondOrderPoint {p : CubicPolynomial n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : p.IsStrictLocalMin x) : p.IsSecondOrderPoint x :=
  IsLocalMin.isSecondOrderPoint hx.isLocalMin

/-- **Strict local minimum characterization (`\label{thm:cubic_strict_local_min_hessian}`)**:
`x` is a strict local minimum of `p : CubicPolynomial n` iff `p.grad x = 0` and
`(p.hessian x).PosDef`. -/
theorem isStrictLocalMin_iff_grad_eq_zero_and_posDef (p : CubicPolynomial n)
    (x : EuclideanSpace ℝ (Fin n)) :
    p.IsStrictLocalMin x ↔ p.grad x = 0 ∧ (p.hessian x).PosDef := by
  constructor
  · intro hx
    have h2 : p.IsSecondOrderPoint x := hx.isSecondOrderPoint
    refine ⟨h2.1, ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨p.isHermitian_hessian x, fun d hd0 ↦ ?_⟩
    set de : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 d
    have hde : de ≠ 0 := fun h0 ↦ hd0 (congrArg WithLp.ofLp h0)
    have hnonneg : 0 ≤ star d ⬝ᵥ (p.hessian x *ᵥ d) :=
      h2.2.dotProduct_mulVec_nonneg d
    rcases hnonneg.eq_or_lt with heq | hlt
    · exfalso
      have hquad0 : ⟪de, (p.hessian x).toEuclideanLin de⟫_ℝ = 0 := by
        simpa [de, star_trivial] using
          (p.inner_toEuclideanLin_hessian_eq_dotProduct_mulVec x de).trans heq.symm
      let a : ℝ := (1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ de)
      have hline : ∀ α : ℝ, p.eval (x + α • de) = univariateCubic a 0 0 (p.eval x) α := fun α ↦ by
        rw [p.eval_add_smul, h2.1, inner_zero_left, hquad0, mul_zero]
      have hmin_zero : IsLocalMin (univariateCubic a 0 0 (p.eval x)) 0 := by
        rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
        have hloc := hx.isLocalMin
        rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hloc
        obtain ⟨δ, hδ, hball0⟩ := hloc
        refine ⟨δ / ‖de‖, div_pos hδ (norm_pos_iff.mpr hde), fun α hα ↦ ?_⟩
        have hdist0 : dist (x + α • de) x < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          exact (lt_div_iff₀ (norm_pos_iff.mpr hde)).mp (by simpa [Real.dist_eq] using hα)
        have hle := hball0 hdist0
        have h0 : p.eval x = univariateCubic a 0 0 (p.eval x) 0 := by simp [univariateCubic_def]
        rw [h0, hline α] at hle
        exact hle
      have ha0 : a = 0 := by
        by_contra ha_ne
        have hdisc : univariateCubicDiscriminant a 0 0 = 0 := by
          simp [univariateCubicDiscriminant_def]
        exact not_isLocalMin_univariateCubic_of_discriminant_eq_zero ha_ne hdisc 0 hmin_zero
      rw [isStrictLocalMin_iff_nhds, Metric.eventually_nhds_iff] at hx
      obtain ⟨r, hr, hball⟩ := hx
      let t : ℝ := r / (2 * ‖de‖)
      have ht_pos : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hde))
      have hdist : dist (x + t • de) x < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
          show r / (2 * ‖de‖) * ‖de‖ = r / 2 by field_simp [(norm_pos_iff.mpr hde).ne']]
        linarith
      have hne : x + t • de ≠ x := by
        intro h0
        have : t • de = 0 := add_eq_left.mp h0
        rcases smul_eq_zero.mp this with ht0 | hde0
        · exact ht_pos.ne' ht0
        · exact hde hde0
      have hlt' := hball hdist hne
      have heval_eq : p.eval (x + t • de) = p.eval x := by
        rw [hline, ha0, univariateCubic_def]; ring
      linarith
    · exact hlt
  · rintro ⟨hgrad, hpos⟩
    have hfam : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (_ : Unit) (ξ : EuclideanSpace ℝ (Fin n)),
        a * ‖ξ‖ ^ 2 ≤ (p.hessian x).toQuadraticForm' ξ ∧
          (p.hessian x).toQuadraticForm' ξ ≤ b * ‖ξ‖ ^ 2 :=
      TauCeti.exists_uniform_quadratic_bounds (fun _ : Unit ↦ p.hessian x) continuous_const
        (fun _ ↦ hpos)
    obtain ⟨lam, _, hlam_pos, _, hbound⟩ := hfam
    have hlam_vec : ∀ v : EuclideanSpace ℝ (Fin n),
        lam * ‖v‖ ^ 2 ≤ ⟪v, (p.hessian x).toEuclideanLin v⟫_ℝ := fun v ↦ by
      have hq := (hbound () v).1
      rw [Matrix.toQuadraticForm'_apply] at hq
      exact hq.trans_eq (p.inner_toEuclideanLin_hessian_eq_dotProduct_mulVec x v).symm
    set M : ℝ := p.cubic.tensorNorm + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos p.cubic.tensorNorm_nonneg zero_lt_one
    set r : ℝ := 3 * lam / M
    have hr_pos : 0 < r := div_pos (mul_pos (by norm_num) hlam_pos) hM_pos
    rw [isStrictLocalMin_iff_nhds, Metric.eventually_nhds_iff]
    refine ⟨r, hr_pos, fun y hy hne ↦ ?_⟩
    set v : EuclideanSpace ℝ (Fin n) := y - x
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_lt : ‖v‖ < r := by simpa [dist_eq_norm, v] using hy
    have hexp : p.eval y =
        p.eval x + (1 / 2 : ℝ) * ⟪v, (p.hessian x).toEuclideanLin v⟫_ℝ +
          (1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ v) := by
      have h1 := p.eval_add x v
      rw [add_sub_cancel, hgrad, inner_zero_left, add_zero] at h1
      exact h1
    have hcub : |(1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ v)| ≤
        (1 / 6 : ℝ) * M * ‖v‖ ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      have htri := p.cubic.abs_toTrilinear_le_tensorNorm (fun _ ↦ v)
      rw [Fin.prod_univ_three] at htri
      have htn : p.cubic.tensorNorm ≤ M := by simp [M]
      have hnorm_cube : ‖v‖ * ‖v‖ * ‖v‖ = ‖v‖ ^ 3 := by ring
      calc (1 / 6 : ℝ) * |p.cubic.toTrilinear (fun _ ↦ v)|
          ≤ (1 / 6 : ℝ) * (p.cubic.tensorNorm * ‖v‖ ^ 3) := by gcongr; linarith [hnorm_cube]
        _ ≤ (1 / 6 : ℝ) * (M * ‖v‖ ^ 3) := by gcongr
        _ = (1 / 6 : ℝ) * M * ‖v‖ ^ 3 := by ring
    have h3 : (1 / 6 : ℝ) * M * ‖v‖ < (1 / 2 : ℝ) * lam := by
      have hlt' : M * ‖v‖ < 3 * lam := (lt_div_iff₀' hM_pos).mp hv_lt
      linarith
    have hcub_strict : (1 / 6 : ℝ) * M * ‖v‖ ^ 3 < (1 / 2 : ℝ) * lam * ‖v‖ ^ 2 := by
      have hsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
      calc (1 / 6 : ℝ) * M * ‖v‖ ^ 3
          = ((1 / 6 : ℝ) * M * ‖v‖) * ‖v‖ ^ 2 := by ring
        _ < ((1 / 2 : ℝ) * lam) * ‖v‖ ^ 2 := mul_lt_mul_of_pos_right h3 hsq
        _ = (1 / 2 : ℝ) * lam * ‖v‖ ^ 2 := by ring
    linarith [hlam_vec v, (abs_le.mp hcub).1]

/-- Equivalence between strict local minimality and `(IsLocalMin p.eval x ∧ (p.hessian x).PosDef)`.
-/
theorem isStrictLocalMin_iff_isLocalMin_and_posDef (p : CubicPolynomial n)
    (x : EuclideanSpace ℝ (Fin n)) :
    p.IsStrictLocalMin x ↔ IsLocalMin p.eval x ∧ (p.hessian x).PosDef :=
  ⟨fun h ↦ ⟨h.isLocalMin, (p.isStrictLocalMin_iff_grad_eq_zero_and_posDef x).mp h |>.2⟩,
    fun ⟨hl, hp⟩ ↦ (p.isStrictLocalMin_iff_grad_eq_zero_and_posDef x).mpr
      ⟨(IsLocalMin.isSecondOrderPoint hl).1, hp⟩⟩

/-- **Uniqueness of strict local minima (`\label{thm:cubic_local_min_uniqueness}`)**:
if `xStar` is a strict local minimum of `p` and `y` is any second-order stationary point of `p`,
then `y = xStar`. -/
theorem eq_of_isStrictLocalMin_of_isSecondOrderPoint {p : CubicPolynomial n}
    {xStar y : EuclideanSpace ℝ (Fin n)} (hx : p.IsStrictLocalMin xStar)
    (hy : p.IsSecondOrderPoint y) : y = xStar := by
  by_contra hne
  have hx2 := (p.isStrictLocalMin_iff_grad_eq_zero_and_posDef xStar).mp hx
  let d : EuclideanSpace ℝ (Fin n) := y - xStar
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  let a : ℝ := (1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ d)
  let b : ℝ := (1 / 2 : ℝ) * ⟪d, (p.hessian xStar).toEuclideanLin d⟫_ℝ
  have hb_pos : 0 < b := by
    have hd_pos : 0 < d.ofLp ⬝ᵥ (p.hessian xStar *ᵥ d.ofLp) :=
      hx2.2.dotProduct_mulVec_pos fun h0 ↦ hd (by ext i; exact congrFun h0 i)
    rw [show b = (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (p.hessian xStar *ᵥ d.ofLp)) from by
      simp [b, p.inner_toEuclideanLin_hessian_eq_dotProduct_mulVec xStar d]]
    positivity
  have hgrad1 : ⟪p.grad y, d⟫_ℝ = 3 * a + 2 * b := by
    have hline : ∀ t : ℝ, p.eval (xStar + t • d) = univariateCubic a b 0 (p.eval xStar) t :=
      fun t ↦ by rw [p.eval_add_smul, hx2.1, inner_zero_left]
    have hd_eval : HasDerivAt (fun t : ℝ ↦ p.eval (xStar + t • d))
        ⟪p.grad (xStar + (1 : ℝ) • d), d⟫_ℝ 1 := by
      have hg : HasDerivAt (fun t : ℝ ↦ xStar + t • d) d 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).smul_const d).const_add xStar
      have hc := (p.hasFDerivAt_eval _).comp_hasDerivAt 1 hg
      change HasDerivAt (fun t : ℝ ↦ p.eval (xStar + t • d))
        ((innerSL ℝ (p.grad (xStar + (1 : ℝ) • d))) d) 1 at hc
      simpa only [innerSL_apply_apply] using hc
    have hxy : xStar + (1 : ℝ) • d = y := by simp [d]
    rw [hxy] at hd_eval
    have hd_uni := hasDerivAt_univariateCubic a b 0 (p.eval xStar) 1
    have heq := hd_eval.unique (hd_uni.congr_of_eventuallyEq (.of_forall fun t ↦ hline t))
    simpa [mul_one, one_pow, add_zero] using heq
  have hq1_zero : 3 * a + 2 * b = 0 := by
    rw [← hgrad1, hy.1, inner_zero_left]
  have hhess1 : ⟪d, (p.hessian y).toEuclideanLin d⟫_ℝ = 6 * a + 2 * b := by
    have hhess_y : p.hessian y = p.hessian xStar + p.cubic.contract d := by
      simpa [d] using p.hessian_add xStar d
    rw [hhess_y, map_add, LinearMap.add_apply, inner_add_right]
    have ha' : ⟪d, (p.cubic.contract d).toEuclideanLin d⟫_ℝ = 6 * a := by
      simp only [a, SymmetricThreeTensor.toTrilinear_apply]
      ring
    have hb' : ⟪d, (p.hessian xStar).toEuclideanLin d⟫_ℝ = 2 * b := by
      simp only [b]; ring
    rw [ha', hb']; ring
  have hhess1_nonneg : 0 ≤ 6 * a + 2 * b := by
    rw [← hhess1, p.inner_toEuclideanLin_hessian_eq_dotProduct_mulVec y d]
    simpa [star_trivial] using hy.2.dotProduct_mulVec_nonneg d.ofLp
  linarith

theorem eq_of_isStrictLocalMin_of_isLocalMin {p : CubicPolynomial n}
    {xStar y : EuclideanSpace ℝ (Fin n)} (hx : p.IsStrictLocalMin xStar)
    (hy : IsLocalMin p.eval y) : y = xStar :=
  eq_of_isStrictLocalMin_of_isSecondOrderPoint hx (IsLocalMin.isSecondOrderPoint hy)

/-! ### Degenerate Non-Strict Local Minima and Trichotomy -/

private lemma trilinear_diag_zero_of_isLocalMin_ker {p : CubicPolynomial n}
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : IsLocalMin p.eval x0)
    {w : EuclideanSpace ℝ (Fin n)} (hw : (p.hessian x0).toEuclideanLin w = 0) :
    p.cubic.toTrilinear (fun _ ↦ w) = 0 := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  have hx2 := IsLocalMin.isSecondOrderPoint hx0
  have hquad0 : ⟪w, (p.hessian x0).toEuclideanLin w⟫_ℝ = 0 := by simp [hw]
  let a : ℝ := (1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ w)
  have hline : ∀ t : ℝ, p.eval (x0 + t • w) = univariateCubic a 0 0 (p.eval x0) t := fun t ↦ by
    rw [p.eval_add_smul, hx2.1, inner_zero_left, hquad0, mul_zero]
  have hmin_zero : IsLocalMin (univariateCubic a 0 0 (p.eval x0)) 0 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hx0
    obtain ⟨δ, hδ, hball0⟩ := hx0
    refine ⟨δ / ‖w‖, div_pos hδ (norm_pos_iff.mpr hw0), fun t ht ↦ ?_⟩
    have hdist0 : dist (x0 + t • w) x0 < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (lt_div_iff₀ (norm_pos_iff.mpr hw0)).mp (by simpa [Real.dist_eq] using ht)
    have hle := hball0 hdist0
    have h0 : p.eval x0 = univariateCubic a 0 0 (p.eval x0) 0 := by simp [univariateCubic_def]
    rw [h0, hline t] at hle
    exact hle
  have ha0 : a = 0 := by
    by_contra hane
    exact not_isLocalMin_univariateCubic_of_discriminant_eq_zero hane
      (by simp [univariateCubicDiscriminant_def]) 0 hmin_zero
  have ha_eq : a = (1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ w) := rfl
  linarith

private lemma trilinear_diag_add (H : SymmetricThreeTensor n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    H.toTrilinear (fun _ ↦ x + y) =
      H.toTrilinear (fun _ ↦ x) + 3 * H.toTrilinear ![x, x, y] +
        3 * H.toTrilinear ![x, y, y] + H.toTrilinear (fun _ ↦ y) := by
  let T := H.toTrilinear
  have h21 : T ![x, y, x] = T ![x, x, y] := by
    simpa [SymmetricThreeTensor.toTrilinear_apply, T] using
      H.inner_toEuclideanLin_contract_comm₂₃ x y x
  have h12 : T ![y, x, x] = T ![x, x, y] := by
    simpa [SymmetricThreeTensor.toTrilinear_apply, T] using
      H.inner_toEuclideanLin_contract_comm₁₃ y x x
  have h22 : T ![y, x, y] = T ![x, y, y] := by
    simpa [SymmetricThreeTensor.toTrilinear_apply, T] using
      H.inner_toEuclideanLin_contract_comm₁₂ y x y
  have h32 : T ![y, y, x] = T ![x, y, y] := by
    simpa [SymmetricThreeTensor.toTrilinear_apply, T] using
      H.inner_toEuclideanLin_contract_comm₁₃ y y x
  have expand : ∀ u v : EuclideanSpace ℝ (Fin n),
      T ![u, v, x + y] = T ![u, v, x] + T ![u, v, y] := fun u v ↦ by
    simp [T, SymmetricThreeTensor.toTrilinear_apply, map_add, inner_add_right]
  have expand1 : ∀ u v w : EuclideanSpace ℝ (Fin n),
      T ![u + v, w, x + y] = T ![u, w, x + y] + T ![v, w, x + y] := fun u v w ↦ by
    simp [T, SymmetricThreeTensor.toTrilinear_apply, inner_add_left]
  have expand2 : ∀ u v w : EuclideanSpace ℝ (Fin n),
      T ![u, v + w, x + y] = T ![u, v, x + y] + T ![u, w, x + y] := fun u v w ↦ by
    simp [T, SymmetricThreeTensor.toTrilinear_apply,
      SymmetricThreeTensor.contract_add_right, map_add, inner_add_right]; ring
  have hid : (fun _ : Fin 3 ↦ x + y) = ![x + y, x + y, x + y] := by
    ext i; fin_cases i <;> rfl
  have hid_x : (fun _ : Fin 3 ↦ x) = ![x, x, x] := by ext i; fin_cases i <;> rfl
  have hid_y : (fun _ : Fin 3 ↦ y) = ![y, y, y] := by ext i; fin_cases i <;> rfl
  change T (fun _ ↦ x + y) = T (fun _ ↦ x) + 3 * T ![x, x, y] + 3 * T ![x, y, y] + T (fun _ ↦ y)
  rw [hid, hid_x, hid_y, expand1, expand2, expand2, expand, expand, expand, expand]
  linarith [h21, h12, h22, h32]

private lemma trilinear_ker_ker_ker_zero {p : CubicPolynomial n}
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : IsLocalMin p.eval x0)
    {w1 w2 w3 : EuclideanSpace ℝ (Fin n)}
    (hw1 : (p.hessian x0).toEuclideanLin w1 = 0)
    (hw2 : (p.hessian x0).toEuclideanLin w2 = 0)
    (hw3 : (p.hessian x0).toEuclideanLin w3 = 0) :
    p.cubic.toTrilinear ![w1, w2, w3] = 0 := by
  let T := p.cubic.toTrilinear
  have hc : ∀ u : EuclideanSpace ℝ (Fin n),
      (p.hessian x0).toEuclideanLin u = 0 → T (fun _ ↦ u) = 0 := fun u hu ↦
    trilinear_diag_zero_of_isLocalMin_ker hx0 hu
  have hc1 := hc (w1 + w2 + w3) (by simp [map_add, hw1, hw2, hw3])
  have hc12 := hc (w1 + w2) (by simp [map_add, hw1, hw2])
  have hc13 := hc (w1 + w3) (by simp [map_add, hw1, hw3])
  have hc23 := hc (w2 + w3) (by simp [map_add, hw2, hw3])
  have hc_1 := hc w1 hw1
  have hc_2 := hc w2 hw2
  have hc_3 := hc w3 hw3
  have h12_exp := trilinear_diag_add p.cubic w1 w2
  have h13_exp := trilinear_diag_add p.cubic w1 w3
  have h23_exp := trilinear_diag_add p.cubic w2 w3
  have h123_exp := trilinear_diag_add p.cubic (w1 + w2) w3
  have h_12 : T ![w1 + w2, w1 + w2, w3] =
      T ![w1, w1, w3] + 2 * T ![w1, w2, w3] + T ![w2, w2, w3] := by
    have hperm : T ![w2, w1, w3] = T ![w1, w2, w3] := by
      simpa [T, SymmetricThreeTensor.toTrilinear_apply] using
        p.cubic.inner_toEuclideanLin_contract_comm₁₂ w2 w1 w3
    have e1 : ∀ u v : EuclideanSpace ℝ (Fin n),
        T ![w1 + w2, u, v] = T ![w1, u, v] + T ![w2, u, v] :=
      fun u v ↦ by simp [T, SymmetricThreeTensor.toTrilinear_apply, inner_add_left]
    have e2 : ∀ u : EuclideanSpace ℝ (Fin n),
        T ![u, w1 + w2, w3] = T ![u, w1, w3] + T ![u, w2, w3] := fun u ↦ by
      simp [T, SymmetricThreeTensor.toTrilinear_apply,
        SymmetricThreeTensor.contract_add_right, map_add, inner_add_right]
    rw [e1, e2, e2, hperm]
    ring
  have h_21 : T ![w1 + w2, w3, w3] = T ![w1, w3, w3] + T ![w2, w3, w3] := by
    simp [T, SymmetricThreeTensor.toTrilinear_apply, inner_add_left]
  have h2ab : 3 * (T ![w1, w1, w2] + T ![w1, w2, w2]) = 0 := by linarith
  have h2ac : 3 * (T ![w1, w1, w3] + T ![w1, w3, w3]) = 0 := by linarith
  have h2bc : 3 * (T ![w2, w2, w3] + T ![w2, w3, w3]) = 0 := by linarith
  linarith [h2ab, h2ac, h2bc]

private lemma trilinear_diag_zero_of_isLocalMin_orth_ker {p : CubicPolynomial n}
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : IsLocalMin p.eval x0)
    {u w : EuclideanSpace ℝ (Fin n)} (hw : (p.hessian x0).toEuclideanLin w = 0) :
    p.cubic.toTrilinear ![u, w, w] = 0 := by
  have hx2 := IsLocalMin.isSecondOrderPoint hx0
  have hwww : p.cubic.toTrilinear (fun _ ↦ w) = 0 := trilinear_diag_zero_of_isLocalMin_ker hx0 hw
  have hww0 : ⟪w, (p.hessian x0).toEuclideanLin w⟫_ℝ = 0 := by simp [hw]
  have huw0 : ⟪u, (p.hessian x0).toEuclideanLin w⟫_ℝ = 0 := by simp [hw]
  have hwu0 : ⟪w, (p.hessian x0).toEuclideanLin u⟫_ℝ = 0 := by
    rw [p.inner_toEuclideanLin_hessian_comm, huw0]
  have huu_nn : 0 ≤ ⟪u, (p.hessian x0).toEuclideanLin u⟫_ℝ := by
    rw [p.inner_toEuclideanLin_hessian_eq_dotProduct_mulVec]
    simpa [star_trivial] using hx2.2.dotProduct_mulVec_nonneg u.ofLp
  let A : ℝ := ⟪u, (p.hessian x0).toEuclideanLin u⟫_ℝ
  let B : ℝ := p.cubic.toTrilinear ![u, w, w]
  have hquad_nonneg : ∀ γ : ℝ, 0 ≤ (1 / 2 : ℝ) * γ ^ 2 * A + (1 / 2 : ℝ) * γ * B := by
    intro γ
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hx0
    obtain ⟨r, hr, hball⟩ := hx0
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (γ * t ^ 2) • u + t • w
    have hz_cont : ContinuousAt z 0 := by fun_prop
    have hz0 : z 0 = 0 := by simp [z]
    have h_small : ∀ᶠ t : ℝ in 𝓝[≠] 0, dist (x0 + z t) x0 < r := by
      have hdist : ContinuousAt (fun t : ℝ ↦ dist (x0 + z t) x0) 0 := by fun_prop
      have h0 : dist (x0 + z 0) x0 < r := by simpa [hz0] using hr
      exact nhdsWithin_le_nhds (hdist.eventually (gt_mem_nhds h0))
    have h_poly : ∀ t : ℝ, p.eval (x0 + z t) - p.eval x0 =
        t ^ 4 * ((1 / 2 : ℝ) * γ ^ 2 * A + (1 / 2 : ℝ) * γ * B +
          t * ((1 / 2 : ℝ) * γ ^ 2 * p.cubic.toTrilinear ![u, u, w]) +
          t ^ 2 * ((1 / 6 : ℝ) * γ ^ 3 * p.cubic.toTrilinear (fun _ ↦ u))) := by
      intro t
      have h1 := p.eval_add x0 (z t)
      rw [hx2.1, inner_zero_left, add_zero] at h1
      have hquad_z : ⟪z t, (p.hessian x0).toEuclideanLin (z t)⟫_ℝ = γ ^ 2 * t ^ 4 * A := by
        simp only [z, map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, hww0, huw0, hwu0, mul_zero, add_zero]
        simp only [A]; ring
      have hcub_z : p.cubic.toTrilinear (fun _ ↦ z t) =
          γ ^ 3 * t ^ 6 * p.cubic.toTrilinear (fun _ ↦ u) +
            3 * γ ^ 2 * t ^ 5 * p.cubic.toTrilinear ![u, u, w] +
            3 * γ * t ^ 4 * B := by
        let T := p.cubic.toTrilinear
        have he := trilinear_diag_add p.cubic ((γ * t ^ 2) • u) (t • w)
        have s0 : T (fun _ ↦ (γ * t ^ 2) • u) = (γ * t ^ 2) ^ 3 * T (fun _ ↦ u) := by
          have := T.map_smul_univ (fun _ ↦ γ * t ^ 2) (fun _ ↦ u)
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
            this
        have s3 : T (fun _ ↦ t • w) = t ^ 3 * T (fun _ ↦ w) := by
          have := T.map_smul_univ (fun _ ↦ t) (fun _ ↦ w)
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
            this
        have s1 : T ![(γ * t ^ 2) • u, (γ * t ^ 2) • u, t • w] =
            (γ * t ^ 2) ^ 2 * t * T ![u, u, w] := by
          have h1 := T.map_smul_univ ![γ * t ^ 2, γ * t ^ 2, t] ![u, u, w]
          have heq1 : (fun i : Fin 3 ↦ ![γ * t ^ 2, γ * t ^ 2, t] i • ![u, u, w] i) =
              ![(γ * t ^ 2) • u, (γ * t ^ 2) • u, t • w] := by
            ext i; fin_cases i <;> rfl
          rw [heq1, Fin.prod_univ_three] at h1
          simpa [smul_eq_mul, sq] using h1
        have s2 : T ![(γ * t ^ 2) • u, t • w, t • w] =
            (γ * t ^ 2) * t ^ 2 * B := by
          have h1 := T.map_smul_univ ![γ * t ^ 2, t, t] ![u, w, w]
          have heq1 : (fun i : Fin 3 ↦ ![γ * t ^ 2, t, t] i • ![u, w, w] i) =
              ![(γ * t ^ 2) • u, t • w, t • w] := by
            ext i; fin_cases i <;> rfl
          rw [heq1, Fin.prod_univ_three] at h1
          have h1' : T ![(γ * t ^ 2) • u, t • w, t • w] =
              (γ * t ^ 2) * (t * t) * T ![u, w, w] := by
            simpa [smul_eq_mul, mul_assoc] using h1
          rw [h1']
          simp only [B, T, sq]
        have hT_w : p.cubic.toTrilinear (fun _ ↦ w) = 0 := hwww
        change p.cubic.toTrilinear (fun _ ↦ (γ * t ^ 2) • u + t • w) = _ at he
        rw [s0, s1, s2, s3, hT_w, mul_zero, add_zero] at he
        change p.cubic.toTrilinear (fun _ ↦ z t) = _
        linarith
      linarith
    have h_div_nonneg : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        0 ≤ (1 / 2 : ℝ) * γ ^ 2 * A + (1 / 2 : ℝ) * γ * B +
          t * ((1 / 2 : ℝ) * γ ^ 2 * p.cubic.toTrilinear ![u, u, w]) +
          t ^ 2 * ((1 / 6 : ℝ) * γ ^ 3 * p.cubic.toTrilinear (fun _ ↦ u)) := by
      filter_upwards [h_small, self_mem_nhdsWithin] with t ht hne
      have hge := hball ht
      have hsub : 0 ≤ p.eval (x0 + z t) - p.eval x0 := sub_nonneg.mpr hge
      rw [h_poly t] at hsub
      have ht4 : 0 < t ^ 4 := by
        have ht_sq : 0 < t ^ 2 := sq_pos_of_ne_zero hne
        nlinarith [show t ^ 4 = (t ^ 2) ^ 2 by ring]
      exact nonneg_of_mul_nonneg_right hsub ht4
    have htend : Tendsto (fun t : ℝ ↦
        (1 / 2 : ℝ) * γ ^ 2 * A + (1 / 2 : ℝ) * γ * B +
          t * ((1 / 2 : ℝ) * γ ^ 2 * p.cubic.toTrilinear ![u, u, w]) +
          t ^ 2 * ((1 / 6 : ℝ) * γ ^ 3 * p.cubic.toTrilinear (fun _ ↦ u))) (𝓝[≠] 0)
        (𝓝 ((1 / 2 : ℝ) * γ ^ 2 * A + (1 / 2 : ℝ) * γ * B)) := by
      have hc : Continuous (fun t : ℝ ↦
          (1 / 2 : ℝ) * γ ^ 2 * A + (1 / 2 : ℝ) * γ * B +
            t * ((1 / 2 : ℝ) * γ ^ 2 * p.cubic.toTrilinear ![u, u, w]) +
            t ^ 2 * ((1 / 6 : ℝ) * γ ^ 3 * p.cubic.toTrilinear (fun _ ↦ u))) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend h_div_nonneg
  by_contra hB
  rcases eq_or_lt_of_le huu_nn with hA0 | hA_pos
  · have h1 := hquad_nonneg (if 0 < B then -1 else 1)
    have hA' : A = 0 := hA0.symm
    rw [hA'] at h1
    split_ifs at h1 with hBp
    · linarith
    · have hBn : B < 0 := lt_of_le_of_ne (not_lt.mp hBp) hB
      linarith
  · have h1 := hquad_nonneg (-B / (2 * A))
    have hval : (1 / 2 : ℝ) * (-B / (2 * A)) ^ 2 * A + (1 / 2 : ℝ) * (-B / (2 * A)) * B =
        -B ^ 2 / (8 * A) := by
      have hAne : (A : ℝ) ≠ 0 := hA_pos.ne'
      field_simp [hAne]
      ring
    rw [hval] at h1
    have hneg : -B ^ 2 / (8 * A) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hB)) (by positivity)
    linarith

private lemma trilinear_polar_orth_ker {p : CubicPolynomial n}
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : IsLocalMin p.eval x0)
    {u w1 w2 : EuclideanSpace ℝ (Fin n)}
    (hw1 : (p.hessian x0).toEuclideanLin w1 = 0)
    (hw2 : (p.hessian x0).toEuclideanLin w2 = 0) :
    p.cubic.toTrilinear ![u, w1, w2] = 0 := by
  let T := p.cubic.toTrilinear
  have hc1 := trilinear_diag_zero_of_isLocalMin_orth_ker hx0 (u := u) hw1
  have hc2 := trilinear_diag_zero_of_isLocalMin_orth_ker hx0 (u := u) hw2
  have hc12 := trilinear_diag_zero_of_isLocalMin_orth_ker hx0 (u := u)
    (w := w1 + w2) (by simp [map_add, hw1, hw2])
  have expand : T ![u, w1 + w2, w1 + w2] =
      T ![u, w1, w1] + 2 * T ![u, w1, w2] + T ![u, w2, w2] := by
    have e1 : ∀ a : EuclideanSpace ℝ (Fin n),
        T ![u, a, w1 + w2] = T ![u, a, w1] + T ![u, a, w2] :=
      fun a ↦ by simp [T, SymmetricThreeTensor.toTrilinear_apply, map_add, inner_add_right]
    have e2 : ∀ a : EuclideanSpace ℝ (Fin n),
        T ![u, w1 + w2, a] = T ![u, w1, a] + T ![u, w2, a] := fun a ↦ by
      simp [T, SymmetricThreeTensor.toTrilinear_apply,
        SymmetricThreeTensor.contract_add_right, map_add, inner_add_right]
    have hsymm : T ![u, w2, w1] = T ![u, w1, w2] := by
      simpa [T, SymmetricThreeTensor.toTrilinear_apply] using
        p.cubic.inner_toEuclideanLin_contract_comm₂₃ u w2 w1
    rw [e1, e2, e2]
    linarith [hsymm]
  linarith

private lemma exists_infinite_localMin_of_not_posDef {p : CubicPolynomial n}
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : IsLocalMin p.eval x0)
    (hnpd : ¬ (p.hessian x0).PosDef) :
    (∀ y, ¬ p.IsStrictLocalMin y) ∧
      Set.Infinite {y : EuclideanSpace ℝ (Fin n) | IsLocalMin p.eval y} := by
  have hx2 := IsLocalMin.isSecondOrderPoint hx0
  have hnot_inj : ¬ Function.Injective (p.hessian x0).mulVec := by
    rwa [← hx2.2.posDef_iff_mulVec_injective]
  have hker_nontriv :
      ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ (p.hessian x0).toEuclideanLin v = 0 := by
    have hnot_inj' : ¬ Function.Injective (p.hessian x0).mulVecLin := fun h ↦ hnot_inj h
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj'
    push Not at hnot_inj'
    obtain ⟨v0, hv0_mem, hv0_ne⟩ := hnot_inj'
    refine ⟨WithLp.toLp 2 v0, fun h0 ↦ hv0_ne ?_, ?_⟩
    · ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) h0
    · ext i
      simpa [Matrix.toLpLin_apply] using congrFun (LinearMap.mem_ker.mp hv0_mem) i
  obtain ⟨v, hv_ne, hv_ker⟩ := hker_nontriv
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (p.hessian x0).toEuclideanLin
  have horth_exists : ∀ z : EuclideanSpace ℝ (Fin n), ∃ u ∈ Kᗮ, ∃ w ∈ K, z = u + w := fun z ↦ by
    refine ⟨z - K.starProjection z, Submodule.sub_starProjection_mem_orthogonal z,
      K.starProjection z, Submodule.starProjection_apply_mem K z, by abel⟩
  have hlam : ∃ lam : ℝ, 0 < lam ∧
      ∀ u ∈ Kᗮ, lam * ‖u‖ ^ 2 ≤ ⟪u, (p.hessian x0).toEuclideanLin u⟫_ℝ := by
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      Kᗮ ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    by_cases hS_ne : S.Nonempty
    · have hS_compact : IsCompact S := by
        have h1 : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
          isCompact_sphere 0 1
        have hclosed : IsClosed (Kᗮ : Set (EuclideanSpace ℝ (Fin n))) :=
          Submodule.isClosed_of_finiteDimensional Kᗮ
        exact h1.of_isClosed_subset (hclosed.inter Metric.isClosed_sphere) Set.inter_subset_right
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
          ⟪u, (p.hessian x0).toEuclideanLin u⟫_ℝ) :=
        continuous_id.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) (p.hessian x0)).continuous)
      obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
        hS_compact.exists_isMinOn hS_ne hcont.continuousOn
      set lam : ℝ := ⟪uStar, (p.hessian x0).toEuclideanLin uStar⟫_ℝ
      have hnorm1 : ‖uStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huStar_mem.2
      have hlam_pos : 0 < lam := by
        have hnn : 0 ≤ lam := by
          rw [show lam = uStar.ofLp ⬝ᵥ (p.hessian x0 *ᵥ uStar.ofLp) from
            p.inner_toEuclideanLin_hessian_eq_dotProduct_mulVec x0 uStar]
          simpa [star_trivial] using hx2.2.dotProduct_mulVec_nonneg uStar.ofLp
        rcases hnn.eq_or_lt with h0 | hgt
        · exfalso
          have hmv : p.hessian x0 *ᵥ uStar.ofLp = 0 :=
            (hx2.2.dotProduct_mulVec_zero_iff).mp (by
              have h0' : lam = 0 := h0.symm
              have h_dot := p.inner_toEuclideanLin_hessian_eq_dotProduct_mulVec x0 uStar
              rw [show ⟪uStar, (p.hessian x0).toEuclideanLin uStar⟫_ℝ = lam from rfl, h0'] at h_dot
              simpa [star_trivial] using h_dot.symm)
          have huStar_K : uStar ∈ K := by
            ext i; simpa [Matrix.toLpLin_apply] using congrFun hmv i
          have hself : ⟪uStar, uStar⟫_ℝ = 0 := huStar_mem.1 uStar huStar_K
          rw [real_inner_self_eq_norm_sq, hnorm1, one_pow] at hself
          norm_num at hself
        · exact hgt
      refine ⟨lam, hlam_pos, fun u hu ↦ ?_⟩
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let u1 : EuclideanSpace ℝ (Fin n) := (‖u‖⁻¹) • u
        have hu1 : u1 ∈ S := by
          refine ⟨(Kᗮ).smul_mem _ hu, ?_⟩
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hpos.ne']
        have hmin1 : lam ≤ ⟪u1, (p.hessian x0).toEuclideanLin u1⟫_ℝ := huStar_min hu1
        have hscale : ⟪u, (p.hessian x0).toEuclideanLin u⟫_ℝ =
            ‖u‖ ^ 2 * ⟪u1, (p.hessian x0).toEuclideanLin u1⟫_ℝ := by
          have hu_eq : u = ‖u‖ • u1 := by simp [u1, smul_smul, mul_inv_cancel₀ hpos.ne']
          conv_lhs => rw [hu_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hscale, mul_comm lam]
        exact mul_le_mul_of_nonneg_left hmin1 (sq_nonneg ‖u‖)
    · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
      have hu0 : u = 0 := by
        by_contra hne
        have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hne
        refine hS_ne ⟨(‖u‖⁻¹) • u, (Kᗮ).smul_mem _ hu, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hpos.ne']
      simp [hu0]
  obtain ⟨lam, hlam_pos, hlam⟩ := hlam
  set M : ℝ := p.cubic.tensorNorm + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos p.cubic.tensorNorm_nonneg zero_lt_one
  set tBound : ℝ := lam / (2 * M * (‖v‖ + 1))
  have htBound_pos : 0 < tBound := by positivity
  have hlocal : ∀ t : ℝ, |t| < tBound → IsLocalMin p.eval (x0 + t • v) := by
    intro t ht
    set δ : ℝ := lam / (4 * M)
    have hδ_pos : 0 < δ := by positivity
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    set z : EuclideanSpace ℝ (Fin n) := y - (x0 + t • v)
    have hz_lt : ‖z‖ < δ := by simpa [dist_eq_norm, z] using hy
    obtain ⟨u, huK, w, hwK, hzuw⟩ := horth_exists z
    have hu_norm : ‖u‖ ≤ ‖z‖ := by
      have huw : ⟪u, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact huK w hwK
      have hsq : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, huw, mul_zero, add_zero]
      have hle : ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := by rw [hzuw]; linarith [sq_nonneg ‖w‖]
      exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg z)).mp hle
    have hw_norm : ‖w‖ ≤ ‖z‖ := by
      have huw : ⟪u, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact huK w hwK
      have hsq : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, huw, mul_zero, add_zero]
      have hle : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by rw [hzuw]; linarith [sq_nonneg ‖u‖]
      exact (sq_le_sq₀ (norm_nonneg w) (norm_nonneg z)).mp hle
    have hx_sub : p.eval y - p.eval (x0 + t • v) =
        p.eval (x0 + (u + (w + t • v))) - p.eval (x0 + t • v) := by
      have hy_eq : y = x0 + (u + (w + t • v)) := by
        calc y = (x0 + t • v) + z := by simp [z]
          _ = (x0 + t • v) + (u + w) := by rw [hzuw]
          _ = x0 + (u + (w + t • v)) := by abel
      rw [hy_eq]
    have h_diff : p.eval (x0 + (u + (w + t • v))) - p.eval (x0 + t • v) =
        (1 / 2 : ℝ) * ⟪u, (p.hessian x0).toEuclideanLin u⟫_ℝ +
          (t / 2 : ℝ) * p.cubic.toTrilinear ![u, u, v] +
          (1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ u) +
          (1 / 2 : ℝ) * p.cubic.toTrilinear ![u, u, w] := by
      have hgrad_x0 : p.grad x0 = 0 := hx2.1
      have h1 := p.eval_add x0 (u + (w + t • v))
      have h2 := p.eval_add x0 (t • v)
      rw [hgrad_x0, inner_zero_left, add_zero] at h1 h2
      have hH_tv : ⟪t • v, (p.hessian x0).toEuclideanLin (t • v)⟫_ℝ = 0 := by
        have hkv : (p.hessian x0).toEuclideanLin v = 0 := hv_ker
        simp [map_smul, hkv]
      have hT_tv : p.cubic.toTrilinear (fun _ ↦ t • v) = 0 := by
        have := trilinear_diag_zero_of_isLocalMin_ker hx0 hv_ker
        have hs := p.cubic.toTrilinear.map_smul_univ (fun _ : Fin 3 ↦ t) (fun _ ↦ v)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
        rw [show (fun _ : Fin 3 ↦ t • v) = fun _ : Fin 3 ↦ t • v from rfl, hs, this, mul_zero]
      have hH_full : ⟪u + (w + t • v), (p.hessian x0).toEuclideanLin (u + (w + t • v))⟫_ℝ =
          ⟪u, (p.hessian x0).toEuclideanLin u⟫_ℝ := by
        have hw0 : (p.hessian x0).toEuclideanLin w = 0 := hwK
        have hv0 : (p.hessian x0).toEuclideanLin v = 0 := hv_ker
        have h_lin : (p.hessian x0).toEuclideanLin (u + (w + t • v)) =
            (p.hessian x0).toEuclideanLin u := by
          simp [map_add, map_smul, hw0, hv0]
        rw [h_lin, inner_add_left, inner_add_left, real_inner_smul_left]
        have huw : ⟪w, (p.hessian x0).toEuclideanLin u⟫_ℝ = 0 := by
          rw [p.inner_toEuclideanLin_hessian_comm, hw0, inner_zero_right]
        have huv : ⟪v, (p.hessian x0).toEuclideanLin u⟫_ℝ = 0 := by
          rw [p.inner_toEuclideanLin_hessian_comm, hv0, inner_zero_right]
        rw [huw, huv]; ring
      let T := p.cubic.toTrilinear
      let kvec : EuclideanSpace ℝ (Fin n) := w + t • v
      have hkvec : (p.hessian x0).toEuclideanLin kvec = 0 := by
        have hw0 : (p.hessian x0).toEuclideanLin w = 0 := hwK
        simp [kvec, map_add, map_smul, hw0, hv_ker]
      have hT_kvec : T (fun _ ↦ kvec) = 0 := trilinear_diag_zero_of_isLocalMin_ker hx0 hkvec
      have hT_ukvec : T ![u, kvec, kvec] = 0 :=
        trilinear_polar_orth_ker hx0 hkvec hkvec
      have hT_exp := trilinear_diag_add p.cubic u kvec
      have hT_uuk : T ![u, u, kvec] = T ![u, u, w] + t * T ![u, u, v] := by
        simp [kvec, T, SymmetricThreeTensor.toTrilinear_apply, map_add, map_smul, inner_add_right,
          real_inner_smul_right]
      have hT_final : T (fun _ ↦ u + (w + t • v)) =
          T (fun _ ↦ u) + 3 * T ![u, u, w] + 3 * t * T ![u, u, v] := by
        change p.cubic.toTrilinear (fun _ ↦ u + kvec) = _
        rw [hT_exp, hT_kvec, hT_ukvec, hT_uuk]
        ring
      linarith [hT_final]
    have hbound1 : |(t / 2 : ℝ) * p.cubic.toTrilinear ![u, u, v]| ≤
        (lam / 4 : ℝ) * ‖u‖ ^ 2 := by
      have htri : |p.cubic.toTrilinear ![u, u, v]| ≤
          p.cubic.tensorNorm * (‖u‖ * ‖u‖ * ‖v‖) := by
        simpa [Fin.prod_univ_three, mul_assoc] using
          p.cubic.abs_toTrilinear_le_tensorNorm ![u, u, v]
      have habs : |(t / 2 : ℝ) * p.cubic.toTrilinear ![u, u, v]| ≤
          (|t| / 2) * (M * ‖v‖) * ‖u‖ ^ 2 := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htm : p.cubic.tensorNorm ≤ M := by simp [M]
        calc (|t| / 2) * |p.cubic.toTrilinear ![u, u, v]|
            ≤ (|t| / 2) * (p.cubic.tensorNorm * (‖u‖ * ‖u‖ * ‖v‖)) := by gcongr
          _ ≤ (|t| / 2) * (M * (‖u‖ * ‖u‖ * ‖v‖)) := by gcongr
          _ = (|t| / 2) * (M * ‖v‖) * ‖u‖ ^ 2 := by ring
      have ht_small : |t| * (M * ‖v‖) ≤ lam / 2 := by
        have hlt1 : |t| * (2 * M * (‖v‖ + 1)) < lam := (lt_div_iff₀ (by positivity)).mp ht
        have hnn : 0 ≤ |t| := abs_nonneg t
        nlinarith [norm_nonneg v]
      calc |(t / 2 : ℝ) * p.cubic.toTrilinear ![u, u, v]|
          ≤ (|t| / 2) * (M * ‖v‖) * ‖u‖ ^ 2 := habs
        _ ≤ (lam / 4 : ℝ) * ‖u‖ ^ 2 := by
            have hcoeff : (|t| / 2) * (M * ‖v‖) ≤ lam / 4 := by linarith
            exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have hbound2 : |(1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ u) +
          (1 / 2 : ℝ) * p.cubic.toTrilinear ![u, u, w]| ≤
        (lam / 4 : ℝ) * ‖u‖ ^ 2 := by
      have htri1 := p.cubic.abs_toTrilinear_le_tensorNorm (fun _ ↦ u)
      have htri2 := p.cubic.abs_toTrilinear_le_tensorNorm ![u, u, w]
      rw [Fin.prod_univ_three] at htri1 htri2
      have htri2' : |p.cubic.toTrilinear ![u, u, w]| ≤
          p.cubic.tensorNorm * (‖u‖ * ‖u‖ * ‖w‖) := htri2
      have hM : p.cubic.tensorNorm ≤ M := by simp [M]
      have hu_lt : ‖u‖ < δ := hu_norm.trans_lt hz_lt
      have hw_lt : ‖w‖ < δ := hw_norm.trans_lt hz_lt
      have h1 : |(1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ u)| ≤
          (1 / 6 : ℝ) * (M * δ) * ‖u‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
        calc (1 / 6 : ℝ) * |p.cubic.toTrilinear (fun _ ↦ u)|
            ≤ (1 / 6 : ℝ) * (p.cubic.tensorNorm * (‖u‖ * ‖u‖ * ‖u‖)) := by gcongr
          _ ≤ (1 / 6 : ℝ) * (M * (δ * ‖u‖ * ‖u‖)) := by gcongr
          _ = (1 / 6 : ℝ) * (M * δ) * ‖u‖ ^ 2 := by ring
      have h2 : |(1 / 2 : ℝ) * p.cubic.toTrilinear ![u, u, w]| ≤
          (1 / 2 : ℝ) * (M * δ) * ‖u‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc (1 / 2 : ℝ) * |p.cubic.toTrilinear ![u, u, w]|
            ≤ (1 / 2 : ℝ) * (p.cubic.tensorNorm * (‖u‖ * ‖u‖ * ‖w‖)) := by gcongr
          _ ≤ (1 / 2 : ℝ) * (M * (‖u‖ * ‖u‖ * δ)) := by gcongr
          _ = (1 / 2 : ℝ) * (M * δ) * ‖u‖ ^ 2 := by ring
      have hMδ : M * δ = lam / 4 := by
        simp only [δ]; field_simp [hM_pos.ne']
      calc |(1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ u) +
              (1 / 2 : ℝ) * p.cubic.toTrilinear ![u, u, w]|
          ≤ |(1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ u)| +
              |(1 / 2 : ℝ) * p.cubic.toTrilinear ![u, u, w]| := abs_add_le _ _
        _ ≤ ((1 / 6 : ℝ) * (M * δ) + (1 / 2 : ℝ) * (M * δ)) * ‖u‖ ^ 2 := by linarith
        _ ≤ (lam / 4 : ℝ) * ‖u‖ ^ 2 := by
            rw [hMδ]
            have : ((1 / 6 : ℝ) * (lam / 4) + (1 / 2 : ℝ) * (lam / 4)) ≤ lam / 4 := by linarith
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hlow : (0 : ℝ) ≤ (1 / 2 : ℝ) * (lam * ‖u‖ ^ 2) - (lam / 4 : ℝ) * ‖u‖ ^ 2 -
        (lam / 4 : ℝ) * ‖u‖ ^ 2 := by ring_nf; exact le_rfl
    have hhess_u := hlam u (fun w hwK ↦ huK w hwK)
    linarith [hx_sub, h_diff, hhess_u, hlow, (abs_le.mp hbound1).1, (abs_le.mp hbound2).1]
  have hno_strict : ∀ y, ¬ p.IsStrictLocalMin y := fun y hy ↦ by
    have h0 : x0 = y := eq_of_isStrictLocalMin_of_isLocalMin hy hx0
    exact hnpd (h0 ▸ ((p.isStrictLocalMin_iff_grad_eq_zero_and_posDef y).mp hy).2)
  refine ⟨hno_strict, ?_⟩
  have hinj : Function.Injective (fun t : ℝ ↦ x0 + t • v) := fun t1 t2 h ↦ by
    have hdiff : (t1 - t2) • v = 0 := by
      have : t1 • v = t2 • v := add_left_cancel h
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.mp hdiff with ht0 | hv0
    · linarith
    · exact False.elim (hv_ne hv0)
  have hIoo_inf : (Set.Ioo (-tBound) tBound).Infinite := Set.Ioo_infinite (by linarith)
  refine (hIoo_inf.image hinj.injOn).mono ?_
  rintro y ⟨t, ht, rfl⟩
  exact hlocal t (abs_lt.mpr ⟨ht.1, ht.2⟩)

/-- **Local-minimum trichotomy (`\label{thm:cubic_local_min_trichotomy}`)**:
every `n`-variate cubic polynomial `p` satisfies a mutually exclusive 3-way classification:
1. `p` has no local minima on `ℝⁿ`;
2. `p` has a unique local minimum on `ℝⁿ`, which is strict; or
3. `p` has no strict local minima and infinitely many non-strict local minima on `ℝⁿ`. -/
theorem localMin_trichotomy (p : CubicPolynomial n) :
    let R1 := ∀ x : EuclideanSpace ℝ (Fin n), ¬ IsLocalMin p.eval x
    let R2 := (∃! x : EuclideanSpace ℝ (Fin n), IsLocalMin p.eval x) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), IsLocalMin p.eval x → p.IsStrictLocalMin x
    let R3 := (∀ x : EuclideanSpace ℝ (Fin n), ¬ p.IsStrictLocalMin x) ∧
      Set.Infinite {x : EuclideanSpace ℝ (Fin n) | IsLocalMin p.eval x ∧ ¬ p.IsStrictLocalMin x}
    (R1 ∧ ¬ R2 ∧ ¬ R3) ∨ (¬ R1 ∧ R2 ∧ ¬ R3) ∨ (¬ R1 ∧ ¬ R2 ∧ R3) := by
  intro R1 R2 R3
  have not_R1_R2 : R1 → ¬ R2 := fun h1 ⟨⟨x, hx, _⟩, _⟩ ↦ h1 x hx
  have not_R1_R3 : R1 → ¬ R3 := fun h1 ⟨_, hinf⟩ ↦ by
    obtain ⟨x, hx⟩ := hinf.nonempty
    exact h1 x hx.1
  have not_R2_R3 : R2 → ¬ R3 := fun ⟨⟨x, hx, _⟩, hstrict⟩ ⟨hns, _⟩ ↦ hns x (hstrict x hx)
  by_cases hex : ∃ x : EuclideanSpace ℝ (Fin n), IsLocalMin p.eval x
  · obtain ⟨x0, hx0⟩ := hex
    by_cases hpd : (p.hessian x0).PosDef
    · have hxs : p.IsStrictLocalMin x0 :=
        (p.isStrictLocalMin_iff_isLocalMin_and_posDef x0).mpr ⟨hx0, hpd⟩
      have h2 : R2 :=
        ⟨⟨x0, hx0, fun y hy ↦ p.eq_of_isStrictLocalMin_of_isLocalMin hxs hy⟩,
          fun y hy ↦ (p.eq_of_isStrictLocalMin_of_isLocalMin hxs hy) ▸ hxs⟩
      have hn1 : ¬ R1 := fun h1 ↦ h1 x0 hx0
      exact Or.inr (Or.inl ⟨hn1, h2, not_R2_R3 h2⟩)
    · obtain ⟨hns, hinf⟩ := exists_infinite_localMin_of_not_posDef hx0 hpd
      have h3 : R3 := ⟨hns, by
        refine hinf.mono fun x hx ↦ ⟨hx, hns x⟩⟩
      have hn1 : ¬ R1 := fun h1 ↦ h1 x0 hx0
      have hn2 : ¬ R2 := fun ⟨⟨x, hx, _⟩, hstrict⟩ ↦ hns x (hstrict x hx)
      exact Or.inr (Or.inr ⟨hn1, hn2, h3⟩)
  · push Not at hex
    have h1 : R1 := hex
    exact Or.inl ⟨h1, not_R1_R2 h1, not_R1_R3 h1⟩

end LocalMin

end CubicPolynomial

end PaperLib.Optimization
