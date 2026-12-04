module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import TauCeti.Analysis.Convex.Section.Basic

import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.DirectionalCalculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Spectrum

/-!
# General Interior Pogorelov `C²` A Priori Estimates for Real Monge–Ampère Equations

This module proves the classical interior Pogorelov `C²` a priori estimate for `C⁴` strictly
convex solutions of the real Monge–Ampère equation `det (D² u) = exp g` (and `det (D² u) = f > 0`)
on bounded open domains, together with its boundary-continuous sublevel limit (`u = 0` on
`frontier Ω`) and its application to strictly interior convex sections (`TauCeti.convexSection`)
yielding explicit uniform ellipticity of both `mongeAmpereHessian u` and `mongeAmpereCofactor u`.
All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MongeAmpere.Regularity.pogorelovInteriorConst`: explicit positive constant depending
  only on `(n, M₀, M₁, K₁, K₂)`.

## Main results

- `PaperLib.MongeAmpere.Regularity.pogorelov_interior_c2_bound`: interior Pogorelov `C²`
  quadratic-form bound
  `(-u x - c₀) ^ 2 * ⟪D² u(x) w, w⟫ ≤ pogorelovInteriorConst n M₀ M₁ K₁ K₂ * ‖w‖ ^ 2` for
  `u ∈ C⁴(W)`, `g ∈ C²(W)`, and `det (D² u) = exp g` on `U` with `closure U ⊆ W`.
- `PaperLib.MongeAmpere.Regularity.pogorelov_interior_fderiv_gradient_bound` and
  `PaperLib.MongeAmpere.Regularity.pogorelov_interior_iteratedFDeriv_two_bound`: operator-norm
  Hessian bounds derived from `pogorelov_interior_c2_bound`.
- `PaperLib.MongeAmpere.Regularity.pogorelov_interior_c2_bound_of_det_eq`: `det (D² u) = f`
  formulation with `0 < c_f ≤ f`.
- `PaperLib.MongeAmpere.Regularity.pogorelov_interior_c2_bound_of_eq_zero_frontier`:
  boundary-continuous version (`u ∈ C⁴(Ω) ∩ C⁰(closure Ω)`, `u = 0` on `frontier Ω`) via sublevel
  approximation.
- `PaperLib.MongeAmpere.Regularity.pogorelov_convexSection_c2_bound` and
  `PaperLib.MongeAmpere.Regularity.uniformlyEllipticOn_subSection_of_pogorelov`: interior `C²`
  bound and uniform ellipticity of the Hessian and cofactor matrices on strictly interior
  sub-sections `S_θ`.

## References

- A. V. Pogorelov, *The Dirichlet problem for the multidimensional analogue of the Monge–Ampère
  equation*, Dokl. Akad. Nauk SSSR 201 (1971), 790–793.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, 2001, §17.6.
- C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Birkhäuser, 2016, Theorem 4.2.1.
- A. Figalli, *The Monge–Ampère Equation and Its Applications*, European Mathematical Society,
  2017, Theorem 3.1.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace PaperLib.MongeAmpere.Regularity

section Constants

/-- Explicit constant in the general interior Pogorelov `C²` estimate for `det (D² u) = exp g`. -/
def pogorelovInteriorConst (n : ℕ) (M₀ M₁ K₁ K₂ : ℝ) : ℝ :=
  Real.exp (1 / 4) *
    (M₀ ^ 2 + 1 + 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + K₂ * M₀ ^ 2) +
      M₁ * K₁ * M₀ ^ 2)

/-- Unfolding identity for `PaperLib.MongeAmpere.Regularity.pogorelovInteriorConst`. -/
theorem pogorelovInteriorConst_def (n : ℕ) (M₀ M₁ K₁ K₂ : ℝ) :
    pogorelovInteriorConst n M₀ M₁ K₁ K₂ =
      Real.exp (1 / 4) *
        (M₀ ^ 2 + 1 + 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + K₂ * M₀ ^ 2) +
          M₁ * K₁ * M₀ ^ 2) := by
  rw [pogorelovInteriorConst]

/-- Positivity of `pogorelovInteriorConst` for nonnegative parameters. -/
theorem pogorelovInteriorConst_pos (n : ℕ) {M₀ M₁ K₁ K₂ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    0 < pogorelovInteriorConst n M₀ M₁ K₁ K₂ := by
  rw [pogorelovInteriorConst_def]; positivity

/-- Nonnegativity of `pogorelovInteriorConst` for nonnegative parameters. -/
theorem pogorelovInteriorConst_nonneg (n : ℕ) {M₀ M₁ K₁ K₂ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    0 ≤ pogorelovInteriorConst n M₀ M₁ K₁ K₂ :=
  (pogorelovInteriorConst_pos n hM₀ hM₁ hK₁ hK₂).le

end Constants

section PrivateHelpers

open TauCeti (dirDeriv hessMat)

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Algebraic reduction at the interior maximum point of the Pogorelov test function. -/
private lemma pogorelov_algebra_at_max {i₀ : Fin n}
    {v A M₀ M₁ K₁ K₂ : ℝ} {lam u₁ : Fin n → ℝ}
    (hv_pos : 0 < v) (hv_le : v ≤ M₀) (hM₁ : 0 ≤ M₁) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hlam_pos : ∀ i, 0 < lam i) (hA_def : A = 1 / (2 * (M₁ ^ 2 + 1)))
    (hu₁_sq : ∀ i, (u₁ i) ^ 2 ≤ M₁ ^ 2)
    (hineq : 0 ≥ -(2 * (n : ℝ)) / v - (2 / v ^ 2) * (lam i₀)⁻¹ * (u₁ i₀) ^ 2 +
      A * lam i₀ - A * M₁ * K₁ - K₂ / lam i₀) :
    v ^ 2 * lam i₀ ≤
      M₀ ^ 2 + 1 + 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + K₂ * M₀ ^ 2) +
        M₁ * K₁ * M₀ ^ 2 := by
  have hA_pos : 0 < A := by rw [hA_def]; positivity
  have hM₀ : 0 ≤ M₀ := hv_pos.le.trans hv_le
  have hlam₀ : 0 < lam i₀ := hlam_pos i₀
  by_cases hle1 : lam i₀ ≤ 1
  · have : 0 ≤ 1 + 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + K₂ * M₀ ^ 2) +
        M₁ * K₁ * M₀ ^ 2 := by positivity
    nlinarith
  · push Not at hle1
    have hinv_le : (lam i₀)⁻¹ ≤ 1 := (inv_le_one₀ hlam₀).mpr hle1.le
    have hterm_u : (2 / v ^ 2) * (lam i₀)⁻¹ * (u₁ i₀) ^ 2 ≤ 2 * M₁ ^ 2 / v ^ 2 := by
      have h1 : (lam i₀)⁻¹ * (u₁ i₀) ^ 2 ≤ M₁ ^ 2 := by
        simpa using mul_le_mul hinv_le (hu₁_sq i₀) (sq_nonneg _) zero_le_one
      simpa [div_mul_eq_mul_div, mul_assoc] using
        mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two (sq_nonneg v))
    have hterm_g2 : K₂ / lam i₀ ≤ K₂ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le hK₂
    rw [neg_div] at hineq
    have hA_bound : A * lam i₀ ≤ 2 * (n : ℝ) / v + 2 * M₁ ^ 2 / v ^ 2 + A * M₁ * K₁ + K₂ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hA_bound (sq_pos_of_pos hv_pos).le
    rw [show v ^ 2 * (2 * (n : ℝ) / v + 2 * M₁ ^ 2 / v ^ 2 + A * M₁ * K₁ + K₂) =
        2 * (n : ℝ) * v + 2 * M₁ ^ 2 + A * M₁ * K₁ * v ^ 2 + K₂ * v ^ 2 by
      field_simp [hv_pos.ne']] at hmul
    have hv2_le : v ^ 2 ≤ M₀ ^ 2 := by nlinarith
    have hA_v2 : A * (v ^ 2 * lam i₀) ≤
        2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + A * M₁ * K₁ * M₀ ^ 2 + K₂ * M₀ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hv2_le (by positivity : 0 ≤ A * M₁ * K₁)
      have h3 := mul_le_mul_of_nonneg_left hv2_le hK₂
      nlinarith
    have hdiv := mul_le_mul_of_nonneg_left hA_v2 (inv_pos.mpr hA_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul] at hdiv
    have hA_inv : A⁻¹ = 2 * (M₁ ^ 2 + 1) := by rw [hA_def]; simp
    have hrhs : A⁻¹ * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + A * M₁ * K₁ * M₀ ^ 2 + K₂ * M₀ ^ 2) =
        2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + K₂ * M₀ ^ 2) +
          M₁ * K₁ * M₀ ^ 2 := by
      have hc : A⁻¹ * (A * (M₁ * K₁ * M₀ ^ 2)) = M₁ * K₁ * M₀ ^ 2 :=
        inv_mul_cancel_left₀ hA_pos.ne' _
      calc A⁻¹ * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + A * M₁ * K₁ * M₀ ^ 2 + K₂ * M₀ ^ 2)
          = A⁻¹ * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + K₂ * M₀ ^ 2) +
              A⁻¹ * (A * (M₁ * K₁ * M₀ ^ 2)) := by ring
        _ = _ := by rw [hc, hA_inv]
    rw [hrhs] at hdiv; nlinarith [sq_nonneg M₀]

/-- First and second directional derivatives of the logarithmic Pogorelov test function for
`C⁴` functions `u` at a point `x₀` where the Hessian is diagonal. -/
private lemma pogorelov_W_derivs_c4 {u : E → ℝ} {c₀ A : ℝ} {x₀ : E}
    (hu_cd : ContDiffAt ℝ 4 u x₀) (hv_pos : 0 < -u x₀ - c₀)
    (b : OrthonormalBasis (Fin n) ℝ E) (i₀ : Fin n) {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hdiag : hessMat b u x₀ = Matrix.diagonal lam) :
    let v : E → ℝ := fun x ↦ -u x - c₀
    let h11 : E → ℝ := fun x ↦ dirDeriv (b i₀) (dirDeriv (b i₀) u) x
    let Wfun : E → ℝ := fun x ↦
      2 * Real.log (v x) + (A / 2) * (∑ k : Fin n, (dirDeriv (b k) u x) ^ 2) + Real.log (h11 x)
    ContDiffAt ℝ 2 Wfun x₀ ∧
    (∀ i : Fin n, dirDeriv (b i) Wfun x₀ =
      -2 * dirDeriv (b i) u x₀ / v x₀ + A * dirDeriv (b i) u x₀ * lam i +
        dirDeriv (b i) h11 x₀ / lam i₀) ∧
    (∀ i : Fin n, dirDeriv (b i) (dirDeriv (b i) Wfun) x₀ =
      -2 * lam i / v x₀ - 2 * (dirDeriv (b i) u x₀) ^ 2 / (v x₀) ^ 2 + A * (lam i) ^ 2 +
        A * (∑ k : Fin n, dirDeriv (b k) u x₀ *
          dirDeriv (b i) (dirDeriv (b i) (dirDeriv (b k) u)) x₀) +
        dirDeriv (b i) (dirDeriv (b i) h11) x₀ / lam i₀ -
        (dirDeriv (b i) h11 x₀) ^ 2 / (lam i₀) ^ 2) := by
  intro v h11 Wfun
  have hh11_val : h11 x₀ = lam i₀ := by
    simpa [h11, TauCeti.hessMat_apply] using congrFun (congrFun hdiag i₀) i₀
  have hh11_pos : 0 < h11 x₀ := hh11_val ▸ hlam_pos i₀
  have hcd_v2 : ContDiffAt ℝ 2 v x₀ := (hu_cd.of_le (by norm_num)).neg.sub contDiffAt_const
  have hcd_du : ∀ k, ContDiffAt ℝ 3 (dirDeriv (b k) u) x₀ := fun _ ↦
    TauCeti.contDiffAt_dirDeriv (r := 3) (hu_cd.of_le (by norm_num))
  have hcd_d2u : ∀ i k, ContDiffAt ℝ 2 (dirDeriv (b i) (dirDeriv (b k) u)) x₀ := fun _ k ↦
    TauCeti.contDiffAt_dirDeriv (r := 2) ((hcd_du k).of_le (by norm_num))
  have hcd_h11 : ContDiffAt ℝ 2 h11 x₀ := hcd_d2u i₀ i₀
  have hcd_W : ContDiffAt ℝ 2 Wfun x₀ :=
    ((contDiffAt_const.mul (hcd_v2.log hv_pos.ne')).add (contDiffAt_const.mul
      (ContDiffAt.sum fun k _ ↦ ((hcd_du k).of_le (by norm_num)).pow 2))).add
        (hcd_h11.log hh11_pos.ne')
  have hu2_diag : ∀ i j, dirDeriv (b i) (dirDeriv (b j) u) x₀ = if i = j then lam i else 0 :=
    fun i j ↦ by simpa [TauCeti.hessMat_apply,
      Matrix.diagonal_apply] using congrFun (congrFun hdiag i) j
  have hdv : ∀ i, dirDeriv (b i) v x₀ = -dirDeriv (b i) u x₀ := fun i ↦ by
    simpa [v, TauCeti.dirDeriv_const, TauCeti.dirDeriv_neg] using TauCeti.dirDeriv_sub (v := b i)
      (hu_cd.neg.differentiableAt (by norm_num)) (differentiableAt_const c₀)
  have hd2v : ∀ i, dirDeriv (b i) (dirDeriv (b i) v) x₀ = -lam i := fun i ↦ by
    have hev : dirDeriv (b i) v =ᶠ[𝓝 x₀] fun y ↦ -dirDeriv (b i) u y :=
      (hu_cd.eventually (by simp)).mono fun y hy ↦ by
        simpa [v, TauCeti.dirDeriv_const, TauCeti.dirDeriv_neg] using TauCeti.dirDeriv_sub (v :=
          b i)
          (hy.neg.differentiableAt (by norm_num)) (differentiableAt_const c₀)
    rw [TauCeti.dirDeriv_congr_of_eventuallyEq hev, TauCeti.dirDeriv_neg, hu2_diag i i]; simp
  have hd1_pt : ∀ (i : Fin n) (y : E), ContDiffAt ℝ 3 u y → 0 < v y → 0 < h11 y →
      dirDeriv (b i) Wfun y = 2 * (dirDeriv (b i) v y * (v y)⁻¹) +
        A * (∑ k : Fin n, dirDeriv (b k) u y * dirDeriv (b i) (dirDeriv (b k) u) y) +
        dirDeriv (b i) h11 y * (h11 y)⁻¹ := fun i y huy hvy hhy ↦ by
    have hvy1 : ContDiffAt ℝ 1 v y := (huy.of_le (by norm_num)).neg.sub contDiffAt_const
    have hhy1 : ContDiffAt ℝ 1 h11 y := TauCeti.contDiffAt_dirDeriv (r := 1)
      (TauCeti.contDiffAt_dirDeriv (r := 2) (huy.of_le (by norm_num)))
    have huk : ∀ k, DifferentiableAt ℝ (dirDeriv (b k) u) y := fun _ ↦
      (TauCeti.contDiffAt_dirDeriv (r := 1) (huy.of_le (by norm_num))).differentiableAt one_ne_zero
    have h1 := ((contDiffAt_const (c := (2 : ℝ))).mul (hvy1.log hvy.ne')).differentiableAt
      one_ne_zero
    have h2 : DifferentiableAt ℝ (fun z ↦ (A / 2) * ∑ k : Fin n, (dirDeriv (b k) u z) ^ 2) y :=
      (DifferentiableAt.fun_sum fun k _ ↦ (huk k).pow 2).const_mul (A / 2)
    have h3 := (hhy1.log hhy.ne').differentiableAt one_ne_zero
    have h2_eq : dirDeriv (b i) (fun z ↦ (A / 2) * ∑ k : Fin n, (dirDeriv (b k) u z) ^ 2) y =
        A * ∑ k : Fin n, dirDeriv (b k) u y * dirDeriv (b i) (dirDeriv (b k) u) y := by
      have hsum_diff : DifferentiableAt ℝ (fun z ↦ ∑ k : Fin n, (dirDeriv (b k) u z) ^ 2) y :=
        DifferentiableAt.fun_sum fun k _ ↦ (huk k).pow 2
      rw [TauCeti.dirDeriv_const_mul (A / 2) hsum_diff,
        TauCeti.dirDeriv_sum Finset.univ (F := fun k z ↦ (dirDeriv (b k) u z) ^ 2)
          (fun k _ ↦ (huk k).pow 2)]
      simp_rw [TauCeti.dirDeriv_sq (huk _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [Wfun]
    rw [TauCeti.dirDeriv_add (h1.fun_add h2) h3, TauCeti.dirDeriv_add h1 h2,
      TauCeti.dirDeriv_const_mul 2 ((hvy1.log hvy.ne').differentiableAt one_ne_zero),
      TauCeti.dirDeriv_log (hvy1.differentiableAt one_ne_zero) hvy.ne', div_eq_mul_inv,
      h2_eq, TauCeti.dirDeriv_log (hhy1.differentiableAt one_ne_zero) hhy.ne', div_eq_mul_inv]
  refine ⟨hcd_W, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hd1_pt i x₀ (hu_cd.of_le (by norm_num)) hv_pos hh11_pos, hdv i, hh11_val]
    have hsumk : ∑ k : Fin n, dirDeriv (b k) u x₀ * dirDeriv (b i) (dirDeriv (b k) u) x₀ =
        dirDeriv (b i) u x₀ * lam i := by
      have ht : ∀ k, dirDeriv (b k) u x₀ * dirDeriv (b i) (dirDeriv (b k) u) x₀ =
          if i = k then dirDeriv (b i) u x₀ * lam i else 0 := fun k ↦ by
        rw [hu2_diag i k]
        split_ifs with hik
        · subst hik; rfl
        · ring
      simp_rw [ht]; simp
    rw [hsumk]; ring
  · have hev_W : dirDeriv (b i) Wfun =ᶠ[𝓝 x₀] fun y ↦ 2 * (dirDeriv (b i) v y * (v y)⁻¹) +
        A * (∑ k : Fin n, dirDeriv (b k) u y * dirDeriv (b i) (dirDeriv (b k) u) y) +
        dirDeriv (b i) h11 y * (h11 y)⁻¹ := by
      filter_upwards [hu_cd.eventually (by simp),
        hcd_v2.continuousAt.eventually (Ioi_mem_nhds hv_pos),
        hcd_h11.continuousAt.eventually (Ioi_mem_nhds hh11_pos)] with y huy hvy hhy
      exact hd1_pt i y (huy.of_le (by norm_num)) hvy hhy
    rw [TauCeti.dirDeriv_congr_of_eventuallyEq hev_W]
    have hvi : DifferentiableAt ℝ (fun y ↦ (v y)⁻¹) x₀ :=
      ((hcd_v2.of_le (by norm_num)).inv hv_pos.ne').differentiableAt one_ne_zero
    have hhi : DifferentiableAt ℝ (fun y ↦ (h11 y)⁻¹) x₀ :=
      ((hcd_h11.of_le (by norm_num)).inv hh11_pos.ne').differentiableAt one_ne_zero
    have hdv' : DifferentiableAt ℝ (dirDeriv (b i) v) x₀ :=
      (TauCeti.contDiffAt_dirDeriv (r := 1) (hcd_v2.of_le (by norm_num))).differentiableAt
        one_ne_zero
    have hdh' : DifferentiableAt ℝ (dirDeriv (b i) h11) x₀ :=
      (TauCeti.contDiffAt_dirDeriv (r := 1) (hcd_h11.of_le (by norm_num))).differentiableAt
        one_ne_zero
    have hd_prod : ∀ k, DifferentiableAt ℝ
        (fun y ↦ dirDeriv (b k) u y * dirDeriv (b i) (dirDeriv (b k) u) y) x₀ := fun k ↦
      ((hcd_du k).differentiableAt (by norm_num)).fun_mul
        ((hcd_d2u i k).differentiableAt (by norm_num))
    have h1 := (hdv'.fun_mul hvi).const_mul 2
    have hsum_prod : DifferentiableAt ℝ
        (fun y ↦ ∑ k : Fin n, dirDeriv (b k) u y * dirDeriv (b i) (dirDeriv (b k) u) y) x₀ :=
      DifferentiableAt.fun_sum fun k _ ↦ hd_prod k
    have h2 : DifferentiableAt ℝ
        (fun y ↦ A * ∑ k : Fin n, dirDeriv (b k) u y * dirDeriv (b i) (dirDeriv (b k) u) y) x₀ :=
      hsum_prod.const_mul A
    have h3 := hdh'.fun_mul hhi
    rw [TauCeti.dirDeriv_add (h1.fun_add h2) h3, TauCeti.dirDeriv_add h1 h2,
      TauCeti.dirDeriv_const_mul 2 (hdv'.fun_mul hvi), TauCeti.dirDeriv_mul hdv' hvi,
      TauCeti.dirDeriv_inv (hcd_v2.differentiableAt (by norm_num)) hv_pos.ne', hd2v i, hdv i,
      TauCeti.dirDeriv_const_mul A hsum_prod,
      TauCeti.dirDeriv_sum Finset.univ
        (F := fun k y ↦ dirDeriv (b k) u y * dirDeriv (b i) (dirDeriv (b k) u) y)
        (fun k _ ↦ hd_prod k),
      TauCeti.dirDeriv_mul hdh' hhi,
      TauCeti.dirDeriv_inv (hcd_h11.differentiableAt (by norm_num)) hh11_pos.ne', hh11_val]
    have hterm : ∀ k, dirDeriv (b i) (fun y ↦ dirDeriv (b k) u y *
          dirDeriv (b i) (dirDeriv (b k) u) y) x₀ = (if i = k then (lam i) ^ 2 else 0) +
        dirDeriv (b k) u x₀ * dirDeriv (b i) (dirDeriv (b i) (dirDeriv (b k) u)) x₀ := fun k ↦ by
      rw [TauCeti.dirDeriv_mul ((hcd_du k).differentiableAt (by norm_num))
        ((hcd_d2u i k).differentiableAt (by norm_num)), hu2_diag i k]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

/-- Core maximum-principle calculation at an interior maximum point `x₀ ∈ U` of the Pogorelov
test function for `det (D² u) = exp g`. -/
private lemma pogorelov_max_point_bound
    {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hU_sub : U ⊆ W)
    {u g : E → ℝ} (hu : ContDiffOn ℝ 4 u W) (hg : ContDiffOn ℝ 2 g W)
    {c₀ M₀ M₁ K₁ K₂ : ℝ} (hM₁ : 0 ≤ M₁) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hu_lt : ∀ x ∈ U, u x < -c₀)
    (hpde : ∀ x ∈ U, PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x))
    (hbd₀ : ∀ x ∈ U, -u x - c₀ ≤ M₀) (hbd₁ : ∀ x ∈ U, ‖∇ u x‖ ≤ M₁)
    (hbd_g1 : ∀ x ∈ U, ‖fderiv ℝ g x‖ ≤ K₁) (hbd_g2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K₂)
    {x₀ : E} (hx₀ : x₀ ∈ U) (b : OrthonormalBasis (Fin n) ℝ E) (i₀ : Fin n) {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hdiag : hessMat b u x₀ = Matrix.diagonal lam)
    (hmax_loc : IsLocalMax
      (fun x ↦ (-u x - c₀) ^ 2 * Real.exp (((1 / (2 * (M₁ ^ 2 + 1))) / 2) * ‖∇ u x‖ ^ 2) *
        ⟪fderiv ℝ (∇ u) x (b i₀), b i₀⟫_ℝ) x₀) :
    (-u x₀ - c₀) ^ 2 * lam i₀ ≤
      M₀ ^ 2 + 1 + 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + K₂ * M₀ ^ 2) +
        M₁ * K₁ * M₀ ^ 2 := by
  set A : ℝ := 1 / (2 * (M₁ ^ 2 + 1))
  have hA_pos : 0 < A := by positivity
  let v : E → ℝ := fun x ↦ -u x - c₀
  let h11 : E → ℝ := fun x ↦ dirDeriv (b i₀) (dirDeriv (b i₀) u) x
  let Wfun : E → ℝ := fun x ↦
    2 * Real.log (v x) + (A / 2) * (∑ k : Fin n, (dirDeriv (b k) u x) ^ 2) + Real.log (h11 x)
  have hu_cd : ContDiffAt ℝ 4 u x₀ := hu.contDiffAt (hW.mem_nhds (hU_sub hx₀))
  have hg_cd : ContDiffAt ℝ 2 g x₀ := hg.contDiffAt (hW.mem_nhds (hU_sub hx₀))
  have hv_pos : 0 < v x₀ := by simp only [v]; linarith [hu_lt x₀ hx₀]
  have hh11_val : h11 x₀ = lam i₀ := by
    simpa [h11, TauCeti.hessMat_apply] using congrFun (congrFun hdiag i₀) i₀
  have hh11_pos : 0 < h11 x₀ := hh11_val ▸ hlam_pos i₀
  obtain ⟨hcd_W, hd1W, hd2W⟩ := pogorelov_W_derivs_c4 (A := A) hu_cd hv_pos b i₀ hlam_pos hdiag
  have hW_max : IsLocalMax Wfun x₀ := by
    have hcd_v : ContDiffAt ℝ 2 v x₀ := (hu_cd.of_le (by norm_num)).neg.sub contDiffAt_const
    have hcd_h : ContDiffAt ℝ 2 h11 x₀ := TauCeti.contDiffAt_dirDeriv (r := 2)
      (TauCeti.contDiffAt_dirDeriv (r := 3) (hu_cd.of_le (by norm_num)))
    filter_upwards [hmax_loc, hu_cd.eventually (by simp),
      hcd_v.continuousAt.eventually (Ioi_mem_nhds hv_pos),
      hcd_h.continuousAt.eventually (Ioi_mem_nhds hh11_pos)] with x hmx hux hvx hhx
    have hexp : ∀ y, 0 < v y → 0 < h11 y →
        Real.exp (2 * Real.log (v y) + (A / 2) * ‖∇ u y‖ ^ 2 + Real.log (h11 y)) =
        (v y) ^ 2 * Real.exp ((A / 2) * ‖∇ u y‖ ^ 2) * h11 y := fun y hvy hhy ↦ by
      rw [Real.exp_add, Real.exp_add,
        show 2 * Real.log (v y) = Real.log ((v y) ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (sq_pos_of_pos hvy), Real.exp_log hhy]
    rw [← Real.exp_le_exp]
    simp only [Wfun, ← TauCeti.norm_sq_gradient_eq_sum_dirDeriv_sq b u]
    rw [hexp x hvx hhx, hexp x₀ hv_pos hh11_pos]
    dsimp only [v, h11]
    rw [TauCeti.dirDeriv_dirDeriv_eq_inner_hessian (hux.of_le (by norm_num)),
      TauCeti.dirDeriv_dirDeriv_eq_inner_hessian (hu_cd.of_le (by norm_num))]
    exact hmx
  have hd1W_zero : ∀ i, dirDeriv (b i) h11 x₀ / lam i₀ =
      2 * dirDeriv (b i) u x₀ / v x₀ - A * dirDeriv (b i) u x₀ * lam i := fun i ↦ by
    have h0 := TauCeti.dirDeriv_eq_zero_of_isLocalMax hW_max
      (hcd_W.differentiableAt (by norm_num)) (b i)
    have h1 := hd1W i; dsimp only [Wfun, v, h11] at h0 h1 ⊢; rw [neg_mul, neg_div] at h1; linarith
  have hpde_log : (fun y ↦ Real.log (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x₀] g := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    rw [show (fderiv ℝ (∇ u) y).det = Real.exp (g y) by
      simpa [PaperLib.PDE.mongeAmpereDet_apply] using hpde y hy, Real.log_exp]
  have hdet_pos : 0 < (fderiv ℝ (∇ u) x₀).det := by
    rw [← TauCeti.hessMat_det_eq b (hu_cd.of_le (by norm_num)), hdiag, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ hlam_pos i
  have hma1 : ∀ k, ∑ i : Fin n, (lam i)⁻¹ *
      dirDeriv (b i) (dirDeriv (b i) (dirDeriv (b k) u)) x₀ = dirDeriv (b k) g x₀ := fun k ↦ by
    have h1 := TauCeti.mongeAmpere_first_deriv b (hu_cd.of_le (by norm_num)) hdet_pos hpde_log (b k)
    have hinv : (hessMat b u x₀)⁻¹ = Matrix.diagonal (fun i ↦ (lam i)⁻¹) :=
      hdiag ▸ Matrix.inv_eq_right_inv (by
        ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hij
        · subst hij; exact mul_inv_cancel₀ (hlam_pos i).ne'
        · simp)
    rw [hinv] at h1; rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    congr 1
    have hcomm : (fun y ↦ dirDeriv (b i) (dirDeriv (b k) u) y) =ᶠ[𝓝 x₀]
        (fun y ↦ dirDeriv (b k) (dirDeriv (b i) u) y) :=
      (hu_cd.eventually (by simp)).mono fun _ hy ↦ TauCeti.dirDeriv_comm (hy.of_le (by norm_num))
    rw [TauCeti.dirDeriv_congr_of_eventuallyEq hcomm,
      TauCeti.dirDeriv_comm (TauCeti.contDiffAt_dirDeriv (r := 2) (hu_cd.of_le (by norm_num)))]
  have hma2 : ∑ i : Fin n, (lam i)⁻¹ * dirDeriv (b i) (dirDeriv (b i) h11) x₀ =
      dirDeriv (b i₀) (dirDeriv (b i₀) g) x₀ + ∑ i : Fin n, ∑ j : Fin n,
        (lam i)⁻¹ * (lam j)⁻¹ * (dirDeriv (b i₀) (dirDeriv (b i) (dirDeriv (b j) u)) x₀) ^ 2 := by
    have h2 := TauCeti.mongeAmpere_second_deriv_diag b hu_cd hlam_pos hdiag hpde_log (b i₀) (b i₀)
    have hcomm : ∀ i, dirDeriv (b i) (dirDeriv (b i) h11) x₀ =
        dirDeriv (b i₀) (dirDeriv (b i₀) (dirDeriv (b i) (dirDeriv (b i) u))) x₀ := fun i ↦ by
      have hs1 : dirDeriv (b i) h11 =ᶠ[𝓝 x₀]
          fun y ↦ dirDeriv (b i₀) (dirDeriv (b i) (dirDeriv (b i₀) u)) y :=
        (hu_cd.eventually (by simp)).mono fun _ hy ↦
          TauCeti.dirDeriv_comm (TauCeti.contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num)))
      have hs2 : (fun y ↦ dirDeriv (b i) (dirDeriv (b i₀) u) y) =ᶠ[𝓝 x₀]
          (fun y ↦ dirDeriv (b i₀) (dirDeriv (b i) u) y) :=
        (hu_cd.eventually (by simp)).mono fun _ hy ↦ TauCeti.dirDeriv_comm (hy.of_le (by norm_num))
      rw [TauCeti.dirDeriv_congr_of_eventuallyEq (hs1.trans (hs2.eventually_nhds.mono fun _ hy ↦
          TauCeti.dirDeriv_congr_of_eventuallyEq hy)),
        TauCeti.dirDeriv_comm (TauCeti.contDiffAt_dirDeriv (r := 2)
          (TauCeti.contDiffAt_dirDeriv (r := 3) (hu_cd.of_le (by norm_num))))]
      exact TauCeti.dirDeriv_congr_of_eventuallyEq ((hu_cd.eventually (by simp)).mono fun _ hy ↦
        TauCeti.dirDeriv_comm (TauCeti.contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num))))
    simp_rw [hcomm]; rw [h2]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsumW_nonpos : ∑ i : Fin n, (lam i)⁻¹ * dirDeriv (b i) (dirDeriv (b i) Wfun) x₀ ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hlam_pos i)).le
      (TauCeti.dirDeriv_dirDeriv_nonpos_of_isLocalMax hW_max hcd_W (b i))
  have hsum_expand : ∑ i : Fin n, (lam i)⁻¹ * dirDeriv (b i) (dirDeriv (b i) Wfun) x₀ =
      -(2 * (n : ℝ)) / v x₀ -
        (2 / (v x₀) ^ 2) * (∑ i : Fin n, (lam i)⁻¹ * (dirDeriv (b i) u x₀) ^ 2) +
        A * (∑ i : Fin n, lam i) + A * (∑ k : Fin n, dirDeriv (b k) u x₀ * dirDeriv (b k) g x₀) +
        dirDeriv (b i₀) (dirDeriv (b i₀) g) x₀ / lam i₀ +
        ((lam i₀)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
          (dirDeriv (b i₀) (dirDeriv (b i) (dirDeriv (b j) u)) x₀) ^ 2 -
        ∑ i : Fin n, (lam i)⁻¹ * (dirDeriv (b i) h11 x₀ / lam i₀) ^ 2) := by
    have hsplit : ∀ i, (lam i)⁻¹ * dirDeriv (b i) (dirDeriv (b i) Wfun) x₀ = (-2 / v x₀) +
        (-(2 / (v x₀) ^ 2) * ((lam i)⁻¹ * (dirDeriv (b i) u x₀) ^ 2)) + A * lam i +
        A * (∑ k : Fin n, dirDeriv (b k) u x₀ *
          ((lam i)⁻¹ * dirDeriv (b i) (dirDeriv (b i) (dirDeriv (b k) u)) x₀)) +
        (lam i₀)⁻¹ * ((lam i)⁻¹ * dirDeriv (b i) (dirDeriv (b i) h11) x₀) +
        (-((lam i)⁻¹ * (dirDeriv (b i) h11 x₀ / lam i₀) ^ 2)) := fun i ↦ by
      rw [hd2W i]
      have hsumk : (lam i)⁻¹ * (A * ∑ k : Fin n, dirDeriv (b k) u x₀ *
            dirDeriv (b i) (dirDeriv (b i) (dirDeriv (b k) u)) x₀) = A * ∑ k : Fin n,
          dirDeriv (b k) u x₀ * ((lam i)⁻¹ * dirDeriv (b i) (dirDeriv (b i) (dirDeriv (b k) u)) x₀)
            := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrest : (lam i)⁻¹ * (-2 * lam i / v x₀ - 2 * (dirDeriv (b i) u x₀) ^ 2 / (v x₀) ^ 2 +
            A * (lam i) ^ 2) = -2 / v x₀ +
          -(2 / (v x₀) ^ 2) * ((lam i)⁻¹ * (dirDeriv (b i) u x₀) ^ 2) + A * lam i := by
        field_simp [(hlam_pos i).ne', hv_pos.ne']; ring
      calc _ = (lam i)⁻¹ * (-2 * lam i / v x₀ - 2 * (dirDeriv (b i) u x₀) ^ 2 / (v x₀) ^ 2 +
                A * (lam i) ^ 2) + (lam i)⁻¹ * (A * ∑ k : Fin n, dirDeriv (b k) u x₀ *
                dirDeriv (b i) (dirDeriv (b i) (dirDeriv (b k) u)) x₀) +
              (lam i)⁻¹ * (dirDeriv (b i) (dirDeriv (b i) h11) x₀ / lam i₀ -
                (dirDeriv (b i) h11 x₀) ^ 2 / (lam i₀) ^ 2) := by ring
        _ = _ := by rw [hrest, hsumk]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i]
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hc1 : ∑ _i : Fin n, -2 / v x₀ = -(2 * (n : ℝ)) / v x₀ := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hc2 : ∑ i : Fin n, ∑ k : Fin n, dirDeriv (b k) u x₀ * ((lam i)⁻¹ *
        dirDeriv (b i) (dirDeriv (b i) (dirDeriv (b k) u)) x₀) =
        ∑ k : Fin n, dirDeriv (b k) u x₀ * dirDeriv (b k) g x₀ := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, hma1 k]
    rw [hc1, hc2, hma2]; ring
  have hcancel : ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (dirDeriv (b i) h11 x₀ / lam i₀) ^ 2 ≤
      (lam i₀)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
        (dirDeriv (b i₀) (dirDeriv (b i) (dirDeriv (b j) u)) x₀) ^ 2 -
      ∑ i : Fin n, (lam i)⁻¹ * (dirDeriv (b i) h11 x₀ / lam i₀) ^ 2 := by
    have hsym3 : ∀ i, dirDeriv (b i₀) (dirDeriv (b i) (dirDeriv (b i₀) u)) x₀ =
        dirDeriv (b i) h11 x₀ ∧
        dirDeriv (b i₀) (dirDeriv (b i₀) (dirDeriv (b i) u)) x₀ = dirDeriv (b i) h11 x₀ :=
      fun i ↦ by
        have h1 := TauCeti.dirDeriv_comm (v := b i₀) (w := b i) (f := dirDeriv (b i₀) u)
          (TauCeti.contDiffAt_dirDeriv (r := 2) (hu_cd.of_le (by norm_num)))
        have hev : (fun y ↦ dirDeriv (b i₀) (dirDeriv (b i) u) y) =ᶠ[𝓝 x₀]
            (fun y ↦ dirDeriv (b i) (dirDeriv (b i₀) u) y) :=
          (hu_cd.eventually (by simp)).mono fun _ hy ↦
            TauCeti.dirDeriv_comm (hy.of_le (by norm_num))
        exact ⟨h1, (TauCeti.dirDeriv_congr_of_eventuallyEq hev).trans h1⟩
    have hcol : ∑ i ∈ Finset.univ.erase i₀, (lam i₀)⁻¹ * (lam i)⁻¹ * (dirDeriv (b i) h11 x₀) ^ 2 ≤
        ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
          (dirDeriv (b i₀) (dirDeriv (b i) (dirDeriv (b j) u)) x₀) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [← (hsym3 i).1, mul_comm (lam i₀)⁻¹]
        exact Finset.single_le_sum
          (f := fun j ↦ (lam i)⁻¹ * (lam j)⁻¹ *
            (dirDeriv (b i₀) (dirDeriv (b i) (dirDeriv (b j) u)) x₀) ^ 2)
          (fun j _ ↦ by have := hlam_pos i; have := hlam_pos j; positivity) (Finset.mem_univ i₀)
    have hdbl : (lam i₀)⁻¹ * (lam i₀)⁻¹ * (dirDeriv (b i₀) h11 x₀) ^ 2 +
        2 * ∑ i ∈ Finset.univ.erase i₀, (lam i₀)⁻¹ * (lam i)⁻¹ * (dirDeriv (b i) h11 x₀) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
          (dirDeriv (b i₀) (dirDeriv (b i) (dirDeriv (b j) u)) x₀) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), (hsym3 i₀).2]
      have hr : ∑ j ∈ Finset.univ.erase i₀, (lam i₀)⁻¹ * (lam j)⁻¹ *
          (dirDeriv (b i₀) (dirDeriv (b i₀) (dirDeriv (b j) u)) x₀) ^ 2 =
          ∑ j ∈ Finset.univ.erase i₀, (lam i₀)⁻¹ * (lam j)⁻¹ * (dirDeriv (b j) h11 x₀) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [(hsym3 j).2]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdbl (inv_pos.mpr (hlam_pos i₀)).le
    have hmul_eq : (lam i₀)⁻¹ * ((lam i₀)⁻¹ * (lam i₀)⁻¹ * (dirDeriv (b i₀) h11 x₀) ^ 2 +
        2 * ∑ i ∈ Finset.univ.erase i₀, (lam i₀)⁻¹ * (lam i)⁻¹ * (dirDeriv (b i) h11 x₀) ^ 2) =
        (lam i₀)⁻¹ * (dirDeriv (b i₀) h11 x₀ / lam i₀) ^ 2 +
        2 * ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (dirDeriv (b i) h11 x₀ / lam i₀) ^ 2 := by
      rw [mul_add]; congr 1; · ring
      rw [← mul_assoc, mul_comm (lam i₀)⁻¹ 2, mul_assoc, Finset.mul_sum]
      exact congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hsub_split : ∑ i : Fin n, (lam i)⁻¹ * (dirDeriv (b i) h11 x₀ / lam i₀) ^ 2 =
        (lam i₀)⁻¹ * (dirDeriv (b i₀) h11 x₀ / lam i₀) ^ 2 +
        ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (dirDeriv (b i) h11 x₀ / lam i₀) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    rw [hmul_eq] at hmul; rw [hsub_split]; linarith
  have hu1_sq : ∀ i, (dirDeriv (b i) u x₀) ^ 2 ≤ M₁ ^ 2 := fun i ↦ by
    have h1 : (dirDeriv (b i) u x₀) ^ 2 ≤ ‖∇ u x₀‖ ^ 2 := by
      rw [TauCeti.norm_sq_gradient_eq_sum_dirDeriv_sq b u x₀]
      exact Finset.single_le_sum (f := fun k ↦ (dirDeriv (b k) u x₀) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [hbd₁ x₀ hx₀, norm_nonneg (∇ u x₀)]
  have hoff_diag : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
      ((lam i)⁻¹ * (dirDeriv (b i) h11 x₀ / lam i₀) ^ 2 -
        (2 / (v x₀) ^ 2) * ((lam i)⁻¹ * (dirDeriv (b i) u x₀) ^ 2) + A * lam i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [hd1W_zero i]
    have hli : 0 < lam i := hlam_pos i
    have hsq2 : 2 * (dirDeriv (b i) u x₀ / v x₀) ^ 2 - (A * dirDeriv (b i) u x₀ * lam i) ^ 2 ≤
        (2 * dirDeriv (b i) u x₀ / v x₀ - A * dirDeriv (b i) u x₀ * lam i) ^ 2 := by
      have := sq_nonneg (dirDeriv (b i) u x₀ / v x₀ - A * dirDeriv (b i) u x₀ * lam i)
      rw [show 2 * dirDeriv (b i) u x₀ / v x₀ = 2 * (dirDeriv (b i) u x₀ / v x₀) by ring]; nlinarith
    have h1 := mul_le_mul_of_nonneg_left hsq2 (inv_pos.mpr hli).le
    rw [show (lam i)⁻¹ * (2 * (dirDeriv (b i) u x₀ / v x₀) ^ 2 -
          (A * dirDeriv (b i) u x₀ * lam i) ^ 2) =
        (2 / (v x₀) ^ 2) * ((lam i)⁻¹ * (dirDeriv (b i) u x₀) ^ 2) -
          A ^ 2 * (dirDeriv (b i) u x₀) ^ 2 * lam i by field_simp [hli.ne']] at h1
    have hAu : A * (dirDeriv (b i) u x₀) ^ 2 ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hu1_sq i) hA_pos.le).trans (by
        have : A * (M₁ ^ 2 + 1) = 1 / 2 := by simp only [A]; field_simp
        nlinarith)
    have hrem : 0 ≤ A * lam i * (1 - A * (dirDeriv (b i) u x₀) ^ 2) :=
      mul_nonneg (mul_nonneg hA_pos.le hli.le) (by linarith)
    nlinarith
  have hgrad_ug : -A * M₁ * K₁ ≤
      A * ∑ k : Fin n, dirDeriv (b k) u x₀ * dirDeriv (b k) g x₀ := by
    rw [← TauCeti.inner_gradient_eq_sum_dirDeriv b u g x₀]
    have h1 := abs_real_inner_le_norm (∇ u x₀) (∇ g x₀)
    rw [TauCeti.norm_gradient_eq_norm_fderiv g x₀] at h1
    have h2 := mul_le_mul (hbd₁ x₀ hx₀) (hbd_g1 x₀ hx₀) (norm_nonneg _) hM₁
    have h3 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h1.trans h2)).1] :
      -M₁ * K₁ ≤ ⟪∇ u x₀, ∇ g x₀⟫_ℝ) hA_pos.le
    linarith
  have hg2_div : -(K₂ / lam i₀) ≤ dirDeriv (b i₀) (dirDeriv (b i₀) g) x₀ / lam i₀ := by
    have habs := TauCeti.abs_dirDeriv_dirDeriv_le (v := b i₀) (w := b i₀) hg_cd
    rw [b.orthonormal.1 i₀, mul_one, mul_one] at habs
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp (habs.trans (hbd_g2 x₀ hx₀))).1 (hlam_pos i₀).le
  have hcomb : 0 ≥ -(2 * (n : ℝ)) / v x₀ - (2 / (v x₀) ^ 2) * (lam i₀)⁻¹ *
      (dirDeriv (b i₀) u x₀) ^ 2 + A * lam i₀ - A * M₁ * K₁ - K₂ / lam i₀ := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hoff_diag
    rw [hsum_expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ lam (Finset.mem_univ i₀), mul_add, mul_add,
      show 2 / (v x₀) ^ 2 * ((lam i₀)⁻¹ * (dirDeriv (b i₀) u x₀) ^ 2) =
        2 / (v x₀) ^ 2 * (lam i₀)⁻¹ * (dirDeriv (b i₀) u x₀) ^ 2 by ring] at hsumW_nonpos
    linarith
  exact pogorelov_algebra_at_max hv_pos (hbd₀ x₀ hx₀) hM₁ hK₁ hK₂ hlam_pos rfl hu1_sq hcomb

/-- Symmetry of the Hessian operator `fderiv ℝ (∇ u) x` at a `C²` point. -/
private lemma isSymmetric_fderiv_gradient_at {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    (fderiv ℝ (∇ u) x).toLinearMap.IsSymmetric :=
  TauCeti.isSymmetric_of_hasFDerivAt_gradient
    ((hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))
    (((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
      (hu.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero).hasFDerivAt

/-- Operator-norm bounds on `fderiv ℝ (∇ u) x` and `iteratedFDeriv ℝ 2 u x` from a positive
quadratic-form bound. -/
private lemma norm_hessian_bounds_of_inner_le {u : E → ℝ} {x : E} {C : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hC : 0 ≤ C)
    (hnn : ∀ w : E, 0 ≤ ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ)
    (hle : ∀ w : E, ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ≤ C * ‖w‖ ^ 2) :
    ‖fderiv ℝ (∇ u) x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C := by
  have hfg : ‖fderiv ℝ (∇ u) x‖ ≤ C :=
    TauCeti.norm_le_of_isSymmetric_of_inner_le (isSymmetric_fderiv_gradient_at hu) hC fun w ↦ by
      rw [abs_of_nonneg (hnn w)]; exact hle w
  refine ⟨hfg, ContinuousMultilinearMap.opNorm_le_bound hC fun m ↦ ?_⟩
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm, ← TauCeti.dirDeriv_dirDeriv_eq_iteratedFDeriv_two hu,
    TauCeti.dirDeriv_dirDeriv_eq_inner_hessian hu, Real.norm_eq_abs, Fin.prod_univ_two]
  calc |⟪fderiv ℝ (∇ u) x (m 0), m 1⟫_ℝ|
      ≤ ‖fderiv ℝ (∇ u) x (m 0)‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖fderiv ℝ (∇ u) x‖ * ‖m 0‖) * ‖m 1‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (C * ‖m 0‖) * ‖m 1‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfg (norm_nonneg _)) (norm_nonneg _)
    _ = C * (‖![m 0, m 1] 0‖ * ‖![m 0, m 1] 1‖) := by simp [mul_assoc]

/-- First and second derivative norm bounds for `Real.log ∘ f` when `0 < c_f ≤ f`. -/
private lemma log_comp_deriv_bounds {f : E → ℝ} {x : E} {c_f K₁ K₂ : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hc : 0 < c_f) (hcf : c_f ≤ f x)
    (h1 : ‖fderiv ℝ f x‖ ≤ K₁) (h2 : ‖iteratedFDeriv ℝ 2 f x‖ ≤ K₂) :
    ‖fderiv ℝ (Real.log ∘ f) x‖ ≤ K₁ / c_f ∧
      ‖iteratedFDeriv ℝ 2 (Real.log ∘ f) x‖ ≤ K₂ / c_f + (K₁ / c_f) ^ 2 := by
  have hf_pos : 0 < f x := hc.trans_le hcf
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans h1
  have hK₂ : 0 ≤ K₂ := (norm_nonneg _).trans h2
  have hfd1 : fderiv ℝ (Real.log ∘ f) x = (f x)⁻¹ • fderiv ℝ f x :=
    ((Real.hasDerivAt_log hf_pos.ne').comp_hasFDerivAt x
      (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hbd1 : ‖fderiv ℝ (Real.log ∘ f) x‖ ≤ K₁ / c_f := by
    rw [hfd1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf_pos), div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hc hcf) h1 (norm_nonneg _) (inv_pos.mpr hc).le
  refine ⟨hbd1, ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_⟩
  have hg_cd : ContDiffAt ℝ 2 (Real.log ∘ f) x := hf.log hf_pos.ne'
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm, ← TauCeti.dirDeriv_dirDeriv_eq_iteratedFDeriv_two hg_cd, Real.norm_eq_abs,
    Fin.prod_univ_two]
  have hev : dirDeriv (m 1) (Real.log ∘ f) =ᶠ[𝓝 x] fun y ↦ dirDeriv (m 1) f y * (f y)⁻¹ := by
    filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually (Ioi_mem_nhds hf_pos)]
      with y hy hpy
    rw [show (Real.log ∘ f) = fun z ↦ Real.log (f z) from rfl,
      TauCeti.dirDeriv_log (hy.differentiableAt (by norm_num)) hpy.ne', div_eq_mul_inv]
  rw [TauCeti.dirDeriv_congr_of_eventuallyEq hev,
    TauCeti.dirDeriv_mul (f := dirDeriv (m 1) f) (g := fun y ↦ (f y)⁻¹)
      ((TauCeti.contDiffAt_dirDeriv (r := 1)
        (hf.of_le (by norm_num))).differentiableAt one_ne_zero)
      (((hf.of_le (by norm_num)).inv hf_pos.ne').differentiableAt one_ne_zero),
    TauCeti.dirDeriv_inv (hf.differentiableAt (by norm_num)) hf_pos.ne']
  have habs2 := (TauCeti.abs_dirDeriv_dirDeriv_le (v := m 0) (w := m 1) hf).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _))
  have habs0 := TauCeti.abs_dirDeriv_le.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg (m 0)))
  have habs1 := TauCeti.abs_dirDeriv_le.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg (m 1)))
  have hinv_le : (f x)⁻¹ ≤ c_f⁻¹ := inv_anti₀ hc hcf
  have ht1 : |dirDeriv (m 0) (dirDeriv (m 1) f) x * (f x)⁻¹| ≤ K₂ / c_f * (‖m 0‖ * ‖m 1‖) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hf_pos), div_eq_mul_inv]
    calc _ ≤ (K₂ * ‖m 0‖ * ‖m 1‖) * c_f⁻¹ :=
          mul_le_mul habs2 hinv_le (inv_pos.mpr hf_pos).le (by positivity)
      _ = _ := by ring
  have ht2 : |dirDeriv (m 1) f x * (-dirDeriv (m 0) f x / (f x) ^ 2)| ≤
      (K₁ / c_f) ^ 2 * (‖m 0‖ * ‖m 1‖) := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hf_pos), div_eq_mul_inv, ← inv_pow]
    have hinv2 : (f x)⁻¹ ^ 2 ≤ c_f⁻¹ ^ 2 := by nlinarith [inv_pos.mpr hf_pos, inv_pos.mpr hc]
    calc _ ≤ (K₁ * ‖m 1‖) * ((K₁ * ‖m 0‖) * c_f⁻¹ ^ 2) :=
          mul_le_mul habs1 (mul_le_mul habs0 hinv2 (sq_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  calc _ ≤ |dirDeriv (m 0) (dirDeriv (m 1) f) x * (f x)⁻¹| +
          |dirDeriv (m 1) f x * (-dirDeriv (m 0) f x / (f x) ^ 2)| := abs_add_le _ _
    _ ≤ K₂ / c_f * (‖m 0‖ * ‖m 1‖) + (K₁ / c_f) ^ 2 * (‖m 0‖ * ‖m 1‖) := add_le_add ht1 ht2
    _ = (K₂ / c_f + (K₁ / c_f) ^ 2) * (‖![m 0, m 1] 0‖ * ‖![m 0, m 1] 1‖) := by simp; ring

/-- First-order supporting hyperplane inequality for a differentiable convex function. -/
private lemma convexOn_subgradient_le {Ω : Set E} {u : E → ℝ}
    (hu : ConvexOn ℝ Ω u) {y x : E} (hy : y ∈ Ω) (hx : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ u y) : u y + ⟪∇ u y, x - y⟫_ℝ ≤ u x := by
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  have hγ : HasDerivAt γ (x - y) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
  have hγ0 : γ 0 = y := by simp [γ]
  have hd : HasDerivAt (u ∘ γ) ⟪∇ u y, x - y⟫_ℝ 0 := by
    have hfd : HasFDerivAt u (fderiv ℝ u y) (γ 0) := hγ0 ▸ hdiff.hasFDerivAt
    simpa [TauCeti.dirDeriv_eq_inner_gradient, TauCeti.dirDeriv_apply] using
      hfd.comp_hasDerivAt 0 hγ
  have htend : Tendsto (slope (u ∘ γ) 0) (𝓝[>] (0 : ℝ)) (𝓝 ⟪∇ u y, x - y⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), slope (u ∘ γ) 0 t ≤ u x - u y := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hu.2 hy hx (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
    have hγt : γ t = (1 - t) • y + t • x := by simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, sub_zero, hγ0, hγt,
      div_le_iff₀ ht.1]
    simp only [smul_eq_mul] at hconv; linarith
  linarith [le_of_tendsto htend hle]

/-- Derivative preservation under subtracting an affine function `u y + ⟪∇ u y, x - y⟫ + h`. -/
private lemma affine_shift_props {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContDiffOn ℝ 4 u Ω) (y : E) (h : ℝ) :
    let v : E → ℝ := fun x ↦ u x - u y - ⟪∇ u y, x - y⟫_ℝ - h
    ContDiffOn ℝ 4 v Ω ∧ (∀ x ∈ Ω, ∇ v x = ∇ u x - ∇ u y) ∧
    (∀ x ∈ Ω, fderiv ℝ (∇ v) x = fderiv ℝ (∇ u) x) ∧
    (∀ x ∈ Ω, iteratedFDeriv ℝ 2 v x = iteratedFDeriv ℝ 2 u x) ∧
    (∀ x ∈ Ω, PaperLib.PDE.mongeAmpereDet v x = PaperLib.PDE.mongeAmpereDet u x) := by
  intro v
  have haff : ContDiff ℝ ⊤ (fun x : E ↦ u y + ⟪∇ u y, x - y⟫_ℝ + h) :=
    (contDiff_const.add ((innerSL ℝ (∇ u y)).contDiff.comp (contDiff_id.sub contDiff_const))).add
      contDiff_const
  have hv_eq : v = fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ + h) := funext fun _ ↦ by dsimp [v]; ring
  have hfd_v : ∀ x ∈ Ω, fderiv ℝ v x = fderiv ℝ u x - innerSL ℝ (∇ u y) := fun x hx ↦ by
    have hud := ((hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hlin : HasFDerivAt (fun z : E ↦ u y + ⟪∇ u y, z - y⟫_ℝ + h) (innerSL ℝ (∇ u y)) x := by
      have h1 := ((innerSL ℝ (∇ u y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)).congr_fderiv (ContinuousLinearMap.comp_id _)
      simpa using (h1.const_add (u y)).add_const h
    rw [hv_eq]; exact (hud.sub hlin).fderiv
  have hgrad_v : ∀ x ∈ Ω, ∇ v x = ∇ u x - ∇ u y := fun x hx ↦ by
    rw [gradient, hfd_v x hx, map_sub]
    exact congrArg (∇ u x - ·) ((InnerProductSpace.toDual ℝ E).symm_apply_apply (∇ u y))
  have hfgrad_v : ∀ x ∈ Ω, fderiv ℝ (∇ v) x = fderiv ℝ (∇ u) x := fun x hx ↦ by
    have hev : ∇ v =ᶠ[𝓝 x] fun z ↦ ∇ u z - ∇ u y := eventually_of_mem (hΩ.mem_nhds hx) hgrad_v
    rw [hev.fderiv_eq, fderiv_sub_const]
  refine ⟨hv_eq ▸ hu.sub (haff.of_le le_top).contDiffOn, hgrad_v, hfgrad_v, fun x hx ↦ ?_,
    fun x hx ↦ by rw [PaperLib.PDE.mongeAmpereDet_apply, PaperLib.PDE.mongeAmpereDet_apply,
      hfgrad_v x hx]⟩
  have hev : fderiv ℝ v =ᶠ[𝓝 x] fun z ↦ fderiv ℝ u z - innerSL ℝ (∇ u y) :=
    eventually_of_mem (hΩ.mem_nhds hx) hfd_v
  ext m
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hev.fderiv_eq, fderiv_sub_const]

/-- A symmetric positive-semidefinite Hessian with positive determinant is strictly positive
definite. -/
private lemma inner_hessian_pos_of_posSemidef_and_det_pos {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x)
    (hpsd : (PaperLib.PDE.mongeAmpereHessian u x).PosSemidef)
    (hdet : 0 < PaperLib.PDE.mongeAmpereDet u x) :
    ∀ w : E, w ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ := by
  have hH : (PaperLib.PDE.mongeAmpereHessian u x).PosDef := by
    rw [hpsd.posDef_iff_det_ne_zero, PaperLib.PDE.det_mongeAmpereHessian]; exact hdet.ne'
  have hgrad_fderiv : fderiv ℝ (∇ u) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ u) x) := by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
  intro w hw
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 (x := WithLp.ofLp w)
    (fun h0 ↦ hw (WithLp.ofLp_injective 2 (by simpa using h0)))
  rw [star_trivial, PaperLib.PDE.dotProduct_mongeAmpereHessian_mulVec] at hpos
  simpa [hgrad_fderiv, InnerProductSpace.toDual_symm_apply] using hpos

end PrivateHelpers

section InteriorPogorelovEstimates

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **General interior Pogorelov `C²` a priori estimate for `det (D² u) = exp g`.**
Let `1 ≤ n`, let `W, U ⊆ ℝⁿ` be open with `U` bounded and `closure U ⊆ W`, and let `u ∈ C⁴(W)`,
`g ∈ C²(W)` satisfy `u < -c₀` on `U`, `u = -c₀` on `frontier U`, `D² u > 0` on `U`, and
`det (D² u) = exp g` on `U`. Then for every `x ∈ U` and `w ∈ ℝⁿ`,
`(-u x - c₀) ^ 2 * ⟪D² u(x) w, w⟫ ≤ pogorelovInteriorConst n M₀ M₁ K₁ K₂ * ‖w‖ ^ 2`. -/
theorem pogorelov_interior_c2_bound (hn : 1 ≤ n)
    {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_cl : closure U ⊆ W)
    {u g : E → ℝ} (hu : ContDiffOn ℝ 4 u W) (hg : ContDiffOn ℝ 2 g W)
    {c₀ M₀ M₁ K₁ K₂ : ℝ}
    (hu_lt : ∀ x ∈ U, u x < -c₀) (hu_fr : ∀ x ∈ frontier U, u x = -c₀)
    (hpd : ∀ x ∈ U, ∀ w : E, w ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ)
    (hpde : ∀ x ∈ U, PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x))
    (hbd₀ : ∀ x ∈ U, -u x - c₀ ≤ M₀) (hbd₁ : ∀ x ∈ U, ‖∇ u x‖ ≤ M₁)
    (hbd_g1 : ∀ x ∈ U, ‖fderiv ℝ g x‖ ≤ K₁) (hbd_g2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K₂) :
    ∀ x ∈ U, ∀ w : E,
      (-u x - c₀) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ≤
        pogorelovInteriorConst n M₀ M₁ K₁ K₂ * ‖w‖ ^ 2 := by
  intro x hx w
  by_cases hw : w = 0
  · subst hw; simp
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hbd₁ x hx)
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hbd_g1 x hx)
  have hK₂ : 0 ≤ K₂ := (norm_nonneg _).trans (hbd_g2 x hx)
  set A : ℝ := 1 / (2 * (M₁ ^ 2 + 1))
  let Φ : E × E → ℝ := fun p ↦
    (-u p.1 - c₀) ^ 2 * Real.exp ((A / 2) * ‖∇ u p.1‖ ^ 2) * ⟪fderiv ℝ (∇ u) p.1 p.2, p.2⟫_ℝ
  have hgrad_cd : ContDiffOn ℝ 3 (∇ u) W :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hW (m := 3) (by norm_num))
  have hΦ_cont : ContinuousOn Φ (closure U ×ˢ sphere (0 : E) 1) :=
    (((((hu.continuousOn.mono hU_cl).comp continuousOn_fst mapsTo_fst_prod).neg.sub
        continuousOn_const).pow 2).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((((hgrad_cd.continuousOn.mono hU_cl).comp continuousOn_fst mapsTo_fst_prod).norm).pow
          2)))).mul
      ((((((hgrad_cd.continuousOn_fderiv_of_isOpen hW (by norm_num)).mono hU_cl).comp
        continuousOn_fst mapsTo_fst_prod).clm_apply continuousOn_snd).inner continuousOn_snd))
  let e_w : E := ‖w‖⁻¹ • w
  have he_w : e_w ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have he_w_ne : e_w ≠ 0 := fun h0 ↦ by have := mem_sphere_zero_iff_norm.mp he_w; simp [h0] at this
  obtain ⟨⟨x₀, e₀⟩, hp_mem, hmax⟩ :=
    (hU_bdd.isCompact_closure.prod (isCompact_sphere 0 1)).exists_isMaxOn
    ⟨(x, e_w), subset_closure hx, he_w⟩ hΦ_cont
  have hΦ_x_pos : 0 < Φ (x, e_w) :=
    mul_pos (mul_pos (sq_pos_of_pos (by linarith [hu_lt x hx])) (Real.exp_pos _))
      (hpd x hx e_w he_w_ne)
  have hx₀ : x₀ ∈ U := by
    by_contra hx_not
    have h0 : Φ (x₀, e₀) = 0 := by simp [Φ, hu_fr x₀ ⟨hp_mem.1, by rwa [hU.interior_eq]⟩]
    linarith [hΦ_x_pos.trans_le (hmax ⟨subset_closure hx, he_w⟩)]
  have hu_cd₀ : ContDiffAt ℝ 4 u x₀ := hu.contDiffAt (hW.mem_nhds (hU_cl (subset_closure hx₀)))
  have hHerm₀ : (TauCeti.coordMatrix (fderiv ℝ (∇ u) x₀)).IsHermitian :=
    (TauCeti.coordMatrix_isHermitian_iff _).mpr
      (isSymmetric_fderiv_gradient_at (hu_cd₀.of_le (by norm_num)))
  let b : OrthonormalBasis (Fin n) ℝ E := hHerm₀.eigenvectorBasis
  let lam : Fin n → ℝ := hHerm₀.eigenvalues
  have hHb : ∀ i, fderiv ℝ (∇ u) x₀ (b i) = lam i • b i := fun i ↦ WithLp.ofLp_injective 2 <| by
    ext j; simpa [b, lam] using (TauCeti.coordMatrix_mulVec (fderiv ℝ (∇ u) x₀) (b i) j).symm.trans
      (congrFun (hHerm₀.mulVec_eigenvectorBasis i) j)
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by
    have h1 : ⟪fderiv ℝ (∇ u) x₀ (b i), b i⟫_ℝ = lam i := by
      rw [hHb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    exact h1 ▸ hpd x₀ hx₀ (b i) (fun h0 ↦ by have := b.orthonormal.1 i; simp [h0] at this)
  have hdiag : TauCeti.hessMat b u x₀ = Matrix.diagonal lam := by
    ext i j
    rw [TauCeti.hessMat_apply,
      TauCeti.dirDeriv_dirDeriv_eq_inner_hessian (hu_cd₀.of_le (by norm_num)),
      hHb i, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal i j, Matrix.diagonal_apply]
    split_ifs <;> ring
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ lam ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hquad_le : ⟪fderiv ℝ (∇ u) x₀ e₀, e₀⟫_ℝ ≤ lam i₀ := by
    have hq : ⟪fderiv ℝ (∇ u) x₀ e₀, e₀⟫_ℝ = ∑ i : Fin n, lam i * ⟪b i, e₀⟫_ℝ ^ 2 := by
      have hrep : fderiv ℝ (∇ u) x₀ e₀ = ∑ i : Fin n, (⟪b i, e₀⟫_ℝ * lam i) • b i := by
        conv_lhs => rw [← b.sum_repr' e₀]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hHb i, smul_smul]
      rw [hrep, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_left]; ring
    have hne : ∑ i : Fin n, ⟪b i, e₀⟫_ℝ ^ 2 = 1 := by
      simpa [Real.norm_eq_abs, sq_abs, mem_sphere_zero_iff_norm.mp hp_mem.2] using
        b.sum_sq_norm_inner_right e₀
    rw [hq]
    calc _ ≤ ∑ i : Fin n, lam i₀ * ⟪b i, e₀⟫_ℝ ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hi₀_max i (Finset.mem_univ i)) (sq_nonneg _)
      _ = lam i₀ := by rw [← Finset.mul_sum, hne, mul_one]
  have hinner_i0 : ⟪fderiv ℝ (∇ u) x₀ (b i₀), b i₀⟫_ℝ = lam i₀ := by
    rw [hHb i₀, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀]; ring
  have hmax_i0 : ∀ p ∈ closure U ×ˢ sphere (0 : E) 1, Φ p ≤ Φ (x₀, b i₀) := fun p hp ↦
    (hmax hp).trans (by
      simp only [Φ, hinner_i0]
      exact mul_le_mul_of_nonneg_left hquad_le (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
  have hmax_loc : IsLocalMax (fun y ↦ Φ (y, b i₀)) x₀ := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    exact hmax_i0 (y, b i₀) ⟨subset_closure hy,
      by rw [mem_sphere_zero_iff_norm]; exact b.orthonormal.1 i₀⟩
  have hbound₀ := pogorelov_max_point_bound hW hU (subset_closure.trans hU_cl) hu hg hM₁ hK₁ hK₂
    hu_lt hpde hbd₀ hbd₁ hbd_g1 hbd_g2 hx₀ b i₀ hlam_pos hdiag hmax_loc
  have hexp_le : Real.exp ((A / 2) * ‖∇ u x₀‖ ^ 2) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr <| by
    have h1 : ‖∇ u x₀‖ ^ 2 ≤ M₁ ^ 2 := by nlinarith [hbd₁ x₀ hx₀, norm_nonneg (∇ u x₀)]
    have h2 : A * (M₁ ^ 2 + 1) = 1 / 2 := by simp only [A]; field_simp
    have hA_pos : 0 < A := by positivity
    nlinarith
  have hunit : (-u x - c₀) ^ 2 * ⟪fderiv ℝ (∇ u) x e_w, e_w⟫_ℝ ≤
      pogorelovInteriorConst n M₀ M₁ K₁ K₂ := by
    have hpd_e : 0 ≤ ⟪fderiv ℝ (∇ u) x e_w, e_w⟫_ℝ := (hpd x hx e_w he_w_ne).le
    have hexp_ge : 1 ≤ Real.exp ((A / 2) * ‖∇ u x‖ ^ 2) := Real.one_le_exp (by positivity)
    calc (-u x - c₀) ^ 2 * ⟪fderiv ℝ (∇ u) x e_w, e_w⟫_ℝ
        ≤ Φ (x, e_w) := by
          have h1 := mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg (-u x - c₀))
          rw [mul_one] at h1; exact mul_le_mul_of_nonneg_right h1 hpd_e
      _ ≤ Φ (x₀, b i₀) := hmax_i0 (x, e_w) ⟨subset_closure hx, he_w⟩
      _ = Real.exp ((A / 2) * ‖∇ u x₀‖ ^ 2) * ((-u x₀ - c₀) ^ 2 * lam i₀) := by
          simp only [Φ, hinner_i0]; ring
      _ ≤ Real.exp (1 / 4) * ((-u x₀ - c₀) ^ 2 * lam i₀) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (sq_nonneg _) (hlam_pos i₀).le)
      _ ≤ pogorelovInteriorConst n M₀ M₁ K₁ K₂ := by
          rw [pogorelovInteriorConst_def]
          exact mul_le_mul_of_nonneg_left hbound₀ (Real.exp_pos _).le
  rw [show ⟪fderiv ℝ (∇ u) x e_w, e_w⟫_ℝ = ‖w‖⁻¹ ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ by
    dsimp only [e_w]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring] at hunit
  have hfinal := mul_le_mul_of_nonneg_right hunit (sq_nonneg ‖w‖)
  rw [show (-u x - c₀) ^ 2 * (‖w‖⁻¹ ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ) * ‖w‖ ^ 2 =
      (-u x - c₀) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ by field_simp [norm_ne_zero_iff.mpr hw]] at hfinal
  exact hfinal

/-- Operator-norm bound on `fderiv ℝ (∇ u) x` from the interior Pogorelov `C²` estimate. -/
theorem pogorelov_interior_fderiv_gradient_bound (hn : 1 ≤ n)
    {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_cl : closure U ⊆ W)
    {u g : E → ℝ} (hu : ContDiffOn ℝ 4 u W) (hg : ContDiffOn ℝ 2 g W)
    {c₀ M₀ M₁ K₁ K₂ : ℝ}
    (hu_lt : ∀ x ∈ U, u x < -c₀) (hu_fr : ∀ x ∈ frontier U, u x = -c₀)
    (hpd : ∀ x ∈ U, ∀ w : E, w ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ)
    (hpde : ∀ x ∈ U, PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x))
    (hbd₀ : ∀ x ∈ U, -u x - c₀ ≤ M₀) (hbd₁ : ∀ x ∈ U, ‖∇ u x‖ ≤ M₁)
    (hbd_g1 : ∀ x ∈ U, ‖fderiv ℝ g x‖ ≤ K₁) (hbd_g2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K₂) :
    ∀ x ∈ U, (-u x - c₀) ^ 2 * ‖fderiv ℝ (∇ u) x‖ ≤ pogorelovInteriorConst n M₀ M₁ K₁ K₂ := by
  have hq := pogorelov_interior_c2_bound hn hW hU hU_bdd hU_cl hu hg hu_lt hu_fr hpd hpde
    hbd₀ hbd₁ hbd_g1 hbd_g2
  intro x hx
  have hv_pos : 0 < (-u x - c₀) ^ 2 := sq_pos_of_pos (by linarith [hu_lt x hx])
  have hC := div_nonneg (pogorelovInteriorConst_nonneg n ((by linarith [hu_lt x hx] :
      0 ≤ -u x - c₀).trans (hbd₀ x hx)) ((norm_nonneg _).trans (hbd₁ x hx))
    ((norm_nonneg _).trans (hbd_g1 x hx)) ((norm_nonneg _).trans (hbd_g2 x hx))) hv_pos.le
  have hnorm := (norm_hessian_bounds_of_inner_le
    ((hu.contDiffAt (hW.mem_nhds (hU_cl (subset_closure hx)))).of_le (by norm_num)) hC
    (fun w ↦ if hw : w = 0 then by simp [hw] else (hpd x hx w hw).le)
    (fun w ↦ by rw [div_mul_eq_mul_div, le_div_iff₀ hv_pos, mul_comm]; exact hq x hx w)).1
  rwa [le_div_iff₀ hv_pos, mul_comm] at hnorm

/-- Operator-norm bound on `iteratedFDeriv ℝ 2 u x` from the interior Pogorelov `C²` estimate. -/
theorem pogorelov_interior_iteratedFDeriv_two_bound (hn : 1 ≤ n)
    {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_cl : closure U ⊆ W)
    {u g : E → ℝ} (hu : ContDiffOn ℝ 4 u W) (hg : ContDiffOn ℝ 2 g W)
    {c₀ M₀ M₁ K₁ K₂ : ℝ}
    (hu_lt : ∀ x ∈ U, u x < -c₀) (hu_fr : ∀ x ∈ frontier U, u x = -c₀)
    (hpd : ∀ x ∈ U, ∀ w : E, w ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ)
    (hpde : ∀ x ∈ U, PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x))
    (hbd₀ : ∀ x ∈ U, -u x - c₀ ≤ M₀) (hbd₁ : ∀ x ∈ U, ‖∇ u x‖ ≤ M₁)
    (hbd_g1 : ∀ x ∈ U, ‖fderiv ℝ g x‖ ≤ K₁) (hbd_g2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K₂) :
    ∀ x ∈ U,
      (-u x - c₀) ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ ≤ pogorelovInteriorConst n M₀ M₁ K₁ K₂ := by
  have hq := pogorelov_interior_c2_bound hn hW hU hU_bdd hU_cl hu hg hu_lt hu_fr hpd hpde
    hbd₀ hbd₁ hbd_g1 hbd_g2
  intro x hx
  have hv_pos : 0 < (-u x - c₀) ^ 2 := sq_pos_of_pos (by linarith [hu_lt x hx])
  have hC := div_nonneg (pogorelovInteriorConst_nonneg n ((by linarith [hu_lt x hx] :
      0 ≤ -u x - c₀).trans (hbd₀ x hx)) ((norm_nonneg _).trans (hbd₁ x hx))
    ((norm_nonneg _).trans (hbd_g1 x hx)) ((norm_nonneg _).trans (hbd_g2 x hx))) hv_pos.le
  have hnorm := (norm_hessian_bounds_of_inner_le
    ((hu.contDiffAt (hW.mem_nhds (hU_cl (subset_closure hx)))).of_le (by norm_num)) hC
    (fun w ↦ if hw : w = 0 then by simp [hw] else (hpd x hx w hw).le)
    (fun w ↦ by rw [div_mul_eq_mul_div, le_div_iff₀ hv_pos, mul_comm]; exact hq x hx w)).2
  rwa [le_div_iff₀ hv_pos, mul_comm] at hnorm

/-- **Interior Pogorelov `C²` estimate for `det (D² u) = f > 0`.**
Obtained from `pogorelov_interior_c2_bound` by setting `g = Real.log ∘ f`. -/
theorem pogorelov_interior_c2_bound_of_det_eq (hn : 1 ≤ n)
    {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_cl : closure U ⊆ W)
    {u f : E → ℝ} (hu : ContDiffOn ℝ 4 u W) (hf : ContDiffOn ℝ 2 f W)
    {c₀ M₀ M₁ c_f K_f1 K_f2 : ℝ} (hcf_pos : 0 < c_f)
    (hu_lt : ∀ x ∈ U, u x < -c₀) (hu_fr : ∀ x ∈ frontier U, u x = -c₀)
    (hpd : ∀ x ∈ U, ∀ w : E, w ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ)
    (hpde : ∀ x ∈ U, PaperLib.PDE.mongeAmpereDet u x = f x)
    (hbd₀ : ∀ x ∈ U, -u x - c₀ ≤ M₀) (hbd₁ : ∀ x ∈ U, ‖∇ u x‖ ≤ M₁)
    (hcf : ∀ x ∈ U, c_f ≤ f x)
    (hbd_f1 : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ K_f1) (hbd_f2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 f x‖ ≤ K_f2) :
    ∀ x ∈ U, ∀ w : E,
      (-u x - c₀) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ≤
        pogorelovInteriorConst n M₀ M₁ (K_f1 / c_f) (K_f2 / c_f + (K_f1 / c_f) ^ 2) *
          ‖w‖ ^ 2 := by
  let W' : Set E := W ∩ f ⁻¹' Ioi 0
  have hU_cl' : closure U ⊆ W' := fun x hx ↦ by
    refine ⟨hU_cl hx, ?_⟩
    have hcont := hf.continuousOn.continuousAt (hW.mem_nhds (hU_cl hx))
    have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact hcf_pos.trans_le (ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hcf))
  have hbounds : ∀ x ∈ U, ‖fderiv ℝ (Real.log ∘ f) x‖ ≤ K_f1 / c_f ∧
      ‖iteratedFDeriv ℝ 2 (Real.log ∘ f) x‖ ≤ K_f2 / c_f + (K_f1 / c_f) ^ 2 := fun x hx ↦
    log_comp_deriv_bounds (hf.contDiffAt (hW.mem_nhds (hU_cl (subset_closure hx))))
      hcf_pos (hcf x hx) (hbd_f1 x hx) (hbd_f2 x hx)
  have hg_cd : ContDiffOn ℝ 2 (Real.log ∘ f) W' := fun x hx ↦
    ((hf.contDiffAt (hW.mem_nhds hx.1)).log (Set.mem_preimage.mp hx.2).ne').contDiffWithinAt
  exact pogorelov_interior_c2_bound hn (hf.continuousOn.isOpen_inter_preimage hW isOpen_Ioi)
    hU hU_bdd hU_cl' (hu.mono inter_subset_left) hg_cd hu_lt hu_fr hpd
    (fun x hx ↦ by rw [hpde x hx]; exact (Real.exp_log (hcf_pos.trans_le (hcf x hx))).symm)
    hbd₀ hbd₁ (fun x hx ↦ (hbounds x hx).1) (fun x hx ↦ (hbounds x hx).2)

/-- **Boundary-continuous interior Pogorelov `C²` estimate (`u = 0` on `frontier Ω`).**
When `u ∈ C⁴(Ω) ∩ C⁰(closure Ω)` satisfies `u < 0` on `Ω` and `u = 0` on `frontier Ω`, applying
`pogorelov_interior_c2_bound` to the sublevel sets `U_ε = {x ∈ Ω | u x < -ε}` and letting `ε → 0⁺`
yields the interior bound on all of `Ω` without requiring `C⁴` regularity up to `frontier Ω`. -/
theorem pogorelov_interior_c2_bound_of_eq_zero_frontier (hn : 1 ≤ n)
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u g : E → ℝ} (hu_cd : ContDiffOn ℝ 4 u Ω) (hu_cont : ContinuousOn u (closure Ω))
    (hg_cd : ContDiffOn ℝ 2 g Ω) {M₀ M₁ K₁ K₂ : ℝ}
    (hu_neg : ∀ x ∈ Ω, u x < 0) (hu_fr : ∀ x ∈ frontier Ω, u x = 0)
    (hpd : ∀ x ∈ Ω, ∀ w : E, w ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ)
    (hpde : ∀ x ∈ Ω, PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x))
    (hbd₀ : ∀ x ∈ Ω, -u x ≤ M₀) (hbd₁ : ∀ x ∈ Ω, ‖∇ u x‖ ≤ M₁)
    (hbd_g1 : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ K₁) (hbd_g2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K₂) :
    ∀ x ∈ Ω, ∀ w : E,
      (-u x) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ≤
        pogorelovInteriorConst n M₀ M₁ K₁ K₂ * ‖w‖ ^ 2 := by
  intro x hx w
  have hcont : Continuous (fun ε : ℝ ↦ (-u x - ε) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ) :=
    ((continuous_const.sub continuous_id).pow 2).mul continuous_const
  have htend : Tendsto (fun ε : ℝ ↦ (-u x - ε) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((-u x) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr (hu_neg x hx))] with ε hε
  let Uε : Set E := {y ∈ Ω | u y < -ε}
  have hUε : IsOpen Uε := hu_cd.continuousOn.isOpen_inter_preimage hΩ isOpen_Iio
  have hcl_le : ∀ z ∈ closure Uε, u z ≤ -ε := fun z hz ↦ by
    have hsub : Uε ⊆ closure Ω ∩ u ⁻¹' Iic (-ε) := fun y hy ↦ ⟨subset_closure hy.1, hy.2.le⟩
    have hclosed : IsClosed (closure Ω ∩ u ⁻¹' Iic (-ε)) := by
      simpa [Set.inter_comm] using
        hu_cont.preimage_isClosed_of_isClosed isClosed_closure (isClosed_Iic (a := -ε))
    exact (hclosed.closure_eq ▸ closure_mono hsub hz).2
  have hUε_cl : closure Uε ⊆ Ω := fun z hz ↦ by
    by_contra hzΩ
    have hfr : z ∈ frontier Ω :=
      ⟨closure_mono (fun _ (hy : _ ∈ Uε) ↦ hy.1) hz, by rwa [hΩ.interior_eq]⟩
    linarith [hu_fr z hfr, hcl_le z hz, hε.1]
  have hu_frε : ∀ z ∈ frontier Uε, u z = -ε := fun z hz ↦ by
    have hnot : z ∉ Uε := by simpa [hUε.interior_eq] using hz.2
    have hge : -ε ≤ u z := by by_contra hlt; push Not at hlt; exact hnot ⟨hUε_cl hz.1, hlt⟩
    linarith [hcl_le z hz.1]
  exact pogorelov_interior_c2_bound hn hΩ hUε (hΩ_bdd.subset fun _ hy ↦ hy.1) hUε_cl hu_cd hg_cd
    (fun _ hy ↦ hy.2) hu_frε (fun y hy ↦ hpd y hy.1) (fun y hy ↦ hpde y hy.1)
    (fun y hy ↦ by linarith [hbd₀ y hy.1, hε.1]) (fun y hy ↦ hbd₁ y hy.1)
    (fun y hy ↦ hbd_g1 y hy.1) (fun y hy ↦ hbd_g2 y hy.1) x ⟨hx, by linarith [hε.2]⟩ w

end InteriorPogorelovEstimates

section SectionUniformEllipticity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Interior Pogorelov `C²` estimate on strictly interior convex sections.**
For a convex `u ∈ C⁴(Ω)` solving `det (D² u) = exp g` on a bounded strictly interior section
`S = convexSection Ω u y (innerₗ E (∇ u y)) h` (`closure S ⊆ Ω`), every sub-section
`S_θ = convexSection Ω u y (innerₗ E (∇ u y)) (θ * h)` with `θ < 1` obeys the explicit uniform
Hessian bound `‖D² u(x)‖ ≤ pogorelovInteriorConst n h M₁ K₁ K₂ / ((1 - θ) * h) ^ 2`. -/
theorem pogorelov_convexSection_c2_bound (hn : 1 ≤ n)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 4 u Ω)
    (hg_cd : ContDiffOn ℝ 2 g Ω) {y : E} (hy : y ∈ Ω) {h θ M₁ K₁ K₂ : ℝ}
    (hh : 0 < h) (hθ : θ < 1)
    (hS_bdd : Bornology.IsBounded (TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h))
    (hS_cl : closure (TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h) ⊆ Ω)
    (hpde : ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
      PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x))
    (hbd₁ : ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h, ‖∇ u x - ∇ u y‖ ≤ M₁)
    (hbd_g1 : ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h, ‖fderiv ℝ g x‖ ≤ K₁)
    (hbd_g2 : ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
      ‖iteratedFDeriv ℝ 2 g x‖ ≤ K₂) :
    ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) (θ * h),
      ‖iteratedFDeriv ℝ 2 u x‖ ≤
        pogorelovInteriorConst n h M₁ K₁ K₂ / ((1 - θ) * h) ^ 2 := by
  let S : Set E := TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h
  let v : E → ℝ := fun x ↦ u x - u y - ⟪∇ u y, x - y⟫_ℝ - h
  have hℓ_cont : Continuous (innerₗ E (∇ u y)) := by
    have : (innerₗ E (∇ u y) : E → ℝ) = fun z ↦ ⟪∇ u y, z⟫_ℝ :=
      funext fun _ ↦ innerₗ_apply_apply _ _
    rw [this]; exact (innerSL ℝ (∇ u y)).continuous
  obtain ⟨hv_cd, hgrad_v, hfgrad_v, hif2_v, hdet_v⟩ := affine_shift_props hΩ hu_cd y h
  have hv_lt : ∀ x ∈ S, v x < -0 := fun x hx ↦ by
    have hmem := (TauCeti.mem_convexSection_iff.mp hx).2; rw [innerₗ_apply_apply] at hmem
    dsimp only [v]; linarith
  have hv_fr : ∀ x ∈ frontier S, v x = -0 := fun x hx ↦ by
    have hfr := TauCeti.eq_of_mem_frontier_convexSection hΩ hu_cd.continuousOn hℓ_cont hS_cl hx
    rw [innerₗ_apply_apply] at hfr; dsimp only [v]; linarith
  have hv_bd₀ : ∀ x ∈ S, -v x - 0 ≤ h := fun x hx ↦ by
    dsimp only [v]
    linarith [convexOn_subgradient_le hu_conv hy (TauCeti.convexSection_subset hx)
      ((hu_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))]
  have hv_pd : ∀ x ∈ S, ∀ w : E, w ≠ 0 → 0 < ⟪fderiv ℝ (∇ v) x w, w⟫_ℝ := fun x hx w hw ↦ by
    have hxΩ := TauCeti.convexSection_subset hx
    rw [hfgrad_v x hxΩ]
    exact inner_hessian_pos_of_posSemidef_and_det_pos
      ((hu_cd.contDiffAt (hΩ.mem_nhds hxΩ)).of_le (by norm_num))
      (PaperLib.PDE.mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv
        (hu_cd.of_le (by norm_num)) hxΩ)
      (by rw [hpde x hx]; exact Real.exp_pos _) w hw
  have hmain := pogorelov_interior_iteratedFDeriv_two_bound hn hΩ
    (TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn hℓ_cont) hS_bdd hS_cl hv_cd hg_cd
    hv_lt hv_fr hv_pd
    (fun x hx ↦ by rw [hdet_v x (TauCeti.convexSection_subset hx)]; exact hpde x hx)
    hv_bd₀ (fun x hx ↦ by rw [hgrad_v x (TauCeti.convexSection_subset hx)]; exact hbd₁ x hx)
    hbd_g1 hbd_g2
  intro x hxθ
  have hxS : x ∈ S := TauCeti.convexSection_mono_height (by nlinarith) hxθ
  have hmemθ := (TauCeti.mem_convexSection_iff.mp hxθ).2; rw [innerₗ_apply_apply] at hmemθ
  have h1θ : 0 < (1 - θ) * h := mul_pos (by linarith) hh
  have hsq_le : ((1 - θ) * h) ^ 2 ≤ (-v x - 0) ^ 2 := by
    have : (1 - θ) * h < -v x := by dsimp only [v]; linarith
    nlinarith
  have hbx := hmain x hxS; rw [hif2_v x (TauCeti.convexSection_subset hxS)] at hbx
  rw [le_div_iff₀ (sq_pos_of_pos h1θ), mul_comm]
  exact (mul_le_mul_of_nonneg_right hsq_le (norm_nonneg _)).trans hbx

/-- **Uniform ellipticity of the Hessian and cofactor matrices on strictly interior sub-sections.**
Combines `pogorelov_convexSection_c2_bound` with
`PaperLib.PDE.uniformlyEllipticOn_hessian_and_cofactor_of_bounds` to establish explicit uniform
ellipticity of both `mongeAmpereHessian u` and `mongeAmpereCofactor u` on
`S_θ = convexSection Ω u y (innerₗ E (∇ u y)) (θ * h)` for `0 < θ < 1`. -/
theorem uniformlyEllipticOn_subSection_of_pogorelov (hn : 1 ≤ n)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 4 u Ω)
    (hg_cd : ContDiffOn ℝ 2 g Ω) {y : E} (hy : y ∈ Ω) {h θ lam M₁ K₁ K₂ : ℝ}
    (hh : 0 < h) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hlam : 0 < lam)
    (hS_bdd : Bornology.IsBounded (TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h))
    (hS_cl : closure (TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h) ⊆ Ω)
    (hdet_low : ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
      lam ≤ PaperLib.PDE.mongeAmpereDet u x)
    (hpde : ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
      PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x))
    (hbd₁ : ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h, ‖∇ u x - ∇ u y‖ ≤ M₁)
    (hbd_g1 : ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h, ‖fderiv ℝ g x‖ ≤ K₁)
    (hbd_g2 : ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
      ‖iteratedFDeriv ℝ 2 g x‖ ≤ K₂) :
    let Sθ : Set E := TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) (θ * h)
    let M₂ : ℝ := pogorelovInteriorConst n h M₁ K₁ K₂ / ((1 - θ) * h) ^ 2
    TauCeti.PDE.UniformlyEllipticOn Sθ (PaperLib.PDE.mongeAmpereHessian u)
        (lam / M₂ ^ (n - 1)) M₂ ∧
      TauCeti.PDE.UniformlyEllipticOn Sθ (PaperLib.PDE.mongeAmpereCofactor u)
        (lam / M₂) (M₂ ^ (n - 1)) := by
  intro Sθ M₂
  have hc2 := pogorelov_convexSection_c2_bound hn hΩ hu_conv hu_cd hg_cd hy hh hθ1
    hS_bdd hS_cl hpde hbd₁ hbd_g1 hbd_g2
  have hyθ : y ∈ Sθ := by
    rw [TauCeti.mem_convexSection_iff]
    exact ⟨hy, by rw [sub_self, map_zero, add_zero]; linarith [mul_pos hθ0 hh]⟩
  have hyS : y ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h :=
    TauCeti.convexSection_mono_height (by nlinarith) hyθ
  have hM₂_pos : 0 < M₂ := div_pos
    (pogorelovInteriorConst_pos n hh.le ((norm_nonneg _).trans (hbd₁ y hyS))
      ((norm_nonneg _).trans (hbd_g1 y hyS)) ((norm_nonneg _).trans (hbd_g2 y hyS)))
    (sq_pos_of_pos (mul_pos (by linarith) hh))
  have hpsd : ∀ x ∈ Sθ, (PaperLib.PDE.mongeAmpereHessian u x).PosSemidef := fun x hx ↦
    PaperLib.PDE.mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv (hu_cd.of_le (by norm_num))
      (TauCeti.convexSection_subset hx)
  have hlamM : lam ≤ M₂ ^ n := by
    set A := PaperLib.PDE.mongeAmpereHessian u y
    have hA : A.IsHermitian := (hpsd y hyθ).isHermitian
    have heig_le : ∀ i : Fin n, hA.eigenvalues i ≤ M₂ := fun i ↦ by
      let v : E := hA.eigenvectorBasis i
      have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
      have hquad : hA.eigenvalues i = iteratedFDeriv ℝ 2 u y ![v, v] := by
        have h1 : ⟪v, A.toEuclideanLin v⟫_ℝ = hA.eigenvalues i := by
          rw [hA.toEuclideanLin_eigenvectorBasis]
          change ⟪v, hA.eigenvalues i • v⟫_ℝ = hA.eigenvalues i
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
        rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, dotProduct_comm, PaperLib.PDE.dotProduct_mongeAmpereHessian_mulVec,
          iteratedFDeriv_two_apply]
        rfl
      rw [hquad]
      calc iteratedFDeriv ℝ 2 u y ![v, v]
          ≤ ‖iteratedFDeriv ℝ 2 u y ![v, v]‖ := le_abs_self _
        _ ≤ ‖iteratedFDeriv ℝ 2 u y‖ * ∏ k : Fin 2, ‖(![v, v] : Fin 2 → E) k‖ :=
            (iteratedFDeriv ℝ 2 u y).le_opNorm ![v, v]
        _ = ‖iteratedFDeriv ℝ 2 u y‖ := by simp [Fin.prod_univ_two, hv]
        _ ≤ M₂ := hc2 y hyθ
    have hdet_le : A.det ≤ M₂ ^ n := by
      rw [hA.det_eq_prod_eigenvalues]
      exact (Finset.prod_le_prod₀ (fun i _ ↦ (hpsd y hyθ).eigenvalues_nonneg i)
        (fun i _ ↦ heig_le i)).trans_eq (by simp)
    exact (hdet_low y hyS).trans (by rwa [← PaperLib.PDE.det_mongeAmpereHessian])
  exact PaperLib.PDE.uniformlyEllipticOn_hessian_and_cofactor_of_bounds hn hlam hM₂_pos hlamM
    hpsd (fun x hx ↦ hdet_low x (TauCeti.convexSection_mono_height (by nlinarith) hx)) hc2

end SectionUniformEllipticity

section Witnesses

/-- **Non-degenerate witness**: the radial Monge–Ampère bowl `u(x) = (α / 2) (‖x - x₀‖² - R²)`
on `ball x₀ R ⊆ ℝⁿ` (`n ≥ 1`, `α > 0`, `R > 0`) satisfies all hypotheses and conclusions of the
interior Pogorelov `C²` estimate with `M₀ = α / 2 * R²`, `M₁ = α * R`, `K₁ = 0`, `K₂ = 0`. -/
private theorem pogorelovInterior_radialBowl_witness {n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    let u := TauCeti.mongeAmpereBowl α x₀ R
    (∀ x ∈ ball x₀ R, PaperLib.PDE.mongeAmpereDet u x = α ^ n) ∧
    (∀ x ∈ ball x₀ R, ∀ w : EuclideanSpace ℝ (Fin n),
      (-u x) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ≤
        pogorelovInteriorConst n (α / 2 * R ^ 2) (α * R) 0 0 * ‖w‖ ^ 2) ∧
    (∀ x ∈ ball x₀ R,
      (-u x) ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ ≤
        pogorelovInteriorConst n (α / 2 * R ^ 2) (α * R) 0 0) := by
  intro u
  have hu_eq : u = TauCeti.mongeAmpereParaboloid α x₀ 0 (-(α / 2 * R ^ 2)) :=
    TauCeti.mongeAmpereBowl_eq_mongeAmpereParaboloid α x₀ R
  have hu_cd : ContDiffOn ℝ 4 u univ :=
    ((hu_eq ▸ TauCeti.contDiff_mongeAmpereParaboloid α x₀ 0 _).of_le le_top).contDiffOn
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ (n : ℝ) * Real.log α
  have hu_lt : ∀ x ∈ ball x₀ R, u x < -0 := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    simp only [u, TauCeti.mongeAmpereBowl_apply, neg_zero]
    have hsq : ‖x - x₀‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    nlinarith
  have hu_fr : ∀ x ∈ frontier (ball x₀ R), u x = -0 := fun x hx ↦ by
    rw [frontier_ball x₀ hR.ne'] at hx
    simpa [u] using TauCeti.mongeAmpereBowl_eq_zero_of_mem_sphere (α := α) hx
  have hpd : ∀ x ∈ ball x₀ R, ∀ w : EuclideanSpace ℝ (Fin n),
      w ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ := fun x _ w hw ↦ by
    rw [hu_eq, TauCeti.fderiv_gradient_mongeAmpereParaboloid]
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hw))
  have hpde : ∀ x ∈ ball x₀ R, PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x) := fun x _ ↦ by
    rw [PaperLib.PDE.mongeAmpereDet_mongeAmpereBowl]; simp [g, Real.exp_nat_mul, Real.exp_log hα]
  have hbd₀ : ∀ x ∈ ball x₀ R, -u x - 0 ≤ α / 2 * R ^ 2 := fun x _ ↦ by
    simp only [u, TauCeti.mongeAmpereBowl_apply, sub_zero]; nlinarith [sq_nonneg ‖x - x₀‖]
  have hbd₁ : ∀ x ∈ ball x₀ R, ‖∇ u x‖ ≤ α * R := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx; rw [hu_eq, TauCeti.gradient_mongeAmpereParaboloid]
    simp only [map_zero, add_zero, norm_smul, Real.norm_of_nonneg hα.le]; nlinarith
  have hg_cd : ContDiffOn ℝ 2 g univ := contDiffOn_const
  have hg1 : ∀ x ∈ ball x₀ R, ‖fderiv ℝ g x‖ ≤ 0 := fun _ _ ↦ by simp [g]
  have hg2 : ∀ x ∈ ball x₀ R, ‖iteratedFDeriv ℝ 2 g x‖ ≤ 0 := fun _ _ ↦ by
    simp [g, iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]
  have hc2 := pogorelov_interior_c2_bound hn isOpen_univ isOpen_ball isBounded_ball
    (subset_univ _) hu_cd hg_cd hu_lt hu_fr hpd hpde hbd₀ hbd₁ hg1 hg2
  have hnorm := pogorelov_interior_iteratedFDeriv_two_bound hn isOpen_univ isOpen_ball
    isBounded_ball (subset_univ _) hu_cd hg_cd hu_lt hu_fr hpd hpde hbd₀ hbd₁ hg1 hg2
  exact ⟨fun x _ ↦ PaperLib.PDE.mongeAmpereDet_mongeAmpereBowl α x₀ R x,
    fun x hx w ↦ by simpa using hc2 x hx w, fun x hx ↦ by simpa using hnorm x hx⟩

/-- **Degenerate sharpness witness**: on `ball 0 1 ⊆ ℝ²`, the convex `C^∞` function
`u(x) = (x 0) ^ 2 / 2` has identically vanishing Monge–Ampère determinant `det (D² u) = 0`, and
its cofactor matrix `mongeAmpereCofactor u` fails uniform ellipticity for every `lam, Lam : ℝ`. -/
private theorem pogorelovInterior_degenerate_sharpness_witness :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 / 2
    ContDiffOn ℝ 4 u (ball 0 1) ∧ ConvexOn ℝ (ball 0 1) u ∧
    (∀ x, PaperLib.PDE.mongeAmpereDet u x = 0) ∧
    (∀ lam Lam : ℝ,
      ¬ TauCeti.PDE.UniformlyEllipticOn (ball 0 1) (PaperLib.PDE.mongeAmpereCofactor u) lam Lam)
        := by
  intro u
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hu_eq : u = fun x ↦ (1 / 2 : ℝ) * (p₀ x) ^ 2 := funext fun x ↦ by
    change (x 0) ^ 2 / 2 = (1 / 2 : ℝ) * (x 0) ^ 2; ring
  have hu_cd : ContDiff ℝ ⊤ u := hu_eq ▸ contDiff_const.mul (p₀.contDiff.pow 2)
  have hu_conv : ConvexOn ℝ (ball 0 1) u := ⟨convex_ball 0 1, fun x _ y _ a b ha hb hab ↦ by
    simp only [u, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]⟩
  have hfd_u : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ u x = (p₀ x) • p₀ := fun x ↦ by
    have hsq : HasFDerivAt (fun z ↦ (p₀ z) ^ 2) ((2 * p₀ x) • p₀) x := by
      have h := (hasDerivAt_pow 2 (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
      simpa [Function.comp_def, mul_comm] using h
    have h1 : HasFDerivAt u ((1 / 2 : ℝ) • ((2 * p₀ x) • p₀)) x := by
      rw [hu_eq]; exact hsq.const_mul (1 / 2 : ℝ)
    rw [h1.fderiv, smul_smul]; congr 1; ring
  have hfd2_u : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ (fderiv ℝ u) x = p₀.smulRight p₀ :=
    fun x ↦ by
      rw [show fderiv ℝ u = fun z ↦ p₀ z • p₀ from funext hfd_u]
      exact (p₀.hasFDerivAt.smul_const p₀).fderiv
  have hhess : ∀ x : EuclideanSpace ℝ (Fin 2),
      PaperLib.PDE.mongeAmpereHessian u x = !![1, 0; 0, 0] := fun x ↦ by
    ext i j
    rw [PaperLib.PDE.mongeAmpereHessian_apply, hfd2_u x]
    fin_cases i <;> fin_cases j <;> simp [p₀]
  have hdet : ∀ x, PaperLib.PDE.mongeAmpereDet u x = 0 := fun x ↦ by
    rw [← PaperLib.PDE.det_mongeAmpereHessian, hhess x, Matrix.det_fin_two]; norm_num
  refine ⟨(hu_cd.of_le le_top).contDiffOn, hu_conv, hdet, fun lam Lam hell ↦ ?_⟩
  have hlow := hell.lower_bound (mem_ball_self zero_lt_one) (EuclideanSpace.single 0 1)
  have hcof : PaperLib.PDE.mongeAmpereCofactor u 0 = !![0, 0; 0, 1] := by
    rw [PaperLib.PDE.mongeAmpereCofactor_def, hhess 0, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hcof, Matrix.toQuadraticForm'_apply] at hlow
  have hnorm : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp [PiLp.norm_single]
  have hzero : WithLp.ofLp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ
      ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        WithLp.ofLp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = 0 := by
    simp [dotProduct, Matrix.mulVec]
  rw [hnorm, hzero] at hlow
  linarith [hell.pos]

end Witnesses

end PaperLib.MongeAmpere.Regularity
