module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exponential Parabolic Carleman Weights, Operators, and Level-Set Gradients

This module develops the foundational calculus for global parabolic Carleman estimates in arbitrary
space dimension $n \ge 1$:

1. **Exponential parabolic Carleman weights**: `carlemanPhi` and `carlemanWeight`, positivity,
   time-reflection symmetry around $t_0$, center domination, smoothness, and exact formulas for
   $\partial_t \varphi$, $\nabla_x \varphi$, $\Delta_x \varphi$, and the Hessian quadratic form
   of $\varphi$.
2. **Parabolic operators and exponential conjugation**: `heatOp`, `parabolicLinearOp`,
   `conjHeatOp`, and the exact conjugation identity
   $e^{\psi} L_0 (e^{-\psi} v) = \mathrm{conjHeatOp}(\psi, v)$.
3. **Hessian quadratic form and smooth-level-set tangential gradient**: `hessianQuad`,
   `hessianQuad_smul`, `hessianQuad_carlemanPhi`, and
   `gradient_eq_inner_smul_of_eq_zero_on_levelSet`, showing via the inverse function theorem that
   any function vanishing on a regular $C^1$ level set has gradient parallel to the unit normal.

## Main declarations

* `TauCeti.PDE.carlemanPhi`, `TauCeti.PDE.carlemanWeight`,
  `TauCeti.PDE.continuous_carlemanWeight`, `TauCeti.PDE.deriv_carlemanPhi_time`,
  `TauCeti.PDE.gradient_carlemanPhi`, `TauCeti.PDE.laplacian_carlemanPhi`
* `TauCeti.PDE.heatOp`, `TauCeti.PDE.parabolicLinearOp`, `TauCeti.PDE.conjHeatOp`,
  `TauCeti.PDE.laplacian_exp_neg_mul`, `TauCeti.PDE.deriv_exp_neg_mul_time`,
  `TauCeti.PDE.gradient_exp_mul_eq`, `TauCeti.PDE.exp_mul_heatOp_exp_neg_mul`
* `TauCeti.PDE.hessianQuad`, `TauCeti.PDE.hessianQuad_smul`, `TauCeti.PDE.hessianQuad_abs_le`,
  `TauCeti.PDE.continuous_hessianMatrix_entry`, `TauCeti.PDE.hessianQuad_carlemanPhi`,
  `TauCeti.PDE.gradient_eq_inner_smul_of_eq_zero_on_levelSet`
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Gradient InnerProductSpace Laplacian Topology

namespace TauCeti.PDE

/-! ### Exponential Parabolic Carleman Weights -/

section CarlemanWeight

variable {n : ℕ}

/-- Exponential parabolic Carleman phase function
$\varphi(x, t) = \exp(\lambda (d(x) - \beta (t - t_0)^2))$. -/
def carlemanPhi (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  Real.exp (lam * (d x - β * (t - t₀) ^ 2))

theorem carlemanPhi_def (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ : ℝ) :
    carlemanPhi d lam β t₀ = fun x t ↦ Real.exp (lam * (d x - β * (t - t₀) ^ 2)) := by rfl

@[simp, grind =] theorem carlemanPhi_apply (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    carlemanPhi d lam β t₀ x t = Real.exp (lam * (d x - β * (t - t₀) ^ 2)) := by rfl

/-- Exponential parabolic Carleman weight $w(x, t) = \exp(2 s \varphi(x, t))$. -/
def carlemanWeight (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  Real.exp (2 * s * carlemanPhi d lam β t₀ x t)

theorem carlemanWeight_def (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ s : ℝ) :
    carlemanWeight d lam β t₀ s = fun x t ↦ Real.exp (2 * s * carlemanPhi d lam β t₀ x t) := by
  rfl

@[simp, grind =] theorem carlemanWeight_apply (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    carlemanWeight d lam β t₀ s x t = Real.exp (2 * s * carlemanPhi d lam β t₀ x t) := by rfl

/-- The Carleman phase $\varphi(x, t)$ is strictly positive everywhere. -/
theorem carlemanPhi_pos (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : 0 < carlemanPhi d lam β t₀ x t :=
  Real.exp_pos _

/-- The Carleman weight $w(x, t)$ is strictly positive everywhere. -/
theorem carlemanWeight_pos (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : 0 < carlemanWeight d lam β t₀ s x t :=
  Real.exp_pos _

/-- The Carleman weight equals the square of $\exp(s \varphi(x, t))$. -/
theorem carlemanWeight_eq_sq (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    carlemanWeight d lam β t₀ s x t = (Real.exp (s * carlemanPhi d lam β t₀ x t)) ^ 2 := by
  rw [carlemanWeight_apply, sq, ← Real.exp_add]; congr 1; ring

/-- Time-reflection symmetry of $\varphi$ around $t_0$. -/
theorem carlemanPhi_sub_eq_add (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    carlemanPhi d lam β t₀ x (t₀ - δ) = carlemanPhi d lam β t₀ x (t₀ + δ) := by
  simp only [carlemanPhi_apply]; congr 2; ring

/-- For $\lambda \ge 0$ and $\beta \ge 0$, $\varphi(x, t)$ attains its temporal maximum at
$t = t_0$. -/
theorem carlemanPhi_le_at_center {d : EuclideanSpace ℝ (Fin n) → ℝ} {lam β t₀ : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    carlemanPhi d lam β t₀ x t ≤ carlemanPhi d lam β t₀ x t₀ := by
  simp only [carlemanPhi_apply, sub_self, sq, mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ (mul_self_nonneg (t - t₀))])

/-- For $\lambda > 0$, $\beta > 0$, and $t \ne t_0$, $\varphi(x, t) < \varphi(x, t_0)$. -/
theorem carlemanPhi_lt_at_center {d : EuclideanSpace ℝ (Fin n) → ℝ} {lam β t₀ t : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (ht : t ≠ t₀) (x : EuclideanSpace ℝ (Fin n)) :
    carlemanPhi d lam β t₀ x t < carlemanPhi d lam β t₀ x t₀ := by
  simp only [carlemanPhi_apply, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
  exact Real.exp_lt_exp.mpr
    (by nlinarith [mul_pos hβ (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))])

/-- Space-time smoothness of `carlemanPhi` matches the spatial smoothness of `d`. -/
theorem contDiff_carlemanPhi {k : WithTop ℕ∞} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ k d) (lam β t₀ : ℝ) :
    ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ carlemanPhi d lam β t₀ p.1 p.2) := by
  simp only [carlemanPhi_apply]
  exact (contDiff_const.mul ((hd.comp contDiff_fst).sub
    (contDiff_const.mul ((contDiff_snd.sub contDiff_const).pow 2)))).exp

/-- Space-time continuity of `carlemanWeight` when `d` is continuous. -/
theorem continuous_carlemanWeight {d : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : Continuous d) (lam β t₀ s : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ carlemanWeight d lam β t₀ s p.1 p.2) := by
  simp only [carlemanWeight_apply, carlemanPhi_apply]
  exact Real.continuous_exp.comp (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul ((hd.comp continuous_fst).sub
      (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2))))))

/-- Exact time derivative $\partial_t \varphi(x, t) = -2 \lambda \beta (t - t_0) \varphi(x, t)$. -/
theorem hasDerivAt_carlemanPhi_time (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun τ ↦ carlemanPhi d lam β t₀ x τ)
      (-2 * lam * β * (t - t₀) * carlemanPhi d lam β t₀ x t) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have h2 : HasDerivAt (fun τ : ℝ ↦ (τ - t₀) ^ 2) (2 * (t - t₀)) t := by
    simpa [pow_one] using h1.fun_pow 2
  have h3 : HasDerivAt (fun τ : ℝ ↦ lam * (d x - β * (τ - t₀) ^ 2))
      (-2 * lam * β * (t - t₀)) t := by
    have := ((h2.const_mul β).const_sub (d x)).const_mul lam
    exact this.congr_deriv (by ring)
  exact h3.exp.congr_deriv (by simp only [carlemanPhi_apply]; ring)

/-- Exact time derivative $\partial_t \varphi(x, t) = -2 \lambda \beta (t - t_0) \varphi(x, t)$. -/
theorem deriv_carlemanPhi_time (d : EuclideanSpace ℝ (Fin n) → ℝ) (lam β t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deriv (fun τ ↦ carlemanPhi d lam β t₀ x τ) t =
      -2 * lam * β * (t - t₀) * carlemanPhi d lam β t₀ x t :=
  (hasDerivAt_carlemanPhi_time d lam β t₀ x t).deriv

/-- Exact spatial gradient $\nabla_x \varphi(x, t) = \lambda \varphi(x, t) \nabla d(x)$. -/
theorem gradient_carlemanPhi {d : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hd : DifferentiableAt ℝ d x) (lam β t₀ t : ℝ) :
    gradient (fun y ↦ carlemanPhi d lam β t₀ y t) x =
      (lam * carlemanPhi d lam β t₀ x t) • gradient d x := by
  have harg : HasFDerivAt (fun y ↦ lam * (d y - β * (t - t₀) ^ 2)) (lam • fderiv ℝ d x) x :=
    (hd.hasFDerivAt.sub_const _).const_mul lam
  have hexp : HasFDerivAt (fun y ↦ carlemanPhi d lam β t₀ y t)
      ((lam * carlemanPhi d lam β t₀ x t) • fderiv ℝ d x) x :=
    ((Real.hasDerivAt_exp _).comp_hasFDerivAt x harg).congr_fderiv
      (by ext v; simp [carlemanPhi_apply]; ring)
  rw [gradient, hexp.fderiv, map_smul]; rfl

/-- Exact spatial Laplacian
$\Delta_x \varphi(x, t) = \lambda \varphi(x, t) \Delta d(x) + \lambda^2 \varphi(x, t)
\|\nabla d(x)\|^2$. -/
theorem laplacian_carlemanPhi {d : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hd : ContDiffAt ℝ 2 d x) (lam β t₀ t : ℝ) :
    Δ (fun y ↦ carlemanPhi d lam β t₀ y t) x =
      lam * carlemanPhi d lam β t₀ x t * Δ d x +
        lam ^ 2 * carlemanPhi d lam β t₀ x t * ‖gradient d x‖ ^ 2 := by
  let F : ℝ → ℝ := fun r ↦ Real.exp (lam * (r - β * (t - t₀) ^ 2))
  have hF : ContDiff ℝ ∞ F := (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp
  have hF1 : ∀ r, deriv F r = lam * F r := fun r ↦ by
    have ha : HasDerivAt (fun u : ℝ ↦ lam * (u - β * (t - t₀) ^ 2)) lam r := by
      simpa using ((hasDerivAt_id r).sub_const _).const_mul lam
    exact (ha.exp.congr_deriv (by simp [F]; ring)).deriv
  have hF2 : ∀ r, deriv (deriv F) r = lam ^ 2 * F r := fun r ↦ by
    rw [show deriv F = fun u ↦ lam * F u from funext hF1]
    have hFr : HasDerivAt F (lam * F r) r :=
      (hF.differentiable (by simp) r).hasDerivAt.congr_deriv (hF1 r)
    rw [(hFr.const_mul lam).deriv]; ring
  have hcomp : (fun y ↦ carlemanPhi d lam β t₀ y t) = F ∘ d := rfl
  rw [hcomp, (hF.contDiffAt.of_le (by simp)).laplacian_comp hd, hF1, hF2]
  simp only [F, carlemanPhi_apply]; ring

end CarlemanWeight

/-! ### Parabolic Operators and Exponential Conjugation -/

section ParabolicOperators

variable {n : ℕ}

/-- Forward heat operator $L_0 z(x, t) = \partial_t z(x, t) - \Delta_x z(x, t)$. -/
def heatOp (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun τ ↦ z (x, τ)) t - Δ (fun y ↦ z (y, t)) x

theorem heatOp_def (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    heatOp z = fun x t ↦ deriv (fun τ ↦ z (x, τ)) t - Δ (fun y ↦ z (y, t)) x := by rfl

@[simp, grind =] theorem heatOp_apply (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatOp z x t = deriv (fun τ ↦ z (x, τ)) t - Δ (fun y ↦ z (y, t)) x := by rfl

/-- Linear parabolic operator with drift $b$ and zeroth-order potential $c$:
$L_{b,c} z(x, t) = (\partial_t - \Delta_x) z(x, t) - \langle b(x, t), \nabla_x z(x, t) \rangle
- c(x, t) z(x, t)$. -/
def parabolicLinearOp (b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  heatOp z x t - ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ - c (x, t) * z (x, t)

theorem parabolicLinearOp_def (b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (c z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    parabolicLinearOp b c z = fun x t ↦
      heatOp z x t - ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ - c (x, t) * z (x, t) := by rfl

@[simp, grind =] theorem parabolicLinearOp_apply
    (b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (c z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    parabolicLinearOp b c z x t =
      heatOp z x t - ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ - c (x, t) * z (x, t) := by rfl

/-- Exponentially conjugated heat operator $e^{\psi} L_0 (e^{-\psi} v)$. -/
def conjHeatOp (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  heatOp v x t +
    2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
    (-deriv (fun τ ↦ ψ (x, τ)) t + Δ (fun y ↦ ψ (y, t)) x -
      ‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2) * v (x, t)

theorem conjHeatOp_def (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    conjHeatOp ψ v = fun x t ↦
      heatOp v x t +
        2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
        (-deriv (fun τ ↦ ψ (x, τ)) t + Δ (fun y ↦ ψ (y, t)) x -
          ‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2) * v (x, t) := by rfl

@[simp, grind =] theorem conjHeatOp_apply (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    conjHeatOp ψ v x t =
      heatOp v x t +
        2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
        (-deriv (fun τ ↦ ψ (x, τ)) t + Δ (fun y ↦ ψ (y, t)) x -
          ‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2) * v (x, t) := by rfl

/-- Spatial Laplacian of an exponentially weighted function $e^{-\psi} v$. -/
theorem laplacian_exp_neg_mul {ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Δ (fun y ↦ Real.exp (-ψ (y, t)) * v (y, t)) x =
      Real.exp (-ψ (x, t)) * (Δ (fun y ↦ v (y, t)) x -
        2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
        (‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2 - Δ (fun y ↦ ψ (y, t)) x) * v (x, t)) := by
  have hψx : ContDiff ℝ 2 (fun y ↦ ψ (y, t)) := hψ.comp (contDiff_id.prodMk contDiff_const)
  have hvx : ContDiff ℝ 2 (fun y ↦ v (y, t)) := hv.comp (contDiff_id.prodMk contDiff_const)
  have hexp_cd : ContDiff ℝ 2 (fun y ↦ Real.exp (-ψ (y, t))) := hψx.neg.exp
  have hgrad_exp : gradient (fun y ↦ Real.exp (-ψ (y, t))) x =
      (-Real.exp (-ψ (x, t))) • gradient (fun y ↦ ψ (y, t)) x := by
    have hdψ : DifferentiableAt ℝ (fun y ↦ ψ (y, t)) x := hψx.differentiable (by norm_num) x
    have hf0 := (Real.hasDerivAt_exp (-ψ (x, t))).comp_hasFDerivAt x hdψ.hasFDerivAt.fun_neg
    have hf : HasFDerivAt (fun y ↦ Real.exp (-ψ (y, t)))
        ((-Real.exp (-ψ (x, t))) • fderiv ℝ (fun y ↦ ψ (y, t)) x) x :=
      hf0.congr_fderiv (by ext w; simp)
    rw [gradient, hf.fderiv, map_smul]; rfl
  have hlap_exp : Δ (fun y ↦ Real.exp (-ψ (y, t))) x =
      Real.exp (-ψ (x, t)) * (‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2 -
        Δ (fun y ↦ ψ (y, t)) x) := by
    let F : ℝ → ℝ := fun r ↦ Real.exp (-r)
    have hF : ContDiff ℝ ∞ F := contDiff_id.neg.exp
    have hF1 : ∀ r, deriv F r = -Real.exp (-r) := fun r ↦
      ((hasDerivAt_id r).fun_neg.exp.congr_deriv (by simp)).deriv
    have hF2 : ∀ r, deriv (deriv F) r = Real.exp (-r) := fun r ↦ by
      rw [show deriv F = fun u ↦ -Real.exp (-u) from funext hF1]
      exact (((hasDerivAt_id r).fun_neg.exp.fun_neg).congr_deriv (by simp)).deriv
    have hcomp : (fun y ↦ Real.exp (-ψ (y, t))) = F ∘ (fun y ↦ ψ (y, t)) := rfl
    rw [hcomp, (hF.contDiffAt.of_le (by simp)).laplacian_comp hψx.contDiffAt, hF1, hF2]; ring
  rw [hexp_cd.contDiffAt.laplacian_fun_mul hvx.contDiffAt, hgrad_exp, hlap_exp,
    real_inner_smul_left]
  ring

/-- Time derivative of an exponentially weighted function $e^{-\psi} v$. -/
theorem deriv_exp_neg_mul_time {ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hv : ContDiff ℝ 1 v)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deriv (fun τ ↦ Real.exp (-ψ (x, τ)) * v (x, τ)) t =
      Real.exp (-ψ (x, t)) * (deriv (fun τ ↦ v (x, τ)) t -
        deriv (fun τ ↦ ψ (x, τ)) t * v (x, t)) := by
  have hψt : DifferentiableAt ℝ (fun τ ↦ ψ (x, τ)) t :=
    (hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t
  have hvt : DifferentiableAt ℝ (fun τ ↦ v (x, τ)) t :=
    (hv.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-ψ (x, τ)))
      (-Real.exp (-ψ (x, t)) * deriv (fun τ ↦ ψ (x, τ)) t) t :=
    (hψt.hasDerivAt.fun_neg.exp).congr_deriv (by ring)
  rw [(hexp.fun_mul hvt.hasDerivAt).deriv]; ring

/-- Spatial gradient of an exponentially weighted function $e^{\psi} z$. -/
theorem gradient_exp_mul_eq {ψ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hz : ContDiff ℝ 2 z) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gradient (fun y ↦ Real.exp (ψ (y, t)) * z (y, t)) x =
      Real.exp (ψ (x, t)) • (gradient (fun y ↦ z (y, t)) x +
        z (x, t) • gradient (fun y ↦ ψ (y, t)) x) := by
  have hψd : DifferentiableAt ℝ (fun y ↦ ψ (y, t)) x :=
    (hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
  have hzd : DifferentiableAt ℝ (fun y ↦ z (y, t)) x :=
    (hz.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
  have hexp : HasFDerivAt (fun y ↦ Real.exp (ψ (y, t)))
      (Real.exp (ψ (x, t)) • fderiv ℝ (fun y ↦ ψ (y, t)) x) x :=
    ((Real.hasDerivAt_exp _).comp_hasFDerivAt x hψd.hasFDerivAt).congr_fderiv (by ext w; simp)
  rw [gradient, (hexp.fun_mul hzd.hasFDerivAt).fderiv, map_add, map_smul, map_smul, map_smul,
    smul_add, smul_comm]; rfl

/-- **Exact exponential conjugation identity for the heat operator.**
For all $C^2$ functions $\psi, v : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$,
$e^{\psi(x, t)} (\partial_t - \Delta_x)(e^{-\psi} v)(x, t) = \mathrm{conjHeatOp}(\psi, v)(x, t)$. -/
theorem exp_mul_heatOp_exp_neg_mul {ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Real.exp (ψ (x, t)) * heatOp (fun p ↦ Real.exp (-ψ p) * v p) x t =
      conjHeatOp ψ v x t := by
  rw [heatOp_apply, conjHeatOp_apply, heatOp_apply,
    deriv_exp_neg_mul_time (hψ.of_le one_le_two) (hv.of_le one_le_two) x t,
    laplacian_exp_neg_mul hψ hv x t]
  have hcancel : Real.exp (ψ (x, t)) * Real.exp (-ψ (x, t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfactor : Real.exp (ψ (x, t)) *
      (Real.exp (-ψ (x, t)) * (deriv (fun τ ↦ v (x, τ)) t - deriv (fun τ ↦ ψ (x, τ)) t * v (x, t)) -
        Real.exp (-ψ (x, t)) * (Δ (fun y ↦ v (y, t)) x -
          2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
          (‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2 - Δ (fun y ↦ ψ (y, t)) x) * v (x, t))) =
      (Real.exp (ψ (x, t)) * Real.exp (-ψ (x, t))) *
        ((deriv (fun τ ↦ v (x, τ)) t - deriv (fun τ ↦ ψ (x, τ)) t * v (x, t)) -
          (Δ (fun y ↦ v (y, t)) x -
            2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
            (‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2 - Δ (fun y ↦ ψ (y, t)) x) * v (x, t))) := by
    ring
  rw [hfactor, hcancel, one_mul]; ring

end ParabolicOperators

/-! ### Hessian Quadratic Form and Smooth-Level-Set Tangential Gradient -/

section HessianAndLevelSet

variable {n : ℕ}

/-- Coordinate Hessian quadratic form $\langle (D^2 f)(x)\,\xi, \xi \rangle
= \sum_{i,j} (\partial_i \partial_j f)(x)\,\xi_i\,\xi_j$ on $\mathbb{R}^n$. -/
def hessianQuad (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, hessianMatrix f x i j * ξ i * ξ j

theorem hessianQuad_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hessianQuad f = fun x ξ ↦
      ∑ i : Fin n, ∑ j : Fin n, hessianMatrix f x i j * ξ i * ξ j := by rfl

@[simp, grind =] theorem hessianQuad_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) :
    hessianQuad f x ξ = ∑ i : Fin n, ∑ j : Fin n, hessianMatrix f x i j * ξ i * ξ j := by rfl

/-- Scalar homogeneity of `hessianQuad` in the function argument. -/
theorem hessianQuad_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) :
    hessianQuad (fun y ↦ c * f y) x ξ = c * hessianQuad f x ξ := by
  have hfun : (fun y ↦ c * f y) = c • f := rfl
  simp only [hessianQuad_apply, hfun, hessianMatrix_smul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise bound on `|hessianQuad f x ξ|` by the entrywise $\ell^1$-norm of the Hessian
times $\|\xi\|^2$. -/
theorem hessianQuad_abs_le (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) :
    |hessianQuad f x ξ| ≤ (∑ i : Fin n, ∑ j : Fin n, |hessianMatrix f x i j|) * ‖ξ‖ ^ 2 := by
  rw [hessianQuad_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hi : |ξ i| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
  have hj : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  calc |hessianMatrix f x i j * ξ i * ξ j|
      = |hessianMatrix f x i j| * (|ξ i| * |ξ j|) := by rw [abs_mul, abs_mul, mul_assoc]
    _ ≤ |hessianMatrix f x i j| * (‖ξ‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = |hessianMatrix f x i j| * ‖ξ‖ ^ 2 := by rw [sq]

/-- Continuity of each coordinate entry of `hessianMatrix d` for $d \in C^4$. -/
theorem continuous_hessianMatrix_entry {d : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ 4 d) (i j : Fin n) : Continuous (fun x ↦ hessianMatrix d x i j) := by
  have heq : (fun x ↦ hessianMatrix d x i j) =
      fun x ↦ fderiv ℝ (fderiv ℝ d) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    funext fun x ↦ hessianMatrix_apply d x i j
  rw [heq]
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ d)) :=
    ((hd.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).continuous
  let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
  exact L.continuous.comp hD2

/-- Exact Hessian quadratic form of the exponential Carleman phase $\varphi(x, t)$:
$\langle D^2_x \varphi(x, t)\,\xi, \xi \rangle = \lambda \varphi(x, t) \langle D^2 d(x)\,\xi,
\xi \rangle + \lambda^2 \varphi(x, t) \langle \nabla d(x), \xi \rangle^2$. -/
theorem hessianQuad_carlemanPhi {d : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ 2 d) (lam β t₀ t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    hessianQuad (fun y ↦ carlemanPhi d lam β t₀ y t) x ξ =
      lam * carlemanPhi d lam β t₀ x t * hessianQuad d x ξ +
        lam ^ 2 * carlemanPhi d lam β t₀ x t * ⟪gradient d x, ξ⟫_ℝ ^ 2 := by
  have hφ : ContDiff ℝ 2 (fun y ↦ carlemanPhi d lam β t₀ y t) :=
    (contDiff_carlemanPhi hd lam β t₀).comp (contDiff_id.prodMk contDiff_const)
  have hfd_φ : ∀ y, fderiv ℝ (fun z ↦ carlemanPhi d lam β t₀ z t) y =
      (lam * carlemanPhi d lam β t₀ y t) • fderiv ℝ d y := fun y ↦ by
    have harg : HasFDerivAt (fun z ↦ lam * (d z - β * (t - t₀) ^ 2))
        (lam • fderiv ℝ d y) y :=
      ((hd.differentiable (by norm_num) y).hasFDerivAt.sub_const _).const_mul lam
    have h : HasFDerivAt (fun z ↦ carlemanPhi d lam β t₀ z t)
        ((lam * carlemanPhi d lam β t₀ y t) • fderiv ℝ d y) y :=
      ((Real.hasDerivAt_exp _).comp_hasFDerivAt y harg).congr_fderiv
        (by ext v; simp [carlemanPhi_apply]; ring)
    exact h.fderiv
  have hhess : ∀ i j : Fin n,
      hessianMatrix (fun y ↦ carlemanPhi d lam β t₀ y t) x i j =
        lam * carlemanPhi d lam β t₀ x t * hessianMatrix d x i j +
          lam ^ 2 * carlemanPhi d lam β t₀ x t * (gradient d x i * gradient d x j) := by
    intro i j
    have hφ_diff : DifferentiableAt ℝ (fun y ↦ lam * carlemanPhi d lam β t₀ y t) x :=
      (contDiff_const.mul hφ).differentiable (by norm_num) x
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ d) x :=
      (hd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hφ_fderiv : fderiv ℝ (fun y ↦ lam * carlemanPhi d lam β t₀ y t) x =
        (lam ^ 2 * carlemanPhi d lam β t₀ x t) • fderiv ℝ d x := by
      have h1 : fderiv ℝ (fun y ↦ lam * carlemanPhi d lam β t₀ y t) x =
          lam • fderiv ℝ (fun y ↦ carlemanPhi d lam β t₀ y t) x :=
        fderiv_const_mul (hφ.differentiable (by norm_num) x) lam
      rw [h1, hfd_φ x, smul_smul]; congr 1; ring
    rw [hessianMatrix_apply, hessianMatrix_apply, funext hfd_φ,
      fderiv_fun_smul hφ_diff hd_fderiv, hφ_fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      ← gradient_apply_eq_fderiv]
    ring
  rw [hessianQuad_apply, hessianQuad_apply]
  simp_rw [hhess]
  have hinner : ⟪gradient d x, ξ⟫_ℝ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, gradient d x i * gradient d x j * ξ i * ξ j := by
    rw [PiLp.inner_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hinner, Finset.mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Tangential-gradient lemma on a regular $C^1$ level set.**
If $u$ is differentiable at $x \in V$ ($V$ open) and vanishes on $\{y \in V \mid \rho(y) = 0\}$,
where $\rho$ is $C^1$ at $x$ with $\rho(x) = 0$, $\nabla \rho(x) \ne 0$, and
$\nabla \rho(x) = \|\nabla \rho(x)\| \cdot \nu$ for a unit vector $\nu$, then
$\nabla u(x) = \langle \nabla u(x), \nu \rangle \nu$. -/
theorem gradient_eq_inner_smul_of_eq_zero_on_levelSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {V : Set E} {u ρ : E → ℝ} {x ν : E}
    (hV : IsOpen V) (hxV : x ∈ V) (hu : DifferentiableAt ℝ u x)
    (hρ : ContDiffAt ℝ 1 ρ x) (hρ0 : ρ x = 0)
    (hρ_ne : gradient ρ x ≠ 0) (hν_unit : ‖ν‖ = 1)
    (hgrad_ρ : gradient ρ x = ‖gradient ρ x‖ • ν)
    (hu0 : ∀ y ∈ V, ρ y = 0 → u y = 0) :
    gradient u x = ⟪gradient u x, ν⟫_ℝ • ν := by
  have hnorm_pos : 0 < ‖gradient ρ x‖ := norm_pos_iff.mpr hρ_ne
  have hvv : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_unit, one_pow]
  have hρ_strict : HasStrictFDerivAt ρ (InnerProductSpace.toDual ℝ E (gradient ρ x)) x :=
    hρ.hasStrictFDerivAt (hρ.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt one_ne_zero
  have hu_orth : ∀ w : (ℝ ∙ ν)ᗮ, ⟪gradient u x, (w : E)⟫_ℝ = 0 := by
    intro w
    have hw0 : ⟪ν, (w : E)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
    let Φ : ℝ × ℝ → E := fun p ↦ x + p.1 • (w : E) + p.2 • ν
    let P : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ρ (Φ p))
    have hΦ0 : Φ (0, 0) = x := by simp [Φ]
    have hΦ_cd : ContDiff ℝ 1 Φ :=
      (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
        (contDiff_snd.smul contDiff_const)
    have hP_cd : ContDiffAt ℝ 1 P (0, 0) :=
      contDiffAt_fst.prodMk ((hΦ0.symm ▸ hρ).comp (0, 0) hΦ_cd.contDiffAt)
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ‖gradient ρ x‖ hnorm_pos.ne'))
    have hΦ_strict : HasStrictFDerivAt Φ
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w : E) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν) (0, 0) := by
      have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ x + p.1 • (w : E))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w : E)) (0, 0) :=
        ((hasStrictFDerivAt_const x ((0 : ℝ), (0 : ℝ))).add
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.smul_const (w : E))).congr_fderiv
            (zero_add _)
      exact h1.add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.smul_const ν)
    have hP_strict : HasStrictFDerivAt P (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
      have hcomp := (hΦ0.symm ▸ hρ_strict).comp (0, 0) hΦ_strict
      refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk hcomp).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ Prod.ext rfl ?_
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        InnerProductSpace.toDual_apply_apply, L, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.unitsEquivAut_apply,
        hΦ0, Units.val_mk0]
      conv_lhs => rw [hgrad_ρ]
      rw [inner_add_right, real_inner_smul_left, inner_smul_right, hw0,
        real_inner_smul_left, inner_smul_right, hvv]
      ring
    have hP0 : P (0, 0) = (0, 0) := by simp [P, Φ, hρ0]
    let Q := hP_cd.toOpenPartialHomeomorph P hP_strict.hasFDerivAt one_ne_zero
    have hmem_src : ((0 : ℝ), (0 : ℝ)) ∈ Q.source :=
      hP_cd.mem_toOpenPartialHomeomorph_source hP_strict.hasFDerivAt one_ne_zero
    have hmem_tgt : ((0 : ℝ), (0 : ℝ)) ∈ Q.target := by
      simpa [hP0] using
        hP_cd.image_mem_toOpenPartialHomeomorph_target hP_strict.hasFDerivAt one_ne_zero
    have hQ_inv : ContDiffAt ℝ 1 Q.symm (0, 0) := by
      have hloc := hP_cd.to_localInverse hP_strict.hasFDerivAt one_ne_zero
      rwa [hP0] at hloc
    have hQ0 : Q.symm (0, 0) = (0, 0) := by
      simpa [Q, ContDiffAt.toOpenPartialHomeomorph_coe, hP0] using Q.left_inv hmem_src
    let ι : ℝ → ℝ × ℝ := fun s ↦ (s, 0)
    have hι : ContDiffAt ℝ 1 ι 0 := contDiffAt_id.prodMk contDiffAt_const
    let τ : ℝ → ℝ := fun s ↦ (Q.symm (ι s)).2
    have hτ_cd : ContDiffAt ℝ 1 τ 0 :=
      contDiffAt_snd.comp 0 ((show ContDiffAt ℝ 1 Q.symm (ι 0) from hQ_inv).comp 0 hι)
    have hτ0 : τ 0 = 0 := by simp [τ, ι, hQ0]
    have hev_tgt : ∀ᶠ s in 𝓝 (0 : ℝ), ι s ∈ Q.target :=
      hι.continuousAt.tendsto (by simpa [ι] using Q.open_target.mem_nhds hmem_tgt)
    have hev_V : ∀ᶠ s in 𝓝 (0 : ℝ), Φ (Q.symm (ι s)) ∈ V := by
      have hcont : ContinuousAt (fun s : ℝ ↦ Φ (Q.symm (ι s))) 0 :=
        hΦ_cd.continuous.continuousAt.comp
          ((show ContinuousAt Q.symm (ι 0) from hQ_inv.continuousAt).comp hι.continuousAt)
      exact hcont.tendsto (by simpa [ι, hQ0, hΦ0] using hV.mem_nhds hxV)
    have hev_eq : ∀ᶠ s in 𝓝 (0 : ℝ),
        x + s • (w : E) + τ s • ν ∈ V ∧ ρ (x + s • (w : E) + τ s • ν) = 0 := by
      filter_upwards [hev_tgt, hev_V] with s hs_tgt hsV
      have hright : P (Q.symm (ι s)) = (s, 0) := by
        simpa [Q, ι, ContDiffAt.toOpenPartialHomeomorph_coe] using Q.right_inv hs_tgt
      have h1 : (Q.symm (ι s)).1 = s := congrArg Prod.fst hright
      have h2 : ρ (Φ (Q.symm (ι s))) = 0 := congrArg Prod.snd hright
      have hΦ_eq : Φ (Q.symm (ι s)) = x + s • (w : E) + τ s • ν := by simp [Φ, h1, τ]
      exact ⟨hΦ_eq ▸ hsV, hΦ_eq ▸ h2⟩
    have hτ_diff : DifferentiableAt ℝ τ 0 := hτ_cd.differentiableAt one_ne_zero
    have hσ_d0 : HasDerivAt (fun s : ℝ ↦ x + s • (w : E) + τ s • ν)
        ((w : E) + deriv τ 0 • ν) 0 := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ x + s • (w : E)) (w : E) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w : E)).const_add x
      exact hd1.add (hτ_diff.hasDerivAt.smul_const ν)
    have hdτ0 : deriv τ 0 = 0 := by
      have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0 hρ_strict.hasFDerivAt hσ_d0
        (by simp [hτ0])
      have hev_ρ : (ρ ∘ fun s : ℝ ↦ x + s • (w : E) + τ s • ν) =ᶠ[𝓝 0] fun _ ↦ 0 :=
        hev_eq.mono fun s hs ↦ hs.2
      have h0 := (hcomp.congr_of_eventuallyEq hev_ρ.symm).unique (hasDerivAt_const 0 0)
      have hcalc : (InnerProductSpace.toDual ℝ E (gradient ρ x)) ((w : E) + deriv τ 0 • ν) =
          ‖gradient ρ x‖ * deriv τ 0 := by
        rw [InnerProductSpace.toDual_apply_apply]
        conv_lhs => rw [hgrad_ρ]
        rw [inner_add_right, real_inner_smul_left, hw0, real_inner_smul_left, inner_smul_right, hvv]
        ring
      exact (mul_eq_zero.mp (hcalc.symm.trans h0)).resolve_left hnorm_pos.ne'
    have hσ_deriv : HasDerivAt (fun s : ℝ ↦ x + s • (w : E) + τ s • ν) (w : E) 0 := by
      simpa [hdτ0] using hσ_d0
    have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0 hu.hasGradientAt.hasFDerivAt hσ_deriv
      (by simp [hτ0])
    have hev_u : (u ∘ fun s : ℝ ↦ x + s • (w : E) + τ s • ν) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      hev_eq.mono fun s hs ↦ hu0 _ hs.1 hs.2
    have h0 := (hcomp.congr_of_eventuallyEq hev_u.symm).unique (hasDerivAt_const 0 0)
    simpa [InnerProductSpace.toDual_apply_apply] using h0
  have hmem : gradient u x - ⟪gradient u x, ν⟫_ℝ • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, hvv]; ring
  have h0 := hu_orth ⟨gradient u x - ⟪gradient u x, ν⟫_ℝ • ν, hmem⟩
  have hν_orth : ⟪ν, gradient u x - ⟪gradient u x, ν⟫_ℝ • ν⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
  have hself : ⟪gradient u x - ⟪gradient u x, ν⟫_ℝ • ν,
      gradient u x - ⟪gradient u x, ν⟫_ℝ • ν⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, h0, hν_orth, mul_zero, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

end HessianAndLevelSet

end TauCeti.PDE
