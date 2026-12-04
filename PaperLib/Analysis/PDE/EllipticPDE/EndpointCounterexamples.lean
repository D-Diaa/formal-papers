module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Endpoint Counterexamples for Calderón–Zygmund and Schauder Elliptic Regularity

This module establishes the sharp endpoint boundary of interior $W^{2,p}$ Calderón–Zygmund
($1 < p < \infty$) and $C^{2,\alpha}$ Schauder ($0 < \alpha < 1$) regularity for the Laplacian:

* **Dimension $n = 1$**: `‖D²u(x)‖ = |Δu(x)|` pointwise, so the $L^p$ Hessian-to-Laplacian
  identity holds unconditionally for every $p \in [0, \infty]$ and measure $\mu$.
* **Dimension $n = 2$, $p = \infty$ and $\alpha = 0$**: the regularized family
  $u_\varepsilon(x) = (x_0^2 - x_1^2) \log(-\log(\|x\|^2 + \varepsilon^2))$ and its limit $u_0$
  refute $C^0 \to C^2$ and $W^{2,\infty}$ interior Hessian estimates and exhibit a function with
  continuous Laplacian on $B(0, 1/4)$ whose Hessian diverges near $0$.
* **Dimension $n = 2$, $p = 1$**: $v_\varepsilon(x) = \log(\|x\|^2 + \varepsilon^2)$ has uniformly
  bounded $L^1$ norm and $L^1$ Laplacian on $B(0, 2)$ while its $L^1$ Hessian on $B(0, 1)$ diverges
  logarithmically as $\varepsilon \to 0^+$, refuting the $W^{2,1}$ estimate.

## Main declarations

* `PDE.norm_iteratedFDeriv_two_eq_abs_laplacian_oneDim`,
  `PDE.eLpNorm_iteratedFDeriv_two_eq_eLpNorm_laplacian_oneDim`.
* `PDE.logLogFamily`, `PDE.logLogFamily_def`, `PDE.logLogFamily_apply`,
  `PDE.logLogCounterexample`, `PDE.logLogCounterexample_def`,
  `PDE.logLogCounterexample_apply`, `PDE.contDiffOn_logLogFamily`,
  `PDE.laplacian_logLogFamily`, `PDE.exists_uniform_sup_bound_logLogFamily`,
  `PDE.fderiv_fderiv_logLogFamily_zero`,
  `PDE.not_exists_c0_hessian_estimate_planar`,
  `PDE.not_exists_w2infty_calderonZygmund_estimate`,
  `PDE.continuousOn_laplacian_logLogCounterexample_and_unbounded_hessian`.
* `PDE.logRegFamily`, `PDE.logRegFamily_def`, `PDE.logRegFamily_apply`,
  `PDE.contDiff_logRegFamily`, `PDE.laplacian_logRegFamily`,
  `PDE.exists_uniform_l1_bound_logRegFamily`,
  `PDE.not_exists_w2one_calderonZygmund_estimate`.
-/

public section

noncomputable section

namespace PDE

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal Real RealInnerProductSpace

/-! ### One-dimensional base-case contrast -/

section OneDim

private lemma finOne_eq_smul_single (w : EuclideanSpace ℝ (Fin 1)) :
    w = (w 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i; simp

private lemma norm_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [EuclideanSpace.single]

private lemma finOne_vec_eq (v : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    v = fun i : Fin 2 ↦ (v i 0) • (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] i) := by
  funext i; fin_cases i <;> simpa using finOne_eq_smul_single (v _)

/-- In dimension `1`, the operator norm of the second iterated Fréchet derivative equals the
absolute value of the Laplacian pointwise, without any differentiability assumption on `u`. -/
theorem norm_iteratedFDeriv_two_eq_abs_laplacian_oneDim
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖iteratedFDeriv ℝ 2 u x‖ = |Δ u x| := by
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hΔ : Δ u x = iteratedFDeriv ℝ 2 u x ![e₀, e₀] := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 1) ℝ)) x]; simp [e₀]
  rw [hΔ]
  refine le_antisymm (ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v ↦ ?_) ?_
  · conv_lhs => rw [finOne_vec_eq v]
    rw [(iteratedFDeriv ℝ 2 u x).map_smul_univ (fun i ↦ v i 0) ![e₀, e₀], norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
    refine le_of_eq (congrArg (|iteratedFDeriv ℝ 2 u x ![e₀, e₀]| * ·)
      (Finset.prod_congr rfl fun i _ ↦ ?_))
    conv_rhs => rw [finOne_eq_smul_single (v i)]
    simp [norm_smul]
  · simpa [Real.norm_eq_abs, Fin.prod_univ_two, norm_single_one 0, e₀] using
      (iteratedFDeriv ℝ 2 u x).le_opNorm ![e₀, e₀]

/-- In dimension `1`, the `Lᵖ` seminorm of the Hessian coincides with the `Lᵖ` seminorm of the
Laplacian for every exponent `p ∈ [0, ∞]` and every measure `μ`. -/
theorem eLpNorm_iteratedFDeriv_two_eq_eLpNorm_laplacian_oneDim
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (p : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ (Fin 1))) :
    eLpNorm (iteratedFDeriv ℝ 2 u) p μ = eLpNorm (Δ u) p μ := by
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ℝ ![e₀, e₀]
  let M₀ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ℝ :=
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
      fun _ ↦ EuclideanSpace.proj (0 : Fin 1)
  have hΔ_eq : Δ u = L ∘ iteratedFDeriv ℝ 2 u := funext fun x ↦ by
    rw [Function.comp_apply, congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 1) ℝ)) x]; simp [L, e₀]
  have hD2_eq : iteratedFDeriv ℝ 2 u = (fun t : ℝ ↦ t • M₀) ∘ Δ u := funext fun x ↦ by
    ext v; conv_lhs => rw [finOne_vec_eq v]
    rw [(iteratedFDeriv ℝ 2 u x).map_smul_univ (fun i ↦ v i 0) ![e₀, e₀], Function.comp_apply,
      hΔ_eq, Function.comp_apply]
    simp [L, M₀, smul_eq_mul, mul_comm]
  by_cases hmeas : AEStronglyMeasurable (Δ u) μ
  · have hmeas2 : AEStronglyMeasurable (iteratedFDeriv ℝ 2 u) μ := by
      rw [hD2_eq]; exact (continuous_id.smul continuous_const).comp_aestronglyMeasurable hmeas
    refine eLpNorm_congr_norm_ae hmeas2 hmeas (Eventually.of_forall fun x ↦ ?_)
    simpa [Real.norm_eq_abs] using norm_iteratedFDeriv_two_eq_abs_laplacian_oneDim u x
  · have hmeas2 : ¬ AEStronglyMeasurable (iteratedFDeriv ℝ 2 u) μ := fun h ↦
      hmeas (by rw [hΔ_eq]; exact L.continuous.comp_aestronglyMeasurable h)
    rw [eLpNorm_of_not_aestronglyMeasurable hmeas2, eLpNorm_of_not_aestronglyMeasurable hmeas]

end OneDim

/-! ### Planar double-logarithm counterexample for `p = ∞` and `α = 0` -/

section LogLogCounterexample

/-- Regularized planar double-logarithm family
`u_ε(x) = (x₀² - x₁²) log(-log(‖x‖² + ε²))` witnessing the failure of interior `C⁰` and `W^{2,∞}`
Hessian estimates in dimension `2`. -/
def logLogFamily (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 ^ 2 - x 1 ^ 2) * Real.log (-Real.log (‖x‖ ^ 2 + ε ^ 2))

/-- Function-level unfolding equation for `PDE.logLogFamily`. -/
theorem logLogFamily_def (ε : ℝ) :
    logLogFamily ε = fun x ↦ (x 0 ^ 2 - x 1 ^ 2) * Real.log (-Real.log (‖x‖ ^ 2 + ε ^ 2)) := by
  ext x; rw [logLogFamily]

/-- Pointwise evaluation of `PDE.logLogFamily`. -/
@[simp, grind =]
theorem logLogFamily_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    logLogFamily ε x = (x 0 ^ 2 - x 1 ^ 2) * Real.log (-Real.log (‖x‖ ^ 2 + ε ^ 2)) := by
  rw [logLogFamily]

/-- Singular limit `u₀(x) = (x₀² - x₁²) log(-log(‖x‖²))` (set to `0` at the origin) whose
Laplacian extends continuously across `0` on `B(0, 1/4)` while its Hessian diverges near `0`. -/
def logLogCounterexample (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x = 0 then 0 else (x 0 ^ 2 - x 1 ^ 2) * Real.log (-Real.log (‖x‖ ^ 2))

/-- Function-level unfolding equation for `PDE.logLogCounterexample`. -/
theorem logLogCounterexample_def :
    logLogCounterexample =
      fun x ↦ if x = 0 then 0 else (x 0 ^ 2 - x 1 ^ 2) * Real.log (-Real.log (‖x‖ ^ 2)) := by
  ext x; rw [logLogCounterexample]

/-- Pointwise evaluation of `PDE.logLogCounterexample`. -/
@[simp, grind =]
theorem logLogCounterexample_apply (x : EuclideanSpace ℝ (Fin 2)) :
    logLogCounterexample x =
      if x = 0 then 0 else (x 0 ^ 2 - x 1 ^ 2) * Real.log (-Real.log (‖x‖ ^ 2)) := by
  rw [logLogCounterexample]

private lemma abs_sq_sub_sq_le_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    |x 0 ^ 2 - x 1 ^ 2| ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, abs_le]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma abs_fderiv_fderiv_le_norm_iteratedFDeriv {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (i j : Fin 2) :
    |fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      ‖iteratedFDeriv ℝ 2 u x‖ := by
  have h := (iteratedFDeriv ℝ 2 u x).le_opNorm
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  rw [iteratedFDeriv_two_apply] at h
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two, norm_single_one i,
    norm_single_one j, mul_one, Real.norm_eq_abs] using h

private lemma log_lt_neg_one_of_lt_eighth {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 8) :
    Real.log s < -1 := by
  have he : Real.exp 1 < 8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : s < Real.exp (-1) := by
    rw [Real.exp_neg]
    exact lt_trans hs (by rw [one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he)
  calc Real.log s < Real.log (Real.exp (-1)) := Real.log_lt_log hs0 h1
    _ = -1 := Real.log_exp (-1)

private lemma lt_log_neg_log_sq_of_le_exp {t A : ℝ} (ht0 : 0 < t)
    (ht : t ≤ Real.exp (-Real.exp A)) : A < Real.log (-Real.log (t ^ 2)) := by
  have hsq : t ^ 2 ≤ Real.exp (-(2 * Real.exp A)) := by
    calc t ^ 2 ≤ (Real.exp (-Real.exp A)) ^ 2 := by nlinarith
      _ = Real.exp (-(2 * Real.exp A)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h1 : 2 * Real.exp A ≤ -Real.log (t ^ 2) := by
    have := Real.log_le_log (sq_pos_of_pos ht0) hsq; rw [Real.log_exp] at this; linarith
  calc A = Real.log (Real.exp A) := (Real.log_exp A).symm
    _ < Real.log (2 * Real.exp A) :=
      Real.log_lt_log (Real.exp_pos A) (by linarith [Real.exp_pos A])
    _ ≤ Real.log (-Real.log (t ^ 2)) := Real.log_le_log (by positivity) h1

private lemma contDiffAt_log_neg_log {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log (-Real.log t)) s :=
  ((contDiffAt_id.log hs0.ne').neg).log (neg_pos.mpr (Real.log_neg hs0 hs1)).ne'

private lemma hasDerivAt_log_neg_log {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log (-Real.log t)) (1 / (s * Real.log s)) s := by
  have hlog : Real.log s < 0 := Real.log_neg hs0 hs1
  have h2 := ((Real.hasDerivAt_log hs0.ne').fun_neg).log (neg_pos.mpr hlog).ne'
  convert h2 using 1; field_simp [hs0.ne', hlog.ne]

private lemma deriv_deriv_log_neg_log {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    deriv (deriv (fun t : ℝ ↦ Real.log (-Real.log t))) s =
      -(1 / (s ^ 2 * Real.log s)) - 1 / (s ^ 2 * Real.log s ^ 2) := by
  have hlog : Real.log s < 0 := Real.log_neg hs0 hs1
  have heq : deriv (fun t : ℝ ↦ Real.log (-Real.log t)) =ᶠ[𝓝 s] fun t ↦ 1 / (t * Real.log t) := by
    filter_upwards [Ioo_mem_nhds hs0 hs1] with t ht; exact (hasDerivAt_log_neg_log ht.1 ht.2).deriv
  rw [heq.deriv_eq]
  have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log s + 1) s := by
    convert (hasDerivAt_id' s).fun_mul (Real.hasDerivAt_log hs0.ne') using 1; field_simp [hs0.ne']
  have hdiv : HasDerivAt (fun t : ℝ ↦ 1 / (t * Real.log t))
      (-(Real.log s + 1) / (s * Real.log s) ^ 2) s := by
    simpa only [one_div] using hprod.fun_inv (mul_ne_zero hs0.ne' hlog.ne)
  rw [hdiv.deriv]; field_simp [hs0.ne', hlog.ne]; ring

private lemma deriv_deriv_comp_line {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x v : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    deriv (deriv (fun t : ℝ ↦ u (x + t • v))) 0 = fderiv ℝ (fderiv ℝ u) x v v := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have hd1 : deriv (fun t : ℝ ↦ u (x + t • v)) =ᶠ[𝓝 0] fun t : ℝ ↦ fderiv ℝ u (x + t • v) v := by
    have hcont' : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
      simpa [hx0] using (hline 0).continuousAt.tendsto
    filter_upwards [hcont'.eventually hfd] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [hd1.deriv_eq]
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) (x + (0 : ℝ) • v) := by
    rw [hx0]; exact (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp2 : HasDerivAt (fderiv ℝ u ∘ fun t : ℝ ↦ x + t • v) (fderiv ℝ (fderiv ℝ u) x v) 0 := by
    simpa [hx0] using hu'.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp2).deriv

private lemma contDiff_harmonicQuad :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1 ^ 2) :=
  ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).sub
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2)

private lemma hasFDerivAt_harmonicQuad (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
        (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have h := fun i : Fin 2 ↦ show HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i ^ 2)
      ((2 * x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x by
    simpa [mul_comm, smul_smul] using
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  exact (h 0).fun_sub (h 1)

private lemma laplacian_harmonicQuad (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2) x = 0 := by
  have hP : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2) x :=
    (contDiff_harmonicQuad.of_le (by norm_num)).contDiffAt
  have hdir : ∀ v : EuclideanSpace ℝ (Fin 2),
      iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2) x ![v, v] =
        2 * v 0 ^ 2 - 2 * v 1 ^ 2 := fun v ↦ by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← deriv_deriv_comp_line hP]
    have hd1 : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ ↦ (x + s • v) 0 ^ 2 - (x + s • v) 1 ^ 2)
        (2 * (x 0 + t * v 0) * v 0 - 2 * (x 1 + t * v 1) * v 1) t := fun t ↦ by
      have h := fun i : Fin 2 ↦ show HasDerivAt (fun s : ℝ ↦ (x + s • v) i ^ 2)
          (2 * (x i + t * v i) * v i) t by
        have hlin : HasDerivAt (fun s : ℝ ↦ x i + s * v i) (v i) t := by
          simpa using ((hasDerivAt_id' t).mul_const (v i)).const_add (x i)
        simpa [mul_assoc] using hlin.fun_pow 2
      exact (h 0).fun_sub (h 1)
    rw [show deriv (fun s : ℝ ↦ (x + s • v) 0 ^ 2 - (x + s • v) 1 ^ 2) =
        fun t ↦ 2 * (x 0 + t * v 0) * v 0 - 2 * (x 1 + t * v 1) * v 1 from
      funext fun t ↦ (hd1 t).deriv]
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (x 0 + t * v 0) * v 0 - 2 * (x 1 + t * v 1) * v 1)
        (2 * v 0 ^ 2 - 2 * v 1 ^ 2) 0 := by
      have h := fun i : Fin 2 ↦ show HasDerivAt (fun t : ℝ ↦ 2 * (x i + t * v i) * v i)
          (2 * v i ^ 2) 0 by
        have hlin : HasDerivAt (fun t : ℝ ↦ x i + t * v i) (v i) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)
        convert (hlin.const_mul 2).mul_const (v i) using 1; ring
      exact (h 0).fun_sub (h 1)
    exact hd2.deriv
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ)) x]
  simp [hdir]

private lemma contDiff_norm_sq_add (c : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 + c) :=
  (contDiff_id.norm_sq ℝ).add contDiff_const

private lemma hasFDerivAt_norm_sq_add (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 + c) (2 • innerSL ℝ x) x := by
  simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fun_add (hasFDerivAt_const c x)

private lemma gradient_norm_sq_add (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 + c) x = (2 : ℝ) • x := by
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 + c) ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]; convert hasFDerivAt_norm_sq_add c x using 1; ext v; simp
  exact hg.gradient

private lemma laplacian_norm_sq_add (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 + c) x = 4 := by
  have hρ : ContDiff ℝ 2 (fun t : ℝ ↦ t + c) := contDiff_id.add contDiff_const
  have h := hρ.laplacian_comp_norm_sq x
  have hd1 : deriv (fun t : ℝ ↦ t + c) = fun _ ↦ (1 : ℝ) :=
    funext fun t ↦ ((hasDerivAt_id' t).add_const c).deriv
  rw [hd1, deriv_const, finrank_euclideanSpace_fin] at h; norm_num at h; exact h

private lemma contDiffAt_logLogFamily_of_pos_of_lt_one {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hs0 : 0 < ‖x‖ ^ 2 + ε ^ 2) (hs1 : ‖x‖ ^ 2 + ε ^ 2 < 1) :
    ContDiffAt ℝ ∞ (logLogFamily ε) x := by
  rw [logLogFamily_def]
  have hcomp : ContDiffAt ℝ ∞ ((fun t : ℝ ↦ Real.log (-Real.log t)) ∘
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 + ε ^ 2)) x :=
    (contDiffAt_log_neg_log hs0 hs1).comp x (contDiff_norm_sq_add (ε ^ 2)).contDiffAt
  exact contDiff_harmonicQuad.contDiffAt.mul hcomp

private lemma laplacian_logLogFamily_of_pos_of_lt_one {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hs0 : 0 < ‖x‖ ^ 2 + ε ^ 2) (hs1 : ‖x‖ ^ 2 + ε ^ 2 < 1) :
    Δ (logLogFamily ε) x =
      (x 0 ^ 2 - x 1 ^ 2) *
        (12 / ((‖x‖ ^ 2 + ε ^ 2) * Real.log (‖x‖ ^ 2 + ε ^ 2)) -
          4 * ‖x‖ ^ 2 / ((‖x‖ ^ 2 + ε ^ 2) ^ 2 * Real.log (‖x‖ ^ 2 + ε ^ 2)) -
          4 * ‖x‖ ^ 2 / ((‖x‖ ^ 2 + ε ^ 2) ^ 2 * Real.log (‖x‖ ^ 2 + ε ^ 2) ^ 2)) := by
  set F : ℝ → ℝ := fun t ↦ Real.log (-Real.log t)
  set q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 + ε ^ 2
  set P : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 - y 1 ^ 2
  set s := ‖x‖ ^ 2 + ε ^ 2; set L := Real.log s
  have hF2 : ContDiffAt ℝ 2 F (q x) := (contDiffAt_log_neg_log hs0 hs1).of_le (by norm_num)
  have hq2 : ContDiffAt ℝ 2 q x := ((contDiff_norm_sq_add (ε ^ 2)).of_le (by norm_num)).contDiffAt
  have hP2 : ContDiffAt ℝ 2 P x := (contDiff_harmonicQuad.of_le (by norm_num)).contDiffAt
  have hΔg : Δ (F ∘ q) x =
      4 / (s * L) - 4 * ‖x‖ ^ 2 / (s ^ 2 * L) - 4 * ‖x‖ ^ 2 / (s ^ 2 * L ^ 2) := by
    rw [hF2.laplacian_comp hq2, gradient_norm_sq_add, laplacian_norm_sq_add,
      (hasDerivAt_log_neg_log hs0 hs1).deriv, deriv_deriv_log_neg_log hs0 hs1,
      norm_smul, Real.norm_ofNat, mul_pow]; ring
  have hgradg : ∇ (F ∘ q) x = (1 / (s * L)) • ((2 : ℝ) • x) := by
    have hdg := (hasDerivAt_log_neg_log hs0 hs1).comp_hasFDerivAt x
      (hasFDerivAt_norm_sq_add (ε ^ 2) x)
    have hgrad : HasGradientAt (F ∘ q) ((1 / (s * L)) • ((2 : ℝ) • x)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]; convert hdg using 1; ext v; simp [L]
    exact hgrad.gradient
  have hinner : ⟪∇ P x, ∇ (F ∘ q) x⟫_ℝ = 4 * (x 0 ^ 2 - x 1 ^ 2) / (s * L) := by
    rw [hgradg, inner_gradient_left, (hasFDerivAt_harmonicQuad x).fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    change 2 * x 0 * ((1 / (s * L)) * (2 * x 0)) - 2 * x 1 * ((1 / (s * L)) * (2 * x 1)) = _
    ring
  rw [logLogFamily_def]
  change Δ (fun y ↦ P y * (F ∘ q) y) x = _
  rw [hP2.laplacian_fun_mul (hF2.comp x hq2), hΔg, hinner, laplacian_harmonicQuad, mul_zero,
    add_zero]; ring

private lemma abs_laplacian_logLogFamily_le {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hs0 : 0 < ‖x‖ ^ 2 + ε ^ 2) (hs8 : ‖x‖ ^ 2 + ε ^ 2 < 1 / 8) :
    |Δ (logLogFamily ε) x| ≤ 20 / (-Real.log (‖x‖ ^ 2 + ε ^ 2)) := by
  set s := ‖x‖ ^ 2 + ε ^ 2; set L := Real.log s
  have hL : L < -1 := log_lt_neg_one_of_lt_eighth hs0 hs8
  have hnegL0 : 0 < -L := by linarith
  have hnx : ‖x‖ ^ 2 ≤ s := le_add_of_nonneg_right (sq_nonneg ε)
  have hP : |x 0 ^ 2 - x 1 ^ 2| ≤ s := (abs_sq_sub_sq_le_norm_sq x).trans hnx
  rw [laplacian_logLogFamily_of_pos_of_lt_one hs0 (lt_trans hs8 (by norm_num)), abs_mul]
  have h1 : |12 / (s * L)| = 12 / (s * (-L)) := by
    rw [abs_div, abs_of_pos (by norm_num), abs_mul, abs_of_pos hs0, abs_of_neg (by linarith)]
  have h2 : |4 * ‖x‖ ^ 2 / (s ^ 2 * L)| = 4 * ‖x‖ ^ 2 / (s ^ 2 * (-L)) := by
    rw [abs_div, abs_of_nonneg (by positivity), abs_mul, abs_of_pos (sq_pos_of_pos hs0),
      abs_of_neg (by linarith)]
  have h3 : |4 * ‖x‖ ^ 2 / (s ^ 2 * L ^ 2)| = 4 * ‖x‖ ^ 2 / (s ^ 2 * (-L) ^ 2) := by
    rw [abs_div, abs_of_nonneg (by positivity), abs_mul, abs_of_pos (sq_pos_of_pos hs0),
      abs_of_pos (sq_pos_of_neg (by linarith)), neg_sq]
  have htri : |12 / (s * L) - 4 * ‖x‖ ^ 2 / (s ^ 2 * L) - 4 * ‖x‖ ^ 2 / (s ^ 2 * L ^ 2)| ≤
      12 / (s * (-L)) + 4 * ‖x‖ ^ 2 / (s ^ 2 * (-L)) + 4 * ‖x‖ ^ 2 / (s ^ 2 * (-L) ^ 2) := by
    rw [← h1, ← h2, ← h3]; exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
  have hdiv : ‖x‖ ^ 2 / s ≤ 1 := (div_le_one hs0).mpr hnx
  have hsq : -L ≤ (-L) ^ 2 := by nlinarith
  have ht1 : s * (12 / (s * (-L))) = 12 / (-L) := by field_simp [hs0.ne', hnegL0.ne']
  have ht2 : s * (4 * ‖x‖ ^ 2 / (s ^ 2 * (-L))) ≤ 4 / (-L) := by
    rw [show s * (4 * ‖x‖ ^ 2 / (s ^ 2 * (-L))) = 4 * (‖x‖ ^ 2 / s) / (-L) by
      field_simp [hs0.ne', hnegL0.ne']]
    calc _ ≤ 4 * 1 / (-L) := by gcongr
      _ = 4 / (-L) := by ring
  have ht3 : s * (4 * ‖x‖ ^ 2 / (s ^ 2 * (-L) ^ 2)) ≤ 4 / (-L) := by
    rw [show s * (4 * ‖x‖ ^ 2 / (s ^ 2 * (-L) ^ 2)) = 4 * (‖x‖ ^ 2 / s) / (-L) ^ 2 by
      field_simp [hs0.ne', hnegL0.ne']]
    calc _ ≤ 4 * 1 / (-L) ^ 2 := by gcongr
      _ = 4 / (-L) ^ 2 := by ring
      _ ≤ 4 / (-L) := by gcongr
  have hsum : 12 / (-L) + 4 / (-L) + 4 / (-L) = 20 / (-L) := by ring
  calc _ ≤ s * (12 / (s * (-L)) + 4 * ‖x‖ ^ 2 / (s ^ 2 * (-L)) +
          4 * ‖x‖ ^ 2 / (s ^ 2 * (-L) ^ 2)) := mul_le_mul hP htri (abs_nonneg _) hs0.le
    _ = s * (12 / (s * (-L))) + s * (4 * ‖x‖ ^ 2 / (s ^ 2 * (-L))) +
          s * (4 * ‖x‖ ^ 2 / (s ^ 2 * (-L) ^ 2)) := by ring
    _ ≤ 20 / (-L) := by linarith

private lemma deriv_deriv_logLog_axis {ε t : ℝ} (hs0 : 0 < t ^ 2 + ε ^ 2)
    (hs1 : t ^ 2 + ε ^ 2 < 1) :
    deriv (deriv (fun s : ℝ ↦ (t + s) ^ 2 * Real.log (-Real.log ((t + s) ^ 2 + ε ^ 2)))) 0 =
      2 * Real.log (-Real.log (t ^ 2 + ε ^ 2)) +
        10 * t ^ 2 / ((t ^ 2 + ε ^ 2) * Real.log (t ^ 2 + ε ^ 2)) -
        4 * t ^ 4 / ((t ^ 2 + ε ^ 2) ^ 2 * Real.log (t ^ 2 + ε ^ 2)) -
        4 * t ^ 4 / ((t ^ 2 + ε ^ 2) ^ 2 * Real.log (t ^ 2 + ε ^ 2) ^ 2) := by
  have hopen : {s : ℝ | (t + s) ^ 2 + ε ^ 2 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun s : ℝ ↦ (t + s) ^ 2 + ε ^ 2)).mem_nhds
      (by simpa using ⟨hs0, hs1⟩)
  have hd1 : deriv (fun s : ℝ ↦ (t + s) ^ 2 * Real.log (-Real.log ((t + s) ^ 2 + ε ^ 2))) =ᶠ[𝓝 0]
      fun s : ℝ ↦ 2 * (t + s) * Real.log (-Real.log ((t + s) ^ 2 + ε ^ 2)) +
        2 * (t + s) ^ 3 / (((t + s) ^ 2 + ε ^ 2) * Real.log ((t + s) ^ 2 + ε ^ 2)) := by
    filter_upwards [hopen] with s hs
    have hsq : HasDerivAt (fun r : ℝ ↦ (t + r) ^ 2) (2 * (t + s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_add t).fun_pow 2
    have hmul := (hsq.fun_mul
      ((hasDerivAt_log_neg_log hs.1 hs.2).comp s (hsq.add_const (ε ^ 2)))).deriv
    dsimp only [Function.comp_apply] at hmul; rw [hmul]; ring
  rw [hd1.deriv_eq]
  have hlog_ne : Real.log (t ^ 2 + ε ^ 2) ≠ 0 := (Real.log_neg hs0 hs1).ne
  have hq0 : HasDerivAt (fun r : ℝ ↦ (t + r) ^ 2 + ε ^ 2) (2 * t) 0 := by
    simpa [mul_comm] using (((hasDerivAt_id' (0 : ℝ)).const_add t).fun_pow 2).add_const (ε ^ 2)
  have hF0 : HasDerivAt (fun r : ℝ ↦ Real.log (-Real.log ((t + r) ^ 2 + ε ^ 2)))
      (1 / ((t ^ 2 + ε ^ 2) * Real.log (t ^ 2 + ε ^ 2)) * (2 * t)) 0 := by
    have h : HasDerivAt (fun u : ℝ ↦ Real.log (-Real.log u))
        (1 / ((t ^ 2 + ε ^ 2) * Real.log (t ^ 2 + ε ^ 2))) ((t + 0) ^ 2 + ε ^ 2) := by
      simpa using hasDerivAt_log_neg_log hs0 hs1
    exact h.comp 0 hq0
  have hlin : HasDerivAt (fun r : ℝ ↦ 2 * (t + r)) 2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add t).const_mul 2
  have hnum : HasDerivAt (fun r : ℝ ↦ 2 * (t + r) ^ 3) (6 * t ^ 2) 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).const_add t).fun_pow 3).const_mul 2 using 1; ring
  have hL0 : HasDerivAt (fun r : ℝ ↦ Real.log ((t + r) ^ 2 + ε ^ 2))
      ((t ^ 2 + ε ^ 2)⁻¹ * (2 * t)) 0 := by
    have h : HasDerivAt Real.log (t ^ 2 + ε ^ 2)⁻¹ ((t + 0) ^ 2 + ε ^ 2) := by
      simpa using Real.hasDerivAt_log hs0.ne'
    exact h.comp 0 hq0
  have hden_ne : ((t + 0) ^ 2 + ε ^ 2) * Real.log ((t + 0) ^ 2 + ε ^ 2) ≠ 0 := by
    simpa using mul_ne_zero hs0.ne' hlog_ne
  rw [((hlin.fun_mul hF0).fun_add (hnum.fun_div (hq0.fun_mul hL0) hden_ne)).deriv]
  simp only [add_zero, inv_eq_one_div]; field_simp [hs0.ne', hlog_ne]; ring

/-- For `0 < ε < 1/4`, the regularized double-logarithm function `logLogFamily ε` is smooth on
`B(0, 1/4)`. -/
theorem contDiffOn_logLogFamily {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 4) :
    ContDiffOn ℝ ∞ (logLogFamily ε) (ball 0 (1 / 4)) := fun x hx ↦ by
  rw [mem_ball_zero_iff] at hx
  exact (contDiffAt_logLogFamily_of_pos_of_lt_one (by positivity)
    (by nlinarith [norm_nonneg x])).contDiffWithinAt

/-- Explicit Laplacian formula for `logLogFamily ε` on `B(0, 1/4)` when `0 < ε < 1/4`. -/
theorem laplacian_logLogFamily {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 4)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball 0 (1 / 4)) :
    Δ (logLogFamily ε) x =
      (x 0 ^ 2 - x 1 ^ 2) *
        (12 / ((‖x‖ ^ 2 + ε ^ 2) * Real.log (‖x‖ ^ 2 + ε ^ 2)) -
          4 * ‖x‖ ^ 2 / ((‖x‖ ^ 2 + ε ^ 2) ^ 2 * Real.log (‖x‖ ^ 2 + ε ^ 2)) -
          4 * ‖x‖ ^ 2 / ((‖x‖ ^ 2 + ε ^ 2) ^ 2 * Real.log (‖x‖ ^ 2 + ε ^ 2) ^ 2)) := by
  rw [mem_ball_zero_iff] at hx
  exact laplacian_logLogFamily_of_pos_of_lt_one (by positivity) (by nlinarith [norm_nonneg x])

/-- Both `logLogFamily ε` and its Laplacian are uniformly bounded on `B(0, 1/4)` independently of
`ε ∈ (0, 1/4)`. -/
theorem exists_uniform_sup_bound_logLogFamily :
    ∃ M > 0, ∀ ε, 0 < ε → ε < 1 / 4 →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        |logLogFamily ε x| ≤ M ∧ |Δ (logLogFamily ε) x| ≤ M := by
  refine ⟨20, by norm_num, fun ε hε0 hε x hx ↦ ?_⟩
  rw [mem_ball_zero_iff] at hx
  set s := ‖x‖ ^ 2 + ε ^ 2
  have hs0 : 0 < s := by positivity
  have hs8 : s < 1 / 8 := by nlinarith [norm_nonneg x]
  have hnegL : 1 < -Real.log s := by linarith [log_lt_neg_one_of_lt_eighth hs0 hs8]
  have hlogpos : 0 < Real.log (-Real.log s) := Real.log_pos hnegL
  constructor
  · rw [logLogFamily_apply, abs_mul, abs_of_pos hlogpos]
    have hP : |x 0 ^ 2 - x 1 ^ 2| ≤ s :=
      (abs_sq_sub_sq_le_norm_sq x).trans (le_add_of_nonneg_right (sq_nonneg ε))
    have hlog1 : Real.log (-Real.log s) ≤ -Real.log s := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < -Real.log s)]
    have hlog2 : -Real.log s ≤ s⁻¹ := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0); rw [Real.log_inv] at this; linarith
    calc _ ≤ s * Real.log (-Real.log s) := mul_le_mul_of_nonneg_right hP hlogpos.le
      _ ≤ s * (-Real.log s) := mul_le_mul_of_nonneg_left hlog1 hs0.le
      _ ≤ s * s⁻¹ := mul_le_mul_of_nonneg_left hlog2 hs0.le
      _ = 1 := mul_inv_cancel₀ hs0.ne'
      _ ≤ 20 := by norm_num
  · calc |Δ (logLogFamily ε) x| ≤ 20 / (-Real.log s) := abs_laplacian_logLogFamily_le hs0 hs8
      _ ≤ 20 / 1 := by gcongr
      _ = 20 := by norm_num

/-- Exact second directional derivative `∂₀² (logLogFamily ε)(0) = 2 log(-log(ε²))` at the origin
for `0 < ε < 1/4`. -/
theorem fderiv_fderiv_logLogFamily_zero {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 4) :
    fderiv ℝ (fderiv ℝ (logLogFamily ε)) 0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      2 * Real.log (-Real.log (ε ^ 2)) := by
  have hu2 : ContDiffAt ℝ 2 (logLogFamily ε) 0 :=
    ((contDiffOn_logLogFamily hε0 hε).of_le (by norm_num)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
  rw [← deriv_deriv_comp_line hu2]
  have hslice : (fun s : ℝ ↦ logLogFamily ε (0 + s • EuclideanSpace.single 0 1)) =
      fun s : ℝ ↦ (0 + s) ^ 2 * Real.log (-Real.log ((0 + s) ^ 2 + ε ^ 2)) := funext fun s ↦ by
    rw [zero_add, zero_add, logLogFamily_apply, norm_smul, Real.norm_eq_abs, norm_single_one 0,
      mul_one, sq_abs]; simp
  rw [hslice, deriv_deriv_logLog_axis (by positivity) (by nlinarith)]; simp

/-- Failure of the `C⁰ → C²` ($\alpha = 0$) interior Hessian estimate in dimension `2`: no
constant `C` bounds `‖D²u‖` on `B(0, 1/8)` in terms of `sup |Δu| + sup |u|` on `B(0, 1/4)`. -/
theorem not_exists_c0_hessian_estimate_planar :
    ¬ ∃ C : ℝ, ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (M_f M_0 : ℝ),
      ContDiffOn ℝ 2 u (ball 0 (1 / 4)) →
      (∀ x ∈ ball 0 (1 / 4), |Δ u x| ≤ M_f) →
      (∀ x ∈ ball 0 (1 / 4), |u x| ≤ M_0) →
      ∀ x ∈ ball 0 (1 / 8), ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M_f + M_0) := by
  rintro ⟨C, hC⟩
  obtain ⟨M, _, hbound⟩ := exists_uniform_sup_bound_logLogFamily
  set A : ℝ := max (C * (M + M)) 0 + 1
  set ε : ℝ := min (1 / 8) (Real.exp (-Real.exp A))
  have hε0 : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε4 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hest := hC (logLogFamily ε) M M ((contDiffOn_logLogFamily hε0 hε4).of_le (by norm_num))
    (fun x hx ↦ (hbound ε hε0 hε4 x hx).2) (fun x hx ↦ (hbound ε hε0 hε4 x hx).1)
    0 (mem_ball_self (by norm_num))
  have hlower : 2 * Real.log (-Real.log (ε ^ 2)) ≤ ‖iteratedFDeriv ℝ 2 (logLogFamily ε) 0‖ := by
    have h := abs_fderiv_fderiv_le_norm_iteratedFDeriv (u := logLogFamily ε) (x := 0) 0 0
    rw [fderiv_fderiv_logLogFamily_zero hε0 hε4] at h; exact (le_abs_self _).trans h
  have hlog2 := lt_log_neg_log_sq_of_le_exp hε0 (min_le_right _ _)
  have hA : C * (M + M) < A := by dsimp only [A]; linarith [le_max_left (C * (M + M)) 0]
  have hA0 : 0 < A := by dsimp only [A]; linarith [le_max_right (C * (M + M)) 0]
  linarith

/-- Failure of the `W^{2,∞}` (`p = ∞`) Calderón–Zygmund estimate in dimension `2`: no finite
constant `C : ℝ≥0` bounds `‖D²u‖_{L^∞(B(0, 1/8))}` by
`C (‖Δu‖_{L^∞(B(0, 1/4))} + ‖u‖_{L^∞(B(0, 1/4))})` for `C²` functions on `B(0, 1/4)`. -/
theorem not_exists_w2infty_calderonZygmund_estimate :
    ¬ ∃ C : ℝ≥0, ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 (1 / 4)) →
      eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ (volume.restrict (ball 0 (1 / 8))) ≤
        (C : ℝ≥0∞) * (eLpNorm (Δ u) ⊤ (volume.restrict (ball 0 (1 / 4))) +
          eLpNorm u ⊤ (volume.restrict (ball 0 (1 / 4)))) := by
  rintro ⟨C, hC⟩
  refine not_exists_c0_hessian_estimate_planar ⟨(C : ℝ), fun u M_f M_0 hu hMf hM0 x hx ↦ ?_⟩
  have hMf0 : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0 (mem_ball_self (by norm_num)))
  have hM00 : 0 ≤ M_0 := (abs_nonneg _).trans (hM0 0 (mem_ball_self (by norm_num)))
  have hD2_cont : ContinuousOn (iteratedFDeriv ℝ 2 u) (ball 0 (1 / 8)) := fun y hy ↦
    ((hu.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by norm_num) hy))).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  have hΔ_le : eLpNorm (Δ u) ⊤ (volume.restrict (ball 0 (1 / 4))) ≤ ENNReal.ofReal M_f := by
    rw [eLpNorm_exponent_top
      ((hu.continuousOn_laplacian isOpen_ball).aestronglyMeasurable measurableSet_ball)]
    exact eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
      simpa [Real.norm_eq_abs] using hMf y hy)
  have hu_le : eLpNorm u ⊤ (volume.restrict (ball 0 (1 / 4))) ≤ ENNReal.ofReal M_0 := by
    rw [eLpNorm_exponent_top (hu.continuousOn.aestronglyMeasurable measurableSet_ball)]
    exact eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
      simpa [Real.norm_eq_abs] using hM0 y hy)
  have hbound_top : eLpNormEssSup (iteratedFDeriv ℝ 2 u) (volume.restrict (ball 0 (1 / 8))) ≤
      ENNReal.ofReal ((C : ℝ) * (M_f + M_0)) := by
    rw [← eLpNorm_exponent_top (hD2_cont.aestronglyMeasurable measurableSet_ball)]
    calc _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal M_f + ENNReal.ofReal M_0) := (hC u hu).trans (by gcongr)
      _ = ENNReal.ofReal ((C : ℝ) * (M_f + M_0)) := by
          rw [← ENNReal.ofReal_add hMf0 hM00, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul C.coe_nonneg]
  have hae : ∀ᵐ y ∂(volume.restrict (ball 0 (1 / 8))),
      ‖iteratedFDeriv ℝ 2 u y‖ ≤ (C : ℝ) * (M_f + M_0) := by
    filter_upwards [ae_le_eLpNormEssSup (f := iteratedFDeriv ℝ 2 u)] with y hy
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (add_nonneg hMf0 hM00))).mp
      (by rw [ofReal_norm]; exact hy.trans hbound_top)
  by_contra hlt; push Not at hlt
  have hpos := (hD2_cont.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi).measure_pos volume
    ⟨x, hx, hlt⟩
  have hmem : volume ({y | ¬ ‖iteratedFDeriv ℝ 2 u y‖ ≤ (C : ℝ) * (M_f + M_0)} ∩
      ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 8)) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_ball]; simpa [ae_iff] using hae
  have hsub : {y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 8) |
      (C : ℝ) * (M_f + M_0) < ‖iteratedFDeriv ℝ 2 u y‖} ⊆
      {y | ¬ ‖iteratedFDeriv ℝ 2 u y‖ ≤ (C : ℝ) * (M_f + M_0)} ∩
        ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 8) := fun y hy ↦ ⟨not_le.mpr hy.2, hy.1⟩
  exact hpos.ne' (measure_mono_null hsub hmem)

private lemma logLogCounterexample_eventuallyEq_nhds {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    logLogCounterexample =ᶠ[𝓝 x] logLogFamily 0 := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  simp [logLogCounterexample_apply, logLogFamily_apply, hy]

private lemma contDiffOn_logLogCounterexample :
    ContDiffOn ℝ 2 logLogCounterexample (ball 0 (1 / 4) \ {0}) := fun x ⟨hx, hx0⟩ ↦ by
  rw [mem_ball_zero_iff] at hx
  have hs0 : 0 < ‖x‖ ^ 2 + (0 : ℝ) ^ 2 := by simpa using sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have h0 : ContDiffAt ℝ 2 (logLogFamily 0) x :=
    (contDiffAt_logLogFamily_of_pos_of_lt_one hs0
      (by nlinarith [norm_nonneg x])).of_le (by norm_num)
  exact (h0.congr_of_eventuallyEq (logLogCounterexample_eventuallyEq_nhds hx0)).contDiffWithinAt

/-- The single function `logLogCounterexample` is `C²` on `B(0, 1/4) \ {0}`, has a Laplacian
extending continuously (with value `0` at the origin) to all of `B(0, 1/4)`, has unbounded Hessian
in every punctured neighborhood of `0`, and fails to be `C²` at the origin. -/
theorem continuousOn_laplacian_logLogCounterexample_and_unbounded_hessian :
    ContDiffOn ℝ 2 logLogCounterexample (ball 0 (1 / 4) \ {0}) ∧
      ContinuousOn (fun x ↦ if x = 0 then 0 else Δ logLogCounterexample x) (ball 0 (1 / 4)) ∧
      (∀ r > 0, ∀ M : ℝ, ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (min r (1 / 4)) \ {0},
        M < ‖iteratedFDeriv ℝ 2 logLogCounterexample x‖) ∧
      ¬ ContDiffAt ℝ 2 logLogCounterexample 0 := by
  have hC2 := contDiffOn_logLogCounterexample
  have hopen_punc : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) \ {0}) :=
    isOpen_ball.sdiff isClosed_singleton
  have hCont : ContinuousOn (fun x ↦ if x = 0 then 0 else Δ logLogCounterexample x)
      (ball 0 (1 / 4)) := fun x hx ↦ by
    by_cases hx0 : x = 0
    · subst hx0
      refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun δ hδ ↦
        ⟨min (1 / 4) (Real.exp (-(10 / δ + 1))), lt_min (by norm_num) (Real.exp_pos _),
          fun y hy ↦ ?_⟩)
      simp only [ite_true, dist_zero_right, Real.norm_eq_abs] at hy ⊢
      by_cases hy0 : y = 0
      · simp [hy0, hδ]
      · simp only [hy0, ite_false]
        rw [(laplacian_congr_nhds (logLogCounterexample_eventuallyEq_nhds hy0)).eq_of_nhds]
        have hy4 : ‖y‖ < 1 / 4 := lt_of_lt_of_le hy (min_le_left _ _)
        have hyexp : ‖y‖ < Real.exp (-(10 / δ + 1)) := lt_of_lt_of_le hy (min_le_right _ _)
        have hs0 : 0 < ‖y‖ ^ 2 + (0 : ℝ) ^ 2 := by simpa using sq_pos_of_pos (norm_pos_iff.mpr hy0)
        have hlog : 20 / δ < -Real.log (‖y‖ ^ 2 + (0 : ℝ) ^ 2) := by
          have hsq : ‖y‖ ^ 2 < Real.exp (-(20 / δ + 2)) := by
            calc ‖y‖ ^ 2 < (Real.exp (-(10 / δ + 1))) ^ 2 := by nlinarith [norm_nonneg y]
              _ = Real.exp (-(20 / δ + 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          have hl := Real.log_lt_log (by simpa using hs0) hsq
          rw [Real.log_exp] at hl; simp only [sq, mul_zero, add_zero] at hl ⊢; linarith
        have hnegL : 0 < -Real.log (‖y‖ ^ 2 + (0 : ℝ) ^ 2) := lt_trans (by positivity) hlog
        calc |Δ (logLogFamily 0) y| ≤ 20 / (-Real.log (‖y‖ ^ 2 + (0 : ℝ) ^ 2)) :=
              abs_laplacian_logLogFamily_le hs0 (by nlinarith [norm_nonneg y])
          _ < 20 / (20 / δ) := by gcongr
          _ = δ := by field_simp [hδ.ne']
    · have hcont_ne := (hC2.continuousOn_laplacian hopen_punc).continuousAt
        (hopen_punc.mem_nhds ⟨hx, hx0⟩)
      have heq_Δ : (fun y ↦ if y = 0 then 0 else Δ logLogCounterexample y) =ᶠ[𝓝 x]
          Δ logLogCounterexample := by
        filter_upwards [isOpen_ne.mem_nhds hx0] with y hy; simp [hy]
      exact (hcont_ne.congr heq_Δ.symm).continuousWithinAt
  have hunbdd : ∀ r > 0, ∀ M : ℝ,
      ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (min r (1 / 4)) \ {0},
        M < ‖iteratedFDeriv ℝ 2 logLogCounterexample x‖ := fun r hr M ↦ by
    set A : ℝ := max M 0 + 6
    set t : ℝ := min (min r (1 / 4) / 2) (Real.exp (-Real.exp A))
    have ht0 : 0 < t := lt_min (by positivity) (Real.exp_pos _)
    have ht_lt : t < min r (1 / 4) :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self (lt_min hr (by norm_num)))
    have ht4 : t < 1 / 4 := lt_of_lt_of_le ht_lt (min_le_right _ _)
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := norm_single_one 0
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by have h0 : ‖e₀‖ = 0 := by simp [h];; linarith
    have hx_norm : ‖t • e₀‖ = t := by simp [norm_smul, he₀, abs_of_pos ht0]
    have hx0 : t • e₀ ≠ 0 := smul_ne_zero ht0.ne' he₀_ne
    refine ⟨t • e₀, ⟨by rw [mem_ball_zero_iff, hx_norm]; exact ht_lt, hx0⟩, ?_⟩
    have hux : ContDiffAt ℝ 2 logLogCounterexample (t • e₀) :=
      hC2.contDiffAt (hopen_punc.mem_nhds ⟨by rw [mem_ball_zero_iff, hx_norm]; exact ht4, hx0⟩)
    have hslice_eq : (fun s : ℝ ↦ logLogCounterexample (t • e₀ + s • e₀)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ (t + s) ^ 2 * Real.log (-Real.log ((t + s) ^ 2 + (0 : ℝ) ^ 2)) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ht0) ht0] with s hs
      have hts : 0 < t + s := by linarith [hs.1]
      rw [← add_smul, logLogCounterexample_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (smul_ne_zero hts.ne' he₀_ne h)),
        norm_smul, Real.norm_of_nonneg hts.le, he₀, mul_one]; simp [e₀]
    have hd1_eq : deriv (fun s : ℝ ↦ logLogCounterexample (t • e₀ + s • e₀)) =ᶠ[𝓝 0]
        deriv (fun s : ℝ ↦ (t + s) ^ 2 * Real.log (-Real.log ((t + s) ^ 2 + (0 : ℝ) ^ 2))) :=
      hslice_eq.eventuallyEq_nhds.mono fun _ hy ↦ hy.deriv_eq
    have hhess : fderiv ℝ (fderiv ℝ logLogCounterexample) (t • e₀) e₀ e₀ =
        2 * Real.log (-Real.log (t ^ 2)) + 6 / Real.log (t ^ 2) - 4 / Real.log (t ^ 2) ^ 2 := by
      rw [← deriv_deriv_comp_line hux, hd1_eq.deriv_eq,
        deriv_deriv_logLog_axis (by positivity) (by nlinarith)]
      have hlog_ne : Real.log (t ^ 2) ≠ 0 := (Real.log_neg (sq_pos_of_pos ht0) (by nlinarith)).ne
      simp only [sq, mul_zero, add_zero]; field_simp [ht0.ne', hlog_ne]; ring
    have hlog_lt : Real.log (t ^ 2) < -1 :=
      log_lt_neg_one_of_lt_eighth (sq_pos_of_pos ht0) (by nlinarith)
    have herr1 : -6 ≤ 6 / Real.log (t ^ 2) := by
      have : 6 / (-Real.log (t ^ 2)) ≤ 6 := by
        calc 6 / (-Real.log (t ^ 2)) ≤ 6 / 1 := by gcongr; linarith
          _ = 6 := by norm_num
      rw [show 6 / Real.log (t ^ 2) = -(6 / (-Real.log (t ^ 2))) by field_simp [hlog_lt.ne]]
      linarith
    have herr2 : 4 / Real.log (t ^ 2) ^ 2 ≤ 4 := by
      have : 1 ≤ Real.log (t ^ 2) ^ 2 := by nlinarith
      calc 4 / Real.log (t ^ 2) ^ 2 ≤ 4 / 1 := by gcongr
        _ = 4 := by norm_num
    have hlog_big := lt_log_neg_log_sq_of_le_exp ht0 (min_le_right _ _)
    have hnorm_ge : fderiv ℝ (fderiv ℝ logLogCounterexample) (t • e₀) e₀ e₀ ≤
        ‖iteratedFDeriv ℝ 2 logLogCounterexample (t • e₀)‖ :=
      (le_abs_self _).trans (abs_fderiv_fderiv_le_norm_iteratedFDeriv 0 0)
    have hA_ge : M + 6 ≤ A := by dsimp only [A]; linarith [le_max_left M 0]
    have hA0 : 6 ≤ A := by dsimp only [A]; linarith [le_max_right M 0]
    linarith
  have hnotC2 : ¬ ContDiffAt ℝ 2 logLogCounterexample 0 := fun h0 ↦ by
    obtain ⟨r, hr, hball⟩ :=
      Metric.continuousAt_iff.mp (h0.continuousAt_iteratedFDeriv le_rfl) 1 one_pos
    obtain ⟨x, ⟨hx, _⟩, hbig⟩ := hunbdd r hr (‖iteratedFDeriv ℝ 2 logLogCounterexample 0‖ + 1)
    have hdist := hball (show dist x 0 < r from
      lt_of_lt_of_le (by simpa [dist_zero_right] using mem_ball_zero_iff.mp hx) (min_le_left _ _))
    have hle := norm_sub_norm_le (iteratedFDeriv ℝ 2 logLogCounterexample x)
      (iteratedFDeriv ℝ 2 logLogCounterexample 0)
    rw [← dist_eq_norm] at hle; linarith
  exact ⟨hC2, hCont, hunbdd, hnotC2⟩

end LogLogCounterexample

/-! ### Planar regularized logarithm counterexample for `p = 1` -/

section LogRegCounterexample

/-- Regularized planar logarithmic fundamental solution
`v_ε(x) = log(‖x‖² + ε²)` witnessing the failure of the `W^{2,1}` Calderón–Zygmund estimate in
dimension `2`. -/
def logRegFamily (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (‖x‖ ^ 2 + ε ^ 2)

/-- Function-level unfolding equation for `PDE.logRegFamily`. -/
theorem logRegFamily_def (ε : ℝ) :
    logRegFamily ε = fun x ↦ Real.log (‖x‖ ^ 2 + ε ^ 2) := by
  ext x; rw [logRegFamily]

/-- Pointwise evaluation of `PDE.logRegFamily`. -/
@[simp, grind =]
theorem logRegFamily_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    logRegFamily ε x = Real.log (‖x‖ ^ 2 + ε ^ 2) := by
  rw [logRegFamily]

/-- For `0 < ε`, the regularized logarithmic function `logRegFamily ε` is smooth on `ℝ²`. -/
theorem contDiff_logRegFamily {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (logRegFamily ε) := by
  rw [logRegFamily_def]
  exact (contDiff_norm_sq_add (ε ^ 2)).log fun x ↦ (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + ε ^ 2).ne'

/-- Exact Laplacian formula `Δ (logRegFamily ε)(x) = 4 ε² / (‖x‖² + ε²)²` on `ℝ²` for `0 < ε`. -/
theorem laplacian_logRegFamily {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (logRegFamily ε) x = 4 * ε ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
  set q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 + ε ^ 2
  have hs0 : 0 < q x := by dsimp only [q]; positivity
  have hF : ContDiffAt ℝ 2 Real.log (q x) :=
    (contDiffAt_id.log hs0.ne' : ContDiffAt ℝ ∞ Real.log (q x)).of_le (by norm_num)
  have hq : ContDiffAt ℝ 2 q x := ((contDiff_norm_sq_add (ε ^ 2)).of_le (by norm_num)).contDiffAt
  have hd2 : deriv (deriv Real.log) (q x) = -(q x ^ 2)⁻¹ := by
    have heq : deriv Real.log =ᶠ[𝓝 (q x)] Inv.inv := by
      filter_upwards [Ioi_mem_nhds hs0] with t ht; exact (Real.hasDerivAt_log ht.ne').deriv
    rw [heq.deriv_eq, (hasDerivAt_inv hs0.ne').deriv]
  rw [logRegFamily_def]
  change Δ (Real.log ∘ q) x = _
  rw [hF.laplacian_comp hq, (Real.hasDerivAt_log hs0.ne').deriv, hd2, gradient_norm_sq_add,
    laplacian_norm_sq_add, norm_smul, Real.norm_ofNat, mul_pow]
  dsimp only [q]; field_simp [hs0.ne']; ring

private def planarMeasurableEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_planarMeasurableEquiv :
    MeasurePreserving planarMeasurableEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma planarMeasurableEquiv_symm_norm_sq (p : ℝ × ℝ) :
    ‖planarMeasurableEquiv.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

private lemma integral_ball_le_box_of_nonneg {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : ℝ × ℝ → ℝ} (hf_int : IntegrableOn f (ball 0 R) volume)
    (hg_int : IntegrableOn g (Icc (-R) R ×ˢ Icc (-R) R) volume)
    (hg_nonneg : ∀ p ∈ Icc (-R) R ×ˢ Icc (-R) R, 0 ≤ g p)
    (hle : ∀ᵐ p ∂(volume.restrict (Icc (-R) R ×ˢ Icc (-R) R)),
      planarMeasurableEquiv.symm p ∈ ball 0 R → f (planarMeasurableEquiv.symm p) ≤ g p) :
    ∫ x in ball 0 R, f x ≤ ∫ p in Icc (-R) R ×ˢ Icc (-R) R, g p := by
  set S : Set (ℝ × ℝ) := planarMeasurableEquiv.symm ⁻¹' ball 0 R
  have hS_sub : S ⊆ Icc (-R) R ×ˢ Icc (-R) R := fun p hp ↦ by
    have hnorm : ‖planarMeasurableEquiv.symm p‖ < R := mem_ball_zero_iff.mp hp
    have hR : 0 ≤ R := (norm_nonneg _).trans hnorm.le
    have hsq : p.1 ^ 2 + p.2 ^ 2 < R ^ 2 := by
      rw [← planarMeasurableEquiv_symm_norm_sq p]
      nlinarith [norm_nonneg (planarMeasurableEquiv.symm p)]
    exact ⟨abs_le.mp (by nlinarith [sq_abs p.1, sq_nonneg p.2, abs_nonneg p.1]),
      abs_le.mp (by nlinarith [sq_abs p.2, sq_nonneg p.1, abs_nonneg p.2])⟩
  have hmp := measurePreserving_planarMeasurableEquiv.symm
  rw [← hmp.setIntegral_preimage_emb planarMeasurableEquiv.symm.measurableEmbedding f (ball 0 R)]
  have hfS_int := (hmp.integrableOn_comp_preimage planarMeasurableEquiv.symm.measurableEmbedding
    (s := ball 0 R)).mpr hf_int
  have hleS : ∀ᵐ p ∂(volume.restrict S), f (planarMeasurableEquiv.symm p) ≤ g p := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub hle,
      ae_restrict_mem (measurableSet_ball.preimage planarMeasurableEquiv.symm.measurable)]
      with p hp hmem; exact hp hmem
  exact (setIntegral_mono_ae_restrict hfS_int (hg_int.mono_set hS_sub) hleS).trans
    (setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) hg_nonneg)
      (Eventually.of_forall hS_sub))

/-- Both `logRegFamily ε` and its Laplacian have uniformly bounded `L¹` norm on `B(0, 2)` for all
`ε ∈ (0, 1/4)`. -/
theorem exists_uniform_l1_bound_logRegFamily :
    ∃ M : ℝ, 0 < M ∧ ∀ ε, 0 < ε → ε < 1 / 4 →
      lpNorm (Δ (logRegFamily ε)) 1 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) ≤ M ∧
      lpNorm (logRegFamily ε) 1 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) ≤ M := by
  have hlog_int : IntegrableOn (fun t : ℝ ↦ 5 + 2 * |Real.log t|) (Icc (-2) 2) volume :=
    (integrableOn_const (by simp : volume (Icc (-2 : ℝ) 2) ≠ ⊤)).add
      (((intervalIntegral.intervalIntegrable_log' (a := -2) (b := 2)).1.congr_set_ae
        Ioc_ae_eq_Icc.symm).abs.const_mul 2)
  set M₁ : ℝ := 4 * ∫ t in Icc (-2 : ℝ) 2, (5 + 2 * |Real.log t|)
  set M₀ : ℝ := max (4 * π ^ 2) M₁ + 1
  refine ⟨M₀, by positivity, fun ε hε0 hε4 ↦ ?_⟩
  have hu_cont : Continuous (logRegFamily ε) := (contDiff_logRegFamily hε0).continuous
  have hΔ_cont : Continuous (Δ (logRegFamily ε)) :=
    ((contDiff_logRegFamily hε0).of_le (by norm_num)).continuous_laplacian
  have hu_int : IntegrableOn (fun x ↦ |logRegFamily ε x|) (ball 0 2) volume :=
    (hu_cont.abs.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      ball_subset_closedBall
  have hΔ_int : IntegrableOn (fun x ↦ |Δ (logRegFamily ε) x|) (ball 0 2) volume :=
    (hΔ_cont.abs.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      ball_subset_closedBall
  constructor
  · rw [lpNorm_one_eq_integral_norm hΔ_cont.aestronglyMeasurable]
    simp_rw [Real.norm_eq_abs]
    let φ : ℝ → ℝ := fun t ↦ ε / (t ^ 2 + ε ^ 2)
    have hφ_cont : Continuous φ :=
      continuous_const.div ((continuous_pow 2).add continuous_const) fun t ↦ by positivity
    have hg_int : IntegrableOn (fun p : ℝ × ℝ ↦ 4 * (φ p.1 * φ p.2))
        (Icc (-2) 2 ×ˢ Icc (-2) 2) volume := by
      have hφ_int : IntegrableOn φ (Icc (-2) 2) volume :=
        hφ_cont.continuousOn.integrableOn_compact isCompact_Icc
      have hprod := hφ_int.integrable.mul_prod hφ_int.integrable
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod; exact hprod.const_mul 4
    have hφ_val : ∫ t in Icc (-2 : ℝ) 2, φ t ≤ π := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
      have hderiv : ∀ t ∈ uIcc (-2 : ℝ) 2,
          HasDerivAt (fun s : ℝ ↦ Real.arctan (s / ε)) (φ t) t := fun t _ ↦ by
        have h := (Real.hasDerivAt_arctan (t / ε)).comp t ((hasDerivAt_id' t).div_const ε)
        refine h.congr_deriv ?_; dsimp only [φ]; field_simp [hε0.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hφ_cont.intervalIntegrable _ _)]
      linarith [Real.arctan_lt_pi_div_two (2 / ε), Real.neg_pi_div_two_lt_arctan (-2 / ε)]
    have hbox : ∫ p in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, 4 * (φ p.1 * φ p.2) ≤ 4 * π ^ 2 := by
      rw [integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]
      have hφ_nonneg : 0 ≤ ∫ t in Icc (-2 : ℝ) 2, φ t :=
        setIntegral_nonneg measurableSet_Icc fun t _ ↦ by positivity
      nlinarith
    have hle : ∫ x in ball 0 2, |Δ (logRegFamily ε) x| ≤
        ∫ p in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, 4 * (φ p.1 * φ p.2) := by
      refine integral_ball_le_box_of_nonneg hΔ_int hg_int
        (fun p _ ↦ by positivity) (Eventually.of_forall fun p _ ↦ ?_)
      rw [laplacian_logRegFamily hε0, planarMeasurableEquiv_symm_norm_sq,
        abs_of_nonneg (by positivity)]
      have hden : (p.1 ^ 2 + ε ^ 2) * (p.2 ^ 2 + ε ^ 2) ≤ (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) ^ 2 := by
        nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg ε]
      have hpos1 : 0 < (p.1 ^ 2 + ε ^ 2) * (p.2 ^ 2 + ε ^ 2) := by positivity
      calc 4 * ε ^ 2 / (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) ^ 2
          ≤ 4 * ε ^ 2 / ((p.1 ^ 2 + ε ^ 2) * (p.2 ^ 2 + ε ^ 2)) := by gcongr
        _ = 4 * (φ p.1 * φ p.2) := by
            have h1 : p.1 ^ 2 + ε ^ 2 ≠ 0 := by positivity
            have h2 : p.2 ^ 2 + ε ^ 2 ≠ 0 := by positivity
            dsimp only [φ]; field_simp [h1, h2]
    linarith [hle.trans hbox, le_max_left (4 * π ^ 2) M₁]
  · rw [lpNorm_one_eq_integral_norm hu_cont.aestronglyMeasurable]
    simp_rw [Real.norm_eq_abs]
    let g : ℝ × ℝ → ℝ := fun p ↦ (5 + 2 * |Real.log p.1|) * (1 : ℝ)
    have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-2) 2) volume :=
      integrableOn_const (by simp : volume (Icc (-2 : ℝ) 2) ≠ ⊤)
    have hg_int : IntegrableOn g (Icc (-2) 2 ×ˢ Icc (-2) 2) volume := by
      have hprod := hlog_int.integrable.mul_prod h1_int.integrable
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    have hbox : ∫ p in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, g p = M₁ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hprod : ∫ p, g p ∂((volume.restrict (Icc (-2 : ℝ) 2)).prod
          (volume.restrict (Icc (-2 : ℝ) 2))) =
          (∫ t in Icc (-2 : ℝ) 2, (5 + 2 * |Real.log t|)) * ∫ _ in Icc (-2 : ℝ) 2, (1 : ℝ) :=
        integral_prod_mul (fun t : ℝ ↦ 5 + 2 * |Real.log t|) (fun _ : ℝ ↦ (1 : ℝ))
      rw [hprod, setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - -2), smul_eq_mul]
      dsimp only [M₁]; norm_num; ring
    have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)), p.1 ≠ 0 := by
      have h0 : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 0 := by
        rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton, Real.volume_singleton]
      have hprod := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).ae h0
      rw [← Measure.volume_eq_prod] at hprod; exact ae_restrict_of_ae hprod
    have hle : ∫ x in ball 0 2, |logRegFamily ε x| ≤
        ∫ p in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, g p := by
      refine integral_ball_le_box_of_nonneg hu_int hg_int
        (fun p _ ↦ by dsimp only [g]; positivity) ?_
      filter_upwards [hae_ne] with p hp0 hball
      rw [logRegFamily_apply, planarMeasurableEquiv_symm_norm_sq]; dsimp only [g]; rw [mul_one]
      have hnorm : ‖planarMeasurableEquiv.symm p‖ < 2 := mem_ball_zero_iff.mp hball
      have hsum_lt : p.1 ^ 2 + p.2 ^ 2 + ε ^ 2 < 5 := by
        have : p.1 ^ 2 + p.2 ^ 2 < 4 := by
          rw [← planarMeasurableEquiv_symm_norm_sq p]
          nlinarith [norm_nonneg (planarMeasurableEquiv.symm p)]
        nlinarith
      by_cases hge : 1 ≤ p.1 ^ 2 + p.2 ^ 2 + ε ^ 2
      · rw [abs_of_nonneg (Real.log_nonneg hge)]
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < p.1 ^ 2 + p.2 ^ 2 + ε ^ 2)
        linarith [abs_nonneg (Real.log p.1)]
      · push Not at hge
        rw [abs_of_neg (Real.log_neg (by positivity) hge)]
        have hlow : Real.log (p.1 ^ 2) ≤ Real.log (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) :=
          Real.log_le_log (sq_pos_of_ne_zero hp0) (by nlinarith [sq_nonneg p.2, sq_nonneg ε])
        rw [Real.log_pow] at hlow; push_cast at hlow; linarith [neg_le_abs (Real.log p.1)]
    linarith [hbox ▸ hle, le_max_right (4 * π ^ 2) M₁]

private lemma fderiv_fderiv_logRegFamily_mixed {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (logRegFamily ε)) x
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
      -(4 * x 0 * x 1 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hu : ContDiff ℝ ∞ (logRegFamily ε) := contDiff_logRegFamily hε
  have hf1 : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (logRegFamily ε) y e₀ = 2 * y 0 / (‖y‖ ^ 2 + ε ^ 2) := fun y ↦ by
    have hs0 : 0 < ‖y‖ ^ 2 + ε ^ 2 := by positivity
    have hcomp := (Real.hasDerivAt_log hs0.ne').comp_hasFDerivAt y
      (hasFDerivAt_norm_sq_add (ε ^ 2) y)
    rw [logRegFamily_def]
    change fderiv ℝ (Real.log ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 + ε ^ 2) y e₀ = _
    rw [hcomp.fderiv]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, e₀]
    rw [EuclideanSpace.inner_single_right]; simp [div_eq_inv_mul]
  have hf1' : DifferentiableAt ℝ (fderiv ℝ (logRegFamily ε)) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [show fderiv ℝ (fderiv ℝ (logRegFamily ε)) x e₁ e₀ =
      fderiv ℝ (fun y ↦ fderiv ℝ (logRegFamily ε) y e₀) x e₁ by
    rw [fderiv_clm_apply hf1' (differentiableAt_const e₀)]; simp]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e₁) e₁ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e₁).const_add x
  have hdiff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (logRegFamily ε) y e₀) (x + (0 : ℝ) • e₁) := by
    simpa using hf1'.clm_apply (differentiableAt_const e₀)
  rw [show fderiv ℝ (fun y ↦ fderiv ℝ (logRegFamily ε) y e₀) x e₁ =
      deriv ((fun y ↦ fderiv ℝ (logRegFamily ε) y e₀) ∘ fun t : ℝ ↦ x + t • e₁) 0 by
    simpa using (hdiff.hasFDerivAt.comp_hasDerivAt 0 hline).deriv.symm]
  rw [show ((fun y ↦ fderiv ℝ (logRegFamily ε) y e₀) ∘ fun t : ℝ ↦ x + t • e₁) =
      fun t : ℝ ↦ 2 * x 0 / (x 0 ^ 2 + (x 1 + t) ^ 2 + ε ^ 2) from
    funext fun t ↦ by
      dsimp only [Function.comp_apply]
      rw [hf1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₁]]
  have hden : HasDerivAt (fun t : ℝ ↦ x 0 ^ 2 + (x 1 + t) ^ 2 + ε ^ 2) (2 * x 1) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).fun_pow 2
    simpa [mul_comm] using (h1.const_add (x 0 ^ 2)).add_const (ε ^ 2)
  rw [((hasDerivAt_const (0 : ℝ) (2 * x 0)).fun_div hden (by positivity)).deriv, add_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring

private lemma lower_bound_integral_hessian_logRegFamily {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (1 / 9) * Real.log (1 / (2 * ε)) ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖iteratedFDeriv ℝ 2 (logRegFamily ε) x‖ := by
  set W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc ε (1 / 2) ∧ p.2 ∈ Icc (p.1 / 2) p.1}
  have hW_meas : MeasurableSet W :=
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)).inter
    ((measurableSet_le (measurable_fst.div_const 2) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst))
  have hW_sub : W ⊆ planarMeasurableEquiv.symm ⁻¹' ball 0 1 := fun p ⟨⟨_, h2⟩, ⟨h3, h4⟩⟩ ↦ by
    rw [mem_preimage, mem_ball_zero_iff]
    have : ‖planarMeasurableEquiv.symm p‖ ^ 2 < 1 := by
      rw [planarMeasurableEquiv_symm_norm_sq]; nlinarith
    nlinarith [norm_nonneg (planarMeasurableEquiv.symm p)]
  have hmp := measurePreserving_planarMeasurableEquiv.symm
  have hD2_cont : Continuous (iteratedFDeriv ℝ 2 (logRegFamily ε)) :=
    ((contDiff_logRegFamily hε0).of_le (by norm_num)).continuous_iteratedFDeriv le_rfl
  have hD2_pre_int : IntegrableOn
      (fun p ↦ ‖iteratedFDeriv ℝ 2 (logRegFamily ε) (planarMeasurableEquiv.symm p)‖)
      (planarMeasurableEquiv.symm ⁻¹' ball 0 1) volume :=
    (hmp.integrableOn_comp_preimage planarMeasurableEquiv.symm.measurableEmbedding
      (s := ball 0 1)).mpr
      ((hD2_cont.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall)
  let g : ℝ × ℝ → ℝ := W.indicator fun q ↦ 2 / (9 * q.1 ^ 2)
  have hg_int : Integrable g (volume.prod volume) := by
    have hW_sub_box : W ⊆ Icc ε (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2) := fun p ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
      ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ 2 / (9 * q.1 ^ 2))
        (Icc ε (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) :=
      continuousOn_const.div (continuousOn_const.mul ((continuous_fst.pow 2).continuousOn))
        fun q hq ↦ by have : 0 < q.1 := lt_of_lt_of_le hε0 hq.1.1; positivity
    exact ((hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      hW_sub_box).integrable_indicator hW_meas
  have hW_eval : ∫ p in W, (2 / (9 * p.1 ^ 2)) = (1 / 9) * Real.log (1 / (2 * ε)) := by
    have h1 : ∫ p in W, (2 / (9 * p.1 ^ 2)) = ∫ p, g p ∂(volume.prod volume) := by
      rw [← integral_indicator hW_meas]; rfl
    rw [h1, integral_prod _ hg_int]
    have hinner : ∀ x : ℝ, ∫ y, g (x, y) =
        (Icc ε (1 / 2)).indicator (fun t : ℝ ↦ (1 / 9) * t⁻¹) x := fun x ↦ by
      by_cases hx : x ∈ Icc ε (1 / 2)
      · rw [indicator_of_mem hx]
        have hslice : (fun y : ℝ ↦ g (x, y)) =
            (Icc (x / 2) x).indicator (fun _ : ℝ ↦ 2 / (9 * x ^ 2)) := funext fun y ↦ by
          by_cases hy : y ∈ Icc (x / 2) x
          · rw [indicator_of_mem hy]; exact indicator_of_mem (⟨hx, hy⟩ : (x, y) ∈ W) _
          · rw [indicator_of_notMem hy]; exact indicator_of_notMem (fun h : (x, y) ∈ W ↦ hy h.2) _
        rw [hslice, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hx.1]), smul_eq_mul]
        have hx0 : x ≠ 0 := (lt_of_lt_of_le hε0 hx.1).ne'
        field_simp [hx0]; ring
      · rw [indicator_of_notMem hx]
        simp [show (fun y : ℝ ↦ g (x, y)) = 0 from
          funext fun y ↦ indicator_of_notMem (fun h : (x, y) ∈ W ↦ hx h.1) _]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hε2, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hε0 (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 2; field_simp [hε0.ne']
  have hlower_pw : ∀ p ∈ W, 2 / (9 * p.1 ^ 2) ≤
      ‖iteratedFDeriv ℝ 2 (logRegFamily ε) (planarMeasurableEquiv.symm p)‖ := by
    intro p ⟨⟨hp1, _⟩, ⟨hp2, hp3⟩⟩
    have hnorm := abs_fderiv_fderiv_le_norm_iteratedFDeriv
      (u := logRegFamily ε) (x := planarMeasurableEquiv.symm p) 1 0
    rw [fderiv_fderiv_logRegFamily_mixed hε0, abs_neg, planarMeasurableEquiv_symm_norm_sq] at hnorm
    change |4 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) ^ 2| ≤ _ at hnorm
    have hp1_pos : 0 < p.1 := lt_of_lt_of_le hε0 hp1
    have hp2_pos : 0 < p.2 := by linarith
    rw [abs_of_pos (by positivity)] at hnorm
    have hnum : 2 * p.1 ^ 2 ≤ 4 * p.1 * p.2 := by nlinarith
    have hden : (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) ^ 2 ≤ 9 * p.1 ^ 4 := by
      have : p.1 ^ 2 + p.2 ^ 2 + ε ^ 2 ≤ 3 * p.1 ^ 2 := by nlinarith
      nlinarith
    calc 2 / (9 * p.1 ^ 2) = 2 * p.1 ^ 2 / (9 * p.1 ^ 4) := by field_simp [hp1_pos.ne']
      _ ≤ 4 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      _ ≤ _ := hnorm
  rw [← hW_eval, ← hmp.setIntegral_preimage_emb planarMeasurableEquiv.symm.measurableEmbedding
    (fun x ↦ ‖iteratedFDeriv ℝ 2 (logRegFamily ε) x‖) (ball 0 1)]
  have hW_int : IntegrableOn (fun p : ℝ × ℝ ↦ 2 / (9 * p.1 ^ 2)) W volume := by
    rwa [← integrable_indicator_iff hW_meas]
  exact (setIntegral_mono_on hW_int (hD2_pre_int.mono_set hW_sub) hW_meas hlower_pw).trans
    (setIntegral_mono_set hD2_pre_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hW_sub))

/-- Failure of the `W^{2,1}` (`p = 1`) Calderón–Zygmund estimate in dimension `2`: no constant `C`
bounds `‖D²u‖_{L¹(B(0, 1))}` by `C (‖Δu‖_{L¹(B(0, 2))} + ‖u‖_{L¹(B(0, 2))})` over smooth functions
`u : ℝ² → ℝ`. -/
theorem not_exists_w2one_calderonZygmund_estimate :
    ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ u →
      lpNorm (iteratedFDeriv ℝ 2 u) 1 (volume.restrict (ball 0 1)) ≤
        C * (lpNorm (Δ u) 1 (volume.restrict (ball 0 2)) +
          lpNorm u 1 (volume.restrict (ball 0 2))) := by
  rintro ⟨C, hC⟩
  obtain ⟨M, _, hbound⟩ := exists_uniform_l1_bound_logRegFamily
  set A : ℝ := 9 * max (C * (M + M)) 0 + 1
  set ε : ℝ := min (1 / 8) (Real.exp (-A) / 4)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hu := contDiff_logRegFamily hε0
  have hest := hC (logRegFamily ε) hu
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ 2 (logRegFamily ε))
      (volume.restrict (ball 0 1)) :=
    (hu.continuous_iteratedFDeriv (m := 2) (by simp)).aestronglyMeasurable
  rw [lpNorm_one_eq_integral_norm hmeas] at hest
  have hlower := lower_bound_integral_hessian_logRegFamily hε0 (by linarith)
  have hlog_big : A < Real.log (1 / (2 * ε)) := by
    have h2ε : 2 * ε < Real.exp (-A) := by
      have : ε ≤ Real.exp (-A) / 4 := min_le_right _ _; linarith [Real.exp_pos (-A)]
    have hinv : Real.exp A < 1 / (2 * ε) := by
      rw [lt_div_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left h2ε (Real.exp_pos A)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
    calc A = Real.log (Real.exp A) := (Real.log_exp A).symm
      _ < Real.log (1 / (2 * ε)) := Real.log_lt_log (Real.exp_pos A) hinv
  have hM_le := add_le_add (hbound ε hε0 hε4).1 (hbound ε hε0 hε4).2
  have hC_bound : ∫ x in ball 0 1, ‖iteratedFDeriv ℝ 2 (logRegFamily ε) x‖ ≤
      max (C * (M + M)) 0 := by
    by_cases hC0 : 0 ≤ C
    · exact (hest.trans (mul_le_mul_of_nonneg_left hM_le hC0)).trans (le_max_left _ _)
    · push Not at hC0
      exact (hest.trans (mul_nonpos_of_nonpos_of_nonneg hC0.le
        (add_nonneg lpNorm_nonneg lpNorm_nonneg))).trans (le_max_right _ _)
  have : A / 9 < (1 / 9) * Real.log (1 / (2 * ε)) := by linarith
  dsimp only [A] at this; linarith

end LogRegCounterexample

end PDE
