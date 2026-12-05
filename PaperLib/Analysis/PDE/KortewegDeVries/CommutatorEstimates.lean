module

public import PaperLib.Analysis.PDE.KortewegDeVries.EnergyEstimates

import PaperLib.Analysis.Sobolev.AgmonInequality
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Third-Order Kato–Bona–Smith Commutator Identity and Global $H^3$ Estimates for KdV

This module establishes the third-order Kato–Bona–Smith commutator flux identity and global-in-time
homogeneous $\dot{H}^3$ exponential a priori bounds for the Korteweg–de Vries (KdV) equation
$\partial_t u + \beta\,\partial_x^3 u + \alpha\,u\,\partial_x u = 0$.

Differentiating the nonlinear transport product $\partial_x^3(u\,\partial_x u)$ produces the cubic
second-derivative term $3 (\partial_x^2 u)^2 \partial_x^3 u$, which cannot be controlled directly in
$L^1$ at $H^2$ regularity; however, it is the exact derivative $\partial_x((\partial_x^2 u)^3)$ and
therefore integrates to zero on both Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{R})$ and
spatially periodic domains. Combining this commutator cancellation with the uniform-in-time
$W^{1,\infty}$ slope bound from `EnergyEstimates` closes a global two-sided exponential Grönwall
estimate for `PaperLib.PDE.periodicKdVH3Energy` controlled purely by initial data at $t_0$.

## Main declarations

* Pointwise and Schwartz commutator bounds: `PaperLib.PDE.hasDerivAt_kdvH3CommutatorFlux`,
  `PaperLib.SchwartzMap.integral_third_lineDerivOp_mul_kdvOp_eq`,
  `PaperLib.SchwartzMap.abs_integral_third_lineDerivOp_mul_kdvOp_le`.
* Periodic $\dot{H}^3$ energy and Grönwall estimates: `PaperLib.PDE.periodicKdVH3Energy`,
  `PaperLib.PDE.periodicKdVH3Energy_def`, `PaperLib.PDE.periodicKdVH3Energy_zero`,
  `PaperLib.PDE.periodicKdVH3Energy_nonneg`,
  `PaperLib.PDE.hasDerivAt_periodicKdVH3Energy`,
  `PaperLib.PDE.periodicKdVH3Energy_le_mul_exp`,
  `PaperLib.PDE.periodicKdVH3Energy_le_initial_exp`.
* Non-vacuity witness: `PaperLib.PDE.exists_periodic_kdvSolution_pos_h3Energy`.

## References

* J. L. Bona and R. Smith, *The initial-value problem for the Korteweg–de Vries equation*,
  Philos. Trans. R. Soc. Lond. Ser. A **278** (1975), no. 1287, 555–601,
  DOI `10.1098/rsta.1975.0035`.
* T. Kato, *On the Korteweg–de Vries equation*, Manuscripta Math. **28** (1979), no. 1–3, 89–99,
  DOI `10.1007/bf01647967`.
* P. D. Lax, *Integrals of nonlinear equations of evolution and solitary waves*,
  Comm. Pure Appl. Math. **21** (1968), no. 5, 467–490, DOI `10.1002/cpa.3160210503`.
* F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*,
  Springer, 2014, DOI `10.1007/978-1-4939-2181-2`.
* M. A. Ablowitz and P. A. Clarkson, *Solitons, Nonlinear Evolution Equations and Inverse
  Scattering*, Cambridge University Press, 1991, DOI `10.1017/cbo9780511623998`.
* P. G. Drazin and R. S. Johnson, *Solitons: An Introduction*,
  Cambridge University Press, 1989, DOI `10.1017/cbo9781139172059`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped SchwartzMap LineDeriv ContDiff Real

/-! ### Third-order Kato–Bona–Smith commutator flux identity -/

namespace PaperLib.PDE

/-- **Pointwise third-order Kato–Bona–Smith commutator flux identity.** For every `C^6` profile
`f : ℝ → ℝ` with KdV velocity `v y = -(β * iteratedDeriv 3 f y + α * f y * deriv f y)`,
`iteratedDeriv 3 f x * iteratedDeriv 3 v x + (7 / 2) * α * deriv f x * iteratedDeriv 3 f x ^ 2`
is the exact derivative of `-β * f''' * f''''' + (β / 2) * (f'''')^2 - (α / 2) * f * (f''')^2 -
α * (f'')^3`. -/
theorem hasDerivAt_kdvH3CommutatorFlux (β α : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x : ℝ) :
    let v : ℝ → ℝ := fun y ↦ -(β * iteratedDeriv 3 f y + α * f y * deriv f y)
    HasDerivAt
      (fun y ↦ -β * iteratedDeriv 3 f y * iteratedDeriv 5 f y +
        (β / 2) * iteratedDeriv 4 f y ^ 2 - (α / 2) * f y * iteratedDeriv 3 f y ^ 2 -
        α * iteratedDeriv 2 f y ^ 3)
      (iteratedDeriv 3 f x * iteratedDeriv 3 v x +
        (7 / 2) * α * deriv f x * iteratedDeriv 3 f x ^ 2) x := by
  intro v
  have hd_iter (k : ℕ) (hk : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ 6) (y : ℝ) :
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f y) y := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k
      (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk) y).hasDerivAt
  have hd0 := fun y ↦ (hf.differentiable (by norm_num) y).hasDerivAt
  have hd1 (y : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := by
    simpa only [iteratedDeriv_one] using hd_iter 1 (by norm_num) y
  have hd2 := fun y ↦ hd_iter 2 (by norm_num) y
  have hd3 := fun y ↦ hd_iter 3 (by norm_num) y
  have hd4 := fun y ↦ hd_iter 4 (by norm_num) y
  have hd5 := hd_iter 5 (by norm_num) x
  have hdv1 : ∀ y, HasDerivAt v
      (-(β * iteratedDeriv 4 f y + (α * deriv f y ^ 2 + α * f y * iteratedDeriv 2 f y))) y :=
    fun y ↦ (((hd3 y).const_mul β).add
      (((hd0 y).const_mul α).mul (hd1 y))).neg.congr_deriv (by ring)
  have hdv2 : ∀ y, HasDerivAt (deriv v) (-(β * iteratedDeriv 5 f y +
      (3 * α * deriv f y * iteratedDeriv 2 f y + α * f y * iteratedDeriv 3 f y))) y := fun y ↦ by
    rw [show deriv v = _ from funext fun z ↦ (hdv1 z).deriv]
    exact (((hd4 y).const_mul β).add
      (((((hd1 y).pow 2).const_mul α).add (((hd0 y).const_mul α).mul (hd2 y))))).neg.congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  have hdv3 : HasDerivAt (iteratedDeriv 2 v) (-(β * iteratedDeriv 6 f x +
      (3 * α * iteratedDeriv 2 f x ^ 2 + 4 * α * deriv f x * iteratedDeriv 3 f x +
        α * f x * iteratedDeriv 4 f x))) x := by
    have h2eq : iteratedDeriv 2 v = fun z ↦ -(β * iteratedDeriv 5 f z +
        (3 * α * deriv f z * iteratedDeriv 2 f z + α * f z * iteratedDeriv 3 f z)) := by
      ext z; rw [congr_fun (iteratedDeriv_succ (n := 1)) z, iteratedDeriv_one, (hdv2 z).deriv]
    rw [h2eq]
    exact (((hd5.const_mul β).add (((((hd1 x).const_mul (3 * α)).mul (hd2 x)).add
      (((hd0 x).const_mul α).mul (hd3 x)))))).neg.congr_deriv (by ring)
  have hQ1 := (((hd3 x).const_mul (-β)).mul hd5).add (((hd4 x).pow 2).const_mul (β / 2))
  have hQ2 := ((hd0 x).const_mul (α / 2)).mul ((hd3 x).pow 2)
  refine ((hQ1.sub hQ2).sub (((hd2 x).pow 3).const_mul α)).congr_deriv ?_
  rw [congr_fun (iteratedDeriv_succ (n := 2) (f := v)) x, hdv3.deriv]
  simp only [Nat.cast_ofNat, Pi.pow_apply]; ring

end PaperLib.PDE

/-! ### Schwartz-space $H^3$ commutator identity and Agmon bound -/

namespace PaperLib.SchwartzMap

open _root_.SchwartzMap

/-- **Schwartz-space $H^3$ Kato–Bona–Smith commutator identity.** For all `β α : ℝ` and
`f : 𝓢(ℝ, ℝ)`,
`∫ x, ∂₁^[3] f x * ∂₁^[3] (kdvOp β α f) x = -(7 / 2) * α * ∫ x, ∂₁ f x * (∂₁^[3] f x) ^ 2`. -/
theorem integral_third_lineDerivOp_mul_kdvOp_eq (β α : ℝ) (f : 𝓢(ℝ, ℝ)) :
    (∫ x : ℝ, (∂_{(1 : ℝ)})^[3] f x * (∂_{(1 : ℝ)})^[3] (kdvOp β α f) x) =
      -(7 / 2) * α * ∫ x : ℝ, ∂_{(1 : ℝ)} f x * ((∂_{(1 : ℝ)})^[3] f x) ^ 2 := by
  let m : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := pairing (ContinuousLinearMap.mul ℝ ℝ)
  let v : 𝓢(ℝ, ℝ) := kdvOp β α f
  let d1 : 𝓢(ℝ, ℝ) := ∂_{(1 : ℝ)} f; let d2 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[2] f
  let d3 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[3] f; let d4 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[4] f
  let d5 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[5] f
  let Q : 𝓢(ℝ, ℝ) := (-β) • m d3 d5 + (β / 2 : ℝ) • m d4 d4 -
    (α / 2 : ℝ) • m f (m d3 d3) - α • m d2 (m d2 d2)
  let W₁ : 𝓢(ℝ, ℝ) := m d3 ((∂_{(1 : ℝ)})^[3] v)
  let W₂ : 𝓢(ℝ, ℝ) := ((7 / 2 : ℝ) * α) • m d1 (m d3 d3)
  let vel : ℝ → ℝ := fun z ↦ -(β * iteratedDeriv 3 f z + α * f z * deriv f z)
  have hd1_coe (h : 𝓢(ℝ, ℝ)) : ((∂_{(1 : ℝ)} h : 𝓢(ℝ, ℝ)) : ℝ → ℝ) = deriv h :=
    funext fun y ↦ by rw [lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hd_iter (n : ℕ) (h : 𝓢(ℝ, ℝ)) (y : ℝ) : ((∂_{(1 : ℝ)})^[n] h) y = iteratedDeriv n h y := by
    induction n generalizing h y with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply, ih, iteratedDeriv_succ', hd1_coe h]
  have hv_coe : (v : ℝ → ℝ) = vel := by
    ext y; simp only [v, vel, kdvOp_apply, hd_iter, hd1_coe]
  have hQ_eq : (Q : ℝ → ℝ) = fun y ↦ -β * iteratedDeriv 3 f y * iteratedDeriv 5 f y +
      (β / 2) * iteratedDeriv 4 f y ^ 2 - (α / 2) * f y * iteratedDeriv 3 f y ^ 2 -
      α * iteratedDeriv 2 f y ^ 3 := by
    ext y; simp only [Q, m, d2, d3, d4, d5, add_apply, sub_apply, smul_apply, smul_eq_mul,
      pairing_apply_apply, ContinuousLinearMap.mul_apply', hd_iter]; ring
  have hW_eq : ((W₁ + W₂ : 𝓢(ℝ, ℝ)) : ℝ → ℝ) = fun y ↦
      iteratedDeriv 3 f y * iteratedDeriv 3 vel y +
        (7 / 2) * α * deriv f y * iteratedDeriv 3 f y ^ 2 := by
    ext y; simp only [W₁, W₂, m, d1, d3, add_apply, smul_apply, smul_eq_mul, pairing_apply_apply,
      ContinuousLinearMap.mul_apply', hd_iter, hd1_coe]; rw [hv_coe]; ring
  have hzero : ∫ x : ℝ, (W₁ + W₂) x = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x ↦ by
        rw [hQ_eq, congr_fun hW_eq x]
        exact PaperLib.PDE.hasDerivAt_kdvH3CommutatorFlux β α
          ((f.smooth ⊤).of_le (by simp)) x)
      ((W₁ + W₂).integrable (μ := volume)) (Q.integrable (μ := volume))
  have hadd : (∫ x : ℝ, (W₁ + W₂) x) = (∫ x : ℝ, W₁ x) + ∫ x : ℝ, W₂ x :=
    integral_add (W₁.integrable (μ := volume)) (W₂.integrable (μ := volume))
  have hW₂_pull : (∫ x : ℝ, W₂ x) =
      (7 / 2) * α * ∫ x : ℝ, ∂_{(1 : ℝ)} f x * ((∂_{(1 : ℝ)})^[3] f x) ^ 2 := by
    simp only [W₂, m, d1, d3, smul_apply, smul_eq_mul, pairing_apply_apply,
      ContinuousLinearMap.mul_apply', ← pow_two]
    rw [integral_const_mul]
  have hW₁_eq : (∫ x : ℝ, W₁ x) =
      ∫ x : ℝ, (∂_{(1 : ℝ)})^[3] f x * (∂_{(1 : ℝ)})^[3] (kdvOp β α f) x := rfl
  linarith

/-- **Schwartz-space $H^3$ commutator Agmon estimate.** For all `β α : ℝ` and `f : 𝓢(ℝ, ℝ)`,
`|∫ x, ∂₁^[3] f x * ∂₁^[3] (kdvOp β α f) x| ≤ (7 / 2) * |α| *
  ‖(∂₁ f).toLp 2‖ ^ (1 / 2) * ‖(∂₁^[2] f).toLp 2‖ ^ (1 / 2) * ‖(∂₁^[3] f).toLp 2‖ ^ 2`. -/
theorem abs_integral_third_lineDerivOp_mul_kdvOp_le (β α : ℝ) (f : 𝓢(ℝ, ℝ)) :
    |∫ x : ℝ, (∂_{(1 : ℝ)})^[3] f x * (∂_{(1 : ℝ)})^[3] (kdvOp β α f) x| ≤
      (7 / 2) * |α| * ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ (1 / 2 : ℝ) *
        ‖((∂_{(1 : ℝ)})^[2] f).toLp 2‖ ^ (1 / 2 : ℝ) * ‖((∂_{(1 : ℝ)})^[3] f).toLp 2‖ ^ 2 := by
  let d1 : 𝓢(ℝ, ℝ) := ∂_{(1 : ℝ)} f; let d2 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[2] f
  let d3 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[3] f
  change |∫ x : ℝ, (∂_{(1 : ℝ)})^[3] f x * (∂_{(1 : ℝ)})^[3] (kdvOp β α f) x| ≤
    (7 / 2) * |α| * ‖d1.toLp 2 volume‖ ^ (1 / 2 : ℝ) *
      ‖d2.toLp 2 volume‖ ^ (1 / 2 : ℝ) * ‖d3.toLp 2 volume‖ ^ 2
  set M := ‖d1.toLp 2 volume‖ ^ (1 / 2 : ℝ) * ‖d2.toLp 2 volume‖ ^ (1 / 2 : ℝ)
  have hslope (x : ℝ) : |d1 x| ≤ M := by
    have hag : ‖d1 x‖ ≤ √(‖d1.toLp 2 volume‖ * ‖d2.toLp 2 volume‖) :=
      norm_apply_le_sqrt_norm_toLp_two_mul d1 x
    rw [Real.norm_eq_abs, Real.sqrt_mul (norm_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      at hag
    exact hag
  have hd3_int : Integrable (fun x : ℝ ↦ (d3 x) ^ 2) volume :=
    ((pairing (ContinuousLinearMap.mul ℝ ℝ) d3 d3).integrable (μ := volume)).congr
      (.of_forall fun x ↦ by simp [sq])
  have hmix_int : Integrable (fun x : ℝ ↦ |d1 x| * (d3 x) ^ 2) volume := by
    refine (hd3_int.const_mul M).mono'
      (d1.continuous.abs.mul (d3.continuous.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hslope x) (sq_nonneg _)
  have hd3_norm_sq : ‖d3.toLp 2 volume‖ ^ 2 = ∫ x : ℝ, (d3 x) ^ 2 := by
    have h := _root_.SchwartzMap.norm_toLp' (f := d3) (p := 2) (μ := volume) (by norm_num) (by simp)
    have h0 : 0 ≤ ∫ x : ℝ, ‖d3 x‖ ^ (2 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [ENNReal.toReal_ofNat] at h
    have hsq : ‖d3.toLp 2 volume‖ ^ 2 = ∫ x : ℝ, ‖d3 x‖ ^ (2 : ℝ) := by
      rw [h, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h0]; norm_num
    exact hsq.trans (by congr 1; ext x; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
  have hint_abs : |∫ x : ℝ, d1 x * (d3 x) ^ 2| ≤ M * ‖d3.toLp 2 volume‖ ^ 2 := by
    have h1 : |∫ x : ℝ, d1 x * (d3 x) ^ 2| ≤ ∫ x : ℝ, |d1 x| * (d3 x) ^ 2 :=
      (norm_integral_le_integral_norm (μ := volume) fun x : ℝ ↦ d1 x * (d3 x) ^ 2).trans_eq
        (by congr 1; ext x; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (d3 x))])
    have h2 : ∫ x : ℝ, |d1 x| * (d3 x) ^ 2 ≤ ∫ x : ℝ, M * (d3 x) ^ 2 :=
      integral_mono hmix_int (hd3_int.const_mul M)
        fun x ↦ mul_le_mul_of_nonneg_right (hslope x) (sq_nonneg _)
    rw [integral_const_mul, ← hd3_norm_sq] at h2
    exact h1.trans h2
  rw [integral_third_lineDerivOp_mul_kdvOp_eq, abs_mul, abs_mul,
    show |(-(7 / 2) : ℝ)| = 7 / 2 by norm_num]
  calc (7 / 2) * |α| * |∫ x : ℝ, d1 x * (d3 x) ^ 2|
      ≤ (7 / 2) * |α| * (M * ‖d3.toLp 2 volume‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint_abs (by positivity)
    _ = (7 / 2) * |α| * ‖d1.toLp 2 volume‖ ^ (1 / 2 : ℝ) *
          ‖d2.toLp 2 volume‖ ^ (1 / 2 : ℝ) * ‖d3.toLp 2 volume‖ ^ 2 := by dsimp only [M]; ring

end PaperLib.SchwartzMap

/-! ### Periodic $\dot{H}^3$ energy evolution and global exponential Grönwall estimates -/

namespace PaperLib.PDE

/-- The periodic homogeneous $\dot{H}^3$ KdV energy $\int_0^T (\partial_x^3 f(x))^2\,dx$. -/
def periodicKdVH3Energy (T : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..T, iteratedDeriv 3 f x ^ 2

/-- Definitional formula for `PaperLib.PDE.periodicKdVH3Energy`. -/
lemma periodicKdVH3Energy_def (T : ℝ) (f : ℝ → ℝ) :
    periodicKdVH3Energy T f = ∫ x in (0 : ℝ)..T, iteratedDeriv 3 f x ^ 2 := by rfl

/-- The periodic $\dot{H}^3$ energy of the zero profile vanishes. -/
@[simp] lemma periodicKdVH3Energy_zero (T : ℝ) : periodicKdVH3Energy T 0 = 0 := by
  simp [periodicKdVH3Energy_def]

/-- For `0 ≤ T`, the periodic $\dot{H}^3$ energy is nonnegative. -/
lemma periodicKdVH3Energy_nonneg {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    0 ≤ periodicKdVH3Energy T f := by
  rw [periodicKdVH3Energy_def]; exact intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

private lemma contDiff_iteratedDeriv_uncurry (k n : ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (n + k : ℕ) (Function.uncurry u)) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ iteratedDeriv k (u p.1) p.2) := by
  induction k generalizing n u with
  | zero => change ContDiff ℝ n (Function.uncurry u); simpa only [Nat.add_zero] using hu
  | succ k ih =>
    have h1 : ContDiff ℝ (((n + k : ℕ) : WithTop ℕ∞) + 1)
        (fun q : (ℝ × ℝ) × ℝ ↦ Function.uncurry u (q.1.1, q.2)) :=
      (by exact_mod_cast (by simpa [Nat.add_assoc] using hu) :
        ContDiff ℝ (((n + k : ℕ) : WithTop ℕ∞) + 1) (Function.uncurry u)).comp
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have h2 : ContDiff ℝ (n + k : ℕ) (fun p : ℝ × ℝ ↦ fderiv ℝ (u p.1) p.2 1) :=
      (ContDiff.fderiv (f := fun (p : ℝ × ℝ) (y : ℝ) ↦ u p.1 y) h1 contDiff_snd le_rfl).clm_apply
        contDiff_const
    have hw : ContDiff ℝ (n + k : ℕ) (Function.uncurry fun s y ↦ deriv (u s) y) := by
      change ContDiff ℝ (n + k : ℕ) (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2)
      simpa only [fderiv_apply_one_eq_deriv] using h2
    simpa only [iteratedDeriv_succ'] using ih (n := n) hw

private lemma hasDerivAt_iteratedDeriv_uncurry (k : ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (k + 1 : ℕ) (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv k (u s) x)
      (iteratedDeriv k (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  induction k generalizing u x with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, iteratedDeriv_zero] at hu ⊢
    exact (((hu.contDiffAt.differentiableAt one_ne_zero).comp t
      (differentiableAt_id.prodMk (differentiableAt_const x)))).hasDerivAt
  | succ k ih =>
    have hw : ContDiff ℝ (k + 1 : ℕ) (Function.uncurry fun s y ↦ deriv (u s) y) := by
      change ContDiff ℝ (k + 1 : ℕ) (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2)
      simpa only [iteratedDeriv_one] using
        contDiff_iteratedDeriv_uncurry 1 (k + 1) (by simpa [Nat.add_assoc] using hu)
    have hd := ih hw x
    have hcomm : (fun y ↦ deriv (fun s ↦ deriv (u s) y) t) =
        deriv (fun r ↦ deriv (fun s ↦ u s r) t) := funext fun y ↦ by
      have h2u : ContDiff ℝ 2 (Function.uncurry u) :=
        hu.of_le (by exact_mod_cast Nat.le_add_left 2 k)
      exact deriv_deriv_comm (g := Function.uncurry u) (h2u.contDiffAt.of_le (by simp))
    simp only [iteratedDeriv_succ']; rwa [hcomm] at hd

private lemma hasDerivAt_intervalIntegral_of_periodic_flux_add
    {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) {Q var rem : ℝ → ℝ} (T t : ℝ)
    (hrem_cont : Continuous rem) (hflux : ∀ x : ℝ, HasDerivAt Q (var x + rem x) x)
    (hpart : ∀ x : ℝ, HasDerivAt (fun s ↦ G (s, x)) (var x) t) (hper : Q T = Q 0) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, G (s, x)) (-(∫ x in (0 : ℝ)..T, rem x)) t := by
  obtain ⟨hint, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    hG.contDiffOn (x₀ := t) (a := 0) (b := T) (subset_univ _)
  have hfeq : ∀ x : ℝ, fderiv ℝ G (t, x) (1, 0) = var x := fun x ↦ by
    have h1 : HasDerivAt (fun s ↦ G (s, x)) (fderiv ℝ G (t, x) (1, 0)) t :=
      ((hG.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h1.unique (hpart x)
  have hint_rem : IntervalIntegrable rem volume 0 T := hrem_cont.intervalIntegrable 0 T
  have hsum : (∫ x in (0 : ℝ)..T, fderiv ℝ G (t, x) (1, 0)) + (∫ x in (0 : ℝ)..T, rem x) = 0 := by
    rw [← intervalIntegral.integral_add hint hint_rem,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ by rw [hfeq x]; exact hflux x) (hint.add hint_rem), hper, sub_self]
  rwa [show (∫ x in (0 : ℝ)..T, fderiv ℝ G (t, x) (1, 0)) =
    -(∫ x in (0 : ℝ)..T, rem x) by linarith] at hd

/-- **Time derivative of the periodic $\dot{H}^3$ KdV energy.** Along any jointly `C^6`, spatially
`T`-periodic classical KdV solution `u`, `s ↦ periodicKdVH3Energy T (u s)` has derivative
`-7 * α * ∫ x in 0..T, deriv (u t) x * iteratedDeriv 3 (u t) x ^ 2` at every `t`. -/
theorem hasDerivAt_periodicKdVH3Energy {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 6 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t : ℝ) :
    HasDerivAt (fun s ↦ periodicKdVH3Energy T (u s))
      (-7 * α * ∫ x in (0 : ℝ)..T, deriv (u t) x * iteratedDeriv 3 (u t) x ^ 2) t := by
  let f : ℝ → ℝ := u t; let v : ℝ → ℝ := fun x ↦ -(β * iteratedDeriv 3 f x + α * f x * deriv f x)
  let Q : ℝ → ℝ := fun y ↦ 2 * (-β * iteratedDeriv 3 f y * iteratedDeriv 5 f y +
    (β / 2) * iteratedDeriv 4 f y ^ 2 - (α / 2) * f y * iteratedDeriv 3 f y ^ 2 -
    α * iteratedDeriv 2 f y ^ 3)
  have hf6 : ContDiff ℝ 6 f := hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have hv_eq : (fun y ↦ deriv (fun s ↦ u s y) t) = v :=
    funext fun y ↦ (hsol.hasDerivAt_timeSlice t y).deriv
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ iteratedDeriv 3 (u p.1) p.2 ^ 2) :=
    (contDiff_iteratedDeriv_uncurry 3 1 (hu.of_le (by norm_num))).pow 2
  have hrem_cont : Continuous (fun x ↦ 7 * α * (deriv f x * iteratedDeriv 3 f x ^ 2)) :=
    continuous_const.mul ((hf6.continuous_deriv (by norm_num)).mul
      ((hf6.continuous_iteratedDeriv 3 (by norm_num)).pow 2))
  have hQ_per : Q T = Q 0 := by
    have hp := hper t
    have h0 : f T = f 0 := by simpa using hp 0
    have h2 : iteratedDeriv 2 f T = iteratedDeriv 2 f 0 := by simpa using (hp.iteratedDeriv 2) 0
    have h3 : iteratedDeriv 3 f T = iteratedDeriv 3 f 0 := by simpa using (hp.iteratedDeriv 3) 0
    have h4 : iteratedDeriv 4 f T = iteratedDeriv 4 f 0 := by simpa using (hp.iteratedDeriv 4) 0
    have h5 : iteratedDeriv 5 f T = iteratedDeriv 5 f 0 := by simpa using (hp.iteratedDeriv 5) 0
    dsimp only [Q]; rw [h0, h2, h3, h4, h5]
  have hd := hasDerivAt_intervalIntegral_of_periodic_flux_add hG T t hrem_cont
    (Q := Q) (var := fun x ↦ 2 * iteratedDeriv 3 f x * iteratedDeriv 3 v x)
    (fun x ↦ ((hasDerivAt_kdvH3CommutatorFlux β α hf6 x).const_mul 2).congr_deriv (by ring))
    (fun x ↦ by
      have hdu3 : HasDerivAt (fun s ↦ iteratedDeriv 3 (u s) x) (iteratedDeriv 3 v x) t :=
        hv_eq ▸ hasDerivAt_iteratedDeriv_uncurry 3 (hu.of_le (by norm_num)) t x
      exact (hdu3.pow 2).congr_deriv (by dsimp only [f]; ring)) hQ_per
  rw [intervalIntegral.integral_const_mul] at hd
  rw [show (fun s ↦ periodicKdVH3Energy T (u s)) =
      fun s ↦ ∫ x in (0 : ℝ)..T, iteratedDeriv 3 (u s) x ^ 2 from
        funext fun s ↦ periodicKdVH3Energy_def T (u s)]
  exact hd.congr_deriv (by dsimp only [f]; ring)

/-- **Conditional two-sided exponential Grönwall bound for periodic $\dot{H}^3$ energy.** If `0 ≤ T`
and a jointly `C^6`, spatially `T`-periodic classical KdV solution `u` satisfies
`|deriv (u t) x| ≤ M` on `Set.Icc a b × Set.Icc 0 T`, then from any `t₀ ∈ Set.Icc a b`,
`periodicKdVH3Energy T (u t) ≤ periodicKdVH3Energy T (u t₀) * exp (7 * |α| * M * |t - t₀|)` on
`Set.Icc a b`. -/
theorem periodicKdVH3Energy_le_mul_exp {T β α M a b t₀ : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 6 (Function.uncurry u))
    (hper : ∀ t : ℝ, Function.Periodic (u t) T) (hsol : IsKdVSolution β α u)
    (hslope : ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc (0 : ℝ) T, |deriv (u t) x| ≤ M)
    (ht₀ : t₀ ∈ Set.Icc a b) : ∀ t ∈ Set.Icc a b, periodicKdVH3Energy T (u t) ≤
        periodicKdVH3Energy T (u t₀) * Real.exp (7 * |α| * M * |t - t₀|) := by
  let E : ℝ → ℝ := fun s ↦ periodicKdVH3Energy T (u s)
  let E' : ℝ → ℝ :=
    fun s ↦ -7 * α * ∫ x in (0 : ℝ)..T, deriv (u s) x * iteratedDeriv 3 (u s) x ^ 2
  have hEdiff : ∀ s : ℝ, HasDerivAt E (E' s) s := hasDerivAt_periodicKdVH3Energy hu hper hsol
  have hEcont : ContinuousOn E (Set.Icc a b) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hEdiff s).continuousAt).continuousOn
  have hEnonneg : ∀ s : ℝ, 0 ≤ E s := fun s ↦ periodicKdVH3Energy_nonneg hT (u s)
  have hbound : ∀ s ∈ Set.Ioo a b, ‖E' s‖ ≤ (7 * |α| * M) * ‖E s‖ + 0 := fun s hs ↦ by
    have hs_cc : s ∈ Set.Icc a b := Ioo_subset_Icc_self hs
    have hs6 : ContDiff ℝ 6 (u s) := hu.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    have hu1_cont : Continuous (deriv (u s)) := hs6.continuous_deriv (by norm_num)
    have hu3_cont : Continuous (iteratedDeriv 3 (u s)) :=
      hs6.continuous_iteratedDeriv 3 (by norm_num)
    have habs_int : |∫ x in (0 : ℝ)..T, deriv (u s) x * iteratedDeriv 3 (u s) x ^ 2| ≤
        ∫ x in (0 : ℝ)..T, |deriv (u s) x| * iteratedDeriv 3 (u s) x ^ 2 :=
      (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun x ↦ deriv (u s) x * iteratedDeriv 3 (u s) x ^ 2) hT).trans_eq
        (intervalIntegral.integral_congr fun x _ ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (iteratedDeriv 3 (u s) x))])
    have hmono : ∫ x in (0 : ℝ)..T, |deriv (u s) x| * iteratedDeriv 3 (u s) x ^ 2 ≤ M * E s := by
      have hm : ∫ x in (0 : ℝ)..T, |deriv (u s) x| * iteratedDeriv 3 (u s) x ^ 2 ≤
          ∫ x in (0 : ℝ)..T, M * iteratedDeriv 3 (u s) x ^ 2 :=
        intervalIntegral.integral_mono_on (μ := volume) hT
          ((by fun_prop :
            Continuous fun x ↦ |deriv (u s) x| * iteratedDeriv 3 (u s) x ^ 2).intervalIntegrable
            0 T)
          ((by fun_prop :
            Continuous fun x ↦ M * iteratedDeriv 3 (u s) x ^ 2).intervalIntegrable 0 T)
          fun x hx ↦ mul_le_mul_of_nonneg_right (hslope s hs_cc x hx) (sq_nonneg _)
      rwa [intervalIntegral.integral_const_mul, ← periodicKdVH3Energy_def] at hm
    simp only [E', Real.norm_eq_abs, abs_of_nonneg (hEnonneg s), add_zero]
    rw [abs_mul, abs_mul, show |(-7 : ℝ)| = 7 by norm_num]
    calc 7 * |α| * |∫ x in (0 : ℝ)..T, deriv (u s) x * iteratedDeriv 3 (u s) x ^ 2|
        ≤ 7 * |α| * (M * E s) :=
          mul_le_mul_of_nonneg_left (habs_int.trans hmono) (by positivity)
      _ = 7 * |α| * M * E s := by ring
  intro t ht
  have hg := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ht₀ hEcont
    (fun s _ ↦ hEdiff s) le_rfl hbound t ht
  simpa only [E, Real.norm_eq_abs, abs_of_nonneg (hEnonneg _), gronwallBound_ε0] using hg

/-- **Intrinsic global-in-time $H^3$ a priori estimate from initial data.** For `0 < T`, `β ≠ 0`,
`α : ℝ`, any jointly `C^6`, spatially `T`-periodic classical KdV solution `u`, any initial time
`t₀ : ℝ`, and *every* time `t : ℝ` (with zero assumption on `u` at times `s ≠ t₀`),
`periodicKdVH3Energy T (u t)` grows at most exponentially with rate controlled solely by `u t₀`. -/
theorem periodicKdVH3Energy_le_initial_exp {T β : ℝ} (hT : 0 < T) (hβ : β ≠ 0) (α : ℝ)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 6 (Function.uncurry u))
    (hper : ∀ t : ℝ, Function.Periodic (u t) T) (hsol : IsKdVSolution β α u) (t₀ t : ℝ) :
    periodicKdVH3Energy T (u t) ≤ periodicKdVH3Energy T (u t₀) *
      Real.exp (7 * |α| *
        (periodicKdVH1Bound T β α (u t₀) * periodicKdVH2Bound T β α (u t₀)) ^ (1 / 4 : ℝ) *
        |t - t₀|) := by
  set P := periodicKdVH1Bound T β α (u t₀) * periodicKdVH2Bound T β α (u t₀)
  set M₀ := P ^ (1 / 4 : ℝ)
  have hP0 : 0 ≤ P := mul_nonneg (periodicKdVH1Bound_nonneg hT.le β α (u t₀))
    (periodicKdVH2Bound_nonneg T β α (u t₀))
  have hM₀ : 0 ≤ M₀ := Real.rpow_nonneg hP0 _
  have hM₀_sq : M₀ ^ 2 = √P := by
    dsimp only [M₀]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP0, Real.sqrt_eq_rpow]; norm_num
  have hslope_all : ∀ s ∈ Set.Icc (min t t₀) (max t t₀), ∀ x ∈ Set.Icc (0 : ℝ) T,
      |deriv (u s) x| ≤ M₀ := fun s _ x _ ↦ by
    have hsq : |deriv (u s) x| ^ 2 ≤ M₀ ^ 2 := by
      rw [sq_abs, hM₀_sq]
      exact periodic_deriv_sq_apply_le_initial hT hβ α (hu.of_le (by norm_num)) hper hsol t₀ s x
    exact (abs_le_of_sq_le_sq' hsq hM₀).2
  exact periodicKdVH3Energy_le_mul_exp hT.le hu hper hsol hslope_all
    ⟨min_le_right t t₀, le_max_right t t₀⟩ t ⟨min_le_left t t₀, le_max_left t t₀⟩

/-! ### Non-vacuity witness -/

/-- **Active non-constant periodic $H^3$ KdV flow witness.** For any `β ≠ 0`, the smooth
`1`-periodic linear Airy traveling wave `u t x = Real.sin (2 * π * x + 8 * π ^ 3 * β * t)` solves
`IsKdVSolution β 0 u` globally on `ℝ × ℝ`, satisfies `ContDiff ℝ 6 (Function.uncurry u)` and
spatial `1`-periodicity at every time `t`, has strictly positive initial homogeneous $\dot{H}^3$
energy `0 < periodicKdVH3Energy 1 (u 0)`, and satisfies `periodicKdVH3Energy_le_initial_exp` for all
`t₀ t : ℝ`. -/
theorem exists_periodic_kdvSolution_pos_h3Energy {β : ℝ} (hβ : β ≠ 0) :
    ∃ u : ℝ → ℝ → ℝ, ContDiff ℝ 6 (Function.uncurry u) ∧
      (∀ t : ℝ, Function.Periodic (u t) 1) ∧ IsKdVSolution β 0 u ∧
      0 < periodicKdVH3Energy 1 (u 0) ∧
      ∀ t₀ t : ℝ, periodicKdVH3Energy 1 (u t) ≤ periodicKdVH3Energy 1 (u t₀) *
        Real.exp (7 * |(0 : ℝ)| *
          (periodicKdVH1Bound 1 β 0 (u t₀) * periodicKdVH2Bound 1 β 0 (u t₀)) ^ (1 / 4 : ℝ) *
          |t - t₀|) := by
  let u : ℝ → ℝ → ℝ := fun t x ↦ Real.sin (2 * π * x + 8 * π ^ 3 * β * t)
  have hu : ContDiff ℝ 6 (Function.uncurry u) := by
    dsimp [u, Function.uncurry]; fun_prop
  have hper : ∀ t : ℝ, Function.Periodic (u t) 1 := fun t x ↦ by
    dsimp only [u]
    rw [show 2 * π * (x + 1) + 8 * π ^ 3 * β * t =
        (2 * π * x + 8 * π ^ 3 * β * t) + 2 * π by ring,
      Real.sin_add_two_pi]
  let φ : ℝ → ℝ → ℝ := fun t y ↦ 2 * π * y + 8 * π ^ 3 * β * t
  have hdφ : ∀ t y : ℝ, HasDerivAt (φ t) (2 * π) y := fun t y ↦
    (((hasDerivAt_id y).const_mul (2 * π)).add
      (hasDerivAt_const y (8 * π ^ 3 * β * t))).congr_deriv (by ring)
  have hdu1 : ∀ t y : ℝ, HasDerivAt (u t) (2 * π * Real.cos (φ t y)) y := fun t y ↦
    ((Real.hasDerivAt_sin (φ t y)).comp y (hdφ t y)).congr_deriv (by ring)
  have hdu2 : ∀ t y : ℝ, HasDerivAt (deriv (u t)) (-(4 * π ^ 2) * Real.sin (φ t y)) y :=
    fun t y ↦ by
      rw [show deriv (u t) = fun z ↦ 2 * π * Real.cos (φ t z) from
        funext fun z ↦ (hdu1 t z).deriv]
      exact (((Real.hasDerivAt_cos (φ t y)).comp y (hdφ t y)).const_mul
        (2 * π)).congr_deriv (by ring)
  have hdu3 : ∀ t y : ℝ,
      HasDerivAt (iteratedDeriv 2 (u t)) (-(8 * π ^ 3) * Real.cos (φ t y)) y :=
    fun t y ↦ by
      have h2 : iteratedDeriv 2 (u t) = fun z ↦ -(4 * π ^ 2) * Real.sin (φ t z) := by
        ext z; rw [congr_fun (iteratedDeriv_succ (n := 1)) z, iteratedDeriv_one, (hdu2 t z).deriv]
      rw [h2]
      exact (((Real.hasDerivAt_sin (φ t y)).comp y (hdφ t y)).const_mul
        (-(4 * π ^ 2))).congr_deriv (by ring)
  have hd3 : ∀ t y : ℝ, iteratedDeriv 3 (u t) y = -(8 * π ^ 3) * Real.cos (φ t y) :=
    fun t y ↦ by rw [congr_fun (iteratedDeriv_succ (n := 2)) y, (hdu3 t y).deriv]
  have hdt : ∀ t x : ℝ, HasDerivAt (fun s ↦ u s x) ((8 * π ^ 3 * β) * Real.cos (φ t x)) t :=
    fun t x ↦ by
      have hp : HasDerivAt (fun s ↦ φ s x) (8 * π ^ 3 * β) t :=
        ((hasDerivAt_const t (2 * π * x)).add
          ((hasDerivAt_id t).const_mul (8 * π ^ 3 * β))).congr_deriv (by ring)
      exact ((Real.hasDerivAt_sin (φ t x)).comp t hp).congr_deriv
        (show Real.cos (φ t x) * (8 * π ^ 3 * β) = (8 * π ^ 3 * β) * Real.cos (φ t x) by ring)
  have hut (t : ℝ) : ContDiff ℝ 6 (u t) :=
    hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have hsol : IsKdVSolution β 0 u := by
    refine isKdVSolution_iff.mpr ⟨fun t x ↦ (hdt t x).differentiableAt,
      fun t ↦ (hut t).of_le (by norm_num), fun t x ↦ ?_⟩
    rw [(hdt t x).deriv, hd3 t x]; ring
  have hpos : 0 < periodicKdVH3Energy 1 (u 0) := by
    rw [periodicKdVH3Energy_def]
    refine intervalIntegral.integral_pos zero_lt_one
      ((((hut 0).continuous_iteratedDeriv 3 (by norm_num)).pow 2).continuousOn)
      (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [hd3 0 0, show φ 0 0 = 0 by dsimp only [φ]; ring, Real.cos_zero, mul_one, neg_sq]
    positivity
  exact ⟨u, hu, hper, hsol, hpos,
    fun t₀ t ↦ periodicKdVH3Energy_le_initial_exp zero_lt_one hβ 0 hu hper hsol t₀ t⟩

end PaperLib.PDE

end
