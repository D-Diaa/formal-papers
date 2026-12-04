module

public import TauCeti.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order to Second-Order ODE Reduction and Jacobian Error Propagation

Reusable theory for reducing first-order autonomous and non-autonomous ordinary differential
equations $y' = g(x, y)$ on real normed spaces to second-order differential equations
$y'' = G(x, y)$ via Fréchet and time differentiation, two-sided Grönwall equivalence for $C^1$
vector fields, coordinate Jacobian expansions on `Fin n → ℝ` and `EuclideanSpace ℝ (Fin n)`, and
exact one-step error propagation formulae via 1D mean-value derivatives, Banach-space averaged
Jacobians, row-wise coordinate mean-value Jacobians, and coupled `E × E` partial averaged
Jacobians.

## Main declarations

- `ODE.secondOrderRHSAuton`, `ODE.secondOrderRHSNonauto`: induced second-order right-hand sides
  $g'(y) g(y)$ and $\partial_x g(x, y) + \partial_y g(x, y) g(x, y)$.
- `ODE.hasDerivAt_secondOrderRHSAuton`, `ODE.hasDerivAt_deriv_secondOrderRHSAuton`,
  `ODE.hasDerivAt_secondOrderRHSNonauto`, `ODE.hasDerivAt_deriv_secondOrderRHSNonauto`: forward
  differentiation along solutions of $y' = g(y)$ and $y' = g(t, y)$.
- `ODE.eq_of_secondOrderRHSAuton_of_contDiff`,
  `ODE.hasDerivAt_of_secondOrderRHSAuton_of_contDiff`,
  `ODE.eq_of_secondOrderRHSNonauto_of_contDiff`,
  `ODE.hasDerivAt_of_secondOrderRHSNonauto_of_contDiff`,
  `ODE.isSolution_firstOrder_iff_secondOrderAuton`,
  `ODE.isSolution_firstOrder_iff_secondOrderNonauto`: two-sided Grönwall equivalence between
  first-order and reduced second-order initial value problems for $C^1$ vector fields.
- `ODE.secondOrderRHSAuton_pi_apply`, `ODE.secondOrderRHSNonauto_pi_apply`,
  `ODE.secondOrderRHSAuton_euclidean_apply`, `ODE.secondOrderRHSNonauto_euclidean_apply`:
  coordinate Jacobian expansions on `Fin n → ℝ` and `EuclideanSpace ℝ (Fin n)`.
- `NumericalAnalysis.exists_mem_uIoo_step_err_eq_local_add_deriv`,
  `NumericalAnalysis.exists_mem_uIcc_step_err_eq_local_add_deriv`: scalar 1D mean-value error
  propagation along one explicit Euler-type step.
- `NumericalAnalysis.avgJacobian`, `NumericalAnalysis.avgJacobian_apply`,
  `NumericalAnalysis.avgJacobian_apply_of_continuousOn`,
  `NumericalAnalysis.step_err_eq_local_add_avgJacobian`,
  `NumericalAnalysis.step_err_eq_local_add_avgJacobian_of_contDiff`: Banach-space averaged-Jacobian
  error propagation.
- `NumericalAnalysis.exists_row_mem_uIcc_step_err_eq_local_add_jacobian`: coordinate row-wise
  mean-value Jacobian error propagation on `Fin n → ℝ`.
- `NumericalAnalysis.avgPartialFst`, `NumericalAnalysis.avgPartialSnd`,
  `NumericalAnalysis.avgPartialFst_apply`, `NumericalAnalysis.avgPartialFst_apply_of_contDiff`,
  `NumericalAnalysis.avgPartialSnd_apply`, `NumericalAnalysis.avgPartialSnd_apply_of_contDiff`,
  `NumericalAnalysis.sub_eq_avgPartialFst_add_avgPartialSnd`,
  `NumericalAnalysis.coupled_pos_step_err_eq_local_add_avgPartial`,
  `NumericalAnalysis.coupled_vel_step_err_eq_local_add_avgPartial`,
  `NumericalAnalysis.coupled_step_err_eq_local_add_integral`: coupled `E × E` averaged partial
  Jacobian error propagation for position-velocity steppers.
-/

public section

open MeasureTheory Set

/-! ### First-Order to Second-Order ODE Reduction -/

namespace ODE

section SecondOrderReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Induced second-order right-hand side `(fderiv ℝ g y) (g y)` associated with an autonomous
first-order ODE `y' = g(y)`. -/
@[expose]
noncomputable def secondOrderRHSAuton (g : E → E) (y : E) : E :=
  fderiv ℝ g y (g y)

lemma secondOrderRHSAuton_def (g : E → E) :
    secondOrderRHSAuton g = fun y ↦ fderiv ℝ g y (g y) := rfl

@[simp, grind =] lemma secondOrderRHSAuton_apply (g : E → E) (y : E) :
    secondOrderRHSAuton g y = fderiv ℝ g y (g y) := rfl

/-- Induced second-order right-hand side `∂_x g(x, y) + ∂_y g(x, y) g(x, y)` associated with a
non-autonomous first-order ODE `y' = g(x, y)`. -/
@[expose]
noncomputable def secondOrderRHSNonauto (g : ℝ → E → E) (x : ℝ) (y : E) : E :=
  deriv (fun s ↦ g s y) x + fderiv ℝ (g x) y (g x y)

lemma secondOrderRHSNonauto_def (g : ℝ → E → E) :
    secondOrderRHSNonauto g =
      fun x y ↦ deriv (fun s ↦ g s y) x + fderiv ℝ (g x) y (g x y) := rfl

@[simp, grind =] lemma secondOrderRHSNonauto_apply (g : ℝ → E → E) (x : ℝ) (y : E) :
    secondOrderRHSNonauto g x y =
      deriv (fun s ↦ g s y) x + fderiv ℝ (g x) y (g x y) := rfl

/-- Forward differentiation of an autonomous first-order ODE solution `y' = g(y)` yields
`d/dt (g(y(t))) = secondOrderRHSAuton g (y(t))`. -/
theorem hasDerivAt_secondOrderRHSAuton {g : E → E} {y : ℝ → E}
    (hg : Differentiable ℝ g) (hy : ∀ t, HasDerivAt y (g (y t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ g (y s)) (secondOrderRHSAuton g (y t)) t :=
  (hg (y t)).hasFDerivAt.comp_hasDerivAt t (hy t)

/-- If `y` satisfies `y' = g(y)` everywhere for differentiable `g`, then `deriv y` satisfies
`(deriv y)' = secondOrderRHSAuton g (y t)` everywhere. -/
theorem hasDerivAt_deriv_secondOrderRHSAuton {g : E → E} {y : ℝ → E}
    (hg : Differentiable ℝ g) (hy : ∀ t, HasDerivAt y (g (y t)) t) (t : ℝ) :
    HasDerivAt (deriv y) (secondOrderRHSAuton g (y t)) t := by
  have hderiv : deriv y = fun s ↦ g (y s) := funext fun s ↦ (hy s).deriv
  rw [hderiv]
  exact hasDerivAt_secondOrderRHSAuton hg hy t

private lemma hasDerivAt_uncurry_comp {g : ℝ → E → E} {y : ℝ → E} {t : ℝ} {v : E}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t, y t)) (hy : HasDerivAt y v t) :
    deriv (fun s ↦ g s (y t)) t = fderiv ℝ (Function.uncurry g) (t, y t) (1, 0) ∧
      fderiv ℝ (g t) (y t) =
        (fderiv ℝ (Function.uncurry g) (t, y t)).comp (ContinuousLinearMap.inr ℝ ℝ E) ∧
      HasDerivAt (fun s ↦ g s (y s)) (deriv (fun s ↦ g s (y t)) t + fderiv ℝ (g t) (y t) v) t := by
  have htime : HasDerivAt (fun s ↦ g s (y t))
      (fderiv ℝ (Function.uncurry g) (t, y t) (1, 0)) t := by
    simpa [Function.comp_def] using
      hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (y t)))
  have hspace : HasFDerivAt (g t)
      ((fderiv ℝ (Function.uncurry g) (t, y t)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (y t) := by
    simpa [Function.comp_def] using
      hg.hasFDerivAt.comp (y t) (hasFDerivAt_prodMk_right t (y t))
  have hfull : HasDerivAt (fun s ↦ g s (y s))
      (fderiv ℝ (Function.uncurry g) (t, y t) (1, v)) t := by
    simpa [Function.comp_def] using
      hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hy)
  refine ⟨htime.deriv, hspace.fderiv, ?_⟩
  rw [htime.deriv, hspace.fderiv]
  convert hfull using 1
  have hsplit : (1, v) = ((1 : ℝ), (0 : E)) + (0, v) := by ext <;> simp
  rw [hsplit, map_add]
  rfl

/-- Forward differentiation of a non-autonomous first-order ODE solution `y' = g(t, y)` yields
`d/dt (g(t, y(t))) = secondOrderRHSNonauto g t (y(t))`. -/
theorem hasDerivAt_secondOrderRHSNonauto {g : ℝ → E → E} {y : ℝ → E}
    (hg : ∀ t, DifferentiableAt ℝ (Function.uncurry g) (t, y t))
    (hy : ∀ t, HasDerivAt y (g t (y t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ g s (y s)) (secondOrderRHSNonauto g t (y t)) t :=
  (hasDerivAt_uncurry_comp (hg t) (hy t)).2.2

/-- If `y` satisfies `y' = g(t, y)` everywhere and `Function.uncurry g` is differentiable along
`(t, y t)`, then `deriv y` satisfies `(deriv y)' = secondOrderRHSNonauto g t (y t)` everywhere. -/
theorem hasDerivAt_deriv_secondOrderRHSNonauto {g : ℝ → E → E} {y : ℝ → E}
    (hg : ∀ t, DifferentiableAt ℝ (Function.uncurry g) (t, y t))
    (hy : ∀ t, HasDerivAt y (g t (y t)) t) (t : ℝ) :
    HasDerivAt (deriv y) (secondOrderRHSNonauto g t (y t)) t := by
  have hderiv : deriv y = fun s ↦ g s (y s) := funext fun s ↦ (hy s).deriv
  rw [hderiv]
  exact hasDerivAt_secondOrderRHSNonauto hg hy t

/-- Grönwall converse for autonomous second-order reduction: if `g` is `C^1`, `y' = v`,
`v' = secondOrderRHSAuton g y`, and `v x₀ = g (y x₀)`, then `v t = g (y t)` for all `t : ℝ`. -/
theorem eq_of_secondOrderRHSAuton_of_contDiff {g : E → E} (hg : ContDiff ℝ 1 g)
    {y v : ℝ → E} (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (secondOrderRHSAuton g (y t)) t) {x₀ : ℝ} (hv₀ : v x₀ = g (y x₀)) :
    ∀ t, v t = g (y t) := by
  intro t
  let z : ℝ → E := fun s ↦ v s - g (y s)
  have hgdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hz_deriv : ∀ s, HasDerivAt z (-fderiv ℝ g (y s) (z s)) s := by
    intro s
    have hcomp : HasDerivAt (fun r ↦ g (y r)) (fderiv ℝ g (y s) (v s)) s :=
      (hgdiff (y s)).hasFDerivAt.comp_hasDerivAt s (hy s)
    have hsub : HasDerivAt z (secondOrderRHSAuton g (y s) - fderiv ℝ g (y s) (v s)) s :=
      (hv s).sub hcomp
    refine hsub.congr_deriv ?_
    rw [secondOrderRHSAuton_apply, ← map_sub, ← map_neg, neg_sub]
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hy s).continuousAt
  have hfderiv_cont : Continuous (fun s ↦ ‖fderiv ℝ g (y s)‖) :=
    ((hg.continuous_fderiv one_ne_zero).comp hy_cont).norm
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc : IsCompact (Icc (min t x₀) (max t x₀))).exists_bound_of_continuousOn
      hfderiv_cont.continuousOn
  have hz_zero : ∀ s ∈ Icc (min t x₀) (max t x₀), z s = 0 := by
    refine TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K)
      (fun s _ ↦ (hz_deriv s).hasDerivWithinAt) (fun s hs ↦ ?_)
      ⟨min_le_right t x₀, le_max_right t x₀⟩ (sub_eq_zero.mpr hv₀)
    have hnorm : ‖-fderiv ℝ g (y s) (z s)‖ ≤ ‖fderiv ℝ g (y s)‖ * ‖z s‖ := by
      rw [norm_neg]
      exact (fderiv ℝ g (y s)).le_opNorm (z s)
    have hKs : ‖fderiv ℝ g (y s)‖ ≤ K := by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hK s hs
    exact hnorm.trans (mul_le_mul_of_nonneg_right hKs (norm_nonneg (z s)))
  exact sub_eq_zero.mp (hz_zero t ⟨min_le_left t x₀, le_max_left t x₀⟩)

/-- Under the hypotheses of `eq_of_secondOrderRHSAuton_of_contDiff`, `y` solves the first-order
autonomous ODE `HasDerivAt y (g (y t)) t` for every `t : ℝ`. -/
theorem hasDerivAt_of_secondOrderRHSAuton_of_contDiff {g : E → E} (hg : ContDiff ℝ 1 g)
    {y v : ℝ → E} (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (secondOrderRHSAuton g (y t)) t) {x₀ : ℝ} (hv₀ : v x₀ = g (y x₀)) :
    ∀ t, HasDerivAt y (g (y t)) t := fun t ↦ by
  rw [← eq_of_secondOrderRHSAuton_of_contDiff hg hy hv hv₀ t]
  exact hy t

/-- Grönwall converse for non-autonomous second-order reduction: if `Function.uncurry g` is `C^1`,
`y' = v`, `v' = secondOrderRHSNonauto g t (y t)`, and `v x₀ = g x₀ (y x₀)`, then
`v t = g t (y t)` for all `t : ℝ`. -/
theorem eq_of_secondOrderRHSNonauto_of_contDiff {g : ℝ → E → E}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) {y v : ℝ → E} (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (secondOrderRHSNonauto g t (y t)) t) {x₀ : ℝ}
    (hv₀ : v x₀ = g x₀ (y x₀)) :
    ∀ t, v t = g t (y t) := by
  intro t
  let G : ℝ × E → E := Function.uncurry g
  let z : ℝ → E := fun s ↦ v s - g s (y s)
  have hGdiff : Differentiable ℝ G := hg.differentiable one_ne_zero
  have hz_deriv : ∀ s, HasDerivAt z (-fderiv ℝ G (s, y s) (0, z s)) s := by
    intro s
    obtain ⟨_, hsp, hcomp⟩ := hasDerivAt_uncurry_comp (hGdiff (s, y s)) (hy s)
    have hsub : HasDerivAt z (secondOrderRHSNonauto g s (y s) -
        (deriv (fun r ↦ g r (y s)) s + fderiv ℝ (g s) (y s) (v s))) s :=
      (hv s).sub hcomp
    refine hsub.congr_deriv ?_
    have hsec : secondOrderRHSNonauto g s (y s) -
        (deriv (fun r ↦ g r (y s)) s + fderiv ℝ (g s) (y s) (v s)) =
        fderiv ℝ (g s) (y s) (g s (y s)) - fderiv ℝ (g s) (y s) (v s) := by
      rw [secondOrderRHSNonauto_apply]
      abel
    rw [hsec, ← map_sub, hsp, ContinuousLinearMap.comp_apply, ← map_neg]
    congr 1
    ext <;> simp [z]
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hy s).continuousAt
  have hfderiv_cont : Continuous (fun s ↦ ‖fderiv ℝ G (s, y s)‖) :=
    ((hg.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk hy_cont)).norm
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc : IsCompact (Icc (min t x₀) (max t x₀))).exists_bound_of_continuousOn
      hfderiv_cont.continuousOn
  have hz_zero : ∀ s ∈ Icc (min t x₀) (max t x₀), z s = 0 := by
    refine TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K)
      (fun s _ ↦ (hz_deriv s).hasDerivWithinAt) (fun s hs ↦ ?_)
      ⟨min_le_right t x₀, le_max_right t x₀⟩ (sub_eq_zero.mpr hv₀)
    have hnorm0 : ‖((0 : ℝ), z s)‖ = ‖z s‖ := by
      simp [Prod.norm_def]
    have hnorm : ‖-fderiv ℝ G (s, y s) (0, z s)‖ ≤ ‖fderiv ℝ G (s, y s)‖ * ‖z s‖ := by
      rw [norm_neg, ← hnorm0]
      exact (fderiv ℝ G (s, y s)).le_opNorm (0, z s)
    have hKs : ‖fderiv ℝ G (s, y s)‖ ≤ K := by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hK s hs
    exact hnorm.trans (mul_le_mul_of_nonneg_right hKs (norm_nonneg (z s)))
  exact sub_eq_zero.mp (hz_zero t ⟨min_le_left t x₀, le_max_left t x₀⟩)

/-- Under the hypotheses of `eq_of_secondOrderRHSNonauto_of_contDiff`, `y` solves the
non-autonomous first-order ODE `HasDerivAt y (g t (y t)) t` for every `t : ℝ`. -/
theorem hasDerivAt_of_secondOrderRHSNonauto_of_contDiff {g : ℝ → E → E}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) {y v : ℝ → E} (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (secondOrderRHSNonauto g t (y t)) t) {x₀ : ℝ}
    (hv₀ : v x₀ = g x₀ (y x₀)) :
    ∀ t, HasDerivAt y (g t (y t)) t := fun t ↦ by
  rw [← eq_of_secondOrderRHSNonauto_of_contDiff hg hy hv hv₀ t]
  exact hy t

/-- Two-sided equivalence between solving the autonomous first-order IVP `y' = g(y)`, `y(x₀) = y₀`
and the reduced second-order IVP `y'' = g'(y) g(y)`, `y(x₀) = y₀`, `y'(x₀) = g(y₀)` for a `C^1`
vector field `g`. -/
theorem isSolution_firstOrder_iff_secondOrderAuton {g : E → E} (hg : ContDiff ℝ 1 g)
    (y : ℝ → E) (x₀ : ℝ) (y₀ : E) :
    (y x₀ = y₀ ∧ ∀ t, HasDerivAt y (g (y t)) t) ↔
      (y x₀ = y₀ ∧ deriv y x₀ = g y₀ ∧ Differentiable ℝ y ∧
        ∀ t, HasDerivAt (deriv y) (secondOrderRHSAuton g (y t)) t) := by
  constructor
  · rintro ⟨hy0, hy⟩
    refine ⟨hy0, ?_, fun t ↦ (hy t).differentiableAt,
      hasDerivAt_deriv_secondOrderRHSAuton (hg.differentiable one_ne_zero) hy⟩
    rw [(hy x₀).deriv, hy0]
  · rintro ⟨hy0, hdy0, hydiff, hdd⟩
    refine ⟨hy0, hasDerivAt_of_secondOrderRHSAuton_of_contDiff hg (x₀ := x₀)
      (fun t ↦ (hydiff t).hasDerivAt) hdd ?_⟩
    rw [hy0, hdy0]

/-- Two-sided equivalence between solving the non-autonomous first-order IVP `y' = g(t, y)`,
`y(x₀) = y₀` and the reduced second-order IVP `y'' = ∂_t g(t, y) + ∂_y g(t, y) g(t, y)`,
`y(x₀) = y₀`, `y'(x₀) = g(x₀, y₀)` when `Function.uncurry g` is `C^1`. -/
theorem isSolution_firstOrder_iff_secondOrderNonauto {g : ℝ → E → E}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (y : ℝ → E) (x₀ : ℝ) (y₀ : E) :
    (y x₀ = y₀ ∧ ∀ t, HasDerivAt y (g t (y t)) t) ↔
      (y x₀ = y₀ ∧ deriv y x₀ = g x₀ y₀ ∧ Differentiable ℝ y ∧
        ∀ t, HasDerivAt (deriv y) (secondOrderRHSNonauto g t (y t)) t) := by
  constructor
  · rintro ⟨hy0, hy⟩
    have hdiff := hg.differentiable one_ne_zero
    refine ⟨hy0, ?_, fun t ↦ (hy t).differentiableAt,
      hasDerivAt_deriv_secondOrderRHSNonauto (fun t ↦ hdiff (t, y t)) hy⟩
    rw [(hy x₀).deriv, hy0]
  · rintro ⟨hy0, hdy0, hydiff, hdd⟩
    refine ⟨hy0, hasDerivAt_of_secondOrderRHSNonauto_of_contDiff hg (x₀ := x₀)
      (fun t ↦ (hydiff t).hasDerivAt) hdd ?_⟩
    rw [hy0, hdy0]

end SecondOrderReduction

section CoordinateJacobian

/-- Coordinate Jacobian expansion of `secondOrderRHSAuton` on `Fin n → ℝ`. -/
theorem secondOrderRHSAuton_pi_apply {n : ℕ} {g : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g y) (j : Fin n) :
    secondOrderRHSAuton g y j =
      ∑ i : Fin n, fderiv ℝ (fun u ↦ g u j) y (Pi.single i 1) * g y i := by
  rw [secondOrderRHSAuton_apply]
  conv_lhs => rw [pi_eq_sum_univ' (g y), map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_apply hg j, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, mul_comm]

/-- Coordinate Jacobian expansion of `secondOrderRHSNonauto` on `Fin n → ℝ`. -/
theorem secondOrderRHSNonauto_pi_apply {n : ℕ} {g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {x : ℝ}
    {y : Fin n → ℝ} (ht : DifferentiableAt ℝ (fun s ↦ g s y) x)
    (hy : DifferentiableAt ℝ (g x) y) (j : Fin n) :
    secondOrderRHSNonauto g x y j =
      deriv (fun s ↦ g s y j) x +
        ∑ i : Fin n, fderiv ℝ (fun u ↦ g x u j) y (Pi.single i 1) * g x y i := by
  rw [secondOrderRHSNonauto_apply, Pi.add_apply]
  have hdt : deriv (fun s ↦ g s y) x j = deriv (fun s ↦ g s y j) x := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt
      (x := g x y)
    exact (hp.comp_hasDerivAt x ht.hasDerivAt).deriv.symm
  rw [hdt]
  congr 1
  conv_lhs => rw [pi_eq_sum_univ' (g x y), map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_apply hy j, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, mul_comm]

/-- Coordinate Jacobian expansion of `secondOrderRHSAuton` on `EuclideanSpace ℝ (Fin n)` using the
canonical orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ`. -/
theorem secondOrderRHSAuton_euclidean_apply {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g y) (j : Fin n) :
    secondOrderRHSAuton g y j =
      ∑ i : Fin n,
        fderiv ℝ (fun u ↦ g u j) y (EuclideanSpace.basisFun (Fin n) ℝ i) * g y i := by
  rw [secondOrderRHSAuton_apply]
  have hgy : g y = ∑ i : Fin n, g y i • EuclideanSpace.basisFun (Fin n) ℝ i :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (g y)).symm
  conv_lhs => rw [hgy, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  have hproj : HasFDerivAt (fun u ↦ g u j)
      ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
        (fderiv ℝ g y)) y :=
    (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp y hg.hasFDerivAt
  rw [hproj.fderiv, ContinuousLinearMap.comp_apply, PiLp.proj_apply, mul_comm]

/-- Coordinate Jacobian expansion of `secondOrderRHSNonauto` on `EuclideanSpace ℝ (Fin n)` using
the canonical orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ`. -/
theorem secondOrderRHSNonauto_euclidean_apply {n : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (ht : DifferentiableAt ℝ (fun s ↦ g s y) x)
    (hy : DifferentiableAt ℝ (g x) y) (j : Fin n) :
    secondOrderRHSNonauto g x y j =
      deriv (fun s ↦ g s y j) x +
        ∑ i : Fin n,
          fderiv ℝ (fun u ↦ g x u j) y (EuclideanSpace.basisFun (Fin n) ℝ i) * g x y i := by
  rw [secondOrderRHSNonauto_apply, PiLp.add_apply]
  have hdt : deriv (fun s ↦ g s y) x j = deriv (fun s ↦ g s y j) x := by
    have hp := (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt (x := g x y)
    exact (hp.comp_hasDerivAt x ht.hasDerivAt).deriv.symm
  rw [hdt]
  congr 1
  have hgy : g x y = ∑ i : Fin n, g x y i • EuclideanSpace.basisFun (Fin n) ℝ i :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (g x y)).symm
  conv_lhs => rw [hgy, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  have hproj : HasFDerivAt (fun u ↦ g x u j)
      ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
        (fderiv ℝ (g x) y)) y :=
    (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp y hy.hasFDerivAt
  rw [hproj.fderiv, ContinuousLinearMap.comp_apply, PiLp.proj_apply, mul_comm]

end CoordinateJacobian

end ODE

/-! ### Stepwise Jacobian Error Propagation -/

namespace NumericalAnalysis

section ScalarMVT

/-- Scalar 1D mean-value error propagation on `Set.uIoo y₀ w₀` when `y₀ ≠ w₀`:
`w₁ - y₁ = ε + (1 + h * deriv (F x₀) ξ) * (w₀ - y₀)` for `w₁ = w₀ + h * F x₀ w₀` and
`ε = (y₀ + h * F x₀ y₀) - y₁`. -/
theorem exists_mem_uIoo_step_err_eq_local_add_deriv (F : ℝ → ℝ → ℝ) (x₀ h y₀ y₁ w₀ : ℝ)
    (hyw : y₀ ≠ w₀) (hcont : ContinuousOn (F x₀) (Set.uIcc y₀ w₀))
    (hdiff : ∀ z ∈ Set.uIoo y₀ w₀, DifferentiableAt ℝ (F x₀) z) :
    ∃ ξ ∈ Set.uIoo y₀ w₀,
      (w₀ + h * F x₀ w₀) - y₁ =
        ((y₀ + h * F x₀ y₀) - y₁) + (1 + h * deriv (F x₀) ξ) * (w₀ - y₀) := by
  have hmvt : ∃ ξ ∈ Set.uIoo y₀ w₀,
      deriv (F x₀) ξ = (F x₀ w₀ - F x₀ y₀) / (w₀ - y₀) := by
    rcases lt_or_gt_of_ne hyw with hlt | hgt
    · rw [Set.uIcc_of_le hlt.le] at hcont
      rw [Set.uIoo_of_le hlt.le] at hdiff ⊢
      exact exists_deriv_eq_slope (F x₀) hlt hcont
        (fun z hz ↦ (hdiff z hz).differentiableWithinAt)
    · rw [Set.uIcc_of_ge hgt.le] at hcont
      rw [Set.uIoo_of_ge hgt.le] at hdiff ⊢
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (F x₀) hgt hcont
        (fun z hz ↦ (hdiff z hz).differentiableWithinAt)
      refine ⟨ξ, hξ, ?_⟩
      rw [hslope]
      have hne1 : w₀ - y₀ ≠ 0 := sub_ne_zero.mpr hyw.symm
      have hne2 : y₀ - w₀ ≠ 0 := sub_ne_zero.mpr hyw
      field_simp
      ring
  obtain ⟨ξ, hξ, hslope⟩ := hmvt
  refine ⟨ξ, hξ, ?_⟩
  have hne : w₀ - y₀ ≠ 0 := sub_ne_zero.mpr hyw.symm
  have hdiffF : deriv (F x₀) ξ * (w₀ - y₀) = F x₀ w₀ - F x₀ y₀ := by
    rw [hslope, div_mul_cancel₀ _ hne]
  calc (w₀ + h * F x₀ w₀) - y₁
      = ((y₀ + h * F x₀ y₀) - y₁) + (w₀ - y₀) + h * (F x₀ w₀ - F x₀ y₀) := by ring
    _ = ((y₀ + h * F x₀ y₀) - y₁) + (w₀ - y₀) + h * (deriv (F x₀) ξ * (w₀ - y₀)) := by
        rw [hdiffF]
    _ = ((y₀ + h * F x₀ y₀) - y₁) + (1 + h * deriv (F x₀) ξ) * (w₀ - y₀) := by ring

/-- Scalar 1D mean-value error propagation on `Set.uIcc y₀ w₀`:
`w₁ - y₁ = ε + (1 + h * deriv (F x₀) ξ) * (w₀ - y₀)` for `w₁ = w₀ + h * F x₀ w₀` and
`ε = (y₀ + h * F x₀ y₀) - y₁`. -/
theorem exists_mem_uIcc_step_err_eq_local_add_deriv (F : ℝ → ℝ → ℝ) (x₀ h y₀ y₁ w₀ : ℝ)
    (hcont : ContinuousOn (F x₀) (Set.uIcc y₀ w₀))
    (hdiff : ∀ z ∈ interior (Set.uIcc y₀ w₀), DifferentiableAt ℝ (F x₀) z) :
    ∃ ξ ∈ Set.uIcc y₀ w₀,
      (w₀ + h * F x₀ w₀) - y₁ =
        ((y₀ + h * F x₀ y₀) - y₁) + (1 + h * deriv (F x₀) ξ) * (w₀ - y₀) := by
  by_cases hyw : y₀ = w₀
  · subst hyw
    refine ⟨y₀, Set.left_mem_uIcc, ?_⟩
    ring
  · have hdiff' : ∀ z ∈ Set.uIoo y₀ w₀, DifferentiableAt ℝ (F x₀) z := by
      intro z hz
      apply hdiff z
      change z ∈ interior (Set.Icc (min y₀ w₀) (max y₀ w₀))
      rwa [interior_Icc]
    obtain ⟨ξ, hξ, heq⟩ := exists_mem_uIoo_step_err_eq_local_add_deriv F x₀ h y₀ y₁ w₀ hyw
      hcont hdiff'
    exact ⟨ξ, Set.Ioo_subset_Icc_self hξ, heq⟩

end ScalarMVT

section BanachAvgJacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Segment-averaged Fréchet Jacobian `∫ t in 0..1, fderiv ℝ G (y₀ + t • Δ)` in `E →L[ℝ] E`. -/
@[expose]
noncomputable def avgJacobian (G : E → E) (y₀ Δ : E) : E →L[ℝ] E :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ G (y₀ + t • Δ)

lemma avgJacobian_def (G : E → E) (y₀ Δ : E) :
    avgJacobian G y₀ Δ = ∫ t in (0 : ℝ)..1, fderiv ℝ G (y₀ + t • Δ) := rfl

/-- Evaluation of the averaged Jacobian `avgJacobian G y₀ Δ` at a vector `v : E` when the
derivative along the segment is interval-integrable on `[0, 1]`. -/
theorem avgJacobian_apply {G : E → E} {y₀ Δ : E}
    (hint : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ G (y₀ + t • Δ)) volume 0 1) (v : E) :
    avgJacobian G y₀ Δ v = ∫ t in (0 : ℝ)..1, fderiv ℝ G (y₀ + t • Δ) v :=
  ContinuousLinearMap.intervalIntegral_apply hint v

/-- Evaluation of `avgJacobian G y₀ Δ` at `v : E` when `t ↦ fderiv ℝ G (y₀ + t • Δ)` is
continuous on `[0, 1]`. -/
theorem avgJacobian_apply_of_continuousOn {G : E → E} {y₀ Δ : E}
    (hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ G (y₀ + t • Δ)) (Set.Icc 0 1)) (v : E) :
    avgJacobian G y₀ Δ v = ∫ t in (0 : ℝ)..1, fderiv ℝ G (y₀ + t • Δ) v :=
  avgJacobian_apply (hcont.intervalIntegrable_of_Icc zero_le_one) v

/-- Banach-space one-step error propagation via the averaged Jacobian: for `w₁ = w₀ + h • F x₀ w₀`
and `ε = (y₀ + h • F x₀ y₀) - y₁`,
`w₁ - y₁ = ε + (ContinuousLinearMap.id ℝ E + h • avgJacobian (F x₀) y₀ (w₀ - y₀)) (w₀ - y₀)`. -/
theorem step_err_eq_local_add_avgJacobian [CompleteSpace E] (F : ℝ → E → E) (x₀ h : ℝ)
    (y₀ y₁ w₀ : E)
    (hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (F x₀) (y₀ + t • (w₀ - y₀))) (Set.Icc 0 1))
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (F x₀) (y₀ + t • (w₀ - y₀))) :
    (w₀ + h • F x₀ w₀) - y₁ =
      ((y₀ + h • F x₀ y₀) - y₁) +
        (ContinuousLinearMap.id ℝ E + h • avgJacobian (F x₀) y₀ (w₀ - y₀)) (w₀ - y₀) := by
  let Δ : E := w₀ - y₀
  have hseg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F x₀ (y₀ + s • Δ))
        (fderiv ℝ (F x₀) (y₀ + t • Δ) Δ) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := (Set.uIcc_of_le (α := ℝ) zero_le_one) ▸ ht
    have hline : HasDerivAt (fun s : ℝ ↦ y₀ + s • Δ) Δ t := by
      simpa using ((hasDerivAt_id t).smul_const Δ).const_add y₀
    exact (hdiff t ht').hasFDerivAt.comp_hasDerivAt t hline
  have hseg_cont :
      ContinuousOn (fun t : ℝ ↦ fderiv ℝ (F x₀) (y₀ + t • Δ) Δ) (Set.Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ E Δ).continuous.comp_continuousOn hcont
  have hftc : (∫ t in (0 : ℝ)..1, fderiv ℝ (F x₀) (y₀ + t • Δ) Δ) =
      F x₀ (y₀ + (1 : ℝ) • Δ) - F x₀ (y₀ + (0 : ℝ) • Δ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hseg_deriv
      (hseg_cont.intervalIntegrable_of_Icc zero_le_one)
  have havg : avgJacobian (F x₀) y₀ Δ Δ = F x₀ w₀ - F x₀ y₀ := by
    rw [avgJacobian_apply_of_continuousOn hcont Δ, hftc]
    simp [Δ]
  rw [add_apply, ContinuousLinearMap.id_apply, smul_apply, havg, smul_sub]
  change w₀ + h • F x₀ w₀ - y₁ = y₀ + h • F x₀ y₀ - y₁ + (w₀ - y₀ + (h • F x₀ w₀ - h • F x₀ y₀))
  abel

/-- `ContDiff ℝ 1` specialization of `step_err_eq_local_add_avgJacobian`. -/
theorem step_err_eq_local_add_avgJacobian_of_contDiff [CompleteSpace E] (F : ℝ → E → E)
    (x₀ h : ℝ) (y₀ y₁ w₀ : E) (hF : ContDiff ℝ 1 (F x₀)) :
    (w₀ + h • F x₀ w₀) - y₁ =
      ((y₀ + h • F x₀ y₀) - y₁) +
        (ContinuousLinearMap.id ℝ E + h • avgJacobian (F x₀) y₀ (w₀ - y₀)) (w₀ - y₀) := by
  have hline_cont : Continuous (fun t : ℝ ↦ y₀ + t • (w₀ - y₀)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (F x₀) (y₀ + t • (w₀ - y₀))) (Set.Icc 0 1) :=
    ((hF.continuous_fderiv one_ne_zero).comp hline_cont).continuousOn
  exact step_err_eq_local_add_avgJacobian F x₀ h y₀ y₁ w₀ hcont
    (fun t _ ↦ hF.differentiable one_ne_zero _)

end BanachAvgJacobian

section CoordinateRowMVT

/-- Coordinate row-wise mean-value Jacobian error propagation on `Fin n → ℝ`: for each component
`j : Fin n`, there exists `t ∈ Set.Icc (0 : ℝ) 1` such that at `ξ_j = y₀ + t • (w₀ - y₀)`,
`(w₁ - y₁) j = ε j + (w₀ - y₀) j + h * ∑ i, ∂_i F_j(x₀, ξ_j) (w₀ - y₀)_i`. -/
theorem exists_row_mem_uIcc_step_err_eq_local_add_jacobian {n : ℕ}
    (F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ h : ℝ) (y₀ y₁ w₀ : Fin n → ℝ)
    (hF : Differentiable ℝ (F x₀)) (j : Fin n) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ((w₀ + h • F x₀ w₀) - y₁) j =
        ((y₀ + h • F x₀ y₀) - y₁) j + (w₀ - y₀) j +
          h * ∑ i : Fin n,
            fderiv ℝ (fun u ↦ F x₀ u j) (y₀ + t • (w₀ - y₀)) (Pi.single i 1) * (w₀ - y₀) i := by
  let Δ : Fin n → ℝ := w₀ - y₀
  let φ : ℝ → ℝ := fun t ↦ F x₀ (y₀ + t • Δ) j
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ (fun u ↦ F x₀ u j) (y₀ + t • Δ) Δ) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ y₀ + s • Δ) Δ t := by
      simpa using ((hasDerivAt_id t).smul_const Δ).const_add y₀
    have hFj : DifferentiableAt ℝ (fun u ↦ F x₀ u j) (y₀ + t • Δ) :=
      differentiableAt_pi.mp (hF (y₀ + t • Δ)) j
    simpa [φ, Function.comp_def] using hFj.hasFDerivAt.comp_hasDerivAt t hline
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt).continuousOn
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one hcont
    (fun s _ ↦ hφ_deriv s)
  refine ⟨t, Set.Ioo_subset_Icc_self ht, ?_⟩
  have hval : fderiv ℝ (fun u ↦ F x₀ u j) (y₀ + t • Δ) Δ = F x₀ w₀ j - F x₀ y₀ j := by
    simpa [φ, Δ] using hslope
  have hsum : fderiv ℝ (fun u ↦ F x₀ u j) (y₀ + t • Δ) Δ =
      ∑ i : Fin n, fderiv ℝ (fun u ↦ F x₀ u j) (y₀ + t • Δ) (Pi.single i 1) * Δ i := by
    conv_lhs => arg 2; rw [pi_eq_sum_univ' Δ]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  rw [← hsum, hval]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change w₀ j + h * F x₀ w₀ j - y₁ j =
    y₀ j + h * F x₀ y₀ j - y₁ j + (w₀ j - y₀ j) + h * (F x₀ w₀ j - F x₀ y₀ j)
  ring

end CoordinateRowMVT

section CoupledPartialAvgJacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Segment-averaged partial Jacobian with respect to the first variable:
`∫ t in 0..1, fderiv ℝ (fun u ↦ H u (y₀' + t • Δ')) (y₀ + t • Δ)`. -/
@[expose]
noncomputable def avgPartialFst (H : E → E → E) (y₀ y₀' Δ Δ' : E) : E →L[ℝ] E :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (fun u ↦ H u (y₀' + t • Δ')) (y₀ + t • Δ)

lemma avgPartialFst_def (H : E → E → E) (y₀ y₀' Δ Δ' : E) :
    avgPartialFst H y₀ y₀' Δ Δ' =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun u ↦ H u (y₀' + t • Δ')) (y₀ + t • Δ) := rfl

/-- Evaluation of `avgPartialFst` when the partial Jacobian along the segment is
interval-integrable on `[0, 1]`. -/
theorem avgPartialFst_apply {H : E → E → E} {y₀ y₀' Δ Δ' : E}
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ (fun u ↦ H u (y₀' + t • Δ')) (y₀ + t • Δ)) volume 0 1) (v : E) :
    avgPartialFst H y₀ y₀' Δ Δ' v =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun u ↦ H u (y₀' + t • Δ')) (y₀ + t • Δ) v :=
  ContinuousLinearMap.intervalIntegral_apply hint v

/-- Segment-averaged partial Jacobian with respect to the second variable:
`∫ t in 0..1, fderiv ℝ (fun v ↦ H (y₀ + t • Δ) v) (y₀' + t • Δ')`. -/
@[expose]
noncomputable def avgPartialSnd (H : E → E → E) (y₀ y₀' Δ Δ' : E) : E →L[ℝ] E :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ H (y₀ + t • Δ) v) (y₀' + t • Δ')

lemma avgPartialSnd_def (H : E → E → E) (y₀ y₀' Δ Δ' : E) :
    avgPartialSnd H y₀ y₀' Δ Δ' =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ H (y₀ + t • Δ) v) (y₀' + t • Δ') := rfl

/-- Evaluation of `avgPartialSnd` when the partial Jacobian along the segment is
interval-integrable on `[0, 1]`. -/
theorem avgPartialSnd_apply {H : E → E → E} {y₀ y₀' Δ Δ' : E}
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ (fun v ↦ H (y₀ + t • Δ) v) (y₀' + t • Δ')) volume 0 1) (v : E) :
    avgPartialSnd H y₀ y₀' Δ Δ' v =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ H (y₀ + t • Δ) v) (y₀' + t • Δ') v :=
  ContinuousLinearMap.intervalIntegral_apply hint v

private lemma fderiv_partialFst_eq {H : E → E → E}
    (hH : Differentiable ℝ (fun p : E × E ↦ H p.1 p.2)) (u v : E) :
    fderiv ℝ (fun u' ↦ H u' v) u =
      (fderiv ℝ (fun p : E × E ↦ H p.1 p.2) (u, v)).comp (ContinuousLinearMap.inl ℝ E E) := by
  have hc : HasFDerivAt (fun u' ↦ H u' v)
      ((fderiv ℝ (fun p : E × E ↦ H p.1 p.2) (u, v)).comp (ContinuousLinearMap.inl ℝ E E)) u := by
    simpa [Function.comp_def] using
      (hH (u, v)).hasFDerivAt.comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u v)
  exact hc.fderiv

private lemma fderiv_partialSnd_eq {H : E → E → E}
    (hH : Differentiable ℝ (fun p : E × E ↦ H p.1 p.2)) (u v : E) :
    fderiv ℝ (fun v' ↦ H u v') v =
      (fderiv ℝ (fun p : E × E ↦ H p.1 p.2) (u, v)).comp (ContinuousLinearMap.inr ℝ E E) := by
  have hc : HasFDerivAt (fun v' ↦ H u v')
      ((fderiv ℝ (fun p : E × E ↦ H p.1 p.2) (u, v)).comp (ContinuousLinearMap.inr ℝ E E)) v := by
    simpa [Function.comp_def] using
      (hH (u, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) u v)
  exact hc.fderiv

private lemma continuous_partialFst_seg {H : E → E → E}
    (hH : ContDiff ℝ 1 (fun p : E × E ↦ H p.1 p.2)) (y₀ y₀' Δ Δ' : E) :
    Continuous (fun t : ℝ ↦ fderiv ℝ (fun u ↦ H u (y₀' + t • Δ')) (y₀ + t • Δ)) := by
  have hdiff : Differentiable ℝ (fun p : E × E ↦ H p.1 p.2) := hH.differentiable one_ne_zero
  have heq : (fun t : ℝ ↦ fderiv ℝ (fun u ↦ H u (y₀' + t • Δ')) (y₀ + t • Δ)) =
      fun t : ℝ ↦
        (fderiv ℝ (fun p : E × E ↦ H p.1 p.2) (y₀ + t • Δ, y₀' + t • Δ')).comp
          (ContinuousLinearMap.inl ℝ E E) := by
    ext1 t
    exact fderiv_partialFst_eq hdiff (y₀ + t • Δ) (y₀' + t • Δ')
  rw [heq]
  have hseg : Continuous (fun t : ℝ ↦ (y₀ + t • Δ, y₀' + t • Δ')) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
  exact ((hH.continuous_fderiv one_ne_zero).comp hseg).clm_comp continuous_const

private lemma continuous_partialSnd_seg {H : E → E → E}
    (hH : ContDiff ℝ 1 (fun p : E × E ↦ H p.1 p.2)) (y₀ y₀' Δ Δ' : E) :
    Continuous (fun t : ℝ ↦ fderiv ℝ (fun v ↦ H (y₀ + t • Δ) v) (y₀' + t • Δ')) := by
  have hdiff : Differentiable ℝ (fun p : E × E ↦ H p.1 p.2) := hH.differentiable one_ne_zero
  have heq : (fun t : ℝ ↦ fderiv ℝ (fun v ↦ H (y₀ + t • Δ) v) (y₀' + t • Δ')) =
      fun t : ℝ ↦
        (fderiv ℝ (fun p : E × E ↦ H p.1 p.2) (y₀ + t • Δ, y₀' + t • Δ')).comp
          (ContinuousLinearMap.inr ℝ E E) := by
    ext1 t
    exact fderiv_partialSnd_eq hdiff (y₀ + t • Δ) (y₀' + t • Δ')
  rw [heq]
  have hseg : Continuous (fun t : ℝ ↦ (y₀ + t • Δ, y₀' + t • Δ')) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
  exact ((hH.continuous_fderiv one_ne_zero).comp hseg).clm_comp continuous_const

/-- Evaluation of `avgPartialFst` when `fun p : E × E ↦ H p.1 p.2` is `C^1`. -/
theorem avgPartialFst_apply_of_contDiff {H : E → E → E}
    (hH : ContDiff ℝ 1 (fun p : E × E ↦ H p.1 p.2)) (y₀ y₀' Δ Δ' v : E) :
    avgPartialFst H y₀ y₀' Δ Δ' v =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun u ↦ H u (y₀' + t • Δ')) (y₀ + t • Δ) v :=
  avgPartialFst_apply ((continuous_partialFst_seg hH y₀ y₀' Δ Δ').intervalIntegrable 0 1) v

/-- Evaluation of `avgPartialSnd` when `fun p : E × E ↦ H p.1 p.2` is `C^1`. -/
theorem avgPartialSnd_apply_of_contDiff {H : E → E → E}
    (hH : ContDiff ℝ 1 (fun p : E × E ↦ H p.1 p.2)) (y₀ y₀' Δ Δ' v : E) :
    avgPartialSnd H y₀ y₀' Δ Δ' v =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun v' ↦ H (y₀ + t • Δ) v') (y₀' + t • Δ') v :=
  avgPartialSnd_apply ((continuous_partialSnd_seg hH y₀ y₀' Δ Δ').intervalIntegrable 0 1) v

/-- Exact difference formula for a `C^1` map `H : E → E → E` via partial averaged Jacobians. -/
theorem sub_eq_avgPartialFst_add_avgPartialSnd [CompleteSpace E] (H : E → E → E)
    (hH : ContDiff ℝ 1 (fun p : E × E ↦ H p.1 p.2)) (y₀ y₀' w₀ w₀' : E) :
    H w₀ w₀' - H y₀ y₀' =
      avgPartialFst H y₀ y₀' (w₀ - y₀) (w₀' - y₀') (w₀ - y₀) +
        avgPartialSnd H y₀ y₀' (w₀ - y₀) (w₀' - y₀') (w₀' - y₀') := by
  let Φ : E × E → E := fun p ↦ H p.1 p.2
  let Δ : E := w₀ - y₀
  let Δ' : E := w₀' - y₀'
  have hΦdiff : Differentiable ℝ Φ := hH.differentiable one_ne_zero
  have hseg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Φ (y₀ + s • Δ, y₀' + s • Δ'))
        (fderiv ℝ Φ (y₀ + t • Δ, y₀' + t • Δ') (Δ, Δ')) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ y₀ + s • Δ) Δ t := by
      simpa using ((hasDerivAt_id t).smul_const Δ).const_add y₀
    have h2 : HasDerivAt (fun s : ℝ ↦ y₀' + s • Δ') Δ' t := by
      simpa using ((hasDerivAt_id t).smul_const Δ').const_add y₀'
    exact (hΦdiff (y₀ + t • Δ, y₀' + t • Δ')).hasFDerivAt.comp_hasDerivAt t (h1.prodMk h2)
  have hseg : Continuous (fun t : ℝ ↦ (y₀ + t • Δ, y₀' + t • Δ')) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
  have hseg_cont : Continuous (fun t : ℝ ↦ fderiv ℝ Φ (y₀ + t • Δ, y₀' + t • Δ') (Δ, Δ')) :=
    ((hH.continuous_fderiv one_ne_zero).comp hseg).clm_apply continuous_const
  have hftc : (∫ t in (0 : ℝ)..1, fderiv ℝ Φ (y₀ + t • Δ, y₀' + t • Δ') (Δ, Δ')) =
      H w₀ w₀' - H y₀ y₀' := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hseg_deriv
      (hseg_cont.intervalIntegrable 0 1)
    simpa [Φ, Δ, Δ'] using h
  have h1c := continuous_partialFst_seg hH y₀ y₀' Δ Δ'
  have h2c := continuous_partialSnd_seg hH y₀ y₀' Δ Δ'
  have h1int : IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ (fun u ↦ H u (y₀' + t • Δ')) (y₀ + t • Δ) Δ) volume 0 1 :=
    (h1c.clm_apply continuous_const).intervalIntegrable 0 1
  have h2int : IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ (fun v ↦ H (y₀ + t • Δ) v) (y₀' + t • Δ') Δ') volume 0 1 :=
    (h2c.clm_apply continuous_const).intervalIntegrable 0 1
  have hsplit : ∀ t : ℝ, fderiv ℝ Φ (y₀ + t • Δ, y₀' + t • Δ') (Δ, Δ') =
      fderiv ℝ (fun u ↦ H u (y₀' + t • Δ')) (y₀ + t • Δ) Δ +
        fderiv ℝ (fun v ↦ H (y₀ + t • Δ) v) (y₀' + t • Δ') Δ' := by
    intro t
    have hf1 := fderiv_partialFst_eq hΦdiff (y₀ + t • Δ) (y₀' + t • Δ')
    have hf2 := fderiv_partialSnd_eq hΦdiff (y₀ + t • Δ) (y₀' + t • Δ')
    rw [hf1, hf2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    ext <;> simp
  rw [← hftc, avgPartialFst_apply (h1c.intervalIntegrable 0 1) Δ,
    avgPartialSnd_apply (h2c.intervalIntegrable 0 1) Δ',
    ← intervalIntegral.integral_add h1int h2int]
  simp_rw [hsplit]

/-- Position error propagation for a coupled `E × E` one-step method via partial averaged
Jacobians. -/
theorem coupled_pos_step_err_eq_local_add_avgPartial [CompleteSpace E] (F : ℝ → E → E → E)
    (x₀ h : ℝ) (y₀ y₀' y₁ w₀ w₀' : E)
    (hF : ContDiff ℝ 1 (fun p : E × E ↦ F x₀ p.1 p.2)) :
    (w₀ + h • F x₀ w₀ w₀') - y₁ =
      ((y₀ + h • F x₀ y₀ y₀') - y₁) +
        ((w₀ - y₀) + h • avgPartialFst (F x₀) y₀ y₀' (w₀ - y₀) (w₀' - y₀') (w₀ - y₀) +
          h • avgPartialSnd (F x₀) y₀ y₀' (w₀ - y₀) (w₀' - y₀') (w₀' - y₀')) := by
  have hsub := sub_eq_avgPartialFst_add_avgPartialSnd (F x₀) hF y₀ y₀' w₀ w₀'
  calc (w₀ + h • F x₀ w₀ w₀') - y₁
      = ((y₀ + h • F x₀ y₀ y₀') - y₁) +
          ((w₀ - y₀) + h • (F x₀ w₀ w₀' - F x₀ y₀ y₀')) := by
          rw [smul_sub]
          abel
    _ = ((y₀ + h • F x₀ y₀ y₀') - y₁) +
          ((w₀ - y₀) + h • avgPartialFst (F x₀) y₀ y₀' (w₀ - y₀) (w₀' - y₀') (w₀ - y₀) +
            h • avgPartialSnd (F x₀) y₀ y₀' (w₀ - y₀) (w₀' - y₀') (w₀' - y₀')) := by
          rw [hsub, smul_add]
          abel

/-- Velocity error propagation for a coupled `E × E` one-step method via partial averaged
Jacobians. -/
theorem coupled_vel_step_err_eq_local_add_avgPartial [CompleteSpace E] (G : ℝ → E → E → E)
    (x₀ h : ℝ) (y₀ y₀' y₁' w₀ w₀' : E)
    (hG : ContDiff ℝ 1 (fun p : E × E ↦ G x₀ p.1 p.2)) :
    (w₀' + h • G x₀ w₀ w₀') - y₁' =
      ((y₀' + h • G x₀ y₀ y₀') - y₁') +
        ((w₀' - y₀') + h • avgPartialFst (G x₀) y₀ y₀' (w₀ - y₀) (w₀' - y₀') (w₀ - y₀) +
          h • avgPartialSnd (G x₀) y₀ y₀' (w₀ - y₀) (w₀' - y₀') (w₀' - y₀')) := by
  have hsub := sub_eq_avgPartialFst_add_avgPartialSnd (G x₀) hG y₀ y₀' w₀ w₀'
  calc (w₀' + h • G x₀ w₀ w₀') - y₁'
      = ((y₀' + h • G x₀ y₀ y₀') - y₁') +
          ((w₀' - y₀') + h • (G x₀ w₀ w₀' - G x₀ y₀ y₀')) := by
          rw [smul_sub]
          abel
    _ = ((y₀' + h • G x₀ y₀ y₀') - y₁') +
          ((w₀' - y₀') + h • avgPartialFst (G x₀) y₀ y₀' (w₀ - y₀) (w₀' - y₀') (w₀ - y₀) +
            h • avgPartialSnd (G x₀) y₀ y₀' (w₀ - y₀) (w₀' - y₀') (w₀' - y₀')) := by
          rw [hsub, smul_add]
          abel

/-- Coupled `E × E` Runge–Kutta–Nyström error propagation in explicit interval-integral form for
both position and velocity components. -/
theorem coupled_step_err_eq_local_add_integral [CompleteSpace E] (F G : ℝ → E → E → E)
    (x₀ h : ℝ) (y₀ y₀' y₁ y₁' w₀ w₀' : E)
    (hF : ContDiff ℝ 1 (fun p : E × E ↦ F x₀ p.1 p.2))
    (hG : ContDiff ℝ 1 (fun p : E × E ↦ G x₀ p.1 p.2)) :
    (w₀ + h • F x₀ w₀ w₀') - y₁ =
      ((y₀ + h • F x₀ y₀ y₀') - y₁) +
        ((w₀ - y₀) +
          h • (∫ t in (0 : ℝ)..1,
            fderiv ℝ (fun u ↦ F x₀ u (y₀' + t • (w₀' - y₀'))) (y₀ + t • (w₀ - y₀)) (w₀ - y₀)) +
          h • (∫ t in (0 : ℝ)..1,
            fderiv ℝ (fun v ↦ F x₀ (y₀ + t • (w₀ - y₀)) v) (y₀' + t • (w₀' - y₀')) (w₀' - y₀'))) ∧
    (w₀' + h • G x₀ w₀ w₀') - y₁' =
      ((y₀' + h • G x₀ y₀ y₀') - y₁') +
        ((w₀' - y₀') +
          h • (∫ t in (0 : ℝ)..1,
            fderiv ℝ (fun u ↦ G x₀ u (y₀' + t • (w₀' - y₀'))) (y₀ + t • (w₀ - y₀)) (w₀ - y₀)) +
          h • (∫ t in (0 : ℝ)..1,
            fderiv ℝ (fun v ↦ G x₀ (y₀ + t • (w₀ - y₀)) v)
              (y₀' + t • (w₀' - y₀')) (w₀' - y₀'))) := by
  refine ⟨?_, ?_⟩
  · have hp := coupled_pos_step_err_eq_local_add_avgPartial F x₀ h y₀ y₀' y₁ w₀ w₀' hF
    rw [avgPartialFst_apply
        ((continuous_partialFst_seg hF y₀ y₀' (w₀ - y₀) (w₀' - y₀')).intervalIntegrable 0 1),
      avgPartialSnd_apply
        ((continuous_partialSnd_seg hF y₀ y₀' (w₀ - y₀) (w₀' - y₀')).intervalIntegrable 0 1)] at hp
    exact hp
  · have hv := coupled_vel_step_err_eq_local_add_avgPartial G x₀ h y₀ y₀' y₁' w₀ w₀' hG
    rw [avgPartialFst_apply
        ((continuous_partialFst_seg hG y₀ y₀' (w₀ - y₀) (w₀' - y₀')).intervalIntegrable 0 1),
      avgPartialSnd_apply
        ((continuous_partialSnd_seg hG y₀ y₀' (w₀ - y₀) (w₀' - y₀')).intervalIntegrable 0 1)] at hv
    exact hv

end CoupledPartialAvgJacobian

end NumericalAnalysis
