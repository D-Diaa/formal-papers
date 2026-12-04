module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Damped Inexact Semismooth Newton Method and Convergence Analysis

Global convergence, eventual unit-step acceptance, and local Q-superlinear
$O(\|x^j - \bar x\|^{1+\tau})$ convergence of the damped inexact Semismooth Newton (`SSN`) method
for strongly convex $C^{1,1}$ objectives on real inner product spaces, together with Armijo
backtracking, coercivity-based operator invertibility, Galerkin and norm-residual descent criteria,
and domain-authentic `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- Armijo backtracking and operator invertibility: `Optimization.armijoExp`,
  `Optimization.exists_armijo`, `Optimization.armijoExp_spec`, `Optimization.armijoExp_min`,
  `Optimization.armijoExp_eq_zero`, `Optimization.posDefEquiv`,
  `Optimization.norm_posDefEquiv_symm_le`.
- Inexact Newton descent criteria: `Optimization.min_rpow_le_rpow_mul`,
  `Optimization.inner_grad_le_of_galerkin`, `Optimization.inner_grad_le_of_norm_residual_le`,
  `Optimization.inner_grad_le_of_min_pow`.
- Convergence theorems: `Optimization.ssn_global_convergence`,
  `Optimization.ssn_local_step_bound`, `Optimization.ssn_eventually_unit_step`,
  `Optimization.ssn_superlinear_convergence`, `Optimization.ssn_superlinear_convergence_galerkin`.
- Domain-authentic witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `Optimization.exists_stronglySemismooth_nonsmooth_fin2`,
  `Optimization.not_isSemismoothWrtAt_zero_norm_fin2`,
  `Optimization.not_isSemismoothWrtAt_sqrt_fin2`,
  `Optimization.exists_ascent_of_unguarded_min_pow_fin2`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal RealInnerProductSpace

namespace Optimization

section ArmijoAndOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smallest nonnegative integer `m` satisfying the Armijo decrease condition
`f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫` (defaulting to `0` if none exists). -/
noncomputable def armijoExp (f : E → ℝ) (g : E → E) (δ μ : ℝ) (x d : E) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫
    then Nat.find h else 0

theorem armijoExp_def (f : E → ℝ) (g : E → E) (δ μ : ℝ) (x d : E) :
    armijoExp f g δ μ x d = by
      classical
      exact if h : ∃ m : ℕ, f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫
        then Nat.find h else 0 := rfl

/-- Existence of an Armijo backtracking exponent whenever `f` is Fréchet differentiable at `x` with
gradient `g x`, `0 < δ < 1`, `μ < 1`, and `d` is a strict descent direction `⟪g x, d⟫ < 0`. -/
theorem exists_armijo {f : E → ℝ} {g : E → E} {δ μ : ℝ} {x d : E}
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ1 : μ < 1)
    (hdesc : ⟪g x, d⟫ < 0) :
    ∃ m : ℕ, f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫ := by
  have hdir := hf.hasRightDirDerivAt d
  simp only [innerSL_apply_apply] at hdir
  have hpow : Tendsto (fun m : ℕ ↦ δ ^ m) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1,
      .of_forall fun m ↦ pow_pos hδ0 m⟩
  have hlim : Tendsto (fun m : ℕ ↦ (δ ^ m)⁻¹ * (f (x + δ ^ m • d) - f x)) atTop
      (𝓝 ⟪g x, d⟫) := by
    simpa [Function.comp_def, smul_eq_mul] using hdir.comp hpow
  have hlt : ⟪g x, d⟫ < μ * ⟪g x, d⟫ := by nlinarith
  obtain ⟨m, hm⟩ := (hlim.eventually (Iio_mem_nhds hlt)).exists
  refine ⟨m, ?_⟩
  have hpos : 0 < δ ^ m := pow_pos hδ0 m
  have hmul := mul_le_mul_of_nonneg_left hm.le hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  linarith

theorem armijoExp_spec {f : E → ℝ} {g : E → E} {δ μ : ℝ} {x d : E}
    (h : ∃ m : ℕ, f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫) :
    f (x + δ ^ (armijoExp f g δ μ x d) • d) ≤
      f x + μ * δ ^ (armijoExp f g δ μ x d) * ⟪g x, d⟫ := by
  classical
  simp only [armijoExp_def, h, ↓reduceDIte]
  exact Nat.find_spec h

theorem armijoExp_min {f : E → ℝ} {g : E → E} {δ μ : ℝ} {x d : E} {m : ℕ}
    (hm : m < armijoExp f g δ μ x d) :
    f x + μ * δ ^ m * ⟪g x, d⟫ < f (x + δ ^ m • d) := by
  classical
  by_cases h : ∃ k : ℕ, f (x + δ ^ k • d) ≤ f x + μ * δ ^ k * ⟪g x, d⟫
  · simp only [armijoExp_def, h, ↓reduceDIte] at hm
    exact not_le.1 (Nat.find_min h hm)
  · simp only [armijoExp_def, h, ↓reduceDIte] at hm
    exact absurd hm (Nat.not_lt_zero m)

theorem armijoExp_eq_zero {f : E → ℝ} {g : E → E} {δ μ : ℝ} {x d : E}
    (h0 : f (x + d) ≤ f x + μ * ⟪g x, d⟫) :
    armijoExp f g δ μ x d = 0 := by
  classical
  have h0' : f (x + δ ^ 0 • d) ≤ f x + μ * δ ^ 0 * ⟪g x, d⟫ := by simpa using h0
  have hex : ∃ m : ℕ, f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫ := ⟨0, h0'⟩
  simp only [armijoExp_def, hex, ↓reduceDIte]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex h0')

/-- Coercive lower bound `m * ‖v‖ ≤ ‖H v‖` from `m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫`. -/
theorem mul_norm_le_norm_apply_of_coercive {H : E →L[ℝ] E} {m : ℝ}
    (hH : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) (v : E) : m * ‖v‖ ≤ ‖H v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hcs : m * ‖v‖ ^ 2 ≤ ‖H v‖ * ‖v‖ := (hH v).trans (real_inner_le_norm (H v) v)
    nlinarith

/-- In finite dimensions, every coercive continuous linear operator `H : E →L[ℝ] E` with
`m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫` (`m > 0`) is a continuous linear equivalence `E ≃L[ℝ] E`. -/
noncomputable def posDefEquiv [FiniteDimensional ℝ E] (H : E →L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hH : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) : E ≃L[ℝ] E :=
  have hinj : Function.Injective (H : E →ₗ[ℝ] E) := by
    intro u v huv
    have huv' : H u = H v := huv
    have h0 : H (u - v) = 0 := by rw [map_sub, huv', sub_self]
    have hle := mul_norm_le_norm_apply_of_coercive hH (u - v)
    rw [h0, norm_zero] at hle
    have hnorm0 : ‖u - v‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (u - v)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  (LinearEquiv.ofBijective (H : E →ₗ[ℝ] E)
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv

@[simp, grind =]
theorem posDefEquiv_apply [FiniteDimensional ℝ E] (H : E →L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hH : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) (v : E) :
    posDefEquiv H hm hH v = H v := rfl

theorem posDefEquiv_toContinuousLinearMap [FiniteDimensional ℝ E] (H : E →L[ℝ] E) {m : ℝ}
    (hm : 0 < m) (hH : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) :
    (posDefEquiv H hm hH : E →L[ℝ] E) = H := by
  ext v; rfl

/-- Uniform operator-norm bound `‖(posDefEquiv H hm hH).symm‖ ≤ m⁻¹`. -/
theorem norm_posDefEquiv_symm_le [FiniteDimensional ℝ E] (H : E →L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hH : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) :
    ‖((posDefEquiv H hm hH).symm : E →L[ℝ] E)‖ ≤ m⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hm.le) fun w ↦ ?_
  set v := (posDefEquiv H hm hH).symm w
  have hv : H v = w := (posDefEquiv H hm hH).apply_symm_apply w
  have hle := mul_norm_le_norm_apply_of_coercive hH v
  rw [hv] at hle
  calc ‖v‖ = m⁻¹ * (m * ‖v‖) := by field_simp [hm.ne']
    _ ≤ m⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hm.le)

end ArmijoAndOperators

section DescentCriteria

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global relative-residual inequality: for `0 ≤ t`, `0 < γ < 1`, and `0 < τ`,
`min γ (t ^ (1 + τ)) ≤ γ ^ (τ / (1 + τ)) * t`, with `γ ^ (τ / (1 + τ)) < 1`. -/
theorem min_rpow_le_rpow_mul {t γ τ : ℝ} (ht : 0 ≤ t) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) :
    min γ (t ^ (1 + τ)) ≤ γ ^ (τ / (1 + τ)) * t ∧ γ ^ (τ / (1 + τ)) < 1 := by
  have h1τ : 0 < 1 + τ := by linarith
  have hlt1 : γ ^ (τ / (1 + τ)) < 1 :=
    Real.rpow_lt_one hγ0.le hγ1 (div_pos hτ h1τ)
  refine ⟨?_, hlt1⟩
  let t₀ : ℝ := γ ^ (1 / (1 + τ))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hγ0 _
  rcases le_total t t₀ with hle | hge
  · refine (min_le_right _ _).trans ?_
    have hpow : t ^ (1 + τ) = t ^ τ * t := by
      rcases ht.eq_or_lt with rfl | htpos
      · simp [h1τ.ne', hτ.ne']
      · rw [add_comm, Real.rpow_add htpos, Real.rpow_one]
    rw [hpow]
    refine mul_le_mul_of_nonneg_right ?_ ht
    calc t ^ τ ≤ t₀ ^ τ := Real.rpow_le_rpow ht hle hτ.le
      _ = γ ^ (τ / (1 + τ)) := by
          simp only [t₀, ← Real.rpow_mul hγ0.le]; congr 1; ring
  · refine (min_le_left _ _).trans ?_
    have hγeq : γ = γ ^ (τ / (1 + τ)) * t₀ := by
      simp only [t₀, ← Real.rpow_add hγ0]
      have hsum : τ / (1 + τ) + 1 / (1 + τ) = 1 := by field_simp [h1τ.ne']; ring
      rw [hsum, Real.rpow_one]
    conv_lhs => rw [hγeq]
    exact mul_le_mul_of_nonneg_left hge (Real.rpow_pos_of_pos hγ0 _).le

/-- **Galerkin / CG descent criterion:** if `H` is `m`-coercive and the linear-system residual
`r = H d + g` satisfies `⟪H d + g, d⟫ ≤ 0` (e.g. exact CG Galerkin orthogonality `⟪r, d⟫ = 0`),
then `⟪g, d⟫ ≤ -m * ‖d‖ ^ 2`. -/
theorem inner_grad_le_of_galerkin {H : E →L[ℝ] E} {m : ℝ} {g d : E}
    (hH : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) (hgal : ⟪H d + g, d⟫ ≤ 0) :
    ⟪g, d⟫ ≤ -m * ‖d‖ ^ 2 := by
  have hsplit : ⟪H d + g, d⟫ = ⟪H d, d⟫ + ⟪g, d⟫ := inner_add_left _ _ _
  linarith [hH d]

/-- Lower bound `(1 - η) * ‖g‖ ≤ M * ‖d‖` from `‖H‖ ≤ M` and relative residual
`‖H d + g‖ ≤ η * ‖g‖`. -/
theorem mul_norm_grad_le_of_norm_residual_le {H : E →L[ℝ] E} {M η : ℝ} {g d : E}
    (hM : ‖H‖ ≤ M) (hres : ‖H d + g‖ ≤ η * ‖g‖) :
    (1 - η) * ‖g‖ ≤ M * ‖d‖ := by
  have h1 : ‖g‖ - ‖H d + g‖ ≤ ‖H d‖ := by
    have htri : ‖g‖ ≤ ‖H d + g‖ + ‖H d‖ := by
      calc ‖g‖ = ‖(H d + g) - H d‖ := by abel_nf
        _ ≤ ‖H d + g‖ + ‖H d‖ := norm_sub_le _ _
    linarith
  have h2 : ‖H d‖ ≤ M * ‖d‖ :=
    (H.le_opNorm d).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg d))
  linarith

/-- **Norm-residual descent criterion:** if `H` is `m`-coercive (`0 < m`), `‖H‖ ≤ M`, and
`‖H d + g‖ ≤ η * ‖g‖` with `0 ≤ η < 1`, then `⟪g, d⟫ ≤ -(m - η * M / (1 - η)) * ‖d‖ ^ 2`.
When `η * (m + M) < m`, the coefficient `m - η * M / (1 - η)` is strictly positive. -/
theorem inner_grad_le_of_norm_residual_le {H : E →L[ℝ] E} {m M η : ℝ} {g d : E}
    (hH : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) (hM : ‖H‖ ≤ M)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hres : ‖H d + g‖ ≤ η * ‖g‖) :
    ⟪g, d⟫ ≤ -(m - η * M / (1 - η)) * ‖d‖ ^ 2 := by
  have h1η : 0 < 1 - η := sub_pos.2 hη1
  have hgd := mul_norm_grad_le_of_norm_residual_le hM hres
  have hg_le : ‖g‖ ≤ (M / (1 - η)) * ‖d‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1η]; linarith
  have hr_le : ‖H d + g‖ ≤ (η * M / (1 - η)) * ‖d‖ := by
    calc ‖H d + g‖ ≤ η * ‖g‖ := hres
      _ ≤ η * ((M / (1 - η)) * ‖d‖) := mul_le_mul_of_nonneg_left hg_le hη0
      _ = (η * M / (1 - η)) * ‖d‖ := by ring
  have hinner : ⟪H d + g, d⟫ ≤ (η * M / (1 - η)) * ‖d‖ ^ 2 := by
    calc ⟪H d + g, d⟫ ≤ ‖H d + g‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ ((η * M / (1 - η)) * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right hr_le (norm_nonneg d)
      _ = (η * M / (1 - η)) * ‖d‖ ^ 2 := by ring
  have hsplit : ⟪H d + g, d⟫ = ⟪H d, d⟫ + ⟪g, d⟫ := inner_add_left _ _ _
  linarith [hH d]

/-- **Guarded `min(γ, ‖g‖^(1+τ))` descent criterion:** under `‖H d + g‖ ≤ min γ (‖g‖ ^ (1 + τ))`
with `0 < γ < 1`, `0 < τ`, and condition-number guard `γ ^ (τ / (1 + τ)) * (m + M) < m`, `d` is
strictly gradient-related with explicit positive constants. -/
theorem inner_grad_le_of_min_pow {H : E →L[ℝ] E} {m M γ τ : ℝ} {g d : E}
    (hH : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) (hM : ‖H‖ ≤ M)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ)
    (hres : ‖H d + g‖ ≤ min γ (‖g‖ ^ (1 + τ)))
    (hguard : γ ^ (τ / (1 + τ)) * (m + M) < m) :
    let ρ := γ ^ (τ / (1 + τ))
    0 < m - ρ * M / (1 - ρ) ∧ ⟪g, d⟫ ≤ -(m - ρ * M / (1 - ρ)) * ‖d‖ ^ 2 ∧
      (1 - ρ) * ‖g‖ ≤ M * ‖d‖ := by
  obtain ⟨hrel, hρ1⟩ := min_rpow_le_rpow_mul (norm_nonneg g) hγ0 hγ1 hτ
  set ρ := γ ^ (τ / (1 + τ))
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos hγ0 _).le
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hres' : ‖H d + g‖ ≤ ρ * ‖g‖ := hres.trans hrel
  have hpos : 0 < m - ρ * M / (1 - ρ) := by
    rw [sub_pos, div_lt_iff₀ h1ρ]; linarith
  exact ⟨hpos, inner_grad_le_of_norm_residual_le hH hM hρ0 hρ1 hres',
    mul_norm_grad_le_of_norm_residual_le hM hres'⟩

end DescentCriteria

section ConvergenceTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polyak–Łojasiewicz inequality for a `σ`-strongly convex (`σ > 0`) Fréchet differentiable
function with global minimizer `xBar`: `2 * σ * (f x - f xBar) ≤ ‖g x‖ ^ 2`. -/
private lemma pl_ineq_of_strongConvexOn {σ : ℝ} {f : E → ℝ} {g : E → E} {xBar : E}
    (hσ : 0 < σ) (hconv : StrongConvexOn univ σ f)
    (hderiv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (x : E) :
    2 * σ * (f x - f xBar) ≤ ‖g x‖ ^ 2 := by
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hderiv x) xBar
  have hsq : 0 ≤ ‖σ • (xBar - x) + g x‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow, real_inner_smul_left] at hsq
  have hdiff : f x - f xBar ≤ -(⟪g x, xBar - x⟫ + σ / 2 * ‖xBar - x‖ ^ 2) := by linarith
  have hsymm : ⟪xBar - x, g x⟫ = ⟪g x, xBar - x⟫ := real_inner_comm _ _
  nlinarith

/-- Monotonicity of the gradient of a `σ`-strongly convex function:
`σ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫`. -/
private lemma strong_monotone_grad {σ : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : StrongConvexOn univ σ f) (hderiv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (x y : E) : σ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ := by
  have h1 := hconv.add_inner_add_half_le_of_hasFDerivAt (hderiv x) y
  have h2 := hconv.add_inner_add_half_le_of_hasFDerivAt (hderiv y) x
  rw [norm_sub_rev y x] at h1
  have hlin : ⟪g x, y - x⟫ + ⟪g y, x - y⟫ = -⟪g x - g y, x - y⟫ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
  linarith

/-- **Global convergence of damped inexact Semismooth Newton (`SSN`):**
for a `σ`-strongly convex (`σ > 0`), `L`-smooth objective `f` with global minimizer `xBar`, any
Armijo-damped sequence `x (j + 1) = x j + δ ^ (armijoExp f g δ μ (x j) (d j)) • d j` driven by
uniformly gradient-related directions (`⟪g (x j), d j⟫ ≤ -c₁ * ‖d j‖ ^ 2` and
`c₂ * ‖g (x j)‖ ≤ ‖d j‖`) converges globally to `xBar` (with `g (x j) → 0`). -/
theorem ssn_global_convergence {σ L δ μ c₁ c₂ : ℝ} {f : E → ℝ} {g : E → E} {xBar : E}
    {x d : ℕ → E} (hσ : 0 < σ) (hconv : StrongConvexOn univ σ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xBar)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hdesc : ∀ j, ⟪g (x j), d j⟫ ≤ -c₁ * ‖d j‖ ^ 2)
    (hnorm : ∀ j, c₂ * ‖g (x j)‖ ≤ ‖d j‖)
    (hstep : ∀ j, x (j + 1) = x j + δ ^ (armijoExp f g δ μ (x j) (d j)) • d j) :
    Tendsto x atTop (𝓝 xBar) ∧ Tendsto (fun j ↦ g (x j)) atTop (𝓝 0) := by
  let αMin : ℝ := min 1 (2 * δ * (1 - μ) * c₁ / (L + 1))
  have hL1 : 0 < L + 1 := by linarith [hsmooth.nonneg]
  have hαMin_pos : 0 < αMin :=
    lt_min one_pos (div_pos (by have : 0 < 1 - μ := sub_pos.2 hμ1; positivity) hL1)
  have hstep_dec (j : ℕ) :
      f (x (j + 1)) - f xBar ≤
        (1 - 2 * σ * μ * αMin * c₁ * c₂ ^ 2) * (f (x j) - f xBar) := by
    set m := armijoExp f g δ μ (x j) (d j)
    by_cases hd0 : d j = 0
    · have hg0 : g (x j) = 0 := by
        have hle := hnorm j; rw [hd0, norm_zero] at hle
        exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (g (x j))]) (norm_nonneg _))
      have hfx : f (x j) - f xBar = 0 := by
        have hpl := pl_ineq_of_strongConvexOn (xBar := xBar) hσ hconv hsmooth.hasFDerivAt (x j)
        rw [hg0, norm_zero, sq, mul_zero] at hpl
        have hge : 0 ≤ f (x j) - f xBar := sub_nonneg.2 (hmin (mem_univ _))
        nlinarith
      have hx1 : x (j + 1) = x j := by rw [hstep j, hd0, smul_zero, add_zero]
      rw [hx1, hfx, mul_zero]
    · have hdn_pos : 0 < ‖d j‖ := norm_pos_iff.2 hd0
      have hdesc_lt : ⟪g (x j), d j⟫ < 0 := by
        have hsq : 0 < ‖d j‖ ^ 2 := sq_pos_of_pos hdn_pos
        nlinarith [hdesc j]
      have hex := exists_armijo (hsmooth.hasFDerivAt (x j)) hδ0 hδ1 hμ1 hdesc_lt
      have harm := armijoExp_spec hex
      have hα_ge : αMin ≤ δ ^ m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · rw [hm0, pow_zero]; exact min_le_left _ _
        · have hprev := armijoExp_min (f := f) (g := g) (δ := δ) (μ := μ)
            (x := x j) (d := d j) (Nat.sub_lt hmpos zero_lt_one)
          have hq := hsmooth.apply_le_add_inner_add_div_norm_sq (x j) (x j + δ ^ (m - 1) • d j)
          rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
            Real.norm_of_nonneg (pow_pos hδ0 (m - 1)).le, mul_pow] at hq
          have h1 : (1 - μ) * δ ^ (m - 1) * (-⟪g (x j), d j⟫) <
              L / 2 * (δ ^ (m - 1)) ^ 2 * ‖d j‖ ^ 2 := by linarith
          have h2 : (1 - μ) * δ ^ (m - 1) * (c₁ * ‖d j‖ ^ 2) <
              (L + 1) / 2 * (δ ^ (m - 1)) ^ 2 * ‖d j‖ ^ 2 := by
            have hle1 : (1 - μ) * δ ^ (m - 1) * (c₁ * ‖d j‖ ^ 2) ≤
                (1 - μ) * δ ^ (m - 1) * (-⟪g (x j), d j⟫) :=
              mul_le_mul_of_nonneg_left (by linarith [hdesc j])
                (mul_nonneg (sub_nonneg.2 hμ1.le) (pow_pos hδ0 _).le)
            have hlt2 : L / 2 * (δ ^ (m - 1)) ^ 2 * ‖d j‖ ^ 2 <
                (L + 1) / 2 * (δ ^ (m - 1)) ^ 2 * ‖d j‖ ^ 2 := by
              have hpos : 0 < (δ ^ (m - 1)) ^ 2 * ‖d j‖ ^ 2 :=
                mul_pos (sq_pos_of_pos (pow_pos hδ0 _)) (sq_pos_of_pos hdn_pos)
              nlinarith
            exact hle1.trans_lt (h1.trans hlt2)
          have hpos_f : 0 < δ ^ (m - 1) * ‖d j‖ ^ 2 :=
            mul_pos (pow_pos hδ0 _) (sq_pos_of_pos hdn_pos)
          have hgt : 2 * (1 - μ) * c₁ / (L + 1) < δ ^ (m - 1) := by
            rw [div_lt_iff₀ hL1]; nlinarith
          have hm_eq : δ ^ m = δ * δ ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hmpos).symm, pow_succ']
          refine (min_le_right _ _).trans ?_
          rw [hm_eq, show 2 * δ * (1 - μ) * c₁ / (L + 1) = δ * (2 * (1 - μ) * c₁ / (L + 1)) by ring]
          exact mul_le_mul_of_nonneg_left hgt.le hδ0.le
      have hdec1 : f (x (j + 1)) ≤ f (x j) - μ * αMin * c₁ * ‖d j‖ ^ 2 := by
        rw [hstep j]
        have h1 : μ * δ ^ m * ⟪g (x j), d j⟫ ≤ μ * αMin * (-c₁ * ‖d j‖ ^ 2) := by
          calc μ * δ ^ m * ⟪g (x j), d j⟫
              ≤ μ * δ ^ m * (-c₁ * ‖d j‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left (hdesc j) (mul_nonneg hμ0.le (pow_pos hδ0 m).le)
            _ ≤ μ * αMin * (-c₁ * ‖d j‖ ^ 2) := by
                  have hnn : 0 ≤ c₁ * ‖d j‖ ^ 2 := mul_nonneg hc₁.le (sq_nonneg _)
                  have hμ_ge : μ * αMin ≤ μ * δ ^ m := mul_le_mul_of_nonneg_left hα_ge hμ0.le
                  have hprod := mul_le_mul_of_nonneg_right hμ_ge hnn
                  linarith
        linarith
      have hdec2 : μ * αMin * c₁ * c₂ ^ 2 * ‖g (x j)‖ ^ 2 ≤ μ * αMin * c₁ * ‖d j‖ ^ 2 := by
        have hsq : c₂ ^ 2 * ‖g (x j)‖ ^ 2 ≤ ‖d j‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hc₂.le (norm_nonneg _)) (hnorm j) 2
        have hcoef : 0 ≤ μ * αMin * c₁ := by positivity
        nlinarith
      have hpl := pl_ineq_of_strongConvexOn (xBar := xBar) hσ hconv hsmooth.hasFDerivAt (x j)
      have hcoef : 0 ≤ μ * αMin * c₁ * c₂ ^ 2 := by positivity
      nlinarith
  let q : ℝ := max 0 (1 - 2 * σ * μ * αMin * c₁ * c₂ ^ 2)
  have hq0 : 0 ≤ q := le_max_left _ _
  have hq1 : q < 1 := max_lt zero_lt_one (by
    have hpos : 0 < 2 * σ * μ * αMin * c₁ * c₂ ^ 2 := by positivity
    linarith)
  have hgap_le (j : ℕ) : f (x j) - f xBar ≤ q ^ j * (f (x 0) - f xBar) := by
    induction j with
    | zero => simp
    | succ j ih =>
        have hge : 0 ≤ f (x j) - f xBar := sub_nonneg.2 (hmin (mem_univ _))
        calc f (x (j + 1)) - f xBar
            ≤ (1 - 2 * σ * μ * αMin * c₁ * c₂ ^ 2) * (f (x j) - f xBar) := hstep_dec j
          _ ≤ q * (f (x j) - f xBar) := mul_le_mul_of_nonneg_right (le_max_right _ _) hge
          _ ≤ q * (q ^ j * (f (x 0) - f xBar)) := mul_le_mul_of_nonneg_left ih hq0
          _ = q ^ (j + 1) * (f (x 0) - f xBar) := by rw [pow_succ']; ring
  have hgap_tend : Tendsto (fun j ↦ f (x j) - f xBar) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ sub_nonneg.2 (hmin (mem_univ _))) hgap_le
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (f (x 0) - f xBar))
  have hx_tend : Tendsto x atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun j ↦ ‖x j - xBar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (f := fun j ↦ ‖x j - xBar‖ ^ 2) (g := fun j ↦ (f (x j) - f xBar) / (σ / 2))
        (fun j ↦ sq_nonneg _)
        (fun j ↦ by
          have hsc := hconv.half_mul_norm_sub_sq_le_of_isMin hmin (x j)
          rw [le_div_iff₀ (show (0 : ℝ) < σ / 2 by positivity)]
          linarith)
        (by simpa using hgap_tend.div_const (σ / 2))
    have hsqrt := hsq_tend.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hg_tend : Tendsto (fun j ↦ g (x j)) atTop (𝓝 0) := by
    have h0 := hsmooth.grad_eq_zero_of_isMin hmin
    simpa [Function.comp_def, h0] using (hsmooth.continuous_grad.tendsto xBar).comp hx_tend
  exact ⟨hx_tend, hg_tend⟩

/-- **Local superlinear step bound:** under strong semismoothness of `g` at `xBar` (`g xBar = 0`),
global `L`-Lipschitzness of `g`, uniform `m`-coercivity of `H j ∈ 𝓜 (x j)`, and inexact Newton
residual `‖H j (d j) + g (x j)‖ ≤ ‖g (x j)‖ ^ (1 + τ)` (`0 < τ ≤ 1`), the full step satisfies
`‖x j + d j - xBar‖ ≤ C * ‖x j - xBar‖ ^ (1 + τ)` eventually. -/
theorem ssn_local_step_bound {L m τ : ℝ} {f : E → ℝ} {g : E → E} {𝓜 : E → Set (E →L[ℝ] E)}
    {xBar : E} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hg0 : g xBar = 0)
    (hss : IsStronglySemismoothWrtAt g 𝓜 xBar) (hm : 0 < m) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hH_mem : ∀ᶠ j in atTop, H j ∈ 𝓜 (x j))
    (hH_coerc : ∀ᶠ j in atTop, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H j v, v⟫)
    (hres : ∀ᶠ j in atTop, ‖H j (d j) + g (x j)‖ ≤ ‖g (x j)‖ ^ (1 + τ)) :
    ∃ C ≥ 0, ∀ᶠ j in atTop, ‖x j + d j - xBar‖ ≤ C * ‖x j - xBar‖ ^ (1 + τ) := by
  obtain ⟨_, _, _, Css, hCss, hquad⟩ := hss
  have he_tend : Tendsto (fun j ↦ x j - xBar) atTop (𝓝 (0 : E)) := by
    simpa [sub_self] using hx.sub (tendsto_const_nhds (x := xBar))
  have he_quad : ∀ᶠ j in atTop, ∀ M ∈ 𝓜 (xBar + (x j - xBar)),
      ‖g (xBar + (x j - xBar)) - g xBar - M (x j - xBar)‖ ≤ Css * ‖x j - xBar‖ ^ 2 :=
    he_tend.eventually hquad
  have he_le1 : ∀ᶠ j in atTop, ‖x j - xBar‖ ≤ 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hx).eventually (Iic_mem_nhds zero_lt_one)
  refine ⟨m⁻¹ * (L ^ (1 + τ) + Css),
    mul_nonneg (inv_nonneg.2 hm.le) (add_nonneg (Real.rpow_nonneg hsmooth.nonneg _) hCss), ?_⟩
  filter_upwards [hH_mem, hH_coerc, hres, he_quad, he_le1] with j hHj hcoerc hresj hqj he1
  set e := x j - xBar
  have hxe : xBar + e = x j := by simp [e]
  have h1 : H j (x j + d j - xBar) =
      (H j (d j) + g (x j)) - (g (xBar + e) - g xBar - H j e) := by
    have hsplit : x j + d j - xBar = e + d j := by simp only [e]; abel
    rw [hsplit, map_add, hxe, hg0]; abel
  have hcoerc_le := mul_norm_le_norm_apply_of_coercive hcoerc (x j + d j - xBar)
  have hres_le : ‖H j (d j) + g (x j)‖ ≤ L ^ (1 + τ) * ‖e‖ ^ (1 + τ) := by
    have hlip : ‖g (x j)‖ ≤ L * ‖e‖ := by simpa [hg0, e] using hsmooth.lipschitz (x j) xBar
    calc ‖H j (d j) + g (x j)‖ ≤ ‖g (x j)‖ ^ (1 + τ) := hresj
      _ ≤ (L * ‖e‖) ^ (1 + τ) := Real.rpow_le_rpow (norm_nonneg _) hlip (by linarith)
      _ = L ^ (1 + τ) * ‖e‖ ^ (1 + τ) := Real.mul_rpow hsmooth.nonneg (norm_nonneg _)
  have hss_le : ‖g (xBar + e) - g xBar - H j e‖ ≤ Css * ‖e‖ ^ (1 + τ) := by
    have hq1 : ‖g (xBar + e) - g xBar - H j e‖ ≤ Css * ‖e‖ ^ 2 := hqj (H j) (hxe ▸ hHj)
    have hpow : ‖e‖ ^ 2 ≤ ‖e‖ ^ (1 + τ) := by
      rcases (norm_nonneg e).eq_or_lt with h0 | hpos
      · rw [← h0, zero_pow two_ne_zero, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_natCast ‖e‖ 2, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_ge hpos he1 (by linarith)
    exact hq1.trans (mul_le_mul_of_nonneg_left hpow hCss)
  have hnorm_H : ‖H j (x j + d j - xBar)‖ ≤ (L ^ (1 + τ) + Css) * ‖e‖ ^ (1 + τ) := by
    rw [h1]
    calc ‖(H j (d j) + g (x j)) - (g (xBar + e) - g xBar - H j e)‖
        ≤ ‖H j (d j) + g (x j)‖ + ‖g (xBar + e) - g xBar - H j e‖ := norm_sub_le _ _
      _ ≤ L ^ (1 + τ) * ‖e‖ ^ (1 + τ) + Css * ‖e‖ ^ (1 + τ) := add_le_add hres_le hss_le
      _ = (L ^ (1 + τ) + Css) * ‖e‖ ^ (1 + τ) := by ring
  calc ‖x j + d j - xBar‖ = m⁻¹ * (m * ‖x j + d j - xBar‖) := by field_simp [hm.ne']
    _ ≤ m⁻¹ * ‖H j (x j + d j - xBar)‖ := mul_le_mul_of_nonneg_left hcoerc_le (inv_nonneg.2 hm.le)
    _ ≤ m⁻¹ * ((L ^ (1 + τ) + Css) * ‖e‖ ^ (1 + τ)) :=
        mul_le_mul_of_nonneg_left hnorm_H (inv_nonneg.2 hm.le)
    _ = m⁻¹ * (L ^ (1 + τ) + Css) * ‖e‖ ^ (1 + τ) := by ring

/-- **Eventual unit-step Armijo acceptance (`μ < 1 / 2`):**
in finite dimensions, for a `σ`-strongly convex (`σ > 0`), `L`-smooth objective `f` with global
minimizer `xBar`, if `g` is right directionally differentiable at `xBar`, `x j → xBar`, and the
steps satisfy the Dennis–Moré superlinear condition `‖x j + d j - xBar‖ = o(‖x j - xBar‖)`, then
the full unit step `α = 1` satisfies the Armijo condition (`armijoExp = 0`) eventually. -/
theorem ssn_eventually_unit_step [FiniteDimensional ℝ E] {σ L δ μ : ℝ} {f : E → ℝ} {g : E → E}
    {xBar : E} {x d : ℕ → E} (hσ : 0 < σ) (hconv : StrongConvexOn univ σ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xBar)
    (hdir : ∃ D, HasRightDirDerivAt g D xBar) (hμ : μ < 1 / 2)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hsuper : ∀ ε > 0, ∀ᶠ j in atTop, ‖x j + d j - xBar‖ ≤ ε * ‖x j - xBar‖) :
    ∀ᶠ j in atTop, f (x j + d j) ≤ f (x j) + μ * ⟪g (x j), d j⟫ ∧
      armijoExp f g δ μ (x j) (d j) = 0 := by
  obtain ⟨D, hD⟩ := hdir
  have hg0 : g xBar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hglip : LipschitzWith (Real.toNNReal L) g :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hsmooth.nonneg] using hsmooth.lipschitz u v
  let c : ℝ := (1 / 2 - μ) * σ
  have hc : 0 < c := mul_pos (by linarith) hσ
  let ε : ℝ := c / 3
  have hε : 0 < ε := by positivity
  let η : ℝ := min 1 (c / (3 * (L + 1) * (|μ| + 1)))
  have hη : 0 < η := lt_min one_pos (div_pos hc (by nlinarith [hsmooth.nonneg, abs_nonneg μ]))
  have hshap := hD.eventually_norm_sub_le univ_mem hglip.lipschitzOnWith hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hshap
  have he_small : ∀ᶠ j in atTop, ‖x j - xBar‖ < r :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hx).eventually (Iio_mem_nhds hr)
  filter_upwards [he_small, hsuper η hη] with j hlt hsup
  set e := x j - xBar
  set w := x j + d j - xBar
  have hdw : d j = w - e := by simp only [w, e]; abel
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ ⟪g (xBar + t • e), e⟫) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (hsmooth.continuous_grad.comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hftc : f (x j) - f xBar = ∫ t in (0 : ℝ)..1, ⟪g (xBar + t • e), e⟫ := by
    have hderiv (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ f (xBar + s • e)) ⟪g (xBar + t • e), e⟫ t := by
      have hline : HasDerivAt (fun s : ℝ ↦ xBar + s • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add xBar
      simpa [Function.comp_def, innerSL_apply_apply] using
        (hsmooth.hasFDerivAt (xBar + t • e)).comp_hasDerivAt t hline
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g
    simpa [e, add_sub_cancel] using heq.symm
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t * ⟪D e, e⟫ - ε * t * ‖e‖ ^ 2 ≤ ⟪g (xBar + t • e), e⟫ := by
    have hmem : t • e ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg e) ht.2).trans_lt hlt
    have hsh : ‖g (xBar + t • e) - g xBar - D (t • e)‖ ≤ ε * ‖t • e‖ := hball hmem
    rw [hg0, sub_zero, hD.map_smul_nonneg ht.1, norm_smul, Real.norm_of_nonneg ht.1] at hsh
    have hcs : |⟪g (xBar + t • e) - t • D e, e⟫| ≤ ε * t * ‖e‖ ^ 2 := by
      calc |⟪g (xBar + t • e) - t • D e, e⟫|
          ≤ ‖g (xBar + t • e) - t • D e‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε * (t * ‖e‖)) * ‖e‖ := mul_le_mul_of_nonneg_right hsh (norm_nonneg e)
        _ = ε * t * ‖e‖ ^ 2 := by ring
    rw [inner_sub_left, real_inner_smul_left] at hcs
    linarith [(abs_le.1 hcs).1]
  have hlow_int : 1 / 2 * ⟪D e, e⟫ - ε / 2 * ‖e‖ ^ 2 ≤ f (x j) - f xBar := by
    rw [hftc]
    have hint_l : IntervalIntegrable (fun t : ℝ ↦ t * ⟪D e, e⟫ - ε * t * ‖e‖ ^ 2) volume 0 1 :=
      ((continuous_id.mul continuous_const).sub
        ((continuous_const.mul continuous_id).mul continuous_const)).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_l hint_g hpt
    have hlhs : ∫ t in (0 : ℝ)..1, (t * ⟪D e, e⟫ - ε * t * ‖e‖ ^ 2) =
        1 / 2 * ⟪D e, e⟫ - ε / 2 * ‖e‖ ^ 2 := by
      have heq : (fun t : ℝ ↦ t * ⟪D e, e⟫ - ε * t * ‖e‖ ^ 2) =
          fun t ↦ (⟪D e, e⟫ - ε * ‖e‖ ^ 2) * t := by ext t; ring
      have hint_id : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t * t / 2)
          (f' := fun t : ℝ ↦ t)
          (fun t _ ↦ by
            have hd := ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
            simpa [show (1 * t + t * 1) / 2 = t by ring] using hd)
          (continuous_id.intervalIntegrable 0 1)
        norm_num at h; exact h
      rw [heq, intervalIntegral.integral_const_mul, hint_id]; ring
    linarith
  have hDe_ge : ⟪g (x j), e⟫ - ε * ‖e‖ ^ 2 ≤ ⟪D e, e⟫ := by
    have hmem : e ∈ Metric.ball (0 : E) r := by rwa [Metric.mem_ball, dist_zero_right]
    have hsh : ‖g (xBar + e) - g xBar - D e‖ ≤ ε * ‖e‖ := hball hmem
    rw [hg0, sub_zero, show xBar + e = x j by simp [e]] at hsh
    have hcs : |⟪g (x j) - D e, e⟫| ≤ ε * ‖e‖ ^ 2 := by
      calc |⟪g (x j) - D e, e⟫| ≤ ‖g (x j) - D e‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε * ‖e‖) * ‖e‖ := mul_le_mul_of_nonneg_right hsh (norm_nonneg e)
        _ = ε * ‖e‖ ^ 2 := by ring
    rw [inner_sub_left] at hcs
    linarith [(abs_le.1 hcs).2]
  have hfx_low : 1 / 2 * ⟪g (x j), e⟫ - ε * ‖e‖ ^ 2 ≤ f (x j) - f xBar := by linarith
  have hfx_upp : f (x j + d j) - f xBar ≤ L / 2 * ‖w‖ ^ 2 :=
    hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (x j + d j)
  have hge_sc : σ * ‖e‖ ^ 2 ≤ ⟪g (x j), e⟫ := by
    simpa [hg0, sub_zero] using strong_monotone_grad hconv hsmooth.hasFDerivAt (x j) xBar
  have hgw : |⟪g (x j), w⟫| ≤ L * η * ‖e‖ ^ 2 := by
    have hgl : ‖g (x j)‖ ≤ L * ‖e‖ := by simpa [hg0, e] using hsmooth.lipschitz (x j) xBar
    calc |⟪g (x j), w⟫| ≤ ‖g (x j)‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * ‖e‖) * (η * ‖e‖) :=
          mul_le_mul hgl hsup (norm_nonneg w) (mul_nonneg hsmooth.nonneg (norm_nonneg e))
      _ = L * η * ‖e‖ ^ 2 := by ring
  have hw_sq : L / 2 * ‖w‖ ^ 2 ≤ L / 2 * η * ‖e‖ ^ 2 := by
    have hη1 : η ≤ 1 := min_le_left _ _
    have hsq : ‖w‖ ^ 2 ≤ η ^ 2 * ‖e‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg w) hsup 2
    have hη2 : η ^ 2 ≤ η := by nlinarith
    have hnn : 0 ≤ L / 2 * ‖e‖ ^ 2 := by positivity [hsmooth.nonneg]
    nlinarith [hsmooth.nonneg, sq_nonneg ‖e‖]
  have hμgw : -(μ * ⟪g (x j), w⟫) ≤ |μ| * L * η * ‖e‖ ^ 2 := by
    calc -(μ * ⟪g (x j), w⟫) ≤ |μ * ⟪g (x j), w⟫| := neg_le_abs _
      _ = |μ| * |⟪g (x j), w⟫| := abs_mul _ _
      _ ≤ |μ| * (L * η * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left hgw (abs_nonneg μ)
      _ = |μ| * L * η * ‖e‖ ^ 2 := by ring
  have hη_bound : (L / 2 + |μ| * L) * η ≤ c / 3 := by
    have hL1 : 0 < L + 1 := by linarith [hsmooth.nonneg]
    have hμ1 : 0 < |μ| + 1 := by linarith [abs_nonneg μ]
    have hη_le : η ≤ c / (3 * (L + 1) * (|μ| + 1)) := min_le_right _ _
    have hfac : L / 2 + |μ| * L ≤ (L + 1) * (|μ| + 1) := by
      nlinarith [hsmooth.nonneg, abs_nonneg μ]
    calc (L / 2 + |μ| * L) * η ≤ ((L + 1) * (|μ| + 1)) * (c / (3 * (L + 1) * (|μ| + 1))) :=
          mul_le_mul hfac hη_le hη.le (mul_nonneg hL1.le hμ1.le)
      _ = c / 3 := by field_simp [hL1.ne', hμ1.ne']
  have hgd_split : ⟪g (x j), d j⟫ = ⟪g (x j), w⟫ - ⟪g (x j), e⟫ := by
    rw [hdw, inner_sub_right]
  have harm : f (x j + d j) ≤ f (x j) + μ * ⟪g (x j), d j⟫ := by
    have hdiff : f (x j + d j) - f (x j) - μ * ⟪g (x j), d j⟫ ≤
        -(1 / 2 - μ) * ⟪g (x j), e⟫ + (ε + (L / 2 + |μ| * L) * η) * ‖e‖ ^ 2 := by
      rw [hgd_split]; linarith
    have hneg : -(1 / 2 - μ) * ⟪g (x j), e⟫ ≤ -c * ‖e‖ ^ 2 := by
      simp only [c]; nlinarith
    have htot : (ε + (L / 2 + |μ| * L) * η) * ‖e‖ ^ 2 ≤ c * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by simp only [ε]; linarith) (sq_nonneg _)
    linarith
  exact ⟨harm, armijoExp_eq_zero harm⟩

/-- **Global and local Q-superlinear convergence of damped inexact Semismooth Newton (`SSN`):**
on a finite-dimensional real inner product space, for a `σ`-strongly convex (`σ > 0`), `L`-smooth
objective `f` with global minimizer `xBar` and strongly semismooth gradient `g` wrt `𝓜` at `xBar`,
an Armijo-damped inexact Newton sequence (`μ ∈ (0, 1/2)`, `δ ∈ (0, 1)`, `τ ∈ (0, 1]`) converges
globally to `xBar`, eventually accepts the unit step `α = 1`, and satisfies the Q-superlinear rate
`‖x (j + 1) - xBar‖ = O(‖x j - xBar‖ ^ (1 + τ))`. -/
theorem ssn_superlinear_convergence [FiniteDimensional ℝ E] {σ L δ μ τ m c₁ c₂ : ℝ}
    {f : E → ℝ} {g : E → E} {𝓜 : E → Set (E →L[ℝ] E)} {xBar : E}
    {x d : ℕ → E} {H : ℕ → E →L[ℝ] E}
    (hσ : 0 < σ) (hconv : StrongConvexOn univ σ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xBar)
    (hss : IsStronglySemismoothWrtAt g 𝓜 xBar)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ) (hμ12 : μ < 1 / 2)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hm : 0 < m) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hH_mem : ∀ j, H j ∈ 𝓜 (x j))
    (hH_coerc : ∀ j v, m * ‖v‖ ^ 2 ≤ ⟪H j v, v⟫)
    (hres : ∀ j, ‖H j (d j) + g (x j)‖ ≤ ‖g (x j)‖ ^ (1 + τ))
    (hdesc : ∀ j, ⟪g (x j), d j⟫ ≤ -c₁ * ‖d j‖ ^ 2)
    (hnorm : ∀ j, c₂ * ‖g (x j)‖ ≤ ‖d j‖)
    (hstep : ∀ j, x (j + 1) = x j + δ ^ (armijoExp f g δ μ (x j) (d j)) • d j) :
    Tendsto x atTop (𝓝 xBar) ∧ (∀ᶠ j in atTop, x (j + 1) = x j + d j) ∧
      (fun j ↦ ‖x (j + 1) - xBar‖) =O[atTop] (fun j ↦ ‖x j - xBar‖ ^ (1 + τ)) := by
  have hμ1 : μ < 1 := by linarith
  have hglob := ssn_global_convergence hσ hconv hsmooth hmin hδ0 hδ1 hμ0 hμ1 hc₁ hc₂
    hdesc hnorm hstep
  have hg0 : g xBar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  obtain ⟨Cloc, hCloc, hloc⟩ := ssn_local_step_bound hsmooth hg0 hss hm hτ0 hτ1 hglob.1
    (.of_forall hH_mem) (.of_forall hH_coerc) (.of_forall hres)
  have hsuper : ∀ ε > 0, ∀ᶠ j in atTop, ‖x j + d j - xBar‖ ≤ ε * ‖x j - xBar‖ := by
    intro ε hε
    have hpow0 : Tendsto (fun j ↦ Cloc * ‖x j - xBar‖ ^ τ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ ‖x j - xBar‖ ^ τ) atTop (𝓝 (0 ^ τ)) :=
        (tendsto_iff_norm_sub_tendsto_zero.1 hglob.1).rpow_const (Or.inr hτ0.le)
      rw [Real.zero_rpow hτ0.ne'] at h0
      simpa using h0.const_mul Cloc
    filter_upwards [hloc, hpow0.eventually (Iic_mem_nhds hε)] with j hj hle
    have hfac : ‖x j - xBar‖ ^ (1 + τ) = ‖x j - xBar‖ ^ τ * ‖x j - xBar‖ := by
      rcases (norm_nonneg (x j - xBar)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
      · rw [add_comm, Real.rpow_add hpos, Real.rpow_one]
    calc ‖x j + d j - xBar‖ ≤ Cloc * ‖x j - xBar‖ ^ (1 + τ) := hj
      _ = (Cloc * ‖x j - xBar‖ ^ τ) * ‖x j - xBar‖ := by rw [hfac]; ring
      _ ≤ ε * ‖x j - xBar‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hunit := ssn_eventually_unit_step (δ := δ) hσ hconv hsmooth hmin hss.2.2.1 hμ12 hglob.1
    hsuper
  have hstep1 : ∀ᶠ j in atTop, x (j + 1) = x j + d j :=
    hunit.mono fun j hj ↦ by rw [hstep j, hj.2, pow_zero, one_smul]
  have hbigO : (fun j ↦ ‖x (j + 1) - xBar‖) =O[atTop] (fun j ↦ ‖x j - xBar‖ ^ (1 + τ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Cloc, ?_⟩
    filter_upwards [hstep1, hloc] with j hxj hlj
    rw [hxj, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hlj
  exact ⟨hglob.1, hstep1, hbigO⟩

/-- **PCG/Galerkin specialization of `ssn_superlinear_convergence`:**
assuming `‖H j‖ ≤ M`, Galerkin orthogonality `⟪H j (d j) + g (x j), d j⟫ ≤ 0`, and
`‖H j (d j) + g (x j)‖ ≤ min γ (‖g (x j)‖ ^ (1 + τ))` (`0 < γ < 1`, `0 < τ ≤ 1`), derives the
gradient-related descent constants automatically and yields global convergence, eventual unit
steps, and the Q-superlinear `O(‖x j - xBar‖ ^ (1 + τ))` rate. -/
theorem ssn_superlinear_convergence_galerkin [FiniteDimensional ℝ E] {σ L δ μ γ τ m M : ℝ}
    {f : E → ℝ} {g : E → E} {𝓜 : E → Set (E →L[ℝ] E)} {xBar : E}
    {x d : ℕ → E} {H : ℕ → E →L[ℝ] E}
    (hσ : 0 < σ) (hconv : StrongConvexOn univ σ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xBar)
    (hss : IsStronglySemismoothWrtAt g 𝓜 xBar)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ) (hμ12 : μ < 1 / 2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hm : 0 < m) (hM0 : 0 < M)
    (hH_mem : ∀ j, H j ∈ 𝓜 (x j))
    (hH_coerc : ∀ j v, m * ‖v‖ ^ 2 ≤ ⟪H j v, v⟫)
    (hH_bnd : ∀ j, ‖H j‖ ≤ M)
    (hres : ∀ j, ‖H j (d j) + g (x j)‖ ≤ min γ (‖g (x j)‖ ^ (1 + τ)))
    (hgal : ∀ j, ⟪H j (d j) + g (x j), d j⟫ ≤ 0)
    (hstep : ∀ j, x (j + 1) = x j + δ ^ (armijoExp f g δ μ (x j) (d j)) • d j) :
    Tendsto x atTop (𝓝 xBar) ∧ (∀ᶠ j in atTop, x (j + 1) = x j + d j) ∧
      (fun j ↦ ‖x (j + 1) - xBar‖) =O[atTop] (fun j ↦ ‖x j - xBar‖ ^ (1 + τ)) := by
  let ρ : ℝ := γ ^ (τ / (1 + τ))
  have hρ1 : ρ < 1 := (min_rpow_le_rpow_mul le_rfl hγ0 hγ1 hτ0).2
  have hc₂ : 0 < (1 - ρ) / M := div_pos (sub_pos.2 hρ1) hM0
  refine ssn_superlinear_convergence hσ hconv hsmooth hmin hss hδ0 hδ1 hμ0 hμ12 hτ0 hτ1 hm hm hc₂
    hH_mem hH_coerc (fun j ↦ (hres j).trans (min_le_right _ _))
    (fun j ↦ inner_grad_le_of_galerkin (hH_coerc j) (hgal j)) (fun j ↦ ?_) hstep
  have hrel := (min_rpow_le_rpow_mul (norm_nonneg (g (x j))) hγ0 hγ1 hτ0).1
  have hmul := mul_norm_grad_le_of_norm_residual_le (hH_bnd j) ((hres j).trans hrel)
  rw [div_mul_eq_mul_div, div_le_iff₀ hM0]; linarith

end ConvergenceTheorems

section Witnesses

/-- **Positive nonsmooth strong-semismoothness witness on `EuclideanSpace ℝ (Fin 2)`:**
the coordinatewise hinge map `G(x₀, x₁) = (max 0 x₀, x₁)` is not Fréchet differentiable at `0`,
yet is strongly semismooth at `0` wrt its Clarke generalized Jacobian. -/
theorem exists_stronglySemismooth_nonsmooth_fin2 :
    ∃ G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ¬ DifferentiableAt ℝ G 0 ∧
      IsStronglySemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) 0 := by
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![max 0 (x 0), x 1]
  refine ⟨G, ?_, ?_⟩
  · intro hdiff
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hdir := hdiff.hasFDerivAt.hasRightDirDerivAt
    have hpos : Tendsto (fun t : ℝ ↦ (t⁻¹ • (G (0 + t • e0) - G 0)) 0) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ G 0 e0 0)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto _).comp (hdir e0)
    have hneg : Tendsto (fun t : ℝ ↦ (t⁻¹ • (G (0 + t • (-e0)) - G 0)) 0) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ G 0 (-e0) 0)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto _).comp (hdir (-e0))
    have hval1 : fderiv ℝ G 0 e0 0 = 1 := by
      refine tendsto_nhds_unique hpos (tendsto_nhds_of_eventually_eq ?_)
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [G, e0, max_eq_right ht.le, inv_mul_cancel₀ ht.ne']
    have hval2 : fderiv ℝ G 0 (-e0) 0 = 0 := by
      refine tendsto_nhds_unique hneg (tendsto_nhds_of_eventually_eq ?_)
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hle : -t ≤ 0 := by linarith
      simp [G, e0, max_eq_left hle]
    have hlin : fderiv ℝ G 0 (-e0) 0 = -(fderiv ℝ G 0 e0 0) := by simp
    linarith
  · let P : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![{x | x 0 ≤ 0}, {x | 0 ≤ x 0}]
    let A0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      piLpBlockDiagCLM ![0, ContinuousLinearMap.id ℝ ℝ]
    let A : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ![A0, ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))]
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, 0]
    have hcont : Continuous G := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_const.max (PiLp.continuous_apply 2 _ 0)
      · exact PiLp.continuous_apply 2 _ 1
    have hPc : ∀ i, IsClosed (P i) := fun i ↦ by
      fin_cases i
      · exact isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const
      · exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
    have hPv : ∀ i, Convex ℝ (P i) := fun i ↦ by
      fin_cases i
      · intro x hx y hy a b ha hb _
        change x 0 ≤ 0 at hx; change y 0 ≤ 0 at hy
        change (a • x + b • y) 0 ≤ 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · intro x hx y hy a b ha hb _
        change 0 ≤ x 0 at hx; change 0 ≤ y 0 at hy
        change 0 ≤ (a • x + b • y) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
    have hPu : ⋃ i, P i = Set.univ := by
      ext x; simp only [mem_iUnion, Fin.exists_fin_two, P, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_ofPred_eq, mem_univ, iff_true]
      exact le_total (x 0) 0
    have hG : ∀ i, ∀ y ∈ P i, G y = A i y + b i := fun i y hy ↦ by
      fin_cases i
      · have hy0 : y 0 ≤ 0 := hy
        ext j; fin_cases j <;> simp [G, A, A0, b, max_eq_left hy0]
      · have hy0 : 0 ≤ y 0 := hy
        ext j; fin_cases j <;> simp [G, A, b, max_eq_right hy0]
    exact isStronglySemismoothWrtAt_clarkeJacobian_of_piecewiseAffine_convex hcont hPc hPv hPu
      A b hG 0

/-- **Negative semismoothness witness (wrong multifunction) on `EuclideanSpace ℝ (Fin 2)`:**
the `1`-Lipschitz map `G(x) = (‖x‖, 0)` is NOT semismooth at `0` wrt the constant `{0}`
multifunction. -/
theorem not_isSemismoothWrtAt_zero_norm_fin2 :
    ¬ IsSemismoothWrtAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![‖x‖, (0 : ℝ)])
      (fun _ ↦ {0}) 0 := by
  intro hss
  have h12 := hss.2.2.2 (1 / 2) (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h12
  let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r / 2, 0]
  have hh_norm : ‖h‖ = r / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [h, Fin.sum_univ_two, Real.sqrt_sq (half_pos hr).le]
  have hh_mem : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right, hh_norm]; linarith
  have hle := hball hh_mem 0 (mem_singleton 0)
  have hval : ‖WithLp.toLp 2 ![‖(0 : EuclideanSpace ℝ (Fin 2)) + h‖, (0 : ℝ)] -
      WithLp.toLp 2 ![‖(0 : EuclideanSpace ℝ (Fin 2))‖, (0 : ℝ)] -
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) h‖ = r / 2 := by
    rw [zero_add, norm_zero, zero_apply, sub_zero, hh_norm,
      EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq (half_pos hr).le]
  rw [hval, hh_norm] at hle
  linarith

/-- **Universal negative semismoothness witness on `EuclideanSpace ℝ (Fin 2)`:**
the continuous map `G(x) = (√|x 0|, 0)` has no right directional derivative at `0`, and hence is
not semismooth at `0` wrt ANY multifunction `𝓜`. -/
theorem not_isSemismoothWrtAt_sqrt_fin2 (𝓜 : EuclideanSpace ℝ (Fin 2) →
    Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) :
    ¬ IsSemismoothWrtAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![√|x 0|, (0 : ℝ)]) 𝓜 0 := by
  intro hss
  obtain ⟨D, hD⟩ := hss.2.2.1
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hlim : Tendsto (fun t : ℝ ↦ (t⁻¹ • (WithLp.toLp 2 ![√|(0 + t • v) 0|, (0 : ℝ)] -
      WithLp.toLp 2 ![√|(0 : EuclideanSpace ℝ (Fin 2)) 0|, (0 : ℝ)])) 0) (𝓝[>] (0 : ℝ))
      (𝓝 (D v 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto _).comp (hD v)
  have hltB : D v 0 < max 1 (D v 0) + 1 :=
    lt_add_of_le_of_pos (le_max_right 1 (D v 0)) zero_lt_one
  have hev := hlim.eventually (Iio_mem_nhds hltB)
  obtain ⟨δ, hδ, hIoo⟩ := Metric.mem_nhdsWithin_iff.1 hev
  let B : ℝ := max 1 (D v 0) + 1
  have hB : 0 < B := by positivity
  let t : ℝ := min (δ / 2) (1 / (4 * B ^ 2))
  have ht0 : 0 < t := lt_min (half_pos hδ) (by positivity)
  have ht_lt : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hval : (t⁻¹ • (WithLp.toLp 2 ![√|(0 + t • v) 0|, (0 : ℝ)] -
      WithLp.toLp 2 ![√|(0 : EuclideanSpace ℝ (Fin 2)) 0|, (0 : ℝ)])) 0 < B :=
    hIoo ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht_lt, ht0⟩
  have hsimp : (t⁻¹ • (WithLp.toLp 2 ![√|(0 + t • v) 0|, (0 : ℝ)] -
      WithLp.toLp 2 ![√|(0 : EuclideanSpace ℝ (Fin 2)) 0|, (0 : ℝ)])) 0 = (√t)⁻¹ := by
    simp only [zero_add, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, PiLp.zero_apply, abs_zero, Real.sqrt_zero, sub_zero, v, mul_one,
      abs_of_pos ht0]
    have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
    have hrt : √t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
    field_simp [ht0.ne', hrt]; linarith
  rw [hsimp] at hval
  have htle : t ≤ 1 / (4 * B ^ 2) := min_le_right _ _
  have hrt_le : √t ≤ 1 / (2 * B) := by
    have h1 : √t ≤ √(1 / (4 * B ^ 2)) := Real.sqrt_le_sqrt htle
    have h2 : √(1 / (4 * B ^ 2)) = 1 / (2 * B) := by
      have heq : (1 : ℝ) / (4 * B ^ 2) = (1 / (2 * B)) ^ 2 := by
        rw [div_pow, one_pow, mul_pow]; norm_num
      rw [heq, Real.sqrt_sq (by positivity)]
    linarith
  have hinv_ge : 2 * B ≤ (√t)⁻¹ := by
    have hrt : 0 < √t := Real.sqrt_pos.2 ht0
    rw [le_inv_comm₀ (by positivity) hrt]
    simpa [one_div] using hrt_le
  linarith

/-- **Sharpness counterexample for unguarded norm-residual descent on `EuclideanSpace ℝ (Fin 2)`:**
for `H = diag(1, 100)` (`1`-strongly positive definite and symmetric), `g = (1/8, 1)`, and
`d = (1/4, -1/100)`, the residual satisfies `‖H d + g‖ ≤ min (1/2) (‖g‖ ^ (1 + 1))` with `γ = 1/2`
and `τ = 1`, yet `0 < ⟪g, d⟫` (an ascent direction!). This shows that either the Galerkin
orthogonality condition or the condition-number guard `ρ * (m + M) < m` is essential for descent. -/
theorem exists_ascent_of_unguarded_min_pow_fin2 :
    ∃ (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g d : EuclideanSpace ℝ (Fin 2)),
      (∀ v w, ⟪H v, w⟫ = ⟪v, H w⟫) ∧
      (∀ v, 1 * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) ∧
      ‖H d + g‖ ≤ min (1 / 2 : ℝ) (‖g‖ ^ (1 + (1 : ℝ))) ∧
      0 < ⟪g, d⟫ := by
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    piLpBlockDiagCLM ![(1 : ℝ) • ContinuousLinearMap.id ℝ ℝ, (100 : ℝ) • ContinuousLinearMap.id ℝ ℝ]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 8, 1]
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, -(1 / 100)]
  refine ⟨H, g, d, ?_, ?_, ?_, ?_⟩
  · intro v w
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, H,
      piLpBlockDiagCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  · intro v
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, H, piLpBlockDiagCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · have hr_norm : ‖H d + g‖ = 3 / 8 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖(H d + g) i‖ ^ 2 = (3 / 8 : ℝ) ^ 2 := by
        simp only [Fin.sum_univ_two, PiLp.add_apply, H, g, d, piLpBlockDiagCLM_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        norm_num
      rw [hsum, Real.sqrt_sq (by norm_num)]
    have hg_sq : ‖g‖ ^ (1 + (1 : ℝ)) = 65 / 64 := by
      rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_two, g, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hr_norm, hg_sq]
    norm_num
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, g, d,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Witnesses

end Optimization
