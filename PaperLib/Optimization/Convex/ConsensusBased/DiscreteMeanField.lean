module

public import PaperLib.Optimization.Convex.ConsensusBased.QuarticBump

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete-Time Mean-Field Consensus-Based Optimization Dynamics

This module develops the discrete-time mean-field (McKean–Vlasov) law iteration for isotropic
consensus-based optimization (CBO) on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **Discrete-time mean-field law recursion and moment evolution**: pushforward law sequence
   `ConsensusBased.meanFieldLaw`, consensus trajectory `ConsensusBased.meanFieldConsensus`,
   Lyapunov energy `ConsensusBased.meanFieldEnergy`, exact one-step energy evolution, and a
   homogeneous one-step fourth-moment growth bound
   (`ConsensusBased.integral_norm_step_pow_four_le`).
2. **One-step energy contraction**: `ConsensusBased.meanFieldEnergy_step_contraction` shows that
   whenever `d * σ^2 < 2 * lam` and `‖m - xStar‖^2 ≤ B_fac * ε`, the discrete-time Lyapunov
   energy contracts exponentially toward `ε`.
3. **Mean-field convergence bootstrap**: combines the quantitative Laplace principle
   (`ConsensusBased.norm_meanFieldSoftmin_sub_le`), the quartic bump mass lower bound
   (`ConsensusBased.integral_quarticBump_step_ge`), and one-step energy contraction to prove
   `meanFieldEnergy xStar (meanFieldLaw ... K) ≤ ε` together with uniform consensus-deviation and
   fourth-moment bounds for all `β ≥ β₀` and sufficiently small step size `Δt = T / K`.

## Main definitions

- `ConsensusBased.meanFieldLaw`: recursive sequence of discrete-time mean-field probability laws.
- `ConsensusBased.meanFieldConsensus`: consensus point `meanFieldSoftmin f β (meanFieldLaw ... k)`.
- `ConsensusBased.meanFieldEnergy`: Lyapunov energy `(1 / 2) * ∫ ‖x - xStar‖ ^ 2 ∂ρ`.

## Main results

- `ConsensusBased.integral_norm_step_pow_four_le`: homogeneous one-step fourth-moment bound.
- `ConsensusBased.meanFieldEnergy_step_eq`, `ConsensusBased.meanFieldEnergy_step_contraction`:
  discrete-time energy evolution and contraction.
- `ConsensusBased.exists_meanField_convergence_and_moments`: global discrete-time mean-field
  convergence and uniform fourth-moment control for isotropic CBO.

## References

- M. Fornasier, T. Klock, and K. Riedl, *Consensus-Based Optimization Methods Converge Globally*,
  SIAM Journal on Optimization, 34(3), 2024, pp. 2973–3004,
  DOI: `10.1137/22m1527805`.
- R. Pinnau, C. Totzeck, O. Tse, and S. Martin, *A consensus-based model for global optimization
  and its mean-field limit*, Mathematical Models and Methods in Applied Sciences, 27(1), 2017,
  pp. 183–204, DOI: `10.1142/s0218202517400061`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace Topology

open ConsensusBased

namespace PaperLib.ConsensusBased

/-- Recursive sequence of discrete-time mean-field CBO probability laws starting from `ρ₀`. -/
@[expose] noncomputable def meanFieldLaw {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    ℕ → Measure (EuclideanSpace ℝ (Fin d))
  | 0 => ρ₀
  | k + 1 =>
    let ρk := meanFieldLaw f β Δt lam σ ρ₀ k
    let m := meanFieldSoftmin f β ρk
    (ρk.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map (meanFieldStepMap Δt lam σ m)

/-- Consensus point `meanFieldSoftmin f β (meanFieldLaw f β Δt lam σ ρ₀ k)` at step `k`. -/
@[expose] noncomputable def meanFieldConsensus {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  meanFieldSoftmin f β (meanFieldLaw f β Δt lam σ ρ₀ k)

@[simp]
lemma meanFieldLaw_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    meanFieldLaw f β Δt lam σ ρ₀ 0 = ρ₀ := rfl

lemma meanFieldLaw_succ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    meanFieldLaw f β Δt lam σ ρ₀ (k + 1) =
      ((meanFieldLaw f β Δt lam σ ρ₀ k).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (meanFieldStepMap Δt lam σ (meanFieldConsensus f β Δt lam σ ρ₀ k)) := rfl

/-- Each iterate `meanFieldLaw f β Δt lam σ ρ₀ k` is a probability measure whenever `ρ₀` is. -/
instance isProbabilityMeasure_meanFieldLaw {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ₀]
    (k : ℕ) : IsProbabilityMeasure (meanFieldLaw f β Δt lam σ ρ₀ k) := by
  induction k with
  | zero => exact ‹IsProbabilityMeasure ρ₀›
  | succ k ih =>
    rw [meanFieldLaw_succ]
    have hm : Measurable (meanFieldStepMap Δt lam σ (meanFieldConsensus f β Δt lam σ ρ₀ k)) :=
      (continuous_meanFieldStepMap Δt lam σ _).measurable
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Mean-field Lyapunov energy `(1 / 2) * ∫ ‖x - xStar‖ ^ 2 ∂ρ`. -/
@[expose] noncomputable def meanFieldEnergy {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / 2) * ∫ x, ‖x - xStar‖ ^ 2 ∂ρ

lemma meanFieldEnergy_def {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    meanFieldEnergy xStar ρ = (1 / 2) * ∫ x, ‖x - xStar‖ ^ 2 ∂ρ := rfl

lemma meanFieldEnergy_nonneg {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ meanFieldEnergy xStar ρ :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-! ### Elementary norm-power inequalities and one-step fourth-moment growth -/

/-- Fourth-moment integrability of `x ↦ ‖x - y‖ ^ 4` from `x ↦ ‖x‖ ^ 4`. -/
theorem integrable_norm_sub_pow_four_of_pow_four {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    (h4 : Integrable (fun x ↦ ‖x‖ ^ 4) ρ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖x - y‖ ^ 4) ρ := by
  refine ((h4.const_mul 8).add (integrable_const (8 * ‖y‖ ^ 4))).mono'
    ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 4).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have hsq : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖)]
  nlinarith [sq_nonneg (‖x - y‖ ^ 2), sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2)]

private lemma integrable_norm_pow_of_sub_pow_four {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    {xStar : EuclideanSpace ℝ (Fin d)}
    (h4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρ) :
    Integrable (fun x ↦ ‖x‖ ^ 4) ρ := by
  refine ((h4.const_mul 8).add (integrable_const (8 * ‖xStar‖ ^ 4))).mono'
    (continuous_norm.pow 4).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri : ‖x‖ ≤ ‖x - xStar‖ + ‖xStar‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - xStar) xStar
  have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - xStar‖ ^ 2 + 2 * ‖xStar‖ ^ 2 := by
    nlinarith [norm_nonneg x, sq_nonneg (‖x - xStar‖ - ‖xStar‖)]
  nlinarith [sq_nonneg (‖x‖ ^ 2), sq_nonneg (‖x - xStar‖ ^ 2 - ‖xStar‖ ^ 2)]

/-- From fourth-moment integrability of `‖x - xStar‖ ^ 4`, obtain second-moment integrability. -/
theorem integrable_norm_sub_sq_of_pow_four {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    {xStar : EuclideanSpace ℝ (Fin d)}
    (h4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρ) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ 2) ρ := by
  refine ((integrable_const (1 : ℝ)).add h4).mono'
    ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖x - xStar‖ ^ 2 - 1)]

/-- From fourth-moment integrability of `‖x - xStar‖ ^ 4`, obtain first-moment integrability of
`‖x‖`. -/
theorem integrable_norm_of_sub_pow_four {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    {xStar : EuclideanSpace ℝ (Fin d)}
    (h4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρ) :
    Integrable (fun x ↦ ‖x‖) ρ := by
  have hx4 : Integrable (fun x ↦ ‖x‖ ^ 4) ρ := integrable_norm_pow_of_sub_pow_four h4
  refine ((integrable_const (1 : ℝ)).add hx4).mono'
    continuous_norm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  by_cases hx : ‖x‖ ≤ 1
  · have hnn : 0 ≤ ‖x‖ ^ 4 := by positivity
    linarith
  · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    have hpow : ‖x‖ ≤ ‖x‖ ^ 4 := le_self_pow₀ hx1 (by norm_num)
    linarith

private lemma young_pow_four_22 (a b : ℝ) : a ^ 2 * b ^ 2 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

private lemma young_pow_four_31 {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 3 * b ≤ a ^ 4 + b ^ 4 := by
  have h1 : a ^ 2 * (a * b) ≤ a ^ 2 * ((a ^ 2 + b ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - b)]) (sq_nonneg a)
  have h2 : a ^ 2 * b ^ 2 ≤ a ^ 4 + b ^ 4 := young_pow_four_22 a b
  have h1' : a ^ 3 * b ≤ a ^ 4 / 2 + a ^ 2 * b ^ 2 / 2 := by
    have heq1 : a ^ 2 * (a * b) = a ^ 3 * b := by ring
    have heq2 : a ^ 2 * ((a ^ 2 + b ^ 2) / 2) = a ^ 4 / 2 + a ^ 2 * b ^ 2 / 2 := by ring
    linarith
  linarith [h1', h2, pow_nonneg hb 4]

/-- Homogeneous one-step fourth-moment growth bound for an isotropic Euler–Maruyama step: there
exist constants `A₁, A₂ > 0` depending only on `(d, lam, σ)` such that for all `0 < Δt ≤ 1` and
all `x, xBar, xStar : EuclideanSpace ℝ (Fin d)`,
`∫ η, ‖step(x, xBar, η) - xStar‖^4 ∂γ ≤ (1 + A₁ Δt) ‖x - xStar‖^4 + A₂ Δt ‖xBar - xStar‖^4`. -/
theorem integral_norm_step_pow_four_le (d : ℕ) {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    ∃ A₁ > 0, ∃ A₂ > 0, ∀ ⦃Δt : ℝ⦄, 0 < Δt → Δt ≤ 1 →
      ∀ (x xBar xStar : EuclideanSpace ℝ (Fin d)),
        ∫ η, ‖meanFieldStepMap Δt lam σ xBar (x, η) - xStar‖ ^ 4
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
          (1 + A₁ * Δt) * ‖x - xStar‖ ^ 4 + A₂ * Δt * ‖xBar - xStar‖ ^ 4 := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  set M₂ : ℝ := (d : ℝ)
  set M₄ : ℝ := ∫ z : E, ‖z‖ ^ 4 ∂γ
  have hM₂_nn : 0 ≤ M₂ := Nat.cast_nonneg d
  have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun _ ↦ by positivity
  set K_v : ℝ := 4 * lam + 6 * lam ^ 2 + 4 * lam ^ 3 + lam ^ 4 +
    (6 + 12 * lam + 6 * lam ^ 2) * σ ^ 2 * M₂ + σ ^ 4 * M₄
  have hKv_pos : 0 < K_v := by
    dsimp [K_v]
    positivity
  refine ⟨32 * K_v, by positivity, 32 * K_v, by positivity, fun Δt hΔt hΔt1 x xBar xStar ↦ ?_⟩
  set u : E := x - xStar
  set e : E := xBar - xStar
  set v : E := e - u
  have hv_eq : xBar - x = v := by simp [v, e, u]
  set c₁ : ℝ := Δt * lam
  set c₂ : ℝ := Real.sqrt Δt * σ * ‖v‖
  have hc₁_nn : 0 ≤ c₁ := mul_nonneg hΔt.le hlam.le
  have hc₂_nn : 0 ≤ c₂ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hσ.le) (norm_nonneg _)
  have hc₂_sq : c₂ ^ 2 = Δt * σ ^ 2 * ‖v‖ ^ 2 := by
    dsimp [c₂]
    rw [mul_pow, mul_pow, Real.sq_sqrt hΔt.le]
  set w : E := u + c₁ • v
  have hstep_eq (η : E) :
      meanFieldStepMap Δt lam σ xBar (x, η) - xStar = w + c₂ • η := by
    dsimp [w, u, c₁, c₂]
    rw [meanFieldStepMap_def, hv_eq]
    abel
  have hexp (η : E) :
      ‖w + c₂ • η‖ ^ 4 =
        (‖w‖ ^ 4 + 4 * c₂ ^ 2 * ⟪w, η⟫ ^ 2 + 2 * c₂ ^ 2 * ‖w‖ ^ 2 * ‖η‖ ^ 2 +
          c₂ ^ 4 * ‖η‖ ^ 4) +
        (4 * c₂ * ‖w‖ ^ 2 * ⟪w, η⟫ + 4 * c₂ ^ 3 * ⟪w, η⟫ * ‖η‖ ^ 2) := by
    have hsq : ‖w + c₂ • η‖ ^ 2 = ‖w‖ ^ 2 + 2 * c₂ * ⟪w, η⟫ + c₂ ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc₂_nn, inner_smul_right]
      ring
    calc
      ‖w + c₂ • η‖ ^ 4 = (‖w + c₂ • η‖ ^ 2) ^ 2 := by ring
      _ = (‖w‖ ^ 2 + 2 * c₂ * ⟪w, η⟫ + c₂ ^ 2 * ‖η‖ ^ 2) ^ 2 := by rw [hsq]
      _ = _ := by ring
  have hint_n2 : Integrable (fun η : E ↦ ‖η‖ ^ 2) γ := integrable_norm_pow_stdGaussian d 2
  have hint_n4 : Integrable (fun η : E ↦ ‖η‖ ^ 4) γ := integrable_norm_pow_stdGaussian d 4
  have hint_inn2 : Integrable (fun η : E ↦ ⟪w, η⟫ ^ 2) γ := by
    refine (hint_n2.const_mul (‖w‖ ^ 2)).mono'
      ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
    have hnn : 0 ≤ ⟪w, η⟫ ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hcs := abs_real_inner_le_norm w η
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hint_odd1 : Integrable (fun η : E ↦ ⟪w, η⟫) γ := by
    refine ((integrable_norm_pow_stdGaussian d 1).const_mul ‖w‖).mono'
      (continuous_const.inner continuous_id).aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
    simpa only [Real.norm_eq_abs, pow_one] using abs_real_inner_le_norm w η
  have hint_odd3 : Integrable (fun η : E ↦ ⟪w, η⟫ * ‖η‖ ^ 2) γ := by
    refine ((integrable_norm_pow_stdGaussian d 3).const_mul ‖w‖).mono'
      ((continuous_const.inner continuous_id).mul (continuous_norm.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖η‖)]
    calc
      |⟪w, η⟫| * ‖η‖ ^ 2 ≤ (‖w‖ * ‖η‖) * ‖η‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w η) (sq_nonneg _)
      _ = ‖w‖ * ‖η‖ ^ 3 := by ring
  have hodd_zero :
      ∫ η : E, (4 * c₂ * ‖w‖ ^ 2 * ⟪w, η⟫ + 4 * c₂ ^ 3 * ⟪w, η⟫ * ‖η‖ ^ 2) ∂γ = 0 := by
    refine integral_odd_stdGaussian fun η ↦ ?_
    simp only [inner_neg_right, norm_neg]
    ring
  have hint_even :
      Integrable (fun η : E ↦ ‖w‖ ^ 4 + 4 * c₂ ^ 2 * ⟪w, η⟫ ^ 2 +
        2 * c₂ ^ 2 * ‖w‖ ^ 2 * ‖η‖ ^ 2 + c₂ ^ 4 * ‖η‖ ^ 4) γ :=
    (((integrable_const _).add (hint_inn2.const_mul _)).add (hint_n2.const_mul _)).add
      (hint_n4.const_mul _)
  have hint_odd :
      Integrable (fun η : E ↦ 4 * c₂ * ‖w‖ ^ 2 * ⟪w, η⟫ + 4 * c₂ ^ 3 * ⟪w, η⟫ * ‖η‖ ^ 2) γ :=
    (hint_odd1.const_mul _).add
      ((hint_odd3.const_mul (4 * c₂ ^ 3)).congr (ae_of_all _ fun _ ↦ by ring))
  have hint_eq :
      ∫ η : E, ‖meanFieldStepMap Δt lam σ xBar (x, η) - xStar‖ ^ 4 ∂γ =
        ‖w‖ ^ 4 + 4 * c₂ ^ 2 * ‖w‖ ^ 2 + 2 * c₂ ^ 2 * ‖w‖ ^ 2 * M₂ + c₂ ^ 4 * M₄ := by
    simp_rw [hstep_eq, hexp]
    rw [integral_add hint_even hint_odd, hodd_zero, add_zero]
    have h1 : Integrable (fun η : E ↦ ‖w‖ ^ 4 + 4 * c₂ ^ 2 * ⟪w, η⟫ ^ 2) γ :=
      (integrable_const _).add (hint_inn2.const_mul _)
    have h2 : Integrable (fun η : E ↦ ‖w‖ ^ 4 + 4 * c₂ ^ 2 * ⟪w, η⟫ ^ 2 +
        2 * c₂ ^ 2 * ‖w‖ ^ 2 * ‖η‖ ^ 2) γ :=
      h1.add (hint_n2.const_mul _)
    rw [integral_add h2 (hint_n4.const_mul _), integral_add h1 (hint_n2.const_mul _),
      integral_add (integrable_const _) (hint_inn2.const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_inner_sq_stdGaussian w, integral_norm_sq_stdGaussian d]
  rw [hint_eq]
  rcases eq_or_ne d 0 with rfl | hd
  · have hu0 : ‖u‖ = 0 := by
      have : u = 0 := Subsingleton.elim _ _
      simp [this]
    have he0 : ‖e‖ = 0 := by
      have : e = 0 := Subsingleton.elim _ _
      simp [this]
    have hv0 : ‖v‖ = 0 := by
      have : v = 0 := Subsingleton.elim _ _
      simp [this]
    have hw0 : ‖w‖ = 0 := by
      have : w = 0 := Subsingleton.elim _ _
      simp [this]
    simp [hu0, he0, hv0, hw0, c₂]
  · have hM₂_ge_one : 1 ≤ M₂ := by
      dsimp [M₂]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    have h42 : 4 * c₂ ^ 2 * ‖w‖ ^ 2 + 2 * c₂ ^ 2 * ‖w‖ ^ 2 * M₂ ≤
        6 * c₂ ^ 2 * ‖w‖ ^ 2 * M₂ := by
      have hnn : 0 ≤ 4 * c₂ ^ 2 * ‖w‖ ^ 2 := by positivity
      calc
        4 * c₂ ^ 2 * ‖w‖ ^ 2 + 2 * c₂ ^ 2 * ‖w‖ ^ 2 * M₂
          ≤ 4 * c₂ ^ 2 * ‖w‖ ^ 2 * M₂ + 2 * c₂ ^ 2 * ‖w‖ ^ 2 * M₂ := by
              nlinarith
        _ = 6 * c₂ ^ 2 * ‖w‖ ^ 2 * M₂ := by ring
    have hw_le : ‖w‖ ≤ ‖u‖ + c₁ * ‖v‖ := by
      calc
        ‖w‖ = ‖u + c₁ • v‖ := rfl
        _ ≤ ‖u‖ + ‖c₁ • v‖ := norm_add_le _ _
        _ = ‖u‖ + c₁ * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc₁_nn]
    have hw2_le : ‖w‖ ^ 2 ≤ (‖u‖ + c₁ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
    have hw4_le : ‖w‖ ^ 4 ≤ (‖u‖ + c₁ * ‖v‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hw_le 4
    have hc₁_le_lam : c₁ ≤ lam := by
      calc c₁ = Δt * lam := rfl
        _ ≤ 1 * lam := mul_le_mul_of_nonneg_right hΔt1 hlam.le
        _ = lam := one_mul lam
    have hΔt2_le : Δt ^ 2 ≤ Δt := by
      calc Δt ^ 2 = Δt * Δt := sq Δt
        _ ≤ Δt * 1 := mul_le_mul_of_nonneg_left hΔt1 hΔt.le
        _ = Δt := mul_one Δt
    have hΔt3_le : Δt ^ 3 ≤ Δt := by
      calc Δt ^ 3 = Δt ^ 2 * Δt := by ring
        _ ≤ Δt * 1 := mul_le_mul hΔt2_le hΔt1 hΔt.le hΔt.le
        _ = Δt := mul_one Δt
    have hΔt4_le : Δt ^ 4 ≤ Δt := by
      calc Δt ^ 4 = Δt ^ 3 * Δt := by ring
        _ ≤ Δt * 1 := mul_le_mul hΔt3_le hΔt1 hΔt.le hΔt.le
        _ = Δt := mul_one Δt
    have hc₁2 : c₁ ^ 2 ≤ Δt * lam ^ 2 := by
      calc c₁ ^ 2 = Δt ^ 2 * lam ^ 2 := by dsimp [c₁]; ring
        _ ≤ Δt * lam ^ 2 := mul_le_mul_of_nonneg_right hΔt2_le (sq_nonneg lam)
    have hc₁3 : c₁ ^ 3 ≤ Δt * lam ^ 3 := by
      calc c₁ ^ 3 = Δt ^ 3 * lam ^ 3 := by dsimp [c₁]; ring
        _ ≤ Δt * lam ^ 3 := mul_le_mul_of_nonneg_right hΔt3_le (pow_nonneg hlam.le 3)
    have hc₁4 : c₁ ^ 4 ≤ Δt * lam ^ 4 := by
      calc c₁ ^ 4 = Δt ^ 4 * lam ^ 4 := by dsimp [c₁]; ring
        _ ≤ Δt * lam ^ 4 := mul_le_mul_of_nonneg_right hΔt4_le (pow_nonneg hlam.le 4)
    have hc₂4 : c₂ ^ 4 ≤ Δt * σ ^ 4 * ‖v‖ ^ 4 := by
      calc
        c₂ ^ 4 = (c₂ ^ 2) ^ 2 := by ring
        _ = Δt ^ 2 * (σ ^ 4 * ‖v‖ ^ 4) := by rw [hc₂_sq]; ring
        _ ≤ Δt * (σ ^ 4 * ‖v‖ ^ 4) := mul_le_mul_of_nonneg_right hΔt2_le (by positivity)
        _ = Δt * σ ^ 4 * ‖v‖ ^ 4 := by ring
    have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
    have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
    have h31 : ‖u‖ ^ 3 * ‖v‖ ≤ ‖u‖ ^ 4 + ‖v‖ ^ 4 := young_pow_four_31 hu_nn hv_nn
    have h22 : ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖u‖ ^ 4 + ‖v‖ ^ 4 := young_pow_four_22 ‖u‖ ‖v‖
    have h13 : ‖u‖ * ‖v‖ ^ 3 ≤ ‖u‖ ^ 4 + ‖v‖ ^ 4 := by
      simpa only [mul_comm, add_comm] using young_pow_four_31 hv_nn hu_nn
    have hterm1 : ‖w‖ ^ 4 ≤ ‖u‖ ^ 4 +
        Δt * (4 * lam + 6 * lam ^ 2 + 4 * lam ^ 3 + lam ^ 4) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
      have hexp4 : (‖u‖ + c₁ * ‖v‖) ^ 4 =
          ‖u‖ ^ 4 + 4 * c₁ * (‖u‖ ^ 3 * ‖v‖) + 6 * c₁ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) +
            4 * c₁ ^ 3 * (‖u‖ * ‖v‖ ^ 3) + c₁ ^ 4 * ‖v‖ ^ 4 := by ring
      have hb1 : 4 * c₁ * (‖u‖ ^ 3 * ‖v‖) ≤ Δt * (4 * lam) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
        calc 4 * c₁ * (‖u‖ ^ 3 * ‖v‖) ≤ 4 * c₁ * (‖u‖ ^ 4 + ‖v‖ ^ 4) :=
              mul_le_mul_of_nonneg_left h31 (by positivity)
          _ = Δt * (4 * lam) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by dsimp [c₁]; ring
      have hb2 : 6 * c₁ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) ≤ Δt * (6 * lam ^ 2) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
        calc 6 * c₁ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2)
              ≤ 6 * (Δt * lam ^ 2) * (‖u‖ ^ 4 + ‖v‖ ^ 4) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hc₁2 (by norm_num)) h22
                  (by positivity) (by positivity)
          _ = Δt * (6 * lam ^ 2) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by ring
      have hb3 : 4 * c₁ ^ 3 * (‖u‖ * ‖v‖ ^ 3) ≤ Δt * (4 * lam ^ 3) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
        calc 4 * c₁ ^ 3 * (‖u‖ * ‖v‖ ^ 3)
              ≤ 4 * (Δt * lam ^ 3) * (‖u‖ ^ 4 + ‖v‖ ^ 4) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hc₁3 (by norm_num)) h13
                  (by positivity) (by positivity)
          _ = Δt * (4 * lam ^ 3) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by ring
      have hb4 : c₁ ^ 4 * ‖v‖ ^ 4 ≤ Δt * lam ^ 4 * (‖u‖ ^ 4 + ‖v‖ ^ 4) :=
        mul_le_mul hc₁4 (le_add_of_nonneg_left (by positivity))
          (by positivity) (by positivity)
      linarith
    have hterm2 : 6 * c₂ ^ 2 * ‖w‖ ^ 2 * M₂ ≤
        Δt * ((6 + 12 * lam + 6 * lam ^ 2) * σ ^ 2 * M₂) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
      have hprod : c₂ ^ 2 * ‖w‖ ^ 2 ≤
          Δt * σ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 + 2 * c₁ * (‖u‖ * ‖v‖ ^ 3) + c₁ ^ 2 * ‖v‖ ^ 4) := by
        calc
          c₂ ^ 2 * ‖w‖ ^ 2 ≤ c₂ ^ 2 * (‖u‖ + c₁ * ‖v‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hw2_le (sq_nonneg c₂)
          _ = Δt * σ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 + 2 * c₁ * (‖u‖ * ‖v‖ ^ 3) + c₁ ^ 2 * ‖v‖ ^ 4) := by
            rw [hc₂_sq]; ring
      have hc₁_sq_le : c₁ ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hc₁_nn hc₁_le_lam 2
      have hbrack :
          ‖u‖ ^ 2 * ‖v‖ ^ 2 + 2 * c₁ * (‖u‖ * ‖v‖ ^ 3) + c₁ ^ 2 * ‖v‖ ^ 4 ≤
            (1 + 2 * lam + lam ^ 2) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
        have h_1 : 2 * c₁ * (‖u‖ * ‖v‖ ^ 3) ≤ 2 * lam * (‖u‖ ^ 4 + ‖v‖ ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc₁_le_lam (by norm_num)) h13
            (by positivity) (by positivity)
        have h_2 : c₁ ^ 2 * ‖v‖ ^ 4 ≤ lam ^ 2 * (‖u‖ ^ 4 + ‖v‖ ^ 4) :=
          mul_le_mul hc₁_sq_le (le_add_of_nonneg_left (by positivity))
            (by positivity) (by positivity)
        linarith
      have hfac : 0 ≤ 6 * (Δt * σ ^ 2) * M₂ := by positivity
      calc
        6 * c₂ ^ 2 * ‖w‖ ^ 2 * M₂ = 6 * M₂ * (c₂ ^ 2 * ‖w‖ ^ 2) := by ring
        _ ≤ 6 * M₂ * (Δt * σ ^ 2 *
              (‖u‖ ^ 2 * ‖v‖ ^ 2 + 2 * c₁ * (‖u‖ * ‖v‖ ^ 3) + c₁ ^ 2 * ‖v‖ ^ 4)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (6 * (Δt * σ ^ 2) * M₂) *
              (‖u‖ ^ 2 * ‖v‖ ^ 2 + 2 * c₁ * (‖u‖ * ‖v‖ ^ 3) + c₁ ^ 2 * ‖v‖ ^ 4) := by ring
        _ ≤ (6 * (Δt * σ ^ 2) * M₂) * ((1 + 2 * lam + lam ^ 2) * (‖u‖ ^ 4 + ‖v‖ ^ 4)) :=
            mul_le_mul_of_nonneg_left hbrack hfac
        _ = Δt * ((6 + 12 * lam + 6 * lam ^ 2) * σ ^ 2 * M₂) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by ring
    have hterm3 : c₂ ^ 4 * M₄ ≤ Δt * (σ ^ 4 * M₄) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
      calc c₂ ^ 4 * M₄ ≤ (Δt * σ ^ 4 * ‖v‖ ^ 4) * M₄ := mul_le_mul_of_nonneg_right hc₂4 hM₄_nn
        _ = Δt * (σ ^ 4 * M₄) * ‖v‖ ^ 4 := by ring
        _ ≤ Δt * (σ ^ 4 * M₄) * (‖u‖ ^ 4 + ‖v‖ ^ 4) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hv4_le : ‖v‖ ^ 4 ≤ 8 * ‖u‖ ^ 4 + 8 * ‖e‖ ^ 4 := by
      have htri : ‖v‖ ≤ ‖e‖ + ‖u‖ := norm_sub_le e u
      have hsq : ‖v‖ ^ 2 ≤ 2 * ‖e‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
        nlinarith only [htri, norm_nonneg v, norm_nonneg e, hu_nn, sq_nonneg (‖e‖ - ‖u‖)]
      have hsq4 : (‖v‖ ^ 2) ^ 2 ≤ (2 * ‖e‖ ^ 2 + 2 * ‖u‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg ‖v‖) hsq 2
      have hring : ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 := by ring
      nlinarith only [hring, hsq4, sq_nonneg (‖e‖ ^ 2 - ‖u‖ ^ 2)]
    have hsum_uv : ‖u‖ ^ 4 + ‖v‖ ^ 4 ≤ 32 * ‖u‖ ^ 4 + 32 * ‖e‖ ^ 4 := by
      linarith only [hv4_le, pow_nonneg hu_nn 4, pow_nonneg (norm_nonneg e) 4]
    have hcomb :
        ‖w‖ ^ 4 + 4 * c₂ ^ 2 * ‖w‖ ^ 2 + 2 * c₂ ^ 2 * ‖w‖ ^ 2 * M₂ + c₂ ^ 4 * M₄ ≤
          ‖u‖ ^ 4 + Δt * K_v * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
      have hKv_eq : Δt * K_v * (‖u‖ ^ 4 + ‖v‖ ^ 4) =
          Δt * (4 * lam + 6 * lam ^ 2 + 4 * lam ^ 3 + lam ^ 4) * (‖u‖ ^ 4 + ‖v‖ ^ 4) +
          Δt * ((6 + 12 * lam + 6 * lam ^ 2) * σ ^ 2 * M₂) * (‖u‖ ^ 4 + ‖v‖ ^ 4) +
          Δt * (σ ^ 4 * M₄) * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
        dsimp [K_v]; ring
      linarith only [h42, hterm1, hterm2, hterm3, hKv_eq]
    have hfinal : Δt * K_v * (‖u‖ ^ 4 + ‖v‖ ^ 4) ≤
        32 * K_v * Δt * ‖u‖ ^ 4 + 32 * K_v * Δt * ‖e‖ ^ 4 := by
      have h := mul_le_mul_of_nonneg_left hsum_uv (mul_nonneg hΔt.le hKv_pos.le)
      linarith only [h]
    linarith only [hcomb, hfinal]

/-- Product integrability of `p ↦ ‖meanFieldStepMap Δt lam σ m p - xStar‖ ^ 4` under `ρ.prod γ`. -/
theorem integrable_meanFieldStepMap_pow_four {d : ℕ}
    {xStar m : EuclideanSpace ℝ (Fin d)}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    (h4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρ) (Δt lam σ : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖meanFieldStepMap Δt lam σ m p - xStar‖ ^ 4)
      (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  set a := 1 + |Δt * lam|
  set b := |Δt * lam| * ‖m - xStar‖
  set c := |Real.sqrt Δt * σ|
  have hdom : Integrable (fun p : E × E ↦
      64 * (a ^ 4 + c ^ 4 * ‖p.2‖ ^ 4) * ‖p.1 - xStar‖ ^ 4 +
        64 * (b ^ 4 + c ^ 4 * ‖m - xStar‖ ^ 4 * ‖p.2‖ ^ 4)) (ρ.prod γ) := by
    have ha_int : Integrable (fun p : E × E ↦ (64 * a ^ 4) * ‖p.1 - xStar‖ ^ 4) (ρ.prod γ) :=
      (h4.const_mul (64 * a ^ 4)).comp_fst γ
    have hc_int : Integrable (fun p : E × E ↦
        64 * c ^ 4 * ‖p.2‖ ^ 4 * ‖p.1 - xStar‖ ^ 4) (ρ.prod γ) := by
      have h := h4.mul_prod ((integrable_norm_pow_stdGaussian d 4).const_mul (64 * c ^ 4))
      refine h.congr (ae_of_all _ fun p ↦ ?_)
      dsimp only; ring
    have hb_int : Integrable (fun _ : E × E ↦ 64 * b ^ 4) (ρ.prod γ) := integrable_const _
    have hd_int : Integrable (fun p : E × E ↦
        (64 * c ^ 4 * ‖m - xStar‖ ^ 4) * ‖p.2‖ ^ 4) (ρ.prod γ) :=
      ((integrable_norm_pow_stdGaussian d 4).const_mul
        (64 * c ^ 4 * ‖m - xStar‖ ^ 4)).comp_snd ρ
    have h12 : Integrable (fun p : E × E ↦
        64 * (a ^ 4 + c ^ 4 * ‖p.2‖ ^ 4) * ‖p.1 - xStar‖ ^ 4) (ρ.prod γ) := by
      refine (ha_int.add hc_int).congr (ae_of_all _ fun p ↦ ?_)
      dsimp only [Pi.add_apply]; ring
    have h34 : Integrable (fun p : E × E ↦
        64 * (b ^ 4 + c ^ 4 * ‖m - xStar‖ ^ 4 * ‖p.2‖ ^ 4)) (ρ.prod γ) := by
      refine (hb_int.add hd_int).congr (ae_of_all _ fun p ↦ ?_)
      dsimp only [Pi.add_apply]; ring
    exact h12.add h34
  refine hdom.mono'
    (((continuous_norm.comp ((continuous_meanFieldStepMap Δt lam σ m).sub continuous_const)).pow 4)
      |>.aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri :
      ‖meanFieldStepMap Δt lam σ m p - xStar‖ ≤
        a * ‖p.1 - xStar‖ + b + c * (‖p.1 - xStar‖ + ‖m - xStar‖) * ‖p.2‖ := by
    have hrew : meanFieldStepMap Δt lam σ m p - xStar =
        (p.1 - xStar) + (Δt * lam) • ((m - xStar) - (p.1 - xStar)) +
          (Real.sqrt Δt * σ * ‖m - p.1‖) • p.2 := by
      have hsub : m - p.1 = (m - xStar) - (p.1 - xStar) := by abel
      rw [meanFieldStepMap_def, hsub]; abel
    rw [hrew]
    have h1 := norm_add_le
      ((p.1 - xStar) + (Δt * lam) • ((m - xStar) - (p.1 - xStar)))
      ((Real.sqrt Δt * σ * ‖m - p.1‖) • p.2)
    have h2 := norm_add_le (p.1 - xStar) ((Δt * lam) • ((m - xStar) - (p.1 - xStar)))
    have h3 : ‖(Δt * lam) • ((m - xStar) - (p.1 - xStar))‖ ≤
        |Δt * lam| * (‖m - xStar‖ + ‖p.1 - xStar‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
    have h4' : ‖(Real.sqrt Δt * σ * ‖m - p.1‖) • p.2‖ ≤
        c * (‖p.1 - xStar‖ + ‖m - xStar‖) * ‖p.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      have hmp : ‖m - p.1‖ ≤ ‖p.1 - xStar‖ + ‖m - xStar‖ := by
        have : m - p.1 = (m - xStar) - (p.1 - xStar) := by abel
        rw [this]; linarith [norm_sub_le (m - xStar) (p.1 - xStar)]
      have hnn : 0 ≤ c * ‖p.2‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      calc
        c * ‖m - p.1‖ * ‖p.2‖ = (c * ‖p.2‖) * ‖m - p.1‖ := by ring
        _ ≤ (c * ‖p.2‖) * (‖p.1 - xStar‖ + ‖m - xStar‖) := mul_le_mul_of_nonneg_left hmp hnn
        _ = c * (‖p.1 - xStar‖ + ‖m - xStar‖) * ‖p.2‖ := by ring
    dsimp [a, b]
    linarith
  have hpow4 : ‖meanFieldStepMap Δt lam σ m p - xStar‖ ^ 4 ≤
      ((a * ‖p.1 - xStar‖ + c * ‖p.1 - xStar‖ * ‖p.2‖) +
        (b + c * ‖m - xStar‖ * ‖p.2‖)) ^ 4 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
    linarith
  have hfour (u v : ℝ) : (u + v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
    have hsq : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
    nlinarith [sq_nonneg ((u + v) ^ 2), sq_nonneg (u ^ 2 - v ^ 2)]
  have hA := hfour (a * ‖p.1 - xStar‖) (c * ‖p.1 - xStar‖ * ‖p.2‖)
  have hB := hfour b (c * ‖m - xStar‖ * ‖p.2‖)
  have hcomb := hfour (a * ‖p.1 - xStar‖ + c * ‖p.1 - xStar‖ * ‖p.2‖)
    (b + c * ‖m - xStar‖ * ‖p.2‖)
  have hmul1 : (a * ‖p.1 - xStar‖) ^ 4 = a ^ 4 * ‖p.1 - xStar‖ ^ 4 := by ring
  have hmul2 : (c * ‖p.1 - xStar‖ * ‖p.2‖) ^ 4 = c ^ 4 * ‖p.2‖ ^ 4 * ‖p.1 - xStar‖ ^ 4 := by ring
  have hmul3 : (c * ‖m - xStar‖ * ‖p.2‖) ^ 4 = c ^ 4 * ‖m - xStar‖ ^ 4 * ‖p.2‖ ^ 4 := by ring
  linarith

/-- Fourth-moment integrability propagates along `meanFieldLaw`. -/
theorem integrable_norm_sub_pow_four_meanFieldLaw {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    (h4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρ₀)
    (β Δt lam σ : ℝ) (k : ℕ) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ 4) (meanFieldLaw f β Δt lam σ ρ₀ k) := by
  induction k with
  | zero => exact h4
  | succ k ih =>
    rw [meanFieldLaw_succ]
    have hm_meas : Measurable (meanFieldStepMap Δt lam σ (meanFieldConsensus f β Δt lam σ ρ₀ k)) :=
      (continuous_meanFieldStepMap Δt lam σ _).measurable
    have hf_meas : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - xStar‖ ^ 4)
        (((meanFieldLaw f β Δt lam σ ρ₀ k).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
          (meanFieldStepMap Δt lam σ (meanFieldConsensus f β Δt lam σ ρ₀ k))) :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 4).aestronglyMeasurable
    exact (integrable_map_measure hf_meas hm_meas.aemeasurable).mpr
      (integrable_meanFieldStepMap_pow_four ih Δt lam σ)

/-! ### Exact one-step energy evolution and contraction -/

/-- One-step energy evolution identity for an isotropic Euler–Maruyama pushforward. -/
theorem meanFieldEnergy_step_eq {d : ℕ} {xStar m : EuclideanSpace ℝ (Fin d)}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    (h2 : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) ρ) {Δt lam σ : ℝ} (hΔt : 0 ≤ Δt) :
    let ρ' := (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map (meanFieldStepMap Δt lam σ m)
    meanFieldEnergy xStar ρ' =
      (1 - Δt * (2 * lam - (d : ℝ) * σ ^ 2) + Δt ^ 2 * lam ^ 2) * meanFieldEnergy xStar ρ +
        Δt * (lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2) * (∫ x, ⟪x - xStar, m - xStar⟫ ∂ρ) +
        (1 / 2) * Δt * ((d : ℝ) * σ ^ 2 + Δt * lam ^ 2) * ‖m - xStar‖ ^ 2 := by
  intro ρ'
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  have hm_meas : Measurable (meanFieldStepMap Δt lam σ m) :=
    (continuous_meanFieldStepMap Δt lam σ m).measurable
  have h1 : Integrable (fun x : E ↦ ‖x - xStar‖) ρ := by
    refine ((integrable_const (1 : ℝ)).add h2).mono'
      (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖x - xStar‖ - 1)]
  have hprod_int :
      Integrable (fun p : E × E ↦ ‖meanFieldStepMap Δt lam σ m p - xStar‖ ^ 2) (ρ.prod γ) := by
    set a := 1 + |Δt * lam|
    set b := |Δt * lam| * ‖m - xStar‖
    set c := |Real.sqrt Δt * σ|
    have hdom : Integrable (fun p : E × E ↦
        (4 * a ^ 2 + 4 * c ^ 2 * ‖p.2‖ ^ 2) * ‖p.1 - xStar‖ ^ 2 +
          (4 * b ^ 2 + 4 * c ^ 2 * ‖m - xStar‖ ^ 2 * ‖p.2‖ ^ 2)) (ρ.prod γ) := by
      have ha_int : Integrable (fun p : E × E ↦ (4 * a ^ 2) * ‖p.1 - xStar‖ ^ 2) (ρ.prod γ) :=
        (h2.const_mul (4 * a ^ 2)).comp_fst γ
      have hc_int : Integrable (fun p : E × E ↦
          4 * c ^ 2 * ‖p.2‖ ^ 2 * ‖p.1 - xStar‖ ^ 2) (ρ.prod γ) := by
        have h := h2.mul_prod ((integrable_norm_pow_stdGaussian d 2).const_mul (4 * c ^ 2))
        refine h.congr (ae_of_all _ fun p ↦ ?_)
        dsimp only; ring
      have hb_int : Integrable (fun _ : E × E ↦ 4 * b ^ 2) (ρ.prod γ) := integrable_const _
      have hd_int : Integrable (fun p : E × E ↦
          (4 * c ^ 2 * ‖m - xStar‖ ^ 2) * ‖p.2‖ ^ 2) (ρ.prod γ) :=
        ((integrable_norm_pow_stdGaussian d 2).const_mul
          (4 * c ^ 2 * ‖m - xStar‖ ^ 2)).comp_snd ρ
      have h12 : Integrable (fun p : E × E ↦
          (4 * a ^ 2 + 4 * c ^ 2 * ‖p.2‖ ^ 2) * ‖p.1 - xStar‖ ^ 2) (ρ.prod γ) := by
        refine (ha_int.add hc_int).congr (ae_of_all _ fun p ↦ ?_)
        dsimp only [Pi.add_apply]; ring
      exact h12.add (hb_int.add hd_int)
    refine hdom.mono'
      (((continuous_norm.comp
        ((continuous_meanFieldStepMap Δt lam σ m).sub continuous_const)).pow 2)
        |>.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri :
        ‖meanFieldStepMap Δt lam σ m p - xStar‖ ≤
          a * ‖p.1 - xStar‖ + b + c * (‖p.1 - xStar‖ + ‖m - xStar‖) * ‖p.2‖ := by
      have hrew : meanFieldStepMap Δt lam σ m p - xStar =
          (p.1 - xStar) + (Δt * lam) • ((m - xStar) - (p.1 - xStar)) +
            (Real.sqrt Δt * σ * ‖m - p.1‖) • p.2 := by
        have hsub : m - p.1 = (m - xStar) - (p.1 - xStar) := by abel
        rw [meanFieldStepMap_def, hsub]; abel
      rw [hrew]
      have h1' := norm_add_le
        ((p.1 - xStar) + (Δt * lam) • ((m - xStar) - (p.1 - xStar)))
        ((Real.sqrt Δt * σ * ‖m - p.1‖) • p.2)
      have h2' := norm_add_le (p.1 - xStar) ((Δt * lam) • ((m - xStar) - (p.1 - xStar)))
      have h3' : ‖(Δt * lam) • ((m - xStar) - (p.1 - xStar))‖ ≤
          |Δt * lam| * (‖m - xStar‖ + ‖p.1 - xStar‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
      have h4' : ‖(Real.sqrt Δt * σ * ‖m - p.1‖) • p.2‖ ≤
          c * (‖p.1 - xStar‖ + ‖m - xStar‖) * ‖p.2‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
        have hmp : ‖m - p.1‖ ≤ ‖p.1 - xStar‖ + ‖m - xStar‖ := by
          have : m - p.1 = (m - xStar) - (p.1 - xStar) := by abel
          rw [this]; linarith [norm_sub_le (m - xStar) (p.1 - xStar)]
        have hnn : 0 ≤ c * ‖p.2‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
        calc
          c * ‖m - p.1‖ * ‖p.2‖ = (c * ‖p.2‖) * ‖m - p.1‖ := by ring
          _ ≤ (c * ‖p.2‖) * (‖p.1 - xStar‖ + ‖m - xStar‖) := mul_le_mul_of_nonneg_left hmp hnn
          _ = c * (‖p.1 - xStar‖ + ‖m - xStar‖) * ‖p.2‖ := by ring
      dsimp [a, b]; linarith
    have hsq : ‖meanFieldStepMap Δt lam σ m p - xStar‖ ^ 2 ≤
        ((a * ‖p.1 - xStar‖ + c * ‖p.1 - xStar‖ * ‖p.2‖) +
          (b + c * ‖m - xStar‖ * ‖p.2‖)) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2; linarith
    have htwo (u v : ℝ) : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
    have hA := htwo (a * ‖p.1 - xStar‖) (c * ‖p.1 - xStar‖ * ‖p.2‖)
    have hB := htwo b (c * ‖m - xStar‖ * ‖p.2‖)
    have hC := htwo (a * ‖p.1 - xStar‖ + c * ‖p.1 - xStar‖ * ‖p.2‖)
      (b + c * ‖m - xStar‖ * ‖p.2‖)
    nlinarith
  have hmap_eq :
      ∫ x, ‖x - xStar‖ ^ 2 ∂ρ' =
        ∫ p : E × E, ‖meanFieldStepMap Δt lam σ m p - xStar‖ ^ 2 ∂(ρ.prod γ) :=
    integral_map hm_meas.aemeasurable
      ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable
  rw [meanFieldEnergy_def, hmap_eq, integral_prod _ hprod_int]
  have hinner (x : E) :
      ∫ η : E, ‖meanFieldStepMap Δt lam σ m (x, η) - xStar‖ ^ 2 ∂γ =
        (1 - Δt * (2 * lam - (d : ℝ) * σ ^ 2) + Δt ^ 2 * lam ^ 2) * ‖x - xStar‖ ^ 2 +
          2 * Δt * (lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2) * ⟪x - xStar, m - xStar⟫ +
          Δt * ((d : ℝ) * σ ^ 2 + Δt * lam ^ 2) * ‖m - xStar‖ ^ 2 := by
    set u := x - xStar
    set e := m - xStar
    set w := u + (Δt * lam) • (e - u)
    set c₂ := Real.sqrt Δt * σ * ‖e - u‖
    have hrew (η : E) : meanFieldStepMap Δt lam σ m (x, η) - xStar = w + c₂ • η := by
      dsimp [w, u, c₂]
      rw [meanFieldStepMap_def]
      have : m - x = e - u := by simp [e, u]
      rw [this]; abel
    have hexp (η : E) :
        ‖w + c₂ • η‖ ^ 2 = ‖w‖ ^ 2 + (2 * c₂) * ⟪w, η⟫ + c₂ ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
      ring
    simp_rw [hrew, hexp]
    have hint_n2 : Integrable (fun η : E ↦ ‖η‖ ^ 2) γ := integrable_norm_pow_stdGaussian d 2
    have hint_odd : Integrable (fun η : E ↦ ⟪w, η⟫) γ := by
      refine ((integrable_norm_pow_stdGaussian d 1).const_mul ‖w‖).mono'
        (continuous_const.inner continuous_id).aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
      simpa only [Real.norm_eq_abs, pow_one] using abs_real_inner_le_norm w η
    have hodd0 : ∫ η : E, ⟪w, η⟫ ∂γ = 0 :=
      integral_odd_stdGaussian fun η ↦ by simp only [inner_neg_right]
    have hadd1 : Integrable (fun η : E ↦ ‖w‖ ^ 2 + 2 * c₂ * ⟪w, η⟫) γ :=
      (integrable_const _).add (hint_odd.const_mul _)
    rw [integral_add hadd1 (hint_n2.const_mul _),
      integral_add (integrable_const _) (hint_odd.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      hodd0, mul_zero, add_zero, integral_norm_sq_stdGaussian d]
    have hw_sq : ‖w‖ ^ 2 = (1 - 2 * Δt * lam + Δt ^ 2 * lam ^ 2) * ‖u‖ ^ 2 +
        2 * Δt * lam * (1 - Δt * lam) * ⟪u, e⟫ + Δt ^ 2 * lam ^ 2 * ‖e‖ ^ 2 := by
      have hw_alt : w = (1 - Δt * lam) • u + (Δt * lam) • e := by
        dsimp [w]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [hw_alt, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hc₂_sq : c₂ ^ 2 = Δt * σ ^ 2 * (‖u‖ ^ 2 - 2 * ⟪u, e⟫ + ‖e‖ ^ 2) := by
      dsimp [c₂]
      rw [mul_pow, mul_pow, Real.sq_sqrt hΔt, norm_sub_sq_real, real_inner_comm]
      ring
    rw [hw_sq, hc₂_sq]
    ring
  simp_rw [hinner]
  have hint_inn : Integrable (fun x : E ↦ ⟪x - xStar, m - xStar⟫) ρ := by
    refine (h1.const_mul ‖m - xStar‖).mono'
      ((continuous_id.sub continuous_const).inner continuous_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, mul_comm]
    exact abs_real_inner_le_norm (x - xStar) (m - xStar)
  have hsum12 :
      Integrable (fun x : E ↦
        (1 - Δt * (2 * lam - (d : ℝ) * σ ^ 2) + Δt ^ 2 * lam ^ 2) * ‖x - xStar‖ ^ 2 +
          2 * Δt * (lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2) * ⟪x - xStar, m - xStar⟫) ρ :=
    (h2.const_mul _).add (hint_inn.const_mul _)
  rw [integral_add hsum12 (integrable_const _),
    integral_add (h2.const_mul _) (hint_inn.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    meanFieldEnergy_def]
  ring

/-- One-step energy contraction: under `d * σ^2 < 2 * lam`, there exist `B_fac > 0` and `Δt_E > 0`
(depending only on `d, lam, σ`) such that whenever `0 < Δt ≤ Δt_E` and `‖m - xStar‖^2 ≤ B_fac * ε`,
the single-step pushforward energy satisfies
`V(ρ') ≤ max ε (Real.exp (-(3 / 4) * (2 * lam - d * σ^2) * Δt) * V(ρ))`. -/
theorem meanFieldEnergy_step_contraction (d : ℕ) {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (hdrift : (d : ℝ) * σ ^ 2 < 2 * lam) :
    ∃ B_fac > 0, ∃ Δt_E > 0,
      ∀ {xStar m : EuclideanSpace ℝ (Fin d)}
        {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ],
        Integrable (fun x ↦ ‖x - xStar‖ ^ 2) ρ →
        ∀ ⦃ε Δt : ℝ⦄, 0 < ε → 0 < Δt → Δt ≤ Δt_E →
          ‖m - xStar‖ ^ 2 ≤ B_fac * ε →
          let ρ' := (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
            (meanFieldStepMap Δt lam σ m)
          meanFieldEnergy xStar ρ' ≤
            max ε (Real.exp (-(3 / 4) * (2 * lam - (d : ℝ) * σ ^ 2) * Δt) *
              meanFieldEnergy xStar ρ) := by
  set κ₀ : ℝ := 2 * lam - (d : ℝ) * σ ^ 2
  have hκ₀ : 0 < κ₀ := sub_pos.mpr hdrift
  set M_c : ℝ := lam + (d : ℝ) * σ ^ 2 + κ₀ / 8
  have hMc : 0 < M_c := by dsimp [M_c]; positivity
  set α : ℝ := κ₀ / (16 * M_c)
  have hα : 0 < α := by positivity
  set C_e : ℝ := M_c / (2 * α) + (1 / 2) * ((d : ℝ) * σ ^ 2 + κ₀ / 8)
  have hCe : 0 < C_e := by dsimp [C_e]; positivity
  set B_fac : ℝ := κ₀ / (16 * C_e)
  have hBfac : 0 < B_fac := by positivity
  set Δt_E : ℝ := min (κ₀ / (8 * lam ^ 2)) (1 / κ₀)
  have hΔtE : 0 < Δt_E := lt_min (by positivity) (by positivity)
  refine ⟨B_fac, hBfac, Δt_E, hΔtE, fun {xStar m ρ} _ h2 ε Δt hε hΔt hΔtle hmle ↦ ?_⟩
  dsimp only
  set ρ' := (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map (meanFieldStepMap Δt lam σ m)
  have hΔt_lam : Δt * lam ^ 2 ≤ κ₀ / 8 := by
    have h1 : Δt ≤ κ₀ / (8 * lam ^ 2) := hΔtle.trans (min_le_left _ _)
    have h2' := mul_le_mul_of_nonneg_right h1 (sq_nonneg lam)
    have hne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
    have hsimp : κ₀ / (8 * lam ^ 2) * lam ^ 2 = κ₀ / 8 := by field_simp
    linarith only [h2', hsimp]
  have hΔt_κ : Δt * κ₀ ≤ 1 := by
    have h1 : Δt ≤ 1 / κ₀ := hΔtle.trans (min_le_right _ _)
    have h2' := mul_le_mul_of_nonneg_right h1 hκ₀.le
    rwa [div_mul_cancel₀ 1 hκ₀.ne'] at h2'
  have h1 : Integrable (fun x ↦ ‖x - xStar‖) ρ := by
    refine ((integrable_const (1 : ℝ)).add h2).mono'
      (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    nlinarith only [sq_nonneg (‖x - xStar‖ - 1)]
  have hint_inn : Integrable (fun x ↦ ⟪x - xStar, m - xStar⟫) ρ := by
    refine (h1.const_mul ‖m - xStar‖).mono'
      ((continuous_id.sub continuous_const).inner continuous_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, mul_comm]
    exact abs_real_inner_le_norm (x - xStar) (m - xStar)
  have heq :
      meanFieldEnergy xStar ρ' =
        (1 - Δt * κ₀ + Δt ^ 2 * lam ^ 2) * meanFieldEnergy xStar ρ +
          Δt * (lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2) * (∫ x, ⟪x - xStar, m - xStar⟫ ∂ρ) +
          (1 / 2) * Δt * ((d : ℝ) * σ ^ 2 + Δt * lam ^ 2) * ‖m - xStar‖ ^ 2 := by
    simpa only [κ₀] using meanFieldEnergy_step_eq h2 hΔt.le (lam := lam) (σ := σ) (m := m)
  set V := meanFieldEnergy xStar ρ
  have hV_nn : 0 ≤ V := meanFieldEnergy_nonneg xStar ρ
  -- Bound |∫ ⟪x - xStar, m - xStar⟫ ∂ρ| ≤ α * V + (1 / (2 * α)) * ‖m - xStar‖^2
  have hinn_bd : |∫ x, ⟪x - xStar, m - xStar⟫ ∂ρ| ≤ α * V + (1 / (2 * α)) * ‖m - xStar‖ ^ 2 := by
    have hpt (x : EuclideanSpace ℝ (Fin d)) :
        |⟪x - xStar, m - xStar⟫| ≤ (α / 2) * ‖x - xStar‖ ^ 2 + (1 / (2 * α)) * ‖m - xStar‖ ^ 2 := by
      have hcs : |⟪x - xStar, m - xStar⟫| ≤ ‖x - xStar‖ * ‖m - xStar‖ :=
        abs_real_inner_le_norm _ _
      have ham : ‖x - xStar‖ * ‖m - xStar‖ ≤
          (α / 2) * ‖x - xStar‖ ^ 2 + (1 / (2 * α)) * ‖m - xStar‖ ^ 2 := by
        have hsq : 0 ≤ (α * ‖x - xStar‖ - ‖m - xStar‖) ^ 2 := sq_nonneg _
        have hdiv := div_nonneg hsq (by positivity : (0 : ℝ) ≤ 2 * α)
        have hexp : (α * ‖x - xStar‖ - ‖m - xStar‖) ^ 2 / (2 * α) =
            (α / 2) * ‖x - xStar‖ ^ 2 + (1 / (2 * α)) * ‖m - xStar‖ ^ 2 -
              ‖x - xStar‖ * ‖m - xStar‖ := by
          field_simp; ring
        linarith only [hdiv, hexp]
      exact hcs.trans ham
    have habs_le : |∫ x, ⟪x - xStar, m - xStar⟫ ∂ρ| ≤ ∫ x, |⟪x - xStar, m - xStar⟫| ∂ρ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ ⟪x - xStar, m - xStar⟫)
    have hint_rhs : Integrable (fun x ↦ (α / 2) * ‖x - xStar‖ ^ 2 +
        (1 / (2 * α)) * ‖m - xStar‖ ^ 2) ρ :=
      (h2.const_mul _).add (integrable_const _)
    have hmono := integral_mono hint_inn.abs hint_rhs hpt
    rw [integral_add (h2.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    have hV_eq : (α / 2) * ∫ x, ‖x - xStar‖ ^ 2 ∂ρ = α * V := by
      dsimp [V, meanFieldEnergy]; ring
    linarith only [habs_le, hmono, hV_eq]
  have hcoeff_bd : |lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2| ≤ M_c := by
    rw [abs_le]
    have hd_nn : 0 ≤ (d : ℝ) * σ ^ 2 := by positivity
    have hΔt_nn : 0 ≤ Δt * lam ^ 2 := by positivity
    have hMc_eq : M_c = lam + (d : ℝ) * σ ^ 2 + κ₀ / 8 := rfl
    constructor <;> linarith only [hlam, hd_nn, hΔt_nn, hΔt_lam, hMc_eq, hκ₀]
  have hcross :
      Δt * (lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2) * (∫ x, ⟪x - xStar, m - xStar⟫ ∂ρ) ≤
        Δt * M_c * (α * V + (1 / (2 * α)) * ‖m - xStar‖ ^ 2) := by
    have h1' : (lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2) * (∫ x, ⟪x - xStar, m - xStar⟫ ∂ρ) ≤
        |lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2| * |∫ x, ⟪x - xStar, m - xStar⟫ ∂ρ| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2' : |lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2| * |∫ x, ⟪x - xStar, m - xStar⟫ ∂ρ| ≤
        M_c * (α * V + (1 / (2 * α)) * ‖m - xStar‖ ^ 2) :=
      mul_le_mul hcoeff_bd hinn_bd (abs_nonneg _) hMc.le
    calc
      Δt * (lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2) * (∫ x, ⟪x - xStar, m - xStar⟫ ∂ρ)
        = Δt * ((lam - (d : ℝ) * σ ^ 2 - Δt * lam ^ 2) * (∫ x, ⟪x - xStar, m - xStar⟫ ∂ρ)) := by
            ring
      _ ≤ Δt * (M_c * (α * V + (1 / (2 * α)) * ‖m - xStar‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (h1'.trans h2') hΔt.le
      _ = Δt * M_c * (α * V + (1 / (2 * α)) * ‖m - xStar‖ ^ 2) := by ring
  have hMα : M_c * α = κ₀ / 16 := by dsimp [α]; field_simp
  have hCe_eq : M_c * (1 / (2 * α)) + (1 / 2) * ((d : ℝ) * σ ^ 2 + κ₀ / 8) = C_e := by
    dsimp [C_e]; ring
  have hCB : C_e * B_fac = κ₀ / 16 := by dsimp [B_fac]; field_simp
  have hterm_e :
      (1 / 2) * Δt * ((d : ℝ) * σ ^ 2 + Δt * lam ^ 2) * ‖m - xStar‖ ^ 2 ≤
        (1 / 2) * Δt * ((d : ℝ) * σ ^ 2 + κ₀ / 8) * ‖m - xStar‖ ^ 2 := by
    have hnn : 0 ≤ (1 / 2) * Δt * ‖m - xStar‖ ^ 2 := by positivity
    have hle := mul_le_mul_of_nonneg_left (add_le_add_left hΔt_lam ((d : ℝ) * σ ^ 2)) hnn
    linarith only [hle]
  have hterm_V :
      (1 - Δt * κ₀ + Δt ^ 2 * lam ^ 2) * V ≤ (1 - (7 / 8) * Δt * κ₀) * V := by
    have hsq : Δt ^ 2 * lam ^ 2 ≤ Δt * (κ₀ / 8) := by
      calc Δt ^ 2 * lam ^ 2 = Δt * (Δt * lam ^ 2) := by ring
        _ ≤ Δt * (κ₀ / 8) := mul_le_mul_of_nonneg_left hΔt_lam hΔt.le
    have hcoeff : 1 - Δt * κ₀ + Δt ^ 2 * lam ^ 2 ≤ 1 - (7 / 8) * Δt * κ₀ := by linarith only [hsq]
    exact mul_le_mul_of_nonneg_right hcoeff hV_nn
  have hV'_le :
      meanFieldEnergy xStar ρ' ≤ (1 - (13 / 16) * κ₀ * Δt) * V + (1 / 16) * κ₀ * Δt * ε := by
    have hCe_m : Δt * C_e * ‖m - xStar‖ ^ 2 ≤ (1 / 16) * κ₀ * Δt * ε := by
      calc
        Δt * C_e * ‖m - xStar‖ ^ 2 ≤ Δt * C_e * (B_fac * ε) :=
          mul_le_mul_of_nonneg_left hmle (by positivity)
        _ = Δt * (C_e * B_fac) * ε := by ring
        _ = (1 / 16) * κ₀ * Δt * ε := by rw [hCB]; ring
    have hcomb1 :
        Δt * M_c * (α * V + (1 / (2 * α)) * ‖m - xStar‖ ^ 2) +
          (1 / 2) * Δt * ((d : ℝ) * σ ^ 2 + κ₀ / 8) * ‖m - xStar‖ ^ 2 =
        (1 / 16) * κ₀ * Δt * V + Δt * C_e * ‖m - xStar‖ ^ 2 := by
      have ha : Δt * M_c * (α * V) = (1 / 16) * κ₀ * Δt * V := by
        calc Δt * M_c * (α * V) = Δt * (M_c * α) * V := by ring
          _ = (1 / 16) * κ₀ * Δt * V := by rw [hMα]; ring
      have hb : Δt * M_c * ((1 / (2 * α)) * ‖m - xStar‖ ^ 2) +
          (1 / 2) * Δt * ((d : ℝ) * σ ^ 2 + κ₀ / 8) * ‖m - xStar‖ ^ 2 =
          Δt * C_e * ‖m - xStar‖ ^ 2 := by
        rw [← hCe_eq]; ring
      linarith only [ha, hb]
    have hV_simp : (1 - (7 / 8) * Δt * κ₀) * V + (1 / 16) * κ₀ * Δt * V =
        (1 - (13 / 16) * κ₀ * Δt) * V := by ring
    linarith only [heq, hterm_V, hcross, hterm_e, hcomb1, hCe_m, hV_simp]
  have h13_nn : 0 ≤ 1 - (13 / 16) * κ₀ * Δt := by
    have hcomm : κ₀ * Δt = Δt * κ₀ := mul_comm κ₀ Δt
    linarith only [hΔt_κ, hcomm]
  by_cases hVε : ε ≤ V
  · refine le_trans ?_ (le_max_right _ _)
    have hstep : meanFieldEnergy xStar ρ' ≤ (1 - (3 / 4) * κ₀ * Δt) * V := by
      have hεV : (1 / 16) * κ₀ * Δt * ε ≤ (1 / 16) * κ₀ * Δt * V :=
        mul_le_mul_of_nonneg_left hVε (by positivity)
      linarith only [hV'_le, hεV]
    have hexp : 1 - (3 / 4) * κ₀ * Δt ≤ Real.exp (-(3 / 4) * κ₀ * Δt) := by
      linarith only [Real.add_one_le_exp (-(3 / 4) * κ₀ * Δt)]
    exact hstep.trans (mul_le_mul_of_nonneg_right hexp hV_nn)
  · refine le_trans ?_ (le_max_left _ _)
    have hVle : V ≤ ε := le_of_not_ge hVε
    have hmul : (1 - (13 / 16) * κ₀ * Δt) * V ≤ (1 - (13 / 16) * κ₀ * Δt) * ε :=
      mul_le_mul_of_nonneg_left hVle h13_nn
    have hpos_drop : 0 ≤ (3 / 4) * κ₀ * Δt * ε := by positivity
    linarith only [hV'_le, hmul, hpos_drop]


/-! ### Global discrete-time mean-field convergence and uniform fourth-moment bounds -/

private lemma exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hpos : 0 < 1 + 2 * x := by linarith
  have hinv : Real.exp (-(2 * x)) ≤ (1 + 2 * x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos h1
  have h2 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  exact hinv.trans h2

/-- **Global Discrete-Time Mean-Field Convergence & Uniform Moment Control**:
under `IsFKRRegularObjective f xStar`, `IsWellPreparedInitialLaw ρ₀ xStar`, and
`IsWellPreparedIsotropicParams ρ₀ xStar lam σ ε T`, there exist `β₀ > 0`, `Δt₁ > 0`, `B > 0`, and
`M₄ > 0` such that for all `β ≥ β₀`, all `K ≥ 1`, and all `Δt > 0` with `Δt ≤ Δt₁` and
`(K : ℝ) * Δt = T`:
1. `meanFieldEnergy xStar (meanFieldLaw ... k) ≤ max ε (meanFieldEnergy xStar ρ₀)` for `k ≤ K`,
2. `‖meanFieldConsensus ... k - xStar‖ ≤ B` for `k ≤ K`,
3. `∫ x, ‖x - xStar‖ ^ 4 ∂(meanFieldLaw ... k) ≤ M₄` for `k ≤ K`,
4. `meanFieldEnergy xStar (meanFieldLaw ... K) ≤ ε`. -/
theorem exists_meanField_convergence_and_moments
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} {lam σ ε T : ℝ}
    (hf : IsFKRRegularObjective f xStar)
    (hρ₀ : IsWellPreparedInitialLaw ρ₀ xStar)
    (hparams : IsWellPreparedIsotropicParams ρ₀ xStar lam σ ε T) :
    ∃ β₀ > 0, ∃ Δt₁ > 0, ∃ B > 0, ∃ M₄ > 0,
      ∀ ⦃β : ℝ⦄, β₀ ≤ β → ∀ (K : ℕ) [NeZero K] (Δt : ℝ),
        Δt ≤ Δt₁ → (K : ℝ) * Δt = T →
        (∀ k ≤ K,
          meanFieldEnergy xStar (meanFieldLaw f β Δt lam σ ρ₀ k) ≤
            max ε (meanFieldEnergy xStar ρ₀) ∧
          ‖meanFieldConsensus f β Δt lam σ ρ₀ k - xStar‖ ≤ B ∧
          ∫ x, ‖x - xStar‖ ^ 4 ∂(meanFieldLaw f β Δt lam σ ρ₀ k) ≤ M₄) ∧
        meanFieldEnergy xStar (meanFieldLaw f β Δt lam σ ρ₀ K) ≤ ε := by
  let _ := hρ₀.isProbabilityMeasure
  -- Step 1: Extract one-step energy contraction constants
  obtain ⟨B_fac, hBfac, Δt_E, hΔtE, hE_step⟩ :=
    meanFieldEnergy_step_contraction d hparams.lam_pos hparams.σ_pos hparams.drift_gt_diffusion
  set B : ℝ := Real.sqrt (B_fac * ε)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (mul_pos hBfac hparams.ε_pos)
  have hB_sq : B ^ 2 = B_fac * ε := Real.sq_sqrt (mul_pos hBfac hparams.ε_pos).le
  -- Step 2: Choose Laplace radius r and inner ball radius r₁ via invContinuity & continuity of f
  obtain ⟨R₀, hR₀, ν, hν, η_exp, hη_exp, f_inf, hf_inf, hnear, hfar₀⟩ := hf.invContinuity
  set r : ℝ := min (B / 2) R₀
  have hr_pos : 0 < r := lt_min (half_pos hB_pos) hR₀
  set gap : ℝ := min (ν * r ^ (1 / η_exp)) f_inf
  have hgap_pos : 0 < gap := lt_min (mul_pos hν (Real.rpow_pos_of_pos hr_pos _)) hf_inf
  set q_gap : ℝ := gap / 2
  have hqgap_pos : 0 < q_gap := half_pos hgap_pos
  have hcont_at : ContinuousAt f xStar := hf.continuous.continuousAt
  obtain ⟨r₁', hr₁'_pos, hr₁'_ball⟩ := Metric.continuousAt_iff.mp hcont_at q_gap hqgap_pos
  set r₁ : ℝ := min (r₁' / 2) r
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₁'_pos) hr_pos
  have hf_sublevel : ∀ x, ‖x - xStar‖ ≤ r₁ → f x - f xStar ≤ q_gap := by
    intro x hx
    have hlt : dist x xStar < r₁' := by
      rw [dist_eq_norm]
      have : r₁ ≤ r₁' / 2 := min_le_left _ _
      linarith
    have hd := hr₁'_ball hlt
    rw [Real.dist_eq] at hd
    linarith [le_abs_self (f x - f xStar)]
  have hfar : ∀ x, r < ‖x - xStar‖ → q_gap + q_gap ≤ f x - f xStar := by
    intro x hx
    rw [add_halves gap]
    by_cases hxR₀ : ‖x - xStar‖ ≤ R₀
    · calc
        gap ≤ ν * r ^ (1 / η_exp) := min_le_left _ _
        _ ≤ ν * ‖x - xStar‖ ^ (1 / η_exp) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hr_pos.le hx.le (by positivity)) hν.le
        _ ≤ f x - f xStar := hnear x hxR₀
    · exact (min_le_right _ _).trans (hfar₀ x (lt_of_not_ge hxR₀))
  -- Step 3: Quartic bump mass lower bound parameters (independent of β, Δt)
  obtain ⟨q, hq_pos, C_rem, hCrem_nn, hbump_step⟩ :=
    integral_quarticBump_step_ge d hr₁_pos hB_pos.le hparams.lam_pos hparams.σ_pos
  set I₀ : ℝ := ∫ x, quarticBump xStar r₁ x ∂ρ₀
  have hI₀_pos : 0 < I₀ := integral_quarticBump_pos_of_mem_support hr₁_pos hρ₀.mem_support
  set m_low : ℝ := (1 / 2) * Real.exp (-(2 * q * T)) * I₀
  have hmlow_pos : 0 < m_low := by positivity
  -- Step 4: Fourth-moment growth parameters (independent of β, Δt)
  obtain ⟨A₁, hA₁, A₂, hA₂, h4_step⟩ :=
    integral_norm_step_pow_four_le d hparams.lam_pos hparams.σ_pos
  have h4_ρ₀ : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρ₀ :=
    integrable_norm_sub_pow_four_of_pow_four hρ₀.integrable_norm_pow_four xStar
  set J₀ : ℝ := ∫ x, ‖x - xStar‖ ^ 4 ∂ρ₀
  have hJ₀_nn : 0 ≤ J₀ := integral_nonneg fun _ ↦ by positivity
  have hT_pos : 0 < T := hparams.T_pos
  set M₄ : ℝ := Real.exp (A₁ * T) * (J₀ + A₂ * B ^ 4 * T) + 1
  have hM₄_pos : 0 < M₄ := by dsimp [M₄]; positivity
  -- Step 5: Choose β₀ > 0 so quantitative Laplace gives ‖m_k - xStar‖ ≤ B whenever mass ≥ m_low
  set V_max : ℝ := max ε (meanFieldEnergy xStar ρ₀)
  have hVmax_nn : 0 ≤ V_max := le_trans hparams.ε_pos.le (le_max_left _ _)
  set C_lap : ℝ := (1 + 2 * V_max) / m_low
  have hClap_pos : 0 < C_lap := by positivity
  have htend_lap : Tendsto (fun β : ℝ ↦ Real.exp (-(β * q_gap)) * C_lap) atTop (𝓝 0) := by
    have hmul := tendsto_id.atTop_mul_const hqgap_pos
    simpa only [Function.comp_def, id_eq, zero_mul] using
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hmul)).mul_const C_lap
  obtain ⟨β₀', hβ₀'⟩ := (Metric.tendsto_atTop.mp htend_lap) (B / 2) (half_pos hB_pos)
  set β₀ : ℝ := max β₀' 1
  have hβ₀_pos : 0 < β₀ := zero_lt_one.trans_le (le_max_right _ _)
  -- Step 6: Choose Δt₁ > 0 small enough for energy contraction, bump lower bound, and 4th moments
  have hC1_pos : 0 < C_rem + 1 := by linarith only [hCrem_nn]
  set Δt_bump : ℝ := m_low / ((C_rem + 1) * T)
  have hΔtbump_pos : 0 < Δt_bump := div_pos hmlow_pos (mul_pos hC1_pos hT_pos)
  set Δt₁ : ℝ := min (min Δt_E 1) (min (1 / (2 * q)) Δt_bump)
  have hΔt₁_pos : 0 < Δt₁ :=
    lt_min (lt_min hΔtE zero_lt_one) (lt_min (by positivity) hΔtbump_pos)
  refine ⟨β₀, hβ₀_pos, Δt₁, hΔt₁_pos, B, hB_pos, M₄, hM₄_pos, fun β hβ K _ Δt hΔtle hKT ↦ ?_⟩
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hΔt_pos : 0 < Δt := by
    by_contra h
    have hle : Δt ≤ 0 := le_of_not_gt h
    have hnonpos : (K : ℝ) * Δt ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK_pos.le hle
    linarith only [hKT, hT_pos, hnonpos]
  have hΔt_E_le : Δt ≤ Δt_E := hΔtle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔt_1_le : Δt ≤ 1 := hΔtle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hqΔt_le : q * Δt ≤ 1 / 2 := by
    have h1 : Δt ≤ 1 / (2 * q) := hΔtle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
    have hsimp : q * (1 / (2 * q)) = 1 / 2 := by field_simp
    linarith only [h2, hsimp]
  have hrem_bd : C_rem * T * Δt ≤ m_low := by
    have h1 : Δt ≤ Δt_bump := hΔtle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : (C_rem + 1) * T * Δt ≤ m_low := by
      have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos hC1_pos hT_pos).le
      dsimp [Δt_bump] at hmul
      rwa [mul_div_cancel₀ _ (mul_pos hC1_pos hT_pos).ne'] at hmul
    have hTΔt : 0 ≤ T * Δt := mul_nonneg hT_pos.le hΔt_pos.le
    linarith only [h2, hTΔt]
  have hβ_pos : 0 < β := hβ₀_pos.trans_le hβ
  have hlap_small : Real.exp (-(β * q_gap)) * C_lap ≤ B / 2 := by
    have hdist := hβ₀' β ((le_max_left _ _).trans hβ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist.le
  set κ₀ : ℝ := 2 * lam - (d : ℝ) * σ ^ 2
  have hκ₀ : 0 < κ₀ := sub_pos.mpr hparams.drift_gt_diffusion
  -- Helper extracting V_k ≤ V_max and ‖m_k - xStar‖ ≤ B from the induction invariants at step k
  have hstep_laplace :
      ∀ (k : ℕ), k ≤ K →
        meanFieldEnergy xStar (meanFieldLaw f β Δt lam σ ρ₀ k) ≤
          max ε (Real.exp (-(3 / 4) * κ₀ * ((k : ℝ) * Δt)) * meanFieldEnergy xStar ρ₀) →
        Real.exp (-(2 * q * ((k : ℝ) * Δt))) * I₀ - (k : ℝ) * C_rem * Δt ^ 2 ≤
          ∫ x, quarticBump xStar r₁ x ∂(meanFieldLaw f β Δt lam σ ρ₀ k) →
        meanFieldEnergy xStar (meanFieldLaw f β Δt lam σ ρ₀ k) ≤ V_max ∧
          ‖meanFieldConsensus f β Δt lam σ ρ₀ k - xStar‖ ≤ B := by
    intro k hk hVk hIk
    set ρk := meanFieldLaw f β Δt lam σ ρ₀ k
    have h4k : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρk :=
      integrable_norm_sub_pow_four_meanFieldLaw h4_ρ₀ β Δt lam σ k
    have h2k : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) ρk :=
      integrable_norm_sub_sq_of_pow_four h4k
    have h1k : Integrable (fun x ↦ ‖x‖) ρk :=
      integrable_norm_of_sub_pow_four h4k
    have hkΔt_le : (k : ℝ) * Δt ≤ T := by
      rw [← hKT]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔt_pos.le
    have hVk_max : meanFieldEnergy xStar ρk ≤ V_max := by
      have harg_nn : 0 ≤ (3 / 4 : ℝ) * κ₀ * ((k : ℝ) * Δt) := by positivity
      have hexp_le1 : Real.exp (-(3 / 4) * κ₀ * ((k : ℝ) * Δt)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [harg_nn])
      have hmul : Real.exp (-(3 / 4) * κ₀ * ((k : ℝ) * Δt)) * meanFieldEnergy xStar ρ₀ ≤
          meanFieldEnergy xStar ρ₀ :=
        (mul_le_mul_of_nonneg_right hexp_le1 (meanFieldEnergy_nonneg xStar ρ₀)).trans_eq
          (one_mul _)
      exact hVk.trans (max_le (le_max_left _ _) (hmul.trans (le_max_right _ _)))
    have hIk_ge : m_low ≤ ∫ x, quarticBump xStar r₁ x ∂ρk := by
      have h2q_le : 2 * q * ((k : ℝ) * Δt) ≤ 2 * q * T :=
        mul_le_mul_of_nonneg_left hkΔt_le (by linarith only [hq_pos])
      have hexp_ge : Real.exp (-(2 * q * T)) ≤ Real.exp (-(2 * q * ((k : ℝ) * Δt))) :=
        Real.exp_le_exp.mpr (by linarith only [h2q_le])
      have hI_ge : Real.exp (-(2 * q * T)) * I₀ ≤ Real.exp (-(2 * q * ((k : ℝ) * Δt))) * I₀ :=
        mul_le_mul_of_nonneg_right hexp_ge hI₀_pos.le
      have hrem_k : (k : ℝ) * C_rem * Δt ^ 2 ≤ m_low := by
        calc
          (k : ℝ) * C_rem * Δt ^ 2 = C_rem * ((k : ℝ) * Δt) * Δt := by ring
          _ ≤ C_rem * T * Δt :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hkΔt_le hCrem_nn) hΔt_pos.le
          _ ≤ m_low := hrem_bd
      have hmlow_eq : 2 * m_low = Real.exp (-(2 * q * T)) * I₀ := by dsimp [m_low]; ring
      linarith only [hIk, hI_ge, hrem_k, hmlow_eq]
    have hmass_ge : m_low ≤ ρk.real {x | f x - f xStar ≤ q_gap} := by
      let S : Set (EuclideanSpace ℝ (Fin d)) := {x | f x - f xStar ≤ q_gap}
      have hS_meas : MeasurableSet S :=
        measurableSet_le (hf.continuous.measurable.sub measurable_const) measurable_const
      have hqb_int : Integrable (quarticBump xStar r₁) ρk := by
        refine (integrable_const (1 : ℝ)).mono'
          (continuous_quarticBump xStar r₁).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (quarticBump_nonneg xStar r₁ x)]
        exact quarticBump_le_one xStar r₁ x
      have hpt : ∀ x, quarticBump xStar r₁ x ≤ S.indicator (fun _ ↦ (1 : ℝ)) x := by
        intro x
        by_cases hx : ‖x - xStar‖ ≤ r₁
        · rw [Set.indicator_of_mem (hf_sublevel x hx)]
          exact quarticBump_le_one xStar r₁ x
        · rw [quarticBump_eq_zero_of_le xStar hr₁_pos (le_of_not_ge hx)]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      have hle := integral_mono hqb_int ((integrable_const (1 : ℝ)).indicator hS_meas) hpt
      rw [integral_indicator_const (1 : ℝ) hS_meas, smul_eq_mul, mul_one] at hle
      exact hIk_ge.trans hle
    have h1_sub : ∫ x, ‖x - xStar‖ ∂ρk ≤ 1 + 2 * V_max := by
      have hpt (x : EuclideanSpace ℝ (Fin d)) : ‖x - xStar‖ ≤ 1 + ‖x - xStar‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖x - xStar‖ - 1)]
      have h1_int : Integrable (fun x ↦ ‖x - xStar‖) ρk := by
        refine ((integrable_const (1 : ℝ)).add h2k).mono'
          (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt x
      have hle := integral_mono h1_int ((integrable_const (1 : ℝ)).add h2k) hpt
      dsimp only [Pi.add_apply] at hle
      rw [integral_add (integrable_const _) h2k, integral_const, probReal_univ, one_smul] at hle
      rw [meanFieldEnergy_def] at hVk_max
      linarith only [hle, hVk_max]
    have hmk_bd : ‖meanFieldConsensus f β Δt lam σ ρ₀ k - xStar‖ ≤ B := by
      have hlap := norm_meanFieldSoftmin_sub_le hf.continuous.measurable h1k hβ_pos hr_pos.le
        hqgap_pos.le hqgap_pos hf.le (hmlow_pos.trans_le hmass_ge) hfar
      have hdiv :
          Real.exp (-(β * q_gap)) / ρk.real {x | f x - f xStar ≤ q_gap} *
              ∫ x, ‖x - xStar‖ ∂ρk ≤
            Real.exp (-(β * q_gap)) * C_lap := by
        have h1 : Real.exp (-(β * q_gap)) / ρk.real {x | f x - f xStar ≤ q_gap} ≤
            Real.exp (-(β * q_gap)) / m_low :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) hmlow_pos hmass_ge
        have h2 : Real.exp (-(β * q_gap)) / m_low * ∫ x, ‖x - xStar‖ ∂ρk ≤
            Real.exp (-(β * q_gap)) / m_low * (1 + 2 * V_max) :=
          mul_le_mul_of_nonneg_left h1_sub (by positivity)
        have h3 : Real.exp (-(β * q_gap)) / ρk.real {x | f x - f xStar ≤ q_gap} *
            ∫ x, ‖x - xStar‖ ∂ρk ≤
            Real.exp (-(β * q_gap)) / m_low * ∫ x, ‖x - xStar‖ ∂ρk :=
          mul_le_mul_of_nonneg_right h1 (integral_nonneg fun _ ↦ norm_nonneg _)
        have h4 : Real.exp (-(β * q_gap)) / m_low * (1 + 2 * V_max) =
            Real.exp (-(β * q_gap)) * C_lap := by dsimp [C_lap]; ring
        linarith only [h2, h3, h4]
      have hr_le : r ≤ B / 2 := min_le_left _ _
      dsimp [meanFieldConsensus]
      linarith only [hlap, hdiv, hlap_small, hr_le]
    exact ⟨hVk_max, hmk_bd⟩
  -- Step 7: Simultaneous induction over k ≤ K
  have hind : ∀ k ≤ K,
      meanFieldEnergy xStar (meanFieldLaw f β Δt lam σ ρ₀ k) ≤
        max ε (Real.exp (-(3 / 4) * κ₀ * ((k : ℝ) * Δt)) * meanFieldEnergy xStar ρ₀) ∧
      Real.exp (-(2 * q * ((k : ℝ) * Δt))) * I₀ - (k : ℝ) * C_rem * Δt ^ 2 ≤
        ∫ x, quarticBump xStar r₁ x ∂(meanFieldLaw f β Δt lam σ ρ₀ k) ∧
      ∫ x, ‖x - xStar‖ ^ 4 ∂(meanFieldLaw f β Δt lam σ ρ₀ k) ≤
        Real.exp (A₁ * ((k : ℝ) * Δt)) * (J₀ + A₂ * B ^ 4 * ((k : ℝ) * Δt)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [meanFieldLaw_zero, Nat.cast_zero, zero_mul, mul_zero, neg_zero, Real.exp_zero,
        one_mul, sub_zero, add_zero]
      exact ⟨le_max_right _ _, le_rfl, le_rfl⟩
    | succ k ih =>
      obtain ⟨hVk, hIk, hJk⟩ := ih (Nat.le_of_succ_le hk)
      set ρk := meanFieldLaw f β Δt lam σ ρ₀ k
      set mk := meanFieldConsensus f β Δt lam σ ρ₀ k
      have h4k : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρk :=
        integrable_norm_sub_pow_four_meanFieldLaw h4_ρ₀ β Δt lam σ k
      have h2k : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) ρk :=
        integrable_norm_sub_sq_of_pow_four h4k
      have hmk_bd : ‖mk - xStar‖ ≤ B :=
        (hstep_laplace k (Nat.le_of_succ_le hk) hVk hIk).2
      have hmk_sq : ‖mk - xStar‖ ^ 2 ≤ B_fac * ε := by
        rw [← hB_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hmk_bd 2
      -- Advance all 3 inductive assertions from k to k + 1
      refine ⟨?_, ?_, ?_⟩
      · -- 1. Energy contraction
        have hstep := hE_step h2k hparams.ε_pos hΔt_pos hΔt_E_le hmk_sq
        rw [meanFieldLaw_succ]
        refine hstep.trans (max_le (le_max_left _ _) ?_)
        have h1 : Real.exp (-(3 / 4) * κ₀ * Δt) * meanFieldEnergy xStar ρk ≤
            Real.exp (-(3 / 4) * κ₀ * Δt) *
              max ε (Real.exp (-(3 / 4) * κ₀ * ((k : ℝ) * Δt)) * meanFieldEnergy xStar ρ₀) :=
          mul_le_mul_of_nonneg_left hVk (Real.exp_nonneg _)
        have harg_nn : 0 ≤ (3 / 4 : ℝ) * κ₀ * Δt := by positivity
        have hexp_le1 : Real.exp (-(3 / 4) * κ₀ * Δt) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [harg_nn])
        have hmax_mul :
            Real.exp (-(3 / 4) * κ₀ * Δt) *
              max ε (Real.exp (-(3 / 4) * κ₀ * ((k : ℝ) * Δt)) * meanFieldEnergy xStar ρ₀) ≤
            max ε (Real.exp (-(3 / 4) * κ₀ * (((k + 1 : ℕ) : ℝ) * Δt)) *
              meanFieldEnergy xStar ρ₀) := by
          rw [mul_max_of_nonneg _ _ (Real.exp_nonneg _)]
          refine max_le ?_ ?_
          · have hε_le := mul_le_mul_of_nonneg_right hexp_le1 hparams.ε_pos.le
            rw [one_mul] at hε_le
            exact hε_le.trans (le_max_left _ _)
          · refine le_trans ?_ (le_max_right _ _)
            rw [← mul_assoc, ← Real.exp_add]
            apply le_of_eq
            congr 2
            push_cast
            ring
        exact h1.trans hmax_mul
      · -- 2. Quartic bump mass lower bound
        have hstep := hbump_step (ρ := ρk) hmk_bd hΔt_pos hΔt_1_le
        rw [meanFieldLaw_succ]
        have h1mq_nn : 0 ≤ 1 - q * Δt := by linarith only [hqΔt_le]
        have hqΔt_nn : 0 ≤ q * Δt := mul_nonneg hq_pos.le hΔt_pos.le
        have h1mq_le1 : 1 - q * Δt ≤ 1 := by linarith only [hqΔt_nn]
        have hexp_step : Real.exp (-(2 * q * Δt)) ≤ 1 - q * Δt := by
          simpa only [mul_assoc] using exp_neg_two_le_one_sub hqΔt_nn hqΔt_le
        have h1 : (1 - q * Δt) *
            (Real.exp (-(2 * q * ((k : ℝ) * Δt))) * I₀ - (k : ℝ) * C_rem * Δt ^ 2) ≤
            (1 - q * Δt) * (∫ x, quarticBump xStar r₁ x ∂ρk) :=
          mul_le_mul_of_nonneg_left hIk h1mq_nn
        have h2 : Real.exp (-(2 * q * (((k + 1 : ℕ) : ℝ) * Δt))) * I₀ ≤
            (1 - q * Δt) * (Real.exp (-(2 * q * ((k : ℝ) * Δt))) * I₀) := by
          have hmul := mul_le_mul_of_nonneg_right hexp_step
            (by positivity : 0 ≤ Real.exp (-(2 * q * ((k : ℝ) * Δt))) * I₀)
          rw [← mul_assoc, ← Real.exp_add] at hmul
          have harg : -(2 * q * Δt) + -(2 * q * ((k : ℝ) * Δt)) =
              -(2 * q * (((k + 1 : ℕ) : ℝ) * Δt)) := by push_cast; ring
          rwa [harg] at hmul
        have h3 : (1 - q * Δt) * ((k : ℝ) * C_rem * Δt ^ 2) ≤ (k : ℝ) * C_rem * Δt ^ 2 := by
          have hnn : 0 ≤ (k : ℝ) * C_rem * Δt ^ 2 :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hCrem_nn) (sq_nonneg Δt)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1mq_le1 hnn
        have h4 : (((k + 1 : ℕ) : ℝ) * C_rem * Δt ^ 2) =
            (k : ℝ) * C_rem * Δt ^ 2 + C_rem * Δt ^ 2 := by push_cast; ring
        have h5 : (1 - q * Δt) *
            (Real.exp (-(2 * q * ((k : ℝ) * Δt))) * I₀ - (k : ℝ) * C_rem * Δt ^ 2) =
            (1 - q * Δt) * (Real.exp (-(2 * q * ((k : ℝ) * Δt))) * I₀) -
            (1 - q * Δt) * ((k : ℝ) * C_rem * Δt ^ 2) := by ring
        linarith only [hstep, h1, h2, h3, h4, h5]
      · -- 3. Fourth-moment Gronwall bound
        rw [meanFieldLaw_succ]
        have hm_meas : Measurable (meanFieldStepMap Δt lam σ mk) :=
          (continuous_meanFieldStepMap Δt lam σ mk).measurable
        have hprod4 := integrable_meanFieldStepMap_pow_four (m := mk) h4k Δt lam σ
        have hcont4 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - xStar‖ ^ 4)
            ((ρk.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
              (meanFieldStepMap Δt lam σ mk)) :=
          ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 4).aestronglyMeasurable
        have hmap4 :
            ∫ x, ‖x - xStar‖ ^ 4
                ∂((ρk.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
                  (meanFieldStepMap Δt lam σ mk)) =
              ∫ p, ‖meanFieldStepMap Δt lam σ mk p - xStar‖ ^ 4
                ∂(ρk.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
          integral_map hm_meas.aemeasurable hcont4
        change ∫ x, ‖x - xStar‖ ^ 4
            ∂((ρk.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
              (meanFieldStepMap Δt lam σ mk)) ≤ _
        rw [hmap4, integral_prod _ hprod4]
        have hpt4 (x : EuclideanSpace ℝ (Fin d)) :
            ∫ η, ‖meanFieldStepMap Δt lam σ mk (x, η) - xStar‖ ^ 4
                ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
              (1 + A₁ * Δt) * ‖x - xStar‖ ^ 4 + A₂ * Δt * B ^ 4 := by
          have hstep4 := h4_step hΔt_pos hΔt_1_le x mk xStar
          have hmk4 : ‖mk - xStar‖ ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hmk_bd 4
          have hmul := mul_le_mul_of_nonneg_left hmk4 (mul_nonneg hA₂.le hΔt_pos.le)
          linarith only [hstep4, hmul]
        have hmono4 := integral_mono hprod4.integral_prod_left
          ((h4k.const_mul _).add (integrable_const _)) hpt4
        dsimp only [Pi.add_apply] at hmono4
        rw [integral_add (h4k.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul] at hmono4
        have h1A_exp : 1 + A₁ * Δt ≤ Real.exp (A₁ * Δt) := by
          linarith only [Real.add_one_le_exp (A₁ * Δt)]
        have hexp_ge1 : 1 ≤ Real.exp (A₁ * (((k + 1 : ℕ) : ℝ) * Δt)) :=
          Real.one_le_exp (by positivity)
        have hstep_g :
            (1 + A₁ * Δt) * (Real.exp (A₁ * ((k : ℝ) * Δt)) * (J₀ + A₂ * B ^ 4 * ((k : ℝ) * Δt))) +
              A₂ * Δt * B ^ 4 ≤
            Real.exp (A₁ * (((k + 1 : ℕ) : ℝ) * Δt)) *
              (J₀ + A₂ * B ^ 4 * (((k + 1 : ℕ) : ℝ) * Δt)) := by
          have h1 : (1 + A₁ * Δt) *
              (Real.exp (A₁ * ((k : ℝ) * Δt)) * (J₀ + A₂ * B ^ 4 * ((k : ℝ) * Δt))) ≤
              Real.exp (A₁ * Δt) *
              (Real.exp (A₁ * ((k : ℝ) * Δt)) * (J₀ + A₂ * B ^ 4 * ((k : ℝ) * Δt))) :=
            mul_le_mul_of_nonneg_right h1A_exp (by positivity)
          have harg : A₁ * Δt + A₁ * ((k : ℝ) * Δt) = A₁ * (((k + 1 : ℕ) : ℝ) * Δt) := by
            push_cast; ring
          have h1' : Real.exp (A₁ * Δt) *
              (Real.exp (A₁ * ((k : ℝ) * Δt)) * (J₀ + A₂ * B ^ 4 * ((k : ℝ) * Δt))) =
              Real.exp (A₁ * (((k + 1 : ℕ) : ℝ) * Δt)) * (J₀ + A₂ * B ^ 4 * ((k : ℝ) * Δt)) := by
            rw [← mul_assoc, ← Real.exp_add, harg]
          have h2 : A₂ * Δt * B ^ 4 ≤
              Real.exp (A₁ * (((k + 1 : ℕ) : ℝ) * Δt)) * (A₂ * B ^ 4 * Δt) := by
            have hmul := mul_le_mul_of_nonneg_right hexp_ge1 (by positivity : 0 ≤ A₂ * B ^ 4 * Δt)
            have heq : 1 * (A₂ * B ^ 4 * Δt) = A₂ * Δt * B ^ 4 := by ring
            linarith only [hmul, heq]
          have h3 : J₀ + A₂ * B ^ 4 * (((k + 1 : ℕ) : ℝ) * Δt) =
              (J₀ + A₂ * B ^ 4 * ((k : ℝ) * Δt)) + A₂ * B ^ 4 * Δt := by push_cast; ring
          rw [h3, mul_add]
          linarith only [h1, h1', h2]
        have hJk_mul := mul_le_mul_of_nonneg_left hJk (by positivity : 0 ≤ 1 + A₁ * Δt)
        linarith only [hmono4, hJk_mul, hstep_g]
  -- Step 8: Extract final assertions from `hind`
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · obtain ⟨hVk, hIk, hJk⟩ := hind k hk
    obtain ⟨hVk_max, hmk_bd⟩ := hstep_laplace k hk hVk hIk
    have hkΔt_le : (k : ℝ) * Δt ≤ T := by
      rw [← hKT]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔt_pos.le
    have hJk_M₄ : ∫ x, ‖x - xStar‖ ^ 4 ∂(meanFieldLaw f β Δt lam σ ρ₀ k) ≤ M₄ := by
      have h1 : Real.exp (A₁ * ((k : ℝ) * Δt)) ≤ Real.exp (A₁ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkΔt_le hA₁.le)
      have h2 : J₀ + A₂ * B ^ 4 * ((k : ℝ) * Δt) ≤ J₀ + A₂ * B ^ 4 * T := by
        have hmul := mul_le_mul_of_nonneg_left hkΔt_le (by positivity : 0 ≤ A₂ * B ^ 4)
        linarith only [hmul]
      have h3 := mul_le_mul h1 h2 (by positivity) (Real.exp_nonneg _)
      have hM₄_eq : M₄ = Real.exp (A₁ * T) * (J₀ + A₂ * B ^ 4 * T) + 1 := rfl
      linarith only [hJk, h3, hM₄_eq]
    exact ⟨hVk_max, hmk_bd, hJk_M₄⟩
  · -- Terminal energy bound at k = K
    obtain ⟨hVK, _, _⟩ := hind K le_rfl
    rw [hKT] at hVK
    refine hVK.trans (max_le le_rfl ?_)
    have hκT : 0 ≤ κ₀ * T := mul_nonneg hκ₀.le hT_pos.le
    have hexp_mono : Real.exp (-(3 / 4) * κ₀ * T) ≤ Real.exp (-(1 / 2) * κ₀ * T) :=
      Real.exp_le_exp.mpr (by linarith only [hκT])
    calc
      Real.exp (-(3 / 4) * κ₀ * T) * meanFieldEnergy xStar ρ₀
        ≤ Real.exp (-(1 / 2) * κ₀ * T) * meanFieldEnergy xStar ρ₀ :=
          mul_le_mul_of_nonneg_right hexp_mono (meanFieldEnergy_nonneg xStar ρ₀)
      _ = (1 / 2) * (∫ x, ‖x - xStar‖ ^ 2 ∂ρ₀) *
            Real.exp (-(1 / 2) * (2 * lam - (d : ℝ) * σ ^ 2) * T) := by
          rw [meanFieldEnergy_def]; dsimp [κ₀]; ring
      _ ≤ ε := hparams.energy_decay_le

end PaperLib.ConsensusBased
