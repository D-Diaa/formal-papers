module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.Taylor

/-!
# Two-Stage Fourth-Order Multiderivative Time Integration
Two-stage two-derivative Runge–Kutta methods following Seal, Güçlü, and Christlieb (2014) and
Li and Du (2016) for autonomous systems $y'(t) = L(y(t))$ with $G(y) = DL(y)[L(y)]$:
1. Explicit parametric step `twoDerivStage` / `twoDerivStep`, canonical Li–Du step `liDuStage` /
   `liDuStep`, linear-invariant preservation, and algebraic uniqueness `isTwoDerivOrderFour_iff`.
2. Linear-autonomous degree-4 expansion `liDuStep_linear_eq_taylor4`, complex stability
   polynomial `liDuStabilityPoly`, and sharp imaginary-axis CFL bound `|y| ≤ 2 * Real.sqrt 2`.
3. Nonlinear Banach-space Fréchet chain rule (`iteratedDeriv 2/3/4`), $O(\|\delta\|^3)$ quadratic
   Taylor remainder, $O(h^5)$ local truncation error `norm_liDuStep_sub_exact_le`,
   `hasLipschitzIncrement_liDuStep`, $O(h^4)$ global convergence for `TauCeti.flowOfLipschitz`, and
   low-precision operator perturbation bounds `norm_liDuStep_perturbed_sub_le`.
4. Two-interval time-integral flux reconstruction `reconstructFluxVal` / `reconstructFluxDeriv`,
   $2 \times 2$ equivalence, affine reproduction, and $O(h^2)$ / $O(h)$ error bounds.

## Main declarations
- `NumericalAnalysis.twoDerivStage`, `NumericalAnalysis.twoDerivStep`,
  `NumericalAnalysis.liDuStage`, `NumericalAnalysis.liDuStep`,
  `NumericalAnalysis.IsTwoDerivOrderFour`, `NumericalAnalysis.isTwoDerivOrderFour_iff`.
- `NumericalAnalysis.liDuStep_linear_eq_taylor4`, `NumericalAnalysis.liDuStabilityPoly`,
  `NumericalAnalysis.normSq_liDuStabilityPoly_imag`,
  `NumericalAnalysis.norm_liDuStabilityPoly_imag_le_one_iff`.
- `NumericalAnalysis.contDiff_autonomous_ode_solution`,
  `NumericalAnalysis.iteratedDeriv_autonomous_ode_two`,
  `NumericalAnalysis.iteratedDeriv_autonomous_ode_three`,
  `NumericalAnalysis.iteratedDeriv_autonomous_ode_four`,
  `NumericalAnalysis.norm_contDiff3_quadratic_taylor_sub_le`,
  `NumericalAnalysis.norm_liDuStep_sub_exact_le`,
  `NumericalAnalysis.hasLipschitzIncrement_liDuStep`,
  `NumericalAnalysis.norm_liDuStep_iterate_sub_flowOfLipschitz_le`,
  `NumericalAnalysis.norm_liDuStep_perturbed_sub_le`.
- `NumericalAnalysis.reconstructFluxVal`, `NumericalAnalysis.reconstructFluxDeriv`,
  `NumericalAnalysis.flux_system_iff_reconstructFlux`,
  `NumericalAnalysis.reconstructFlux_affine_eq`, `NumericalAnalysis.norm_reconstructFluxVal_sub_le`,
  `NumericalAnalysis.norm_reconstructFluxDeriv_sub_le`.
-/

@[expose] public section

open MeasureTheory

namespace NumericalAnalysis

/-! ### 1. Two-Stage Two-Derivative Schemes and Li–Du Fourth-Order Uniqueness -/

section TwoDerivAlgebraic
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
/-- Parametric explicit internal stage
`Y₂ = y₀ + (c₂ * h) • L y₀ + (ahat₂₁ * h ^ 2) • G y₀` of a two-stage two-derivative scheme. -/
def twoDerivStage (c₂ ahat₂₁ : ℝ) (L G : E → E) (h : ℝ) (y₀ : E) : E :=
  y₀ + (c₂ * h) • L y₀ + (ahat₂₁ * h ^ 2) • G y₀

lemma twoDerivStage_def (c₂ ahat₂₁ : ℝ) (L G : E → E) (h : ℝ) (y₀ : E) :
    twoDerivStage c₂ ahat₂₁ L G h y₀ = y₀ + (c₂ * h) • L y₀ + (ahat₂₁ * h ^ 2) • G y₀ := rfl

@[simp, grind =] lemma twoDerivStage_apply (c₂ ahat₂₁ : ℝ) (L G : E → E) (h : ℝ) (y₀ : E) :
    twoDerivStage c₂ ahat₂₁ L G h y₀ = y₀ + (c₂ * h) • L y₀ + (ahat₂₁ * h ^ 2) • G y₀ := rfl

/-- Parametric explicit two-stage two-derivative one-step update
`y₀ + (b₁ * h) • L y₀ + h ^ 2 • (bhat₁ • G y₀ + bhat₂ • G (twoDerivStage c₂ ahat₂₁ L G h y₀))`. -/
def twoDerivStep (c₂ ahat₂₁ b₁ bhat₁ bhat₂ : ℝ) (L G : E → E) (h : ℝ) (y₀ : E) : E :=
  y₀ + (b₁ * h) • L y₀ + h ^ 2 • (bhat₁ • G y₀ + bhat₂ • G (twoDerivStage c₂ ahat₂₁ L G h y₀))

lemma twoDerivStep_def (c₂ ahat₂₁ b₁ bhat₁ bhat₂ : ℝ) (L G : E → E) (h : ℝ) (y₀ : E) :
    twoDerivStep c₂ ahat₂₁ b₁ bhat₁ bhat₂ L G h y₀ = y₀ + (b₁ * h) • L y₀ +
      h ^ 2 • (bhat₁ • G y₀ + bhat₂ • G (twoDerivStage c₂ ahat₂₁ L G h y₀)) := rfl

@[simp, grind =] lemma twoDerivStep_apply (c₂ ahat₂₁ b₁ bhat₁ bhat₂ : ℝ) (L G : E → E)
    (h : ℝ) (y₀ : E) : twoDerivStep c₂ ahat₂₁ b₁ bhat₁ bhat₂ L G h y₀ = y₀ + (b₁ * h) • L y₀ +
      h ^ 2 • (bhat₁ • G y₀ + bhat₂ • G (twoDerivStage c₂ ahat₂₁ L G h y₀)) := rfl

/-- Canonical Li–Du (2016) / Seal–Güçlü–Christlieb (2014) internal stage at `(1/2, 1/8)`. -/
noncomputable def liDuStage (L G : E → E) (h : ℝ) (y₀ : E) : E :=
  twoDerivStage (1 / 2) (1 / 8) L G h y₀

lemma liDuStage_def (L G : E → E) (h : ℝ) (y₀ : E) :
    liDuStage L G h y₀ = twoDerivStage (1 / 2) (1 / 8) L G h y₀ := rfl

@[simp, grind =] lemma liDuStage_apply (L G : E → E) (h : ℝ) (y₀ : E) :
    liDuStage L G h y₀ = y₀ + (h / 2) • L y₀ + (h ^ 2 / 8) • G y₀ := by
  simp [liDuStage, twoDerivStage, div_eq_inv_mul]

/-- Zero-step identity for `liDuStage`. -/
@[grind =] lemma liDuStage_zero_step (L G : E → E) (y₀ : E) : liDuStage L G 0 y₀ = y₀ := by simp

/-- Canonical Li–Du (2016) / Seal–Güçlü–Christlieb (2014) fourth-order two-stage two-derivative
step map with `(c₂, ahat₂₁, b₁, bhat₁, bhat₂) = (1/2, 1/8, 1, 1/6, 1/3)`. -/
noncomputable def liDuStep (L G : E → E) (h : ℝ) (y₀ : E) : E :=
  twoDerivStep (1 / 2) (1 / 8) 1 (1 / 6) (1 / 3) L G h y₀

lemma liDuStep_def (L G : E → E) (h : ℝ) (y₀ : E) :
    liDuStep L G h y₀ = twoDerivStep (1 / 2) (1 / 8) 1 (1 / 6) (1 / 3) L G h y₀ := rfl

@[simp, grind =] lemma liDuStep_apply (L G : E → E) (h : ℝ) (y₀ : E) :
    liDuStep L G h y₀ =
      y₀ + h • L y₀ + h ^ 2 • ((1 / 6 : ℝ) • G y₀ + (1 / 3 : ℝ) • G (liDuStage L G h y₀)) := by
  simp [liDuStep, twoDerivStep, liDuStage]

/-- Zero-step identity for `liDuStep`. -/
@[grind =] lemma liDuStep_zero_step (L G : E → E) (y₀ : E) : liDuStep L G 0 y₀ = y₀ := by simp

/-- Any `ℝ`-linear map `φ : E →ₗ[ℝ] F` annihilating `L` and `G` is preserved by `liDuStage`. -/
theorem liDuStage_map_linear_eq (φ : E →ₗ[ℝ] F) {L G : E → E}
    (hL : ∀ u : E, φ (L u) = 0) (hG : ∀ u : E, φ (G u) = 0) (h : ℝ) (y₀ : E) :
    φ (liDuStage L G h y₀) = φ y₀ := by simp [liDuStage_apply, map_add, map_smul, hL, hG]

/-- Any `ℝ`-linear map `φ : E →ₗ[ℝ] F` annihilating `L` and `G` is preserved by `liDuStep`. -/
theorem liDuStep_map_linear_eq (φ : E →ₗ[ℝ] F) {L G : E → E}
    (hL : ∀ u : E, φ (L u) = 0) (hG : ∀ u : E, φ (G u) = 0) (h : ℝ) (y₀ : E) :
    φ (liDuStep L G h y₀) = φ y₀ := by simp [liDuStep_apply, map_add, map_smul, hL, hG]
end TwoDerivAlgebraic
section TwoDerivOrderFour
/-- The five fourth-order elementary-differential conditions for a two-stage two-derivative scheme
with parameters `(c₂, ahat₂₁, b₁, bhat₁, bhat₂)`. -/
def IsTwoDerivOrderFour (c₂ ahat₂₁ b₁ bhat₁ bhat₂ : ℝ) : Prop :=
  b₁ = 1 ∧ bhat₁ + bhat₂ = 1 / 2 ∧ bhat₂ * c₂ = 1 / 6 ∧ bhat₂ * ahat₂₁ = 1 / 24 ∧
    (1 / 2) * bhat₂ * c₂ ^ 2 = 1 / 24

lemma isTwoDerivOrderFour_def (c₂ ahat₂₁ b₁ bhat₁ bhat₂ : ℝ) :
    IsTwoDerivOrderFour c₂ ahat₂₁ b₁ bhat₁ bhat₂ =
      (b₁ = 1 ∧ bhat₁ + bhat₂ = 1 / 2 ∧ bhat₂ * c₂ = 1 / 6 ∧ bhat₂ * ahat₂₁ = 1 / 24 ∧
        (1 / 2) * bhat₂ * c₂ ^ 2 = 1 / 24) := rfl

/-- **Sharp Algebraic Uniqueness Theorem** for two-stage fourth-order two-derivative schemes:
the five fourth-order conditions hold if and only if
`(c₂, ahat₂₁, b₁, bhat₁, bhat₂) = (1/2, 1/8, 1, 1/6, 1/3)`. -/
@[simp, grind =] theorem isTwoDerivOrderFour_iff {c₂ ahat₂₁ b₁ bhat₁ bhat₂ : ℝ} :
    IsTwoDerivOrderFour c₂ ahat₂₁ b₁ bhat₁ bhat₂ ↔
      c₂ = 1 / 2 ∧ ahat₂₁ = 1 / 8 ∧ b₁ = 1 ∧ bhat₁ = 1 / 6 ∧ bhat₂ = 1 / 3 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hb₁, hsum, hc₂, hahat, hc₂sq⟩
    have hc₂_eq : c₂ = 1 / 2 := by
      have hmul : (1 / 2 : ℝ) * (bhat₂ * c₂) * c₂ = 1 / 24 := by
        linarith [show (1 / 2 : ℝ) * (bhat₂ * c₂) * c₂ = (1 / 2) * bhat₂ * c₂ ^ 2 by ring]
      rw [hc₂] at hmul; linarith
    have hbhat₂_eq : bhat₂ = 1 / 3 := by rw [hc₂_eq] at hc₂; linarith
    have hahat_eq : ahat₂₁ = 1 / 8 := by rw [hbhat₂_eq] at hahat; linarith
    have hbhat₁_eq : bhat₁ = 1 / 6 := by rw [hbhat₂_eq] at hsum; linarith
    exact ⟨hc₂_eq, hahat_eq, hb₁, hbhat₁_eq, hbhat₂_eq⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; norm_num [IsTwoDerivOrderFour]

/-- Positive witness: the canonical Li–Du coefficients `(1/2, 1/8, 1, 1/6, 1/3)` satisfy
`IsTwoDerivOrderFour`. -/
theorem isTwoDerivOrderFour_liDu : IsTwoDerivOrderFour (1 / 2) (1 / 8) 1 (1 / 6) (1 / 3) := by simp

/-- Negative witness: no parameter tuple with `ahat₂₁ = 0` satisfies `IsTwoDerivOrderFour`. -/
theorem not_isTwoDerivOrderFour_of_ahat_zero (c₂ b₁ bhat₁ bhat₂ : ℝ) :
    ¬ IsTwoDerivOrderFour c₂ 0 b₁ bhat₁ bhat₂ := by
  intro h; rcases isTwoDerivOrderFour_iff.mp h with ⟨_, h0, _⟩; norm_num at h0
end TwoDerivOrderFour
/-! ### 2. Bounded-Linear Autonomous Expansion and Imaginary-Axis CFL Stability -/
section LinearStability
section LinearOperator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- On any continuous linear autonomous system `y' = A y` with `G y = A (A y)`, `liDuStep`
evaluates to the exact degree-4 Taylor exponential polynomial in `A`. -/
theorem liDuStep_linear_eq_taylor4 (A : E →L[ℝ] E) (h : ℝ) (y₀ : E) :
    liDuStep A (fun y ↦ A (A y)) h y₀ =
      y₀ + h • A y₀ + (h ^ 2 / 2) • A (A y₀) + (h ^ 3 / 6) • A (A (A y₀)) +
        (h ^ 4 / 24) • A (A (A (A y₀))) := by
  have hstage : A (A (liDuStage A (fun y ↦ A (A y)) h y₀)) =
      A (A y₀) + (h / 2) • A (A (A y₀)) + (h ^ 2 / 8) • A (A (A (A y₀))) := by
    rw [liDuStage_apply]; simp only [map_add, map_smul]
  rw [liDuStep_apply, hstage]; simp only [smul_add, smul_smul]
  rw [show h ^ 2 * (1 / 6 : ℝ) = h ^ 2 / 6 by ring, show h ^ 2 * (1 / 3 : ℝ) = h ^ 2 / 3 by ring,
    show h ^ 2 * (1 / 3 * (h / 2)) = h ^ 3 / 6 by ring,
    show h ^ 2 * (1 / 3 * (h ^ 2 / 8)) = h ^ 4 / 24 by ring]; module
end LinearOperator
/-- Fourth-order complex stability polynomial `R₄(z) = 1 + z + z^2 / 2 + z^3 / 6 + z^4 / 24` of
the Li–Du two-stage fourth-order scheme. -/
noncomputable def liDuStabilityPoly (z : ℂ) : ℂ := 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24

lemma liDuStabilityPoly_def (z : ℂ) :
    liDuStabilityPoly z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := rfl

@[simp, grind =] lemma liDuStabilityPoly_apply (z : ℂ) :
    liDuStabilityPoly z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := rfl

/-- Squared modulus of `liDuStabilityPoly` along the imaginary axis `z = i y`:
`Complex.normSq (liDuStabilityPoly (Complex.I * y)) = 1 + y ^ 6 * (y ^ 2 - 8) / 576`. -/
theorem normSq_liDuStabilityPoly_imag (y : ℝ) :
    Complex.normSq (liDuStabilityPoly (Complex.I * y)) = 1 + y ^ 6 * (y ^ 2 - 8) / 576 := by
  have hz : liDuStabilityPoly (Complex.I * y) = ⟨1 - y ^ 2 / 2 + y ^ 4 / 24, y - y ^ 3 / 6⟩ := by
    rw [liDuStabilityPoly_apply]; apply Complex.ext
    · simp [pow_succ, mul_comm, mul_left_comm]; ring
    · simp [pow_succ, mul_comm, mul_left_comm]; ring
  rw [hz, Complex.normSq_apply]; ring

/-- Exact imaginary-axis CFL stability threshold for `liDuStabilityPoly`:
`‖liDuStabilityPoly (Complex.I * y)‖ ≤ 1 ↔ |y| ≤ 2 * Real.sqrt 2`. -/
theorem norm_liDuStabilityPoly_imag_le_one_iff (y : ℝ) :
    ‖liDuStabilityPoly (Complex.I * y)‖ ≤ 1 ↔ |y| ≤ 2 * Real.sqrt 2 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.norm_eq_sqrt_sq_add_sq]
  have hsq : Complex.normSq (liDuStabilityPoly (Complex.I * y)) =
      (liDuStabilityPoly (Complex.I * y)).re ^ 2 + (liDuStabilityPoly (Complex.I * y)).im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  rw [← hsq, Real.sq_sqrt (Complex.normSq_nonneg _), normSq_liDuStabilityPoly_imag,
    show (|y| ≤ 2 * Real.sqrt 2 ↔ y ^ 2 ≤ 8) by
      rw [← sq_le_sq₀ (abs_nonneg y) (by positivity), sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num]
  constructor
  · intro hle; rcases eq_or_ne y 0 with rfl | _
    · norm_num
    · have h6 : 0 < y ^ 6 := by positivity
      linarith [nonpos_of_mul_nonpos_right (show y ^ 6 * (y ^ 2 - 8) ≤ 0 by linarith) h6]
  · intro hy2; have h6 : 0 ≤ y ^ 6 := by positivity
    have hnum : y ^ 6 * (y ^ 2 - 8) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h6 (by linarith)
    linarith

/-- Instability witness outside the imaginary-axis CFL interval: at `y = 3`,
`1 < ‖liDuStabilityPoly (Complex.I * 3)‖`. -/
theorem one_lt_norm_liDuStabilityPoly_imag_three :
    1 < ‖liDuStabilityPoly (Complex.I * (3 : ℝ))‖ := by
  by_contra hle; push Not at hle
  have hbound := (norm_liDuStabilityPoly_imag_le_one_iff 3).mp hle
  have hsqrt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [abs_of_pos (by norm_num)] at hbound; linarith
end LinearStability

/-! ### 3. Banach-Space Local Truncation Error, Perturbation Sensitivity, and Global Convergence -/

section NonlinearBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- If `L : E → E` is `C^4` and `y : ℝ → E` solves `y'(t) = L(y(t))` on `ℝ`, then
`G(u) = fderiv ℝ L u (L u)` is `C^3` and `y` is `C^5`. -/
theorem contDiff_autonomous_ode_solution {L G : E → E} {y : ℝ → E}
    (hL : ContDiff ℝ 4 L) (hG : ∀ u : E, G u = fderiv ℝ L u (L u))
    (hy : ∀ t : ℝ, HasDerivAt y (L (y t)) t) :
    ContDiff ℝ 3 G ∧ ContDiff ℝ 5 y := by
  have hG_cd : ContDiff ℝ 3 G := by
    rw [show G = fun u ↦ fderiv ℝ L u (L u) from funext hG]
    exact (hL.fderiv_right (by norm_num)).clm_apply (hL.of_le (by norm_num))
  have hy_diff : Differentiable ℝ y := fun t ↦ (hy t).differentiableAt
  have hy_deriv : deriv y = fun t ↦ L (y t) := funext fun t ↦ (hy t).deriv
  have hstep : ∀ (k : ℕ), (k : WithTop ℕ∞) ≤ 4 → ContDiff ℝ k y → ContDiff ℝ (k + 1 : ℕ) y :=
    fun k hk hyk ↦ by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨hy_diff, by norm_num, by rw [hy_deriv]; exact (hL.of_le hk).comp hyk⟩
  have hy1 : ContDiff ℝ 1 y := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hy_diff, by rw [hy_deriv]; exact hL.continuous.comp hy_diff.continuous⟩
  exact ⟨hG_cd, hstep 4 le_rfl (hstep 3 (by norm_num) (hstep 2 (by norm_num)
    (hstep 1 (by norm_num) hy1)))⟩

/-- Second derivative identity `iteratedDeriv 2 y t = G (y t)` for an autonomous ODE solution. -/
theorem iteratedDeriv_autonomous_ode_two {L G : E → E} {y : ℝ → E}
    (hL : ContDiff ℝ 4 L) (hG : ∀ u : E, G u = fderiv ℝ L u (L u))
    (hy : ∀ t : ℝ, HasDerivAt y (L (y t)) t) (t : ℝ) :
    iteratedDeriv 2 y t = G (y t) := by
  have hy_deriv : deriv y = fun s ↦ L (y s) := funext fun s ↦ (hy s).deriv
  have hcomp : HasDerivAt (fun s ↦ L (y s)) (fderiv ℝ L (y t) (L (y t))) t :=
    ((hL.differentiable (by norm_num)) (y t)).hasFDerivAt.comp_hasDerivAt t (hy t)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hy_deriv, hcomp.deriv, hG]

/-- Third derivative identity `iteratedDeriv 3 y t = fderiv ℝ G (y t) (L (y t))` for an
autonomous ODE solution. -/
theorem iteratedDeriv_autonomous_ode_three {L G : E → E} {y : ℝ → E}
    (hL : ContDiff ℝ 4 L) (hG : ∀ u : E, G u = fderiv ℝ L u (L u))
    (hy : ∀ t : ℝ, HasDerivAt y (L (y t)) t) (t : ℝ) :
    iteratedDeriv 3 y t = fderiv ℝ G (y t) (L (y t)) := by
  have hG_cd := (contDiff_autonomous_ode_solution hL hG hy).1
  have hy2 : iteratedDeriv 2 y = fun s ↦ G (y s) :=
    funext fun s ↦ iteratedDeriv_autonomous_ode_two hL hG hy s
  have hcomp : HasDerivAt (fun s ↦ G (y s)) (fderiv ℝ G (y t) (L (y t))) t :=
    ((hG_cd.differentiable (by norm_num)) (y t)).hasFDerivAt.comp_hasDerivAt t (hy t)
  rw [iteratedDeriv_succ, hy2, hcomp.deriv]

/-- Fourth derivative identity
`iteratedDeriv 4 y t = fderiv ℝ (fderiv ℝ G) (y t) (L (y t)) (L (y t)) + fderiv ℝ G (y t) (G (y t))`
for an autonomous ODE solution. -/
theorem iteratedDeriv_autonomous_ode_four {L G : E → E} {y : ℝ → E}
    (hL : ContDiff ℝ 4 L) (hG : ∀ u : E, G u = fderiv ℝ L u (L u))
    (hy : ∀ t : ℝ, HasDerivAt y (L (y t)) t) (t : ℝ) :
    iteratedDeriv 4 y t =
      fderiv ℝ (fderiv ℝ G) (y t) (L (y t)) (L (y t)) + fderiv ℝ G (y t) (G (y t)) := by
  have hG_cd := (contDiff_autonomous_ode_solution hL hG hy).1
  have hy3 : iteratedDeriv 3 y = fun s ↦ fderiv ℝ G (y s) (L (y s)) :=
    funext fun s ↦ iteratedDeriv_autonomous_ode_three hL hG hy s
  have hdfG_cd : ContDiff ℝ 2 (fderiv ℝ G) := hG_cd.fderiv_right (by norm_num)
  have hdfG_diff : DifferentiableAt ℝ (fderiv ℝ G) (y t) :=
    (hdfG_cd.differentiable (by norm_num)) (y t)
  have hc : HasDerivAt (fun s ↦ fderiv ℝ G (y s)) (fderiv ℝ (fderiv ℝ G) (y t) (L (y t))) t :=
    hdfG_diff.hasFDerivAt.comp_hasDerivAt t (hy t)
  have hu : HasDerivAt (fun s ↦ L (y s)) (G (y t)) t := by
    rw [hG (y t)]
    exact ((hL.differentiable (by norm_num)) (y t)).hasFDerivAt.comp_hasDerivAt t (hy t)
  rw [iteratedDeriv_succ, hy3, (hc.clm_apply hu).deriv]

private lemma norm_sub_taylorWithinEval_le {f : ℝ → E} {a b C : ℝ} {n : ℕ}
    (hab : a ≤ b) (hf : ContDiffOn ℝ (n + 1) f (Set.Icc a b))
    (hC : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (n + 1) f (Set.Icc a b) t‖ ≤ C) :
    ‖f b - taylorWithinEval f n (Set.Icc a b) a b‖ ≤
      C * (b - a) ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hf' := hf.differentiableOn_iteratedDerivWithin (mod_cast n.lt_succ_self)
    (uniqueDiffOn_Icc hlt)
  let Φ : ℝ → E := fun t ↦ taylorWithinEval f n (Set.Icc a b) t b -
    taylorWithinEval f n (Set.Icc a b) a b
  let B : ℝ → ℝ := fun t ↦
    C / ((Nat.factorial (n + 1) : ℕ) : ℝ) * ((b - a) ^ (n + 1) - (b - t) ^ (n + 1))
  have hΦ_deriv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt Φ
      ((((Nat.factorial n : ℕ) : ℝ)⁻¹ * (b - t) ^ n) •
        iteratedDerivWithin (n + 1) f (Set.Icc a b) t) (Set.Ici t) t := fun t ht ↦
    ((hasDerivWithinAt_taylorWithinEval_at_Icc b hlt (Set.Ico_subset_Icc_self ht)
      hf.of_succ hf').sub_const _).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (C / ((Nat.factorial n : ℕ) : ℝ) * (b - t) ^ n) t :=
    fun t ↦ by
      refine (((hasDerivAt_const t ((b - a) ^ (n + 1))).fun_sub
        (monomial_has_deriv_aux t b n)).const_mul
          (C / ((Nat.factorial (n + 1) : ℕ) : ℝ))).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hnf : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp; ring
  have hbound : ∀ t ∈ Set.Ico a b,
      ‖(((Nat.factorial n : ℕ) : ℝ)⁻¹ * (b - t) ^ n) •
        iteratedDerivWithin (n + 1) f (Set.Icc a b) t‖ ≤
        C / ((Nat.factorial n : ℕ) : ℝ) * (b - t) ^ n := fun t ht ↦ by
    have hbt : 0 ≤ b - t := sub_nonneg.mpr ht.2.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hC t (Set.Ico_subset_Icc_self ht)) (by positivity)).trans_eq
      (by ring)
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    ((continuousOn_taylorWithinEval (uniqueDiffOn_Icc hlt) hf.of_succ).sub continuousOn_const)
    hΦ_deriv (by simp [B]) hB_deriv hbound ⟨hab, le_rfl⟩
  have hΦb : Φ b = f b - taylorWithinEval f n (Set.Icc a b) a b := by simp [Φ]
  rw [← hΦb]
  refine hres.trans_eq ?_
  simp only [B, sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]; ring

private lemma norm_contDiff3_quadratic_taylor_sub_le_of_segment {G : E → E} {y₀ δ : E} {K₃ : ℝ}
    (hG : ContDiff ℝ 3 G)
    (hK₃ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 G (y₀ + s • δ)‖ ≤ K₃) :
    ‖G (y₀ + δ) - G y₀ - fderiv ℝ G y₀ δ - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) y₀ δ δ‖ ≤
      K₃ / 6 * ‖δ‖ ^ 3 := by
  let γ : ℝ → E := fun s ↦ G (y₀ + s • δ)
  have hγ_cd : ContDiff ℝ 3 γ := hG.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hγ_line : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ y₀ + r • δ) δ s := fun s ↦ by
    simpa using (hasDerivAt_const s y₀).fun_add ((hasDerivAt_id s).smul_const δ)
  have hγ1 : ∀ s : ℝ, deriv γ s = fderiv ℝ G (y₀ + s • δ) δ := fun s ↦
    ((hG.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hγ_line s)).deriv
  have hγ2 : ∀ s : ℝ, iteratedDeriv 2 γ s = fderiv ℝ (fderiv ℝ G) (y₀ + s • δ) δ δ := fun s ↦ by
    have hdG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
    have hcomp :=
      ((hdG.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hγ_line s)).clm_apply
        (hasDerivAt_const s δ)
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv γ = fun r ↦ fderiv ℝ G (y₀ + r • δ) δ from
      funext hγ1]; simpa using hcomp.deriv
  have hγ2_iter : ∀ s : ℝ,
      iteratedDeriv 2 γ s = iteratedFDeriv ℝ 2 G (y₀ + s • δ) (fun _ ↦ δ) := fun s ↦ by
    rw [hγ2 s, iteratedFDeriv_two_apply]
  have hγ3 : ∀ s : ℝ,
      iteratedDeriv 3 γ s = iteratedFDeriv ℝ 3 G (y₀ + s • δ) (fun _ ↦ δ) := fun s ↦ by
    have hf2_diff := hG.differentiable_iteratedFDeriv (show (2 : WithTop ℕ∞) < 3 by norm_num)
      (y₀ + s • δ)
    let ev : (E [×2]→L[ℝ] E) →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) E (fun _ ↦ δ)
    have hcomp_apply : HasDerivAt (fun r : ℝ ↦ iteratedFDeriv ℝ 2 G (y₀ + r • δ) (fun _ ↦ δ))
        (fderiv ℝ (iteratedFDeriv ℝ 2 G) (y₀ + s • δ) δ (fun _ ↦ δ)) s :=
      HasDerivAt.congr_of_eventuallyEq
        (ev.hasFDerivAt.comp_hasDerivAt s (hf2_diff.hasFDerivAt.comp_hasDerivAt s (hγ_line s)))
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [iteratedDeriv_succ, show iteratedDeriv 2 γ =
      fun r ↦ iteratedFDeriv ℝ 2 G (y₀ + r • δ) (fun _ ↦ δ) from funext hγ2_iter,
      hcomp_apply.deriv]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := G) (x := y₀ + s • δ)
      (fun _ ↦ δ)).symm
  have htay := norm_sub_taylorWithinEval_le (f := γ) (a := (0 : ℝ)) (b := 1)
    (C := K₃ * ‖δ‖ ^ 3) (n := 2) zero_le_one hγ_cd.contDiffOn
    (fun s hs ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hγ_cd.contDiffAt.of_le (by norm_num)) hs, hγ3 s]
      have hop := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 3 G (y₀ + s • δ)) (fun _ : Fin 3 ↦ δ)
      simp only [Fin.prod_univ_three] at hop
      exact hop.trans ((mul_le_mul_of_nonneg_right (hK₃ s hs) (by positivity)).trans_eq' (by ring)))
  have hpoly : taylorWithinEval γ 2 (Set.Icc 0 1) 0 1 =
      G y₀ + fderiv ℝ G y₀ δ + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) y₀ δ δ := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hγ_cd.contDiffAt.of_le (by norm_num)) (by simp), iteratedDeriv_one, hγ1 0,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hγ_cd.contDiffAt.of_le (by norm_num)) (by simp), hγ2 0]
    simp only [γ, zero_smul, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      sub_zero, one_pow, Nat.factorial_one]; norm_num
  rw [hpoly] at htay
  rw [show γ 1 - (G y₀ + fderiv ℝ G y₀ δ + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) y₀ δ δ) =
      G (y₀ + δ) - G y₀ - fderiv ℝ G y₀ δ - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) y₀ δ δ by
    simp only [γ, one_smul]; abel] at htay
  have hf3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  exact htay.trans_eq (by rw [hf3, sub_zero, one_pow, mul_one]; ring)

/-- Quadratic Fréchet Taylor remainder bound for `ContDiff ℝ 3 G`:
if `∀ u, ‖iteratedFDeriv ℝ 3 G u‖ ≤ K₃`, then for all `y₀ δ : E`,
`‖G (y₀ + δ) - G y₀ - fderiv ℝ G y₀ δ - (1 / 2) • fderiv ℝ (fderiv ℝ G) y₀ δ δ‖ ≤`
`K₃ / 6 * ‖δ‖ ^ 3`. -/
theorem norm_contDiff3_quadratic_taylor_sub_le {G : E → E} {K₃ : ℝ}
    (hG : ContDiff ℝ 3 G) (hK₃ : ∀ u : E, ‖iteratedFDeriv ℝ 3 G u‖ ≤ K₃) (y₀ δ : E) :
    ‖G (y₀ + δ) - G y₀ - fderiv ℝ G y₀ δ - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) y₀ δ δ‖ ≤
      K₃ / 6 * ‖δ‖ ^ 3 :=
  norm_contDiff3_quadratic_taylor_sub_le_of_segment hG (fun _ _ ↦ hK₃ _)

private lemma norm_liDuStep_sub_exact_le_of_segment {L G : E → E} {y : ℝ → E} {t₀ h₀ h K₃ M₅ : ℝ}
    (hL : ContDiff ℝ 4 L) (hG : ∀ u : E, G u = fderiv ℝ L u (L u))
    (hy : ∀ t : ℝ, HasDerivAt y (L (y t)) t)
    (hK₃ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 G (y t₀ + s • ((h / 2) • L (y t₀) + (h ^ 2 / 8) • G (y t₀)))‖ ≤ K₃)
    (hM₅ : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖iteratedDeriv 5 y t‖ ≤ M₅) (hh : 0 ≤ h) (hh₀ : h ≤ h₀) :
    let y₀ := y t₀
    let C := M₅ / 120 + ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖L y₀‖ * ‖G y₀‖ / 48 +
      h₀ * ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖G y₀‖ ^ 2 / 384 +
      K₃ / 18 * (‖L y₀‖ / 2 + h₀ * ‖G y₀‖ / 8) ^ 3
    ‖liDuStep L G h y₀ - y (t₀ + h)‖ ≤ C * h ^ 5 := by
  intro y₀ C; rcases hh.eq_or_lt with rfl | _
  · simp [y₀]
  obtain ⟨hG_cd, hy_cd⟩ := contDiff_autonomous_ode_solution hL hG hy
  have ht0_le : t₀ ≤ t₀ + h := by linarith
  have hy_tay := norm_sub_taylorWithinEval_le (f := y) (a := t₀) (b := t₀ + h) (C := M₅)
    (n := 4) ht0_le hy_cd.contDiffOn fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hy_cd.contDiffAt.of_le (by norm_num)) ht]; exact hM₅ t ht
  have hiter_eq : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ 5 →
      iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) t₀ = iteratedDeriv k y t₀ := fun k hk ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      (hy_cd.contDiffAt.of_le hk) ⟨le_rfl, ht0_le⟩
  have hT4 : taylorWithinEval y 4 (Set.Icc t₀ (t₀ + h)) t₀ (t₀ + h) =
      y₀ + h • L y₀ + (h ^ 2 / 2) • G y₀ + (h ^ 3 / 6) • fderiv ℝ G y₀ (L y₀) +
        (h ^ 4 / 24) • (fderiv ℝ (fderiv ℝ G) y₀ (L y₀) (L y₀) + fderiv ℝ G y₀ (G y₀)) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hiter_eq 0 (by norm_num), hiter_eq 1 (by norm_num), hiter_eq 2 (by norm_num),
      hiter_eq 3 (by norm_num), hiter_eq 4 (by norm_num), iteratedDeriv_zero,
      iteratedDeriv_one, (hy t₀).deriv, iteratedDeriv_autonomous_ode_two hL hG hy t₀,
      iteratedDeriv_autonomous_ode_three hL hG hy t₀,
      iteratedDeriv_autonomous_ode_four hL hG hy t₀]
    simp only [add_sub_cancel_left, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
      one_smul, pow_one, Nat.factorial_one]
    rw [show (((Nat.factorial 2 : ℕ) : ℝ)⁻¹) = 1 / 2 by norm_num [Nat.factorial],
      show (((Nat.factorial 3 : ℕ) : ℝ)⁻¹) = 1 / 6 by norm_num [Nat.factorial],
      show (((Nat.factorial 4 : ℕ) : ℝ)⁻¹) = 1 / 24 by norm_num [Nat.factorial]]
    simp only [y₀]; rw [show (1 / 2 : ℝ) * h ^ 2 = h ^ 2 / 2 by ring,
      show (1 / 6 : ℝ) * h ^ 3 = h ^ 3 / 6 by ring,
      show (1 / 24 : ℝ) * h ^ 4 = h ^ 4 / 24 by ring]; module
  rw [hT4, add_sub_cancel_left] at hy_tay
  let δ : E := (h / 2) • L y₀ + (h ^ 2 / 8) • G y₀
  let R_G : E := G (y₀ + δ) - G y₀ - fderiv ℝ G y₀ δ - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) y₀ δ δ
  have hG_stage : G (liDuStage L G h y₀) =
      G y₀ + fderiv ℝ G y₀ δ + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) y₀ δ δ + R_G := by
    rw [show liDuStage L G h y₀ = y₀ + δ by simp [liDuStage_apply, δ, add_assoc]]
    simp only [R_G]; abel
  have hdfG_exp : fderiv ℝ G y₀ δ =
      (h / 2) • fderiv ℝ G y₀ (L y₀) + (h ^ 2 / 8) • fderiv ℝ G y₀ (G y₀) := by
    simp [δ, map_add, map_smul]
  have hd2fG_exp : fderiv ℝ (fderiv ℝ G) y₀ δ δ =
      (h ^ 2 / 4) • fderiv ℝ (fderiv ℝ G) y₀ (L y₀) (L y₀) +
      (h ^ 3 / 16) • fderiv ℝ (fderiv ℝ G) y₀ (L y₀) (G y₀) +
      (h ^ 3 / 16) • fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (L y₀) +
      (h ^ 4 / 64) • fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (G y₀) := by
    dsimp only [δ]; simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul]
    rw [show h / 2 * (h / 2) = h ^ 2 / 4 by ring, show h / 2 * (h ^ 2 / 8) = h ^ 3 / 16 by ring,
      show h ^ 2 / 8 * (h / 2) = h ^ 3 / 16 by ring,
      show h ^ 2 / 8 * (h ^ 2 / 8) = h ^ 4 / 64 by ring]; module
  have hT4_diff : liDuStep L G h y₀ -
      (y₀ + h • L y₀ + (h ^ 2 / 2) • G y₀ + (h ^ 3 / 6) • fderiv ℝ G y₀ (L y₀) +
        (h ^ 4 / 24) • (fderiv ℝ (fderiv ℝ G) y₀ (L y₀) (L y₀) + fderiv ℝ G y₀ (G y₀))) =
      (h ^ 5 / 96) • (fderiv ℝ (fderiv ℝ G) y₀ (L y₀) (G y₀) +
        fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (L y₀)) +
      (h ^ 6 / 384) • fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (G y₀) + (h ^ 2 / 3) • R_G := by
    rw [liDuStep_apply, hG_stage, hdfG_exp, hd2fG_exp]; simp only [smul_add, smul_smul]
    rw [show h ^ 2 * (1 / 6 : ℝ) = h ^ 2 / 6 by ring, show h ^ 2 * (1 / 3 : ℝ) = h ^ 2 / 3 by ring,
      show h ^ 2 * (1 / 3 * (h / 2)) = h ^ 3 / 6 by ring,
      show h ^ 2 * (1 / 3 * (h ^ 2 / 8)) = h ^ 4 / 24 by ring,
      show h ^ 2 * (1 / 3 * (1 / 2 * (h ^ 2 / 4))) = h ^ 4 / 24 by ring,
      show h ^ 2 * (1 / 3 * (1 / 2 * (h ^ 3 / 16))) = h ^ 5 / 96 by ring,
      show h ^ 2 * (1 / 3 * (1 / 2 * (h ^ 4 / 64))) = h ^ 6 / 384 by ring]; module
  have hδ_le : ‖δ‖ ≤ h * (‖L y₀‖ / 2 + h₀ * ‖G y₀‖ / 8) := by
    have h1 : ‖(h / 2) • L y₀‖ = h * (‖L y₀‖ / 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring
    have h2 : ‖(h ^ 2 / 8) • G y₀‖ ≤ h * (h₀ * ‖G y₀‖ / 8) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hh₀ hh] : h ^ 2 / 8 ≤ h * h₀ / 8)
        (norm_nonneg _)).trans_eq (by ring)
    exact (norm_add_le _ _).trans (by linarith)
  have hK₃_nn : 0 ≤ K₃ := by simpa using (norm_nonneg _).trans (hK₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hδ_pow := (pow_le_pow_left₀ (norm_nonneg δ) hδ_le 3).trans_eq (mul_pow _ _ _)
  have hRG_term : ‖(h ^ 2 / 3) • R_G‖ ≤ K₃ / 18 * (‖L y₀‖ / 2 + h₀ * ‖G y₀‖ / 8) ^ 3 * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_contDiff3_quadratic_taylor_sub_le_of_segment hG_cd hK₃)
      |>.trans (mul_le_mul_of_nonneg_left hδ_pow (by positivity))) (by positivity)).trans_eq
      (by ring)
  have hbilin_le : ∀ u v : E,
      ‖fderiv ℝ (fderiv ℝ G) y₀ u v‖ ≤ ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖u‖ * ‖v‖ := fun u v ↦
    (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg v))
  have hterm5 :
      ‖(h ^ 5 / 96) • (fderiv ℝ (fderiv ℝ G) y₀ (L y₀) (G y₀) +
          fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (L y₀))‖ ≤
        (‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖L y₀‖ * ‖G y₀‖ / 48) * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum : ‖fderiv ℝ (fderiv ℝ G) y₀ (L y₀) (G y₀) +
          fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (L y₀)‖ ≤
        2 * (‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖L y₀‖ * ‖G y₀‖) := by
      linarith [hbilin_le (L y₀) (G y₀), hbilin_le (G y₀) (L y₀),
        norm_add_le (fderiv ℝ (fderiv ℝ G) y₀ (L y₀) (G y₀))
          (fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (L y₀))]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hterm6 : ‖(h ^ 6 / 384) • fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (G y₀)‖ ≤
      (h₀ * ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖G y₀‖ ^ 2 / 384) * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hh₀_nn : 0 ≤ h₀ := hh.trans hh₀
    have h6 : h ^ 6 ≤ h₀ * h ^ 5 :=
      (mul_le_mul_of_nonneg_right hh₀ (pow_nonneg hh 5)).trans_eq' (by ring)
    have hgg : ‖fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (G y₀)‖ ≤
        ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖G y₀‖ ^ 2 := by
      simpa [sq, mul_assoc] using hbilin_le (G y₀) (G y₀)
    exact (mul_le_mul (div_le_div_of_nonneg_right h6 (by norm_num)) hgg (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hstep_tay : ‖liDuStep L G h y₀ - taylorWithinEval y 4 (Set.Icc t₀ (t₀ + h)) t₀ (t₀ + h)‖ ≤
      (‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖L y₀‖ * ‖G y₀‖ / 48 +
        h₀ * ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖G y₀‖ ^ 2 / 384 +
        K₃ / 18 * (‖L y₀‖ / 2 + h₀ * ‖G y₀‖ / 8) ^ 3) * h ^ 5 := by
    rw [hT4, hT4_diff]
    have htri := (norm_add_le
      ((h ^ 5 / 96) • (fderiv ℝ (fderiv ℝ G) y₀ (L y₀) (G y₀) +
          fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (L y₀)) +
        (h ^ 6 / 384) • fderiv ℝ (fderiv ℝ G) y₀ (G y₀) (G y₀))
      ((h ^ 2 / 3) • R_G)).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hy_rem_norm : ‖taylorWithinEval y 4 (Set.Icc t₀ (t₀ + h)) t₀ (t₀ + h) - y (t₀ + h)‖ ≤
      M₅ / 120 * h ^ 5 := by
    rw [hT4, norm_sub_rev (y₀ + h • L y₀ + (h ^ 2 / 2) • G y₀ + (h ^ 3 / 6) • fderiv ℝ G y₀ (L y₀) +
        (h ^ 4 / 24) • (fderiv ℝ (fderiv ℝ G) y₀ (L y₀) (L y₀) + fderiv ℝ G y₀ (G y₀)))
      (y (t₀ + h))]
    exact hy_tay.trans_eq (by norm_num [Nat.factorial]; ring)
  have hfinal := ((show liDuStep L G h y₀ - y (t₀ + h) =
      (liDuStep L G h y₀ - taylorWithinEval y 4 (Set.Icc t₀ (t₀ + h)) t₀ (t₀ + h)) +
        (taylorWithinEval y 4 (Set.Icc t₀ (t₀ + h)) t₀ (t₀ + h) - y (t₀ + h)) by abel) ▸
    norm_add_le _ _).trans (add_le_add hstep_tay hy_rem_norm)
  linarith [show C * h ^ 5 = (M₅ / 120 + ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖L y₀‖ * ‖G y₀‖ / 48 +
      h₀ * ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖G y₀‖ ^ 2 / 384 +
      K₃ / 18 * (‖L y₀‖ / 2 + h₀ * ‖G y₀‖ / 8) ^ 3) * h ^ 5 from rfl]

/-- **Genuine nonlinear fifth-order local truncation error bound** in any real normed space `E`:
for `L` of class `C^4`, `G u = fderiv ℝ L u (L u)`, `∀ t, HasDerivAt y (L (y t)) t`,
`∀ u, ‖iteratedFDeriv ℝ 3 G u‖ ≤ K₃`, and `∀ t ∈ [t₀, t₀ + h], ‖iteratedDeriv 5 y t‖ ≤ M₅`
with `0 ≤ h ≤ h₀`, `‖liDuStep L G h (y t₀) - y (t₀ + h)‖ ≤ C * h ^ 5`. -/
theorem norm_liDuStep_sub_exact_le {L G : E → E} {y : ℝ → E} {t₀ h₀ h K₃ M₅ : ℝ}
    (hL : ContDiff ℝ 4 L) (hG : ∀ u : E, G u = fderiv ℝ L u (L u))
    (hy : ∀ t : ℝ, HasDerivAt y (L (y t)) t) (hK₃ : ∀ u : E, ‖iteratedFDeriv ℝ 3 G u‖ ≤ K₃)
    (hM₅ : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖iteratedDeriv 5 y t‖ ≤ M₅) (hh : 0 ≤ h) (hh₀ : h ≤ h₀) :
    let y₀ := y t₀
    let C := M₅ / 120 + ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖L y₀‖ * ‖G y₀‖ / 48 +
      h₀ * ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖G y₀‖ ^ 2 / 384 +
      K₃ / 18 * (‖L y₀‖ / 2 + h₀ * ‖G y₀‖ / 8) ^ 3
    ‖liDuStep L G h y₀ - y (t₀ + h)‖ ≤ C * h ^ 5 :=
  norm_liDuStep_sub_exact_le_of_segment hL hG hy (fun _ _ ↦ hK₃ _) hM₅ hh hh₀

/-- **Lipschitz increment bound** for `liDuStep`: if `L` is `K_L`-Lipschitz and `G` is
`K_G`-Lipschitz (`K_L, K_G ≥ 0`), then `liDuStep L G` has Lipschitz increment constant
`K_L + h₀ / 2 * K_G + h₀ ^ 2 / 6 * K_G * K_L + h₀ ^ 3 / 24 * K_G ^ 2` on `(0, h₀]`. -/
theorem hasLipschitzIncrement_liDuStep {L G : E → E} {K_L K_G : ℝ}
    (hK_L : 0 ≤ K_L) (hK_G : 0 ≤ K_G) (hL : ∀ u v : E, ‖L u - L v‖ ≤ K_L * ‖u - v‖)
    (hG : ∀ u v : E, ‖G u - G v‖ ≤ K_G * ‖u - v‖) (h₀ : ℝ) :
    HasLipschitzIncrement (liDuStep L G) h₀
      (K_L + h₀ / 2 * K_G + h₀ ^ 2 / 6 * K_G * K_L + h₀ ^ 3 / 24 * K_G ^ 2) := by
  intro h hh u v
  have hh_pos : 0 < h := hh.1; have hh_le : h ≤ h₀ := hh.2
  have hinc : ∀ w : E, oneStepIncrement (liDuStep L G) h w =
      L w + (h / 6) • G w + (h / 3) • G (liDuStage L G h w) := fun w ↦ by
    rw [oneStepIncrement_of_ne_zero _ hh_pos.ne', liDuStep_apply,
      show w + h • L w + h ^ 2 • ((1 / 6 : ℝ) • G w + (1 / 3 : ℝ) • G (liDuStage L G h w)) - w =
        h • L w + h ^ 2 • ((1 / 6 : ℝ) • G w + (1 / 3 : ℝ) • G (liDuStage L G h w)) by abel]
    simp only [smul_add, smul_smul]
    rw [inv_mul_cancel₀ hh_pos.ne', one_smul,
      show h⁻¹ * (h ^ 2 * (1 / 6 : ℝ)) = h / 6 by field_simp,
      show h⁻¹ * (h ^ 2 * (1 / 3 : ℝ)) = h / 3 by field_simp]; module
  rw [hinc u, hinc v]
  have hstage : ‖liDuStage L G h u - liDuStage L G h v‖ ≤
      (1 + h / 2 * K_L + h ^ 2 / 8 * K_G) * ‖u - v‖ := by
    have hnorm := ((show liDuStage L G h u - liDuStage L G h v =
        (u - v) + (h / 2) • (L u - L v) + (h ^ 2 / 8) • (G u - G v) by
      simp only [liDuStage_apply, smul_sub]; abel) ▸ norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hnorm
    linarith [mul_le_mul_of_nonneg_left (hL u v) (show 0 ≤ h / 2 by positivity),
      mul_le_mul_of_nonneg_left (hG u v) (show 0 ≤ h ^ 2 / 8 by positivity)]
  have hnorm := ((show L u + (h / 6) • G u + (h / 3) • G (liDuStage L G h u) -
      (L v + (h / 6) • G v + (h / 3) • G (liDuStage L G h v)) =
      (L u - L v) + (h / 6) • (G u - G v) +
        (h / 3) • (G (liDuStage L G h u) - G (liDuStage L G h v)) by simp only [smul_sub]; abel) ▸
    norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hnorm
  have hterm1 := hL u v
  have hterm2 := mul_le_mul_of_nonneg_left (hG u v) (show 0 ≤ h / 6 by positivity)
  have hterm3 := mul_le_mul_of_nonneg_left
    ((hG _ _).trans (mul_le_mul_of_nonneg_left hstage hK_G)) (show 0 ≤ h / 3 by positivity)
  have hpoly_le : K_L + h / 2 * K_G + h ^ 2 / 6 * K_G * K_L + h ^ 3 / 24 * K_G ^ 2 ≤
      K_L + h₀ / 2 * K_G + h₀ ^ 2 / 6 * K_G * K_L + h₀ ^ 3 / 24 * K_G ^ 2 := by
    have := pow_le_pow_left₀ hh_pos.le hh_le 2; have := pow_le_pow_left₀ hh_pos.le hh_le 3; gcongr
  exact (by linarith : ‖(L u + (h / 6) • G u + (h / 3) • G (liDuStage L G h u)) -
        (L v + (h / 6) • G v + (h / 3) • G (liDuStage L G h v))‖ ≤
      (K_L + h / 2 * K_G + h ^ 2 / 6 * K_G * K_L + h ^ 3 / 24 * K_G ^ 2) * ‖u - v‖).trans
    (mul_le_mul_of_nonneg_right hpoly_le (norm_nonneg _))

/-- **Fourth-order global convergence** of `liDuStep` along `TauCeti.flowOfLipschitz` on a real
Banach space: for `L` globally `K_L`-Lipschitz and `C^4`, `G u = fderiv ℝ L u (L u)` globally
`K_G`-Lipschitz (`K_G ≥ 0`), and any horizon `T`, there exists `C ≥ 0` such that
`‖(liDuStep L G h)^[n] y₀ - TauCeti.flowOfLipschitz L hLip (n * h) x₀‖ ≤`
`Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C * h ^ 4`. -/
theorem norm_liDuStep_iterate_sub_flowOfLipschitz_le [CompleteSpace E]
    {L G : E → E} {K_L : NNReal} {K_G : ℝ}
    (hLip : LipschitzWith K_L L) (hL : ContDiff ℝ 4 L)
    (hG : ∀ u : E, G u = fderiv ℝ L u (L u))
    (hK_G : 0 ≤ K_G) (hGLip : ∀ u v : E, ‖G u - G v‖ ≤ K_G * ‖u - v‖) (h₀ T : ℝ) (x₀ : E) :
    ∃ C ≥ 0, ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₀ → ∀ (y₀ : E) {n : ℕ}, (n : ℝ) * h ≤ T →
      let Λ : ℝ := (K_L : ℝ) + h₀ / 2 * K_G + h₀ ^ 2 / 6 * K_G * K_L + h₀ ^ 3 / 24 * K_G ^ 2
      ‖(liDuStep L G h)^[n] y₀ - TauCeti.flowOfLipschitz L hLip (n * h) x₀‖ ≤
        Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C * h ^ 4 := by
  let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz L hLip t x₀
  have hy_ode : ∀ t : ℝ, HasDerivAt y (L (y t)) t :=
    fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hLip x₀ t
  obtain ⟨hG_cd, hy_cd⟩ := contDiff_autonomous_ode_solution hL hG hy_ode
  have hd2G_cd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := (hG_cd.fderiv_right
    (show (2 : WithTop ℕ∞) + 1 ≤ 3 by norm_num)).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  have hIccT := isCompact_Icc (a := (0 : ℝ)) (b := max T 0)
  obtain ⟨M₅, hM₅⟩ := hIccT.exists_bound_of_continuousOn
    (hy_cd.continuous_iteratedDeriv 5 (by norm_num)).continuousOn
  obtain ⟨B_L, hB_L⟩ := hIccT.exists_bound_of_continuousOn
    (hL.continuous.comp hy_cd.continuous).continuousOn
  obtain ⟨B_G, hB_G⟩ := hIccT.exists_bound_of_continuousOn
    (hG_cd.continuous.comp hy_cd.continuous).continuousOn
  obtain ⟨B_d2G, hB_d2G⟩ := hIccT.exists_bound_of_continuousOn
    (hd2G_cd.continuous.comp hy_cd.continuous).continuousOn
  let stagePt : ℝ × ℝ × ℝ → E := fun p ↦
    y p.1 + p.2.2 • ((p.2.1 / 2) • L (y p.1) + (p.2.1 ^ 2 / 8) • G (y p.1))
  have hd3G_cont : Continuous (fun p ↦ iteratedFDeriv ℝ 3 G (stagePt p)) :=
    (hG_cd.continuous_iteratedFDeriv (by norm_num)).comp
      ((hy_cd.continuous.comp continuous_fst).add ((continuous_snd.comp continuous_snd).smul
        ((((continuous_fst.comp continuous_snd).div_const 2).smul
          (hL.continuous.comp (hy_cd.continuous.comp continuous_fst))).add
          ((((continuous_fst.comp continuous_snd).pow 2).div_const 8).smul
            (hG_cd.continuous.comp (hy_cd.continuous.comp continuous_fst))))))
  obtain ⟨B_d3G, hB_d3G⟩ := (hIccT.prod ((isCompact_Icc (a := (0 : ℝ)) (b := max h₀ 0)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).exists_bound_of_continuousOn hd3G_cont.continuousOn
  let M₅' := max M₅ 0; let B_L' := max B_L 0; let B_G' := max B_G 0
  let B_d2G' := max B_d2G 0; let h₀' := max h₀ 0; let K₃' := max B_d3G 0
  let C_loc : ℝ := M₅' / 120 + B_d2G' * B_L' * B_G' / 48 +
    h₀' * B_d2G' * B_G' ^ 2 / 384 + K₃' / 18 * (B_L' / 2 + h₀' * B_G' / 8) ^ 3
  let Λ : ℝ := (K_L : ℝ) + h₀ / 2 * K_G + h₀ ^ 2 / 6 * K_G * K_L + h₀ ^ 3 / 24 * K_G ^ 2
  have hC_loc_nn : 0 ≤ C_loc := by dsimp only [C_loc]; positivity
  refine ⟨C_loc * gronwallEnvelope (max Λ 0) (max T 0),
    mul_nonneg hC_loc_nn (gronwallEnvelope_nonneg (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro h hh y₀ n hnT
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hh.1.le).trans hnT
  have hh₀_nn : 0 ≤ h₀ := hh.1.le.trans hh.2; have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hinc := hasLipschitzIncrement_liDuStep K_L.coe_nonneg hK_G
    (fun u v ↦ by simpa [dist_eq_norm] using hLip.dist_le_mul u v) hGLip h₀
  have hgron := norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope hLip y₀ x₀ hinc hΛ_nn hC_loc_nn
    (p := 4) (T := T) (n := n) (fun τ hτ t ht ↦ ?_) hh hnT
  · have henv : gronwallEnvelope Λ (n * h) ≤ gronwallEnvelope (max Λ 0) (max T 0) := by
      rw [max_eq_left hΛ_nn, max_eq_left hT_nn]
      rcases hΛ_nn.eq_or_lt with hΛ0 | hΛ_pos
      · simp [← hΛ0, hnT]
      · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnT hΛ_nn)) 1) hΛ_nn
    have hmul : C_loc * h ^ 4 * gronwallEnvelope Λ (n * h) ≤
        C_loc * gronwallEnvelope (max Λ 0) (max T 0) * h ^ 4 := by
      rw [mul_assoc, mul_comm (h ^ 4), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henv hC_loc_nn)
        (pow_nonneg hh.1.le 4)
    linarith
  · rw [localTruncationDefect_apply, show TauCeti.flowOfLipschitz L hLip τ (y t) = y (t + τ) from by
      dsimp only [y]; rw [← Flow.map_add, add_comm]]
    have ht_mem : t ∈ Set.Icc 0 (max T 0) :=
      ⟨ht.1, (ht.2.trans (by linarith [hτ.1])).trans (le_max_left _ _)⟩
    have hτ_mem : τ ∈ Set.Icc 0 (max h₀ 0) := ⟨hτ.1.le, hτ.2.trans (le_max_left _ _)⟩
    have hloc_step := norm_liDuStep_sub_exact_le_of_segment hL hG hy_ode
      (K₃ := K₃') (t₀ := t) (h₀ := h₀) (h := τ) (M₅ := M₅')
      (fun s hs ↦ (hB_d3G (t, τ, s) ⟨ht_mem, hτ_mem, hs⟩).trans (le_max_left _ _))
      (fun s hs ↦ (hM₅ s ⟨ht.1.trans hs.1,
        (hs.2.trans (by linarith [ht.2])).trans (le_max_left _ _)⟩).trans (le_max_left _ _))
      hτ.1.le hτ.2
    refine hloc_step.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hτ.1.le 5))
    have hL_bd : ‖L (y t)‖ ≤ B_L' := (hB_L t ht_mem).trans (le_max_left B_L 0)
    have hG_bd : ‖G (y t)‖ ≤ B_G' := (hB_G t ht_mem).trans (le_max_left B_G 0)
    have hd2G_bd : ‖fderiv ℝ (fderiv ℝ G) (y t)‖ ≤ B_d2G' :=
      (hB_d2G t ht_mem).trans (le_max_left B_d2G 0)
    have hh₀_bd : h₀ ≤ h₀' := le_max_left h₀ 0
    dsimp only [C_loc]; gcongr

/-- **Low-precision / perturbed operator sensitivity bound** for `liDuStep`: if `G` is
`K_G`-Lipschitz (`K_G ≥ 0`), `‖LPert y₀ - L y₀‖ ≤ ε_L`, and `∀ u, ‖GPert u - G u‖ ≤ ε_G`, then
`‖liDuStep LPert GPert h y₀ - liDuStep L G h y₀‖ ≤`
`|h| * (1 + K_G * h ^ 2 / 6) * ε_L + h ^ 2 * (1 / 2 + K_G * h ^ 2 / 24) * ε_G`. -/
theorem norm_liDuStep_perturbed_sub_le {L G LPert GPert : E → E} {K_G ε_L ε_G : ℝ}
    (hK_G : 0 ≤ K_G) (hG : ∀ u v : E, ‖G u - G v‖ ≤ K_G * ‖u - v‖)
    (y₀ : E) (h : ℝ) (hε_L : ‖LPert y₀ - L y₀‖ ≤ ε_L)
    (hε_G : ∀ u : E, ‖GPert u - G u‖ ≤ ε_G) :
    ‖liDuStep LPert GPert h y₀ - liDuStep L G h y₀‖ ≤
      |h| * (1 + K_G * h ^ 2 / 6) * ε_L + h ^ 2 * (1 / 2 + K_G * h ^ 2 / 24) * ε_G := by
  let Yp := liDuStage LPert GPert h y₀; let Y := liDuStage L G h y₀
  have hY : ‖Yp - Y‖ ≤ (|h| / 2) * ε_L + (h ^ 2 / 8) * ε_G := by
    have hnorm := (show Yp - Y = (h / 2) • (LPert y₀ - L y₀) + (h ^ 2 / 8) • (GPert y₀ - G y₀) by
      simp only [Yp, Y, liDuStage_apply, smul_sub]; abel) ▸ norm_add_le _ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two,
      abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8), abs_of_nonneg (sq_nonneg h)] at hnorm
    linarith [mul_le_mul_of_nonneg_left hε_L (show 0 ≤ |h| / 2 by positivity),
      mul_le_mul_of_nonneg_left (hε_G y₀) (show 0 ≤ h ^ 2 / 8 by positivity)]
  have hGY : ‖GPert Yp - G Y‖ ≤ ε_G + K_G * ‖Yp - Y‖ :=
    ((show GPert Yp - G Y = (GPert Yp - G Yp) + (G Yp - G Y) by abel) ▸ norm_add_le _ _).trans
      (add_le_add (hε_G Yp) (hG Yp Y))
  have hstep_split : liDuStep LPert GPert h y₀ - liDuStep L G h y₀ =
      h • (LPert y₀ - L y₀) + (h ^ 2 / 6) • (GPert y₀ - G y₀) +
        (h ^ 2 / 3) • (GPert Yp - G Y) := by
    simp only [liDuStep_apply, Yp, Y, smul_add, smul_smul, smul_sub]
    rw [show h ^ 2 * (1 / 6 : ℝ) = h ^ 2 / 6 by ring, show h ^ 2 * (1 / 3 : ℝ) = h ^ 2 / 3 by ring]
    module
  have hnorm := (hstep_split ▸ norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg h)] at hnorm
  have ht1 := mul_le_mul_of_nonneg_left hε_L (abs_nonneg h)
  have ht2 := mul_le_mul_of_nonneg_left (hε_G y₀) (show 0 ≤ h ^ 2 / 6 by positivity)
  have ht3 := mul_le_mul_of_nonneg_left
    (hGY.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hY hK_G))) (show 0 ≤ h ^ 2 / 3 by
      positivity)
  linarith [show |h| * ε_L + h ^ 2 / 6 * ε_G +
      h ^ 2 / 3 * (ε_G + K_G * ((|h| / 2) * ε_L + (h ^ 2 / 8) * ε_G)) =
      |h| * (1 + K_G * h ^ 2 / 6) * ε_L + h ^ 2 * (1 / 2 + K_G * h ^ 2 / 24) * ε_G by ring]
end NonlinearBanach

/-! ### 4. Two-Interval Time-Integral Flux Reconstruction -/

section FluxReconstruction
section FluxAlgebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Point flux reconstruction `R₀(h, I_half, I_full) = h⁻¹ • (4 • I_half - I_full)` for `h ≠ 0`,
and `0` at `h = 0`. -/
noncomputable def reconstructFluxVal (h : ℝ) (Ihalf Ifull : E) : E :=
  if h = 0 then 0 else h⁻¹ • ((4 : ℝ) • Ihalf - Ifull)

/-- Definitional unfolding of `reconstructFluxVal`. -/
lemma reconstructFluxVal_def (h : ℝ) (Ihalf Ifull : E) :
    reconstructFluxVal h Ihalf Ifull = if h = 0 then 0 else h⁻¹ • ((4 : ℝ) • Ihalf - Ifull) := rfl

/-- Totalized value of `reconstructFluxVal` at `h = 0`. -/
@[simp, grind =] lemma reconstructFluxVal_zero (Ihalf Ifull : E) :
    reconstructFluxVal 0 Ihalf Ifull = 0 := by simp [reconstructFluxVal]

/-- Evaluation of `reconstructFluxVal` at nonzero step `h ≠ 0`. -/
@[simp, grind =] lemma reconstructFluxVal_of_ne_zero {h : ℝ} (hh : h ≠ 0) (Ihalf Ifull : E) :
    reconstructFluxVal h Ihalf Ifull = h⁻¹ • ((4 : ℝ) • Ihalf - Ifull) := ite_eq_right hh

/-- Flux time-derivative reconstruction
`R₁(h, I_half, I_full) = (h ^ 2)⁻¹ • (4 • I_full - 8 • I_half)` for `h ≠ 0`, and `0` at `h = 0`. -/
noncomputable def reconstructFluxDeriv (h : ℝ) (Ihalf Ifull : E) : E :=
  if h = 0 then 0 else (h ^ 2)⁻¹ • ((4 : ℝ) • Ifull - (8 : ℝ) • Ihalf)

/-- Definitional unfolding of `reconstructFluxDeriv`. -/
lemma reconstructFluxDeriv_def (h : ℝ) (Ihalf Ifull : E) :
    reconstructFluxDeriv h Ihalf Ifull =
      if h = 0 then 0 else (h ^ 2)⁻¹ • ((4 : ℝ) • Ifull - (8 : ℝ) • Ihalf) := rfl

/-- Totalized value of `reconstructFluxDeriv` at `h = 0`. -/
@[simp, grind =] lemma reconstructFluxDeriv_zero (Ihalf Ifull : E) :
    reconstructFluxDeriv 0 Ihalf Ifull = 0 := by simp [reconstructFluxDeriv]

/-- Evaluation of `reconstructFluxDeriv` at nonzero step `h ≠ 0`. -/
@[simp, grind =] lemma reconstructFluxDeriv_of_ne_zero {h : ℝ} (hh : h ≠ 0) (Ihalf Ifull : E) :
    reconstructFluxDeriv h Ihalf Ifull = (h ^ 2)⁻¹ • ((4 : ℝ) • Ifull - (8 : ℝ) • Ihalf) :=
  ite_eq_right hh

/-- Exact $2 \times 2$ linear-system equivalence for two-interval time-integral flux reconstruction:
for `h ≠ 0`, `h • F₀ + (h ^ 2 / 2) • dF₀ = Ifull ∧ (h / 2) • F₀ + (h ^ 2 / 8) • dF₀ = Ihalf`
if and only if
`F₀ = reconstructFluxVal h Ihalf Ifull ∧ dF₀ = reconstructFluxDeriv h Ihalf Ifull`. -/
theorem flux_system_iff_reconstructFlux {h : ℝ} (hh : h ≠ 0) (F₀ dF₀ Ihalf Ifull : E) :
    (h • F₀ + (h ^ 2 / 2) • dF₀ = Ifull ∧ (h / 2) • F₀ + (h ^ 2 / 8) • dF₀ = Ihalf) ↔
      (F₀ = reconstructFluxVal h Ihalf Ifull ∧ dF₀ = reconstructFluxDeriv h Ihalf Ifull) := by
  rw [reconstructFluxVal_of_ne_zero hh, reconstructFluxDeriv_of_ne_zero hh]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  constructor
  · rintro ⟨hfull, hhalf⟩
    have hF₀ : (4 : ℝ) • Ihalf - Ifull = h • F₀ := by
      rw [← hhalf, ← hfull]; simp only [smul_add, smul_smul]; module
    have hdF₀ : (4 : ℝ) • Ifull - (8 : ℝ) • Ihalf = h ^ 2 • dF₀ := by
      rw [← hhalf, ← hfull]; simp only [smul_add, smul_smul]; module
    exact ⟨by rw [hF₀, smul_smul, inv_mul_cancel₀ hh, one_smul],
      by rw [hdF₀, smul_smul, inv_mul_cancel₀ hh2, one_smul]⟩
  · rintro ⟨rfl, rfl⟩
    simp only [smul_sub, smul_smul]
    exact ⟨by rw [show h * (h⁻¹ * 4) = 4 by field_simp,
        show h ^ 2 / 2 * ((h ^ 2)⁻¹ * 4) = 2 by field_simp; ring,
        show h ^ 2 / 2 * ((h ^ 2)⁻¹ * 8) = 4 by field_simp; ring, mul_inv_cancel₀ hh]; module,
      by rw [show h / 2 * (h⁻¹ * 4) = 2 by field_simp; ring,
        show h ^ 2 / 8 * ((h ^ 2)⁻¹ * 4) = 1 / 2 by field_simp; ring,
        show h ^ 2 / 8 * ((h ^ 2)⁻¹ * 8) = 1 by field_simp,
        show h / 2 * h⁻¹ = 1 / 2 by field_simp]; module⟩
end FluxAlgebraic
section FluxAnalytic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private lemma intervalIntegral_affine (a b : E) (t₀ τ : ℝ) :
    ∫ t in t₀..(t₀ + τ), (a + (t - t₀) • b) = τ • a + (τ ^ 2 / 2) • b := by
  let P : ℝ → E := fun t ↦ (t - t₀) • a + ((t - t₀) ^ 2 / 2) • b
  have hP : ∀ t : ℝ, HasDerivAt P (a + (t - t₀) • b) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).sub_const t₀).smul_const a
    have h2 : HasDerivAt (fun s : ℝ ↦ ((s - t₀) ^ 2 / 2) • b) ((t - t₀) • b) t :=
      ((((hasDerivAt_id t).sub_const t₀).pow 2).div_const 2).congr_deriv
        (by dsimp only [id]; ring) |>.smul_const b
    simpa [P] using h1.fun_add h2
  simpa [P] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP t)
    ((by fun_prop : Continuous fun t : ℝ ↦ a + (t - t₀) • b).intervalIntegrable t₀ (t₀ + τ))

/-- **Exact affine flux reproduction**: for `F t = a + (t - t₀) • b` and `h ≠ 0`, integrating over
`t₀..(t₀ + h / 2)` and `t₀..(t₀ + h)` yields `reconstructFluxVal h I_half I_full = a = F t₀` and
`reconstructFluxDeriv h I_half I_full = b = deriv F t₀`. -/
theorem reconstructFlux_affine_eq (a b : E) (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let F : ℝ → E := fun t ↦ a + (t - t₀) • b
    let Ihalf := ∫ t in t₀..(t₀ + h / 2), F t; let Ifull := ∫ t in t₀..(t₀ + h), F t
    reconstructFluxVal h Ihalf Ifull = a ∧ reconstructFluxDeriv h Ihalf Ifull = b ∧
      F t₀ = a ∧ deriv F t₀ = b := by
  intro F Ihalf Ifull
  have hsys := (flux_system_iff_reconstructFlux hh a b Ihalf Ifull).mp
    ⟨(intervalIntegral_affine a b t₀ h).symm, by
      have ha := (intervalIntegral_affine a b t₀ (h / 2)).symm
      rwa [show (h / 2) ^ 2 / 2 = h ^ 2 / 8 by ring] at ha⟩
  exact ⟨hsys.1.symm, hsys.2.symm, by simp [F], by
    simpa [F] using ((hasDerivAt_const t₀ a).fun_add
      (((hasDerivAt_id t₀).sub_const t₀).smul_const b)).deriv⟩

omit [CompleteSpace E] in
private lemma norm_taylor1_sub_le {F : ℝ → E} {t₀ t M₂ : ℝ} (hF : ContDiff ℝ 2 F)
    (hM₂ : ∀ s ∈ Set.uIcc t₀ t, ‖iteratedDeriv 2 F s‖ ≤ M₂) :
    ‖F t - (F t₀ + (t - t₀) • deriv F t₀)‖ ≤ M₂ / 2 * |t - t₀| ^ 2 := by
  let g : ℝ → E := fun s ↦ F (t₀ + s * (t - t₀))
  have hg : ContDiff ℝ 2 g := hF.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hline_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ t₀ + r * (t - t₀)) (t - t₀) s := fun s ↦ by
    simpa using (hasDerivAt_const s t₀).fun_add ((hasDerivAt_id s).mul_const (t - t₀))
  have hg1 : ∀ s : ℝ, deriv g s = (t - t₀) • deriv F (t₀ + s * (t - t₀)) := fun s ↦
    (HasDerivAt.scomp s (hF.differentiable (by norm_num) _).hasDerivAt (hline_deriv s)).deriv
  have hg2 : ∀ s : ℝ, iteratedDeriv 2 g s = (t - t₀) ^ 2 • iteratedDeriv 2 F (t₀ + s * (t - t₀)) :=
    fun s ↦ by
      have hF' := (contDiff_succ_iff_deriv (n := (1 : ℕ)).mp hF).2.2
      have hsmul : HasDerivAt (fun r : ℝ ↦ (t - t₀) • deriv F (t₀ + r * (t - t₀)))
          ((t - t₀) • ((t - t₀) • iteratedDeriv 2 F (t₀ + s * (t - t₀)))) s := by
        simpa [iteratedDeriv_succ, iteratedDeriv_one] using
          (HasDerivAt.scomp s (hF'.differentiable (by norm_num) _).hasDerivAt
            (hline_deriv s)).fun_const_smul (t - t₀)
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv g = fun r ↦ (t - t₀) • deriv F (t₀ + r * (t - t₀)) from funext hg1,
        hsmul.deriv, smul_smul, ← sq]
  have htay := norm_sub_taylorWithinEval_le (f := g) (a := (0 : ℝ)) (b := 1)
    (C := M₂ * |t - t₀| ^ 2) (n := 1) zero_le_one hg.contDiffOn
    (fun s hs ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg.contDiffAt.of_le (by norm_num)) hs, hg2 s, norm_smul, Real.norm_eq_abs, abs_pow,
        mul_comm M₂]
      refine mul_le_mul_of_nonneg_left (hM₂ (t₀ + s * (t - t₀)) ?_) (sq_nonneg _)
      rw [Set.mem_uIcc]; rcases le_total t₀ t with ht_ge | ht_le
      · left; exact ⟨by linarith [mul_nonneg hs.1 (sub_nonneg.mpr ht_ge)],
          by nlinarith [hs.2, sub_nonneg.mpr ht_ge]⟩
      · right; exact ⟨by nlinarith [hs.2, sub_nonpos.mpr ht_le],
          by linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 (sub_nonpos.mpr ht_le)]⟩)
  rw [show taylorWithinEval g 1 (Set.Icc 0 1) 0 1 = F t₀ + (t - t₀) • deriv F t₀ by
    rw [taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg.contDiffAt.of_le (by norm_num)) (by simp), iteratedDeriv_one, hg1 0]; simp [g]] at htay
  have hf2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hbound : ‖g 1 - (F t₀ + (t - t₀) • deriv F t₀)‖ ≤ M₂ / 2 * |t - t₀| ^ 2 :=
    htay.trans_eq (by rw [hf2, sub_zero, one_pow, mul_one]; ring)
  simpa [g] using hbound

private lemma norm_integral_taylor1_error_le {F : ℝ → E} {t₀ τ M₂ : ℝ} (hF : ContDiff ℝ 2 F)
    (hM₂ : ∀ s ∈ Set.uIcc t₀ (t₀ + τ), ‖iteratedDeriv 2 F s‖ ≤ M₂) :
    ‖(∫ t in t₀..(t₀ + τ), F t) - (τ • F t₀ + (τ ^ 2 / 2) • deriv F t₀)‖ ≤
      M₂ / 6 * |τ| ^ 3 := by
  rcases eq_or_ne τ 0 with rfl | _
  · simp
  let R : ℝ → E := fun t ↦ F t - (F t₀ + (t - t₀) • deriv F t₀)
  have hR_bound : ∀ t ∈ Set.uIcc t₀ (t₀ + τ), ‖R t‖ ≤ M₂ / 2 * (t - t₀) ^ 2 := fun t ht ↦ by
    simpa [R, sq_abs] using norm_taylor1_sub_le hF
      (fun s hs ↦ hM₂ s (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht hs))
  have hR_cont : Continuous R := hF.continuous.sub (continuous_const.add
    ((continuous_id.sub continuous_const).smul continuous_const))
  have haff_cont : Continuous (fun t : ℝ ↦ F t₀ + (t - t₀) • deriv F t₀) := by fun_prop
  rw [show (∫ t in t₀..(t₀ + τ), F t) - (τ • F t₀ + (τ ^ 2 / 2) • deriv F t₀) =
      ∫ t in t₀..(t₀ + τ), R t by
    rw [← intervalIntegral_affine (F t₀) (deriv F t₀) t₀ τ,
      ← intervalIntegral.integral_sub (hF.continuous.intervalIntegrable _ _)
        (haff_cont.intervalIntegrable _ _)]]
  have hmaj_int : (∫ t in t₀..(t₀ + τ), M₂ / 2 * (t - t₀) ^ 2) = M₂ / 6 * τ ^ 3 := by
    have h2 : (∫ t in t₀..(t₀ + τ), (t - t₀) ^ 2) = ∫ u in (0 : ℝ)..τ, u ^ 2 := by
      have hsub := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) t₀
        (a := t₀) (b := t₀ + τ); simpa using hsub
    rw [intervalIntegral.integral_const_mul, h2, integral_pow 2]; ring
  rcases le_or_gt 0 τ with hτ | hτ
  · have hle : t₀ ≤ t₀ + τ := by linarith
    have hint2 : IntervalIntegrable (fun t ↦ M₂ / 2 * (t - t₀) ^ 2) volume t₀ (t₀ + τ) :=
      ((continuous_const).mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _
    exact ((intervalIntegral.norm_integral_le_integral_norm hle).trans
      (intervalIntegral.integral_mono_on hle (hR_cont.norm.intervalIntegrable _ _) hint2
        fun t ht ↦ hR_bound t (by rw [Set.uIcc_of_le hle]; exact ht))).trans_eq
      (by rw [hmaj_int, abs_of_nonneg hτ])
  · have hle : t₀ + τ ≤ t₀ := by linarith
    have hint2 : IntervalIntegrable (fun t ↦ M₂ / 2 * (t - t₀) ^ 2) volume (t₀ + τ) t₀ :=
      ((continuous_const).mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_symm (t₀ + τ) t₀, norm_neg]
    exact ((intervalIntegral.norm_integral_le_integral_norm hle).trans
      (intervalIntegral.integral_mono_on hle (hR_cont.norm.intervalIntegrable _ _) hint2
        fun t ht ↦ hR_bound t (by rw [Set.uIcc_of_ge hle]; exact ht))).trans_eq (by
      rw [← neg_neg (∫ t in (t₀ + τ)..t₀, M₂ / 2 * (t - t₀) ^ 2),
        intervalIntegral.integral_symm t₀ (t₀ + τ), hmaj_int, abs_of_neg hτ]; ring)

private lemma two_interval_taylor_bounds {F : ℝ → E} {t₀ h M₂ : ℝ}
    (hF : ContDiff ℝ 2 F) (hM₂ : ∀ s ∈ Set.uIcc t₀ (t₀ + h), ‖iteratedDeriv 2 F s‖ ≤ M₂) :
    ‖(∫ t in t₀..(t₀ + h / 2), F t) - ((h / 2) • F t₀ + ((h / 2) ^ 2 / 2) • deriv F t₀)‖ ≤
        M₂ / 48 * |h| ^ 3 ∧
      ‖(∫ t in t₀..(t₀ + h), F t) - (h • F t₀ + (h ^ 2 / 2) • deriv F t₀)‖ ≤
        M₂ / 6 * |h| ^ 3 := by
  have hsub : Set.uIcc t₀ (t₀ + h / 2) ⊆ Set.uIcc t₀ (t₀ + h) :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (by
      rw [Set.mem_uIcc]; rcases le_total 0 h with _ | _
      · left; exact ⟨by linarith, by linarith⟩
      · right; exact ⟨by linarith, by linarith⟩)
  exact ⟨(norm_integral_taylor1_error_le hF (fun s hs ↦ hM₂ s (hsub hs))).trans_eq
    (by rw [abs_div, abs_two, div_pow]; ring), norm_integral_taylor1_error_le hF hM₂⟩

/-- **Quantitative $O(h^2)$ point-flux reconstruction error bound** for `ContDiff ℝ 2 F`:
if `∀ s ∈ uIcc t₀ (t₀ + h), ‖iteratedDeriv 2 F s‖ ≤ M₂` and `h ≠ 0`, then
`‖reconstructFluxVal h I_half I_full - F t₀‖ ≤ M₂ / 4 * h ^ 2`. -/
theorem norm_reconstructFluxVal_sub_le {F : ℝ → E} {t₀ h M₂ : ℝ}
    (hF : ContDiff ℝ 2 F) (hh : h ≠ 0)
    (hM₂ : ∀ s ∈ Set.uIcc t₀ (t₀ + h), ‖iteratedDeriv 2 F s‖ ≤ M₂) :
    let Ihalf := ∫ t in t₀..(t₀ + h / 2), F t; let Ifull := ∫ t in t₀..(t₀ + h), F t
    ‖reconstructFluxVal h Ihalf Ifull - F t₀‖ ≤ M₂ / 4 * h ^ 2 := by
  intro Ihalf Ifull; obtain ⟨hE_half, hE_full⟩ := two_interval_taylor_bounds hF hM₂
  let Ehalf := Ihalf - ((h / 2) • F t₀ + ((h / 2) ^ 2 / 2) • deriv F t₀)
  let Efull := Ifull - (h • F t₀ + (h ^ 2 / 2) • deriv F t₀)
  have hlin : reconstructFluxVal h Ihalf Ifull - F t₀ = h⁻¹ • ((4 : ℝ) • Ehalf - Efull) := by
    rw [reconstructFluxVal_of_ne_zero hh]
    have hF0 : F t₀ = h⁻¹ • ((4 : ℝ) • ((h / 2) • F t₀ + ((h / 2) ^ 2 / 2) • deriv F t₀) -
        (h • F t₀ + (h ^ 2 / 2) • deriv F t₀)) := by
      have hsimp : (4 : ℝ) • ((h / 2) • F t₀ + ((h / 2) ^ 2 / 2) • deriv F t₀) -
          (h • F t₀ + (h ^ 2 / 2) • deriv F t₀) = h • F t₀ := by
        simp only [smul_add, smul_smul]; rw [show (4 : ℝ) * (h / 2) = 2 * h by ring,
          show (4 : ℝ) * ((h / 2) ^ 2 / 2) = h ^ 2 / 2 by ring]; module
      rw [hsimp, smul_smul, inv_mul_cancel₀ hh, one_smul]
    nth_rw 1 [hF0]; simp only [Ehalf, Efull, smul_sub]; module
  rw [hlin, norm_smul, Real.norm_eq_abs, abs_inv]
  have htri : ‖(4 : ℝ) • Ehalf - Efull‖ ≤ 4 * ‖Ehalf‖ + ‖Efull‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hbound := mul_le_mul_of_nonneg_left (htri.trans (add_le_add
    (mul_le_mul_of_nonneg_left hE_half (by norm_num)) hE_full)) (by positivity : 0 ≤ |h|⁻¹)
  refine hbound.trans_eq ?_; have := abs_ne_zero.mpr hh; field_simp; rw [sq_abs]; ring

/-- **Quantitative $O(|h|)$ flux time-derivative reconstruction error bound** for `ContDiff ℝ 2 F`:
if `∀ s ∈ uIcc t₀ (t₀ + h), ‖iteratedDeriv 2 F s‖ ≤ M₂` and `h ≠ 0`, then
`‖reconstructFluxDeriv h I_half I_full - deriv F t₀‖ ≤ 5 * M₂ / 6 * |h|`. -/
theorem norm_reconstructFluxDeriv_sub_le {F : ℝ → E} {t₀ h M₂ : ℝ}
    (hF : ContDiff ℝ 2 F) (hh : h ≠ 0)
    (hM₂ : ∀ s ∈ Set.uIcc t₀ (t₀ + h), ‖iteratedDeriv 2 F s‖ ≤ M₂) :
    let Ihalf := ∫ t in t₀..(t₀ + h / 2), F t; let Ifull := ∫ t in t₀..(t₀ + h), F t
    ‖reconstructFluxDeriv h Ihalf Ifull - deriv F t₀‖ ≤ 5 * M₂ / 6 * |h| := by
  intro Ihalf Ifull; obtain ⟨hE_half, hE_full⟩ := two_interval_taylor_bounds hF hM₂
  let Ehalf := Ihalf - ((h / 2) • F t₀ + ((h / 2) ^ 2 / 2) • deriv F t₀)
  let Efull := Ifull - (h • F t₀ + (h ^ 2 / 2) • deriv F t₀)
  have hlin : reconstructFluxDeriv h Ihalf Ifull - deriv F t₀ =
      (h ^ 2)⁻¹ • ((4 : ℝ) • Efull - (8 : ℝ) • Ehalf) := by
    rw [reconstructFluxDeriv_of_ne_zero hh]
    have hdF0 : deriv F t₀ = (h ^ 2)⁻¹ • ((4 : ℝ) • (h • F t₀ + (h ^ 2 / 2) • deriv F t₀) -
        (8 : ℝ) • ((h / 2) • F t₀ + ((h / 2) ^ 2 / 2) • deriv F t₀)) := by
      have hsimp : (4 : ℝ) • (h • F t₀ + (h ^ 2 / 2) • deriv F t₀) -
          (8 : ℝ) • ((h / 2) • F t₀ + ((h / 2) ^ 2 / 2) • deriv F t₀) = h ^ 2 • deriv F t₀ := by
        simp only [smul_add, smul_smul]; rw [show (4 : ℝ) * (h ^ 2 / 2) = 2 * h ^ 2 by ring,
          show (8 : ℝ) * ((h / 2) ^ 2 / 2) = h ^ 2 by ring,
          show (8 : ℝ) * (h / 2) = 4 * h by ring]; module
      rw [hsimp, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hh), one_smul]
    nth_rw 1 [hdF0]; simp only [Ehalf, Efull, smul_sub]; module
  rw [hlin, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]
  have htri : ‖(4 : ℝ) • Efull - (8 : ℝ) • Ehalf‖ ≤ 4 * ‖Efull‖ + 8 * ‖Ehalf‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hbound := mul_le_mul_of_nonneg_left (htri.trans (add_le_add
    (mul_le_mul_of_nonneg_left hE_full (by norm_num))
    (mul_le_mul_of_nonneg_left hE_half (by norm_num)))) (by positivity : 0 ≤ (|h| ^ 2)⁻¹)
  refine hbound.trans_eq ?_; have := abs_ne_zero.mpr hh; field_simp; ring

/-- Quadratic sharpness witness for two-interval flux reconstruction: integrating
`F t = (t ^ 2 / 2) • v` over `0..(h / 2)` and `0..h` yields
`reconstructFluxVal h I_half I_full = (-(h ^ 2 / 12)) • v` and
`reconstructFluxDeriv h I_half I_full = (h / 2) • v`. -/
theorem reconstructFlux_quadratic_witness (v : E) {h : ℝ} (hh : h ≠ 0) :
    let F : ℝ → E := fun t ↦ (t ^ 2 / 2) • v
    let Ihalf := ∫ t in (0 : ℝ)..(h / 2), F t; let Ifull := ∫ t in (0 : ℝ)..h, F t
    reconstructFluxVal h Ihalf Ifull = (-(h ^ 2 / 12)) • v ∧
      reconstructFluxDeriv h Ihalf Ifull = (h / 2) • v := by
  intro F Ihalf Ifull
  have hint_pow : ∀ τ : ℝ, (∫ t in (0 : ℝ)..τ, F t) = (τ ^ 3 / 6) • v := fun τ ↦ by
    dsimp only [F]; rw [intervalIntegral.integral_smul_const]; congr 1
    rw [intervalIntegral.integral_div, integral_pow 2]; ring
  rw [show Ihalf = ((h / 2) ^ 3 / 6) • v from hint_pow (h / 2),
    show Ifull = (h ^ 3 / 6) • v from hint_pow h,
    reconstructFluxVal_of_ne_zero hh, reconstructFluxDeriv_of_ne_zero hh]
  simp only [smul_smul, ← sub_smul]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  exact ⟨congrArg (· • v) (by field_simp [hh]; ring),
    congrArg (· • v) (by field_simp [hh2]; ring)⟩
end FluxAnalytic
end FluxReconstruction
end NumericalAnalysis
