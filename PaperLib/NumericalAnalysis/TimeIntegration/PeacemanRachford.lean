module

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity

/-!
# Peaceman-Rachford Alternating Direction Implicit Splitting and Relaxation

This module develops the Peaceman-Rachford alternating direction implicit (ADI) two-half-step
splitting relation on planar scalar fields, modal half-step amplification factors on rectangular
Dirichlet Fourier sine eigenmodes, non-vacuity and separation witnesses, and explicit Euler
vorticity relaxation stability and fixed-point characterizations.

## Main declarations

- `IsPeacemanRachfordADIStep`, `adiHalfStepFactor`, `isPeacemanRachfordADIStep_sineMode2D`,
  `exists_nontrivial_isPeacemanRachfordADIStep`, `not_isPeacemanRachfordADIStep_unit_mismatch`:
  Peaceman-Rachford ADI two-half-step splitting on genuine non-constant 2D sine eigenmodes.
- `explicitEulerRelaxationStep`, `explicitEulerRelaxationStep_sub_eq`,
  `explicitEulerRelaxationStep_fixedPoint_iff`, `explicitEuler_amplification_abs_le_one_iff`:
  explicit Euler vorticity relaxation update and amplification stability.
-/

@[expose] public section

section PeacemanRachfordSplitting

/-- Let $\Delta t \in \mathbb{R}$, let
$D_{xx}, D_{yy}, A, S : (\mathbb{R} \to \mathbb{R} \to \mathbb{R}) \to \mathbb{R} \to \mathbb{R}
\to \mathbb{R}$ be planar operators, let $\theta^k, \theta^*, \theta^{k+1} : \mathbb{R} \to
\mathbb{R} \to \mathbb{R}$, and let $(x, y) \in \mathbb{R}^2$. The Peaceman-Rachford ADI
two-half-step relation asserts that $\Delta t > 0$,
$(\theta^*(x, y) - \theta^k(x, y)) / (\Delta t / 2) =
D_{xx}\theta^*(x, y) + D_{yy}\theta^k(x, y) - A\theta^k(x, y) + S\theta^k(x, y)$, and
$(\theta^{k+1}(x, y) - \theta^*(x, y)) / (\Delta t / 2) =
D_{xx}\theta^*(x, y) + D_{yy}\theta^{k+1}(x, y) - A\theta^*(x, y) + S\theta^*(x, y)$. -/
def IsPeacemanRachfordADIStep (dt : ℝ) (Dxx Dyy A S : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (θk θstar θnext : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  0 < dt ∧
    (θstar x y - θk x y) / (dt / 2) = Dxx θstar x y + Dyy θk x y - A θk x y + S θk x y ∧
    (θnext x y - θstar x y) / (dt / 2) = Dxx θstar x y + Dyy θnext x y - A θstar x y + S θstar x y

/-- Definitional unfolding of `IsPeacemanRachfordADIStep`. -/
lemma isPeacemanRachfordADIStep_def (dt : ℝ) (Dxx Dyy A S : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (θk θstar θnext : ℝ → ℝ → ℝ) (x y : ℝ) :
    IsPeacemanRachfordADIStep dt Dxx Dyy A S θk θstar θnext x y =
      (0 < dt ∧
        (θstar x y - θk x y) / (dt / 2) = Dxx θstar x y + Dyy θk x y - A θk x y + S θk x y ∧
        (θnext x y - θstar x y) / (dt / 2) =
          Dxx θstar x y + Dyy θnext x y - A θstar x y + S θstar x y) := rfl

/-- Let $\Delta t \in \mathbb{R}$, let
$D_{xx}, D_{yy}, A, S : (\mathbb{R} \to \mathbb{R} \to \mathbb{R}) \to \mathbb{R} \to \mathbb{R}
\to \mathbb{R}$ be planar operators, let $\theta^k, \theta^*, \theta^{k+1} : \mathbb{R} \to
\mathbb{R} \to \mathbb{R}$, and let $(x, y) \in \mathbb{R}^2$. The Peaceman-Rachford ADI
two-half-step relation holds if and only if $\Delta t > 0$,
$(\theta^*(x, y) - \theta^k(x, y)) / (\Delta t / 2) =
D_{xx}\theta^*(x, y) + D_{yy}\theta^k(x, y) - A\theta^k(x, y) + S\theta^k(x, y)$, and
$(\theta^{k+1}(x, y) - \theta^*(x, y)) / (\Delta t / 2) =
D_{xx}\theta^*(x, y) + D_{yy}\theta^{k+1}(x, y) - A\theta^*(x, y) + S\theta^*(x, y)$. -/
@[grind =]
theorem isPeacemanRachfordADIStep_iff (dt : ℝ)
    (Dxx Dyy A S : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (θk θstar θnext : ℝ → ℝ → ℝ) (x y : ℝ) :
    IsPeacemanRachfordADIStep dt Dxx Dyy A S θk θstar θnext x y ↔
      0 < dt ∧
        (θstar x y - θk x y) / (dt / 2) = Dxx θstar x y + Dyy θk x y - A θk x y + S θk x y ∧
        (θnext x y - θstar x y) / (dt / 2) =
          Dxx θstar x y + Dyy θnext x y - A θstar x y + S θstar x y := Iff.rfl

/-- Let $\Delta t, \alpha, \beta \in \mathbb{R}$. The modal Peaceman-Rachford ADI half-step
amplification factor is
$\rho_{\Delta t}(\alpha, \beta) = (1 - (\Delta t / 2)\beta) / (1 + (\Delta t / 2)\alpha)$. -/
noncomputable def adiHalfStepFactor (dt α β : ℝ) : ℝ :=
  (1 - (dt / 2) * β) / (1 + (dt / 2) * α)

/-- Function-level unfolding of `adiHalfStepFactor`. -/
lemma adiHalfStepFactor_def (dt : ℝ) :
    adiHalfStepFactor dt = fun α β ↦ (1 - (dt / 2) * β) / (1 + (dt / 2) * α) := rfl

/-- Let $\Delta t, \alpha, \beta \in \mathbb{R}$. The modal Peaceman-Rachford ADI half-step
amplification factor evaluates to
$(1 - (\Delta t / 2)\beta) / (1 + (\Delta t / 2)\alpha)$. -/
@[grind =]
lemma adiHalfStepFactor_apply (dt α β : ℝ) :
    adiHalfStepFactor dt α β = (1 - (dt / 2) * β) / (1 + (dt / 2) * α) := rfl

/-- Let $\alpha, \beta \in \mathbb{R}$. At zero time step $\Delta t = 0$, the modal ADI half-step
amplification factor equals $1$. -/
@[simp, grind =]
theorem adiHalfStepFactor_zero_dt (α β : ℝ) : adiHalfStepFactor 0 α β = 1 := by
  simp [adiHalfStepFactor_apply]

/-- Let $\Delta t, \beta \in \mathbb{R}$. When the implicit eigenvalue vanishes ($\alpha = 0$), the
modal ADI half-step amplification factor reduces to $1 - (\Delta t / 2)\beta$. -/
@[simp, grind =]
theorem adiHalfStepFactor_zero_left (dt β : ℝ) :
    adiHalfStepFactor dt 0 β = 1 - (dt / 2) * β := by
  simp [adiHalfStepFactor_apply]

/-- Let $\Delta t > 0$, $\alpha \ge 0$, and $\beta, \Phi \in \mathbb{R}$. With
$\rho_{\Delta t}(\alpha, \beta) = (1 - (\Delta t / 2)\beta) / (1 + (\Delta t / 2)\alpha)$, the
half-step difference quotient $(\rho_{\Delta t}(\alpha, \beta)\Phi - \Phi) / (\Delta t / 2)$
equals $\rho_{\Delta t}(\alpha, \beta)(-\alpha \Phi) - \beta \Phi$. -/
lemma adiHalfStepFactor_step {dt α : ℝ} (hdt : 0 < dt) (hα : 0 ≤ α) (β Φ : ℝ) :
    (adiHalfStepFactor dt α β * Φ - Φ) / (dt / 2) =
      adiHalfStepFactor dt α β * (-(α * Φ)) - β * Φ := by
  have hdt2 : dt / 2 ≠ 0 := ne_of_gt (half_pos hdt)
  have hden : 2 + dt * α ≠ 0 := by positivity
  rw [adiHalfStepFactor_apply]
  field_simp
  ring

/-- Let $\Delta t > 0$, $L_x, L_y, x, y \in \mathbb{R}$, and $m, n \in \mathbb{N}$. For the planar
Fourier sine mode $\Phi_{m,n}(x', y') = \sin(m \pi x' / L_x)\,\sin(n \pi y' / L_y)$ with
directional eigenvalues $\alpha = (m \pi / L_x)^2$ and $\beta = (n \pi / L_y)^2$ and modal
amplification factor $\rho_{\Delta t}(\alpha, \beta) = (1 - (\Delta t / 2)\beta) / (1 +
(\Delta t / 2)\alpha)$, the states $\Phi_{m,n}$, $\rho_{\Delta t}(\alpha, \beta)\Phi_{m,n}$, and
$\rho_{\Delta t}(\alpha, \beta)\rho_{\Delta t}(\beta, \alpha)\Phi_{m,n}$ satisfy the
Peaceman-Rachford ADI two-half-step relation at $(x, y)$ for directional second derivatives
$\partial_{xx}$ and $\partial_{yy}$, self-advection $J(\Phi_{m,n}, \cdot)$, and zero source. -/
theorem isPeacemanRachfordADIStep_sineMode2D {dt : ℝ} (hdt : 0 < dt) (Lx Ly : ℝ) (m n : ℕ)
    (x y : ℝ) :
    IsPeacemanRachfordADIStep dt curriedPartialXX curriedPartialYY
      (streamJacobian (sineMode2D Lx Ly m n)) (fun _ _ _ ↦ 0)
      (sineMode2D Lx Ly m n)
      (fun x' y' ↦ adiHalfStepFactor dt ((m * Real.pi / Lx) ^ 2) ((n * Real.pi / Ly) ^ 2) *
        sineMode2D Lx Ly m n x' y')
      (fun x' y' ↦ (adiHalfStepFactor dt ((m * Real.pi / Lx) ^ 2) ((n * Real.pi / Ly) ^ 2) *
        adiHalfStepFactor dt ((n * Real.pi / Ly) ^ 2) ((m * Real.pi / Lx) ^ 2)) *
        sineMode2D Lx Ly m n x' y') x y := by
  rw [isPeacemanRachfordADIStep_iff, curriedPartialXX_const_mul, curriedPartialYY_const_mul,
    curriedPartialXX_sineMode2D, curriedPartialYY_sineMode2D, streamJacobian_const_mul_right,
    streamJacobian_self, mul_zero]
  refine ⟨hdt, ?_, ?_⟩
  · have hstep1 := adiHalfStepFactor_step hdt (sq_nonneg (m * Real.pi / Lx))
      ((n * Real.pi / Ly) ^ 2) (sineMode2D Lx Ly m n x y)
    linear_combination hstep1
  · have hstep2 := adiHalfStepFactor_step hdt (sq_nonneg (n * Real.pi / Ly))
      ((m * Real.pi / Lx) ^ 2)
      (adiHalfStepFactor dt ((m * Real.pi / Lx) ^ 2) ((n * Real.pi / Ly) ^ 2) *
        sineMode2D Lx Ly m n x y)
    linear_combination hstep2

/-- The second vertical partial derivative $\partial_{yy}$ of the fundamental planar Fourier sine
mode $\Phi_{1,1}(x, y) = \sin x\,\sin y$ on $[0, \pi]^2$ is non-zero at $(\pi / 2, \pi / 2)$. -/
theorem curriedPartialYY_sineMode2D_pi_div_two_ne_zero :
    curriedPartialYY (sineMode2D Real.pi Real.pi 1 1) (Real.pi / 2) (Real.pi / 2) ≠ 0 := by
  rw [curriedPartialYY_sineMode2D, sineMode2D_apply]
  simp [mul_div_cancel_left₀ _ Real.pi_ne_zero, Real.pi_ne_zero]

/-- For the Peaceman-Rachford intermediate state scaling the fundamental mode
$\Phi_{1,1}(x', y') = \sin x'\,\sin y'$ on $[0, \pi]^2$ by $\rho_1(1, 1)$ at time step
$\Delta t = 1$, the second horizontal partial derivative $\partial_{xx}$ is non-zero at
$(\pi / 2, \pi / 2)$. -/
theorem curriedPartialXX_adiHalfStep_sineMode2D_pi_div_two_ne_zero :
    curriedPartialXX
      (fun x' y' ↦ adiHalfStepFactor 1 ((↑(1 : ℕ) * Real.pi / Real.pi) ^ 2)
        ((↑(1 : ℕ) * Real.pi / Real.pi) ^ 2) * sineMode2D Real.pi Real.pi 1 1 x' y')
      (Real.pi / 2) (Real.pi / 2) ≠ 0 := by
  rw [curriedPartialXX_const_mul, curriedPartialXX_sineMode2D, sineMode2D_apply,
    adiHalfStepFactor_apply]
  simp only [Nat.cast_one, one_mul, div_self Real.pi_ne_zero, one_pow,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, Real.sin_pi_div_two]
  norm_num

/-- There exist planar scalar fields $\theta^k, \theta^*, \theta^{k+1} : \mathbb{R} \to \mathbb{R}
\to \mathbb{R}$ with non-vanishing second spatial partial derivatives
$\partial_{xx} \theta^*(\pi / 2, \pi / 2) \neq 0$ and
$\partial_{yy} \theta^k(\pi / 2, \pi / 2) \neq 0$ that satisfy the Peaceman-Rachford ADI
two-half-step relation at $(\pi / 2, \pi / 2)$ with time step $\Delta t = 1$, directional second
derivatives $\partial_{xx}$ and $\partial_{yy}$, Jacobian advection along
$\Phi_{1,1}(x, y) = \sin x\,\sin y$, and zero source. -/
theorem exists_nontrivial_isPeacemanRachfordADIStep :
    ∃ θk θstar θnext : ℝ → ℝ → ℝ,
      curriedPartialXX θstar (Real.pi / 2) (Real.pi / 2) ≠ 0 ∧
      curriedPartialYY θk (Real.pi / 2) (Real.pi / 2) ≠ 0 ∧
      IsPeacemanRachfordADIStep 1 curriedPartialXX curriedPartialYY
        (streamJacobian (sineMode2D Real.pi Real.pi 1 1)) (fun _ _ _ ↦ 0)
        θk θstar θnext (Real.pi / 2) (Real.pi / 2) :=
  ⟨sineMode2D Real.pi Real.pi 1 1,
    fun x' y' ↦ adiHalfStepFactor 1 ((↑(1 : ℕ) * Real.pi / Real.pi) ^ 2)
      ((↑(1 : ℕ) * Real.pi / Real.pi) ^ 2) * sineMode2D Real.pi Real.pi 1 1 x' y',
    fun x' y' ↦ (adiHalfStepFactor 1 ((↑(1 : ℕ) * Real.pi / Real.pi) ^ 2)
      ((↑(1 : ℕ) * Real.pi / Real.pi) ^ 2) *
      adiHalfStepFactor 1 ((↑(1 : ℕ) * Real.pi / Real.pi) ^ 2)
      ((↑(1 : ℕ) * Real.pi / Real.pi) ^ 2)) * sineMode2D Real.pi Real.pi 1 1 x' y',
    curriedPartialXX_adiHalfStep_sineMode2D_pi_div_two_ne_zero,
    curriedPartialYY_sineMode2D_pi_div_two_ne_zero,
    isPeacemanRachfordADIStep_sineMode2D one_pos Real.pi Real.pi 1 1 (Real.pi / 2) (Real.pi / 2)⟩

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. For time
step $\Delta t = 2$, directional second derivatives $\partial_{xx}$ and $\partial_{yy}$, Jacobian
advection $J(\psi, \cdot)$, and zero source, the constant fields $\theta^k = 0$, $\theta^* = 1$,
and $\theta^{k+1} = 1$ do not satisfy the Peaceman-Rachford ADI two-half-step relation at
$(x, y)$. -/
theorem not_isPeacemanRachfordADIStep_unit_mismatch (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    ¬ IsPeacemanRachfordADIStep 2 curriedPartialXX curriedPartialYY (streamJacobian ψ)
      (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1) x y := by
  simp only [isPeacemanRachfordADIStep_iff, curriedPartialXX_const, curriedPartialYY_const,
    streamJacobian_const_right]
  norm_num

/-- Let $\sigma, \Delta t, \omega, r_p, \theta_x \in \mathbb{R}$. The explicit Euler vorticity
relaxation step is $\omega + (\Delta t / \sigma)(r_p\,\theta_x - \omega)$. -/
noncomputable def explicitEulerRelaxationStep (σ dt ω rp dθdx : ℝ) : ℝ :=
  ω + (dt / σ) * (rp * dθdx - ω)

/-- Function-level unfolding of `explicitEulerRelaxationStep`. -/
lemma explicitEulerRelaxationStep_def (σ dt : ℝ) :
    explicitEulerRelaxationStep σ dt = fun ω rp dθdx ↦ ω + (dt / σ) * (rp * dθdx - ω) := rfl

/-- Let $\sigma, \Delta t, \omega, r_p, \theta_x \in \mathbb{R}$. The explicit Euler vorticity
relaxation step evaluates to $\omega + (\Delta t / \sigma)(r_p\,\theta_x - \omega)$. -/
@[grind =]
lemma explicitEulerRelaxationStep_apply (σ dt ω rp dθdx : ℝ) :
    explicitEulerRelaxationStep σ dt ω rp dθdx = ω + (dt / σ) * (rp * dθdx - ω) := rfl

/-- Let $\sigma, \omega, r_p, \theta_x \in \mathbb{R}$. At zero time step $\Delta t = 0$, the
explicit Euler vorticity relaxation step leaves $\omega$ unchanged. -/
@[simp, grind =]
theorem explicitEulerRelaxationStep_zero_dt (σ ω rp dθdx : ℝ) :
    explicitEulerRelaxationStep σ 0 ω rp dθdx = ω := by
  simp [explicitEulerRelaxationStep_apply]

/-- Let $\Delta t, \omega, r_p, \theta_x \in \mathbb{R}$. At $\sigma = 0$, the explicit Euler
vorticity relaxation expression evaluates algebraically to $\omega$. -/
@[simp, grind =]
theorem explicitEulerRelaxationStep_zero_sigma (dt ω rp dθdx : ℝ) :
    explicitEulerRelaxationStep 0 dt ω rp dθdx = ω := by
  simp [explicitEulerRelaxationStep_apply]

/-- Let $\sigma, \Delta t, r_p, \theta_x \in \mathbb{R}$. At the Darcy equilibrium vorticity
$\omega = r_p\,\theta_x$, the explicit Euler relaxation step equals $r_p\,\theta_x$. -/
@[simp, grind =]
theorem explicitEulerRelaxationStep_equilibrium (σ dt rp dθdx : ℝ) :
    explicitEulerRelaxationStep σ dt (rp * dθdx) rp dθdx = rp * dθdx := by
  simp [explicitEulerRelaxationStep_apply]

/-- Let $\sigma, \Delta t, \omega, r_p, \theta_x \in \mathbb{R}$. Subtracting the equilibrium
vorticity $r_p\,\theta_x$ from the explicit Euler relaxation update
$\omega + (\Delta t / \sigma)(r_p\,\theta_x - \omega)$ multiplies the relaxation error
$\omega - r_p\,\theta_x$ by the amplification factor $1 - \Delta t / \sigma$. -/
theorem explicitEulerRelaxationStep_sub_eq (σ dt ω rp dθdx : ℝ) :
    explicitEulerRelaxationStep σ dt ω rp dθdx - rp * dθdx =
      (1 - dt / σ) * (ω - rp * dθdx) := by
  rw [explicitEulerRelaxationStep_apply]
  ring

/-- Let $\sigma, \Delta t \in \mathbb{R}$ satisfy $\sigma \neq 0$ and $\Delta t \neq 0$, and let
$\omega, r_p, \theta_x \in \mathbb{R}$. The explicit Euler relaxation update satisfies
$\omega + (\Delta t / \sigma)(r_p\,\theta_x - \omega) = \omega$ if and only if
$\omega = r_p\,\theta_x$. -/
theorem explicitEulerRelaxationStep_fixedPoint_iff {σ dt : ℝ} (hσ : σ ≠ 0) (hdt : dt ≠ 0)
    (ω rp dθdx : ℝ) : explicitEulerRelaxationStep σ dt ω rp dθdx = ω ↔ ω = rp * dθdx := by
  rw [explicitEulerRelaxationStep_apply, add_eq_left, mul_eq_zero,
    or_iff_right (div_ne_zero hdt hσ), sub_eq_zero, eq_comm]

/-- Let $\sigma, \Delta t \in \mathbb{R}$ satisfy $\sigma > 0$. The explicit Euler amplification
factor satisfies $|1 - \Delta t / \sigma| \le 1$ if and only if $0 \le \Delta t$ and
$\Delta t \le 2\sigma$. -/
theorem explicitEuler_amplification_abs_le_one_iff {σ : ℝ} (hσ : 0 < σ) (dt : ℝ) :
    |1 - dt / σ| ≤ 1 ↔ 0 ≤ dt ∧ dt ≤ 2 * σ := by
  rw [abs_le, le_sub_comm, show (1 : ℝ) - -1 = 2 by norm_num, div_le_iff₀ hσ, sub_le_self_iff,
    le_div_iff₀ hσ, zero_mul, and_comm]

end PeacemanRachfordSplitting
