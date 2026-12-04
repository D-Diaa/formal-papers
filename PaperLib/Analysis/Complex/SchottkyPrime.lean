module

public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn

/-!
# Doubly-Connected Schottky–Klein Prime Function and Boundary Kernels

This module develops the Schottky–Klein prime function and its derived kernels on the concentric
annulus $D_\rho = \{\zeta \in \mathbb{C} : |\rho| < |\zeta| < 1\}$ for $|\rho| < 1$, building on
the theta product `TauCeti.qTheta` from `TauCeti.Analysis.SpecialFunctions.QPochhammer`:

1. **Concentric annulus prime functions (`Complex.annulusPrimeP`, `Complex.annulusEulerConst`,
   `Complex.annulusPrimeOmega`)**:
   the normalized product $P_\rho(\zeta) = \theta_{\rho^2}(\zeta)$, Euler constant
   $C_\rho = \prod_{n \ge 1} (1 - \rho^{2n})$, and prime function
   $\omega_\rho(\zeta, \alpha) = -(\alpha / C_\rho^2) P_\rho(\zeta / \alpha)$, together with
   specializations at $\rho = 0$, nonvanishing away from multiplicative orbits $(\rho^2)^k \alpha$,
   inversion and quasi-periodicity functional equations, antisymmetry, and conjugation symmetries.
2. **Logarithmic derivative kernel (`Complex.annulusPrimeKernel`)**:
   the series kernel $K_\rho(\zeta, \alpha)$ with pole $(1 - \zeta/\alpha)^{-1}$,
   summability, equality with $\alpha\,\partial_\alpha \omega_\rho(\zeta, \alpha) /
   \omega_\rho(\zeta, \alpha)$,
   holomorphy on the punctured annulus, simple-pole asymptotics at $\zeta = \alpha$, inversion and
   shift identities, and conjugation symmetry.
3. **Parallel slit map and leading-edge boundary kernel (`Complex.annulusParallelSlitMap`,
   `Complex.annulusBoundaryKernel`)**:
   holomorphy on the punctured annulus, constant imaginary parts of $\varphi_\rho(\zeta, \alpha)$
   and $\hat{K}_\rho(0, \alpha, \zeta)$ on the outer and inner boundary circles $|\zeta| = 1$ and
   $|\zeta| = \rho$.
4. **Unit-disc degeneration ($\rho \to 0$)**:
   convergence of $P_\rho$, $C_\rho$, $\omega_\rho$, $K_\rho$, and $\varphi_\rho$ to their
   simply-connected unit-disc limits, together with concrete witnesses.

## Main declarations

* `Complex.annulusPrimeP`, `Complex.annulusEulerConst`, `Complex.annulusPrimeOmega`,
  `Complex.annulusPrimeKernel`, `Complex.annulusParallelSlitMap`, `Complex.annulusBoundaryKernel`:
  core definitions and `_def` / `ρ = 0` simplification API.
* `Complex.annulusEulerConst_ne_zero`, `Complex.annulusPrimeP_ne_zero`,
  `Complex.annulusPrimeOmega_ne_zero`: nonvanishing away from $(\rho^2)^k \alpha$.
* `Complex.annulusPrimeP_inv`, `Complex.annulusPrimeP_sq_mul`,
  `Complex.annulusPrimeP_sq_mul_eq_inv`, `Complex.annulusPrimeOmega_swap`: functional equations and
  antisymmetry.
* `Complex.summable_annulusPrimeKernel`, `Complex.hasDerivAt_annulusPrimeOmega_right`,
  `Complex.annulusPrimeKernel_eq_mul_deriv_div`, `Complex.differentiableOn_annulusPrimeKernel`,
  `Complex.differentiableAt_annulusPrimeKernel_sub_pole`: series convergence, logarithmic derivative
  identity, holomorphy, and simple-pole asymptotics.
* `Complex.star_annulusPrimeKernel`, `Complex.annulusPrimeKernel_inv`,
  `Complex.annulusPrimeKernel_sq_mul_left`, `Complex.annulusPrimeKernel_sq_mul_right`:
  kernel symmetries and quasi-periodicity.
* `Complex.differentiableOn_annulusParallelSlitMap_annulus`,
  `Complex.annulusParallelSlitMap_im_of_norm_eq_one`,
  `Complex.annulusParallelSlitMap_im_of_norm_eq`,
  `Complex.annulusBoundaryKernel_im_of_norm_eq_one_of_norm_eq_one`,
  `Complex.annulusBoundaryKernel_im_of_norm_eq_of_norm_eq_one`,
  `Complex.annulusBoundaryKernel_im_of_norm_eq_one_of_norm_eq`,
  `Complex.annulusBoundaryKernel_im_of_norm_eq_of_norm_eq`: slit-map holomorphy and boundary
  imaginary-part constancy.
* `Complex.tendsto_annulusPrimeP`, `Complex.tendsto_annulusEulerConst`,
  `Complex.tendsto_annulusPrimeOmega`, `Complex.tendsto_annulusPrimeKernel`,
  `Complex.tendsto_annulusParallelSlitMap`: unit-disc degeneration as $\rho \to 0$.
-/

@[expose] public section

namespace Complex

open Filter Topology

section Definitions

/-- The normalized annulus theta product $P_\rho(\zeta) = \theta_{\rho^2}(\zeta)
= (1 - \zeta) \prod_{n \ge 1} (1 - \rho^{2n}\zeta)(1 - \rho^{2n}\zeta^{-1})$. -/
noncomputable def annulusPrimeP (ρ : ℝ) (ζ : ℂ) : ℂ :=
  TauCeti.qTheta ((ρ : ℂ) ^ 2) ζ

/-- The defining formula for `annulusPrimeP`. -/
theorem annulusPrimeP_def (ρ : ℝ) (ζ : ℂ) :
    annulusPrimeP ρ ζ = TauCeti.qTheta ((ρ : ℂ) ^ 2) ζ := rfl

/-- At `ρ = 0`, `annulusPrimeP 0 ζ` reduces to `1 - ζ`. -/
@[simp]
theorem annulusPrimeP_zero (ζ : ℂ) : annulusPrimeP 0 ζ = 1 - ζ := by
  simp [annulusPrimeP_def, TauCeti.qTheta_def]

/-- `annulusPrimeP ρ` vanishes at `ζ = 1`. -/
@[simp]
theorem annulusPrimeP_one (ρ : ℝ) : annulusPrimeP ρ 1 = 0 := by
  simp [annulusPrimeP_def]

/-- The annulus Euler normalization constant $C_\rho = \prod_{n \ge 1} (1 - \rho^{2n})$. -/
noncomputable def annulusEulerConst (ρ : ℝ) : ℂ :=
  ∏' n : ℕ, (1 - (ρ : ℂ) ^ (2 * (n + 1)))

/-- The defining product for `annulusEulerConst`. -/
theorem annulusEulerConst_def (ρ : ℝ) :
    annulusEulerConst ρ = ∏' n : ℕ, (1 - (ρ : ℂ) ^ (2 * (n + 1))) := rfl

/-- At `ρ = 0`, `annulusEulerConst 0` equals `1`. -/
@[simp]
theorem annulusEulerConst_zero : annulusEulerConst 0 = 1 := by
  simp [annulusEulerConst_def]

/-- The doubly-connected Schottky–Klein prime function
$\omega_\rho(\zeta, \alpha) = -(\alpha / C_\rho^2) P_\rho(\zeta / \alpha)$. -/
noncomputable def annulusPrimeOmega (ρ : ℝ) (ζ α : ℂ) : ℂ :=
  -(α / (annulusEulerConst ρ) ^ 2) * annulusPrimeP ρ (ζ / α)

/-- The defining formula for `annulusPrimeOmega`. -/
theorem annulusPrimeOmega_def (ρ : ℝ) (ζ α : ℂ) :
    annulusPrimeOmega ρ ζ α = -(α / (annulusEulerConst ρ) ^ 2) * annulusPrimeP ρ (ζ / α) := rfl

/-- At `ρ = 0` and `α ≠ 0`, `annulusPrimeOmega 0 ζ α` reduces to `ζ - α`. -/
@[simp]
theorem annulusPrimeOmega_zero {ζ α : ℂ} (hα : α ≠ 0) :
    annulusPrimeOmega 0 ζ α = ζ - α := by
  rw [annulusPrimeOmega_def, annulusEulerConst_zero, annulusPrimeP_zero]
  field_simp; ring

/-- On the diagonal `ζ = α`, `annulusPrimeOmega ρ α α` vanishes. -/
@[simp]
theorem annulusPrimeOmega_self (ρ : ℝ) (α : ℂ) : annulusPrimeOmega ρ α α = 0 := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [annulusPrimeOmega_def]
  · simp [annulusPrimeOmega_def, div_self hα]

/-- The logarithmic derivative kernel of the annulus prime function,
$K_\rho(\zeta, \alpha) = (1 - \zeta/\alpha)^{-1} + \sum_{n \ge 1} \bigl(
\frac{\rho^{2n}\zeta/\alpha}{1 - \rho^{2n}\zeta/\alpha}
- \frac{\rho^{2n}\alpha/\zeta}{1 - \rho^{2n}\alpha/\zeta}\bigr)$. -/
noncomputable def annulusPrimeKernel (ρ : ℝ) (ζ α : ℂ) : ℂ :=
  (1 - ζ / α)⁻¹ +
    ∑' n : ℕ, ((ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α) /
        (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α)) -
      (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ) /
        (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ)))

/-- The defining series formula for `annulusPrimeKernel`. -/
theorem annulusPrimeKernel_def (ρ : ℝ) (ζ α : ℂ) :
    annulusPrimeKernel ρ ζ α =
      (1 - ζ / α)⁻¹ +
        ∑' n : ℕ, ((ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α) /
            (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α)) -
          (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ) /
            (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ))) := rfl

/-- At `ρ = 0` and `α ≠ 0`, `annulusPrimeKernel 0 ζ α` reduces to `-α / (ζ - α)`. -/
@[simp]
theorem annulusPrimeKernel_zero {ζ α : ℂ} (hα : α ≠ 0) :
    annulusPrimeKernel 0 ζ α = -α / (ζ - α) := by
  have htsum : (∑' n : ℕ, ((0 : ℂ) ^ (2 * (n + 1)) * (ζ / α) /
        (1 - (0 : ℂ) ^ (2 * (n + 1)) * (ζ / α)) -
      (0 : ℂ) ^ (2 * (n + 1)) * (α / ζ) /
        (1 - (0 : ℂ) ^ (2 * (n + 1)) * (α / ζ)))) = 0 := by simp
  rw [annulusPrimeKernel_def]
  simp only [Complex.ofReal_zero]
  rw [htsum, add_zero]
  by_cases hζ : ζ = α
  · simp [hζ, div_self hα]
  · have h1 : 1 - ζ / α ≠ 0 := sub_ne_zero.2 fun h ↦ hζ ((div_eq_one_iff_eq hα).1 h.symm)
    have h2 : ζ - α ≠ 0 := sub_ne_zero.2 hζ
    field_simp; ring

/-- The doubly-connected parallel slit map
$\varphi_\rho(\zeta, \alpha) = -\alpha^{-1} K_\rho(\zeta, \alpha)
+ \overline{\alpha}^{-1} K_\rho(\zeta, \overline{\alpha}^{-1})$. -/
noncomputable def annulusParallelSlitMap (ρ : ℝ) (ζ α : ℂ) : ℂ :=
  -α⁻¹ * annulusPrimeKernel ρ ζ α +
    (starRingEnd ℂ α)⁻¹ * annulusPrimeKernel ρ ζ (starRingEnd ℂ α)⁻¹

/-- The defining formula for `annulusParallelSlitMap`. -/
theorem annulusParallelSlitMap_def (ρ : ℝ) (ζ α : ℂ) :
    annulusParallelSlitMap ρ ζ α =
      -α⁻¹ * annulusPrimeKernel ρ ζ α +
        (starRingEnd ℂ α)⁻¹ * annulusPrimeKernel ρ ζ (starRingEnd ℂ α)⁻¹ := rfl

/-- At `ρ = 0` and `α ≠ 0`, `annulusParallelSlitMap 0 ζ α` reduces to the rational map
`(ζ - α)⁻¹ + (starRingEnd ℂ α)⁻¹ / (1 - starRingEnd ℂ α * ζ)`. -/
@[simp]
theorem annulusParallelSlitMap_zero {ζ α : ℂ} (hα : α ≠ 0) :
    annulusParallelSlitMap 0 ζ α =
      (ζ - α)⁻¹ + (starRingEnd ℂ α)⁻¹ / (1 - starRingEnd ℂ α * ζ) := by
  have hαs : starRingEnd ℂ α ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hα
  have hα' : (starRingEnd ℂ α)⁻¹ ≠ 0 := inv_ne_zero hαs
  rw [annulusParallelSlitMap_def, annulusPrimeKernel_zero hα, annulusPrimeKernel_zero hα']
  have h1 : -α⁻¹ * (-α / (ζ - α)) = (ζ - α)⁻¹ := by field_simp
  have h2 : (starRingEnd ℂ α)⁻¹ * (-(starRingEnd ℂ α)⁻¹ / (ζ - (starRingEnd ℂ α)⁻¹)) =
      (starRingEnd ℂ α)⁻¹ / (1 - starRingEnd ℂ α * ζ) := by
    by_cases hζ : 1 - starRingEnd ℂ α * ζ = 0
    · have hζ' : ζ = (starRingEnd ℂ α)⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination -hζ)
      simp [hζ', mul_inv_cancel₀ hαs]
    · have hζ' : ζ - (starRingEnd ℂ α)⁻¹ ≠ 0 := fun h ↦ hζ (by
        rw [sub_eq_zero.mp h, mul_inv_cancel₀ hαs, sub_self])
      have hζ'' : starRingEnd ℂ α * ζ - 1 ≠ 0 := fun h ↦ hζ (by linear_combination -h)
      field_simp [hαs, hζ', hζ'']; ring
  rw [h1, h2]

/-- The leading-edge boundary kernel
$\hat{K}_\rho(\delta, \alpha, \zeta) = i \frac{\alpha - \delta}{\alpha} K_\rho(\zeta, \alpha)$. -/
noncomputable def annulusBoundaryKernel (ρ : ℝ) (δ α ζ : ℂ) : ℂ :=
  Complex.I * ((α - δ) / α) * annulusPrimeKernel ρ ζ α

/-- The defining formula for `annulusBoundaryKernel`. -/
theorem annulusBoundaryKernel_def (ρ : ℝ) (δ α ζ : ℂ) :
    annulusBoundaryKernel ρ δ α ζ = Complex.I * ((α - δ) / α) * annulusPrimeKernel ρ ζ α := rfl

/-- At `ρ = 0` and `α ≠ 0`, `annulusBoundaryKernel 0 δ α ζ` reduces to
`-Complex.I * (α - δ) / (ζ - α)`. -/
@[simp]
theorem annulusBoundaryKernel_zero {δ α ζ : ℂ} (hα : α ≠ 0) :
    annulusBoundaryKernel 0 δ α ζ = -Complex.I * (α - δ) / (ζ - α) := by
  rw [annulusBoundaryKernel_def, annulusPrimeKernel_zero hα]; field_simp

end Definitions

section Helpers

private lemma norm_sq_lt_one_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : ‖(ρ : ℂ) ^ 2‖ < 1 := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero

private lemma pow_two_mul_succ (ρ : ℝ) (n : ℕ) :
    ((ρ : ℂ) ^ 2) ^ (n + 1) = (ρ : ℂ) ^ (2 * (n + 1)) := (pow_mul _ _ _).symm

private lemma norm_one_sub_ge_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at h; linarith

private lemma norm_div_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖z / (1 - z)‖ ≤ 2 * ‖z‖ := by
  rw [norm_div]
  calc ‖z‖ / ‖1 - z‖ ≤ ‖z‖ / (1 / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (norm_one_sub_ge_half hz)
    _ = 2 * ‖z‖ := by ring

private lemma norm_kernelTerm_le {q w₁ w₂ : ℂ} (h1 : ‖q * w₁‖ ≤ 1 / 2) (h2 : ‖q * w₂‖ ≤ 1 / 2) :
    ‖q * w₁ / (1 - q * w₁) - q * w₂ / (1 - q * w₂)‖ ≤ 2 * ‖q‖ * (‖w₁‖ + ‖w₂‖) := by
  calc ‖q * w₁ / (1 - q * w₁) - q * w₂ / (1 - q * w₂)‖
      ≤ ‖q * w₁ / (1 - q * w₁)‖ + ‖q * w₂ / (1 - q * w₂)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖q * w₁‖ + 2 * ‖q * w₂‖ :=
        add_le_add (norm_div_one_sub_le h1) (norm_div_one_sub_le h2)
    _ = 2 * ‖q‖ * (‖w₁‖ + ‖w₂‖) := by simp only [norm_mul]; ring

private lemma summable_pow_mul_div_one_sub {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    Summable fun n : ℕ ↦ q ^ (n + 1) * w / (1 - q ^ (n + 1) * w) := by
  have ht : Tendsto (fun n : ℕ ↦ ‖q ^ (n + 1) * w‖) atTop (𝓝 0) := by
    have hq0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
      (tendsto_add_atTop_nat 1)
    simpa [norm_mul, norm_pow] using hq0.mul_const ‖w‖
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  rw [← summable_nat_add_iff N]
  refine Summable.of_norm_bounded (TauCeti.summable_norm_pow_succ_mul hq (2 * w)) fun n ↦ ?_
  have hpow : ‖q‖ ^ (n + N + 1) ≤ ‖q‖ ^ (n + 1) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  calc ‖q ^ (n + N + 1) * w / (1 - q ^ (n + N + 1) * w)‖
      ≤ 2 * ‖q ^ (n + N + 1) * w‖ := norm_div_one_sub_le (hN (n + N) (Nat.le_add_left N n))
    _ = 2 * (‖q‖ ^ (n + N + 1) * ‖w‖) := by simp [norm_pow]
    _ ≤ 2 * (‖q‖ ^ (n + 1) * ‖w‖) := by gcongr
    _ = ‖q ^ (n + 1) * (2 * w)‖ := by simp [norm_pow]; ring

private lemma kernelTerm_summable_parts {ρ : ℝ} (hρ : |ρ| < 1) (ζ α : ℂ) :
    (Summable fun n : ℕ ↦
      (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α))) ∧
    (Summable fun n : ℕ ↦
      (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ))) := by
  have hq := norm_sq_lt_one_of_abs_lt_one hρ
  exact ⟨by simpa only [pow_two_mul_succ] using summable_pow_mul_div_one_sub hq (ζ / α),
    by simpa only [pow_two_mul_succ] using summable_pow_mul_div_one_sub hq (α / ζ)⟩

private lemma ne_zpow_sq_mul_of_annulus {ρ : ℝ} (hρ : |ρ| < 1) {ζ α : ℂ}
    (hζ_lo : |ρ| < ‖ζ‖) (hζ_hi : ‖ζ‖ < 1) (hα_lo : |ρ| ≤ ‖α‖) (hα_hi : ‖α‖ ≤ 1)
    (hζα : ζ ≠ α) (k : ℤ) : ζ ≠ ((ρ : ℂ) ^ 2) ^ k * α := by
  intro hk
  have hnorm : ‖ζ‖ = (|ρ| ^ 2) ^ k * ‖α‖ := by
    rw [hk, norm_mul, norm_zpow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hk0
    have hρ₀ : ρ ≠ 0 := by
      rintro rfl
      simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Int.negSucc_eq] at hk
      rw [zero_zpow _ (by omega), zero_mul] at hk
      simp [hk] at hζ_lo
    have hρ_pos : 0 < |ρ| := abs_pos.2 hρ₀
    have h1 : 1 / |ρ| ≤ ((|ρ| ^ 2) ^ (m + 1))⁻¹ := by
      rw [one_div, inv_le_inv₀ hρ_pos (pow_pos (sq_pos_iff.2 hρ_pos.ne') _), ← pow_mul]
      exact pow_le_of_le_one hρ_pos.le hρ.le (by omega)
    have hge1 : 1 ≤ ((|ρ| ^ 2) ^ (m + 1))⁻¹ * ‖α‖ := by
      calc (1 : ℝ) = (1 / |ρ|) * |ρ| := by field_simp
        _ ≤ ((|ρ| ^ 2) ^ (m + 1))⁻¹ * ‖α‖ :=
            mul_le_mul h1 hα_lo (abs_nonneg ρ) (by positivity)
    have hnorm' : ‖ζ‖ = ((|ρ| ^ 2) ^ (m + 1))⁻¹ * ‖α‖ := by
      rw [hnorm, Int.negSucc_eq, zpow_neg, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
        zpow_natCast]
    linarith
  · exact hζα (by simpa using hk)
  · lift k to ℕ using hk0.le
    rcases k with _ | m
    · omega
    have h1 : (|ρ| ^ 2) ^ (m + 1) ≤ |ρ| ^ 2 :=
      (pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ (abs_nonneg ρ) hρ.le)
        (Nat.succ_pos m)).trans_eq (pow_one _)
    have hle : (|ρ| ^ 2) ^ ((m + 1 : ℕ) : ℤ) * ‖α‖ ≤ |ρ| := by
      rw [zpow_natCast]
      calc (|ρ| ^ 2) ^ (m + 1) * ‖α‖ ≤ |ρ| ^ 2 * 1 :=
            mul_le_mul h1 hα_hi (norm_nonneg _) (sq_nonneg _)
        _ = |ρ| * |ρ| := by ring
        _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left hρ.le (abs_nonneg _)
        _ = |ρ| := mul_one _
    linarith

end Helpers

section PrimeFunction

/-! ### Convergence, Nonvanishing, and Functional Equations of `P_ρ`, `C_ρ`, and `ω_ρ` -/

/-- For `|ρ| < 1`, the Euler product defining `annulusEulerConst ρ` is multipliable. -/
theorem multipliable_annulusEulerConst {ρ : ℝ} (hρ : |ρ| < 1) :
    Multipliable fun n : ℕ ↦ 1 - (ρ : ℂ) ^ (2 * (n + 1)) := by
  simpa only [pow_two_mul_succ, mul_one] using
    TauCeti.multipliable_one_sub_pow_mul (norm_sq_lt_one_of_abs_lt_one hρ) 1

/-- For `|ρ| < 1`, the Euler constant `annulusEulerConst ρ` is nonzero. -/
theorem annulusEulerConst_ne_zero {ρ : ℝ} (hρ : |ρ| < 1) : annulusEulerConst ρ ≠ 0 := by
  simpa only [annulusEulerConst_def, ← pow_two_mul_succ] using
    TauCeti.tprod_one_sub_pow_ne_zero (norm_sq_lt_one_of_abs_lt_one hρ)

/-- For `|ρ| < 1`, the infinite product defining `annulusPrimeP ρ ζ` is multipliable. -/
theorem multipliable_annulusPrimeP {ρ : ℝ} (hρ : |ρ| < 1) (ζ : ℂ) :
    Multipliable fun n : ℕ ↦
      (1 - (ρ : ℂ) ^ (2 * (n + 1)) * ζ) * (1 - (ρ : ℂ) ^ (2 * (n + 1)) * ζ⁻¹) := by
  simpa only [← pow_two_mul_succ] using
    TauCeti.multipliable_qTheta (norm_sq_lt_one_of_abs_lt_one hρ) ζ

/-- For `|ρ| < 1`, `annulusPrimeP ρ ζ` is nonzero whenever `ζ` is not an integer power
of `(ρ : ℂ) ^ 2`. -/
theorem annulusPrimeP_ne_zero {ρ : ℝ} (hρ : |ρ| < 1) {ζ : ℂ}
    (hζ : ∀ k : ℤ, ζ ≠ ((ρ : ℂ) ^ 2) ^ k) : annulusPrimeP ρ ζ ≠ 0 :=
  TauCeti.qTheta_ne_zero (norm_sq_lt_one_of_abs_lt_one hρ) hζ

/-- For `|ρ| < 1`, `annulusPrimeOmega ρ ζ α` is nonzero whenever `α ≠ 0` and `ζ` is not of
the form `((ρ : ℂ) ^ 2) ^ k * α`. -/
theorem annulusPrimeOmega_ne_zero {ρ : ℝ} (hρ : |ρ| < 1) {ζ α : ℂ} (hα : α ≠ 0)
    (hζα : ∀ k : ℤ, ζ ≠ ((ρ : ℂ) ^ 2) ^ k * α) : annulusPrimeOmega ρ ζ α ≠ 0 := by
  rw [annulusPrimeOmega_def]
  refine mul_ne_zero (neg_ne_zero.2 (div_ne_zero hα (pow_ne_zero 2 (annulusEulerConst_ne_zero hρ))))
    (annulusPrimeP_ne_zero hρ fun k h ↦ hζα k ((div_eq_iff hα).1 h))

/-- Inversion symmetry: `annulusPrimeP ρ ζ⁻¹ = -ζ⁻¹ * annulusPrimeP ρ ζ` for `ζ ≠ 0`. -/
theorem annulusPrimeP_inv (ρ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    annulusPrimeP ρ ζ⁻¹ = -ζ⁻¹ * annulusPrimeP ρ ζ := by
  rw [annulusPrimeP_def, annulusPrimeP_def, TauCeti.qTheta_def, TauCeti.qTheta_def]
  have hprod :
      ∏' n : ℕ, (1 - ((ρ : ℂ) ^ 2) ^ (n + 1) * ζ⁻¹) * (1 - ((ρ : ℂ) ^ 2) ^ (n + 1) * ζ⁻¹⁻¹) =
      ∏' n : ℕ, (1 - ((ρ : ℂ) ^ 2) ^ (n + 1) * ζ) * (1 - ((ρ : ℂ) ^ 2) ^ (n + 1) * ζ⁻¹) :=
    tprod_congr fun n ↦ by rw [inv_inv, mul_comm]
  rw [hprod, ← mul_assoc]
  congr 1; field_simp; ring

/-- Quasi-periodicity: `annulusPrimeP ρ ((ρ : ℂ) ^ 2 * ζ) = -ζ⁻¹ * annulusPrimeP ρ ζ`
for `ρ ≠ 0`, `|ρ| < 1`, and `ζ ≠ 0`. -/
theorem annulusPrimeP_sq_mul {ρ : ℝ} (hρ₀ : ρ ≠ 0) (hρ₁ : |ρ| < 1) {ζ : ℂ} (hζ : ζ ≠ 0) :
    annulusPrimeP ρ ((ρ : ℂ) ^ 2 * ζ) = -ζ⁻¹ * annulusPrimeP ρ ζ :=
  TauCeti.qTheta_mul_left (norm_sq_lt_one_of_abs_lt_one hρ₁)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hρ₀)) hζ

/-- Combined shift-inversion relation: `annulusPrimeP ρ ((ρ : ℂ) ^ 2 * ζ) = annulusPrimeP ρ ζ⁻¹`
for `ρ ≠ 0`, `|ρ| < 1`, and `ζ ≠ 0`. -/
theorem annulusPrimeP_sq_mul_eq_inv {ρ : ℝ} (hρ₀ : ρ ≠ 0) (hρ₁ : |ρ| < 1) {ζ : ℂ} (hζ : ζ ≠ 0) :
    annulusPrimeP ρ ((ρ : ℂ) ^ 2 * ζ) = annulusPrimeP ρ ζ⁻¹ :=
  (annulusPrimeP_sq_mul hρ₀ hρ₁ hζ).trans (annulusPrimeP_inv ρ hζ).symm

/-- Antisymmetry of the prime function: `annulusPrimeOmega ρ ζ α = -annulusPrimeOmega ρ α ζ`
for `ζ ≠ 0` and `α ≠ 0`. -/
theorem annulusPrimeOmega_swap (ρ : ℝ) {ζ α : ℂ} (hζ : ζ ≠ 0) (hα : α ≠ 0) :
    annulusPrimeOmega ρ ζ α = -annulusPrimeOmega ρ α ζ := by
  rw [annulusPrimeOmega_def, annulusPrimeOmega_def, show α / ζ = (ζ / α)⁻¹ from (inv_div ζ α).symm,
    annulusPrimeP_inv ρ (div_ne_zero hζ hα), inv_div]
  rcases eq_or_ne ((annulusEulerConst ρ) ^ 2) 0 with hc | hc
  · simp [hc]
  · field_simp

/-- For `|ρ| < 1`, `annulusPrimeP ρ` is holomorphic on `ℂ \ {0}`. -/
theorem differentiableOn_annulusPrimeP {ρ : ℝ} (hρ : |ρ| < 1) :
    DifferentiableOn ℂ (annulusPrimeP ρ) {0}ᶜ :=
  TauCeti.differentiableOn_qTheta (norm_sq_lt_one_of_abs_lt_one hρ)

/-- For `|ρ| < 1` and any `ζ : ℂ`, `α ↦ annulusPrimeOmega ρ ζ α` is holomorphic on `ℂ \ {0}`. -/
theorem differentiableOn_annulusPrimeOmega_right {ρ : ℝ} (hρ : |ρ| < 1) (ζ : ℂ) :
    DifferentiableOn ℂ (annulusPrimeOmega ρ ζ) {0}ᶜ := by
  have hd : DifferentiableOn ℂ (fun α : ℂ ↦ -(α / (annulusEulerConst ρ) ^ 2)) {0}ᶜ :=
    fun _ _ ↦ (((differentiableAt_id).div_const _).neg).differentiableWithinAt
  have hp : DifferentiableOn ℂ (fun α : ℂ ↦ annulusPrimeP ρ (ζ / α)) {0}ᶜ := by
    rcases eq_or_ne ζ 0 with rfl | hζ
    · simp [zero_div]
    · refine (differentiableOn_annulusPrimeP hρ).comp ?_ fun α hα ↦ div_ne_zero hζ hα
      exact (differentiableOn_const ζ).div differentiableOn_id fun _ h ↦ h
  exact hd.mul hp

/-- For `|ρ| < 1` and `α ≠ 0`, `ζ ↦ annulusPrimeOmega ρ ζ α` is holomorphic on `ℂ \ {0}`. -/
theorem differentiableOn_annulusPrimeOmega_left {ρ : ℝ} (hρ : |ρ| < 1) {α : ℂ} (hα : α ≠ 0) :
    DifferentiableOn ℂ (fun ζ ↦ annulusPrimeOmega ρ ζ α) {0}ᶜ :=
  ((differentiableOn_annulusPrimeP hρ).comp (differentiableOn_id.div_const α)
    fun _ hζ ↦ div_ne_zero hζ hα).const_mul _

/-- For `|ρ| < 1`, the Euler constant `annulusEulerConst ρ` is invariant under complex
conjugation. -/
theorem star_annulusEulerConst {ρ : ℝ} (hρ : |ρ| < 1) :
    star (annulusEulerConst ρ) = annulusEulerConst ρ := by
  rw [annulusEulerConst_def]
  change (starRingEnd ℂ) (∏' n : ℕ, (1 - (ρ : ℂ) ^ (2 * (n + 1)))) = _
  rw [← ((multipliable_annulusEulerConst hρ).hasProd.map (starRingEnd ℂ)
    Complex.continuous_conj).tprod_eq]
  exact tprod_congr fun n ↦ by simp

/-- For `|ρ| < 1`, complex conjugation commutes with `annulusPrimeP ρ`. -/
theorem star_annulusPrimeP {ρ : ℝ} (hρ : |ρ| < 1) (ζ : ℂ) :
    star (annulusPrimeP ρ ζ) = annulusPrimeP ρ (star ζ) := by
  rw [annulusPrimeP_def, annulusPrimeP_def, TauCeti.qTheta_def, TauCeti.qTheta_def]
  change (starRingEnd ℂ) ((1 - ζ) * ∏' n : ℕ, _) = _
  rw [map_mul, ← ((TauCeti.multipliable_qTheta (norm_sq_lt_one_of_abs_lt_one hρ) ζ).hasProd.map
    (starRingEnd ℂ) Complex.continuous_conj).tprod_eq]
  simp only [Function.comp_def, map_sub, map_one, map_mul, map_pow, map_inv₀, Complex.conj_ofReal]
  rfl

/-- For `|ρ| < 1`, complex conjugation commutes with `annulusPrimeOmega ρ`. -/
theorem star_annulusPrimeOmega {ρ : ℝ} (hρ : |ρ| < 1) (ζ α : ℂ) :
    star (annulusPrimeOmega ρ ζ α) = annulusPrimeOmega ρ (star ζ) (star α) := by
  rw [annulusPrimeOmega_def, annulusPrimeOmega_def]
  change (starRingEnd ℂ) (-(α / (annulusEulerConst ρ) ^ 2) * annulusPrimeP ρ (ζ / α)) = _
  rw [map_mul, map_neg, map_div₀, map_pow,
    show (starRingEnd ℂ) (annulusEulerConst ρ) = annulusEulerConst ρ from
      star_annulusEulerConst hρ,
    show (starRingEnd ℂ) (annulusPrimeP ρ (ζ / α)) = annulusPrimeP ρ (star ζ / star α) from
      (star_annulusPrimeP hρ (ζ / α)).trans (by rw [star_div₀])]
  rfl

end PrimeFunction

section PrimeKernel

/-! ### Series Convergence, Logarithmic Derivative Identity, Holomorphy, and Symmetries -/

/-- For `|ρ| < 1`, the infinite series in `annulusPrimeKernel ρ ζ α` is summable. -/
theorem summable_annulusPrimeKernel {ρ : ℝ} (hρ : |ρ| < 1) (ζ α : ℂ) :
    Summable fun n : ℕ ↦
      (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α)) -
      (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ)) :=
  (kernelTerm_summable_parts hρ ζ α).1.sub (kernelTerm_summable_parts hρ ζ α).2

private lemma annulusPrimeKernel_eq_add_sub {ρ : ℝ} (hρ : |ρ| < 1) (ζ α : ℂ) :
    annulusPrimeKernel ρ ζ α = (1 - ζ / α)⁻¹ +
      ((∑' n : ℕ, (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α) /
          (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α))) -
        (∑' n : ℕ, (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ) /
          (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ)))) := by
  have ⟨h1, h2⟩ := kernelTerm_summable_parts hρ ζ α
  rw [annulusPrimeKernel_def, h1.tsum_sub h2]

/-- Derivative of `α ↦ annulusPrimeOmega ρ ζ α` for `|ρ| < 1` away from `0` and poles
`((ρ : ℂ) ^ 2) ^ k * α`. -/
theorem hasDerivAt_annulusPrimeOmega_right {ρ : ℝ} (hρ : |ρ| < 1) {ζ α : ℂ}
    (hζ : ζ ≠ 0) (hα : α ≠ 0) (hζα : ∀ k : ℤ, ζ ≠ ((ρ : ℂ) ^ 2) ^ k * α) :
    HasDerivAt (annulusPrimeOmega ρ ζ)
      (annulusPrimeOmega ρ ζ α * annulusPrimeKernel ρ ζ α / α) α := by
  have hd : DifferentiableAt ℂ (annulusPrimeOmega ρ ζ) α :=
    (differentiableOn_annulusPrimeOmega_right hρ ζ).differentiableAt
      (isOpen_compl_singleton.mem_nhds hα)
  have hω : annulusPrimeOmega ρ ζ α ≠ 0 := annulusPrimeOmega_ne_zero hρ hα hζα
  suffices hK : α * logDeriv (annulusPrimeOmega ρ ζ) α = annulusPrimeKernel ρ ζ α by
    have hderiv : deriv (annulusPrimeOmega ρ ζ) α =
        annulusPrimeOmega ρ ζ α * annulusPrimeKernel ρ ζ α / α := by
      have hmul : α * deriv (annulusPrimeOmega ρ ζ) α / annulusPrimeOmega ρ ζ α =
          annulusPrimeKernel ρ ζ α := by simpa [logDeriv_apply, mul_div_assoc] using hK
      rw [← hmul]; field_simp
    exact hderiv ▸ hd.hasDerivAt
  set q : ℂ := (ρ : ℂ) ^ 2
  set C : ℂ := annulusEulerConst ρ
  have hq : ‖q‖ < 1 := norm_sq_lt_one_of_abs_lt_one hρ
  have hC : C ≠ 0 := annulusEulerConst_ne_zero hρ
  let f₀ : ℂ → ℂ := fun w ↦ (ζ - w) / C ^ 2
  let g₁ : ℕ → ℂ → ℂ := fun n w ↦ 1 - q ^ (n + 1) * (ζ / w)
  let g₂ : ℕ → ℂ → ℂ := fun n w ↦ 1 - q ^ (n + 1) * (w / ζ)
  let P₁ : ℂ → ℂ := fun w ↦ ∏' n : ℕ, g₁ n w
  let P₂ : ℂ → ℂ := fun w ↦ ∏' n : ℕ, g₂ n w
  have hev : annulusPrimeOmega ρ ζ =ᶠ[𝓝 α] fun w ↦ f₀ w * (P₁ w * P₂ w) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hα] with w hw
    rw [annulusPrimeOmega_def, annulusPrimeP_def, TauCeti.qTheta_eq_mul_tprod_mul_tprod hq]
    have hinv : (ζ / w)⁻¹ = w / ζ := inv_div ζ w
    have hw0 : w ≠ 0 := hw
    simp only [f₀, P₁, P₂, g₁, g₂, hinv, C]
    field_simp [hw0]; ring
  have hlog_eq : logDeriv (annulusPrimeOmega ρ ζ) α =
      logDeriv (fun w ↦ f₀ w * (P₁ w * P₂ w)) α := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hg₁_ne : ∀ n : ℕ, g₁ n α ≠ 0 := fun n h ↦ hζα (-(n + 1 : ℕ)) (by
    have h' : q ^ (n + 1) * (ζ / α) = 1 := (sub_eq_zero.1 h).symm
    have hq0 : q ^ (n + 1) ≠ 0 := fun hz ↦ by simp [hz] at h'
    rw [zpow_neg, zpow_natCast]; field_simp at h' ⊢; exact h')
  have hg₂_ne : ∀ n : ℕ, g₂ n α ≠ 0 := fun n h ↦ hζα (n + 1 : ℕ) (by
    have h' : q ^ (n + 1) * (α / ζ) = 1 := (sub_eq_zero.1 h).symm
    rw [zpow_natCast]; field_simp at h' ⊢; exact h'.symm)
  have hP₁_ne : P₁ α ≠ 0 := TauCeti.tprod_one_sub_pow_mul_ne_zero hq hg₁_ne
  have hP₂_ne : P₂ α ≠ 0 := TauCeti.tprod_one_sub_pow_mul_ne_zero hq hg₂_ne
  have hf₀_ne : f₀ α ≠ 0 := div_ne_zero (sub_ne_zero.2 fun h ↦ hζα 0 (by simpa using h))
    (pow_ne_zero 2 hC)
  have hd_f₀ : DifferentiableAt ℂ f₀ α :=
    ((differentiableAt_const ζ).sub differentiableAt_id).div_const _
  have hd_g₁ : ∀ n : ℕ, DifferentiableOn ℂ (g₁ n) {0}ᶜ := fun n ↦
    (differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const (q ^ (n + 1))).mul
      ((differentiableOn_const ζ).div differentiableOn_id fun _ h ↦ h))
  have hd_g₂ : ∀ n : ℕ, DifferentiableOn ℂ (g₂ n) {0}ᶜ := fun n _ _ ↦
    (((differentiableAt_id.div_const ζ).const_mul (q ^ (n + 1))).const_sub 1).differentiableWithinAt
  have hloc₁ : HasProdLocallyUniformlyOn g₁ P₁ {0}ᶜ :=
    TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul isOpen_compl_singleton
      continuousOn_const (fun _ _ ↦ hq) (continuousOn_const.div continuousOn_id fun _ h ↦ h)
  have hloc₂ : HasProdLocallyUniformlyOn g₂ P₂ {0}ᶜ :=
    TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul isOpen_compl_singleton
      continuousOn_const (fun _ _ ↦ hq) (continuousOn_id.div_const ζ)
  have hd_P₁ : DifferentiableAt ℂ P₁ α :=
    (TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
      (differentiableOn_const (𝕜 := ℂ) q) (fun _ _ ↦ hq)
      ((differentiableOn_const (𝕜 := ℂ) ζ).div (differentiableOn_id (𝕜 := ℂ))
        fun _ h ↦ h)).differentiableAt (isOpen_compl_singleton.mem_nhds hα)
  have hd_P₂ : DifferentiableAt ℂ P₂ α :=
    (TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
      (differentiableOn_const (𝕜 := ℂ) q) (fun _ _ ↦ hq)
      ((differentiableOn_id (𝕜 := ℂ)).div_const ζ)).differentiableAt
      (isOpen_compl_singleton.mem_nhds hα)
  have hlog_f₀ : α * logDeriv f₀ α = (1 - ζ / α)⁻¹ := by
    have hf₀_deriv : HasDerivAt f₀ (-1 / C ^ 2) α := by
      simpa using (((hasDerivAt_id α).const_sub ζ).div_const (C ^ 2))
    rw [logDeriv_apply, hf₀_deriv.deriv]; simp only [f₀]
    have hζα0 : ζ - α ≠ 0 := sub_ne_zero.2 fun h ↦ hζα 0 (by simpa using h)
    have hζα0' : α - ζ ≠ 0 := fun h ↦ hζα0 (by linear_combination -h)
    field_simp [hζα0, hζα0']; ring
  have hlog_g₁_term : ∀ n : ℕ, α * logDeriv (g₁ n) α =
      q ^ (n + 1) * (ζ / α) / (1 - q ^ (n + 1) * (ζ / α)) := fun n ↦ by
    have hg₁_deriv : HasDerivAt (g₁ n) (q ^ (n + 1) * ζ / α ^ 2) α := by
      have hdiv : HasDerivAt (fun w : ℂ ↦ ζ / w) (-ζ / α ^ 2) α := by
        convert (hasDerivAt_inv hα).const_mul ζ using 1
        · funext w; simp [div_eq_mul_inv]
        · ring
      convert (hdiv.const_mul (q ^ (n + 1))).const_sub 1 using 1; ring
    rw [logDeriv_apply, hg₁_deriv.deriv]; simp only [g₁]
    have hden := hg₁_ne n; simp only [g₁] at hden; field_simp
  have hlog_g₂_term : ∀ n : ℕ, α * logDeriv (g₂ n) α =
      -(q ^ (n + 1) * (α / ζ) / (1 - q ^ (n + 1) * (α / ζ))) := fun n ↦ by
    have hg₂_deriv : HasDerivAt (g₂ n) (-(q ^ (n + 1) / ζ)) α := by
      convert (((hasDerivAt_id α).div_const ζ).const_mul (q ^ (n + 1))).const_sub 1 using 1
      · funext w; rfl
      · ring
    rw [logDeriv_apply, hg₂_deriv.deriv]; simp only [g₂]
    have hden := hg₂_ne n; simp only [g₂] at hden; field_simp
  have hsum₁ : Summable fun n : ℕ ↦ logDeriv (g₁ n) α := by
    refine ((kernelTerm_summable_parts hρ ζ α).1.mul_left α⁻¹).congr fun n ↦ ?_
    have h := congrArg (α⁻¹ * ·) (hlog_g₁_term n)
    simp only [← mul_assoc, inv_mul_cancel₀ hα, one_mul] at h
    simpa [q, pow_two_mul_succ] using h.symm
  have hsum₂ : Summable fun n : ℕ ↦ logDeriv (g₂ n) α := by
    refine (((kernelTerm_summable_parts hρ ζ α).2.neg).mul_left α⁻¹).congr fun n ↦ ?_
    have h := congrArg (α⁻¹ * ·) (hlog_g₂_term n)
    simp only [← mul_assoc, inv_mul_cancel₀ hα, one_mul] at h
    simpa [q, pow_two_mul_succ] using h.symm
  have hlog_P₁ : logDeriv P₁ α = ∑' n : ℕ, logDeriv (g₁ n) α :=
    logDeriv_tprod_eq_tsum isOpen_compl_singleton hα hg₁_ne hd_g₁ hsum₁
      hloc₁.multipliableLocallyUniformlyOn hP₁_ne
  have hlog_P₂ : logDeriv P₂ α = ∑' n : ℕ, logDeriv (g₂ n) α :=
    logDeriv_tprod_eq_tsum isOpen_compl_singleton hα hg₂_ne hd_g₂ hsum₂
      hloc₂.multipliableLocallyUniformlyOn hP₂_ne
  rw [hlog_eq,
    logDeriv_fun_mul (f := f₀) (g := fun w ↦ P₁ w * P₂ w) α hf₀_ne
      (mul_ne_zero hP₁_ne hP₂_ne) hd_f₀ (hd_P₁.mul hd_P₂),
    logDeriv_fun_mul (f := P₁) (g := P₂) α hP₁_ne hP₂_ne hd_P₁ hd_P₂,
    mul_add, mul_add, hlog_f₀, hlog_P₁, hlog_P₂, ← tsum_mul_left, ← tsum_mul_left]
  simp_rw [hlog_g₁_term, hlog_g₂_term]
  rw [tsum_neg, annulusPrimeKernel_eq_add_sub hρ ζ α]
  simp only [q, pow_two_mul_succ]; ring

/-- Logarithmic derivative identity:
`annulusPrimeKernel ρ ζ α = α * deriv (annulusPrimeOmega ρ ζ) α / annulusPrimeOmega ρ ζ α`
for `|ρ| < 1`, `ζ ≠ 0`, `α ≠ 0`, and `ζ` outside the multiplicative orbit of `α`. -/
theorem annulusPrimeKernel_eq_mul_deriv_div {ρ : ℝ} (hρ : |ρ| < 1) {ζ α : ℂ}
    (hζ : ζ ≠ 0) (hα : α ≠ 0) (hζα : ∀ k : ℤ, ζ ≠ ((ρ : ℂ) ^ 2) ^ k * α) :
    annulusPrimeKernel ρ ζ α =
      α * deriv (annulusPrimeOmega ρ ζ) α / annulusPrimeOmega ρ ζ α := by
  have hd := hasDerivAt_annulusPrimeOmega_right hρ hζ hα hζα
  have hω := annulusPrimeOmega_ne_zero hρ hα hζα
  rw [hd.deriv]; field_simp

private theorem differentiableAt_annulusPrimeKernel_sub_pole_of_ne {ρ : ℝ} (hρ : |ρ| < 1)
    {α ζ₀ : ℂ} (hα : α ≠ 0) (hζ₀ : ζ₀ ≠ 0)
    (h1 : ∀ n : ℕ, 1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ₀ / α) ≠ 0)
    (h2 : ∀ n : ℕ, 1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ₀) ≠ 0) :
    DifferentiableAt ℂ (fun ζ ↦ annulusPrimeKernel ρ ζ α - (1 - ζ / α)⁻¹) ζ₀ := by
  set f : ℕ → ℂ → ℂ := fun n ζ ↦
    (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α)) -
    (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ))
  have hsub : (fun ζ ↦ annulusPrimeKernel ρ ζ α - (1 - ζ / α)⁻¹) = fun ζ ↦ ∑' n : ℕ, f n ζ := by
    funext ζ; simp [annulusPrimeKernel_def, f]
  rw [hsub]
  have hq : |ρ| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
  set r : ℝ := ‖ζ₀‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.2 hζ₀)
  set M : ℝ := (3 * ‖ζ₀‖ / (2 * ‖α‖)) + (2 * ‖α‖ / ‖ζ₀‖)
  have hM : 0 ≤ M := by positivity
  have ht : Tendsto (fun n : ℕ ↦ (|ρ| ^ 2) ^ (n + 1) * M) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg |ρ|) hq).comp
      (tendsto_add_atTop_nat 1)).mul_const M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have heq : (fun ζ ↦ ∑' n : ℕ, f n ζ) =
      fun ζ ↦ (∑ n ∈ Finset.range N, f n ζ) + ∑' n : ℕ, f (n + N) ζ := funext fun ζ ↦
    ((summable_annulusPrimeKernel hρ ζ α).sum_add_tsum_nat_add N).symm
  rw [heq]
  have hdfin : DifferentiableAt ℂ (fun ζ ↦ ∑ n ∈ Finset.range N, f n ζ) ζ₀ := by
    refine DifferentiableAt.fun_sum fun n _ ↦ ?_
    have hd1 : DifferentiableAt ℂ (fun ζ ↦ (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α)) ζ₀ :=
      (differentiableAt_id.div_const α).const_mul _
    have hd2 : DifferentiableAt ℂ (fun ζ ↦ (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ)) ζ₀ :=
      ((differentiableAt_inv hζ₀).const_mul α).const_mul _
    exact (hd1.div ((differentiableAt_const 1).sub hd1) (h1 n)).sub
      (hd2.div ((differentiableAt_const 1).sub hd2) (h2 n))
  have hbound : ∀ (n : ℕ) (ζ : ℂ), ζ ∈ Metric.ball ζ₀ r →
      ‖(ρ : ℂ) ^ (2 * (n + N + 1)) * (ζ / α)‖ ≤ 1 / 2 ∧
      ‖(ρ : ℂ) ^ (2 * (n + N + 1)) * (α / ζ)‖ ≤ 1 / 2 ∧
      ‖f (n + N) ζ‖ ≤ 2 * M * (|ρ| ^ 2) ^ (n + 1) := by
    intro n ζ hζ
    have hdist : dist ζ ζ₀ < r := Metric.mem_ball.1 hζ
    have hζ_hi : ‖ζ‖ ≤ 3 * ‖ζ₀‖ / 2 := by
      have hsub' : ‖ζ - ζ₀‖ < ‖ζ₀‖ / 2 := by simpa [dist_eq_norm, r] using hdist
      calc ‖ζ‖ = ‖(ζ - ζ₀) + ζ₀‖ := by ring_nf
        _ ≤ ‖ζ - ζ₀‖ + ‖ζ₀‖ := norm_add_le _ _
        _ ≤ ‖ζ₀‖ / 2 + ‖ζ₀‖ := by linarith
        _ = 3 * ‖ζ₀‖ / 2 := by ring
    have hζ_lo : ‖ζ₀‖ / 2 ≤ ‖ζ‖ := by
      have hsub' : ‖ζ₀ - ζ‖ < ‖ζ₀‖ / 2 := by simpa [dist_eq_norm, norm_sub_rev, r] using hdist
      linarith [norm_sub_norm_le ζ₀ ζ]
    have hnorm_pow : ‖(ρ : ℂ) ^ (2 * (n + N + 1))‖ = (|ρ| ^ 2) ^ (n + N + 1) := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul]
    have hdiv1 : ‖ζ / α‖ ≤ 3 * ‖ζ₀‖ / (2 * ‖α‖) := by
      rw [norm_div]
      calc ‖ζ‖ / ‖α‖ ≤ (3 * ‖ζ₀‖ / 2) / ‖α‖ := div_le_div_of_nonneg_right hζ_hi (norm_nonneg α)
        _ = 3 * ‖ζ₀‖ / (2 * ‖α‖) := by ring
    have hdiv2 : ‖α / ζ‖ ≤ 2 * ‖α‖ / ‖ζ₀‖ := by
      rw [norm_div]
      calc ‖α‖ / ‖ζ‖ ≤ ‖α‖ / (‖ζ₀‖ / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg α) (half_pos (norm_pos_iff.2 hζ₀)) hζ_lo
        _ = 2 * ‖α‖ / ‖ζ₀‖ := by ring
    have hN_le := hN (n + N) (Nat.le_add_left N n)
    have hb1 : ‖(ρ : ℂ) ^ (2 * (n + N + 1)) * (ζ / α)‖ ≤ 1 / 2 := by
      rw [norm_mul, hnorm_pow]
      have h1' : ‖ζ / α‖ ≤ M :=
        hdiv1.trans (by linarith [show (0 : ℝ) ≤ 2 * ‖α‖ / ‖ζ₀‖ by positivity])
      exact (mul_le_mul_of_nonneg_left h1' (pow_nonneg (sq_nonneg _) _)).trans hN_le
    have hb2 : ‖(ρ : ℂ) ^ (2 * (n + N + 1)) * (α / ζ)‖ ≤ 1 / 2 := by
      rw [norm_mul, hnorm_pow]
      have h2' : ‖α / ζ‖ ≤ M :=
        hdiv2.trans (by linarith [show (0 : ℝ) ≤ 3 * ‖ζ₀‖ / (2 * ‖α‖) by positivity])
      exact (mul_le_mul_of_nonneg_left h2' (pow_nonneg (sq_nonneg _) _)).trans hN_le
    refine ⟨hb1, hb2, ?_⟩
    have hpow_le : (|ρ| ^ 2) ^ (n + N + 1) ≤ (|ρ| ^ 2) ^ (n + 1) :=
      pow_le_pow_of_le_one (sq_nonneg _) hq.le (by omega)
    calc ‖f (n + N) ζ‖
        ≤ 2 * ‖(ρ : ℂ) ^ (2 * (n + N + 1))‖ * (‖ζ / α‖ + ‖α / ζ‖) :=
          norm_kernelTerm_le hb1 hb2
      _ ≤ 2 * (|ρ| ^ 2) ^ (n + N + 1) * M := by rw [hnorm_pow]; gcongr; linarith [hdiv1, hdiv2]
      _ ≤ 2 * (|ρ| ^ 2) ^ (n + 1) * M := by gcongr
      _ = 2 * M * (|ρ| ^ 2) ^ (n + 1) := by ring
  have hsu : Summable fun n : ℕ ↦ 2 * M * (|ρ| ^ 2) ^ (n + 1) :=
    ((summable_geometric_of_lt_one (sq_nonneg _) hq).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)).mul_left (2 * M)
  have hdtail : DifferentiableOn ℂ (fun ζ ↦ ∑' n : ℕ, f (n + N) ζ) (Metric.ball ζ₀ r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsu (fun n ζ hζ ↦ ?_) Metric.isOpen_ball
      (fun n ζ hζ ↦ (hbound n ζ hζ).2.2)
    have ⟨hb1, hb2, _⟩ := hbound n ζ hζ
    have hζne : ζ ≠ 0 := by
      have hsub' : ‖ζ₀ - ζ‖ < ‖ζ₀‖ / 2 := by
        simpa [dist_eq_norm, norm_sub_rev, r] using Metric.mem_ball.1 hζ
      exact norm_pos_iff.1 (by linarith [norm_sub_norm_le ζ₀ ζ, norm_pos_iff.2 hζ₀])
    have hne1 : 1 - (ρ : ℂ) ^ (2 * (n + N + 1)) * (ζ / α) ≠ 0 := fun h0 ↦ by
      have h0' : ‖(1 : ℂ) - (ρ : ℂ) ^ (2 * (n + N + 1)) * (ζ / α)‖ = 0 := by simp [h0]
      linarith [norm_one_sub_ge_half hb1]
    have hne2 : 1 - (ρ : ℂ) ^ (2 * (n + N + 1)) * (α / ζ) ≠ 0 := fun h0 ↦ by
      have h0' : ‖(1 : ℂ) - (ρ : ℂ) ^ (2 * (n + N + 1)) * (α / ζ)‖ = 0 := by simp [h0]
      linarith [norm_one_sub_ge_half hb2]
    have hd1 : DifferentiableAt ℂ (fun w ↦ (ρ : ℂ) ^ (2 * (n + N + 1)) * (w / α)) ζ :=
      (differentiableAt_id.div_const α).const_mul _
    have hd2 : DifferentiableAt ℂ (fun w ↦ (ρ : ℂ) ^ (2 * (n + N + 1)) * (α / w)) ζ :=
      ((differentiableAt_inv hζne).const_mul α).const_mul _
    exact ((hd1.div ((differentiableAt_const 1).sub hd1) hne1).sub
      (hd2.div ((differentiableAt_const 1).sub hd2) hne2)).differentiableWithinAt
  exact hdfin.add (hdtail.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))

/-- Simple-pole asymptotics (`Eq:Kasymp`): for `|ρ| < 1` and `α ≠ 0`,
`ζ ↦ annulusPrimeKernel ρ ζ α - (1 - ζ / α)⁻¹` is holomorphic at `ζ = α`. -/
theorem differentiableAt_annulusPrimeKernel_sub_pole {ρ : ℝ} (hρ : |ρ| < 1)
    {α : ℂ} (hα : α ≠ 0) :
    DifferentiableAt ℂ (fun ζ ↦ annulusPrimeKernel ρ ζ α - (1 - ζ / α)⁻¹) α := by
  have hne : ∀ n : ℕ, 1 - (ρ : ℂ) ^ (2 * (n + 1)) * 1 ≠ 0 := fun n h ↦ by
    rw [mul_one, sub_eq_zero] at h
    have hlt : ‖((ρ : ℂ) ^ 2) ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (norm_sq_lt_one_of_abs_lt_one hρ) (Nat.succ_ne_zero n)
    rw [pow_two_mul_succ, ← h, norm_one] at hlt
    exact lt_irrefl 1 hlt
  refine differentiableAt_annulusPrimeKernel_sub_pole_of_ne hρ hα hα ?_ ?_ <;>
    simpa [div_self hα] using hne

/-- For `|ρ| < 1` and `α ≠ 0`, `ζ ↦ annulusPrimeKernel ρ ζ α` is holomorphic on
`{ζ : ℂ | ζ ≠ 0 ∧ ∀ k : ℤ, ζ ≠ ((ρ : ℂ) ^ 2) ^ k * α}`. -/
theorem differentiableOn_annulusPrimeKernel {ρ : ℝ} (hρ : |ρ| < 1) {α : ℂ} (hα : α ≠ 0) :
    DifferentiableOn ℂ (fun ζ ↦ annulusPrimeKernel ρ ζ α)
      {ζ : ℂ | ζ ≠ 0 ∧ ∀ k : ℤ, ζ ≠ ((ρ : ℂ) ^ 2) ^ k * α} := by
  rintro ζ₀ ⟨hζ₀, hpole⟩
  have h1 : ∀ n : ℕ, 1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ₀ / α) ≠ 0 := fun n h ↦
    hpole (-(n + 1 : ℕ)) (by
      rw [zpow_neg, zpow_natCast]
      have h' : (ρ : ℂ) ^ (2 * (n + 1)) * (ζ₀ / α) = 1 := (sub_eq_zero.1 h).symm
      rw [← pow_two_mul_succ] at h'
      have hq0 : ((ρ : ℂ) ^ 2) ^ (n + 1) ≠ 0 := fun hz ↦ by simp [hz] at h'
      field_simp at h' ⊢; exact h')
  have h2 : ∀ n : ℕ, 1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ₀) ≠ 0 := fun n h ↦
    hpole (n + 1 : ℕ) (by
      rw [zpow_natCast]
      have h' : (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ₀) = 1 := (sub_eq_zero.1 h).symm
      rw [← pow_two_mul_succ] at h'
      field_simp at h' ⊢; exact h'.symm)
  have htail := differentiableAt_annulusPrimeKernel_sub_pole_of_ne hρ hα hζ₀ h1 h2
  have hmain : DifferentiableAt ℂ (fun ζ ↦ (1 - ζ / α)⁻¹) ζ₀ := by
    have hne : 1 - ζ₀ / α ≠ 0 := fun h ↦
      hpole 0 (by rw [zpow_zero, one_mul]; exact (div_eq_one_iff_eq hα).1 (sub_eq_zero.1 h).symm)
    exact ((differentiableAt_const 1).sub (differentiableAt_id.div_const α)).inv hne
  have hsum := hmain.add htail
  have hfn : (fun ζ ↦ (1 - ζ / α)⁻¹ + (annulusPrimeKernel ρ ζ α - (1 - ζ / α)⁻¹)) =
      fun ζ ↦ annulusPrimeKernel ρ ζ α := funext fun ζ ↦ by ring
  rw [show (fun ζ ↦ (1 - ζ / α)⁻¹) + (fun ζ ↦ annulusPrimeKernel ρ ζ α - (1 - ζ / α)⁻¹) =
      fun ζ ↦ annulusPrimeKernel ρ ζ α from hfn] at hsum
  exact hsum.differentiableWithinAt

/-- Specialization to the punctured open annulus: for `|ρ| < 1` and `|ρ| < ‖α‖ < 1`,
`ζ ↦ annulusPrimeKernel ρ ζ α` is holomorphic on `{ζ : ℂ | |ρ| < ‖ζ‖ ∧ ‖ζ‖ < 1} \ {α}`. -/
theorem differentiableOn_annulusPrimeKernel_annulus {ρ : ℝ} (hρ : |ρ| < 1) {α : ℂ}
    (hα_lo : |ρ| < ‖α‖) (hα_hi : ‖α‖ < 1) :
    DifferentiableOn ℂ (fun ζ ↦ annulusPrimeKernel ρ ζ α)
      ({ζ : ℂ | |ρ| < ‖ζ‖ ∧ ‖ζ‖ < 1} \ {α}) := by
  have hα : α ≠ 0 := norm_pos_iff.1 ((abs_nonneg ρ).trans_lt hα_lo)
  refine (differentiableOn_annulusPrimeKernel hρ hα).mono ?_
  rintro ζ ⟨⟨hζ_lo, hζ_hi⟩, hζα⟩
  exact ⟨norm_pos_iff.1 ((abs_nonneg ρ).trans_lt hζ_lo),
    ne_zpow_sq_mul_of_annulus hρ hζ_lo hζ_hi hα_lo.le hα_hi.le hζα⟩

/-- For `|ρ| < 1` and `α` on either boundary circle (`‖α‖ = 1` or `‖α‖ = |ρ|`),
`ζ ↦ annulusPrimeKernel ρ ζ α` is holomorphic on the entire open annulus
`{ζ : ℂ | |ρ| < ‖ζ‖ ∧ ‖ζ‖ < 1}`. -/
theorem differentiableOn_annulusPrimeKernel_of_mem_sphere {ρ : ℝ} (hρ : |ρ| < 1) {α : ℂ}
    (hα : ‖α‖ = 1 ∨ ‖α‖ = |ρ|) (hα₀ : α ≠ 0) :
    DifferentiableOn ℂ (fun ζ ↦ annulusPrimeKernel ρ ζ α)
      {ζ : ℂ | |ρ| < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  refine (differentiableOn_annulusPrimeKernel hρ hα₀).mono ?_
  rintro ζ ⟨hζ_lo, hζ_hi⟩
  have hα_lo : |ρ| ≤ ‖α‖ := hα.elim (fun h ↦ by linarith) (fun h ↦ h.ge)
  have hα_hi : ‖α‖ ≤ 1 := hα.elim (fun h ↦ h.le) (fun h ↦ by linarith)
  have hζα : ζ ≠ α := fun h ↦ by
    rcases hα with h1 | h2
    · exact hζ_hi.ne (h ▸ h1)
    · exact hζ_lo.ne' (h ▸ h2)
  exact ⟨norm_pos_iff.1 ((abs_nonneg ρ).trans_lt hζ_lo),
    ne_zpow_sq_mul_of_annulus hρ hζ_lo hζ_hi hα_lo hα_hi hζα⟩

/-- Conjugation symmetry of the kernel:
`star (annulusPrimeKernel ρ ζ α) = annulusPrimeKernel ρ (star ζ) (star α)` for `|ρ| < 1`. -/
theorem star_annulusPrimeKernel {ρ : ℝ} (hρ : |ρ| < 1) (ζ α : ℂ) :
    star (annulusPrimeKernel ρ ζ α) = annulusPrimeKernel ρ (star ζ) (star α) := by
  rw [annulusPrimeKernel_def, annulusPrimeKernel_def]
  change (starRingEnd ℂ) ((1 - ζ / α)⁻¹ + ∑' n : ℕ, _) = _
  rw [map_add, ← ((summable_annulusPrimeKernel hρ ζ α).hasSum.map (starRingEnd ℂ)
    Complex.continuous_conj).tsum_eq]
  simp only [Function.comp_def, map_inv₀, map_sub, map_one, map_div₀, map_mul, map_pow,
    Complex.conj_ofReal]
  rfl

/-- Inversion symmetry of the kernel:
`annulusPrimeKernel ρ ζ⁻¹ α⁻¹ = 1 - annulusPrimeKernel ρ ζ α` for `ζ ≠ 0`, `α ≠ 0`, `ζ ≠ α`. -/
theorem annulusPrimeKernel_inv (ρ : ℝ) {ζ α : ℂ} (hζ : ζ ≠ 0) (hα : α ≠ 0) (hζα : ζ ≠ α) :
    annulusPrimeKernel ρ ζ⁻¹ α⁻¹ = 1 - annulusPrimeKernel ρ ζ α := by
  rw [annulusPrimeKernel_def, annulusPrimeKernel_def]
  have hdiv : ζ⁻¹ / α⁻¹ = α / ζ := inv_div_inv ζ α
  have hdiv' : α⁻¹ / ζ⁻¹ = ζ / α := inv_div_inv α ζ
  have hsum : (∑' n : ℕ, ((ρ : ℂ) ^ (2 * (n + 1)) * (ζ⁻¹ / α⁻¹) /
        (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ⁻¹ / α⁻¹)) -
      (ρ : ℂ) ^ (2 * (n + 1)) * (α⁻¹ / ζ⁻¹) /
        (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α⁻¹ / ζ⁻¹)))) =
      -(∑' n : ℕ, ((ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α) /
          (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α)) -
        (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ) /
          (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ)))) := by
    rw [← tsum_neg]; exact tsum_congr fun n ↦ by rw [hdiv, hdiv']; ring
  have hfront : (1 - ζ⁻¹ / α⁻¹)⁻¹ = 1 - (1 - ζ / α)⁻¹ := by
    rw [hdiv]
    have h1 : 1 - ζ / α ≠ 0 := sub_ne_zero.2 fun h ↦ hζα ((div_eq_one_iff_eq hα).1 h.symm)
    have h2 : 1 - α / ζ ≠ 0 := sub_ne_zero.2 fun h ↦ hζα ((div_eq_one_iff_eq hζ).1 h.symm).symm
    field_simp; ring
  rw [hsum, hfront]; ring

/-- Left quasi-periodicity of the kernel:
`annulusPrimeKernel ρ ((ρ : ℂ) ^ 2 * ζ) α = annulusPrimeKernel ρ ζ α + 1`
for `ρ ≠ 0`, `|ρ| < 1`, `ζ ≠ 0`, `α ≠ 0`, `ζ ≠ α`, and `(ρ : ℂ) ^ 2 * ζ ≠ α`. -/
theorem annulusPrimeKernel_sq_mul_left {ρ : ℝ} (hρ₀ : ρ ≠ 0) (hρ₁ : |ρ| < 1) {ζ α : ℂ}
    (hζ : ζ ≠ 0) (hα : α ≠ 0) (hζα : ζ ≠ α) (hζq : (ρ : ℂ) ^ 2 * ζ ≠ α) :
    annulusPrimeKernel ρ ((ρ : ℂ) ^ 2 * ζ) α = annulusPrimeKernel ρ ζ α + 1 := by
  set q : ℂ := (ρ : ℂ) ^ 2
  have hq₀ : q ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hρ₀)
  set w : ℂ := ζ / α
  have hw₀ : w ≠ 0 := div_ne_zero hζ hα
  have hw₁ : w ≠ 1 := fun h ↦ hζα ((div_eq_one_iff_eq hα).1 h)
  have hqw₁ : q * w ≠ 1 := fun h ↦ hζq ((div_eq_one_iff_eq hα).1 (by
    simpa [w, mul_div_assoc] using h))
  let a : ℕ → ℂ := fun n ↦ q ^ (n + 1) * w / (1 - q ^ (n + 1) * w)
  let b : ℕ → ℂ := fun n ↦ q ^ (n + 1) * w⁻¹ / (1 - q ^ (n + 1) * w⁻¹)
  have ha : Summable a := by
    simpa [a, q, pow_two_mul_succ, w] using (kernelTerm_summable_parts hρ₁ ζ α).1
  have hdiv1 : q * ζ / α = q * w := by simp [w, mul_div_assoc]
  have hdiv2 : α / (q * ζ) = q⁻¹ * w⁻¹ := by simp only [w, inv_div]; field_simp
  have hsum1 : (∑' n : ℕ, (ρ : ℂ) ^ (2 * (n + 1)) * (q * ζ / α) /
      (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (q * ζ / α))) = ∑' n : ℕ, a (n + 1) :=
    tsum_congr fun n ↦ by
      simp only [a, ← pow_two_mul_succ, hdiv1]
      rw [show q ^ (n + 1 + 1) * w = q ^ (n + 1) * (q * w) by ring]
  have hsum2 : (∑' n : ℕ, (ρ : ℂ) ^ (2 * (n + 1)) * (α / (q * ζ)) /
      (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / (q * ζ)))) =
      w⁻¹ / (1 - w⁻¹) + ∑' n : ℕ, b n := by
    rw [(kernelTerm_summable_parts hρ₁ (q * ζ) α).2.tsum_eq_zero_add]
    refine congrArg₂ (· + ·) ?_ (tsum_congr fun n ↦ ?_)
    · simp only [← pow_two_mul_succ, hdiv2, zero_add, pow_one]
      rw [show q * (q⁻¹ * w⁻¹) = w⁻¹ by field_simp]
    · simp only [b, ← pow_two_mul_succ, hdiv2]
      rw [show q ^ (n + 1 + 1) * (q⁻¹ * w⁻¹) = q ^ (n + 1) * w⁻¹ by rw [pow_succ']; field_simp]
  have hfront : (1 - q * w)⁻¹ = 1 + a 0 := by
    simp only [a, zero_add, pow_one]
    have hne : 1 - q * w ≠ 0 := sub_ne_zero.2 hqw₁.symm
    field_simp; ring
  have hback : (1 - w)⁻¹ = -(w⁻¹ / (1 - w⁻¹)) := by
    have hne1 : 1 - w ≠ 0 := sub_ne_zero.2 hw₁.symm
    have hne2 : 1 - w⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦ hw₁ (inv_eq_one.1 h.symm)
    field_simp; ring
  rw [annulusPrimeKernel_eq_add_sub hρ₁ (q * ζ) α, annulusPrimeKernel_eq_add_sub hρ₁ ζ α,
    hsum1, hsum2, show (1 - q * ζ / α)⁻¹ = 1 + a 0 by rw [hdiv1, hfront],
    show (1 - ζ / α)⁻¹ = -(w⁻¹ / (1 - w⁻¹)) by simpa [w] using hback,
    show (∑' n : ℕ, (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α) /
        (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α))) = a 0 + ∑' n : ℕ, a (n + 1) by
      simpa [a, q, pow_two_mul_succ, w] using ha.tsum_eq_zero_add,
    show (∑' n : ℕ, (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ) /
        (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ))) = ∑' n : ℕ, b n by
      simp [b, q, pow_two_mul_succ, w, inv_div]]
  ring

/-- Right quasi-periodicity of the kernel:
`annulusPrimeKernel ρ ζ ((ρ : ℂ) ^ 2 * α) = annulusPrimeKernel ρ ζ α - 1`
for `ρ ≠ 0`, `|ρ| < 1`, `ζ ≠ 0`, `α ≠ 0`, `ζ ≠ α`, and `ζ ≠ (ρ : ℂ) ^ 2 * α`. -/
theorem annulusPrimeKernel_sq_mul_right {ρ : ℝ} (hρ₀ : ρ ≠ 0) (hρ₁ : |ρ| < 1) {ζ α : ℂ}
    (hζ : ζ ≠ 0) (hα : α ≠ 0) (hζα : ζ ≠ α) (hζq : ζ ≠ (ρ : ℂ) ^ 2 * α) :
    annulusPrimeKernel ρ ζ ((ρ : ℂ) ^ 2 * α) = annulusPrimeKernel ρ ζ α - 1 := by
  set q : ℂ := (ρ : ℂ) ^ 2
  have hq₀ : q ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hρ₀)
  have h1 : annulusPrimeKernel ρ ζ (q * α) = annulusPrimeKernel ρ (q⁻¹ * ζ) α := by
    have hd1 : ζ / (q * α) = q⁻¹ * ζ / α := by field_simp
    have hd2 : q * α / ζ = α / (q⁻¹ * ζ) := by field_simp
    simp only [annulusPrimeKernel_def, hd1, hd2]
  have hmul : q * (q⁻¹ * ζ) = ζ := by field_simp
  have h2 := annulusPrimeKernel_sq_mul_left hρ₀ hρ₁ (mul_ne_zero (inv_ne_zero hq₀) hζ) hα
    (fun h ↦ hζq (by rw [← h]; field_simp)) (by rwa [hmul])
  rw [hmul] at h2
  rw [h1]
  linear_combination -h2

end PrimeKernel

section BoundaryAndLimits

/-! ### Parallel Slit Map, Boundary Kernel, and Unit-Disc Limit (`ρ → 0`) -/

/-- On the punctured open annulus `{ζ : ℂ | |ρ| < ‖ζ‖ ∧ ‖ζ‖ < 1} \ {α}`, for `|ρ| < ‖α‖ < 1`,
`ζ ↦ annulusParallelSlitMap ρ ζ α` is holomorphic. -/
theorem differentiableOn_annulusParallelSlitMap_annulus {ρ : ℝ} (hρ : |ρ| < 1) {α : ℂ}
    (hα_lo : |ρ| < ‖α‖) (hα_hi : ‖α‖ < 1) :
    DifferentiableOn ℂ (fun ζ ↦ annulusParallelSlitMap ρ ζ α)
      ({ζ : ℂ | |ρ| < ‖ζ‖ ∧ ‖ζ‖ < 1} \ {α}) := by
  have hα : α ≠ 0 := norm_pos_iff.1 ((abs_nonneg ρ).trans_lt hα_lo)
  have hαs : starRingEnd ℂ α ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hα
  have hα' : (starRingEnd ℂ α)⁻¹ ≠ 0 := inv_ne_zero hαs
  have hd1 := differentiableOn_annulusPrimeKernel_annulus hρ hα_lo hα_hi
  have hd2 : DifferentiableOn ℂ (fun ζ ↦ annulusPrimeKernel ρ ζ (starRingEnd ℂ α)⁻¹)
      ({ζ : ℂ | |ρ| < ‖ζ‖ ∧ ‖ζ‖ < 1} \ {α}) := by
    refine (differentiableOn_annulusPrimeKernel hρ hα').mono ?_
    rintro ζ ⟨⟨hζ_lo, hζ_hi⟩, _⟩
    refine ⟨norm_pos_iff.1 ((abs_nonneg ρ).trans_lt hζ_lo), fun k hk ↦ ?_⟩
    have hnorm : ‖ζ‖ = (|ρ| ^ 2) ^ k * ‖α‖⁻¹ := by
      rw [hk, norm_mul, norm_zpow, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_conj]
    rcases le_or_gt k 0 with hk0 | hk0
    · have h1 : 1 ≤ (|ρ| ^ 2) ^ k := by
        rcases eq_or_lt_of_le hk0 with rfl | hk0'
        · simp
        · obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hk0'
          have hρ₀ : ρ ≠ 0 := by
            rintro rfl
            simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, Int.negSucc_eq] at hk
            rw [zero_zpow _ (by omega), zero_mul] at hk
            simp [hk] at hζ_lo
          rw [Int.negSucc_eq, zpow_neg, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
            zpow_natCast, one_le_inv₀ (pow_pos (sq_pos_iff.2 (abs_pos.2 hρ₀).ne') _)]
          exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (abs_nonneg ρ) hρ.le)
      have hαinv : 1 < ‖α‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.2 hα)).2 hα_hi
      have hge1 : 1 < (|ρ| ^ 2) ^ k * ‖α‖⁻¹ := by
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ < (|ρ| ^ 2) ^ k * ‖α‖⁻¹ := mul_lt_mul' h1 hαinv zero_le_one (by positivity)
      linarith
    · lift k to ℕ using hk0.le
      rcases k with _ | m
      · omega
      have h1 : (|ρ| ^ 2) ^ (m + 1) ≤ |ρ| ^ 2 :=
        (pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ (abs_nonneg ρ) hρ.le)
          (Nat.succ_pos m)).trans_eq (pow_one _)
      have hρ₀ : ρ ≠ 0 := by
        rintro rfl
        simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Nat.cast_eq_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_zpow,
          zero_mul] at hk
        simp [hk] at hζ_lo
      have hρ_pos : 0 < |ρ| := abs_pos.2 hρ₀
      have hle : (|ρ| ^ 2) ^ ((m + 1 : ℕ) : ℤ) * ‖α‖⁻¹ < |ρ| := by
        rw [zpow_natCast]
        have hlt : ‖α‖⁻¹ < |ρ|⁻¹ := inv_strictAnti₀ hρ_pos hα_lo
        calc (|ρ| ^ 2) ^ (m + 1) * ‖α‖⁻¹ ≤ |ρ| ^ 2 * ‖α‖⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (norm_nonneg _))
          _ < |ρ| ^ 2 * |ρ|⁻¹ := mul_lt_mul_of_pos_left hlt (sq_pos_iff.2 hρ_pos.ne')
          _ = |ρ| := by field_simp
      linarith
  exact (hd1.const_mul (-α⁻¹)).add (hd2.const_mul (starRingEnd ℂ α)⁻¹)

private lemma star_eq_inv_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : star ζ = ζ⁻¹ := by
  have hmul : ζ * star ζ = 1 := by
    change ζ * (starRingEnd ℂ) ζ = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp
  exact eq_inv_of_mul_eq_one_right hmul

private lemma star_eq_sq_mul_inv_of_norm_eq {ρ : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ = |ρ|)
    (hζ₀ : ζ ≠ 0) : star ζ = (ρ : ℂ) ^ 2 * ζ⁻¹ := by
  have hmul : ζ * star ζ = (ρ : ℂ) ^ 2 := by
    change ζ * (starRingEnd ℂ) ζ = (ρ : ℂ) ^ 2
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, sq_abs]; push_cast; rfl
  exact (eq_div_of_mul_eq hζ₀ (by linear_combination hmul)).trans (div_eq_mul_inv _ _)

private lemma star_annulusParallelSlitMap {ρ : ℝ} (hρ : |ρ| < 1) (ζ α : ℂ) :
    star (annulusParallelSlitMap ρ ζ α) =
      -(starRingEnd ℂ α)⁻¹ * annulusPrimeKernel ρ (star ζ) (star α) +
        α⁻¹ * annulusPrimeKernel ρ (star ζ) (star (starRingEnd ℂ α)⁻¹) := by
  rw [annulusParallelSlitMap_def]
  change (starRingEnd ℂ) (-α⁻¹ * annulusPrimeKernel ρ ζ α +
      (starRingEnd ℂ α)⁻¹ * annulusPrimeKernel ρ ζ (starRingEnd ℂ α)⁻¹) = _
  rw [map_add, map_mul, map_neg, map_inv₀, map_mul, map_inv₀, starRingEnd_self_apply]
  change -(starRingEnd ℂ α)⁻¹ * star (annulusPrimeKernel ρ ζ α) +
      α⁻¹ * star (annulusPrimeKernel ρ ζ (starRingEnd ℂ α)⁻¹) = _
  rw [star_annulusPrimeKernel hρ, star_annulusPrimeKernel hρ]

private lemma inv_im_eq_neg_conj_inv_im (α : ℂ) :
    (α⁻¹).im = -((starRingEnd ℂ α)⁻¹).im := by
  simp only [Complex.inv_im, Complex.conj_im, Complex.normSq_conj]; ring

/-- On the unit circle `‖ζ‖ = 1`, the parallel slit map has constant imaginary part
`((starRingEnd ℂ α)⁻¹).im` (equivalently `-(α⁻¹).im`) for `|ρ| < 1`, `α ≠ 0`, `ζ ≠ α`,
and `ζ ≠ (starRingEnd ℂ α)⁻¹`. -/
theorem annulusParallelSlitMap_im_of_norm_eq_one {ρ : ℝ} (hρ : |ρ| < 1) {ζ α : ℂ}
    (hζ : ‖ζ‖ = 1) (hα : α ≠ 0) (hζα : ζ ≠ α) (hζα' : ζ ≠ (starRingEnd ℂ α)⁻¹) :
    (annulusParallelSlitMap ρ ζ α).im = ((starRingEnd ℂ α)⁻¹).im := by
  have hζ₀ : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hα' : (starRingEnd ℂ α)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hα)
  have hstar_z : star (annulusParallelSlitMap ρ ζ α) =
      annulusParallelSlitMap ρ ζ α + α⁻¹ - (starRingEnd ℂ α)⁻¹ := by
    rw [star_annulusParallelSlitMap hρ, star_eq_inv_of_norm_eq_one hζ, star_inv₀,
      show star (starRingEnd ℂ α) = α from starRingEnd_self_apply α, annulusParallelSlitMap_def]
    have hK1 : annulusPrimeKernel ρ ζ⁻¹ (star α) =
        1 - annulusPrimeKernel ρ ζ (starRingEnd ℂ α)⁻¹ := by
      change annulusPrimeKernel ρ ζ⁻¹ (starRingEnd ℂ α) = _
      simpa only [inv_inv] using annulusPrimeKernel_inv ρ hζ₀ hα' hζα'
    rw [hK1, annulusPrimeKernel_inv ρ hζ₀ hα hζα]; ring
  have him : -(annulusParallelSlitMap ρ ζ α).im =
      (annulusParallelSlitMap ρ ζ α).im + (α⁻¹).im - ((starRingEnd ℂ α)⁻¹).im := by
    simpa [Complex.conj_im] using congrArg Complex.im hstar_z
  linarith [inv_im_eq_neg_conj_inv_im α]

/-- Specialization of `annulusParallelSlitMap_im_of_norm_eq_one` to `|ρ| < ‖α‖ < 1`, where all
pole conditions hold automatically. -/
theorem annulusParallelSlitMap_im_of_norm_eq_one_of_lt {ρ : ℝ} (hρ : |ρ| < 1) {ζ α : ℂ}
    (hζ : ‖ζ‖ = 1) (hα_lo : |ρ| < ‖α‖) (hα_hi : ‖α‖ < 1) :
    (annulusParallelSlitMap ρ ζ α).im = ((starRingEnd ℂ α)⁻¹).im := by
  have hα : α ≠ 0 := norm_pos_iff.1 ((abs_nonneg ρ).trans_lt hα_lo)
  have hζα' : ζ ≠ (starRingEnd ℂ α)⁻¹ := fun h ↦ by
    have h1 : 1 < ‖α‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.2 hα)).2 hα_hi
    have hnorm : ‖(starRingEnd ℂ α)⁻¹‖ = ‖α‖⁻¹ := by simp
    linarith [h ▸ hζ]
  exact annulusParallelSlitMap_im_of_norm_eq_one hρ hζ hα (fun h ↦ by linarith [h ▸ hζ]) hζα'

/-- On the inner circle `‖ζ‖ = |ρ|` (for `0 < |ρ| < 1` and `|ρ| < ‖α‖ < 1`), the parallel slit
map has constant imaginary part `2 * ((starRingEnd ℂ α)⁻¹).im`. -/
theorem annulusParallelSlitMap_im_of_norm_eq {ρ : ℝ} (hρ₀ : ρ ≠ 0) (hρ₁ : |ρ| < 1) {ζ α : ℂ}
    (hζ : ‖ζ‖ = |ρ|) (hα_lo : |ρ| < ‖α‖) (hα_hi : ‖α‖ < 1) :
    (annulusParallelSlitMap ρ ζ α).im = 2 * ((starRingEnd ℂ α)⁻¹).im := by
  have hρ_pos : 0 < |ρ| := abs_pos.2 hρ₀
  have hζ₀ : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hα : α ≠ 0 := norm_pos_iff.1 (lt_trans hρ_pos hα_lo)
  have hαs : star α ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hα
  have hα' : (starRingEnd ℂ α)⁻¹ ≠ 0 := inv_ne_zero hαs
  have hζα : ζ ≠ α := fun h ↦ by linarith [h ▸ hζ]
  have hζα' : ζ ≠ (starRingEnd ℂ α)⁻¹ := fun h ↦ by
    have h1 : 1 < ‖α‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.2 hα)).2 hα_hi
    have hnorm : ‖(starRingEnd ℂ α)⁻¹‖ = ‖α‖⁻¹ := by simp
    linarith [h ▸ hζ]
  have hnorm_qζ : ‖(ρ : ℂ) ^ 2 * ζ⁻¹‖ = |ρ| := by
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, hζ, sq]; field_simp
  have hqζ : (ρ : ℂ) ^ 2 * ζ⁻¹ ≠ star α := fun h ↦ by
    linarith [h ▸ hnorm_qζ, norm_star α]
  have hqζ' : (ρ : ℂ) ^ 2 * ζ⁻¹ ≠ α⁻¹ := fun h ↦ by
    have h1 : 1 < ‖α⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hα)).2 hα_hi
    linarith [h ▸ hnorm_qζ]
  have hstar_z : star (annulusParallelSlitMap ρ ζ α) =
      annulusParallelSlitMap ρ ζ α + 2 * α⁻¹ - 2 * (starRingEnd ℂ α)⁻¹ := by
    rw [star_annulusParallelSlitMap hρ₁, star_eq_sq_mul_inv_of_norm_eq hζ hζ₀, star_inv₀,
      show star (starRingEnd ℂ α) = α from starRingEnd_self_apply α, annulusParallelSlitMap_def]
    have hK1 : annulusPrimeKernel ρ ((ρ : ℂ) ^ 2 * ζ⁻¹) (star α) =
        2 - annulusPrimeKernel ρ ζ (starRingEnd ℂ α)⁻¹ := by
      have hs := annulusPrimeKernel_sq_mul_left hρ₀ hρ₁ (inv_ne_zero hζ₀) hαs
        (fun h ↦ hζα' (by simpa using inv_eq_iff_eq_inv.1 h)) hqζ
      have hi : annulusPrimeKernel ρ ζ⁻¹ (star α) =
          1 - annulusPrimeKernel ρ ζ (starRingEnd ℂ α)⁻¹ := by
        change annulusPrimeKernel ρ ζ⁻¹ (starRingEnd ℂ α) = _
        simpa only [inv_inv] using annulusPrimeKernel_inv ρ hζ₀ hα' hζα'
      linear_combination hs + hi
    have hK2 : annulusPrimeKernel ρ ((ρ : ℂ) ^ 2 * ζ⁻¹) α⁻¹ =
        2 - annulusPrimeKernel ρ ζ α := by
      have hs := annulusPrimeKernel_sq_mul_left hρ₀ hρ₁ (inv_ne_zero hζ₀) (inv_ne_zero hα)
        (fun h ↦ hζα (inv_inj.1 h)) hqζ'
      linear_combination hs + annulusPrimeKernel_inv ρ hζ₀ hα hζα
    rw [hK1, hK2]; ring
  have him : -(annulusParallelSlitMap ρ ζ α).im =
      (annulusParallelSlitMap ρ ζ α).im + 2 * (α⁻¹).im - 2 * ((starRingEnd ℂ α)⁻¹).im := by
    simpa [Complex.conj_im] using congrArg Complex.im hstar_z
  linarith [inv_im_eq_neg_conj_inv_im α]

private lemma boundaryKernel_zero_im {ρ : ℝ} {α ζ : ℂ} (hα : α ≠ 0) :
    (annulusBoundaryKernel ρ 0 α ζ).im = (annulusPrimeKernel ρ ζ α).re := by
  rw [annulusBoundaryKernel_def, sub_zero, div_self hα, mul_one]; simp

/-- When `α` lies on the outer circle `‖α‖ = 1` and `ζ ≠ α` lies on `‖ζ‖ = 1`, the boundary
kernel `annulusBoundaryKernel ρ 0 α ζ` has constant imaginary part `1 / 2`. -/
theorem annulusBoundaryKernel_im_of_norm_eq_one_of_norm_eq_one {ρ : ℝ} (hρ : |ρ| < 1)
    {ζ α : ℂ} (hζ : ‖ζ‖ = 1) (hα : ‖α‖ = 1) (hζα : ζ ≠ α) :
    (annulusBoundaryKernel ρ 0 α ζ).im = 1 / 2 := by
  have hζ₀ : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hα₀ : α ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [boundaryKernel_zero_im hα₀]
  have hconj : star (annulusPrimeKernel ρ ζ α) = 1 - annulusPrimeKernel ρ ζ α := by
    rw [star_annulusPrimeKernel hρ, star_eq_inv_of_norm_eq_one hζ, star_eq_inv_of_norm_eq_one hα]
    exact annulusPrimeKernel_inv ρ hζ₀ hα₀ hζα
  have hre : (annulusPrimeKernel ρ ζ α).re = 1 - (annulusPrimeKernel ρ ζ α).re := by
    simpa [Complex.conj_re] using congrArg Complex.re hconj
  linarith

/-- When `α` lies on the outer circle `‖α‖ = 1` and `ζ` lies on the inner circle `‖ζ‖ = |ρ|`
(for `0 < |ρ| < 1`), `annulusBoundaryKernel ρ 0 α ζ` has constant imaginary part `1`. -/
theorem annulusBoundaryKernel_im_of_norm_eq_of_norm_eq_one {ρ : ℝ} (hρ₀ : ρ ≠ 0) (hρ₁ : |ρ| < 1)
    {ζ α : ℂ} (hζ : ‖ζ‖ = |ρ|) (hα : ‖α‖ = 1) :
    (annulusBoundaryKernel ρ 0 α ζ).im = 1 := by
  have hρ_pos : 0 < |ρ| := abs_pos.2 hρ₀
  have hζ₀ : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hα₀ : α ≠ 0 := norm_pos_iff.1 (by linarith)
  have hζα : ζ ≠ α := fun h ↦ by linarith [h ▸ hζ]
  have hqζ : (ρ : ℂ) ^ 2 * ζ⁻¹ ≠ α⁻¹ := fun h ↦ by
    have hn : ‖(ρ : ℂ) ^ 2 * ζ⁻¹‖ = |ρ| := by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, hζ, sq]; field_simp
    have hna : ‖α⁻¹‖ = 1 := by rw [norm_inv, hα, inv_one]
    linarith [h ▸ hn]
  rw [boundaryKernel_zero_im hα₀]
  have hconj : star (annulusPrimeKernel ρ ζ α) = 2 - annulusPrimeKernel ρ ζ α := by
    rw [star_annulusPrimeKernel hρ₁, star_eq_sq_mul_inv_of_norm_eq hζ hζ₀,
      star_eq_inv_of_norm_eq_one hα]
    have hs := annulusPrimeKernel_sq_mul_left hρ₀ hρ₁ (inv_ne_zero hζ₀) (inv_ne_zero hα₀)
      (fun h ↦ hζα (inv_inj.1 h)) hqζ
    linear_combination hs + annulusPrimeKernel_inv ρ hζ₀ hα₀ hζα
  have hre : (annulusPrimeKernel ρ ζ α).re = 2 - (annulusPrimeKernel ρ ζ α).re := by
    simpa [Complex.conj_re] using congrArg Complex.re hconj
  linarith

/-- When `α` lies on the inner circle `‖α‖ = |ρ|` and `ζ` lies on the outer circle `‖ζ‖ = 1`
(for `0 < |ρ| < 1`), `annulusBoundaryKernel ρ 0 α ζ` has constant imaginary part `0`. -/
theorem annulusBoundaryKernel_im_of_norm_eq_one_of_norm_eq {ρ : ℝ} (hρ₀ : ρ ≠ 0) (hρ₁ : |ρ| < 1)
    {ζ α : ℂ} (hζ : ‖ζ‖ = 1) (hα : ‖α‖ = |ρ|) :
    (annulusBoundaryKernel ρ 0 α ζ).im = 0 := by
  have hρ_pos : 0 < |ρ| := abs_pos.2 hρ₀
  have hζ₀ : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hα₀ : α ≠ 0 := norm_pos_iff.1 (by linarith)
  have hζα : ζ ≠ α := fun h ↦ by linarith [h ▸ hζ]
  have hqα : ζ⁻¹ ≠ (ρ : ℂ) ^ 2 * α⁻¹ := fun h ↦ by
    have hn1 : ‖ζ⁻¹‖ = 1 := by rw [norm_inv, hζ, inv_one]
    have hn2 : ‖(ρ : ℂ) ^ 2 * α⁻¹‖ = |ρ| := by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, hα, sq]; field_simp
    linarith [h ▸ hn1]
  rw [boundaryKernel_zero_im hα₀]
  have hconj : star (annulusPrimeKernel ρ ζ α) = -annulusPrimeKernel ρ ζ α := by
    rw [star_annulusPrimeKernel hρ₁, star_eq_inv_of_norm_eq_one hζ,
      star_eq_sq_mul_inv_of_norm_eq hα hα₀]
    have hs := annulusPrimeKernel_sq_mul_right hρ₀ hρ₁ (inv_ne_zero hζ₀) (inv_ne_zero hα₀)
      (fun h ↦ hζα (inv_inj.1 h)) hqα
    linear_combination hs + annulusPrimeKernel_inv ρ hζ₀ hα₀ hζα
  have hre : (annulusPrimeKernel ρ ζ α).re = -(annulusPrimeKernel ρ ζ α).re := by
    simpa [Complex.conj_re] using congrArg Complex.re hconj
  linarith

/-- When both `α` and `ζ` lie on the inner circle `‖α‖ = |ρ|`, `‖ζ‖ = |ρ|` with `ζ ≠ α`
(for `0 < |ρ| < 1`), `annulusBoundaryKernel ρ 0 α ζ` has constant imaginary part `1 / 2`. -/
theorem annulusBoundaryKernel_im_of_norm_eq_of_norm_eq {ρ : ℝ} (hρ₀ : ρ ≠ 0) (hρ₁ : |ρ| < 1)
    {ζ α : ℂ} (hζ : ‖ζ‖ = |ρ|) (hα : ‖α‖ = |ρ|) (hζα : ζ ≠ α) :
    (annulusBoundaryKernel ρ 0 α ζ).im = 1 / 2 := by
  have hρ_pos : 0 < |ρ| := abs_pos.2 hρ₀
  have hζ₀ : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hα₀ : α ≠ 0 := norm_pos_iff.1 (by linarith)
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀
  rw [boundaryKernel_zero_im hα₀]
  have hconj : star (annulusPrimeKernel ρ ζ α) = 1 - annulusPrimeKernel ρ ζ α := by
    rw [star_annulusPrimeKernel hρ₁, star_eq_sq_mul_inv_of_norm_eq hζ hζ₀,
      star_eq_sq_mul_inv_of_norm_eq hα hα₀]
    have hd1 : ((ρ : ℂ) ^ 2 * ζ⁻¹) / ((ρ : ℂ) ^ 2 * α⁻¹) = ζ⁻¹ / α⁻¹ := by field_simp
    have hd2 : ((ρ : ℂ) ^ 2 * α⁻¹) / ((ρ : ℂ) ^ 2 * ζ⁻¹) = α⁻¹ / ζ⁻¹ := by field_simp
    rw [show annulusPrimeKernel ρ ((ρ : ℂ) ^ 2 * ζ⁻¹) ((ρ : ℂ) ^ 2 * α⁻¹) =
        annulusPrimeKernel ρ ζ⁻¹ α⁻¹ by simp only [annulusPrimeKernel_def, hd1, hd2]]
    exact annulusPrimeKernel_inv ρ hζ₀ hα₀ hζα
  have hre : (annulusPrimeKernel ρ ζ α).re = 1 - (annulusPrimeKernel ρ ζ α).re := by
    simpa [Complex.conj_re] using congrArg Complex.re hconj
  linarith

/-- Unit-disc limit: `annulusEulerConst ρ → 1` as `ρ → 0`. -/
theorem tendsto_annulusEulerConst : Tendsto annulusEulerConst (𝓝 (0 : ℝ)) (𝓝 1) := by
  have hq : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).pow 2
  have hlim := TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ (1 : ℂ)) hq (by simpa using hq)
  convert hlim using 2 with ρ
  simp [annulusEulerConst_def, pow_two_mul_succ]

/-- Unit-disc limit: `annulusPrimeP ρ ζ → 1 - ζ` as `ρ → 0`. -/
theorem tendsto_annulusPrimeP (ζ : ℂ) :
    Tendsto (fun ρ : ℝ ↦ annulusPrimeP ρ ζ) (𝓝 (0 : ℝ)) (𝓝 (1 - ζ)) := by
  have hq : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).pow 2
  have h1 := TauCeti.tendsto_tprod_one_sub_pow_mul hq (by simpa using hq.mul_const ζ)
  have h2 := TauCeti.tendsto_tprod_one_sub_pow_mul hq (by simpa using hq.mul_const ζ⁻¹)
  have hlim : Tendsto (fun ρ : ℝ ↦
      (1 - ζ) * ((∏' n : ℕ, (1 - ((ρ : ℂ) ^ 2) ^ (n + 1) * ζ)) *
        ∏' n : ℕ, (1 - ((ρ : ℂ) ^ 2) ^ (n + 1) * ζ⁻¹))) (𝓝 (0 : ℝ)) (𝓝 (1 - ζ)) := by
    simpa using tendsto_const_nhds.mul (h1.mul h2)
  refine hlim.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ρ hρ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hρ
  exact (TauCeti.qTheta_eq_mul_tprod_mul_tprod (norm_sq_lt_one_of_abs_lt_one hρ) ζ).symm

/-- Unit-disc limit: `annulusPrimeOmega ρ ζ α → ζ - α` as `ρ → 0` for `α ≠ 0`. -/
theorem tendsto_annulusPrimeOmega (ζ : ℂ) {α : ℂ} (hα : α ≠ 0) :
    Tendsto (fun ρ : ℝ ↦ annulusPrimeOmega ρ ζ α) (𝓝 (0 : ℝ)) (𝓝 (ζ - α)) := by
  have hlim : Tendsto (fun ρ : ℝ ↦
      -(α / (annulusEulerConst ρ) ^ 2) * annulusPrimeP ρ (ζ / α))
      (𝓝 (0 : ℝ)) (𝓝 (-(α / 1 ^ 2) * (1 - ζ / α))) :=
    ((tendsto_const_nhds.div (tendsto_annulusEulerConst.pow 2) (by norm_num)).neg).mul
      (tendsto_annulusPrimeP (ζ / α))
  rwa [show -(α / (1 : ℂ) ^ 2) * (1 - ζ / α) = ζ - α by field_simp; ring] at hlim

/-- Unit-disc limit: `annulusPrimeKernel ρ ζ α → -α / (ζ - α)` as `ρ → 0` for `α ≠ 0`. -/
theorem tendsto_annulusPrimeKernel (ζ : ℂ) {α : ℂ} (hα : α ≠ 0) :
    Tendsto (fun ρ : ℝ ↦ annulusPrimeKernel ρ ζ α) (𝓝 (0 : ℝ)) (𝓝 (-α / (ζ - α))) := by
  have hfront : (1 - ζ / α)⁻¹ = -α / (ζ - α) := by
    by_cases hζ : ζ = α
    · simp [hζ, div_self hα]
    · have h1 : 1 - ζ / α ≠ 0 := sub_ne_zero.2 fun h ↦ hζ ((div_eq_one_iff_eq hα).1 h.symm)
      have h2 : ζ - α ≠ 0 := sub_ne_zero.2 hζ
      field_simp; ring
  rw [← hfront]
  suffices htail : Tendsto (fun ρ : ℝ ↦
      ∑' n : ℕ, ((ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α) /
          (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α)) -
        (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ) /
          (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ)))) (𝓝 (0 : ℝ)) (𝓝 0) by
    simpa only [annulusPrimeKernel_def, add_zero] using tendsto_const_nhds.add htail
  set M : ℝ := ‖ζ / α‖ + ‖α / ζ‖
  have hM : 0 ≤ M := by positivity
  have hq : Tendsto (fun ρ : ℝ ↦ |ρ| ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).pow 2
  have hbound_lim : Tendsto (fun ρ : ℝ ↦ 2 * M * (|ρ| ^ 2 / (1 - |ρ| ^ 2))) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hdiv := hq.div (tendsto_const_nhds.sub hq) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa using (tendsto_const_nhds (x := 2 * M)).mul hdiv
  refine tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
  have hsmall1 : ∀ᶠ ρ : ℝ in 𝓝 0, |ρ| ^ 2 * M ≤ 1 / 2 :=
    (by simpa using hq.mul_const M : Tendsto (fun ρ : ℝ ↦ |ρ| ^ 2 * M) (𝓝 0) (𝓝 0)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hsmall2 : ∀ᶠ ρ : ℝ in 𝓝 0, |ρ| < 1 :=
    (by simpa using continuous_abs.tendsto (0 : ℝ) :
      Tendsto (fun ρ : ℝ ↦ |ρ|) (𝓝 0) (𝓝 0)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall1, hsmall2] with ρ hρM hρ1
  rw [sub_zero]
  have hq1 : |ρ| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg ρ) hρ1 two_ne_zero
  have hsum_norm : Summable fun n : ℕ ↦ 2 * M * (|ρ| ^ 2) ^ (n + 1) :=
    ((summable_geometric_of_lt_one (sq_nonneg _) hq1).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)).mul_left (2 * M)
  have hterm : ∀ n : ℕ, ‖(ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α) /
        (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α)) -
      (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ) /
        (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ))‖ ≤ 2 * M * (|ρ| ^ 2) ^ (n + 1) := fun n ↦ by
    have hpow_le : (|ρ| ^ 2) ^ (n + 1) ≤ |ρ| ^ 2 :=
      (pow_le_pow_of_le_one (sq_nonneg _) hq1.le (Nat.succ_pos n)).trans_eq (pow_one _)
    have hnorm_pow : ‖(ρ : ℂ) ^ (2 * (n + 1))‖ = (|ρ| ^ 2) ^ (n + 1) := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul]
    have hb1 : ‖(ρ : ℂ) ^ (2 * (n + 1)) * (ζ / α)‖ ≤ 1 / 2 := by
      rw [norm_mul, hnorm_pow]
      exact (mul_le_mul hpow_le (le_add_of_nonneg_right (norm_nonneg _))
        (norm_nonneg _) (sq_nonneg _)).trans hρM
    have hb2 : ‖(ρ : ℂ) ^ (2 * (n + 1)) * (α / ζ)‖ ≤ 1 / 2 := by
      rw [norm_mul, hnorm_pow]
      exact (mul_le_mul hpow_le (le_add_of_nonneg_left (norm_nonneg _))
        (norm_nonneg _) (sq_nonneg _)).trans hρM
    calc _ ≤ 2 * ‖(ρ : ℂ) ^ (2 * (n + 1))‖ * (‖ζ / α‖ + ‖α / ζ‖) := norm_kernelTerm_le hb1 hb2
      _ = 2 * M * (|ρ| ^ 2) ^ (n + 1) := by rw [hnorm_pow]; simp only [M]; ring
  have hs_main := Summable.of_norm_bounded hsum_norm hterm
  refine (norm_tsum_le_tsum_norm hs_main.norm).trans
    ((hs_main.norm.tsum_le_tsum hterm hsum_norm).trans_eq ?_)
  have hpow : (fun n : ℕ ↦ (|ρ| ^ 2) ^ (n + 1)) = fun n ↦ |ρ| ^ 2 * (|ρ| ^ 2) ^ n :=
    funext fun n ↦ pow_succ' _ n
  rw [tsum_mul_left, hpow, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hq1]; ring

/-- Unit-disc limit: `annulusParallelSlitMap ρ ζ α → annulusParallelSlitMap 0 ζ α` as `ρ → 0`
for `α ≠ 0`. -/
theorem tendsto_annulusParallelSlitMap (ζ : ℂ) {α : ℂ} (hα : α ≠ 0) :
    Tendsto (fun ρ : ℝ ↦ annulusParallelSlitMap ρ ζ α) (𝓝 (0 : ℝ))
      (𝓝 (annulusParallelSlitMap 0 ζ α)) := by
  have hα' : (starRingEnd ℂ α)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hα)
  have hlim := ((tendsto_const_nhds (x := -α⁻¹)).mul (tendsto_annulusPrimeKernel ζ hα)).add
    ((tendsto_const_nhds (x := (starRingEnd ℂ α)⁻¹)).mul (tendsto_annulusPrimeKernel ζ hα'))
  simpa only [← annulusParallelSlitMap_def, ← annulusPrimeKernel_zero hα,
    ← annulusPrimeKernel_zero hα'] using hlim

end BoundaryAndLimits

section Examples

/-! ### Non-Vacuity Witnesses and Simply-Connected Specialization -/

/-- At `ρ = 0` and `ζ = -1`, `annulusPrimeP 0 (-1) = 2`. -/
theorem annulusPrimeP_zero_neg_one : annulusPrimeP 0 (-1) = 2 := by norm_num

/-- At `ρ = 0`, `δ = 0`, and `α = -1`, `annulusBoundaryKernel 0 0 (-1) ζ` recovers Wu's
leading-edge singularity function `Complex.I / (ζ + 1)`. -/
theorem annulusBoundaryKernel_zero_neg_one (ζ : ℂ) :
    annulusBoundaryKernel 0 0 (-1) ζ = Complex.I / (ζ + 1) := by
  rw [annulusBoundaryKernel_zero (by norm_num : (-1 : ℂ) ≠ 0)]; ring_nf

/-- Non-vacuity witness at `ρ = 1/2`: `annulusEulerConst (1/2) ≠ 0` and the boundary kernel
`annulusBoundaryKernel (1/2) 0 1 (-1)` has imaginary part `1 / 2`. -/
theorem annulusBoundaryKernel_half_im_witness :
    annulusEulerConst (1 / 2) ≠ 0 ∧ (annulusBoundaryKernel (1 / 2) 0 1 (-1)).im = 1 / 2 :=
  ⟨annulusEulerConst_ne_zero (by norm_num),
    annulusBoundaryKernel_im_of_norm_eq_one_of_norm_eq_one (by norm_num)
      (by simp) (by simp) (by norm_num)⟩

end Examples

end Complex
