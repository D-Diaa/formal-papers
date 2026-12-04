module

public import PaperLib.Algebra.Group.ForwardDifference
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Adaptive Lyapunov Analysis and Exact Schur Stability for Discrete Sliding Mode Control

This module develops the separable quadratic Lyapunov calculus, first-order adaptation cancellation,
quadratic remainder sharpness, sign-mismatch instability, and exact $2 \times 2$ Schur-stability
and Stein-Lyapunov characterization for discrete-time adaptive sliding mode control:

1. **Separable quadratic Lyapunov function and exact Taylor difference**:
   the function `SlidingMode.quadraticLyapunov` $V(s, e) = \frac{1}{2} s^2 + \frac{1}{2}\kappa e^2$
   with nonnegativity, strict positivity for $\kappa > 0$, exact first-, second-, and third-order
   derivatives via `HasDerivAt` and `deriv`, the exact two-variable Taylor difference identity
   `SlidingMode.quadraticLyapunov_sub_eq_taylor`, and its discrete forward-difference form
   `SlidingMode.fwdDiff_quadraticLyapunov_eq`.
2. **Additive and multiplicative adaptation laws, remainder sharpness, and sign sensitivity**:
   the parameter-error updates `SlidingMode.additiveErrorStep` and
   `SlidingMode.multiplicativeErrorStep`, exact one-step Lyapunov difference identities
   `SlidingMode.additiveLyapunovDiff_eq` and `SlidingMode.multiplicativeLyapunovDiff_eq` isolating
   the first-order decay $-(1-\rho)s^2$ from the positive-semidefinite quadratic remainder,
   the sharpness counterexample `SlidingMode.additiveLyapunovDiff_at_zero_pos` showing strict
   Lyapunov increase at $s = 0, e \neq 0$, and `SlidingMode.wrongSign_firstOrder_lyapunov_eq`
   showing that reversing the adaptation sign doubles the cross term to $+2 a s e$.
3. **Exact $2 \times 2$ closed-loop Schur stability, Stein certificate, and exponential decay**:
   the coupled closed-loop matrices `SlidingMode.scaledAdditiveErrorMatrix` and
   `SlidingMode.additiveErrorMatrix`, the exact Schur stability equivalences
   `SlidingMode.isSchurStable_scaledAdditiveErrorMatrix_iff` ($a b < 1 - \rho$) and
   `SlidingMode.isSchurStable_additiveErrorMatrix_iff` ($T^2 / \kappa < 1 - \rho$), the
   sign-mismatch instability theorem
   `SlidingMode.not_isSchurStable_scaledAdditiveErrorMatrix_of_mul_neg`, global exponential
   convergence `SlidingMode.exists_exp_decay_scaledAdditiveAdaptive` and
   `SlidingMode.tendsto_zero_scaledAdditiveAdaptive`, and strict positive-definite Stein Lyapunov
   existence `SlidingMode.exists_posDef_stein_scaledAdditiveErrorMatrix`.

## Main declarations

- `SlidingMode.quadraticLyapunov`, `SlidingMode.quadraticLyapunov_zero`,
  `SlidingMode.quadraticLyapunov_nonneg`, `SlidingMode.quadraticLyapunov_eq_zero_iff`,
  `SlidingMode.quadraticLyapunov_pos_of_ne_zero`, `SlidingMode.hasDerivAt_quadraticLyapunov_fst`,
  `SlidingMode.hasDerivAt_quadraticLyapunov_snd`, `SlidingMode.deriv_quadraticLyapunov_fst`,
  `SlidingMode.deriv_quadraticLyapunov_snd`, `SlidingMode.deriv_second_quadraticLyapunov_fst`,
  `SlidingMode.deriv_second_quadraticLyapunov_snd`,
  `SlidingMode.deriv_mixed_quadraticLyapunov`, `SlidingMode.deriv_third_quadraticLyapunov_fst`,
  `SlidingMode.deriv_third_quadraticLyapunov_snd`,
  `SlidingMode.quadraticLyapunov_sub_eq_taylor`, `SlidingMode.fwdDiff_quadraticLyapunov_eq`.
- `SlidingMode.additiveErrorStep`, `SlidingMode.multiplicativeErrorStep`,
  `SlidingMode.additiveLyapunovDiff_eq`, `SlidingMode.multiplicativeLyapunovDiff_eq`,
  `SlidingMode.additiveLyapunovDiff_at_zero_pos`,
  `SlidingMode.wrongSign_firstOrder_lyapunov_eq`.
- `SlidingMode.scaledAdditiveErrorMatrix`, `SlidingMode.additiveErrorMatrix`,
  `SlidingMode.scaledAdditiveErrorMatrix_mulVec`, `SlidingMode.scaledAdditiveErrorMatrix_trace`,
  `SlidingMode.scaledAdditiveErrorMatrix_det`,
  `SlidingMode.isSchurStable_scaledAdditiveErrorMatrix_iff`,
  `SlidingMode.not_isSchurStable_scaledAdditiveErrorMatrix_of_mul_neg`,
  `SlidingMode.isSchurStable_additiveErrorMatrix_iff`,
  `SlidingMode.scaledAdditive_iter_eq`, `SlidingMode.exists_exp_decay_scaledAdditiveAdaptive`,
  `SlidingMode.tendsto_zero_scaledAdditiveAdaptive`,
  `SlidingMode.exists_posDef_stein_scaledAdditiveErrorMatrix`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace SlidingMode

/-! ### Separable quadratic Lyapunov function and exact Taylor difference -/

section QuadraticLyapunov

/-- Separable quadratic Lyapunov function
$V_\kappa(s, e) = \frac{1}{2} s^2 + \frac{1}{2} \kappa e^2$ for the sliding variable `s` and
parameter estimation error `e` with weighting gain `κ`. -/
noncomputable def quadraticLyapunov (κ s e : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * κ * e ^ 2

/-- Definitional unfolding of `SlidingMode.quadraticLyapunov`. -/
theorem quadraticLyapunov_def (κ s e : ℝ) :
    quadraticLyapunov κ s e = (1 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * κ * e ^ 2 := rfl

/-- The quadratic Lyapunov function vanishes at `(0, 0)`. -/
@[simp, grind =]
theorem quadraticLyapunov_zero (κ : ℝ) : quadraticLyapunov κ 0 0 = 0 := by
  rw [quadraticLyapunov_def]
  ring

/-- Nonnegativity of `quadraticLyapunov` whenever `0 ≤ κ`. -/
theorem quadraticLyapunov_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (s e : ℝ) :
    0 ≤ quadraticLyapunov κ s e := by
  rw [quadraticLyapunov_def]
  positivity

/-- For `κ > 0`, `quadraticLyapunov κ s e = 0` if and only if `s = 0` and `e = 0`. -/
theorem quadraticLyapunov_eq_zero_iff {κ : ℝ} (hκ : 0 < κ) (s e : ℝ) :
    quadraticLyapunov κ s e = 0 ↔ s = 0 ∧ e = 0 := by
  rw [quadraticLyapunov_def]
  constructor
  · intro h
    have hs_nn : 0 ≤ (1 / 2 : ℝ) * s ^ 2 := by positivity
    have he_nn : 0 ≤ (1 / 2 : ℝ) * κ * e ^ 2 := by positivity
    have hs0 : (1 / 2 : ℝ) * s ^ 2 = 0 := by linarith
    have he0 : (1 / 2 : ℝ) * κ * e ^ 2 = 0 := by linarith
    have hs : s = 0 := by
      have : s ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    have he : e = 0 := by
      have : κ * e ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hκ.ne')
    exact ⟨hs, he⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- For `κ > 0`, `quadraticLyapunov κ s e` is strictly positive whenever `s ≠ 0` or `e ≠ 0`. -/
theorem quadraticLyapunov_pos_of_ne_zero {κ : ℝ} (hκ : 0 < κ) {s e : ℝ}
    (h : s ≠ 0 ∨ e ≠ 0) :
    0 < quadraticLyapunov κ s e := by
  refine lt_of_le_of_ne (quadraticLyapunov_nonneg hκ.le s e) (Ne.symm ?_)
  intro hzero
  obtain ⟨hs, he⟩ := (quadraticLyapunov_eq_zero_iff hκ s e).mp hzero
  exact h.elim (fun hne ↦ hne hs) (fun hne ↦ hne he)

/-- Exact first partial derivative of `quadraticLyapunov κ s e` with respect to `s`. -/
theorem hasDerivAt_quadraticLyapunov_fst (κ s e : ℝ) :
    HasDerivAt (fun x ↦ quadraticLyapunov κ x e) s s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) s s := by
    have hpow := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) = s := by
      push_cast
      ring
    rwa [hval] at hpow
  simpa only [quadraticLyapunov_def] using h1.add_const ((1 / 2 : ℝ) * κ * e ^ 2)

/-- Exact first partial derivative of `quadraticLyapunov κ s e` with respect to `e`. -/
theorem hasDerivAt_quadraticLyapunov_snd (κ s e : ℝ) :
    HasDerivAt (fun y ↦ quadraticLyapunov κ s y) (κ * e) e := by
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * κ * y ^ 2) (κ * e) e := by
    have hpow := (hasDerivAt_pow 2 e).const_mul ((1 / 2 : ℝ) * κ)
    have hval : (1 / 2 : ℝ) * κ * (((2 : ℕ) : ℝ) * e ^ (2 - 1)) = κ * e := by
      push_cast
      ring
    rwa [hval] at hpow
  simpa only [quadraticLyapunov_def] using h2.const_add ((1 / 2 : ℝ) * s ^ 2)

/-- Derivative of `s ↦ quadraticLyapunov κ s e` is `s`. -/
@[simp]
theorem deriv_quadraticLyapunov_fst (κ s e : ℝ) :
    deriv (fun x ↦ quadraticLyapunov κ x e) s = s :=
  (hasDerivAt_quadraticLyapunov_fst κ s e).deriv

/-- Derivative of `e ↦ quadraticLyapunov κ s e` is `κ * e`. -/
@[simp]
theorem deriv_quadraticLyapunov_snd (κ s e : ℝ) :
    deriv (fun y ↦ quadraticLyapunov κ s y) e = κ * e :=
  (hasDerivAt_quadraticLyapunov_snd κ s e).deriv

/-- Second partial derivative of `quadraticLyapunov κ s e` with respect to `s` is `1`. -/
theorem deriv_second_quadraticLyapunov_fst (κ s e : ℝ) :
    deriv (fun x ↦ deriv (fun u ↦ quadraticLyapunov κ u e) x) s = 1 := by
  simp_rw [deriv_quadraticLyapunov_fst]
  exact (hasDerivAt_id s).deriv

/-- Second partial derivative of `quadraticLyapunov κ s e` with respect to `e` is `κ`. -/
theorem deriv_second_quadraticLyapunov_snd (κ s e : ℝ) :
    deriv (fun y ↦ deriv (fun v ↦ quadraticLyapunov κ s v) y) e = κ := by
  simp_rw [deriv_quadraticLyapunov_snd]
  exact ((hasDerivAt_id e).const_mul κ).deriv.trans (mul_one κ)

/-- Mixed second partial derivative of `quadraticLyapunov κ s e` is `0`. -/
theorem deriv_mixed_quadraticLyapunov (κ s e : ℝ) :
    deriv (fun y ↦ deriv (fun x ↦ quadraticLyapunov κ x y) s) e = 0 := by
  simp_rw [deriv_quadraticLyapunov_fst]
  exact deriv_const e s

/-- Third partial derivative of `quadraticLyapunov κ s e` with respect to `s` is `0`. -/
theorem deriv_third_quadraticLyapunov_fst (κ s e : ℝ) :
    deriv (fun z ↦ deriv (fun x ↦ deriv (fun u ↦ quadraticLyapunov κ u e) x) z) s = 0 := by
  simp_rw [deriv_second_quadraticLyapunov_fst]
  exact deriv_const s (1 : ℝ)

/-- Third partial derivative of `quadraticLyapunov κ s e` with respect to `e` is `0`. -/
theorem deriv_third_quadraticLyapunov_snd (κ s e : ℝ) :
    deriv (fun z ↦ deriv (fun y ↦ deriv (fun v ↦ quadraticLyapunov κ s v) y) z) e = 0 := by
  simp_rw [deriv_second_quadraticLyapunov_snd]
  exact deriv_const e κ

/-- Exact two-variable Taylor difference identity for `quadraticLyapunov`:
$V_\kappa(s + \Delta s, e + \Delta e) - V_\kappa(s, e)
  = s \Delta s + \kappa e \Delta e + \frac{1}{2} \Delta s^2 + \frac{1}{2} \kappa \Delta e^2$. -/
theorem quadraticLyapunov_sub_eq_taylor (κ s e Δs Δe : ℝ) :
    quadraticLyapunov κ (s + Δs) (e + Δe) - quadraticLyapunov κ s e =
      s * Δs + κ * e * Δe + (1 / 2 : ℝ) * Δs ^ 2 + (1 / 2 : ℝ) * κ * Δe ^ 2 := by
  rw [quadraticLyapunov_def, quadraticLyapunov_def]
  ring

/-- Forward-difference Taylor expansion along trajectories `(s, e) : ℕ → ℝ` for
`quadraticLyapunov`. -/
theorem fwdDiff_quadraticLyapunov_eq (κ : ℝ) (s e : ℕ → ℝ) (i : ℕ) :
    fwdDiff 1 (fun j ↦ quadraticLyapunov κ (s j) (e j)) i =
      s i * fwdDiff 1 s i + κ * e i * fwdDiff 1 e i +
        (1 / 2 : ℝ) * (fwdDiff 1 s i) ^ 2 + (1 / 2 : ℝ) * κ * (fwdDiff 1 e i) ^ 2 := by
  simp only [fwdDiff_apply]
  have hs : s (i + 1) = s i + (s (i + 1) - s i) := by ring
  have he : e (i + 1) = e i + (e (i + 1) - e i) := by ring
  conv_lhs => rw [hs, he]
  exact quadraticLyapunov_sub_eq_taylor κ (s i) (e i) (s (i + 1) - s i) (e (i + 1) - e i)

end QuadraticLyapunov

/-! ### Adaptive update cancellation, remainder sharpness, and sign sensitivity -/

section AdaptiveCancellation

/-- One step of the additive parameter-error update law $e_{i+1} = e_i - T s_i / \kappa$. -/
noncomputable def additiveErrorStep (T κ s e : ℝ) : ℝ :=
  e - T * s / κ

/-- Definitional unfolding of `SlidingMode.additiveErrorStep`. -/
theorem additiveErrorStep_def (T κ s e : ℝ) :
    additiveErrorStep T κ s e = e - T * s / κ := rfl

/-- One step of the multiplicative parameter-error update law
$e_{i+1} = e_i - f s_i T / \rho_\beta$. -/
noncomputable def multiplicativeErrorStep (T ρ_β f s e : ℝ) : ℝ :=
  e - f * s * T / ρ_β

/-- Definitional unfolding of `SlidingMode.multiplicativeErrorStep`. -/
theorem multiplicativeErrorStep_def (T ρ_β f s e : ℝ) :
    multiplicativeErrorStep T ρ_β f s e = e - f * s * T / ρ_β := rfl

/-- Exact one-step Lyapunov difference for the additive adaptive update: the first-order cross term
`T * s * e` cancels identically when `κ ≠ 0`, leaving `-(1 - ρ) * s ^ 2` plus the exact quadratic
remainder. -/
theorem additiveLyapunovDiff_eq {ρ T κ s e : ℝ} (hκ : κ ≠ 0) :
    quadraticLyapunov κ (ρ * s + T * e) (additiveErrorStep T κ s e) -
        quadraticLyapunov κ s e =
      -(1 - ρ) * s ^ 2 + (1 / 2 : ℝ) * ((ρ - 1) * s + T * e) ^ 2 +
        (1 / 2 : ℝ) * κ * (T * s / κ) ^ 2 := by
  rw [quadraticLyapunov_def, quadraticLyapunov_def, additiveErrorStep_def]
  field_simp [hκ]
  ring

/-- Exact one-step Lyapunov difference for the multiplicative adaptive update: the first-order cross
term `T * f * s * e` cancels identically when `ρ_β ≠ 0`, leaving `-(1 - ρ) * s ^ 2` plus the exact
quadratic remainder. -/
theorem multiplicativeLyapunovDiff_eq {ρ T ρ_β f s e : ℝ} (hρβ : ρ_β ≠ 0) :
    quadraticLyapunov ρ_β (ρ * s + T * f * e) (multiplicativeErrorStep T ρ_β f s e) -
        quadraticLyapunov ρ_β s e =
      -(1 - ρ) * s ^ 2 + (1 / 2 : ℝ) * ((ρ - 1) * s + T * f * e) ^ 2 +
        (1 / 2 : ℝ) * ρ_β * (f * s * T / ρ_β) ^ 2 := by
  rw [quadraticLyapunov_def, quadraticLyapunov_def, multiplicativeErrorStep_def]
  field_simp [hρβ]
  ring

/-- Sharpness of the first-order Lyapunov approximation: at `s = 0` with `e ≠ 0`, `T ≠ 0`, `κ ≠ 0`,
the exact one-step Lyapunov difference equals `(1 / 2) * T ^ 2 * e ^ 2 > 0`, so `quadraticLyapunov`
strictly increases despite the first-order term vanishing. -/
theorem additiveLyapunovDiff_at_zero_pos {ρ T κ e : ℝ} (he : e ≠ 0) (hT : T ≠ 0) (hκ : κ ≠ 0) :
    quadraticLyapunov κ (ρ * 0 + T * e) (additiveErrorStep T κ 0 e) -
        quadraticLyapunov κ 0 e = (1 / 2 : ℝ) * T ^ 2 * e ^ 2 ∧
      0 < quadraticLyapunov κ (ρ * 0 + T * e) (additiveErrorStep T κ 0 e) -
        quadraticLyapunov κ 0 e := by
  have heq : quadraticLyapunov κ (ρ * 0 + T * e) (additiveErrorStep T κ 0 e) -
      quadraticLyapunov κ 0 e = (1 / 2 : ℝ) * T ^ 2 * e ^ 2 := by
    rw [additiveLyapunovDiff_eq hκ]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  positivity

/-- Sign-mismatch first-order doubling: reversing the sign of the adaptation update to
`e_next = e + b * s` with `a * b > 0` and `κ = a / b` produces `+2 * a * s * e` instead of
canceling the cross term. -/
theorem wrongSign_firstOrder_lyapunov_eq {ρ a b s e : ℝ} (hab : 0 < a * b) :
    let κ := a / b
    let s_next := ρ * s + a * e
    let e_next := e + b * s
    s * (s_next - s) + κ * e * (e_next - e) = -(1 - ρ) * s ^ 2 + 2 * a * s * e := by
  have hb : b ≠ 0 := right_ne_zero_of_mul hab.ne'
  dsimp only
  field_simp [hb]
  ring

end AdaptiveCancellation

/-! ### Exact 2×2 closed-loop Schur stability, Stein certificate, and exponential decay -/

section SchurStability

/-- Closed-loop $2 \times 2$ state matrix $\begin{pmatrix} \rho & a \\ -b & 1 \end{pmatrix}$
for the coupled discrete sliding-variable and parameter-error recursion
$s_{i+1} = \rho s_i + a e_i$, $e_{i+1} = e_i - b s_i$. -/
def scaledAdditiveErrorMatrix (ρ a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ρ
    | 0, 1 => a
    | 1, 0 => -b
    | 1, 1 => 1

/-- Definitional entry formula for `SlidingMode.scaledAdditiveErrorMatrix`. -/
theorem scaledAdditiveErrorMatrix_def (ρ a b : ℝ) :
    scaledAdditiveErrorMatrix ρ a b = Matrix.of (fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => ρ
      | 0, 1 => a
      | 1, 0 => -b
      | 1, 1 => 1) := rfl

/-- Closed-loop $2 \times 2$ state matrix specialized to the additive adaptive DSMC update
with sampling period `T` and adaptation gain `κ`. -/
noncomputable def additiveErrorMatrix (ρ T κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  scaledAdditiveErrorMatrix ρ T (T / κ)

/-- Definitional unfolding of `SlidingMode.additiveErrorMatrix`. -/
theorem additiveErrorMatrix_def (ρ T κ : ℝ) :
    additiveErrorMatrix ρ T κ = scaledAdditiveErrorMatrix ρ T (T / κ) := rfl

/-- Action of `scaledAdditiveErrorMatrix ρ a b` on a two-component vector `![s, e]`. -/
@[simp, grind =]
theorem scaledAdditiveErrorMatrix_mulVec (ρ a b s e : ℝ) :
    scaledAdditiveErrorMatrix ρ a b *ᵥ ![s, e] = ![ρ * s + a * e, e - b * s] := by
  ext i
  fin_cases i
  · simp [scaledAdditiveErrorMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [scaledAdditiveErrorMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Trace of `scaledAdditiveErrorMatrix ρ a b` equals `ρ + 1`. -/
@[simp, grind =]
theorem scaledAdditiveErrorMatrix_trace (ρ a b : ℝ) :
    (scaledAdditiveErrorMatrix ρ a b).trace = ρ + 1 := by
  simp [Matrix.trace, Matrix.diag, scaledAdditiveErrorMatrix, Fin.sum_univ_two]

/-- Determinant of `scaledAdditiveErrorMatrix ρ a b` equals `ρ + a * b`. -/
@[simp, grind =]
theorem scaledAdditiveErrorMatrix_det (ρ a b : ℝ) :
    (scaledAdditiveErrorMatrix ρ a b).det = ρ + a * b := by
  simp [Matrix.det_fin_two, scaledAdditiveErrorMatrix]

private lemma mem_spectrum_scaledAdditiveErrorMatrix_iff (ρ a b : ℝ) {μ : ℂ} (ha : a ≠ 0) :
    μ ∈ spectrum ℂ ((scaledAdditiveErrorMatrix ρ a b).map Complex.ofRealHom) ↔
      μ ^ 2 - ((ρ + 1 : ℝ) : ℂ) * μ + ((ρ + a * b : ℝ) : ℂ) = 0 := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨v, hv_ne, hAv⟩
    have h0 : (ρ : ℂ) * v 0 + (a : ℂ) * v 1 = μ * v 0 := by
      have := congr_fun hAv 0
      simpa [scaledAdditiveErrorMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have h1 : -(b : ℂ) * v 0 + v 1 = μ * v 1 := by
      have := congr_fun hAv 1
      simpa [scaledAdditiveErrorMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hv0 : v 0 ≠ 0 := by
      intro hv0_eq
      rw [hv0_eq, mul_zero, zero_add, mul_zero] at h0
      have haℂ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      have hv1_eq : v 1 = 0 := (mul_eq_zero.mp h0).resolve_left haℂ
      apply hv_ne
      ext i
      fin_cases i
      · exact hv0_eq
      · exact hv1_eq
    have hpoly_v0 : (μ ^ 2 - ((ρ + 1 : ℝ) : ℂ) * μ + ((ρ + a * b : ℝ) : ℂ)) * v 0 = 0 := by
      push_cast
      have hsub1 : (a : ℂ) * v 1 = (μ - (ρ : ℂ)) * v 0 := by linear_combination h0
      have hsub2 : (μ - 1) * ((a : ℂ) * v 1) = -(a : ℂ) * (b : ℂ) * v 0 := by
        linear_combination -(a : ℂ) * h1
      linear_combination hsub2 - (μ - 1) * hsub1
    exact (mul_eq_zero.mp hpoly_v0).resolve_right hv0
  · intro hpoly
    refine ⟨![(a : ℂ), μ - (ρ : ℂ)], ?_, ?_⟩
    · intro hzero
      have h0 : (a : ℂ) = 0 := by simpa using congr_fun hzero 0
      exact ha (Complex.ofReal_eq_zero.mp h0)
    · ext i
      fin_cases i
      · simp [scaledAdditiveErrorMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · have hgoal : (-(b : ℂ)) * (a : ℂ) + (μ - (ρ : ℂ)) = μ * (μ - (ρ : ℂ)) := by
          push_cast at hpoly
          linear_combination -hpoly
        simpa [scaledAdditiveErrorMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hgoal

private lemma norm_lt_one_of_quad_eq_zero {ρ c : ℝ} {μ : ℂ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hc_gt : ρ < c) (hc_lt : c < 1)
    (hpoly : μ ^ 2 - ((ρ + 1 : ℝ) : ℂ) * μ + (c : ℂ) = 0) :
    ‖μ‖ < 1 := by
  have hre : μ.re ^ 2 - μ.im ^ 2 - (ρ + 1) * μ.re + c = 0 := by
    have := congr_arg Complex.re hpoly
    simp [sq, Complex.mul_re] at this
    linarith
  have him : (2 * μ.re - (ρ + 1)) * μ.im = 0 := by
    have := congr_arg Complex.im hpoly
    simp [sq, Complex.mul_im] at this
    linarith
  have hnorm_sq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rcases mul_eq_zero.mp him with hre_mid | him0
  · have hre_eq : μ.re = (ρ + 1) / 2 := by linarith
    have hnsq_eq : μ.re ^ 2 + μ.im ^ 2 = c := by nlinarith
    have hlt1 : ‖μ‖ ^ 2 < 1 ^ 2 := by rw [hnorm_sq, hnsq_eq]; linarith
    nlinarith [norm_nonneg μ]
  · have hquad_r : μ.re ^ 2 - (ρ + 1) * μ.re + c = 0 := by rw [him0] at hre; linarith
    have hlt1 : μ.re < 1 := by
      by_contra! hge
      have hfactor : (μ.re - 1) * (μ.re - ρ) + (c - ρ) = 0 := by linarith
      have hnonneg : 0 ≤ (μ.re - 1) * (μ.re - ρ) :=
        mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr (hρ1.le.trans hge))
      linarith
    have hgt_neg1 : -1 < μ.re := by
      by_contra! hle
      nlinarith
    have hnorm_eq : ‖μ‖ = |μ.re| := by
      have : ‖μ‖ ^ 2 = |μ.re| ^ 2 := by rw [hnorm_sq, him0, sq_abs]; ring
      nlinarith [norm_nonneg μ, abs_nonneg μ.re]
    rw [hnorm_eq, abs_lt]
    exact ⟨hgt_neg1, hlt1⟩

/-- **Exact Schur stability criterion for the coupled adaptive error matrix**: for `0 ≤ ρ < 1` and
`0 < a * b`, the $2 \times 2$ closed-loop matrix `scaledAdditiveErrorMatrix ρ a b` is Schur stable
if and only if `a * b < 1 - ρ`. -/
theorem isSchurStable_scaledAdditiveErrorMatrix_iff {ρ a b : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hab : 0 < a * b) :
    (scaledAdditiveErrorMatrix ρ a b).IsSchurStable ↔ a * b < 1 - ρ := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne'
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  constructor
  · intro hspec
    by_contra! hge
    let bℂ : ℂ := ((ρ + 1 : ℝ) : ℂ)
    let cℂ : ℂ := ((ρ + a * b : ℝ) : ℂ)
    let disc : ℂ := bℂ ^ 2 - 4 * cℂ
    let s : ℂ := Complex.exp (Complex.log disc / 2)
    have hs2_of_ne : disc ≠ 0 → s ^ 2 = disc := fun hd ↦ by
      dsimp only [s]
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hd]
    let r : ℂ := if disc = 0 then 0 else s
    have hr2 : r ^ 2 = disc := by
      by_cases hd : disc = 0
      · simp [r, hd]
      · simp [r, hd, hs2_of_ne hd]
    let μ₁ : ℂ := (bℂ + r) / 2
    let μ₂ : ℂ := (bℂ - r) / 2
    have hμ₁_poly : μ₁ ^ 2 - bℂ * μ₁ + cℂ = 0 := by
      dsimp only [μ₁]
      linear_combination (1 / 4 : ℂ) * hr2
    have hμ₂_poly : μ₂ ^ 2 - bℂ * μ₂ + cℂ = 0 := by
      dsimp only [μ₂]
      linear_combination (1 / 4 : ℂ) * hr2
    have hμ₁_mem : μ₁ ∈ spectrum ℂ ((scaledAdditiveErrorMatrix ρ a b).map Complex.ofRealHom) :=
      (mem_spectrum_scaledAdditiveErrorMatrix_iff ρ a b ha).mpr hμ₁_poly
    have hμ₂_mem : μ₂ ∈ spectrum ℂ ((scaledAdditiveErrorMatrix ρ a b).map Complex.ofRealHom) :=
      (mem_spectrum_scaledAdditiveErrorMatrix_iff ρ a b ha).mpr hμ₂_poly
    have h1 : ‖μ₁‖ < 1 := hspec μ₁ hμ₁_mem
    have h2 : ‖μ₂‖ < 1 := hspec μ₂ hμ₂_mem
    have hprod : μ₁ * μ₂ = cℂ := by
      dsimp only [μ₁, μ₂]
      linear_combination -(1 / 4 : ℂ) * hr2
    have hnorm_prod : ‖μ₁‖ * ‖μ₂‖ = ρ + a * b := by
      rw [← norm_mul, hprod]
      dsimp only [cℂ]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hprod_lt : ‖μ₁‖ * ‖μ₂‖ < 1 := by
      calc ‖μ₁‖ * ‖μ₂‖ ≤ ‖μ₁‖ * 1 := mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
        _ < 1 := by linarith
    linarith
  · intro hlt μ hμ
    have hpoly := (mem_spectrum_scaledAdditiveErrorMatrix_iff ρ a b ha).mp hμ
    exact norm_lt_one_of_quad_eq_zero hρ0 hρ1 (by linarith) (by linarith) hpoly

/-- **Sign-mismatch instability theorem**: whenever `a * b < 0`, the closed-loop matrix
`scaledAdditiveErrorMatrix ρ a b` has a real eigenvalue strictly exceeding `1` and is therefore
never Schur stable. -/
theorem not_isSchurStable_scaledAdditiveErrorMatrix_of_mul_neg {ρ a b : ℝ} (hab : a * b < 0) :
    ¬ (scaledAdditiveErrorMatrix ρ a b).IsSchurStable := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro hspec
  let D : ℝ := (1 - ρ) ^ 2 - 4 * (a * b)
  have hD_gt : (1 - ρ) ^ 2 < D := by dsimp only [D]; linarith
  have hD_nonneg : 0 ≤ D := le_trans (sq_nonneg _) hD_gt.le
  let r : ℝ := ((ρ + 1) + √D) / 2
  have hsqrt_gt : |1 - ρ| < √D := by
    rw [← Real.sqrt_sq_eq_abs (1 - ρ)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt
  have hr_gt_one : 1 < r := by
    have h1 : 1 - ρ ≤ |1 - ρ| := le_abs_self (1 - ρ)
    dsimp only [r]
    linarith
  have hr_poly : ((r : ℂ) ^ 2 - ((ρ + 1 : ℝ) : ℂ) * (r : ℂ) + ((ρ + a * b : ℝ) : ℂ)) = 0 := by
    have hr_real : r ^ 2 - (ρ + 1) * r + (ρ + a * b) = 0 := by
      have hsq : (√D) ^ 2 = D := Real.sq_sqrt hD_nonneg
      dsimp only [r, D] at hsq ⊢
      nlinarith
    exact_mod_cast hr_real
  have hr_mem : (r : ℂ) ∈ spectrum ℂ ((scaledAdditiveErrorMatrix ρ a b).map Complex.ofRealHom) :=
    (mem_spectrum_scaledAdditiveErrorMatrix_iff ρ a b ha).mpr hr_poly
  have hr_lt := hspec (r : ℂ) hr_mem
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hr_lt
  linarith

/-- **Exact Schur stability criterion for additive adaptive DSMC**: for `0 ≤ ρ < 1`, `0 < κ`, and
`T ≠ 0`, `additiveErrorMatrix ρ T κ` is Schur stable if and only if `T ^ 2 / κ < 1 - ρ`. -/
theorem isSchurStable_additiveErrorMatrix_iff {ρ T κ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hT : T ≠ 0) :
    (additiveErrorMatrix ρ T κ).IsSchurStable ↔ T ^ 2 / κ < 1 - ρ := by
  rw [additiveErrorMatrix_def]
  have hprod : T * (T / κ) = T ^ 2 / κ := by ring
  have hpos : 0 < T * (T / κ) := by
    rw [hprod]
    exact div_pos (sq_pos_of_ne_zero hT) hκ
  rw [isSchurStable_scaledAdditiveErrorMatrix_iff hρ0 hρ1 hpos, hprod]

/-- Matrix-power representation of trajectories governed by the coupled adaptive recursion
`s (i + 1) = ρ * s i + a * e i` and `e (i + 1) = e i - b * s i`. -/
theorem scaledAdditive_iter_eq {ρ a b : ℝ} {s e : ℕ → ℝ}
    (hs : ∀ i, s (i + 1) = ρ * s i + a * e i) (he : ∀ i, e (i + 1) = e i - b * s i) (i : ℕ) :
    ![s i, e i] = ((scaledAdditiveErrorMatrix ρ a b) ^ i) *ᵥ ![s 0, e 0] := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih, scaledAdditiveErrorMatrix_mulVec, hs i, he i]

/-- **Global exponential convergence** of any trajectory governed by the coupled adaptive recursion
under `0 ≤ ρ < 1`, `0 < a * b`, and `a * b < 1 - ρ`. -/
theorem exists_exp_decay_scaledAdditiveAdaptive {ρ a b : ℝ} {s e : ℕ → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hab0 : 0 < a * b) (hab1 : a * b < 1 - ρ)
    (hs : ∀ i, s (i + 1) = ρ * s i + a * e i) (he : ∀ i, e (i + 1) = e i - b * s i) :
    ∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ i : ℕ, √(s i ^ 2 + e i ^ 2) ≤ M * γ ^ i * √(s 0 ^ 2 + e 0 ^ 2) := by
  have hschur : (scaledAdditiveErrorMatrix ρ a b).IsSchurStable :=
    (isSchurStable_scaledAdditiveErrorMatrix_iff hρ0 hρ1 hab0).mpr hab1
  obtain ⟨M, hM, γ, hγ, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_sqrt_bound.mp hschur
  refine ⟨M, hM, γ, hγ, fun i ↦ ?_⟩
  have hbi := hbound i ![s 0, e 0]
  rw [← scaledAdditive_iter_eq hs he i] at hbi
  simpa [dotProduct, Fin.sum_univ_two, sq] using hbi

/-- Asymptotic convergence of both `s` and `e` to `0` for any trajectory governed by the coupled
adaptive recursion under `0 ≤ ρ < 1`, `0 < a * b`, and `a * b < 1 - ρ`. -/
theorem tendsto_zero_scaledAdditiveAdaptive {ρ a b : ℝ} {s e : ℕ → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hab0 : 0 < a * b) (hab1 : a * b < 1 - ρ)
    (hs : ∀ i, s (i + 1) = ρ * s i + a * e i) (he : ∀ i, e (i + 1) = e i - b * s i) :
    Tendsto s atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) := by
  obtain ⟨M, hM, γ, hγ, hdecay⟩ :=
    exists_exp_decay_scaledAdditiveAdaptive hρ0 hρ1 hab0 hab1 hs he
  let C : ℝ := M * √(s 0 ^ 2 + e 0 ^ 2)
  have hC_lim : Tendsto (fun i : ℕ ↦ C * γ ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C
  have hsqrt_lim : Tendsto (fun i : ℕ ↦ √(s i ^ 2 + e i ^ 2)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Real.sqrt_nonneg _)
      (fun i ↦ by simpa [C, mul_assoc, mul_comm, mul_left_comm] using hdecay i) hC_lim
  have hs_abs : Tendsto (fun i : ℕ ↦ |s i|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (e i)])) hsqrt_lim
  have he_abs : Tendsto (fun i : ℕ ↦ |e i|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s i)])) hsqrt_lim
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hs_abs.neg) hs_abs
      (fun i ↦ neg_abs_le (s i)) (fun i ↦ le_abs_self (s i)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using he_abs.neg) he_abs
      (fun i ↦ neg_abs_le (e i)) (fun i ↦ le_abs_self (e i))⟩

/-- **Strict positive-definite Stein Lyapunov certificate**: whenever `0 ≤ ρ < 1`, `0 < a * b`,
and `a * b < 1 - ρ`, there exist positive definite matrices `P, Q : Matrix (Fin 2) (Fin 2) ℝ`
solving `Matrix.steinLinearMap (scaledAdditiveErrorMatrix ρ a b) P = Q`. -/
theorem exists_posDef_stein_scaledAdditiveErrorMatrix {ρ a b : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hab0 : 0 < a * b) (hab1 : a * b < 1 - ρ) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧ Q.PosDef ∧
        Matrix.steinLinearMap (scaledAdditiveErrorMatrix ρ a b) P = Q :=
  Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp
    ((isSchurStable_scaledAdditiveErrorMatrix_iff hρ0 hρ1 hab0).mpr hab1)

end SchurStability

end SlidingMode
