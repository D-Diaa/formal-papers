/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalBundle.Subdifferential

/-!
# Hybrid and Accelerated Hybrid Proximal Extragradient Frameworks with Approximate Subdifferentials

Inexact proximal-extragradient frameworks on real inner-product spaces driven by approximate
($\varepsilon$-)subdifferentials (`TauCeti.epsSubdifferential`) for extended-real
objectives `φ : H → EReal`, covering the Monteiro–Svaiter relative-error A-HPE method with
constant-stepsize weights ($O(1 / (\lambda k^2))$ Lyapunov rate), the Gonçalves–Melo–Monteiro
additive-tolerance HPE method ($O(1 / (\lambda K)) + \delta$ ergodic and best-iterate rates), the
proximal-bundle-to-HPE subgradient transportation and regularized gap reduction, and
`[Nontrivial H]` separation witnesses.

## Main definitions

- `PaperLib.Optimization.IsApproxSubdiffAHPEStep`: $(\sigma, \lambda)$-relative-error
  approximate-subdifferential A-HPE step predicate.
- `PaperLib.Optimization.ahpeCumWeight`, `PaperLib.Optimization.ahpeStepWeight`: constant-stepsize
  Monteiro–Svaiter A-HPE cumulative and per-step weight sequences.
- `PaperLib.Optimization.IsApproxSubdiffAHPEExecution`: composite A-HPE trajectory predicate.
- `PaperLib.Optimization.IsAdditiveHPEStep`, `PaperLib.Optimization.IsAdditiveHPEExecution`:
  $(\lambda, \delta)$-additive-tolerance HPE step and trajectory predicates.

## Main results

- Relative-error A-HPE step & proximal accuracy:
  `PaperLib.Optimization.mem_epsSubdifferential_proxReg`,
  `PaperLib.Optimization.approxSubdiff_proxReg_of_isApproxSubdiffAHPEStep`,
  `PaperLib.Optimization.norm_sq_add_proxSub_le_of_isApproxSubdiffAHPEStep`,
  `PaperLib.Optimization.proxSub_le_of_isApproxSubdiffAHPEStep`.
- Constant-stepsize A-HPE weights: `PaperLib.Optimization.ahpeStepWeight_pos`,
  `PaperLib.Optimization.ahpeCumWeight_nonneg`, `PaperLib.Optimization.ahpeCumWeight_pos_of_pos`,
  `PaperLib.Optimization.ahpeStepWeight_sq_eq`,
  `PaperLib.Optimization.ahpeCumWeight_ge_mul_sq_div_four`.
- A-HPE trajectory & Lyapunov rate: `PaperLib.Optimization.approxSubdiffAHPE_lyapunov_succ`,
  `PaperLib.Optimization.approxSubdiffAHPE_lyapunov_le_norm_sq`,
  `PaperLib.Optimization.approxSubdiffAHPE_sub_le_div_cumWeight`,
  `PaperLib.Optimization.approxSubdiffAHPE_sub_le`,
  `PaperLib.Optimization.approxSubdiffAHPE_sub_infDist_le_div_cumWeight`,
  `PaperLib.Optimization.approxSubdiffAHPE_sub_infDist_le`.
- Additive HPE & proximal-bundle bridge: `PaperLib.Optimization.additiveHPEStep_sub_le`,
  `PaperLib.Optimization.additiveHPE_avg_sub_le`,
  `PaperLib.Optimization.additiveHPE_exists_sub_le`,
  `PaperLib.Optimization.bundleResolvent_approxSubdiff_and_gap`,
  `PaperLib.Optimization.bundleResolvent_proxSub_le_of_gap_le`,
  `PaperLib.Optimization.isAdditiveHPEStep_of_bundleResolvent`.
- Non-vacuity and separation witnesses:
  `PaperLib.Optimization.exists_nontrivial_isApproxSubdiffAHPEStep`,
  `PaperLib.Optimization.exists_nontrivial_not_isApproxSubdiffAHPEStep`,
  `PaperLib.Optimization.exists_nontrivial_isAdditiveHPEStep`,
  `PaperLib.Optimization.exists_nontrivial_not_isAdditiveHPEStep`,
  `PaperLib.Optimization.exists_nontrivial_isApproxSubdiffAHPEExecution`,
  `PaperLib.Optimization.exists_nontrivial_isAdditiveHPEExecution`.

## References

- R. D. C. Monteiro and B. F. Svaiter, *An Accelerated Hybrid Proximal Extragradient Method for
  Convex Optimization and Its Implications to Second-Order Methods*, SIAM Journal on Optimization
  (2013), DOI: `10.1137/110833786`.
- M. V. Solodov and B. F. Svaiter, *A Unified Framework for Some Inexact Proximal Point
  Algorithms*, Numerical Functional Analysis and Optimization (2001),
  DOI: `10.1081/nfa-100108320`.
- J. F. Bonnans, J. C. Gilbert, C. Lemaréchal, and C. A. Sagastizábal, *Numerical Optimization*,
  Springer (2006), DOI: `10.1007/978-3-540-35447-5`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2017), DOI: `10.1007/978-3-319-48311-5`.
-/

public section
noncomputable section

open Finset Set
open scoped NNReal InnerProductSpace

namespace PaperLib.Optimization

/-! ### Relative-error approximate-subdifferential A-HPE step -/
section ApproxSubdiffAHPEStep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {φ : H → EReal} {σ σ' lam η : ℝ} {zTil wTil u : H}

/-- A $(\sigma, \lambda)$-relative-error approximate-subdifferential A-HPE step for `φ : H → EReal`
at proximal center `zTil` producing trial point `wTil`, approximate subgradient `u`, and tolerance
`η`: `0 < lam`, `u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil`, and
`‖lam • u + wTil - zTil‖ ^ 2 + 2 * lam * η ≤ σ * ‖zTil - wTil‖ ^ 2`. -/
def IsApproxSubdiffAHPEStep (φ : H → EReal) (σ lam : ℝ) (zTil wTil u : H) (η : ℝ) : Prop :=
  0 < lam ∧ u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil ∧
    ‖lam • u + wTil - zTil‖ ^ 2 + 2 * lam * η ≤ σ * ‖zTil - wTil‖ ^ 2

/-- Definitional unfolding of `IsApproxSubdiffAHPEStep`. -/
theorem isApproxSubdiffAHPEStep_def (φ : H → EReal) (σ lam : ℝ) (zTil wTil u : H) (η : ℝ) :
    IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η =
      (0 < lam ∧ u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil ∧
        ‖lam • u + wTil - zTil‖ ^ 2 + 2 * lam * η ≤ σ * ‖zTil - wTil‖ ^ 2) := by rfl

/-- Characterization of `IsApproxSubdiffAHPEStep` as an explicit conjunction. -/
@[grind =] theorem isApproxSubdiffAHPEStep_iff :
    IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η ↔
      0 < lam ∧ u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil ∧
        ‖lam • u + wTil - zTil‖ ^ 2 + 2 * lam * η ≤ σ * ‖zTil - wTil‖ ^ 2 := by exact Iff.rfl

/-- Positivity of the proximal stepsize `lam` in `IsApproxSubdiffAHPEStep`. -/
theorem IsApproxSubdiffAHPEStep.lam_pos (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η) :
    0 < lam := h.1

/-- Approximate-subdifferential membership in `IsApproxSubdiffAHPEStep`. -/
theorem IsApproxSubdiffAHPEStep.mem_approxSubdifferential
    (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η) :
    u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil := h.2.1

/-- Relative-error proximal residual bound in `IsApproxSubdiffAHPEStep`. -/
theorem IsApproxSubdiffAHPEStep.norm_sq_add_le (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η) :
    ‖lam • u + wTil - zTil‖ ^ 2 + 2 * lam * η ≤ σ * ‖zTil - wTil‖ ^ 2 := h.2.2

/-- Nonnegativity of the subgradient tolerance `η` in `IsApproxSubdiffAHPEStep`. -/
theorem IsApproxSubdiffAHPEStep.eta_nonneg (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η) :
    0 ≤ η := TauCeti.nonneg_of_mem_epsSubdifferential (innerₗ H) h.mem_approxSubdifferential

/-- Monotonicity of `IsApproxSubdiffAHPEStep` in the relative-error parameter `σ`. -/
theorem IsApproxSubdiffAHPEStep.mono_sigma (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η)
    (hσ : σ ≤ σ') : IsApproxSubdiffAHPEStep φ σ' lam zTil wTil u η :=
  ⟨h.lam_pos, h.mem_approxSubdifferential,
    h.norm_sq_add_le.trans (mul_le_mul_of_nonneg_right hσ (sq_nonneg _))⟩

/-- The objective `φ` does not take `⊥` at `wTil`. -/
theorem IsApproxSubdiffAHPEStep.wTil_ne_bot (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η) :
    φ wTil ≠ ⊥ := TauCeti.ne_bot_of_mem_epsSubdifferential (innerₗ H) h.mem_approxSubdifferential

/-- The trial point `wTil` belongs to the effective domain `φ wTil ≠ ⊤`. -/
theorem IsApproxSubdiffAHPEStep.wTil_ne_top (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η) :
    φ wTil ≠ ⊤ := TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) h.mem_approxSubdifferential

/-- Any objective admitting an `IsApproxSubdiffAHPEStep` never takes the value `⊥`. -/
theorem IsApproxSubdiffAHPEStep.apply_ne_bot (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η)
    (x : H) : φ x ≠ ⊥ :=
  TauCeti.apply_ne_bot_of_mem_epsSubdifferential (innerₗ H) h.mem_approxSubdifferential x

/-- **Forward regularized approximate-subdifferential inclusion**: if `0 < lam` and `u` belongs to
the `η`-subdifferential of `φ` at `wTil`, then `lam • u + wTil - zTil` belongs to the
`(lam * η)`-subdifferential of `x ↦ (lam : EReal) * φ x + (‖x - zTil‖^2 / 2 : ℝ)` at `wTil`. -/
theorem mem_epsSubdifferential_proxReg (zTil : H) (hlam : 0 < lam)
    (hu : u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil) :
    lam • u + wTil - zTil ∈ TauCeti.epsSubdifferential (innerₗ H)
      (fun x ↦ (lam : EReal) * φ x + ((‖x - zTil‖ ^ 2 / 2 : ℝ) : EReal)) (lam * η) wTil := by
  have hw_ne_top : φ wTil ≠ ⊤ := TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) hu
  have hw_ne_bot : φ wTil ≠ ⊥ := TauCeti.ne_bot_of_mem_epsSubdifferential (innerₗ H) hu
  have hw_coe : (lam : EReal) * φ wTil + ((‖wTil - zTil‖ ^ 2 / 2 : ℝ) : EReal) =
      ((lam * (φ wTil).toReal + ‖wTil - zTil‖ ^ 2 / 2 : ℝ) : EReal) := by
    conv_lhs =>
      rw [← EReal.coe_toReal hw_ne_top hw_ne_bot, ← EReal.coe_mul, ← EReal.coe_add]
  rw [TauCeti.mem_epsSubdifferential_iff]
  refine ⟨hw_coe ▸ EReal.coe_ne_bot _, hw_coe ▸ EReal.coe_ne_top _, fun x ↦ ?_⟩
  rcases eq_or_ne (φ x) ⊤ with hx | hx
  · rw [hx, EReal.coe_mul_top_of_pos hlam, EReal.top_add_coe]; exact le_top
  · have hx_ne_bot : φ x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_epsSubdifferential (innerₗ H) hu x
    have hx_coe : (lam : EReal) * φ x + ((‖x - zTil‖ ^ 2 / 2 : ℝ) : EReal) =
        ((lam * (φ x).toReal + ‖x - zTil‖ ^ 2 / 2 : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hx hx_ne_bot, ← EReal.coe_mul, ← EReal.coe_add]
    rw [hw_coe, hx_coe, ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]
    have hsub := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ H) hu hx
    rw [innerₗ_apply_apply] at hsub
    have hpol : ‖x - zTil‖ ^ 2 =
        ‖wTil - zTil‖ ^ 2 + 2 * ⟪x - wTil, wTil - zTil⟫_ℝ + ‖x - wTil‖ ^ 2 := by
      rw [show x - zTil = (wTil - zTil) + (x - wTil) by abel,
        norm_add_sq_real (wTil - zTil) (x - wTil), real_inner_comm]
    have hin : ⟪x - wTil, lam • u + wTil - zTil⟫_ℝ =
        lam * ⟪x - wTil, u⟫_ℝ + ⟪x - wTil, wTil - zTil⟫_ℝ := by
      rw [add_sub_assoc, inner_add_right, real_inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left hsub hlam.le, sq_nonneg ‖x - wTil‖]

/-- **Forward regularized approximate-subdifferential inclusion**: if `(zTil, wTil, u, η)` is a
`(σ, lam)`-relative-error A-HPE step for `φ`, then `lam • u + wTil - zTil` belongs to the
`(lam * η)`-subdifferential of `x ↦ (lam : EReal) * φ x + (‖x - zTil‖^2 / 2 : ℝ)` at `wTil`. -/
theorem approxSubdiff_proxReg_of_isApproxSubdiffAHPEStep
    (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η) :
    lam • u + wTil - zTil ∈ TauCeti.epsSubdifferential (innerₗ H)
      (fun x ↦ (lam : EReal) * φ x + ((‖x - zTil‖ ^ 2 / 2 : ℝ) : EReal)) (lam * η) wTil :=
  mem_epsSubdifferential_proxReg zTil h.lam_pos h.mem_approxSubdifferential

/-- **Exact relative proximal accuracy inequality**: for any `zHat` in the effective domain of `φ`,
a `(σ, lam)`-relative-error A-HPE step controls the proximal-regularized objective gap plus
`‖lam • u + zHat - zTil‖ ^ 2` by `σ * ‖zTil - wTil‖ ^ 2`. -/
theorem norm_sq_add_proxSub_le_of_isApproxSubdiffAHPEStep
    (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η) {zHat : H} (hzHat : φ zHat ≠ ⊤) :
    ‖lam • u + zHat - zTil‖ ^ 2 +
      2 * lam * (((φ wTil).toReal + ‖wTil - zTil‖ ^ 2 / (2 * lam)) -
        ((φ zHat).toReal + ‖zHat - zTil‖ ^ 2 / (2 * lam))) ≤ σ * ‖zTil - wTil‖ ^ 2 := by
  have hlam := h.lam_pos
  have hsub := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ H)
    h.mem_approxSubdifferential hzHat
  rw [innerₗ_apply_apply] at hsub
  have hmul : 2 * lam * ((φ wTil).toReal - (φ zHat).toReal) +
      2 * ⟪zHat - wTil, lam • u⟫_ℝ - 2 * lam * η ≤ 0 := by rw [real_inner_smul_right]; nlinarith
  have hpol1 : ‖zHat - zTil‖ ^ 2 =
      ‖wTil - zTil‖ ^ 2 + 2 * ⟪zHat - wTil, wTil - zTil⟫_ℝ + ‖zHat - wTil‖ ^ 2 := by
    rw [show zHat - zTil = (wTil - zTil) + (zHat - wTil) by abel,
      norm_add_sq_real (wTil - zTil) (zHat - wTil), real_inner_comm]
  have hpol2 : ‖lam • u + zHat - zTil‖ ^ 2 = ‖lam • u + wTil - zTil‖ ^ 2 +
      2 * ⟪zHat - wTil, lam • u + wTil - zTil⟫_ℝ + ‖zHat - wTil‖ ^ 2 := by
    rw [show lam • u + zHat - zTil = (lam • u + wTil - zTil) + (zHat - wTil) by abel,
      norm_add_sq_real (lam • u + wTil - zTil) (zHat - wTil), real_inner_comm]
  have hdiv : 2 * lam * (((φ wTil).toReal + ‖wTil - zTil‖ ^ 2 / (2 * lam)) -
      ((φ zHat).toReal + ‖zHat - zTil‖ ^ 2 / (2 * lam))) =
      2 * lam * ((φ wTil).toReal - (φ zHat).toReal) + (‖wTil - zTil‖ ^ 2 - ‖zHat - zTil‖ ^ 2) := by
    field_simp [hlam.ne']; ring
  linarith [h.norm_sq_add_le, show ⟪zHat - wTil, lam • u + wTil - zTil⟫_ℝ =
    ⟪zHat - wTil, lam • u⟫_ℝ + ⟪zHat - wTil, wTil - zTil⟫_ℝ by rw [add_sub_assoc, inner_add_right]]

/-- **Relative proximal objective bound**: for any `zHat` with `φ zHat ≠ ⊤`, a
`(σ, lam)`-relative-error A-HPE step satisfies `(φ wTil + ‖wTil - zTil‖^2 / (2 * lam)) -
(φ zHat + ‖zHat - zTil‖^2 / (2 * lam)) ≤ (σ / (2 * lam)) * ‖zTil - wTil‖^2`. -/
theorem proxSub_le_of_isApproxSubdiffAHPEStep
    (h : IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η) {zHat : H} (hzHat : φ zHat ≠ ⊤) :
    ((φ wTil).toReal + ‖wTil - zTil‖ ^ 2 / (2 * lam)) -
      ((φ zHat).toReal + ‖zHat - zTil‖ ^ 2 / (2 * lam)) ≤ σ / (2 * lam) * ‖zTil - wTil‖ ^ 2 := by
  have hlam := h.lam_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < 2 * lam by positivity)]
  linarith [norm_sq_add_proxSub_le_of_isApproxSubdiffAHPEStep h hzHat,
    sq_nonneg ‖lam • u + zHat - zTil‖]

end ApproxSubdiffAHPEStep

/-! ### Monteiro–Svaiter constant-stepsize weight recurrence -/
section AHPEWeights

/-- Cumulative weight sequence $B_k$ for the constant-stepsize Monteiro–Svaiter A-HPE method:
$B_0 = 0$ and $B_{k+1} = B_k + (\lambda + \sqrt{\lambda^2 + 4 \lambda B_k}) / 2$. -/
def ahpeCumWeight (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ahpeCumWeight lam k + (lam + Real.sqrt (lam ^ 2 + 4 * lam * ahpeCumWeight lam k)) / 2

/-- Per-step weight sequence $b_k = (\lambda + \sqrt{\lambda^2 + 4 \lambda B_k}) / 2$ for the
constant-stepsize Monteiro–Svaiter A-HPE method. -/
def ahpeStepWeight (lam : ℝ) (k : ℕ) : ℝ :=
  (lam + Real.sqrt (lam ^ 2 + 4 * lam * ahpeCumWeight lam k)) / 2

/-- Definitional unfolding of `ahpeCumWeight`. -/
theorem ahpeCumWeight_def (lam : ℝ) (k : ℕ) :
    ahpeCumWeight lam k = match k with
      | 0 => 0
      | n + 1 =>
        ahpeCumWeight lam n + (lam + Real.sqrt (lam ^ 2 + 4 * lam * ahpeCumWeight lam n)) / 2 := by
  cases k <;> rfl

/-- Initial cumulative weight `ahpeCumWeight lam 0 = 0`. -/
@[simp, grind =] theorem ahpeCumWeight_zero (lam : ℝ) : ahpeCumWeight lam 0 = 0 := by rfl

/-- Definitional unfolding of `ahpeStepWeight`. -/
theorem ahpeStepWeight_def (lam : ℝ) (k : ℕ) :
    ahpeStepWeight lam k = (lam + Real.sqrt (lam ^ 2 + 4 * lam * ahpeCumWeight lam k)) / 2 := by
  rfl

/-- One-step recurrence `ahpeCumWeight lam (k + 1) = ahpeCumWeight lam k + ahpeStepWeight lam k`. -/
@[simp, grind =] theorem ahpeCumWeight_succ (lam : ℝ) (k : ℕ) :
    ahpeCumWeight lam (k + 1) = ahpeCumWeight lam k + ahpeStepWeight lam k := by rfl

/-- Nonnegativity of `ahpeStepWeight lam k` for `0 ≤ lam`. -/
theorem ahpeStepWeight_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ ahpeStepWeight lam k := by
  rw [ahpeStepWeight_def]; positivity

/-- Strict positivity of `ahpeStepWeight lam k` for `0 < lam`. -/
theorem ahpeStepWeight_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : 0 < ahpeStepWeight lam k := by
  rw [ahpeStepWeight_def]; linarith [Real.sqrt_nonneg (lam ^ 2 + 4 * lam * ahpeCumWeight lam k)]

/-- Nonnegativity of `ahpeCumWeight lam k` for `0 ≤ lam`. -/
theorem ahpeCumWeight_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : ∀ k : ℕ, 0 ≤ ahpeCumWeight lam k
  | 0 => le_rfl
  | k + 1 => add_nonneg (ahpeCumWeight_nonneg hlam k) (ahpeStepWeight_nonneg hlam k)

/-- Strict positivity of `ahpeCumWeight lam k` for `0 < lam` and `0 < k`. -/
theorem ahpeCumWeight_pos_of_pos {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 0 < k) :
    0 < ahpeCumWeight lam k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact add_pos_of_nonneg_of_pos (ahpeCumWeight_nonneg hlam.le n) (ahpeStepWeight_pos hlam n)

/-- Exact Monteiro–Svaiter quadratic weight coupling identity: for `0 ≤ lam`,
`ahpeStepWeight lam k ^ 2 = lam * ahpeCumWeight lam (k + 1)`. -/
theorem ahpeStepWeight_sq_eq {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    ahpeStepWeight lam k ^ 2 = lam * ahpeCumWeight lam (k + 1) := by
  have hB : 0 ≤ ahpeCumWeight lam k := ahpeCumWeight_nonneg hlam k
  set S := Real.sqrt (lam ^ 2 + 4 * lam * ahpeCumWeight lam k)
  have hS : S ^ 2 = lam ^ 2 + 4 * lam * ahpeCumWeight lam k := Real.sq_sqrt (by positivity)
  rw [ahpeCumWeight_succ, ahpeStepWeight_def]
  calc ((lam + S) / 2) ^ 2 = (lam ^ 2 + 2 * lam * S + (lam ^ 2 + 4 * lam * ahpeCumWeight lam k)) / 4
        := by rw [← hS]; ring
    _ = lam * (ahpeCumWeight lam k + (lam + S) / 2) := by ring

/-- Quadratic lower bound `lam * k^2 / 4 ≤ ahpeCumWeight lam k` for `0 ≤ lam` and all `k : ℕ`. -/
theorem ahpeCumWeight_ge_mul_sq_div_four {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ k : ℕ, lam * (k : ℝ) ^ 2 / 4 ≤ ahpeCumWeight lam k
  | 0 => by simp
  | k + 1 => by
    have ih := ahpeCumWeight_ge_mul_sq_div_four hlam k
    have hsqrt_ge : lam * (k : ℝ) ≤ Real.sqrt (lam ^ 2 + 4 * lam * ahpeCumWeight lam k) := by
      rw [← Real.sqrt_sq (show 0 ≤ lam * (k : ℝ) by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg lam])
    rw [ahpeCumWeight_succ, Nat.cast_add, Nat.cast_one]
    exact (show lam * ((k : ℝ) + 1) ^ 2 / 4 ≤ lam * (k : ℝ) ^ 2 / 4 + lam * ((k : ℝ) + 1) / 2 by
      nlinarith).trans (add_le_add ih (by rw [ahpeStepWeight_def]; linarith))

end AHPEWeights

/-! ### Composite A-HPE execution and $O(1 / (\lambda k^2))$ Lyapunov rate -/
section ApproxSubdiffAHPEExecution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {φ : H → EReal} {σ lam : ℝ} {w z zTil wTil u : ℕ → H} {η : ℕ → ℝ}

/-- Trajectory predicate for the constant-stepsize Monteiro–Svaiter A-HPE method with
approximate subdifferentials: `φ (w 0) ≠ ⊤`, `φ` never takes `⊥`, `z 0 = w 0`, and at every
iteration `k`, `zTil (k + 1)` is the `(B_k, b_k)` convex combination of `w k` and `z k`,
`(zTil (k + 1), wTil (k + 1), u (k + 1), η (k + 1))` is a `(σ, lam)`-relative-error A-HPE step,
`z (k + 1) = z k - b_k • u (k + 1)`, and `w (k + 1) ∈ {w k, wTil (k + 1)}` achieves at most the
minimum of `φ (w k)` and `φ (wTil (k + 1))`. -/
def IsApproxSubdiffAHPEExecution (φ : H → EReal) (σ lam : ℝ)
    (w z zTil wTil u : ℕ → H) (η : ℕ → ℝ) : Prop :=
  φ (w 0) ≠ ⊤ ∧ (∀ x, φ x ≠ ⊥) ∧ z 0 = w 0 ∧ ∀ k : ℕ,
    zTil (k + 1) = (ahpeCumWeight lam k / ahpeCumWeight lam (k + 1)) • w k +
      (ahpeStepWeight lam k / ahpeCumWeight lam (k + 1)) • z k ∧
    IsApproxSubdiffAHPEStep φ σ lam (zTil (k + 1)) (wTil (k + 1)) (u (k + 1)) (η (k + 1)) ∧
    z (k + 1) = z k - ahpeStepWeight lam k • u (k + 1) ∧
    (w (k + 1) = w k ∨ w (k + 1) = wTil (k + 1)) ∧
    φ (w (k + 1)) ≤ φ (w k) ∧ φ (w (k + 1)) ≤ φ (wTil (k + 1))

/-- Definitional unfolding of `IsApproxSubdiffAHPEExecution`. -/
theorem isApproxSubdiffAHPEExecution_def (φ : H → EReal) (σ lam : ℝ)
    (w z zTil wTil u : ℕ → H) (η : ℕ → ℝ) :
    IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η =
      (φ (w 0) ≠ ⊤ ∧ (∀ x, φ x ≠ ⊥) ∧ z 0 = w 0 ∧ ∀ k : ℕ,
        zTil (k + 1) = (ahpeCumWeight lam k / ahpeCumWeight lam (k + 1)) • w k +
          (ahpeStepWeight lam k / ahpeCumWeight lam (k + 1)) • z k ∧
        IsApproxSubdiffAHPEStep φ σ lam (zTil (k + 1)) (wTil (k + 1)) (u (k + 1)) (η (k + 1)) ∧
        z (k + 1) = z k - ahpeStepWeight lam k • u (k + 1) ∧
        (w (k + 1) = w k ∨ w (k + 1) = wTil (k + 1)) ∧
        φ (w (k + 1)) ≤ φ (w k) ∧ φ (w (k + 1)) ≤ φ (wTil (k + 1))) := by rfl

/-- Characterization of `IsApproxSubdiffAHPEExecution` as an explicit conjunction. -/
theorem isApproxSubdiffAHPEExecution_iff :
    IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η ↔
      φ (w 0) ≠ ⊤ ∧ (∀ x, φ x ≠ ⊥) ∧ z 0 = w 0 ∧ ∀ k : ℕ,
        zTil (k + 1) = (ahpeCumWeight lam k / ahpeCumWeight lam (k + 1)) • w k +
          (ahpeStepWeight lam k / ahpeCumWeight lam (k + 1)) • z k ∧
        IsApproxSubdiffAHPEStep φ σ lam (zTil (k + 1)) (wTil (k + 1)) (u (k + 1)) (η (k + 1)) ∧
        z (k + 1) = z k - ahpeStepWeight lam k • u (k + 1) ∧
        (w (k + 1) = w k ∨ w (k + 1) = wTil (k + 1)) ∧
        φ (w (k + 1)) ≤ φ (w k) ∧ φ (w (k + 1)) ≤ φ (wTil (k + 1)) := by exact Iff.rfl

/-- Initial primal iterate feasibility `φ (w 0) ≠ ⊤` in `IsApproxSubdiffAHPEExecution`. -/
theorem IsApproxSubdiffAHPEExecution.w_zero_ne_top
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) : φ (w 0) ≠ ⊤ := h.1

/-- Never-`⊥` property `φ x ≠ ⊥` along `IsApproxSubdiffAHPEExecution`. -/
theorem IsApproxSubdiffAHPEExecution.apply_ne_bot
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) (x : H) : φ x ≠ ⊥ := h.2.1 x

/-- Initial dual-center equality `z 0 = w 0` in `IsApproxSubdiffAHPEExecution`. -/
theorem IsApproxSubdiffAHPEExecution.z_zero_eq
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) : z 0 = w 0 := h.2.2.1

/-- Convex-combination formula for `zTil (k + 1)` in `IsApproxSubdiffAHPEExecution`. -/
theorem IsApproxSubdiffAHPEExecution.zTil_succ
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) (k : ℕ) :
    zTil (k + 1) = (ahpeCumWeight lam k / ahpeCumWeight lam (k + 1)) • w k +
      (ahpeStepWeight lam k / ahpeCumWeight lam (k + 1)) • z k := (h.2.2.2 k).1

/-- Per-iteration `IsApproxSubdiffAHPEStep` certificate in `IsApproxSubdiffAHPEExecution`. -/
theorem IsApproxSubdiffAHPEExecution.step
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) (k : ℕ) :
    IsApproxSubdiffAHPEStep φ σ lam (zTil (k + 1)) (wTil (k + 1)) (u (k + 1)) (η (k + 1)) :=
  (h.2.2.2 k).2.1

/-- Dual-center update `z (k + 1) = z k - b_k • u (k + 1)` in `IsApproxSubdiffAHPEExecution`. -/
theorem IsApproxSubdiffAHPEExecution.z_succ
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) (k : ℕ) :
    z (k + 1) = z k - ahpeStepWeight lam k • u (k + 1) := (h.2.2.2 k).2.2.1

/-- Primal iterate selection `w (k + 1) ∈ {w k, wTil (k + 1)}` in `IsApproxSubdiffAHPEExecution`. -/
theorem IsApproxSubdiffAHPEExecution.w_succ_eq_or
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) (k : ℕ) :
    w (k + 1) = w k ∨ w (k + 1) = wTil (k + 1) := (h.2.2.2 k).2.2.2.1

/-- Monotone descent `φ (w (k + 1)) ≤ φ (w k)` in `IsApproxSubdiffAHPEExecution`. -/
theorem IsApproxSubdiffAHPEExecution.apply_w_succ_le_w
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) (k : ℕ) :
    φ (w (k + 1)) ≤ φ (w k) := (h.2.2.2 k).2.2.2.2.1

/-- Trial-point domination `φ (w (k + 1)) ≤ φ (wTil (k + 1))` in `IsApproxSubdiffAHPEExecution`. -/
theorem IsApproxSubdiffAHPEExecution.apply_w_succ_le_wTil
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) (k : ℕ) :
    φ (w (k + 1)) ≤ φ (wTil (k + 1)) := (h.2.2.2 k).2.2.2.2.2

/-- Strict positivity of `lam` along any `IsApproxSubdiffAHPEExecution`. -/
theorem IsApproxSubdiffAHPEExecution.lam_pos
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) : 0 < lam := (h.step 0).lam_pos

/-- Every primal iterate `w k` of an `IsApproxSubdiffAHPEExecution` satisfies `φ (w k) ≠ ⊤`. -/
theorem IsApproxSubdiffAHPEExecution.w_ne_top
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) : ∀ k : ℕ, φ (w k) ≠ ⊤
  | 0 => h.w_zero_ne_top
  | k + 1 => ne_top_of_le_ne_top (h.step k).wTil_ne_top (h.apply_w_succ_le_wTil k)

/-- **One-step A-HPE Lyapunov inequality** with approximate subdifferentials: for any `xStar` with
`φ xStar ≠ ⊤` and every iteration `k`, `‖z_{k+1} - x_*‖^2 + 2 B_{k+1} (φ(w_{k+1}) - φ(x_*)) +
(B_{k+1} (1 - σ) / lam) ‖w̃_{k+1} - z̃_{k+1}‖^2 ≤ ‖z_k - x_*‖^2 + 2 B_k (φ(w_k) - φ(x_*))`. -/
theorem approxSubdiffAHPE_lyapunov_succ
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η)
    {xStar : H} (hxStar : φ xStar ≠ ⊤) (k : ℕ) :
    ‖z (k + 1) - xStar‖ ^ 2 +
      2 * ahpeCumWeight lam (k + 1) * ((φ (w (k + 1))).toReal - (φ xStar).toReal) +
      ahpeCumWeight lam (k + 1) * (1 - σ) / lam * ‖wTil (k + 1) - zTil (k + 1)‖ ^ 2 ≤
      ‖z k - xStar‖ ^ 2 + 2 * ahpeCumWeight lam k * ((φ (w k)).toReal - (φ xStar).toReal) := by
  have hlam : 0 < lam := h.lam_pos; have hstep := h.step k
  set Bk := ahpeCumWeight lam k; set bk := ahpeStepWeight lam k
  set Bk1 := ahpeCumWeight lam (k + 1); have hBk_nn : 0 ≤ Bk := ahpeCumWeight_nonneg hlam.le k
  have hbk_pos : 0 < bk := ahpeStepWeight_pos hlam k
  have hBk1_eq : Bk1 = Bk + bk := ahpeCumWeight_succ lam k
  have hBk1_pos : 0 < Bk1 := ahpeCumWeight_pos_of_pos hlam (Nat.succ_pos k)
  have hsq : bk ^ 2 = lam * Bk1 := ahpeStepWeight_sq_eq hlam.le k
  have hsub_wk := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ H)
    hstep.mem_approxSubdifferential (h.w_ne_top k)
  have hsub_star := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ H)
    hstep.mem_approxSubdifferential hxStar
  rw [innerₗ_apply_apply] at hsub_wk hsub_star
  have hw_le : (φ (w (k + 1))).toReal ≤ (φ (wTil (k + 1))).toReal :=
    EReal.toReal_le_toReal (h.apply_w_succ_le_wTil k) (h.apply_ne_bot _) hstep.wTil_ne_top
  have hzTil_comb : Bk • w k + bk • z k = Bk1 • zTil (k + 1) := by
    rw [h.zTil_succ k, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hBk1_pos.ne', mul_div_cancel₀ _ hBk1_pos.ne']
  have hvec : Bk1 • wTil (k + 1) - Bk • w k - bk • xStar =
      Bk1 • (wTil (k + 1) - zTil (k + 1)) + bk • (z k - xStar) := by
    rw [eq_sub_of_add_eq hzTil_comb, smul_sub, smul_sub]; abel
  have hcomb_inner :
      Bk1 * ⟪wTil (k + 1) - zTil (k + 1), u (k + 1)⟫_ℝ + bk * ⟪z k - xStar, u (k + 1)⟫_ℝ =
        -(Bk * ⟪w k - wTil (k + 1), u (k + 1)⟫_ℝ + bk * ⟪xStar - wTil (k + 1), u (k + 1)⟫_ℝ) := by
    have hv : Bk • (w k - wTil (k + 1)) + bk • (xStar - wTil (k + 1)) =
        -(Bk1 • wTil (k + 1) - Bk • w k - bk • xStar) := by
      rw [hBk1_eq, add_smul, smul_sub, smul_sub]; abel
    calc Bk1 * ⟪wTil (k + 1) - zTil (k + 1), u (k + 1)⟫_ℝ + bk * ⟪z k - xStar, u (k + 1)⟫_ℝ
        = ⟪Bk1 • (wTil (k + 1) - zTil (k + 1)) + bk • (z k - xStar), u (k + 1)⟫_ℝ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = -⟪Bk • (w k - wTil (k + 1)) + bk • (xStar - wTil (k + 1)), u (k + 1)⟫_ℝ := by
          rw [← hvec, hv, inner_neg_left, neg_neg]
      _ = -(Bk * ⟪w k - wTil (k + 1), u (k + 1)⟫_ℝ + bk * ⟪xStar - wTil (k + 1), u (k + 1)⟫_ℝ) := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hobj_comb : 2 * Bk1 * ((φ (wTil (k + 1))).toReal - (φ xStar).toReal) -
      2 * Bk * ((φ (w k)).toReal - (φ xStar).toReal) ≤
      2 * Bk1 * ⟪wTil (k + 1) - zTil (k + 1), u (k + 1)⟫_ℝ +
        2 * bk * ⟪z k - xStar, u (k + 1)⟫_ℝ + 2 * Bk1 * η (k + 1) := by
    have hsum := add_le_add
      (mul_le_mul_of_nonneg_left (show (φ (wTil (k + 1))).toReal - (φ (w k)).toReal ≤
        -⟪w k - wTil (k + 1), u (k + 1)⟫_ℝ + η (k + 1) by linarith) hBk_nn)
      (mul_le_mul_of_nonneg_left (show (φ (wTil (k + 1))).toReal - (φ xStar).toReal ≤
        -⟪xStar - wTil (k + 1), u (k + 1)⟫_ℝ + η (k + 1) by linarith) hbk_pos.le)
    have hlhs : 2 * Bk1 * ((φ (wTil (k + 1))).toReal - (φ xStar).toReal) -
        2 * Bk * ((φ (w k)).toReal - (φ xStar).toReal) =
        2 * (Bk * ((φ (wTil (k + 1))).toReal - (φ (w k)).toReal) +
          bk * ((φ (wTil (k + 1))).toReal - (φ xStar).toReal)) := by rw [hBk1_eq]; ring
    linarith [congrArg (2 * ·) hcomb_inner, show 2 * (Bk * (-⟪w k - wTil (k + 1), u (k + 1)⟫_ℝ +
      η (k + 1)) + bk * (-⟪xStar - wTil (k + 1), u (k + 1)⟫_ℝ + η (k + 1))) =
      2 * -(Bk * ⟪w k - wTil (k + 1), u (k + 1)⟫_ℝ + bk * ⟪xStar - wTil (k + 1), u (k + 1)⟫_ℝ) +
        2 * (Bk + bk) * η (k + 1) by ring, show 2 * Bk1 * η (k + 1) = 2 * (Bk + bk) * η (k + 1) by
          rw [hBk1_eq]]
  have hnorm_z : ‖z (k + 1) - xStar‖ ^ 2 - ‖z k - xStar‖ ^ 2 =
      -2 * bk * ⟪z k - xStar, u (k + 1)⟫_ℝ + bk ^ 2 * ‖u (k + 1)‖ ^ 2 := by
    rw [h.z_succ k, show z k - bk • u (k + 1) - xStar = (z k - xStar) - bk • u (k + 1) by abel,
      norm_sub_sq_real (z k - xStar) (bk • u (k + 1)), real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg hbk_pos.le, mul_pow]; ring
  have hquad_u : ‖lam • u (k + 1) + wTil (k + 1) - zTil (k + 1)‖ ^ 2 =
      lam ^ 2 * ‖u (k + 1)‖ ^ 2 + 2 * lam * ⟪wTil (k + 1) - zTil (k + 1), u (k + 1)⟫_ℝ +
        ‖wTil (k + 1) - zTil (k + 1)‖ ^ 2 := by
    rw [add_sub_assoc, norm_add_sq_real (lam • u (k + 1)) (wTil (k + 1) - zTil (k + 1)),
      norm_smul, Real.norm_of_nonneg hlam.le, mul_pow, real_inner_smul_left,
      real_inner_comm (wTil (k + 1) - zTil (k + 1)) (u (k + 1))]; ring
  have hres : 2 * Bk1 * ⟪wTil (k + 1) - zTil (k + 1), u (k + 1)⟫_ℝ +
      lam * Bk1 * ‖u (k + 1)‖ ^ 2 + 2 * Bk1 * η (k + 1) ≤
      -(Bk1 * (1 - σ) / lam * ‖wTil (k + 1) - zTil (k + 1)‖ ^ 2) := by
    have hle := hstep.norm_sq_add_le; rw [norm_sub_rev (zTil (k + 1)) (wTil (k + 1))] at hle
    have hmul_B := mul_le_mul_of_nonneg_left
      (show ‖lam • u (k + 1) + wTil (k + 1) - zTil (k + 1)‖ ^ 2 +
        2 * lam * η (k + 1) - ‖wTil (k + 1) - zTil (k + 1)‖ ^ 2 ≤
        (σ - 1) * ‖wTil (k + 1) - zTil (k + 1)‖ ^ 2 by rw [sub_one_mul]; linarith)
      (div_pos hBk1_pos hlam).le
    have hlhs_eq : Bk1 / lam * (‖lam • u (k + 1) + wTil (k + 1) - zTil (k + 1)‖ ^ 2 +
        2 * lam * η (k + 1) - ‖wTil (k + 1) - zTil (k + 1)‖ ^ 2) =
        2 * Bk1 * ⟪wTil (k + 1) - zTil (k + 1), u (k + 1)⟫_ℝ +
          lam * Bk1 * ‖u (k + 1)‖ ^ 2 + 2 * Bk1 * η (k + 1) := by
      rw [hquad_u]; field_simp [hlam.ne']; ring
    have hrhs_eq : Bk1 / lam * ((σ - 1) * ‖wTil (k + 1) - zTil (k + 1)‖ ^ 2) =
        -(Bk1 * (1 - σ) / lam * ‖wTil (k + 1) - zTil (k + 1)‖ ^ 2) := by
      field_simp [hlam.ne']; ring
    linarith
  have hw_term := mul_le_mul_of_nonneg_left (sub_le_sub_right hw_le (φ xStar).toReal)
    (show 0 ≤ 2 * Bk1 by positivity)
  rw [hsq] at hnorm_z; linarith

/-- Telescoped A-HPE potential bound for `σ ≤ 1`: for every `k : ℕ` and `xStar` with `φ xStar ≠ ⊤`,
`‖z k - xStar‖ ^ 2 + 2 * ahpeCumWeight lam k * ((φ (w k)).toReal - (φ xStar).toReal) ≤
‖w 0 - xStar‖ ^ 2`. -/
theorem approxSubdiffAHPE_lyapunov_le_norm_sq
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η)
    (hσ : σ ≤ 1) {xStar : H} (hxStar : φ xStar ≠ ⊤) :
    ∀ k : ℕ, ‖z k - xStar‖ ^ 2 + 2 * ahpeCumWeight lam k * ((φ (w k)).toReal - (φ xStar).toReal) ≤
      ‖w 0 - xStar‖ ^ 2
  | 0 => by simp [h.z_zero_eq]
  | k + 1 => by
    have ih := approxSubdiffAHPE_lyapunov_le_norm_sq h hσ hxStar k
    have hlyap := approxSubdiffAHPE_lyapunov_succ h hxStar k
    have hlam := h.lam_pos; have hB := ahpeCumWeight_nonneg hlam.le (k + 1)
    linarith [show 0 ≤ ahpeCumWeight lam (k + 1) * (1 - σ) / lam *
      ‖wTil (k + 1) - zTil (k + 1)‖ ^ 2 by
      have : 0 ≤ 1 - σ := sub_nonneg.2 hσ
      positivity]

/-- **Cumulative-weight A-HPE gap bound**: for `1 ≤ k`, `σ ≤ 1`, and `φ xStar ≠ ⊤`,
`(φ (w k)).toReal - (φ xStar).toReal ≤ ‖w 0 - xStar‖ ^ 2 / (2 * ahpeCumWeight lam k)`. -/
theorem approxSubdiffAHPE_sub_le_div_cumWeight
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η)
    {k : ℕ} (hk : 1 ≤ k) (hσ : σ ≤ 1) {xStar : H} (hxStar : φ xStar ≠ ⊤) :
    (φ (w k)).toReal - (φ xStar).toReal ≤ ‖w 0 - xStar‖ ^ 2 / (2 * ahpeCumWeight lam k) := by
  have hBk : 0 < ahpeCumWeight lam k := ahpeCumWeight_pos_of_pos h.lam_pos hk
  rw [le_div_iff₀ (show 0 < 2 * ahpeCumWeight lam k by positivity)]
  linarith [approxSubdiffAHPE_lyapunov_le_norm_sq h hσ hxStar k, sq_nonneg ‖z k - xStar‖]

private lemma div_two_cumWeight_le_two_div_lam_sq {lam : ℝ} (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) {num : ℝ} (hnum : 0 ≤ num) :
    num / (2 * ahpeCumWeight lam k) ≤ 2 * num / (lam * (k : ℝ) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hB_ge := ahpeCumWeight_ge_mul_sq_div_four hlam.le k
  calc num / (2 * ahpeCumWeight lam k) ≤ num / (lam * (k : ℝ) ^ 2 / 2) :=
        div_le_div_of_nonneg_left hnum (by positivity) (by linarith)
    _ = 2 * num / (lam * (k : ℝ) ^ 2) := by field_simp [hlam.ne', hk_pos.ne']

/-- **$O(1 / (\lambda k^2))$ A-HPE convergence rate**: for `1 ≤ k`, `σ ≤ 1`, and `φ xStar ≠ ⊤`,
`(φ (w k)).toReal - (φ xStar).toReal ≤ 2 * ‖w 0 - xStar‖ ^ 2 / (lam * (k : ℝ) ^ 2)`. -/
theorem approxSubdiffAHPE_sub_le
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η)
    {k : ℕ} (hk : 1 ≤ k) (hσ : σ ≤ 1) {xStar : H} (hxStar : φ xStar ≠ ⊤) :
    (φ (w k)).toReal - (φ xStar).toReal ≤ 2 * ‖w 0 - xStar‖ ^ 2 / (lam * (k : ℝ) ^ 2) :=
  (approxSubdiffAHPE_sub_le_div_cumWeight h hk hσ hxStar).trans
    (div_two_cumWeight_le_two_div_lam_sq h.lam_pos hk (sq_nonneg _))

/-- **Cumulative-weight A-HPE optimal-set distance bound**: for `1 ≤ k`, `σ ≤ 1`, and any
global minimizer `xStar ∈ {y | φ y ≠ ⊤ ∧ ∀ x, φ y ≤ φ x}`,
`(φ (w k)).toReal - (φ xStar).toReal ≤ Metric.infDist (w 0) S ^ 2 / (2 * ahpeCumWeight lam k)`. -/
theorem approxSubdiffAHPE_sub_infDist_le_div_cumWeight
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) {k : ℕ} (hk : 1 ≤ k)
    (hσ : σ ≤ 1) {xStar : H} (hxStar : xStar ∈ {y : H | φ y ≠ ⊤ ∧ ∀ x, φ y ≤ φ x}) :
    (φ (w k)).toReal - (φ xStar).toReal ≤
      Metric.infDist (w 0) {y : H | φ y ≠ ⊤ ∧ ∀ x, φ y ≤ φ x} ^ 2 / (2 * ahpeCumWeight lam k) := by
  set S : Set H := {y : H | φ y ≠ ⊤ ∧ ∀ x, φ y ≤ φ x}
  have hBk : 0 < ahpeCumWeight lam k := ahpeCumWeight_pos_of_pos h.lam_pos hk
  set C : ℝ := 2 * ahpeCumWeight lam k; have hC : 0 < C := by positivity
  by_contra hlt; push Not at hlt
  have hsq_lt : Metric.infDist (w 0) S ^ 2 < ((φ (w k)).toReal - (φ xStar).toReal) * C :=
    (div_lt_iff₀ hC).1 hlt
  have hprod_pos := lt_of_le_of_lt (sq_nonneg _) hsq_lt
  obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff ⟨xStar, hxStar⟩).1 <| by
    rw [← Real.sqrt_sq Metric.infDist_nonneg]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  rw [dist_eq_norm] at hdist
  have hpow := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
  rw [Real.sq_sqrt hprod_pos.le] at hpow
  have hy_bound := approxSubdiffAHPE_sub_le_div_cumWeight h hk hσ hy.1
  rw [le_antisymm (hy.2 xStar) (hxStar.2 y)] at hy_bound
  linarith [(le_div_iff₀ hC).1 hy_bound]

/-- **$O(\mathrm{dist}(w_0, S)^2 / (\lambda k^2))$ A-HPE optimal-set distance bound**: for
`1 ≤ k`, `σ ≤ 1`, and any global minimizer `xStar ∈ {y | φ y ≠ ⊤ ∧ ∀ x, φ y ≤ φ x}`,
`(φ (w k)).toReal - (φ xStar).toReal ≤ 2 * Metric.infDist (w 0) S ^ 2 / (lam * (k : ℝ) ^ 2)`. -/
theorem approxSubdiffAHPE_sub_infDist_le
    (h : IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η) {k : ℕ} (hk : 1 ≤ k)
    (hσ : σ ≤ 1) {xStar : H} (hxStar : xStar ∈ {y : H | φ y ≠ ⊤ ∧ ∀ x, φ y ≤ φ x}) :
    (φ (w k)).toReal - (φ xStar).toReal ≤
      2 * Metric.infDist (w 0) {y : H | φ y ≠ ⊤ ∧ ∀ x, φ y ≤ φ x} ^ 2 / (lam * (k : ℝ) ^ 2) :=
  (approxSubdiffAHPE_sub_infDist_le_div_cumWeight h hk hσ hxStar).trans
    (div_two_cumWeight_le_two_div_lam_sq h.lam_pos hk (sq_nonneg _))

end ApproxSubdiffAHPEExecution

/-! ### Gonçalves–Melo–Monteiro additive-tolerance HPE and proximal-bundle bridge -/
section AdditiveHPEAndBundleBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {φ : H → EReal} {lam δ δ' η : ℝ} {wPrev wNext wTil u : H}

/-- A $(\lambda, \delta)$-additive-tolerance HPE step for `φ : H → EReal` updating `wPrev` to
`wNext` via trial point `wTil`, approximate subgradient `u`, and tolerance `η`: `0 < lam`,
`u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil`,
`‖lam • u + wTil - wPrev‖ ^ 2 + 2 * lam * η ≤ 2 * lam * δ`, and `wNext = wPrev - lam • u`. -/
def IsAdditiveHPEStep (φ : H → EReal) (lam δ : ℝ) (wPrev wNext wTil u : H) (η : ℝ) : Prop :=
  0 < lam ∧ u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil ∧
    ‖lam • u + wTil - wPrev‖ ^ 2 + 2 * lam * η ≤ 2 * lam * δ ∧ wNext = wPrev - lam • u

/-- Definitional unfolding of `IsAdditiveHPEStep`. -/
theorem isAdditiveHPEStep_def (φ : H → EReal) (lam δ : ℝ) (wPrev wNext wTil u : H) (η : ℝ) :
    IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η =
      (0 < lam ∧ u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil ∧
        ‖lam • u + wTil - wPrev‖ ^ 2 + 2 * lam * η ≤ 2 * lam * δ ∧ wNext = wPrev - lam • u) := by
  rfl

/-- Characterization of `IsAdditiveHPEStep` as an explicit conjunction. -/
@[grind =] theorem isAdditiveHPEStep_iff :
    IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η ↔
      0 < lam ∧ u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil ∧
        ‖lam • u + wTil - wPrev‖ ^ 2 + 2 * lam * η ≤ 2 * lam * δ ∧
        wNext = wPrev - lam • u := by exact Iff.rfl

/-- Positivity of the proximal stepsize `lam` in `IsAdditiveHPEStep`. -/
theorem IsAdditiveHPEStep.lam_pos (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η) :
    0 < lam := h.1

/-- Approximate-subdifferential membership in `IsAdditiveHPEStep`. -/
theorem IsAdditiveHPEStep.mem_approxSubdifferential
    (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η) :
    u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil := h.2.1

/-- Additive proximal residual bound in `IsAdditiveHPEStep`. -/
theorem IsAdditiveHPEStep.norm_sq_add_le (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η) :
    ‖lam • u + wTil - wPrev‖ ^ 2 + 2 * lam * η ≤ 2 * lam * δ := h.2.2.1

/-- Extragradient update `wNext = wPrev - lam • u` in `IsAdditiveHPEStep`. -/
theorem IsAdditiveHPEStep.wNext_eq (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η) :
    wNext = wPrev - lam • u := h.2.2.2

/-- Nonnegativity of the subgradient tolerance `η` in `IsAdditiveHPEStep`. -/
theorem IsAdditiveHPEStep.eta_nonneg (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η) :
    0 ≤ η := TauCeti.nonneg_of_mem_epsSubdifferential (innerₗ H) h.mem_approxSubdifferential

/-- The objective `φ` does not take `⊥` at `wTil` in `IsAdditiveHPEStep`. -/
theorem IsAdditiveHPEStep.wTil_ne_bot (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η) :
    φ wTil ≠ ⊥ := TauCeti.ne_bot_of_mem_epsSubdifferential (innerₗ H) h.mem_approxSubdifferential

/-- Effective-domain membership `φ wTil ≠ ⊤` in `IsAdditiveHPEStep`. -/
theorem IsAdditiveHPEStep.wTil_ne_top (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η) :
    φ wTil ≠ ⊤ := TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) h.mem_approxSubdifferential

/-- Any objective admitting an `IsAdditiveHPEStep` never takes `⊥`. -/
theorem IsAdditiveHPEStep.apply_ne_bot (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η)
    (x : H) : φ x ≠ ⊥ :=
  TauCeti.apply_ne_bot_of_mem_epsSubdifferential (innerₗ H) h.mem_approxSubdifferential x

/-- Monotonicity of `IsAdditiveHPEStep` in the additive tolerance `δ`. -/
theorem IsAdditiveHPEStep.mono_delta (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η)
    (hδ : δ ≤ δ') : IsAdditiveHPEStep φ lam δ' wPrev wNext wTil u η :=
  ⟨h.lam_pos, h.mem_approxSubdifferential,
    h.norm_sq_add_le.trans (mul_le_mul_of_nonneg_left hδ (by linarith [h.lam_pos])), h.wNext_eq⟩

/-- Nonnegativity of the additive error tolerance `δ` in any `IsAdditiveHPEStep`. -/
theorem IsAdditiveHPEStep.delta_nonneg (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η) :
    0 ≤ δ := by
  have hlam := h.lam_pos; have hη := h.eta_nonneg
  nlinarith [h.norm_sq_add_le, show 0 ≤ ‖lam • u + wTil - wPrev‖ ^ 2 + 2 * lam * η by positivity]

/-- **One-step additive HPE inequality**: for any `xStar` with `φ xStar ≠ ⊤`,
`2 * lam * ((φ wTil).toReal - (φ xStar).toReal) + ‖wTil - wPrev‖ ^ 2 ≤
‖wPrev - xStar‖ ^ 2 - ‖wNext - xStar‖ ^ 2 + 2 * lam * δ`. -/
theorem additiveHPEStep_sub_le
    (h : IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η) {xStar : H} (hxStar : φ xStar ≠ ⊤) :
    2 * lam * ((φ wTil).toReal - (φ xStar).toReal) + ‖wTil - wPrev‖ ^ 2 ≤
      ‖wPrev - xStar‖ ^ 2 - ‖wNext - xStar‖ ^ 2 + 2 * lam * δ := by
  have hlam := h.lam_pos
  have hsub := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ H)
    h.mem_approxSubdifferential hxStar
  rw [innerₗ_apply_apply, show xStar - wTil = -(wTil - xStar) by abel, inner_neg_left] at hsub
  have hmul : 2 * lam * ((φ wTil).toReal - (φ xStar).toReal) ≤
      2 * ⟪wTil - xStar, lam • u⟫_ℝ + 2 * lam * η := by rw [real_inner_smul_right]; nlinarith
  have hnorm_next : ‖wNext - xStar‖ ^ 2 =
      ‖wPrev - xStar‖ ^ 2 - 2 * ⟪wPrev - xStar, lam • u⟫_ℝ + ‖lam • u‖ ^ 2 := by
    rw [h.wNext_eq, show wPrev - lam • u - xStar = (wPrev - xStar) - lam • u by abel,
      norm_sub_sq_real (wPrev - xStar) (lam • u)]
  have hnorm_res : ‖lam • u + wTil - wPrev‖ ^ 2 =
      ‖lam • u‖ ^ 2 + 2 * ⟪wTil - wPrev, lam • u⟫_ℝ + ‖wTil - wPrev‖ ^ 2 := by
    rw [add_sub_assoc, norm_add_sq_real (lam • u) (wTil - wPrev),
      real_inner_comm (wTil - wPrev) (lam • u)]
  linarith [h.norm_sq_add_le, show ⟪wTil - xStar, lam • u⟫_ℝ =
    ⟪wPrev - xStar, lam • u⟫_ℝ + ⟪wTil - wPrev, lam • u⟫_ℝ by
      rw [show wTil - xStar = (wPrev - xStar) + (wTil - wPrev) by abel, inner_add_left]]

/-- Trajectory predicate for the Gonçalves–Melo–Monteiro additive-tolerance HPE method: at every
iteration `k : ℕ`, `(w k, w (k + 1), wTil (k + 1), u (k + 1), η (k + 1))` is a
`(lam, δ)`-additive HPE step for `φ`. -/
def IsAdditiveHPEExecution (φ : H → EReal) (lam δ : ℝ) (w wTil u : ℕ → H) (η : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, IsAdditiveHPEStep φ lam δ (w k) (w (k + 1)) (wTil (k + 1)) (u (k + 1)) (η (k + 1))

/-- Definitional unfolding of `IsAdditiveHPEExecution`. -/
theorem isAdditiveHPEExecution_def (φ : H → EReal) (lam δ : ℝ) (w wTil u : ℕ → H) (η : ℕ → ℝ) :
    IsAdditiveHPEExecution φ lam δ w wTil u η =
      (∀ k, IsAdditiveHPEStep φ lam δ (w k) (w (k + 1)) (wTil (k + 1)) (u (k + 1)) (η (k + 1))) :=
  by rfl

/-- Characterization of `IsAdditiveHPEExecution` as universal step validity. -/
@[grind =] theorem isAdditiveHPEExecution_iff {w wTil u : ℕ → H} {η : ℕ → ℝ} :
    IsAdditiveHPEExecution φ lam δ w wTil u η ↔
      ∀ k, IsAdditiveHPEStep φ lam δ (w k) (w (k + 1)) (wTil (k + 1)) (u (k + 1)) (η (k + 1)) := by
  exact Iff.rfl

/-- Per-iteration `IsAdditiveHPEStep` certificate in `IsAdditiveHPEExecution`. -/
theorem IsAdditiveHPEExecution.step {w wTil u : ℕ → H} {η : ℕ → ℝ}
    (h : IsAdditiveHPEExecution φ lam δ w wTil u η) (k : ℕ) :
    IsAdditiveHPEStep φ lam δ (w k) (w (k + 1)) (wTil (k + 1)) (u (k + 1)) (η (k + 1)) := h k

/-- Strict positivity of `lam` along `IsAdditiveHPEExecution`. -/
theorem IsAdditiveHPEExecution.lam_pos {w wTil u : ℕ → H} {η : ℕ → ℝ}
    (h : IsAdditiveHPEExecution φ lam δ w wTil u η) : 0 < lam := (h 0).lam_pos

/-- Nonnegativity of `δ` along `IsAdditiveHPEExecution`. -/
theorem IsAdditiveHPEExecution.delta_nonneg {w wTil u : ℕ → H} {η : ℕ → ℝ}
    (h : IsAdditiveHPEExecution φ lam δ w wTil u η) : 0 ≤ δ := (h 0).delta_nonneg

/-- Never-`⊥` property `φ x ≠ ⊥` along `IsAdditiveHPEExecution`. -/
theorem IsAdditiveHPEExecution.apply_ne_bot {w wTil u : ℕ → H} {η : ℕ → ℝ}
    (h : IsAdditiveHPEExecution φ lam δ w wTil u η) (x : H) : φ x ≠ ⊥ := (h 0).apply_ne_bot x

/-- Effective-domain membership `φ (wTil (k + 1)) ≠ ⊤` along `IsAdditiveHPEExecution`. -/
theorem IsAdditiveHPEExecution.wTil_succ_ne_top {w wTil u : ℕ → H} {η : ℕ → ℝ}
    (h : IsAdditiveHPEExecution φ lam δ w wTil u η) (k : ℕ) : φ (wTil (k + 1)) ≠ ⊤ :=
  (h k).wTil_ne_top

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, g k = ∑ i ∈ Finset.range K, g (i + 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

/-- **$O(1 / (\lambda K)) + \delta$ ergodic average bound** for additive HPE executions: for every
`1 ≤ K` and `xStar` with `φ xStar ≠ ⊤`, `(1 / K) * ∑_{k=1}^K (φ (wTil k)).toReal -
(φ xStar).toReal ≤ ‖w 0 - xStar‖^2 / (2 * lam * K) + δ`. -/
theorem additiveHPE_avg_sub_le {w wTil u : ℕ → H} {η : ℕ → ℝ}
    (h : IsAdditiveHPEExecution φ lam δ w wTil u η) {K : ℕ} (hK : 1 ≤ K)
    {xStar : H} (hxStar : φ xStar ≠ ⊤) :
    (1 / (K : ℝ)) * (∑ k ∈ Finset.Icc 1 K, (φ (wTil k)).toReal) - (φ xStar).toReal ≤
      ‖w 0 - xStar‖ ^ 2 / (2 * lam * (K : ℝ)) + δ := by
  have hlam : 0 < lam := h.lam_pos
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hsum_step : ∑ i ∈ Finset.range K, 2 * lam * ((φ (wTil (i + 1))).toReal - (φ xStar).toReal) ≤
      ∑ i ∈ Finset.range K, (‖w i - xStar‖ ^ 2 - ‖w (i + 1) - xStar‖ ^ 2 + 2 * lam * δ) :=
    Finset.sum_le_sum fun i _ ↦ by
      linarith [additiveHPEStep_sub_le (h i) hxStar, sq_nonneg ‖wTil (i + 1) - w i‖]
  have htel : ∑ i ∈ Finset.range K, (‖w i - xStar‖ ^ 2 - ‖w (i + 1) - xStar‖ ^ 2) =
      ‖w 0 - xStar‖ ^ 2 - ‖w K - xStar‖ ^ 2 := by
    simpa using Finset.sum_range_sub' (fun i ↦ ‖w i - xStar‖ ^ 2) K
  rw [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← sum_Icc_one_eq_sum_range (fun k ↦ (φ (wTil k)).toReal) K,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_step
  have hdiv := div_le_div_of_nonneg_right
    (show 2 * lam * ((∑ k ∈ Finset.Icc 1 K, (φ (wTil k)).toReal) - (K : ℝ) * (φ xStar).toReal) ≤
      ‖w 0 - xStar‖ ^ 2 + 2 * lam * (K : ℝ) * δ by nlinarith [sq_nonneg ‖w K - xStar‖])
    (show 0 ≤ 2 * lam * (K : ℝ) by positivity)
  linarith [show 2 * lam * ((∑ k ∈ Finset.Icc 1 K, (φ (wTil k)).toReal) -
      (K : ℝ) * (φ xStar).toReal) / (2 * lam * (K : ℝ)) =
      (1 / (K : ℝ)) * (∑ k ∈ Finset.Icc 1 K, (φ (wTil k)).toReal) - (φ xStar).toReal by
      field_simp [hlam.ne', hK_pos.ne'],
    show (‖w 0 - xStar‖ ^ 2 + 2 * lam * (K : ℝ) * δ) / (2 * lam * (K : ℝ)) =
      ‖w 0 - xStar‖ ^ 2 / (2 * lam * (K : ℝ)) + δ by field_simp [hlam.ne', hK_pos.ne']]

/-- **$O(1 / (\lambda K)) + \delta$ best-iterate bound** for additive HPE executions: for every
`1 ≤ K` and `xStar` with `φ xStar ≠ ⊤`, there exists `k ∈ Finset.Icc 1 K` achieving
`(φ (wTil k)).toReal - (φ xStar).toReal ≤ ‖w 0 - xStar‖^2 / (2 * lam * K) + δ`. -/
theorem additiveHPE_exists_sub_le {w wTil u : ℕ → H} {η : ℕ → ℝ}
    (h : IsAdditiveHPEExecution φ lam δ w wTil u η) {K : ℕ} (hK : 1 ≤ K)
    {xStar : H} (hxStar : φ xStar ≠ ⊤) :
    ∃ k ∈ Finset.Icc 1 K, (φ (wTil k)).toReal - (φ xStar).toReal ≤
      ‖w 0 - xStar‖ ^ 2 / (2 * lam * (K : ℝ)) + δ := by
  have havg := additiveHPE_avg_sub_le h hK hxStar
  set B : ℝ := ‖w 0 - xStar‖ ^ 2 / (2 * lam * (K : ℝ)) + δ
  by_contra hnone; push Not at hnone
  have hne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hK⟩⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun k hk ↦
    show (φ xStar).toReal + B < (φ (wTil k)).toReal by linarith [hnone k hk]
  rw [Finset.sum_const, show (Finset.Icc 1 K).card = K by rw [Nat.card_Icc]; omega,
    nsmul_eq_mul] at hlt
  linarith [show (φ xStar).toReal + B < (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (φ (wTil k)).toReal
    by rwa [one_div, lt_inv_mul_iff₀ hK_pos]]

/-- **Proximal-bundle-to-HPE subgradient transportation and exact regularized gap identity**:
given a convex-epigraph minorant `M ≤ φ` (`M, φ ≠ ⊥`), proximal minimizer `xp` of
`x ↦ M x + ‖x - x₀‖^2 / (2 * lam)`, and `xTil` with `φ xTil ≠ ⊤`, both `M xTil` and `M xp`
are finite, `u := lam⁻¹ • (x₀ - xp)` belongs to `∂_ε φ(xTil)` for
`ε := (φ xTil).toReal - (M xp).toReal + lam⁻¹ * ⟪x₀ - xp, xp - xTil⟫_ℝ`, and the regularized
model gap `t := (φ xTil + ‖xTil - x₀‖^2 / (2 * lam)) - (M xp + ‖xp - x₀‖^2 / (2 * lam))`
satisfies `‖xp - xTil‖^2 + 2 * lam * ε = 2 * lam * t` (hence `0 ≤ t`). -/
theorem bundleResolvent_approxSubdiff_and_gap {M : H → EReal}
    (hM_bot : ∀ x, M x ≠ ⊥) (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hM_conv : Convex ℝ {p : H × ℝ | M p.1 ≤ p.2}) (hminor : ∀ x, M x ≤ φ x)
    (hlam : 0 < lam) {x₀ xp xTil : H}
    (hmin : ∀ x : H, M xp + ((‖xp - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      M x + ((‖x - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal)) (hxTil : φ xTil ≠ ⊤) :
    M xTil ≠ ⊤ ∧ M xp ≠ ⊤ ∧
      lam⁻¹ • (x₀ - xp) ∈ TauCeti.epsSubdifferential (innerₗ H) φ
        ((φ xTil).toReal - (M xp).toReal + lam⁻¹ * ⟪x₀ - xp, xp - xTil⟫_ℝ) xTil ∧
      ‖xp - xTil‖ ^ 2 +
        2 * lam * ((φ xTil).toReal - (M xp).toReal + lam⁻¹ * ⟪x₀ - xp, xp - xTil⟫_ℝ) =
        2 * lam * (((φ xTil).toReal + ‖xTil - x₀‖ ^ 2 / (2 * lam)) -
          ((M xp).toReal + ‖xp - x₀‖ ^ 2 / (2 * lam))) ∧
      0 ≤ ((φ xTil).toReal + ‖xTil - x₀‖ ^ 2 / (2 * lam)) -
        ((M xp).toReal + ‖xp - x₀‖ ^ 2 / (2 * lam)) := by
  have hMxTil : M xTil ≠ ⊤ := ne_top_of_le_ne_top hxTil (hminor xTil)
  have hMxp : M xp ≠ ⊤ := fun htop ↦ by
    have hlhs := ne_top_of_le_ne_top (EReal.add_ne_top hMxTil (EReal.coe_ne_top _)) (hmin xTil)
    rw [htop, EReal.top_add_coe] at hlhs; exact hlhs rfl
  let τ : ℝ≥0 := ⟨lam, hlam.le⟩; have hτ : 0 < τ := NNReal.coe_pos.1 hlam
  have hxp_mem : xp ∈ TauCeti.moreauYosidaResolvent M τ x₀ := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro x
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x₀ xp,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x₀ x,
      dist_eq_norm, dist_eq_norm, norm_sub_rev x₀ xp, norm_sub_rev x₀ x]; exact hmin x
  have hsub_M : lam⁻¹ • (x₀ - xp) ∈ TauCeti.subdifferential (innerₗ H) M xp :=
    VariationalAnalysis.mem_subdifferential_of_mem_moreauYosidaResolvent
      hτ hM_bot hM_conv ⟨xTil, hMxTil⟩ hxp_mem
  have hsub_at_xTil :=
    TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_M hMxTil
  rw [innerₗ_apply_apply, real_inner_smul_right, show xTil - xp = -(xp - xTil) by abel,
    inner_neg_left, real_inner_comm (x₀ - xp) (xp - xTil)] at hsub_at_xTil
  set u : H := lam⁻¹ • (x₀ - xp)
  set ε : ℝ := (φ xTil).toReal - (M xp).toReal + lam⁻¹ * ⟪x₀ - xp, xp - xTil⟫_ℝ
  set t : ℝ := ((φ xTil).toReal + ‖xTil - x₀‖ ^ 2 / (2 * lam)) -
    ((M xp).toReal + ‖xp - x₀‖ ^ 2 / (2 * lam))
  have hMxTil_le := EReal.toReal_le_toReal (hminor xTil) (hM_bot xTil) hxTil
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; linarith
  have hu_mem : u ∈ TauCeti.epsSubdifferential (innerₗ H) φ ε xTil := by
    rw [TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le (innerₗ H) hφ_bot hxTil]
    intro x hx
    have hMx : M x ≠ ⊤ := ne_top_of_le_ne_top hx (hminor x)
    have hMx_le := EReal.toReal_le_toReal (hminor x) (hM_bot x) hx
    have hsub_x := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_M hMx
    rw [innerₗ_apply_apply] at hsub_x ⊢
    have hin : ⟪x - xTil, u⟫_ℝ - lam⁻¹ * ⟪x₀ - xp, xp - xTil⟫_ℝ = ⟪x - xp, u⟫_ℝ := by
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (xp - xTil) (x₀ - xp),
        ← mul_sub, ← inner_sub_left, show (x - xTil) - (xp - xTil) = x - xp by abel]
    dsimp only [ε]; linarith
  have hgap_eq : ‖xp - xTil‖ ^ 2 + 2 * lam * ε = 2 * lam * t := by
    have hpol : ‖xTil - x₀‖ ^ 2 =
        ‖xp - xTil‖ ^ 2 + 2 * ⟪x₀ - xp, xp - xTil⟫_ℝ + ‖xp - x₀‖ ^ 2 := by
      rw [show xTil - x₀ = (xTil - xp) + (xp - x₀) by abel,
        norm_add_sq_real (xTil - xp) (xp - x₀), norm_sub_rev xTil xp,
        show ⟪xTil - xp, xp - x₀⟫_ℝ = ⟪x₀ - xp, xp - xTil⟫_ℝ by
          rw [show xTil - xp = -(xp - xTil) by abel, show xp - x₀ = -(x₀ - xp) by abel,
            inner_neg_left, inner_neg_right, neg_neg, real_inner_comm (x₀ - xp) (xp - xTil)]]
    dsimp only [ε, t]; field_simp [hlam.ne']; linarith
  exact ⟨hMxTil, hMxp, hu_mem, hgap_eq,
    by nlinarith [hgap_eq, show 0 ≤ ‖xp - xTil‖ ^ 2 + 2 * lam * ε by positivity]⟩

/-- **Proximal-bundle regularized objective accuracy**: under the hypotheses of
`bundleResolvent_approxSubdiff_and_gap`, if the inner-bundle regularized gap `t` is at most `δ`,
then `(φ xTil + ‖xTil - x₀‖^2 / (2 * lam)) - (φ u' + ‖u' - x₀‖^2 / (2 * lam)) ≤ δ` for every
`u'` with `φ u' ≠ ⊤`. -/
theorem bundleResolvent_proxSub_le_of_gap_le {M : H → EReal}
    (hM_bot : ∀ x, M x ≠ ⊥) (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hM_conv : Convex ℝ {p : H × ℝ | M p.1 ≤ p.2}) (hminor : ∀ x, M x ≤ φ x)
    (hlam : 0 < lam) {x₀ xp xTil : H}
    (hmin : ∀ x : H, M xp + ((‖xp - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      M x + ((‖x - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal)) (hxTil : φ xTil ≠ ⊤)
    (hgap : ((φ xTil).toReal + ‖xTil - x₀‖ ^ 2 / (2 * lam)) -
      ((M xp).toReal + ‖xp - x₀‖ ^ 2 / (2 * lam)) ≤ δ) {u' : H} (hu' : φ u' ≠ ⊤) :
    ((φ xTil).toReal + ‖xTil - x₀‖ ^ 2 / (2 * lam)) -
      ((φ u').toReal + ‖u' - x₀‖ ^ 2 / (2 * lam)) ≤ δ := by
  obtain ⟨_, hMxp, _, _, _⟩ := bundleResolvent_approxSubdiff_and_gap hM_bot hφ_bot hM_conv hminor
    hlam hmin hxTil
  have hMu' : M u' ≠ ⊤ := ne_top_of_le_ne_top hu' (hminor u')
  have hMu'_le := EReal.toReal_le_toReal (hminor u') (hM_bot u') hu'
  have hle := hmin u'
  rw [← EReal.coe_toReal hMxp (hM_bot xp), ← EReal.coe_toReal hMu' (hM_bot u'),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

/-- **Proximal-bundle-to-additive-HPE step certification**: whenever the inner-bundle regularized
gap `t` satisfies `t ≤ δ`, the tuple `(x₀, xp, xTil, lam⁻¹ • (x₀ - xp), ε)` is a valid
`(lam, δ)`-additive HPE step for `φ`. -/
theorem isAdditiveHPEStep_of_bundleResolvent {M : H → EReal}
    (hM_bot : ∀ x, M x ≠ ⊥) (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hM_conv : Convex ℝ {p : H × ℝ | M p.1 ≤ p.2}) (hminor : ∀ x, M x ≤ φ x)
    (hlam : 0 < lam) {x₀ xp xTil : H}
    (hmin : ∀ x : H, M xp + ((‖xp - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      M x + ((‖x - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal)) (hxTil : φ xTil ≠ ⊤)
    (hgap : ((φ xTil).toReal + ‖xTil - x₀‖ ^ 2 / (2 * lam)) -
      ((M xp).toReal + ‖xp - x₀‖ ^ 2 / (2 * lam)) ≤ δ) :
    IsAdditiveHPEStep φ lam δ x₀ xp xTil (lam⁻¹ • (x₀ - xp))
      ((φ xTil).toReal - (M xp).toReal + lam⁻¹ * ⟪x₀ - xp, xp - xTil⟫_ℝ) := by
  obtain ⟨_, _, hu_mem, hgap_eq, _⟩ :=
    bundleResolvent_approxSubdiff_and_gap hM_bot hφ_bot hM_conv hminor hlam hmin hxTil
  have hsmul : lam • (lam⁻¹ • (x₀ - xp)) = x₀ - xp := smul_inv_smul₀ hlam.ne' (x₀ - xp)
  have hnorm_eq : ‖lam • (lam⁻¹ • (x₀ - xp)) + xTil - x₀‖ ^ 2 = ‖xp - xTil‖ ^ 2 := by
    rw [show lam • (lam⁻¹ • (x₀ - xp)) + xTil - x₀ = xTil - xp by rw [hsmul]; abel, norm_sub_rev]
  refine ⟨hlam, hu_mem, ?_, by rw [hsmul, sub_sub_cancel]⟩
  rw [hnorm_eq, hgap_eq]; exact mul_le_mul_of_nonneg_left hgap (by positivity)

end AdditiveHPEAndBundleBridge

/-! ### Non-vacuity and separation witnesses on nontrivial inner-product spaces -/
section NontrivialWitnesses
private lemma mem_epsSubdifferential_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {η : ℝ} (hη : 0 ≤ η) (y : H) :
    y ∈ TauCeti.epsSubdifferential (innerₗ H)
      (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) η y := by
  rw [TauCeti.mem_epsSubdifferential_coe_iff]; intro x; rw [innerₗ_apply_apply]
  have hpol : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪x - y, y⟫_ℝ + ‖x - y‖ ^ 2 := by
    conv_lhs => rw [show x = y + (x - y) by abel]
    rw [norm_add_sq_real y (x - y), real_inner_comm]
  linarith [sq_nonneg ‖x - y‖, hη]

private lemma exists_unit_vec (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] : ∃ e : H, e ≠ 0 ∧ ‖e‖ = 1 ∧ (2 : ℝ) • e ≠ e := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H); have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have he0 : ‖v‖⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero hvn.ne') hv
  refine ⟨‖v‖⁻¹ • v, he0, ?_, fun h ↦ he0 ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
  · have h1 : (2 : ℝ) • (‖v‖⁻¹ • v) - ‖v‖⁻¹ • v = 0 := sub_eq_zero.2 h
    rwa [two_smul, add_sub_cancel_right] at h1

/-- **Positive `[Nontrivial H]` witness for `IsApproxSubdiffAHPEStep`**: on any nontrivial real
inner-product space `H`, there exist `φ`, `σ ∈ (0, 1)`, `lam > 0`, `zTil ≠ wTil`, `u ≠ 0`, and
`η > 0` satisfying `IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η`. -/
theorem exists_nontrivial_isApproxSubdiffAHPEStep (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (φ : H → EReal) (σ lam : ℝ) (zTil wTil u : H) (η : ℝ), 0 < σ ∧ σ < 1 ∧ 0 < η ∧ zTil ≠ wTil ∧
      u ≠ 0 ∧ IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η := by
  obtain ⟨e, he0, he1, he2⟩ := exists_unit_vec H
  refine ⟨fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal), 1 / 2, 1, (2 : ℝ) • e, e, e, 1 / 4, by norm_num,
    by norm_num, by norm_num, he2, he0, zero_lt_one,
    mem_epsSubdifferential_half_norm_sq (by norm_num) e, ?_⟩
  rw [show (1 : ℝ) • e + e - (2 : ℝ) • e = 0 by rw [one_smul, two_smul, sub_self],
    show (2 : ℝ) • e - e = e by rw [two_smul, add_sub_cancel_right], norm_zero, he1]; norm_num

/-- **Negative `[Nontrivial H]` witness for `IsApproxSubdiffAHPEStep`**: on any nontrivial real
inner-product space `H`, there exist `φ`, `σ ∈ (0, 1)`, `lam > 0`, `zTil ≠ wTil`, `u ≠ 0`, and
`η > 0` such that `u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil`, yet
`¬ IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η`. -/
theorem exists_nontrivial_not_isApproxSubdiffAHPEStep (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (φ : H → EReal) (σ lam : ℝ) (zTil wTil u : H) (η : ℝ), 0 < σ ∧ σ < 1 ∧ 0 < lam ∧
      zTil ≠ wTil ∧ u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil ∧
      ¬ IsApproxSubdiffAHPEStep φ σ lam zTil wTil u η := by
  obtain ⟨e, _, he1, he2⟩ := exists_unit_vec H
  refine ⟨fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal), 1 / 2, 1, (2 : ℝ) • e, e, e, 1, by norm_num,
    by norm_num, zero_lt_one, he2, mem_epsSubdifferential_half_norm_sq zero_le_one e,
    fun hstep ↦ ?_⟩
  have hle := hstep.norm_sq_add_le
  rw [show (1 : ℝ) • e + e - (2 : ℝ) • e = 0 by rw [one_smul, two_smul, sub_self],
    show (2 : ℝ) • e - e = e by rw [two_smul, add_sub_cancel_right], norm_zero, he1] at hle
  norm_num at hle

/-- **Positive `[Nontrivial H]` witness for `IsAdditiveHPEStep`**: on any nontrivial real
inner-product space `H`, there exist `φ`, `lam > 0`, `δ > 0`, `wPrev ≠ wNext`, `wTil`, `u ≠ 0`,
and `η > 0` satisfying `IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η`. -/
theorem exists_nontrivial_isAdditiveHPEStep (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (φ : H → EReal) (lam δ : ℝ) (wPrev wNext wTil u : H) (η : ℝ), 0 < δ ∧ 0 < η ∧
      wPrev ≠ wNext ∧ u ≠ 0 ∧ IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η := by
  obtain ⟨e, he0, _, he2⟩ := exists_unit_vec H
  refine ⟨fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal), 1, 1 / 4, (2 : ℝ) • e, e, e, e, 1 / 4, by norm_num,
    by norm_num, he2, he0, zero_lt_one, mem_epsSubdifferential_half_norm_sq (by norm_num) e, ?_,
    by rw [one_smul, two_smul, add_sub_cancel_right]⟩
  rw [show (1 : ℝ) • e + e - (2 : ℝ) • e = 0 by rw [one_smul, two_smul, sub_self], norm_zero]
  norm_num

/-- **Negative `[Nontrivial H]` witness for `IsAdditiveHPEStep`**: on any nontrivial real
inner-product space `H`, there exist `φ`, `lam > 0`, `δ > 0`, `wPrev`, `wNext`, `wTil`, `u`, and
`η > 0` satisfying `u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil` and
`wNext = wPrev - lam • u`, yet failing `IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η`. -/
theorem exists_nontrivial_not_isAdditiveHPEStep (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (φ : H → EReal) (lam δ : ℝ) (wPrev wNext wTil u : H) (η : ℝ), 0 < lam ∧ 0 < δ ∧
      u ∈ TauCeti.epsSubdifferential (innerₗ H) φ η wTil ∧ wNext = wPrev - lam • u ∧
      ¬ IsAdditiveHPEStep φ lam δ wPrev wNext wTil u η := by
  obtain ⟨e, _, _, _⟩ := exists_unit_vec H
  refine ⟨fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal), 1, 1 / 4, (2 : ℝ) • e, e, e, e, 1, zero_lt_one,
    by norm_num, mem_epsSubdifferential_half_norm_sq zero_le_one e,
    by rw [one_smul, two_smul, add_sub_cancel_right], fun hstep ↦ ?_⟩
  have hle := hstep.norm_sq_add_le
  rw [show (1 : ℝ) • e + e - (2 : ℝ) • e = 0 by rw [one_smul, two_smul, sub_self], norm_zero] at hle
  norm_num at hle

private def ahpeWitnessPair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : H) : ℕ → H × H
  | 0 => (e, e)
  | k + 1 =>
    let p := ahpeWitnessPair e k
    let zTilNext := (ahpeCumWeight 1 k / ahpeCumWeight 1 (k + 1)) • p.1 +
      (ahpeStepWeight 1 k / ahpeCumWeight 1 (k + 1)) • p.2
    let wTilNext := (2⁻¹ : ℝ) • zTilNext
    (if ‖wTilNext‖ ≤ ‖p.1‖ then wTilNext else p.1, p.2 - ahpeStepWeight 1 k • wTilNext)

/-- **Nontrivial `[Nontrivial H]` execution witness for `IsApproxSubdiffAHPEExecution`**: every
nontrivial real inner-product space admits an infinite `(0, 1)`-A-HPE execution with `w 0 ≠ 0`. -/
theorem exists_nontrivial_isApproxSubdiffAHPEExecution (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (φ : H → EReal) (σ lam : ℝ) (w z zTil wTil u : ℕ → H) (η : ℕ → ℝ),
      w 0 ≠ 0 ∧ σ ≤ 1 ∧ IsApproxSubdiffAHPEExecution φ σ lam w z zTil wTil u η := by
  classical
  obtain ⟨e, he0, _, _⟩ := exists_unit_vec H
  let φ : H → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
  let w : ℕ → H := fun k ↦ (ahpeWitnessPair e k).1; let z : ℕ → H := fun k ↦ (ahpeWitnessPair e k).2
  let zTil : ℕ → H := fun k ↦ match k with
    | 0 => e
    | n + 1 => (ahpeCumWeight 1 n / ahpeCumWeight 1 (n + 1)) • w n +
        (ahpeStepWeight 1 n / ahpeCumWeight 1 (n + 1)) • z n
  let wTil : ℕ → H := fun k ↦ (2⁻¹ : ℝ) • zTil k
  refine ⟨φ, 0, 1, w, z, zTil, wTil, wTil, fun _ ↦ 0, he0, zero_le_one,
    EReal.coe_ne_top _, fun _ ↦ EReal.coe_ne_bot _, rfl, fun k ↦ ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩⟩
  · refine ⟨zero_lt_one, mem_epsSubdifferential_half_norm_sq le_rfl (wTil (k + 1)), ?_⟩
    rw [show (1 : ℝ) • wTil (k + 1) + wTil (k + 1) - zTil (k + 1) = 0 by
      dsimp only [wTil]; rw [one_smul, ← add_smul]; norm_num, norm_zero]; norm_num
  · change (if ‖wTil (k + 1)‖ ≤ ‖w k‖ then wTil (k + 1) else w k) = w k ∨
      (if ‖wTil (k + 1)‖ ≤ ‖w k‖ then wTil (k + 1) else w k) = wTil (k + 1); split_ifs <;> simp
  · change φ (if ‖wTil (k + 1)‖ ≤ ‖w k‖ then wTil (k + 1) else w k) ≤ φ (w k); split_ifs with hle
    · dsimp only [φ]; rw [EReal.coe_le_coe_iff]; nlinarith [norm_nonneg (wTil (k + 1))]
    · exact le_rfl
  · change φ (if ‖wTil (k + 1)‖ ≤ ‖w k‖ then wTil (k + 1) else w k) ≤ φ (wTil (k + 1))
    split_ifs with hle; · exact le_rfl
    · push Not at hle; dsimp only [φ]; rw [EReal.coe_le_coe_iff]; nlinarith [norm_nonneg (w k)]

/-- **Nontrivial `[Nontrivial H]` execution witness for `IsAdditiveHPEExecution`**: every
nontrivial real inner-product space admits an infinite `(1, 0)`-additive HPE execution starting
from `w 0 ≠ 0`. -/
theorem exists_nontrivial_isAdditiveHPEExecution (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (φ : H → EReal) (lam δ : ℝ) (w wTil u : ℕ → H) (η : ℕ → ℝ),
      w 0 ≠ 0 ∧ IsAdditiveHPEExecution φ lam δ w wTil u η := by
  obtain ⟨e, he0, _, _⟩ := exists_unit_vec H
  let w : ℕ → H := fun k ↦ ((2⁻¹ : ℝ) ^ k) • e
  refine ⟨fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal), 1, 0, w, w, w, fun _ ↦ 0,
    by simpa [w] using he0, fun k ↦ ?_⟩
  have hpow : (2⁻¹ : ℝ) ^ (k + 1) + (2⁻¹ : ℝ) ^ (k + 1) = (2⁻¹ : ℝ) ^ k := by rw [pow_succ]; ring
  refine ⟨zero_lt_one, mem_epsSubdifferential_half_norm_sq le_rfl (w (k + 1)), ?_, ?_⟩
  · rw [show (1 : ℝ) • w (k + 1) + w (k + 1) - w k = 0 by
      dsimp only [w]; rw [one_smul, ← add_smul, hpow, sub_self], norm_zero]; norm_num
  · dsimp only [w]; rw [one_smul, ← hpow, add_smul, add_sub_cancel_right]

end NontrivialWitnesses
end PaperLib.Optimization
end
end
