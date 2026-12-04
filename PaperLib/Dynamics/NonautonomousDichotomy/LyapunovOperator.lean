module

public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Quadratic Lyapunov Operator Characterization of Uniform Exponential Dichotomies

This module proves the sufficiency direction of the Daletskii--Krein quadratic Lyapunov operator
criterion on real Hilbert spaces (`HasQuadraticLyapunovOp A` implies a uniform exponential dichotomy
on `ℝ`), assembles the full equivalence theorem with `LinearPropagator`, and supplies `[Nontrivial]`
positive and negative witnesses.

## Main declarations

- `Dynamics.hasUniformContMuDichotomyOn_of_hasQuadraticLyapunovOp`: converse implication
  `(ii) → (i)` constructing finite-horizon dichotomy projections via polar projections of `W(±R)`
  and passing to the uniform norm limit as `R → ∞`.
- `Dynamics.hasUniformContMuDichotomyOn_univ_exp_iff_hasQuadraticLyapunovOp`: full Daletskii--Krein
  equivalence between admitting a uniform exponential dichotomy on `ℝ` and admitting a quadratic
  Lyapunov operator family for a continuous bounded generator `A : ℝ → H →L[ℝ] H`.
- `Dynamics.exists_nontrivial_hasQuadraticLyapunovOp`, `Dynamics.not_hasQuadraticLyapunovOp_zero`:
  `[Nontrivial]` positive and negative witnesses for the equivalence.
-/

public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Dynamics

/-! ### 1. Converse direction `(ii) → (i)`: Lyapunov operator implies dichotomy -/

section LyapunovToDichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def adjointCLM : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
  ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap

private lemma adjointCLM_apply (L : H →L[ℝ] H) : adjointCLM L = L.adjoint := rfl

private lemma hasDerivAt_adjoint {U : ℝ → H →L[ℝ] H} {U' : H →L[ℝ] H} {t : ℝ}
    (hU : HasDerivAt U U' t) : HasDerivAt (fun s ↦ (U s).adjoint) U'.adjoint t := by
  simpa only [Function.comp_def, adjointCLM_apply] using
    (ContinuousLinearMap.hasFDerivAt (adjointCLM (H := H))).comp_hasDerivAt t hU

private lemma hasDerivAt_quadForm_orbit {A W : ℝ → H →L[ℝ] H}
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T)
    (hW_diff : Differentiable ℝ W) (s : ℝ) (v : H) (t : ℝ) :
    HasDerivAt (fun τ ↦ ⟪W τ (T τ s v), T τ s v⟫_ℝ)
      ⟪deriv W t (T t s v) + (A t).adjoint (W t (T t s v)) + W t (A t (T t s v)),
        T t s v⟫_ℝ t := by
  have hx : HasDerivAt (fun τ ↦ T τ s v) (A t (T t s v)) t := by
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hT.hasDerivAt_fst t s).clm_apply (hasDerivAt_const t v)
  refine (((hW_diff t).hasDerivAt.clm_apply hx).inner ℝ hx).congr_deriv ?_
  change ⟪W t (T t s v), A t (T t s v)⟫_ℝ +
    ⟪deriv W t (T t s v) + W t (A t (T t s v)), T t s v⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_left]; simp only [inner_add_left]; ring

private lemma hasDerivAt_dualQuadForm_orbit {A W : ℝ → H →L[ℝ] H} (hA : Continuous A)
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T)
    (hW_diff : Differentiable ℝ W) (hW_sa : ∀ t, IsSelfAdjoint (W t))
    (hW_unit : ∀ t, IsUnit (W t)) (s : ℝ) (z : H) (t : ℝ) :
    HasDerivAt (fun τ ↦ ⟪Ring.inverse (W τ) ((T s τ).adjoint z), (T s τ).adjoint z⟫_ℝ)
      (-⟪deriv W t (Ring.inverse (W t) ((T s t).adjoint z)) +
          (A t).adjoint (W t (Ring.inverse (W t) ((T s t).adjoint z))) +
          W t (A t (Ring.inverse (W t) ((T s t).adjoint z))),
        Ring.inverse (W t) ((T s t).adjoint z)⟫_ℝ) t := by
  set zt : ℝ → H := fun τ ↦ (T s τ).adjoint z
  set wt : H := Ring.inverse (W t) (zt t)
  have hWinv_sa : IsSelfAdjoint (Ring.inverse (W t)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.ringInverse_adjoint,
      (hW_sa t).adjoint_eq]
  have hzt_d : HasDerivAt zt (-((A t).adjoint (zt t))) t :=
    ((hasDerivAt_adjoint (hT.hasDerivAt_snd hA s t)).clm_apply (hasDerivAt_const t z)).congr_deriv
      (by simp [zt, ContinuousLinearMap.adjoint_comp])
  obtain ⟨u, hu⟩ := hW_unit t
  have hfd : HasFDerivAt (Ring.inverse : (H →L[ℝ] H) → H →L[ℝ] H)
      (-ContinuousLinearMap.mulLeftRight ℝ (H →L[ℝ] H) ↑u⁻¹ ↑u⁻¹) (W t) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hu_inv : (↑u⁻¹ : H →L[ℝ] H) = Ring.inverse (W t) := by
    rw [← hu]; exact (Ring.inverse_unit u).symm
  have hWinv_d : HasDerivAt (fun τ ↦ Ring.inverse (W τ))
      (-(Ring.inverse (W t) * deriv W t * Ring.inverse (W t))) t :=
    (hfd.comp_hasDerivAt t (hW_diff t).hasDerivAt).congr_deriv
      (by simp [ContinuousLinearMap.mulLeftRight_apply, hu_inv, mul_assoc])
  have hWzt_d : HasDerivAt (fun τ ↦ Ring.inverse (W τ) (zt τ))
      (-(Ring.inverse (W t) (deriv W t wt)) - Ring.inverse (W t) ((A t).adjoint (zt t))) t :=
    (hWinv_d.clm_apply hzt_d).congr_deriv (by simp [wt, mul_apply_eq_comp, sub_eq_add_neg])
  refine (hWzt_d.inner ℝ hzt_d).congr_deriv ?_
  have hWwt : W t wt = zt t := by
    change (W t * Ring.inverse (W t)) (zt t) = zt t
    rw [Ring.mul_inverse_cancel _ (hW_unit t), one_apply_eq_self]
  have h1 : ⟪-(Ring.inverse (W t) (deriv W t wt)), zt t⟫_ℝ = -⟪deriv W t wt, wt⟫_ℝ := by
    rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hWinv_sa.adjoint_eq]
  have h2 :
      ⟪-(Ring.inverse (W t) ((A t).adjoint (zt t))), zt t⟫_ℝ = -⟪W t (A t wt), wt⟫_ℝ := by
    have lhs :
        ⟪-(Ring.inverse (W t) ((A t).adjoint (zt t))), zt t⟫_ℝ = -⟪A t wt, zt t⟫_ℝ := by
      rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hWinv_sa.adjoint_eq,
        ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint,
        real_inner_comm]
    have rhs : -⟪W t (A t wt), wt⟫_ℝ = -⟪A t wt, zt t⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, (hW_sa t).adjoint_eq, hWwt]
    exact lhs.trans rhs.symm
  have h3 : ⟪wt, -((A t).adjoint (zt t))⟫_ℝ = -⟪(A t).adjoint (W t wt), wt⟫_ℝ := by
    rw [inner_neg_right, hWwt, real_inner_comm]
  change ⟪wt, -((A t).adjoint (zt t))⟫_ℝ + ⟪-(Ring.inverse (W t) (deriv W t wt)) -
    Ring.inverse (W t) ((A t).adjoint (zt t)), zt t⟫_ℝ = _
  rw [sub_eq_add_neg, inner_add_left, h1, h2, h3]; simp only [inner_add_left]; ring

private lemma orbit_quadForm_diff_ge {A W : ℝ → H →L[ℝ] H} (hA : Continuous A)
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T)
    {M δ : ℝ} (hM_pos : 0 < M) (hM : ∀ t, ‖A t‖ ≤ M) (hδ : 0 < δ)
    (hW_diff : Differentiable ℝ W)
    (hW_lyap : ∀ t x,
      ⟪deriv W t x + (A t).adjoint (W t x) + W t (A t x), x⟫_ℝ ≤ -δ * ⟪x, x⟫_ℝ)
    {a b : ℝ} (hab : a ≤ b) (s : ℝ) (v : H) :
    δ * ∫ τ in a..b, ‖T τ s v‖ ^ 2 ≤
      ⟪W a (T a s v), T a s v⟫_ℝ - ⟪W b (T b s v), T b s v⟫_ℝ ∧
    (a + 1 ≤ b → (δ * (1 - Real.exp (-2 * M)) / (2 * M)) * ‖T a s v‖ ^ 2 ≤
      ⟪W a (T a s v), T a s v⟫_ℝ - ⟪W b (T b s v), T b s v⟫_ℝ) ∧
    (a + 1 ≤ b → (δ * (1 - Real.exp (-2 * M)) / (2 * M)) * ‖T b s v‖ ^ 2 ≤
      ⟪W a (T a s v), T a s v⟫_ℝ - ⟪W b (T b s v), T b s v⟫_ℝ) := by
  set φ : ℝ → ℝ := fun τ ↦ ⟪W τ (T τ s v), T τ s v⟫_ℝ
  set φ' : ℝ → ℝ := fun τ ↦ ⟪deriv W τ (T τ s v) + (A τ).adjoint (W τ (T τ s v)) +
    W τ (A τ (T τ s v)), T τ s v⟫_ℝ
  have hφ_d : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ := hasDerivAt_quadForm_orbit hT hW_diff s v
  have hT_cont : Continuous (fun τ ↦ T τ s v) := continuous_iff_continuousAt.mpr fun τ ↦
    ((hT.hasDerivAt_fst τ s).clm_apply (hasDerivAt_const τ v)).continuousAt
  have hnorm_int : ∀ c d : ℝ, IntervalIntegrable (fun τ ↦ ‖T τ s v‖ ^ 2) volume c d :=
    fun c d ↦ (hT_cont.norm.pow 2).intervalIntegrable c d
  have hφ'_le : ∀ τ : ℝ, δ * ‖T τ s v‖ ^ 2 ≤ -φ' τ := fun τ ↦ by
    have hl := hW_lyap τ (T τ s v); rw [real_inner_self_eq_norm_sq] at hl; linarith
  have hφ_anti : Antitone φ := antitone_of_deriv_nonpos (fun τ ↦ (hφ_d τ).differentiableAt)
    (fun τ ↦ by rw [(hφ_d τ).deriv]; nlinarith [hφ'_le τ, sq_nonneg ‖T τ s v‖])
  have hmain : ∀ c d : ℝ, c ≤ d →
      δ * ∫ τ in c..d, ‖T τ s v‖ ^ 2 ≤ φ c - φ d := fun c d hcd ↦ by
    let ψc : ℝ → ℝ := fun τ ↦ φ τ + δ * ∫ r in c..τ, ‖T r s v‖ ^ 2
    have hψc_d : ∀ τ : ℝ, HasDerivAt ψc (φ' τ + δ * ‖T τ s v‖ ^ 2) τ := fun τ ↦
      (hφ_d τ).add ((intervalIntegral.integral_hasDerivAt_right (hnorm_int c τ)
        ((hT_cont.norm.pow 2).stronglyMeasurableAtFilter volume (𝓝 τ))
        (hT_cont.norm.pow 2).continuousAt).const_mul δ)
    have hle := antitone_of_deriv_nonpos (fun τ ↦ (hψc_d τ).differentiableAt)
      (fun τ ↦ by rw [(hψc_d τ).deriv]; linarith [hφ'_le τ]) hcd
    simp only [ψc, intervalIntegral.integral_same, mul_zero, add_zero] at hle; linarith
  have hlow_pt : ∀ t₀ τ : ℝ,
      Real.exp (-2 * M * |t₀ - τ|) * ‖T t₀ s v‖ ^ 2 ≤ ‖T τ s v‖ ^ 2 := fun t₀ τ ↦ by
    have hle : ‖T t₀ s v‖ ≤ Real.exp (M * |t₀ - τ|) * ‖T τ s v‖ := by
      calc ‖T t₀ s v‖ = ‖T t₀ τ (T τ s v)‖ := by rw [hT.comp_apply hA t₀ τ s]
        _ ≤ ‖T t₀ τ‖ * ‖T τ s v‖ := (T t₀ τ).le_opNorm _
        _ ≤ Real.exp (M * |t₀ - τ|) * ‖T τ s v‖ :=
              mul_le_mul_of_nonneg_right (hT.norm_le_exp hM t₀ τ) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg (-2 * M * |t₀ - τ|))
    have hcancel :
        Real.exp (-2 * M * |t₀ - τ|) * Real.exp ((2 : ℕ) * (M * |t₀ - τ|)) = 1 := by
      rw [← Real.exp_add]
      have : -2 * M * |t₀ - τ| + (2 : ℕ) * (M * |t₀ - τ|) = 0 := by push_cast; ring
      rw [this, Real.exp_zero]
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  refine ⟨hmain a b hab, fun hab1 ↦ ?_, fun hab1 ↦ ?_⟩
  · have hprim : ∀ τ : ℝ, HasDerivAt (fun r ↦ -(Real.exp (-2 * M * (r - a)) / (2 * M)))
        (Real.exp (-2 * M * (τ - a))) τ := fun τ ↦ by
      have hlin : HasDerivAt (fun r ↦ -2 * M * (r - a)) (-2 * M) τ := by
        simpa using ((hasDerivAt_id τ).sub_const a).const_mul (-2 * M)
      exact (hlin.exp.div_const (2 * M)).neg.congr_deriv (by field_simp)
    have hint_val : ∫ τ in a..(a + 1), Real.exp (-2 * M * (τ - a)) =
        (1 - Real.exp (-2 * M)) / (2 * M) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hprim τ)
        ((by fun_prop : Continuous fun τ ↦ Real.exp (-2 * M * (τ - a))).intervalIntegrable _ _)]
      rw [show -2 * M * (a - a) = 0 by ring, show -2 * M * (a + 1 - a) = -2 * M by ring,
        Real.exp_zero]; ring
    have hint_le : (1 - Real.exp (-2 * M)) / (2 * M) * ‖T a s v‖ ^ 2 ≤
        ∫ τ in a..(a + 1), ‖T τ s v‖ ^ 2 := by
      rw [← hint_val, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on (by linarith)
        (((by fun_prop : Continuous fun τ ↦ Real.exp (-2 * M * (τ - a))).mul
          continuous_const).intervalIntegrable _ _) (hnorm_int a (a + 1)) fun τ hτ ↦ ?_
      have habs : |a - τ| = τ - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
      simpa only [habs] using hlow_pt a τ
    linarith [mul_le_mul_of_nonneg_left hint_le hδ.le, hmain a (a + 1) (by linarith),
      hφ_anti hab1, show (δ * (1 - Real.exp (-2 * M)) / (2 * M)) * ‖T a s v‖ ^ 2 =
        δ * ((1 - Real.exp (-2 * M)) / (2 * M) * ‖T a s v‖ ^ 2) by ring]
  · have hprim : ∀ τ : ℝ, HasDerivAt (fun r ↦ Real.exp (-2 * M * (b - r)) / (2 * M))
        (Real.exp (-2 * M * (b - τ))) τ := fun τ ↦ by
      have hlin : HasDerivAt (fun r ↦ -2 * M * (b - r)) (2 * M) τ :=
        (((hasDerivAt_const τ b).sub (hasDerivAt_id τ)).const_mul (-2 * M)).congr_deriv (by ring)
      exact (hlin.exp.div_const (2 * M)).congr_deriv (by field_simp)
    have hint_val : ∫ τ in (b - 1)..b, Real.exp (-2 * M * (b - τ)) =
        (1 - Real.exp (-2 * M)) / (2 * M) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hprim τ)
        ((by fun_prop : Continuous fun τ ↦ Real.exp (-2 * M * (b - τ))).intervalIntegrable _ _)]
      rw [show -2 * M * (b - b) = 0 by ring, show -2 * M * (b - (b - 1)) = -2 * M by ring,
        Real.exp_zero]; ring
    have hint_le : (1 - Real.exp (-2 * M)) / (2 * M) * ‖T b s v‖ ^ 2 ≤
        ∫ τ in (b - 1)..b, ‖T τ s v‖ ^ 2 := by
      rw [← hint_val, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on (by linarith)
        (((by fun_prop : Continuous fun τ ↦ Real.exp (-2 * M * (b - τ))).mul
          continuous_const).intervalIntegrable _ _) (hnorm_int (b - 1) b) fun τ hτ ↦ ?_
      simpa only [abs_of_nonneg (sub_nonneg.mpr hτ.2)] using hlow_pt b τ
    linarith [mul_le_mul_of_nonneg_left hint_le hδ.le, hmain (b - 1) b (by linarith),
      hφ_anti (by linarith : a ≤ b - 1),
      show (δ * (1 - Real.exp (-2 * M)) / (2 * M)) * ‖T b s v‖ ^ 2 =
        δ * ((1 - Real.exp (-2 * M)) / (2 * M) * ‖T b s v‖ ^ 2) by ring]

private lemma orbit_quadForm_fwd_exp_le {A W : ℝ → H →L[ℝ] H}
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T)
    {δ C₁ : ℝ} (hδ : 0 < δ) (hC₁ : 0 < C₁) (hW_norm : ∀ t, ‖W t‖ ≤ C₁)
    (hW_diff : Differentiable ℝ W)
    (hW_lyap : ∀ t x,
      ⟪deriv W t x + (A t).adjoint (W t x) + W t (A t x), x⟫_ℝ ≤ -δ * ⟪x, x⟫_ℝ)
    {s t R : ℝ} (hst : s ≤ t) (htR : t ≤ R) {v : H} :
    ⟪W t (T t s v), T t s v⟫_ℝ ≤
      C₁ * Real.exp (-(δ / C₁) * (t - s)) * ‖v‖ ^ 2 := by
  set φ : ℝ → ℝ := fun τ ↦ ⟪W τ (T τ s v), T τ s v⟫_ℝ
  set φ' : ℝ → ℝ := fun τ ↦ ⟪deriv W τ (T τ s v) + (A τ).adjoint (W τ (T τ s v)) +
    W τ (A τ (T τ s v)), T τ s v⟫_ℝ
  have hφ_d : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ := hasDerivAt_quadForm_orbit hT hW_diff s v
  let g : ℝ → ℝ := fun τ ↦ Real.exp ((δ / C₁) * (τ - s)) * φ τ
  have hg_d : ∀ τ : ℝ, HasDerivAt g
      (Real.exp ((δ / C₁) * (τ - s)) * ((δ / C₁) * φ τ + φ' τ)) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun r ↦ (δ / C₁) * (r - s)) (δ / C₁) τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).const_mul (δ / C₁)
    exact (hlin.exp.mul (hφ_d τ)).congr_deriv (by ring)
  have hφ_bd : ∀ τ : ℝ, |φ τ| ≤ C₁ * ‖T τ s v‖ ^ 2 := fun τ ↦ by
    calc |φ τ| ≤ ‖W τ (T τ s v)‖ * ‖T τ s v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖W τ‖ * ‖T τ s v‖) * ‖T τ s v‖ :=
            mul_le_mul_of_nonneg_right ((W τ).le_opNorm _) (norm_nonneg _)
      _ ≤ (C₁ * ‖T τ s v‖) * ‖T τ s v‖ := by gcongr; exact hW_norm τ
      _ = C₁ * ‖T τ s v‖ ^ 2 := by ring
  have hg_anti : AntitoneOn g (Icc s R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s R)
      (fun τ _ ↦ (hg_d τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hg_d τ).differentiableAt.differentiableWithinAt) fun τ _ ↦ ?_
    rw [(hg_d τ).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
    have hl := hW_lyap τ (T τ s v); rw [real_inner_self_eq_norm_sq] at hl
    have hdiv : (δ / C₁) * φ τ ≤ δ * ‖T τ s v‖ ^ 2 := by
      calc (δ / C₁) * φ τ ≤ (δ / C₁) * (C₁ * ‖T τ s v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hφ_bd τ)) (by positivity)
        _ = δ * ‖T τ s v‖ ^ 2 := by field_simp
    linarith
  have hgle : g t ≤ g s := hg_anti ⟨le_rfl, hst.trans htR⟩ ⟨hst, htR⟩ hst
  have hφs : φ s ≤ C₁ * ‖v‖ ^ 2 := by
    simpa [hT.diag s] using (le_abs_self (φ s)).trans (hφ_bd s)
  have hcancel : Real.exp (-(δ / C₁) * (t - s)) * Real.exp ((δ / C₁) * (t - s)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc φ t = Real.exp (-(δ / C₁) * (t - s)) * g t := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (-(δ / C₁) * (t - s)) * g s :=
          mul_le_mul_of_nonneg_left hgle (Real.exp_nonneg _)
    _ ≤ Real.exp (-(δ / C₁) * (t - s)) * (C₁ * ‖v‖ ^ 2) := by
          simp only [g, sub_self, mul_zero, Real.exp_zero, one_mul]
          exact mul_le_mul_of_nonneg_left hφs (Real.exp_nonneg _)
    _ = C₁ * Real.exp (-(δ / C₁) * (t - s)) * ‖v‖ ^ 2 := by ring

private lemma orbit_quadForm_bwd_exp_le {A W : ℝ → H →L[ℝ] H}
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T)
    {δ C₁ : ℝ} (hδ : 0 < δ) (hC₁ : 0 < C₁) (hW_norm : ∀ t, ‖W t‖ ≤ C₁)
    (hW_diff : Differentiable ℝ W)
    (hW_lyap : ∀ t x,
      ⟪deriv W t x + (A t).adjoint (W t x) + W t (A t x), x⟫_ℝ ≤ -δ * ⟪x, x⟫_ℝ)
    {s t R : ℝ} (hRt : -R ≤ t) (hts : t ≤ s) {v : H} :
    -⟪W t (T t s v), T t s v⟫_ℝ ≤
      C₁ * Real.exp (-(δ / C₁) * (s - t)) * ‖v‖ ^ 2 := by
  set φ : ℝ → ℝ := fun τ ↦ ⟪W τ (T τ s v), T τ s v⟫_ℝ
  set φ' : ℝ → ℝ := fun τ ↦ ⟪deriv W τ (T τ s v) + (A τ).adjoint (W τ (T τ s v)) +
    W τ (A τ (T τ s v)), T τ s v⟫_ℝ
  have hφ_d : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ := hasDerivAt_quadForm_orbit hT hW_diff s v
  let g : ℝ → ℝ := fun τ ↦ Real.exp ((δ / C₁) * (s - τ)) * (-φ τ)
  have hg_d : ∀ τ : ℝ, HasDerivAt g
      (Real.exp ((δ / C₁) * (s - τ)) * (-(δ / C₁) * (-φ τ) - φ' τ)) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun r ↦ (δ / C₁) * (s - r)) (-(δ / C₁)) τ :=
      (((hasDerivAt_const τ s).sub (hasDerivAt_id τ)).const_mul (δ / C₁)).congr_deriv (by ring)
    refine (hlin.exp.mul (hφ_d τ).neg).congr_deriv ?_
    change Real.exp ((δ / C₁) * (s - τ)) * (-(δ / C₁)) * (-φ τ) +
      Real.exp ((δ / C₁) * (s - τ)) * (-φ' τ) = _; ring
  have hφ_bd : ∀ τ : ℝ, |φ τ| ≤ C₁ * ‖T τ s v‖ ^ 2 := fun τ ↦ by
    calc |φ τ| ≤ ‖W τ (T τ s v)‖ * ‖T τ s v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖W τ‖ * ‖T τ s v‖) * ‖T τ s v‖ :=
            mul_le_mul_of_nonneg_right ((W τ).le_opNorm _) (norm_nonneg _)
      _ ≤ (C₁ * ‖T τ s v‖) * ‖T τ s v‖ := by gcongr; exact hW_norm τ
      _ = C₁ * ‖T τ s v‖ ^ 2 := by ring
  have hg_mono : MonotoneOn g (Icc (-R) s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-R) s)
      (fun τ _ ↦ (hg_d τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hg_d τ).differentiableAt.differentiableWithinAt) fun τ _ ↦ ?_
    rw [(hg_d τ).deriv]
    refine mul_nonneg (Real.exp_nonneg _) ?_
    have hl := hW_lyap τ (T τ s v); rw [real_inner_self_eq_norm_sq] at hl
    have hdiv : (δ / C₁) * (-φ τ) ≤ δ * ‖T τ s v‖ ^ 2 := by
      calc (δ / C₁) * (-φ τ) ≤ (δ / C₁) * (C₁ * ‖T τ s v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hφ_bd τ)) (by positivity)
        _ = δ * ‖T τ s v‖ ^ 2 := by field_simp
    linarith
  have hgle : g t ≤ g s := hg_mono ⟨hRt, hts⟩ ⟨hRt.trans hts, le_rfl⟩ hts
  have hφs : -φ s ≤ C₁ * ‖v‖ ^ 2 := by
    simpa [hT.diag s] using (neg_le_abs (φ s)).trans (hφ_bd s)
  have hcancel : Real.exp (-(δ / C₁) * (s - t)) * Real.exp ((δ / C₁) * (s - t)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc -φ t = Real.exp (-(δ / C₁) * (s - t)) * g t := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (-(δ / C₁) * (s - t)) * g s :=
          mul_le_mul_of_nonneg_left hgle (Real.exp_nonneg _)
    _ ≤ Real.exp (-(δ / C₁) * (s - t)) * (C₁ * ‖v‖ ^ 2) := by
          simp only [g, sub_self, mul_zero, Real.exp_zero, one_mul]
          exact mul_le_mul_of_nonneg_left hφs (Real.exp_nonneg _)
    _ = C₁ * Real.exp (-(δ / C₁) * (s - t)) * ‖v‖ ^ 2 := by ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma cauchySeq_of_norm_sub_le {u w : ℕ → H} {K : ℝ} (hK : 0 < K)
    (hw : CauchySeq w) (hle : ∀ m n : ℕ, ‖u m - u n‖ ≤ K * ‖w m - w n‖) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff] at hw ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hw (ε / K) (div_pos hε hK)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖u m - u n‖ ≤ K * ‖w m - w n‖ := hle m n
    _ < K * (ε / K) :=
          mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hN m hm n hn) hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma exists_bounded_proj_of_subspace_coercive {S : H →L[ℝ] H}
    (hS_sa : IsSelfAdjoint S) {C₁ c₀ : ℝ} (hS_norm : ‖S‖ ≤ C₁)
    (hC₁ : 0 < C₁) (hc₀ : 0 < c₀)
    {U V : Submodule ℝ H} (hU_closed : IsClosed (U : Set H)) (hV_closed : IsClosed (V : Set H))
    (hU_pos : ∀ x ∈ U, c₀ * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ)
    (hV_neg : ∀ y ∈ V, ⟪S y, y⟫_ℝ ≤ -c₀ * ‖y‖ ^ 2)
    (horth_triv : ∀ z : H, z ∈ (U ⊔ V)ᗮ → z = 0) :
    ∃ P : H →L[ℝ] H, IsIdempotentElem P ∧
      LinearMap.range (P : H →ₗ[ℝ] H) = U ∧ LinearMap.ker (P : H →ₗ[ℝ] H) = V ∧
      ‖P‖ ≤ 2 * C₁ / c₀ ∧ ‖ContinuousLinearMap.id ℝ H - P‖ ≤ 2 * C₁ / c₀ := by
  have hangle : ∀ x ∈ U, ∀ y ∈ V,
      ‖x‖ + ‖y‖ ≤ (2 * C₁ / c₀) * ‖x + y‖ := fun x hx y hy ↦ by
    have hcross : ⟪S x, y⟫_ℝ = ⟪S y, x⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hS_sa.adjoint_eq, real_inner_comm]
    have hid : ⟪S (x + y), x - y⟫_ℝ = ⟪S x, x⟫_ℝ - ⟪S y, y⟫_ℝ := by
      simp only [map_add, inner_add_left, inner_sub_right, hcross]; ring
    have hlow : c₀ * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ⟪S (x + y), x - y⟫_ℝ := by
      rw [hid]; linarith [hU_pos x hx, hV_neg y hy]
    have hupp : ⟪S (x + y), x - y⟫_ℝ ≤ C₁ * ‖x + y‖ * (‖x‖ + ‖y‖) := by
      calc ⟪S (x + y), x - y⟫_ℝ ≤ ‖S (x + y)‖ * ‖x - y‖ := real_inner_le_norm _ _
        _ ≤ (‖S‖ * ‖x + y‖) * (‖x‖ + ‖y‖) :=
              mul_le_mul (S.le_opNorm _) (norm_sub_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ (C₁ * ‖x + y‖) * (‖x‖ + ‖y‖) := by gcongr
        _ = C₁ * ‖x + y‖ * (‖x‖ + ‖y‖) := by ring
    have hcomb : c₀ * (‖x‖ + ‖y‖) ^ 2 ≤ 2 * C₁ * ‖x + y‖ * (‖x‖ + ‖y‖) := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    rcases eq_or_lt_of_le (add_nonneg (norm_nonneg x) (norm_nonneg y)) with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : c₀ * (‖x‖ + ‖y‖) ≤ 2 * C₁ * ‖x + y‖ :=
        le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hcomb) hpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith
  have hdisj : Disjoint U V := Submodule.disjoint_def.mpr fun x hxU hxV ↦ by
    have h0 := hangle x hxU (-x) (V.neg_mem hxV)
    simp only [add_neg_cancel, norm_zero, mul_zero, norm_neg] at h0
    exact norm_le_zero_iff.mp (by linarith [norm_nonneg x])
  have hsup_closed : IsClosed ((U ⊔ V : Submodule ℝ H) : Set H) := by
    refine SequentialSpace.isClosed_of_seq _ fun w w₀ hw_mem hw_lim ↦ ?_
    choose x hxU y hyV hxy using fun n ↦ Submodule.mem_sup.mp (hw_mem n)
    have hsum_bd : ∀ m n : ℕ,
        ‖x m - x n‖ + ‖y m - y n‖ ≤ (2 * C₁ / c₀) * ‖w m - w n‖ := fun m n ↦ by
      have hsub := hangle (x m - x n) (U.sub_mem (hxU m) (hxU n))
        (y m - y n) (V.sub_mem (hyV m) (hyV n))
      rwa [show (x m - x n) + (y m - y n) = w m - w n by rw [← hxy m, ← hxy n]; abel] at hsub
    obtain ⟨x₀, hx₀_lim⟩ := cauchySeq_tendsto_of_complete <|
      cauchySeq_of_norm_sub_le (by positivity) hw_lim.cauchySeq
        fun m n ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hsum_bd m n)
    obtain ⟨y₀, hy₀_lim⟩ := cauchySeq_tendsto_of_complete <|
      cauchySeq_of_norm_sub_le (by positivity) hw_lim.cauchySeq
        fun m n ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hsum_bd m n)
    rw [tendsto_nhds_unique hw_lim (by simpa only [hxy] using hx₀_lim.add hy₀_lim)]
    exact Submodule.add_mem_sup (hU_closed.mem_of_tendsto hx₀_lim (Eventually.of_forall hxU))
      (hV_closed.mem_of_tendsto hy₀_lim (Eventually.of_forall hyV))
  have hsup_top : U ⊔ V = ⊤ := by
    have : CompleteSpace (U ⊔ V : Submodule ℝ H) := hsup_closed.completeSpace_coe
    have htop := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := U ⊔ V)
    rwa [(Submodule.eq_bot_iff _).mpr horth_triv, sup_bot_eq] at htop
  have hisCompl : IsCompl U V := ⟨hdisj, codisjoint_iff.mpr hsup_top⟩
  let pLin : H →ₗ[ℝ] H := U.projection V hisCompl
  have hpq_bd : ∀ z : H, ‖pLin z‖ + ‖z - pLin z‖ ≤ (2 * C₁ / c₀) * ‖z‖ := fun z ↦ by
    simpa only [add_sub_cancel] using hangle (pLin z)
      (Submodule.projection_apply_mem hisCompl z) (z - pLin z)
      (Submodule.sub_projection_mem hisCompl z)
  have hp_bound : ∀ z : H, ‖pLin z‖ ≤ (2 * C₁ / c₀) * ‖z‖ :=
    fun z ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hpq_bd z)
  let P : H →L[ℝ] H := pLin.mkContinuous (2 * C₁ / c₀) hp_bound
  refine ⟨P, ?_, Submodule.range_projection hisCompl, ?_,
    LinearMap.mkContinuous_norm_le _ (by positivity) hp_bound,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦
      (le_add_of_nonneg_left (norm_nonneg (pLin z))).trans (hpq_bd z)⟩
  · ext z
    exact Submodule.projection_apply_of_mem_left hisCompl
      (Submodule.projection_apply_mem hisCompl z)
  · ext z
    exact Submodule.projection_apply_eq_zero_iff hisCompl

private noncomputable def posHorizonSubspace (T : ℝ → ℝ → H →L[ℝ] H) (Q_pol : ℝ → H →L[ℝ] H)
    (s R : ℝ) : Submodule ℝ H :=
  LinearMap.ker (((ContinuousLinearMap.id ℝ H - Q_pol R).comp (T R s)) : H →ₗ[ℝ] H)

private noncomputable def negHorizonSubspace (T : ℝ → ℝ → H →L[ℝ] H) (Q_pol : ℝ → H →L[ℝ] H)
    (s R : ℝ) : Submodule ℝ H :=
  LinearMap.ker (((Q_pol (-R)).comp (T (-R) s)) : H →ₗ[ℝ] H)

omit [CompleteSpace H] in
private lemma mem_posHorizonSubspace_iff {T : ℝ → ℝ → H →L[ℝ] H} {Q_pol : ℝ → H →L[ℝ] H}
    {s R : ℝ} {x : H} :
    x ∈ posHorizonSubspace T Q_pol s R ↔ Q_pol R (T R s x) = T R s x := by
  change (ContinuousLinearMap.id ℝ H - Q_pol R) (T R s x) = 0 ↔ _
  rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, eq_comm]

private lemma finiteHorizon_proj_exists
    {A W : ℝ → H →L[ℝ] H} (hA_cont : Continuous A)
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T)
    {M δ C₁ : ℝ} (hM_pos : 0 < M) (hM : ∀ t, ‖A t‖ ≤ M) (hδ : 0 < δ) (hC₁_pos : 0 < C₁)
    (hW_norm : ∀ t, ‖W t‖ ≤ C₁) (hW_diff : Differentiable ℝ W)
    (hW_sa : ∀ t, IsSelfAdjoint (W t)) (hW_unit : ∀ t, IsUnit (W t))
    (hW_lyap : ∀ t x,
      ⟪deriv W t x + (A t).adjoint (W t x) + W t (A t x), x⟫_ℝ ≤ -δ * ⟪x, x⟫_ℝ)
    {Q_pol : ℝ → H →L[ℝ] H}
    (hQ_pol : ∀ t : ℝ, IsIdempotentElem (Q_pol t) ∧ IsSelfAdjoint (Q_pol t) ∧
      Commute (W t) (Q_pol t) ∧ ‖Q_pol t‖ ≤ 1 ∧ ‖ContinuousLinearMap.id ℝ H - Q_pol t‖ ≤ 1 ∧
      (∀ x : H, Q_pol t x = x → 0 ≤ ⟪W t x, x⟫_ℝ) ∧
      (∀ x : H, Q_pol t x = 0 → ⟪W t x, x⟫_ℝ ≤ 0))
    {s R : ℝ} (hR : |s| + 1 ≤ R) :
    ∃ P : H →L[ℝ] H,
      IsIdempotentElem P ∧
      LinearMap.range (P : H →ₗ[ℝ] H) = posHorizonSubspace T Q_pol s R ∧
      LinearMap.ker (P : H →ₗ[ℝ] H) = negHorizonSubspace T Q_pol s R ∧
      ‖P‖ ≤ 2 * C₁ / (δ * (1 - Real.exp (-2 * M)) / (2 * M)) ∧
      ‖ContinuousLinearMap.id ℝ H - P‖ ≤
        2 * C₁ / (δ * (1 - Real.exp (-2 * M)) / (2 * M)) := by
  have hexp_lt : Real.exp (-2 * M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set c₀ : ℝ := δ * (1 - Real.exp (-2 * M)) / (2 * M)
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos hδ (sub_pos.mpr hexp_lt)) (by positivity)
  have hVpos_closed : IsClosed (posHorizonSubspace T Q_pol s R : Set H) :=
    ContinuousLinearMap.isClosed_ker _
  have hVneg_closed : IsClosed (negHorizonSubspace T Q_pol s R : Set H) :=
    ContinuousLinearMap.isClosed_ker _
  have hQ_idem_apply : ∀ (r : ℝ) (x : H), Q_pol r (Q_pol r x) = Q_pol r x := fun r x ↦ by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hQ_pol r).1.eq x
  have hWinv_comm_Q : ∀ (r : ℝ) (u : H),
      Q_pol r (Ring.inverse (W r) u) = Ring.inverse (W r) (Q_pol r u) := fun r u ↦ by
    have hcomm : Ring.inverse (W r) * Q_pol r = Q_pol r * Ring.inverse (W r) := by
      calc Ring.inverse (W r) * Q_pol r
          = Ring.inverse (W r) * Q_pol r * (W r * Ring.inverse (W r)) := by
              rw [Ring.mul_inverse_cancel _ (hW_unit r), mul_one]
        _ = Ring.inverse (W r) * (Q_pol r * W r) * Ring.inverse (W r) := by simp only [mul_assoc]
        _ = Ring.inverse (W r) * (W r * Q_pol r) * Ring.inverse (W r) := by
              rw [(hQ_pol r).2.2.1.eq]
        _ = (Ring.inverse (W r) * W r) * (Q_pol r * Ring.inverse (W r)) := by simp only [mul_assoc]
        _ = Q_pol r * Ring.inverse (W r) := by rw [Ring.inverse_mul_cancel _ (hW_unit r), one_mul]
    exact (DFunLike.congr_fun hcomm u).symm
  have hs_abs := abs_le.mp (by linarith : |s| ≤ R - 1)
  have hsR : s + 1 ≤ R := by linarith [hs_abs.2]
  have hRs : -R + 1 ≤ s := by linarith [hs_abs.1]
  refine exists_bounded_proj_of_subspace_coercive (hW_sa s) (hW_norm s) hC₁_pos hc₀_pos
    hVpos_closed hVneg_closed (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun z hz ↦ ?_)
  · have hWR_pos : 0 ≤ ⟪W R (T R s x), T R s x⟫_ℝ :=
      (hQ_pol R).2.2.2.2.2.1 _ (mem_posHorizonSubspace_iff.mp hx)
    have hdiff := (orbit_quadForm_diff_ge hA_cont hT hM_pos hM hδ hW_diff hW_lyap
      (by linarith : s ≤ R) s x).2.1 hsR
    rw [hT.diag s, ContinuousLinearMap.id_apply] at hdiff
    linarith [show c₀ * ‖x‖ ^ 2 = (δ * (1 - Real.exp (-2 * M)) / (2 * M)) * ‖x‖ ^ 2 from rfl]
  · have hWR_neg : ⟪W (-R) (T (-R) s y), T (-R) s y⟫_ℝ ≤ 0 := (hQ_pol (-R)).2.2.2.2.2.2 _ hy
    have hdiff := (orbit_quadForm_diff_ge hA_cont hT hM_pos hM hδ hW_diff hW_lyap
      (by linarith : -R ≤ s) s y).2.2 hRs
    rw [hT.diag s, ContinuousLinearMap.id_apply] at hdiff
    linarith [show c₀ * ‖y‖ ^ 2 = (δ * (1 - Real.exp (-2 * M)) / (2 * M)) * ‖y‖ ^ 2 from rfl]
  · by_contra hz0
    have hQR_zero : Q_pol R ((T s R).adjoint z) = 0 := by
      set u : H := Q_pol R ((T s R).adjoint z)
      have hmem : T s R u ∈ posHorizonSubspace T Q_pol s R := by
        rw [mem_posHorizonSubspace_iff, hT.comp_symm_apply hA_cont R s, hQ_idem_apply]
      have h0 : ⟪T s R u, z⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.mem_sup_left hmem)
      have hu0 : ⟪u, u⟫_ℝ = 0 := by
        calc ⟪u, u⟫_ℝ = ⟪u, Q_pol R ((T s R).adjoint z)⟫_ℝ := rfl
          _ = ⟪u, (Q_pol R).adjoint ((T s R).adjoint z)⟫_ℝ := by
                rw [(hQ_pol R).2.1.adjoint_eq]
          _ = ⟪Q_pol R u, (T s R).adjoint z⟫_ℝ := ContinuousLinearMap.adjoint_inner_right _ _ _
          _ = ⟪u, (T s R).adjoint z⟫_ℝ := by rw [show Q_pol R u = u from hQ_idem_apply R _]
          _ = ⟪T s R u, z⟫_ℝ := ContinuousLinearMap.adjoint_inner_right _ _ _
          _ = 0 := h0
      exact inner_self_eq_zero.mp hu0
    have hQmR_fix : Q_pol (-R) ((T s (-R)).adjoint z) = (T s (-R)).adjoint z := by
      set u : H := (ContinuousLinearMap.id ℝ H - Q_pol (-R)) ((T s (-R)).adjoint z)
      have hQu : Q_pol (-R) u = 0 := by simp [u, hQ_idem_apply]
      have hmem : T s (-R) u ∈ negHorizonSubspace T Q_pol s R := by
        change Q_pol (-R) (T (-R) s (T s (-R) u)) = 0
        rw [hT.comp_symm_apply hA_cont (-R) s, hQu]
      have h0 : ⟪T s (-R) u, z⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.mem_sup_right hmem)
      have hsub_sa : IsSelfAdjoint (ContinuousLinearMap.id ℝ H - Q_pol (-R)) :=
        ContinuousLinearMap.isSelfAdjoint_iff'.mpr
          (by simp [ContinuousLinearMap.adjoint_id, (hQ_pol (-R)).2.1.adjoint_eq])
      have hu0 : ⟪u, u⟫_ℝ = 0 := by
        calc ⟪u, u⟫_ℝ = ⟪u, (ContinuousLinearMap.id ℝ H - Q_pol (-R))
                ((T s (-R)).adjoint z)⟫_ℝ := rfl
          _ = ⟪u, (ContinuousLinearMap.id ℝ H - Q_pol (-R)).adjoint
                ((T s (-R)).adjoint z)⟫_ℝ := by rw [hsub_sa.adjoint_eq]
          _ = ⟪(ContinuousLinearMap.id ℝ H - Q_pol (-R)) u, (T s (-R)).adjoint z⟫_ℝ :=
                ContinuousLinearMap.adjoint_inner_right _ _ _
          _ = ⟪u, (T s (-R)).adjoint z⟫_ℝ := by
                rw [sub_apply, ContinuousLinearMap.id_apply, hQu, sub_zero]
          _ = ⟪T s (-R) u, z⟫_ℝ := ContinuousLinearMap.adjoint_inner_right _ _ _
          _ = 0 := h0
      exact (sub_eq_zero.mp (inner_self_eq_zero.mp hu0)).symm
    set Ψ : ℝ → ℝ := fun τ ↦ ⟪Ring.inverse (W τ) ((T s τ).adjoint z), (T s τ).adjoint z⟫_ℝ
    let wDual (τ : ℝ) : H := Ring.inverse (W τ) ((T s τ).adjoint z)
    let Ψ' (τ : ℝ) : ℝ :=
      -⟪deriv W τ (wDual τ) + (A τ).adjoint (W τ (wDual τ)) + W τ (A τ (wDual τ)), wDual τ⟫_ℝ
    have hΨ_d : ∀ τ : ℝ, HasDerivAt Ψ (Ψ' τ) τ :=
      hasDerivAt_dualQuadForm_orbit hA_cont hT hW_diff hW_sa hW_unit s z
    have hΨ'_ge : ∀ τ : ℝ, δ * ‖wDual τ‖ ^ 2 ≤ Ψ' τ := fun τ ↦ by
      have hl := hW_lyap τ (wDual τ); rw [real_inner_self_eq_norm_sq] at hl; linarith
    have hΨ_mono : Monotone Ψ := monotone_of_deriv_nonneg (fun τ ↦ (hΨ_d τ).differentiableAt)
      (fun τ ↦ by rw [(hΨ_d τ).deriv]; linarith [hΨ'_ge τ, sq_nonneg ‖wDual τ‖,
        mul_nonneg hδ.le (sq_nonneg ‖wDual τ‖)])
    have hW_wDual : ∀ τ : ℝ, W τ (wDual τ) = (T s τ).adjoint z := fun τ ↦ by
      change (W τ * Ring.inverse (W τ)) ((T s τ).adjoint z) = _
      rw [Ring.mul_inverse_cancel _ (hW_unit τ), one_apply_eq_self]
    have hΨ_R_nonpos : Ψ R ≤ 0 := by
      have hwR : Q_pol R (wDual R) = 0 := by
        dsimp only [wDual]; rw [hWinv_comm_Q, hQR_zero, map_zero]
      have hEq : Ψ R = ⟪W R (wDual R), wDual R⟫_ℝ := by
        change ⟪wDual R, (T s R).adjoint z⟫_ℝ = _; rw [← hW_wDual R, real_inner_comm]
      rw [hEq]; exact (hQ_pol R).2.2.2.2.2.2 _ hwR
    have hΨ_mR_nonneg : 0 ≤ Ψ (-R) := by
      have hwmR : Q_pol (-R) (wDual (-R)) = wDual (-R) := by
        dsimp only [wDual]; rw [hWinv_comm_Q, hQmR_fix]
      have hEq : Ψ (-R) = ⟪W (-R) (wDual (-R)), wDual (-R)⟫_ℝ := by
        change ⟪wDual (-R), (T s (-R)).adjoint z⟫_ℝ = _; rw [← hW_wDual (-R), real_inner_comm]
      rw [hEq]; exact (hQ_pol (-R)).2.2.2.2.2.1 _ hwmR
    have hws_ne : wDual s ≠ 0 := by
      intro hw0
      have hzs : (T s s).adjoint z = z := by
        rw [hT.diag s, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      have := hW_wDual s; rw [hw0, map_zero, hzs] at this; exact hz0 this.symm
    have hws_pos : 0 < ‖wDual s‖ := norm_pos_iff.mpr hws_ne
    have hΨ's_pos : 0 < Ψ' s := lt_of_lt_of_le (by positivity) (hΨ'_ge s)
    have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ * (Ψ (s + h) - Ψ s)) (𝓝[>] 0) (𝓝 (Ψ' s)) := by
      simpa only [smul_eq_mul] using (hΨ_d s).tendsto_slope_zero_right
    obtain ⟨h, hh_pos, hh_ioo⟩ :=
      (((hsl.eventually (lt_mem_nhds hΨ's_pos)).and (Ioo_mem_nhdsGT zero_lt_one))).exists
    have hΨ_lt : Ψ s < Ψ (s + h) := by
      linarith [pos_of_mul_pos_right hh_pos (inv_pos.mpr hh_ioo.1).le]
    linarith [hΨ_mono (by linarith : -R ≤ s), hΨ_mono (by linarith [hh_ioo.2] : s + h ≤ R)]

/-- Converse implication `(ii) → (i)`: if a continuous bounded generator `A : ℝ → H →L[ℝ] H`
admits a quadratic Lyapunov operator family, then its linear ODE propagator `T` admits a uniform
exponential dichotomy on `ℝ`. -/
theorem hasUniformContMuDichotomyOn_of_hasQuadraticLyapunovOp
    {A : ℝ → H →L[ℝ] H} (hA_cont : Continuous A) (hA_bdd : ∃ M : ℝ, ∀ t : ℝ, ‖A t‖ ≤ M)
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T)
    (hlyap : HasQuadraticLyapunovOp A) :
    HasUniformContMuDichotomyOn univ T Real.exp := by
  obtain ⟨M₀, hM₀⟩ := hA_bdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM : ∀ t : ℝ, ‖A t‖ ≤ M := fun t ↦ (hM₀ t).trans (le_max_left M₀ 1)
  obtain ⟨W, δ, C₁₀, _, hδ, hW_norm₀, hW_diff, hW_sa, hW_inv, hW_lyap⟩ := hlyap
  set C₁ : ℝ := max C₁₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₁₀ 1)
  have hW_norm : ∀ t : ℝ, ‖W t‖ ≤ C₁ := fun t ↦ (hW_norm₀ t).trans (le_max_left C₁₀ 1)
  have hW_unit : ∀ t : ℝ, IsUnit (W t) := fun t ↦ by
    obtain ⟨e, he, -⟩ := hW_inv t; exact he ▸ ⟨e.toUnit, rfl⟩
  have hexp_lt : Real.exp (-2 * M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set c₀ : ℝ := δ * (1 - Real.exp (-2 * M)) / (2 * M)
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos hδ (sub_pos.mpr hexp_lt)) (by positivity)
  set K_P : ℝ := 2 * C₁ / c₀
  have hKP_pos : 0 < K_P := by positivity
  choose Q_pol hQ_pol using
    fun t : ℝ ↦ exists_polar_proj_of_selfAdjoint_isUnit (hW_sa t) (hW_unit t)
  let V_pos := posHorizonSubspace T Q_pol
  let V_neg := negHorizonSubspace T Q_pol
  have hVpos_map : ∀ t s R : ℝ, ∀ x ∈ V_pos s R, T t s x ∈ V_pos t R := fun t s R x hx ↦ by
    rw [mem_posHorizonSubspace_iff] at hx ⊢; rwa [hT.comp_apply hA_cont R t s]
  have hVneg_map : ∀ t s R : ℝ, ∀ x ∈ V_neg s R, T t s x ∈ V_neg t R := fun t s R x hx ↦ by
    change Q_pol (-R) (T (-R) t (T t s x)) = 0; rwa [hT.comp_apply hA_cont (-R) t s]
  have hex_Pfin : ∀ s R : ℝ, |s| + 1 ≤ R →
      ∃ P : H →L[ℝ] H,
        IsIdempotentElem P ∧ LinearMap.range (P : H →ₗ[ℝ] H) = V_pos s R ∧
        LinearMap.ker (P : H →ₗ[ℝ] H) = V_neg s R ∧
        ‖P‖ ≤ K_P ∧ ‖ContinuousLinearMap.id ℝ H - P‖ ≤ K_P := fun s R hR ↦
    finiteHorizon_proj_exists hA_cont hT hM_pos hM hδ hC₁_pos hW_norm hW_diff hW_sa hW_unit
      hW_lyap hQ_pol hR
  let P_fin (s R : ℝ) : H →L[ℝ] H := by
    classical exact if h : |s| + 1 ≤ R then (hex_Pfin s R h).choose else 0
  have hPfin_spec : ∀ {s R : ℝ} (h : |s| + 1 ≤ R),
      IsIdempotentElem (P_fin s R) ∧ LinearMap.range (P_fin s R : H →ₗ[ℝ] H) = V_pos s R ∧
      LinearMap.ker (P_fin s R : H →ₗ[ℝ] H) = V_neg s R ∧
      ‖P_fin s R‖ ≤ K_P ∧ ‖ContinuousLinearMap.id ℝ H - P_fin s R‖ ≤ K_P := fun {s R} h ↦ by
    have heq : P_fin s R = (hex_Pfin s R h).choose := by
      dsimp only [P_fin]; exact dite_eq_left_of_eq_true (eq_true h)
    simpa only [heq] using (hex_Pfin s R h).choose_spec
  have hPfin_mem_pos : ∀ {s R : ℝ}, |s| + 1 ≤ R → ∀ v : H, P_fin s R v ∈ V_pos s R :=
    fun h v ↦ (hPfin_spec h).2.1 ▸ LinearMap.mem_range_self _ v
  have hPfin_mem_neg : ∀ {s R : ℝ}, |s| + 1 ≤ R → ∀ v : H,
      (ContinuousLinearMap.id ℝ H - P_fin s R) v ∈ V_neg s R := fun {s R} h v ↦ by
    rw [← (hPfin_spec h).2.2.1, LinearMap.mem_ker]
    have hPP : P_fin s R (P_fin s R v) = P_fin s R v := by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hPfin_spec h).1.eq v
    change P_fin s R ((ContinuousLinearMap.id ℝ H - P_fin s R) v) = 0; simp [hPP]
  have hPfin_equivar : ∀ {t s R : ℝ}, |t| + 1 ≤ R → |s| + 1 ≤ R →
      (P_fin t R).comp (T t s) = (T t s).comp (P_fin s R) := fun {t s R} ht hs ↦ by
    ext v
    have hv_split : T t s v =
        T t s (P_fin s R v) + T t s ((ContinuousLinearMap.id ℝ H - P_fin s R) v) := by
      rw [← map_add]; simp
    have h1 : P_fin t R (T t s (P_fin s R v)) = T t s (P_fin s R v) := by
      obtain ⟨w, hw⟩ : T t s (P_fin s R v) ∈ LinearMap.range (P_fin t R : H →ₗ[ℝ] H) := by
        rw [(hPfin_spec ht).2.1]; exact hVpos_map t s R _ (hPfin_mem_pos hs v)
      change P_fin t R w = T t s (P_fin s R v) at hw; rw [← hw]
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hPfin_spec ht).1.eq w
    have h2 : P_fin t R (T t s ((ContinuousLinearMap.id ℝ H - P_fin s R) v)) = 0 := by
      change T t s ((ContinuousLinearMap.id ℝ H - P_fin s R) v) ∈
        LinearMap.ker (P_fin t R : H →ₗ[ℝ] H)
      rw [(hPfin_spec ht).2.2.1]; exact hVneg_map t s R _ (hPfin_mem_neg hs v)
    simp only [ContinuousLinearMap.comp_apply]; rw [hv_split, map_add, h1, h2, add_zero]
  have hVpos_decay_sq : ∀ {s t R : ℝ}, s ≤ t → t + 1 ≤ R → ∀ x ∈ V_pos s R,
      c₀ * ‖T t s x‖ ^ 2 ≤ C₁ * Real.exp (-(δ / C₁) * (t - s)) * ‖x‖ ^ 2 :=
    fun {s t R} hst htR x hx ↦ by
      have hWR : 0 ≤ ⟪W R (T R s x), T R s x⟫_ℝ :=
        (hQ_pol R).2.2.2.2.2.1 _ (mem_posHorizonSubspace_iff.mp hx)
      have hdiff := (orbit_quadForm_diff_ge hA_cont hT hM_pos hM hδ hW_diff hW_lyap
        (by linarith : t ≤ R) s x).2.1 htR
      have hexp := orbit_quadForm_fwd_exp_le hT hδ hC₁_pos hW_norm hW_diff hW_lyap
        hst (by linarith : t ≤ R) (v := x)
      linarith [show c₀ * ‖T t s x‖ ^ 2 =
        (δ * (1 - Real.exp (-2 * M)) / (2 * M)) * ‖T t s x‖ ^ 2 from rfl]
  have hVneg_decay_sq : ∀ {s t R : ℝ}, -R + 1 ≤ t → t ≤ s → ∀ y ∈ V_neg s R,
      c₀ * ‖T t s y‖ ^ 2 ≤ C₁ * Real.exp (-(δ / C₁) * (s - t)) * ‖y‖ ^ 2 :=
    fun {s t R} htR hts y hy ↦ by
      have hWR : ⟪W (-R) (T (-R) s y), T (-R) s y⟫_ℝ ≤ 0 := (hQ_pol (-R)).2.2.2.2.2.2 _ hy
      have hdiff := (orbit_quadForm_diff_ge hA_cont hT hM_pos hM hδ hW_diff hW_lyap
        (by linarith : -R ≤ t) s y).2.2 htR
      have hexp := orbit_quadForm_bwd_exp_le hT hδ hC₁_pos hW_norm hW_diff hW_lyap
        (by linarith : -R ≤ t) hts (v := y)
      linarith [show c₀ * ‖T t s y‖ ^ 2 =
        (δ * (1 - Real.exp (-2 * M)) / (2 * M)) * ‖T t s y‖ ^ 2 from rfl]
  set ν : ℝ := δ / (2 * C₁)
  have hν_pos : 0 < ν := by positivity
  set K_step : ℝ := Real.sqrt (2 * C₁ ^ 2 * K_P ^ 2 / c₀ ^ 2)
  have hKstep_nonneg : 0 ≤ K_step := Real.sqrt_nonneg _
  have hPfin_step : ∀ {s R₁ R₂ : ℝ}, |s| + 1 ≤ R₁ → R₁ + 1 ≤ R₂ →
      ‖P_fin s R₁ - P_fin s R₂‖ ≤ K_step * Real.exp (-ν * (R₁ - |s|)) :=
    fun {s R₁ R₂} hR₁ hR₂ ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      set x₁ : H := P_fin s R₁ v; set x₂ : H := P_fin s R₂ v
      set y₁ : H := (ContinuousLinearMap.id ℝ H - P_fin s R₁) v
      set y₂ : H := (ContinuousLinearMap.id ℝ H - P_fin s R₂) v
      set u : H := x₁ - x₂
      have hu_eq_y : u = y₂ - y₁ := by
        simp only [u, x₁, x₂, y₁, y₂, sub_apply, ContinuousLinearMap.id_apply]; abel
      have hs_abs := abs_le.mp (by linarith : |s| ≤ R₁ - 1)
      have hsR₁ : s + 1 ≤ R₁ := by linarith [hs_abs.2]
      have hR₂_ge : |s| + 1 ≤ R₂ := by linarith
      have hu_coerc : c₀ * ‖u‖ ^ 2 ≤
          ⟪W (-R₁) (T (-R₁) s u), T (-R₁) s u⟫_ℝ - ⟪W R₁ (T R₁ s u), T R₁ s u⟫_ℝ := by
        have h1 := (orbit_quadForm_diff_ge hA_cont hT hM_pos hM hδ hW_diff hW_lyap
          (by linarith [hs_abs.2] : s ≤ R₁) s u).2.1 hsR₁
        have h2 := (orbit_quadForm_diff_ge hA_cont hT hM_pos hM hδ hW_diff hW_lyap
          (by linarith [hs_abs.1] : -R₁ ≤ s) s u).1
        have hint_nonneg : 0 ≤ δ * ∫ τ in (-R₁)..s, ‖T τ s u‖ ^ 2 :=
          mul_nonneg hδ.le
            (intervalIntegral.integral_nonneg (by linarith [hs_abs.1]) fun _ _ ↦ sq_nonneg _)
        rw [hT.diag s, ContinuousLinearMap.id_apply] at h1 h2
        linarith [show c₀ * ‖u‖ ^ 2 = (δ * (1 - Real.exp (-2 * M)) / (2 * M)) * ‖u‖ ^ 2 from rfl]
      have hbd_R₁ : -⟪W R₁ (T R₁ s u), T R₁ s u⟫_ℝ ≤
          (C₁ ^ 2 * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 := by
        have hsub : T R₁ s u = T R₁ s x₁ - T R₁ s x₂ := map_sub (T R₁ s) x₁ x₂
        have hx₁_mem : Q_pol R₁ (T R₁ s x₁) = T R₁ s x₁ :=
          mem_posHorizonSubspace_iff.mp (hPfin_mem_pos hR₁ v)
        have hq := quadForm_sub_ge_of_polar_proj (hW_sa R₁) (hW_norm R₁) hC₁_pos.le
          (hQ_pol R₁).1 (hQ_pol R₁).2.1 (hQ_pol R₁).2.2.1 (hQ_pol R₁).2.2.2.2.1
          (hQ_pol R₁).2.2.2.2.2.1 hx₁_mem (T R₁ s x₂)
        rw [← hsub] at hq
        have hdec := hVpos_decay_sq (by linarith [hs_abs.2] : s ≤ R₁) hR₂ x₂
          (hPfin_mem_pos hR₂_ge v)
        have hx₂_norm : ‖x₂‖ ≤ K_P * ‖v‖ :=
          ((P_fin s R₂).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hPfin_spec hR₂_ge).2.2.2.1 (norm_nonneg v))
        have hexp_mono : Real.exp (-(δ / C₁) * (R₁ - s)) ≤ Real.exp (-(δ / C₁) * (R₁ - |s|)) := by
          refine Real.exp_le_exp.mpr ?_
          have hle : R₁ - |s| ≤ R₁ - s := by linarith [le_abs_self s]
          exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (by positivity))
        have hTx₂ : ‖T R₁ s x₂‖ ^ 2 ≤
            (C₁ * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 := by
          rw [← le_div_iff₀' hc₀_pos] at hdec
          calc ‖T R₁ s x₂‖ ^ 2 ≤ (C₁ * Real.exp (-(δ / C₁) * (R₁ - s)) * ‖x₂‖ ^ 2) / c₀ := hdec
            _ ≤ (C₁ * Real.exp (-(δ / C₁) * (R₁ - |s|)) * (K_P * ‖v‖) ^ 2) / c₀ := by gcongr
            _ = (C₁ * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 := by ring
        have hmul := mul_le_mul_of_nonneg_left hTx₂ hC₁_pos.le
        linarith [show C₁ * ((C₁ * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2) =
          (C₁ ^ 2 * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 by ring]
      have hbd_mR₁ : ⟪W (-R₁) (T (-R₁) s u), T (-R₁) s u⟫_ℝ ≤
          (C₁ ^ 2 * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 := by
        have hsub : T (-R₁) s u = T (-R₁) s y₂ - T (-R₁) s y₁ := by
          rw [hu_eq_y, map_sub]
        have hy₁_mem : Q_pol (-R₁) (T (-R₁) s y₁) = 0 := hPfin_mem_neg hR₁ v
        have hq := quadForm_sub_le_of_polar_proj (hW_sa (-R₁)) (hW_norm (-R₁)) hC₁_pos.le
          (hQ_pol (-R₁)).1 (hQ_pol (-R₁)).2.1 (hQ_pol (-R₁)).2.2.1 (hQ_pol (-R₁)).2.2.2.1
          (hQ_pol (-R₁)).2.2.2.2.2.2 hy₁_mem (T (-R₁) s y₂)
        rw [← hsub] at hq
        have hdec := hVneg_decay_sq (by linarith : -R₂ + 1 ≤ -R₁)
          (by linarith [hs_abs.1] : -R₁ ≤ s) y₂ (hPfin_mem_neg hR₂_ge v)
        have hy₂_norm : ‖y₂‖ ≤ K_P * ‖v‖ :=
          ((ContinuousLinearMap.id ℝ H - P_fin s R₂).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hPfin_spec hR₂_ge).2.2.2.2 (norm_nonneg v))
        have hexp_mono : Real.exp (-(δ / C₁) * (s - (-R₁))) ≤
            Real.exp (-(δ / C₁) * (R₁ - |s|)) := by
          refine Real.exp_le_exp.mpr ?_
          have hle : R₁ - |s| ≤ s - (-R₁) := by linarith [neg_le_abs s]
          exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (by positivity))
        have hTy₂ : ‖T (-R₁) s y₂‖ ^ 2 ≤
            (C₁ * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 := by
          rw [← le_div_iff₀' hc₀_pos] at hdec
          calc ‖T (-R₁) s y₂‖ ^ 2 ≤
                (C₁ * Real.exp (-(δ / C₁) * (s - (-R₁))) * ‖y₂‖ ^ 2) / c₀ := hdec
            _ ≤ (C₁ * Real.exp (-(δ / C₁) * (R₁ - |s|)) * (K_P * ‖v‖) ^ 2) / c₀ := by gcongr
            _ = (C₁ * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 := by ring
        have hmul := mul_le_mul_of_nonneg_left hTy₂ hC₁_pos.le
        linarith [show C₁ * ((C₁ * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2) =
          (C₁ ^ 2 * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 by ring]
      have hu_sq : ‖u‖ ^ 2 ≤ (K_step * Real.exp (-ν * (R₁ - |s|)) * ‖v‖) ^ 2 := by
        have hsum : c₀ * ‖u‖ ^ 2 ≤
            (2 * C₁ ^ 2 * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 := by
          have hadd := add_le_add hbd_mR₁ hbd_R₁
          calc c₀ * ‖u‖ ^ 2 ≤ ⟪W (-R₁) (T (-R₁) s u), T (-R₁) s u⟫_ℝ +
                (-⟪W R₁ (T R₁ s u), T R₁ s u⟫_ℝ) := by linarith
            _ ≤ (C₁ ^ 2 * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 +
                (C₁ ^ 2 * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 := hadd
            _ = (2 * C₁ ^ 2 * K_P ^ 2 / c₀) * Real.exp (-(δ / C₁) * (R₁ - |s|)) * ‖v‖ ^ 2 := by
                ring
        rw [← le_div_iff₀' hc₀_pos] at hsum
        refine hsum.trans_eq ?_
        have hKsq : K_step ^ 2 = 2 * C₁ ^ 2 * K_P ^ 2 / c₀ ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hexpsq : Real.exp (-ν * (R₁ - |s|)) ^ 2 = Real.exp (-(δ / C₁) * (R₁ - |s|)) := by
          rw [← Real.exp_nat_mul]; congr 1; simp only [ν]; push_cast; field_simp
        rw [mul_pow, mul_pow, hKsq, hexpsq]
        field_simp
      have hrhs_nonneg : 0 ≤ K_step * Real.exp (-ν * (R₁ - |s|)) * ‖v‖ := by positivity
      simpa only [u, x₁, x₂, sub_apply] using (sq_le_sq₀ (norm_nonneg u) hrhs_nonneg).mp hu_sq
  have hPfin_cauchy : ∀ s : ℝ, CauchySeq (fun n : ℕ ↦ P_fin s (n : ℝ)) := fun s ↦ by
    set N₀ : ℕ := Nat.ceil (|s| + 1)
    have hb_lim : Tendsto (fun N : ℕ ↦ 2 * K_step * Real.exp (ν * |s|) * Real.exp (-ν * (N : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ -ν * (N : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hν_pos) tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul
        (2 * K_step * Real.exp (ν * |s|))
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (hb_lim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
    have hm0 : |s| + 1 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left N₀ N₁).trans hm))
    have hn0 : |s| + 1 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left N₀ N₁).trans hn))
    set k : ℕ := max m n + 1
    have hmk : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_succ (le_max_left m n)
    have hnk : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_succ (le_max_right m n)
    have hstep_m := hPfin_step hm0 hmk
    have hstep_n := hPfin_step hn0 hnk
    set N : ℕ := max N₀ N₁
    have hexp_m : Real.exp (-ν * ((m : ℝ) - |s|)) ≤
        Real.exp (ν * |s|) * Real.exp (-ν * (N : ℝ)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      nlinarith
    have hexp_n : Real.exp (-ν * ((n : ℝ) - |s|)) ≤
        Real.exp (ν * |s|) * Real.exp (-ν * (N : ℝ)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    rw [dist_eq_norm]
    calc ‖P_fin s (m : ℝ) - P_fin s (n : ℝ)‖
        = ‖(P_fin s (m : ℝ) - P_fin s (k : ℝ)) - (P_fin s (n : ℝ) - P_fin s (k : ℝ))‖ := by
            rw [sub_sub_sub_cancel_right]
      _ ≤ ‖P_fin s (m : ℝ) - P_fin s (k : ℝ)‖ + ‖P_fin s (n : ℝ) - P_fin s (k : ℝ)‖ :=
            norm_sub_le _ _
      _ ≤ K_step * Real.exp (-ν * ((m : ℝ) - |s|)) + K_step * Real.exp (-ν * ((n : ℝ) - |s|)) :=
            add_le_add hstep_m hstep_n
      _ ≤ K_step * (Real.exp (ν * |s|) * Real.exp (-ν * (N : ℝ))) +
            K_step * (Real.exp (ν * |s|) * Real.exp (-ν * (N : ℝ))) := by gcongr
      _ = 2 * K_step * Real.exp (ν * |s|) * Real.exp (-ν * (N : ℝ)) := by ring
      _ < ε := hN₁ N (le_max_right N₀ N₁)
  choose P hP_lim using fun s : ℝ ↦ cauchySeq_tendsto_of_complete (hPfin_cauchy s)
  have hP_idem : ∀ s : ℝ, IsIdempotentElem (P s) := fun s ↦ by
    change P s * P s = P s
    have hmul_lim : Tendsto (fun n : ℕ ↦ P_fin s (n : ℝ) * P_fin s (n : ℝ)) atTop
        (𝓝 (P s * P s)) := (hP_lim s).mul (hP_lim s)
    refine tendsto_nhds_unique hmul_lim ((hP_lim s).congr' ?_)
    filter_upwards [eventually_ge_atTop (Nat.ceil (|s| + 1))] with n hn
    exact ((hPfin_spec ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))).1).eq.symm
  have hP_comm_all : ∀ t s : ℝ, (T t s).comp (P s) = (P t).comp (T t s) := fun t s ↦ by
    have hL : Tendsto (fun n : ℕ ↦ (T t s).comp (P_fin s (n : ℝ))) atTop
        (𝓝 ((T t s).comp (P s))) :=
      ((ContinuousLinearMap.compL ℝ H H H (T t s)).continuous.tendsto _).comp (hP_lim s)
    have hR : Tendsto (fun n : ℕ ↦ (P_fin t (n : ℝ)).comp (T t s)) atTop
        (𝓝 ((P t).comp (T t s))) :=
      (((ContinuousLinearMap.compL ℝ H H H).flip (T t s)).continuous.tendsto _).comp (hP_lim t)
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    set N_ts : ℕ := max (Nat.ceil (|t| + 1)) (Nat.ceil (|s| + 1))
    filter_upwards [eventually_ge_atTop N_ts] with n hn
    exact hPfin_equivar
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn)))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have hP_ker : ∀ t s : ℝ, RestrictsToKerEquiv (T t s) (P s) (P t) := fun t s ↦ by
    have hf : ∀ x ∈ LinearMap.ker (P s : H →ₗ[ℝ] H),
        T t s x ∈ LinearMap.ker (P t : H →ₗ[ℝ] H) := fun x hx ↦ by
      change P t (T t s x) = 0
      have hPsx : P s x = 0 := LinearMap.mem_ker.mp hx
      have hc := DFunLike.congr_fun (hP_comm_all t s) x
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [← hc, hPsx, map_zero]
    have hg : ∀ y ∈ LinearMap.ker (P t : H →ₗ[ℝ] H),
        T s t y ∈ LinearMap.ker (P s : H →ₗ[ℝ] H) := fun y hy ↦ by
      change P s (T s t y) = 0
      have hPty : P t y = 0 := LinearMap.mem_ker.mp hy
      have hc := DFunLike.congr_fun (hP_comm_all s t) y
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [← hc, hPty, map_zero]
    refine ⟨ContinuousLinearEquiv.equivOfInverse
      ((T t s).restrict hf) ((T s t).restrict hg)
      (fun x ↦ Subtype.ext (hT.comp_symm_apply hA_cont s t x.1))
      (fun y ↦ Subtype.ext (hT.comp_symm_apply hA_cont t s y.1)), fun _ ↦ rfl⟩
  set K_dich : ℝ := max 1 (Real.sqrt (C₁ / c₀) * K_P)
  have hKdich_ge1 : 1 ≤ K_dich := le_max_left _ _
  have hKdich_ge : Real.sqrt (C₁ / c₀) * K_P ≤ K_dich := le_max_right _ _
  have hfwd_est : ∀ t s : ℝ, s ≤ t →
      ‖(T t s).comp (P s)‖ ≤ K_dich * (Real.exp t / Real.exp s) ^ (-ν) * Real.exp s ^ (0 : ℝ) := by
    intro t s hst
    have hrhs_eq : K_dich * (Real.exp t / Real.exp s) ^ (-ν) * Real.exp s ^ (0 : ℝ) =
        K_dich * Real.exp (-ν * (t - s)) := by
      rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (t - s) (-ν)]
    rw [hrhs_eq]
    have hseq_lim : Tendsto (fun n : ℕ ↦ ‖(T t s).comp (P_fin s (n : ℝ))‖) atTop
        (𝓝 ‖(T t s).comp (P s)‖) :=
      (((ContinuousLinearMap.compL ℝ H H H (T t s)).continuous.tendsto _).comp (hP_lim s)).norm
    refine le_of_tendsto hseq_lim ?_
    set N₁ : ℕ := max (Nat.ceil (|s| + 1)) (Nat.ceil (t + 1))
    filter_upwards [eventually_ge_atTop N₁] with n hn
    have hs_n : |s| + 1 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
    have ht_n : t + 1 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hdec := hVpos_decay_sq hst ht_n (P_fin s (n : ℝ) v) (hPfin_mem_pos hs_n v)
    rw [← le_div_iff₀' hc₀_pos] at hdec
    have hPv_norm : ‖P_fin s (n : ℝ) v‖ ≤ K_P * ‖v‖ :=
      ((P_fin s (n : ℝ)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hPfin_spec hs_n).2.2.2.1 (norm_nonneg v))
    have hsq : ‖T t s (P_fin s (n : ℝ) v)‖ ^ 2 ≤
        (Real.sqrt (C₁ / c₀) * K_P * Real.exp (-ν * (t - s)) * ‖v‖) ^ 2 := by
      have hexp2 : Real.exp (-ν * (t - s)) ^ 2 = Real.exp (-(δ / C₁) * (t - s)) := by
        rw [← Real.exp_nat_mul]; congr 1; simp only [ν]; push_cast; field_simp
      have hsq_pv : ‖P_fin s (n : ℝ) v‖ ^ 2 ≤ (K_P * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hPv_norm 2
      calc ‖T t s (P_fin s (n : ℝ) v)‖ ^ 2
          ≤ (C₁ * Real.exp (-(δ / C₁) * (t - s)) * ‖P_fin s (n : ℝ) v‖ ^ 2) / c₀ := hdec
        _ ≤ (C₁ * Real.exp (-(δ / C₁) * (t - s)) * (K_P * ‖v‖) ^ 2) / c₀ :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq_pv (mul_nonneg hC₁_pos.le (Real.exp_nonneg _)))
                hc₀_pos.le
        _ = (C₁ / c₀) * K_P ^ 2 * Real.exp (-ν * (t - s)) ^ 2 * ‖v‖ ^ 2 := by
              rw [hexp2]; ring
        _ = (Real.sqrt (C₁ / c₀) * K_P * Real.exp (-ν * (t - s)) * ‖v‖) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc ‖((T t s).comp (P_fin s (n : ℝ))) v‖
        = ‖T t s (P_fin s (n : ℝ) v)‖ := rfl
      _ ≤ Real.sqrt (C₁ / c₀) * K_P * Real.exp (-ν * (t - s)) * ‖v‖ := h1
      _ ≤ K_dich * Real.exp (-ν * (t - s)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hKdich_ge (Real.exp_nonneg _)) (norm_nonneg _)
  have hbwd_est : ∀ t s : ℝ, t ≤ s →
      ‖(contEvolBack T P t s).comp (ContinuousLinearMap.id ℝ H - P s)‖ ≤
        K_dich * (Real.exp s / Real.exp t) ^ (-ν) * Real.exp s ^ (0 : ℝ) := by
    intro t s hts
    have hcb_eq : contEvolBack T P t s = (T t s).comp (ContinuousLinearMap.id ℝ H - P s) := by
      ext v; symm
      refine eq_contEvolBack_of_mem_ker (hP_idem s) (hP_ker s t) ?_
        (hT.comp_symm_apply hA_cont s t _)
      change P t (T t s ((ContinuousLinearMap.id ℝ H - P s) v)) = 0
      have hc := DFunLike.congr_fun (hP_comm_all t s) ((ContinuousLinearMap.id ℝ H - P s) v)
      have hPP : P s (P s v) = P s v := by
        simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hP_idem s).eq v
      have hker0 : P s ((ContinuousLinearMap.id ℝ H - P s) v) = 0 := by simp [hPP]
      simpa only [ContinuousLinearMap.comp_apply, hker0, map_zero] using hc.symm
    have hQQ : ((T t s).comp (ContinuousLinearMap.id ℝ H - P s)).comp
        (ContinuousLinearMap.id ℝ H - P s) =
        (T t s).comp (ContinuousLinearMap.id ℝ H - P s) := by
      ext v
      have hPP : P s (P s v) = P s v := by
        simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hP_idem s).eq v
      simp [hPP]
    rw [hcb_eq, hQQ, Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
      mul_comm (s - t) (-ν)]
    have hQ_lim : Tendsto (fun n : ℕ ↦ ContinuousLinearMap.id ℝ H - P_fin s (n : ℝ)) atTop
        (𝓝 (ContinuousLinearMap.id ℝ H - P s)) := tendsto_const_nhds.sub (hP_lim s)
    have hseq_lim : Tendsto
        (fun n : ℕ ↦ ‖(T t s).comp (ContinuousLinearMap.id ℝ H - P_fin s (n : ℝ))‖) atTop
        (𝓝 ‖(T t s).comp (ContinuousLinearMap.id ℝ H - P s)‖) :=
      (((ContinuousLinearMap.compL ℝ H H H (T t s)).continuous.tendsto _).comp hQ_lim).norm
    refine le_of_tendsto hseq_lim ?_
    set N₂ : ℕ := max (Nat.ceil (|s| + 1)) (Nat.ceil (-t + 1))
    filter_upwards [eventually_ge_atTop N₂] with n hn
    have hs_n : |s| + 1 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
    have ht_n : -(n : ℝ) + 1 ≤ t := by
      have h1 : -t + 1 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    set Qn : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - P_fin s (n : ℝ)
    have hdec := hVneg_decay_sq ht_n hts (Qn v) (hPfin_mem_neg hs_n v)
    rw [← le_div_iff₀' hc₀_pos] at hdec
    have hQv_norm : ‖Qn v‖ ≤ K_P * ‖v‖ :=
      (Qn.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hPfin_spec hs_n).2.2.2.2 (norm_nonneg v))
    have hsq : ‖T t s (Qn v)‖ ^ 2 ≤
        (Real.sqrt (C₁ / c₀) * K_P * Real.exp (-ν * (s - t)) * ‖v‖) ^ 2 := by
      have hexp2 : Real.exp (-ν * (s - t)) ^ 2 = Real.exp (-(δ / C₁) * (s - t)) := by
        rw [← Real.exp_nat_mul]; congr 1; simp only [ν]; push_cast; field_simp
      have hsq_qv : ‖Qn v‖ ^ 2 ≤ (K_P * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hQv_norm 2
      calc ‖T t s (Qn v)‖ ^ 2
          ≤ (C₁ * Real.exp (-(δ / C₁) * (s - t)) * ‖Qn v‖ ^ 2) / c₀ := hdec
        _ ≤ (C₁ * Real.exp (-(δ / C₁) * (s - t)) * (K_P * ‖v‖) ^ 2) / c₀ :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq_qv (mul_nonneg hC₁_pos.le (Real.exp_nonneg _)))
                hc₀_pos.le
        _ = (C₁ / c₀) * K_P ^ 2 * Real.exp (-ν * (s - t)) ^ 2 * ‖v‖ ^ 2 := by
              rw [hexp2]; ring
        _ = (Real.sqrt (C₁ / c₀) * K_P * Real.exp (-ν * (s - t)) * ‖v‖) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc ‖((T t s).comp Qn) v‖ = ‖T t s (Qn v)‖ := rfl
      _ ≤ Real.sqrt (C₁ / c₀) * K_P * Real.exp (-ν * (s - t)) * ‖v‖ := h1
      _ ≤ K_dich * Real.exp (-ν * (s - t)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hKdich_ge (Real.exp_nonneg _)) (norm_nonneg _)
  exact ⟨ν, K_dich, P, hν_pos, le_rfl, hKdich_ge1,
    fun t _ ↦ hP_idem t,
    fun t _ s _ _ ↦ hP_comm_all t s,
    fun t _ s _ _ ↦ hP_ker t s,
    fun t _ s _ hst ↦ hfwd_est t s hst,
    fun t _ s _ hts ↦ hbwd_est t s hts⟩

end LyapunovToDichotomy

/-! ### 2. Main equivalence theorem -/

section MainEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Daletskii--Krein Quadratic Lyapunov Operator Theorem**
(`\label{thm:nonaut-exp-lyapunov}`): for a continuous bounded operator family
`A : ℝ → H →L[ℝ] H` on a real Hilbert space `H` with linear ODE propagator `T`, `T` admits a
uniform exponential dichotomy on `ℝ` if and only if `A` admits a bounded differentiable
self-adjoint uniformly invertible quadratic Lyapunov operator family `W`. -/
theorem hasUniformContMuDichotomyOn_univ_exp_iff_hasQuadraticLyapunovOp
    {A : ℝ → H →L[ℝ] H} (hA_cont : Continuous A) (hA_bdd : ∃ M : ℝ, ∀ t : ℝ, ‖A t‖ ≤ M)
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T) :
    HasUniformContMuDichotomyOn univ T Real.exp ↔ HasQuadraticLyapunovOp A :=
  ⟨hasQuadraticLyapunovOp_of_hasUniformContMuDichotomyOn hA_cont hA_bdd hT,
   hasUniformContMuDichotomyOn_of_hasQuadraticLyapunovOp hA_cont hA_bdd hT⟩

end MainEquivalence

/-! ### 3. Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

section NonVacuityWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Positive `[Nontrivial]` existential witness on `H = ℝ` satisfying all hypotheses and both sides
of `hasUniformContMuDichotomyOn_univ_exp_iff_hasQuadraticLyapunovOp`. -/
theorem exists_nontrivial_hasQuadraticLyapunovOp :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (_ : Nontrivial E) (A : ℝ → E →L[ℝ] E) (T : ℝ → ℝ → E →L[ℝ] E),
      Continuous A ∧ (∃ M : ℝ, ∀ t : ℝ, ‖A t‖ ≤ M) ∧ IsLinearODEEvol A T ∧
      HasQuadraticLyapunovOp A ∧ HasUniformContMuDichotomyOn univ T Real.exp :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ -ContinuousLinearMap.id ℝ ℝ, expContractionEvol,
    continuous_const, ⟨1, fun _ ↦ by simpa only [norm_neg] using ContinuousLinearMap.norm_id_le⟩,
    isLinearODEEvol_expContractionEvol, hasQuadraticLyapunovOp_neg_id,
    ⟨1, 1, fun _ ↦ ContinuousLinearMap.id ℝ ℝ, hasContMuDichotomyOnWith_expContractionEvol⟩⟩

/-- Negative `[Nontrivial]` witness: on any nontrivial real Hilbert space `H`, the zero generator
`A(t) = 0` (whose propagator is `T(t, s) = Id`) is continuous and bounded (`‖A(t)‖ ≤ 0`) yet fails
to admit a quadratic Lyapunov operator. -/
theorem not_hasQuadraticLyapunovOp_zero [Nontrivial H] :
    ¬ HasQuadraticLyapunovOp (0 : ℝ → H →L[ℝ] H) := by
  have hT0 : IsLinearODEEvol (0 : ℝ → H →L[ℝ] H) (fun _ _ ↦ ContinuousLinearMap.id ℝ H) :=
    ⟨fun _ ↦ rfl, fun t _ ↦ by simpa using hasDerivAt_const t (ContinuousLinearMap.id ℝ H)⟩
  have hiff := hasUniformContMuDichotomyOn_univ_exp_iff_hasQuadraticLyapunovOp
    (A := (0 : ℝ → H →L[ℝ] H)) continuous_const ⟨0, fun _ ↦ by simp⟩ hT0
  rw [← hiff]
  rintro ⟨ν, N, P, hdich⟩
  rcases hdich with ⟨hν, hε, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  exact not_hasContMuDichotomyOn_id_of_lt (X := H) hν ⟨N, P, hν, hε, hN,
    fun t _ ↦ hidem t (mem_univ _),
    fun t _ s _ hst ↦ hcomm t (mem_univ _) s (mem_univ _) hst,
    fun t _ s _ hst ↦ hker t (mem_univ _) s (mem_univ _) hst,
    fun t _ s _ hst ↦ hfwd t (mem_univ _) s (mem_univ _) hst,
    fun t _ s _ hts ↦ hbwd t (mem_univ _) s (mem_univ _) hts⟩

end NonVacuityWitnesses

end Dynamics
