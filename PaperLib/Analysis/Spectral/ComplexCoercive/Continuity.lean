/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.ComplexGarding

/-!
# Continuity Upgrades for Algebraic Sesquilinear Forms and Adjoint Coercivity

Phase-rotated real-part and Hermitian diagonal Cauchy--Schwarz continuity upgrades for algebraic
sesquilinear forms `E →ₗ⋆[𝕜] F →ₗ[𝕜] 𝕜`, together with coercivity preservation under the Hermitian
adjoint `ContinuousLinearMap.sesqAdjoint` and algebraic bundling constructors.

## Main declarations

* `LinearMap.norm_apply_le_of_re_le`, `LinearMap.mkContinuousOfReBound`,
  `LinearMap.mkContinuousOfReBound_norm_le`: continuity upgrade for algebraic sesquilinear forms
  satisfying `RCLike.re (B u v) ≤ c₀ * ‖u‖ * ‖v‖`.
* `LinearMap.norm_apply_sq_le_re_mul_re_of_hermitian`, `LinearMap.norm_apply_le_of_hermitian_diag`,
  `LinearMap.mkContinuousOfHermitianDiagBound`,
  `LinearMap.mkContinuousOfHermitianDiagBound_norm_le`: Cauchy--Schwarz inequality and diagonal
  continuity upgrade for positive semidefinite Hermitian sesquilinear forms.
* `ContinuousLinearMap.IsSesqCoercive.re_apply_self_pos`,
  `ContinuousLinearMap.IsSesqCoercive.sesqAdjoint`,
  `ContinuousLinearMap.IsSesqCoercive.isSesqCoercive_mkContinuousOfReBound`,
  `ContinuousLinearMap.IsSesqCoercive.isSesqCoercive_mkContinuousOfHermitianDiagBound`: strict
  positivity on nonzero vectors, adjoint coercivity, and algebraic coercivity bundling.
-/

@[expose] public section

noncomputable section

namespace LinearMap

section SesqContinuity

variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An algebraic sesquilinear form `B : E →ₗ⋆[𝕜] F →ₗ[𝕜] 𝕜` satisfying the one-sided real-part
bound `RCLike.re (B u v) ≤ c₀ * ‖u‖ * ‖v‖` satisfies `‖B u v‖ ≤ c₀ * ‖u‖ * ‖v‖`, obtained by
rotating `v` by the unimodular phase of `B u v`. -/
theorem norm_apply_le_of_re_le (B : E →ₗ⋆[𝕜] F →ₗ[𝕜] 𝕜) {c₀ : ℝ}
    (hB : ∀ u v, RCLike.re (B u v) ≤ c₀ * ‖u‖ * ‖v‖) (u : E) (v : F) :
    ‖B u v‖ ≤ c₀ * ‖u‖ * ‖v‖ := by
  by_cases hz : B u v = 0
  · rw [hz, norm_zero]
    rcases eq_or_ne (‖u‖ * ‖v‖) 0 with huv | huv
    · rw [mul_assoc, huv, mul_zero]
    · simpa [hz] using hB u v
  · let c : 𝕜 := (‖B u v‖ : 𝕜) * (B u v)⁻¹
    have hzn : ‖B u v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hc_norm : ‖c‖ = 1 := by
      dsimp only [c]
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hz), norm_inv,
        mul_inv_cancel₀ hzn]
    have hc_mul : c * B u v = (‖B u v‖ : 𝕜) := by
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
    have hrot := hB u (c • v)
    rw [map_smul, smul_eq_mul, hc_mul, RCLike.ofReal_re, norm_smul, hc_norm, one_mul] at hrot
    exact hrot

/-- Bundle an algebraic sesquilinear form `B : E →ₗ⋆[𝕜] F →ₗ[𝕜] 𝕜` satisfying
`RCLike.re (B u v) ≤ c₀ * ‖u‖ * ‖v‖` into a continuous sesquilinear form `E →L⋆[𝕜] F →L[𝕜] 𝕜`. -/
def mkContinuousOfReBound (B : E →ₗ⋆[𝕜] F →ₗ[𝕜] 𝕜) (c₀ : ℝ)
    (hB : ∀ u v, RCLike.re (B u v) ≤ c₀ * ‖u‖ * ‖v‖) : E →L⋆[𝕜] F →L[𝕜] 𝕜 :=
  B.mkContinuous₂ c₀ (norm_apply_le_of_re_le B hB)

/-- Definitional unfolding of `LinearMap.mkContinuousOfReBound`. -/
theorem mkContinuousOfReBound_def (B : E →ₗ⋆[𝕜] F →ₗ[𝕜] 𝕜) (c₀ : ℝ)
    (hB : ∀ u v, RCLike.re (B u v) ≤ c₀ * ‖u‖ * ‖v‖) :
    B.mkContinuousOfReBound c₀ hB = B.mkContinuous₂ c₀ (norm_apply_le_of_re_le B hB) := rfl

@[simp, grind =]
theorem mkContinuousOfReBound_apply (B : E →ₗ⋆[𝕜] F →ₗ[𝕜] 𝕜) (c₀ : ℝ)
    (hB : ∀ u v, RCLike.re (B u v) ≤ c₀ * ‖u‖ * ‖v‖) (u : E) (v : F) :
    B.mkContinuousOfReBound c₀ hB u v = B u v := rfl

/-- Operator norm bound for a continuous sesquilinear form built from a nonnegative one-sided
real-part bound. -/
theorem mkContinuousOfReBound_norm_le (B : E →ₗ⋆[𝕜] F →ₗ[𝕜] 𝕜) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hB : ∀ u v, RCLike.re (B u v) ≤ c₀ * ‖u‖ * ‖v‖) :
    ‖B.mkContinuousOfReBound c₀ hB‖ ≤ c₀ :=
  B.mkContinuous₂_norm_le hc₀ (norm_apply_le_of_re_le B hB)

/-- **Cauchy--Schwarz inequality for positive semidefinite Hermitian sesquilinear forms**: if
`B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜` satisfies `B u v = starRingEnd 𝕜 (B v u)` and `0 ≤ RCLike.re (B u u)`,
then `‖B u v‖ ^ 2 ≤ RCLike.re (B u u) * RCLike.re (B v v)`. -/
theorem norm_apply_sq_le_re_mul_re_of_hermitian (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜)
    (hsymm : ∀ u v : E, B u v = starRingEnd 𝕜 (B v u)) (hnn : ∀ u : E, 0 ≤ RCLike.re (B u u))
    (u v : E) : ‖B u v‖ ^ 2 ≤ RCLike.re (B u u) * RCLike.re (B v v) := by
  by_cases hz : B u v = 0
  · rw [hz, norm_zero, sq, mul_zero]; exact mul_nonneg (hnn u) (hnn v)
  · let c : 𝕜 := (‖B u v‖ : 𝕜) * (B u v)⁻¹
    let w : E := c • v
    have hzn : ‖B u v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hc_mul : c * B u v = (‖B u v‖ : 𝕜) := by
      dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
    have hBuw : B u w = (‖B u v‖ : 𝕜) := by
      dsimp only [w]; rw [map_smul, smul_eq_mul, hc_mul]
    have hBwu : B w u = (‖B u v‖ : 𝕜) := by rw [hsymm w u, hBuw, RCLike.conj_ofReal]
    have hc_norm_sq : ‖c‖ ^ 2 = 1 := by
      dsimp only [c]
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hz), norm_inv,
        mul_inv_cancel₀ hzn, one_pow]
    have hBww_eq : B w w = B v v := by
      have hconj : starRingEnd 𝕜 c * c = 1 := by
        rw [RCLike.conj_mul, ← RCLike.ofReal_pow, hc_norm_sq, RCLike.ofReal_one]
      calc B w w = c * B (c • v) v := by dsimp only [w]; rw [map_smul, smul_eq_mul]
        _ = c * (starRingEnd 𝕜 c * B v v) := by
          rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
        _ = (starRingEnd 𝕜 c * c) * B v v := by ring
        _ = B v v := by rw [hconj, one_mul]
    have hquad : ∀ t : ℝ,
        0 ≤ RCLike.re (B v v) * t ^ 2 - 2 * ‖B u v‖ * t + RCLike.re (B u u) := fun t ↦ by
      have ht := hnn (u - (t : 𝕜) • w)
      have hexp : B (u - (t : 𝕜) • w) (u - (t : 𝕜) • w) =
          B u u - (t : 𝕜) * B u w - (t : 𝕜) * B w u + ((t : 𝕜) * (t : 𝕜)) * B w w := by
        simp only [map_sub, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply,
          smul_eq_mul, RingHom.id_apply, RCLike.conj_ofReal]
        ring
      rw [hexp, hBuw, hBwu, hBww_eq, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul] at ht
      simp only [map_add, map_sub, RCLike.ofReal_re, RCLike.re_ofReal_mul] at ht
      linarith
    rcases eq_or_lt_of_le (hnn v) with hv0 | hvpos
    · have hlin : ∀ t : ℝ, 2 * ‖B u v‖ * t ≤ RCLike.re (B u u) := fun t ↦ by
        have ht := hquad t; rw [← hv0, zero_mul, zero_sub] at ht; linarith
      exfalso
      have hlt := hlin ((RCLike.re (B u u) + 1) / (2 * ‖B u v‖))
      rw [mul_div_cancel₀ _ (mul_pos two_pos (norm_pos_iff.mpr hz)).ne'] at hlt
      linarith
    · have hmin := hquad (‖B u v‖ / RCLike.re (B v v))
      have hsimp : RCLike.re (B v v) * (‖B u v‖ / RCLike.re (B v v)) ^ 2 -
          2 * ‖B u v‖ * (‖B u v‖ / RCLike.re (B v v)) + RCLike.re (B u u) =
          RCLike.re (B u u) - ‖B u v‖ ^ 2 / RCLike.re (B v v) := by
        field_simp [hvpos.ne']; ring
      rw [hsimp, sub_nonneg, div_le_iff₀ hvpos] at hmin
      exact hmin

/-- A positive semidefinite Hermitian algebraic sesquilinear form bounded on the diagonal by
`RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2` satisfies `‖B u v‖ ≤ c₀ * ‖u‖ * ‖v‖`. -/
theorem norm_apply_le_of_hermitian_diag (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜)
    (hsymm : ∀ u v : E, B u v = starRingEnd 𝕜 (B v u)) (hnn : ∀ u : E, 0 ≤ RCLike.re (B u u))
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hdiag : ∀ u : E, RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2)
    (u v : E) : ‖B u v‖ ≤ c₀ * ‖u‖ * ‖v‖ := by
  have hcs := norm_apply_sq_le_re_mul_re_of_hermitian B hsymm hnn u v
  have hmul : RCLike.re (B u u) * RCLike.re (B v v) ≤ (c₀ * ‖u‖ * ‖v‖) ^ 2 := by
    rw [show (c₀ * ‖u‖ * ‖v‖) ^ 2 = (c₀ * ‖u‖ ^ 2) * (c₀ * ‖v‖ ^ 2) by ring]
    exact mul_le_mul (hdiag u) (hdiag v) (hnn v) (mul_nonneg hc₀ (sq_nonneg ‖u‖))
  exact le_of_sq_le_sq (hcs.trans hmul) (by positivity)

/-- Bundle a positive semidefinite Hermitian algebraic sesquilinear form `B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜`
satisfying `RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2` (`0 ≤ c₀`) into `E →L⋆[𝕜] E →L[𝕜] 𝕜`. -/
def mkContinuousOfHermitianDiagBound (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜)
    (hsymm : ∀ u v : E, B u v = starRingEnd 𝕜 (B v u)) (hnn : ∀ u : E, 0 ≤ RCLike.re (B u u))
    (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (hdiag : ∀ u : E, RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2) :
    E →L⋆[𝕜] E →L[𝕜] 𝕜 :=
  B.mkContinuous₂ c₀ (norm_apply_le_of_hermitian_diag B hsymm hnn hc₀ hdiag)

/-- Definitional unfolding of `LinearMap.mkContinuousOfHermitianDiagBound`. -/
theorem mkContinuousOfHermitianDiagBound_def (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜)
    (hsymm : ∀ u v : E, B u v = starRingEnd 𝕜 (B v u)) (hnn : ∀ u : E, 0 ≤ RCLike.re (B u u))
    (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (hdiag : ∀ u : E, RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2) :
    B.mkContinuousOfHermitianDiagBound hsymm hnn c₀ hc₀ hdiag =
      B.mkContinuous₂ c₀ (norm_apply_le_of_hermitian_diag B hsymm hnn hc₀ hdiag) := rfl

@[simp, grind =]
theorem mkContinuousOfHermitianDiagBound_apply (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜)
    (hsymm : ∀ u v : E, B u v = starRingEnd 𝕜 (B v u)) (hnn : ∀ u : E, 0 ≤ RCLike.re (B u u))
    (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (hdiag : ∀ u : E, RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2) (u v : E) :
    B.mkContinuousOfHermitianDiagBound hsymm hnn c₀ hc₀ hdiag u v = B u v := rfl

/-- Operator norm bound for a continuous sesquilinear form built from a Hermitian diagonal
bound. -/
theorem mkContinuousOfHermitianDiagBound_norm_le (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜)
    (hsymm : ∀ u v : E, B u v = starRingEnd 𝕜 (B v u)) (hnn : ∀ u : E, 0 ≤ RCLike.re (B u u))
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hdiag : ∀ u : E, RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2) :
    ‖B.mkContinuousOfHermitianDiagBound hsymm hnn c₀ hc₀ hdiag‖ ≤ c₀ :=
  B.mkContinuous₂_norm_le hc₀ (norm_apply_le_of_hermitian_diag B hsymm hnn hc₀ hdiag)

end SesqContinuity

end LinearMap

namespace ContinuousLinearMap.IsSesqCoercive

section Helpers

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}

/-- On a normed space, a nonzero vector has strictly positive diagonal real part under a coercive
sesquilinear form. -/
theorem re_apply_self_pos (hB : B.IsSesqCoercive) {u : V} (hu : u ≠ 0) :
    0 < RCLike.re (B u u) := by
  obtain ⟨c, hc, hle⟩ := hB
  exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le (hle u)

end Helpers

section AdjointAndAlgebraic

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}

/-- The Hermitian adjoint of a coercive sesquilinear form is coercive with the same constant. -/
theorem sesqAdjoint (hB : B.IsSesqCoercive) : B.sesqAdjoint.IsSesqCoercive := by
  obtain ⟨c, hc, hle⟩ := hB
  refine ⟨c, hc, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.sesqAdjoint_apply, RCLike.conj_re]
  exact hle v

/-- An algebraic sesquilinear form satisfying a one-sided real-part bound and quadratic coercivity
`γ₀ * ‖u‖ ^ 2 ≤ RCLike.re (B u u)` (`0 < γ₀`) bundles to a coercive continuous sesquilinear
form. -/
theorem isSesqCoercive_mkContinuousOfReBound (B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜) {c₀ γ₀ : ℝ}
    (hbound : ∀ u v : V, RCLike.re (B u v) ≤ c₀ * ‖u‖ * ‖v‖) (hγ₀ : 0 < γ₀)
    (hcoerc : ∀ u : V, γ₀ * ‖u‖ ^ 2 ≤ RCLike.re (B u u)) :
    (B.mkContinuousOfReBound c₀ hbound).IsSesqCoercive :=
  ⟨γ₀, hγ₀, fun u ↦ hcoerc u⟩

/-- A Hermitian algebraic sesquilinear form satisfying two-sided diagonal quadratic equivalence
`γ₀ * ‖u‖ ^ 2 ≤ RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2` (`0 < γ₀`, `0 ≤ c₀`) bundles to a coercive
continuous sesquilinear form. -/
theorem isSesqCoercive_mkContinuousOfHermitianDiagBound (B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) {c₀ γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hc₀ : 0 ≤ c₀)
    (hcoerc : ∀ u : V, γ₀ * ‖u‖ ^ 2 ≤ RCLike.re (B u u))
    (hdiag : ∀ u : V, RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2) :
    (B.mkContinuousOfHermitianDiagBound hsymm
      (fun u ↦ (mul_nonneg hγ₀.le (sq_nonneg ‖u‖)).trans (hcoerc u))
      c₀ hc₀ hdiag).IsSesqCoercive :=
  ⟨γ₀, hγ₀, fun u ↦ hcoerc u⟩

end AdjointAndAlgebraic

end ContinuousLinearMap.IsSesqCoercive
