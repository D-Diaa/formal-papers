module

public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Quadratic-Form Singular-Value Domination

Establishes the self-adjoint squaring inequality and quadratic-form singular-value domination for
bounded linear operators between Hilbert spaces over `𝕜` (`[RCLike 𝕜]`):

* **Self-adjoint squaring bound:** for a self-adjoint operator `R : E →L[𝕜] E`,
  `(R.singularValue m : ℝ) ^ 2 ≤ ((R ∘L R).singularValue m : ℝ)` for every `m : ℕ`.
* **Adjoint-square domination:** for any bounded operator `T : E →L[𝕜] F`,
  `(T.singularValue m : ℝ) ^ 2 ≤ ((T† ∘L T).singularValue m : ℝ)` for every `m : ℕ`.
* **Quadratic-form domination:** if `P : E →L[𝕜] E` is positive and `S : E →L[𝕜] F` satisfies
  `‖S x‖ ^ 2 ≤ RCLike.re ⟪P x, x⟫_𝕜` for all `x : E`, then
  `(S.singularValue m : ℝ) ^ 2 ≤ (P.singularValue m : ℝ)` for every `m : ℕ`.

## Main declarations

* `ContinuousLinearMap.singularValue_sq_le_singularValue_comp_self_of_isSelfAdjoint`: squaring
  bound `(R.singularValue m : ℝ) ^ 2 ≤ ((R ∘L R).singularValue m : ℝ)` for self-adjoint `R`.
* `ContinuousLinearMap.singularValue_sq_le_singularValue_adjoint_comp_self`: bound
  `(T.singularValue m : ℝ) ^ 2 ≤ ((T† ∘L T).singularValue m : ℝ)` for arbitrary `T`.
* `ContinuousLinearMap.singularValue_sq_le_of_norm_apply_sq_le_re_inner`: quadratic-form
  domination `(S.singularValue m : ℝ) ^ 2 ≤ (P.singularValue m : ℝ)` for positive `P`.
-/

public section

noncomputable section

open InnerProductSpace
open scoped NNReal InnerProduct InnerProductSpace

namespace ContinuousLinearMap

section QuadraticDomination

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Squaring bound for self-adjoint operators.** If `R : E →L[𝕜] E` is self-adjoint on a Hilbert
space over `𝕜`, then `(R.singularValue m : ℝ) ^ 2 ≤ ((R ∘L R).singularValue m : ℝ)` for every
`m : ℕ`. -/
theorem singularValue_sq_le_singularValue_comp_self_of_isSelfAdjoint
    (R : E →L[𝕜] E) (hR : IsSelfAdjoint R) (m : ℕ) :
    (R.singularValue m : ℝ) ^ 2 ≤ ((R ∘L R).singularValue m : ℝ) := by
  refine le_of_forall_lt_imp_le_of_dense fun u hu ↦ ?_
  rcases le_or_gt u 0 with hu0 | hu0
  · exact hu0.trans (NNReal.coe_nonneg _)
  set r : ℝ := √u
  have hr0 : 0 ≤ r := Real.sqrt_nonneg u
  have hru : r ^ 2 = u := Real.sq_sqrt hu0.le
  have hr : r < (R.singularValue m : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 2 (NNReal.coe_nonneg _) ?_
    simpa [hru] using hu
  obtain ⟨s, hrs, v, hv, hvs⟩ :=
    TauCeti.hasMinMaxLowerBound_iff.mp TauCeti.HasMinMaxLowerBound.of_completeSpace R m hr0 hr
  set V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have hV : (m : Cardinal) < Module.rank 𝕜 V := by
    rw [← Module.finrank_eq_rank, finrank_span_eq_card hv, Fintype.card_fin]
    exact_mod_cast m.lt_succ_self
  rw [← hru]
  refine (R ∘L R).le_singularValue_of_lt_rank_of_unit_norm hV fun x hxV hx1 ↦ ?_
  have hrx : r ≤ ‖R x‖ := by
    calc
      r = r * ‖x‖ := by rw [hx1, mul_one]
      _ ≤ s * ‖x‖ := mul_le_mul_of_nonneg_right hrs.le (norm_nonneg x)
      _ ≤ ‖R x‖ := hvs x hxV
  calc
    r ^ 2 ≤ ‖R x‖ ^ 2 := pow_le_pow_left₀ hr0 hrx 2
    _ = RCLike.re ⟪R x, R x⟫_𝕜 := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) (R x)
    _ = RCLike.re ⟪x, (R ∘L R) x⟫_𝕜 := by
      rw [← adjoint_inner_right R x (R x), hR.adjoint_eq]
      rfl
    _ ≤ ‖⟪x, (R ∘L R) x⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖x‖ * ‖(R ∘L R) x‖ := norm_inner_le_norm _ _
    _ = ‖(R ∘L R) x‖ := by rw [hx1, one_mul]

/-- **Adjoint-square singular-value bound.** For every bounded linear operator `T : E →L[𝕜] F`
between Hilbert spaces, `(T.singularValue m : ℝ) ^ 2 ≤ ((T† ∘L T).singularValue m : ℝ)` for every
`m : ℕ`. -/
theorem singularValue_sq_le_singularValue_adjoint_comp_self
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) (m : ℕ) :
    (T.singularValue m : ℝ) ^ 2 ≤ ((T† ∘L T).singularValue m : ℝ) := by
  rw [← T.singularValue_modulus m, ← T.modulus_comp_modulus]
  exact singularValue_sq_le_singularValue_comp_self_of_isSelfAdjoint
    T.modulus T.isSelfAdjoint_modulus m

section RealAlgebra

attribute [local instance] realAlgebra realIsScalarTower

/-- **Quadratic-form domination for singular values.** If `P : E →L[𝕜] E` is positive and
`S : E →L[𝕜] F` satisfies `‖S x‖ ^ 2 ≤ RCLike.re ⟪P x, x⟫_𝕜` for all `x`, then
`(S.singularValue m : ℝ) ^ 2 ≤ (P.singularValue m : ℝ)` for every `m : ℕ`. -/
theorem singularValue_sq_le_of_norm_apply_sq_le_re_inner
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (S : E →L[𝕜] F) (P : E →L[𝕜] E) (hP : P.IsPositive)
    (hSP : ∀ x : E, ‖S x‖ ^ 2 ≤ RCLike.re ⟪P x, x⟫_𝕜) (m : ℕ) :
    (S.singularValue m : ℝ) ^ 2 ≤ (P.singularValue m : ℝ) := by
  set R : E →L[𝕜] E := CFC.sqrt P
  have hR_pos : R.IsPositive := nonneg_iff_isPositive.1 (CFC.sqrt_nonneg P)
  have hR_sa : IsSelfAdjoint R := hR_pos.isSelfAdjoint
  have hRR : R ∘L R = P := CFC.sqrt_mul_sqrt_self P (nonneg_iff_isPositive.2 hP)
  have hSR : ∀ x : E, ‖S x‖ ≤ (1 : ℝ≥0) * ‖R x‖ := fun x ↦ by
    have hR_sq : ‖R x‖ ^ 2 = RCLike.re ⟪P x, x⟫_𝕜 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) (R x),
        ← adjoint_inner_right R x (R x), hR_sa.adjoint_eq,
        show R (R x) = P x from congr($(hRR) x), ← inner_conj_symm (P x) x, RCLike.conj_re]
    rw [NNReal.coe_one, one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      ((hSP x).trans_eq hR_sq.symm)
  have hS_le_R : (S.singularValue m : ℝ) ≤ (R.singularValue m : ℝ) := by
    have hle := singularValue_le_mul_of_forall_norm_apply_le hSR m
    rw [one_mul] at hle
    exact_mod_cast hle
  calc
    (S.singularValue m : ℝ) ^ 2 ≤ (R.singularValue m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (NNReal.coe_nonneg _) hS_le_R 2
    _ ≤ ((R ∘L R).singularValue m : ℝ) :=
      singularValue_sq_le_singularValue_comp_self_of_isSelfAdjoint R hR_sa m
    _ = (P.singularValue m : ℝ) := by rw [hRR]

end RealAlgebra

end QuadraticDomination

end ContinuousLinearMap
