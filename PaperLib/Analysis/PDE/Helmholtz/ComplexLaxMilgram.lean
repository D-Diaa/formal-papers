/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Complex Sesquilinear Lax--Milgram Theorem

This module develops the Lax--Milgram representation and invertibility theory for continuous
sesquilinear forms `B : H →L[ℂ] H →L⋆[ℂ] ℂ` (complex-linear in the first argument and
conjugate-linear in the second argument) on complete complex Hilbert spaces `H`.

Following Mathlib's `InnerProductSpace ℂ H` convention, the inner product `⟪x, y⟫_ℂ` is
conjugate-linear in `x` and linear in `y`, so `v ↦ ⟪v, T u⟫_ℂ` is conjugate-linear in `v` and
linear in `u`. Postcomposing `B u : H →L⋆[ℂ] ℂ` with complex conjugation produces a strong dual
functional, and the Fréchet--Riesz equivalence `(InnerProductSpace.toDual ℂ H).symm` yields a
complex-linear operator `sesquilinearOp B : H →L[ℂ] H` satisfying
`⟪v, sesquilinearOp B u⟫_ℂ = B u v`.

Both norm coercivity (`IsSesquilinearCoerciveWith α B`: `α * ‖u‖ ^ 2 ≤ ‖B u u‖`) and
real-part coercivity (`IsReCoerciveWith α B`: `α * ‖u‖ ^ 2 ≤ (B u u).re`) are provided, together
with the full Lax--Milgram theorem under standard Lean axioms (`sesquilinearOpEquiv`,
`solutionCLM`, `solutionEquiv`, `existsUnique_solution`, and operator norm bound `α⁻¹`),
adjoint forms, closed-subspace restrictions, non-negative-real-part perturbations, complex phase
rotations, and positive and negative witnesses.

## Main declarations

* `InnerProductSpace.IsSesquilinearCoerciveWith`, `InnerProductSpace.IsSesquilinearCoercive`,
  `InnerProductSpace.IsReCoerciveWith`: norm and real-part coercivity predicates for continuous
  sesquilinear forms `B : H →L[ℂ] H →L⋆[ℂ] ℂ`.
* `InnerProductSpace.sesquilinearOp`, `InnerProductSpace.inner_sesquilinearOp`,
  `InnerProductSpace.norm_sesquilinearOp_le`: Riesz representation operator for `B`.
* `InnerProductSpace.IsSesquilinearCoerciveWith.sesquilinearOpEquiv`,
  `InnerProductSpace.IsSesquilinearCoerciveWith.solutionCLM`,
  `InnerProductSpace.IsSesquilinearCoerciveWith.solutionEquiv`,
  `InnerProductSpace.IsSesquilinearCoerciveWith.existsUnique_solution`,
  `InnerProductSpace.IsSesquilinearCoerciveWith.opNorm_solutionCLM_le`: complex Lax--Milgram
  invertibility, continuous solution operator, uniqueness, and stability bound.
* `InnerProductSpace.adjointSesquilinear`, `InnerProductSpace.restrictSesquilinear`,
  `InnerProductSpace.IsReCoerciveWith.add_nonneg_re`,
  `InnerProductSpace.IsSesquilinearCoerciveWith.smul`: adjoint forms, closed-subspace
  restrictions, dissipative perturbations, and complex scalar/phase rotations.
* `InnerProductSpace.isReCoerciveWith_innerSLFlip`,
  `InnerProductSpace.solutionCLM_innerSLFlip_complex`,
  `InnerProductSpace.isReCoerciveWith_one_add_I_smul_innerSLFlip`,
  `InnerProductSpace.solutionCLM_one_add_I_smul_innerSLFlip_fin2`,
  `InnerProductSpace.not_isSesquilinearCoercive_zero`,
  `InnerProductSpace.indefiniteFormFin2`,
  `InnerProductSpace.not_isSesquilinearCoercive_indefiniteFormFin2`: positive and negative
  witnesses.
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace NNReal

namespace InnerProductSpace

/-! ### Coercivity predicates for continuous sesquilinear forms -/

section Coercivity

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]

/-- Norm coercivity with explicit constant `α > 0` for a continuous sesquilinear form
`B : H →L[ℂ] H →L⋆[ℂ] ℂ`: `α * ‖u‖ ^ 2 ≤ ‖B u u‖` for all `u : H`. -/
def IsSesquilinearCoerciveWith (α : ℝ) (B : H →L[ℂ] H →L⋆[ℂ] ℂ) : Prop :=
  0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖B u u‖

/-- Definitional expansion of `InnerProductSpace.IsSesquilinearCoerciveWith`. -/
theorem isSesquilinearCoerciveWith_def (α : ℝ) (B : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    IsSesquilinearCoerciveWith α B ↔ 0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖B u u‖ := by
  unfold IsSesquilinearCoerciveWith; rfl

@[simp, grind =]
theorem isSesquilinearCoerciveWith_iff {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ} :
    IsSesquilinearCoerciveWith α B ↔ 0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖B u u‖ :=
  isSesquilinearCoerciveWith_def α B

/-- Positivity of the coercivity constant in `IsSesquilinearCoerciveWith`. -/
theorem IsSesquilinearCoerciveWith.pos {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoerciveWith α B) : 0 < α :=
  (isSesquilinearCoerciveWith_def α B).mp hB |>.1

/-- Lower bound `α * ‖u‖ ^ 2 ≤ ‖B u u‖` from `IsSesquilinearCoerciveWith`. -/
theorem IsSesquilinearCoerciveWith.bound {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoerciveWith α B) (u : H) : α * ‖u‖ ^ 2 ≤ ‖B u u‖ :=
  ((isSesquilinearCoerciveWith_def α B).mp hB).2 u

/-- Lowering the coercivity constant preserves `IsSesquilinearCoerciveWith`. -/
theorem IsSesquilinearCoerciveWith.mono {α β : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoerciveWith α B) (hβ : 0 < β) (hβα : β ≤ α) :
    IsSesquilinearCoerciveWith β B :=
  (isSesquilinearCoerciveWith_def β B).mpr
    ⟨hβ, fun u ↦ (mul_le_mul_of_nonneg_right hβα (sq_nonneg _)).trans (hB.bound u)⟩

/-- Norm coercivity (with some positive constant) for a continuous sesquilinear form
`B : H →L[ℂ] H →L⋆[ℂ] ℂ`. -/
def IsSesquilinearCoercive (B : H →L[ℂ] H →L⋆[ℂ] ℂ) : Prop :=
  ∃ α : ℝ, IsSesquilinearCoerciveWith α B

/-- Definitional expansion of `InnerProductSpace.IsSesquilinearCoercive`. -/
theorem isSesquilinearCoercive_def (B : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    IsSesquilinearCoercive B ↔ ∃ α : ℝ, IsSesquilinearCoerciveWith α B := by
  unfold IsSesquilinearCoercive; rfl

@[simp, grind =]
theorem isSesquilinearCoercive_iff {B : H →L[ℂ] H →L⋆[ℂ] ℂ} :
    IsSesquilinearCoercive B ↔ ∃ α : ℝ, IsSesquilinearCoerciveWith α B :=
  isSesquilinearCoercive_def B

/-- Quantitative norm coercivity implies unquantified `IsSesquilinearCoercive`. -/
theorem IsSesquilinearCoerciveWith.isSesquilinearCoercive {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoerciveWith α B) : IsSesquilinearCoercive B :=
  (isSesquilinearCoercive_def B).mpr ⟨α, hB⟩

/-- Real-part coercivity with explicit constant `α > 0` for a continuous sesquilinear form
`B : H →L[ℂ] H →L⋆[ℂ] ℂ`: `α * ‖u‖ ^ 2 ≤ (B u u).re` for all `u : H`. -/
def IsReCoerciveWith (α : ℝ) (B : H →L[ℂ] H →L⋆[ℂ] ℂ) : Prop :=
  0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ (B u u).re

/-- Definitional expansion of `InnerProductSpace.IsReCoerciveWith`. -/
theorem isReCoerciveWith_def (α : ℝ) (B : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    IsReCoerciveWith α B ↔ 0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ (B u u).re := by
  unfold IsReCoerciveWith; rfl

@[simp, grind =]
theorem isReCoerciveWith_iff {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ} :
    IsReCoerciveWith α B ↔ 0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ (B u u).re :=
  isReCoerciveWith_def α B

/-- Positivity of the coercivity constant in `IsReCoerciveWith`. -/
theorem IsReCoerciveWith.pos {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsReCoerciveWith α B) : 0 < α :=
  (isReCoerciveWith_def α B).mp hB |>.1

/-- Lower bound `α * ‖u‖ ^ 2 ≤ (B u u).re` from `IsReCoerciveWith`. -/
theorem IsReCoerciveWith.bound {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsReCoerciveWith α B) (u : H) : α * ‖u‖ ^ 2 ≤ (B u u).re :=
  ((isReCoerciveWith_def α B).mp hB).2 u

/-- Lowering the coercivity constant preserves `IsReCoerciveWith`. -/
theorem IsReCoerciveWith.mono {α β : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsReCoerciveWith α B) (hβ : 0 < β) (hβα : β ≤ α) :
    IsReCoerciveWith β B :=
  (isReCoerciveWith_def β B).mpr
    ⟨hβ, fun u ↦ (mul_le_mul_of_nonneg_right hβα (sq_nonneg _)).trans (hB.bound u)⟩

/-- Real-part coercivity implies norm coercivity with the same constant `α`. -/
theorem IsReCoerciveWith.isSesquilinearCoerciveWith {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsReCoerciveWith α B) : IsSesquilinearCoerciveWith α B :=
  (isSesquilinearCoerciveWith_def α B).mpr
    ⟨hB.pos, fun u ↦ (hB.bound u).trans (Complex.re_le_norm (B u u))⟩

/-- Real-part coercivity implies unquantified norm coercivity. -/
theorem IsReCoerciveWith.isSesquilinearCoercive {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsReCoerciveWith α B) : IsSesquilinearCoercive B :=
  hB.isSesquilinearCoerciveWith.isSesquilinearCoercive

/-- A priori energy estimate `‖u‖ ≤ α⁻¹ * ‖L‖` for any variational solution `B u = L`. -/
theorem IsSesquilinearCoerciveWith.norm_le_of_forall_eq {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoerciveWith α B) {L : H →L⋆[ℂ] ℂ} {u : H}
    (hu : ∀ v : H, B u v = L v) :
    ‖u‖ ≤ α⁻¹ * ‖L‖ := by
  have hα := hB.pos
  by_cases hnorm : 0 < ‖u‖
  · have hmul : α * ‖u‖ ≤ ‖L‖ := by
      refine (mul_le_mul_iff_left₀ hnorm).mp ?_
      calc
        α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
        _ ≤ ‖B u u‖ := hB.bound u
        _ = ‖L u‖ := by rw [hu u]
        _ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
    calc
      ‖u‖ = α⁻¹ * (α * ‖u‖) := by field_simp [hα.ne']
      _ ≤ α⁻¹ * ‖L‖ := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hα).le
  · have hzero : ‖u‖ = 0 := le_antisymm (not_lt.mp hnorm) (norm_nonneg u)
    rw [hzero]
    positivity

end Coercivity

/-! ### Riesz representation operator for `H →L[ℂ] H →L⋆[ℂ] ℂ` -/

section RieszOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Riesz representation operator associated to a continuous sesquilinear form
`B : H →L[ℂ] H →L⋆[ℂ] ℂ` on a complete complex Hilbert space `H`. It is the unique
continuous `ℂ`-linear operator `sesquilinearOp B : H →L[ℂ] H` satisfying
`⟪v, sesquilinearOp B u⟫_ℂ = B u v` for all `u, v : H`. -/
def sesquilinearOp (B : H →L[ℂ] H →L⋆[ℂ] ℂ) : H →L[ℂ] H :=
  ((toDual ℂ H).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compSL H ℂ ℂ (starRingEnd ℂ) (starRingEnd ℂ)
      ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ)).comp B)

/-- Definitional expansion of `InnerProductSpace.sesquilinearOp`. -/
theorem sesquilinearOp_def (B : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    sesquilinearOp B =
      ((toDual ℂ H).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compSL H ℂ ℂ (starRingEnd ℂ) (starRingEnd ℂ)
          ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ)).comp B) := by
  unfold sesquilinearOp; rfl

/-- Pointwise evaluation of `InnerProductSpace.sesquilinearOp` via `InnerProductSpace.toDual`. -/
theorem sesquilinearOp_apply (B : H →L[ℂ] H →L⋆[ℂ] ℂ) (u : H) :
    sesquilinearOp B u =
      (toDual ℂ H).symm (((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ).comp (B u)) := by
  rw [sesquilinearOp_def]; rfl

/-- Defining inner-product identity for `InnerProductSpace.sesquilinearOp`. -/
@[simp]
theorem inner_sesquilinearOp (B : H →L[ℂ] H →L⋆[ℂ] ℂ) (u v : H) :
    ⟪v, sesquilinearOp B u⟫_ℂ = B u v := by
  rw [sesquilinearOp_apply, ← inner_conj_symm, toDual_symm_apply]
  simp

/-- Conjugate inner-product identity for `InnerProductSpace.sesquilinearOp`. -/
theorem inner_sesquilinearOp_left (B : H →L[ℂ] H →L⋆[ℂ] ℂ) (u v : H) :
    ⟪sesquilinearOp B u, v⟫_ℂ = starRingEnd ℂ (B u v) := by
  rw [← inner_conj_symm, inner_sesquilinearOp]

/-- Uniqueness of the Riesz representative for `B u`. -/
theorem unique_sesquilinearOp (B : H →L[ℂ] H →L⋆[ℂ] ℂ) {u w : H}
    (hw : ∀ v : H, ⟪v, w⟫_ℂ = B u v) : w = sesquilinearOp B u := by
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [inner_sesquilinearOp, hw v]

/-- Vectorwise norm identity `‖sesquilinearOp B u‖ = ‖B u‖`. -/
theorem norm_sesquilinearOp_apply (B : H →L[ℂ] H →L⋆[ℂ] ℂ) (u : H) :
    ‖sesquilinearOp B u‖ = ‖B u‖ := by
  rw [sesquilinearOp_apply, LinearIsometryEquiv.norm_map]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simpa using (B u).le_opNorm v
  · refine opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hv := (((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ).comp (B u)).le_opNorm v
    simpa using hv

/-- Operator norm identity `‖sesquilinearOp B‖ = ‖B‖`. -/
theorem norm_sesquilinearOp (B : H →L[ℂ] H →L⋆[ℂ] ℂ) : ‖sesquilinearOp B‖ = ‖B‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg B) fun u ↦ ?_
    rw [norm_sesquilinearOp_apply]
    exact B.le_opNorm u
  · refine opNorm_le_bound _ (norm_nonneg (sesquilinearOp B)) fun u ↦ ?_
    rw [← norm_sesquilinearOp_apply]
    exact (sesquilinearOp B).le_opNorm u

/-- Operator norm bound `‖sesquilinearOp B‖ ≤ ‖B‖`. -/
theorem norm_sesquilinearOp_le (B : H →L[ℂ] H →L⋆[ℂ] ℂ) : ‖sesquilinearOp B‖ ≤ ‖B‖ :=
  (norm_sesquilinearOp B).le

@[simp]
theorem sesquilinearOp_zero : sesquilinearOp (0 : H →L[ℂ] H →L⋆[ℂ] ℂ) = 0 := by
  ext u
  exact (unique_sesquilinearOp 0 fun v ↦ by simp).symm

theorem sesquilinearOp_add (B₁ B₂ : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    sesquilinearOp (B₁ + B₂) = sesquilinearOp B₁ + sesquilinearOp B₂ := by
  ext u
  refine (unique_sesquilinearOp (B₁ + B₂) fun v ↦ ?_).symm
  simp [inner_add_right]

theorem sesquilinearOp_smul (c : ℂ) (B : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    sesquilinearOp (c • B) = c • sesquilinearOp B := by
  ext u
  refine (unique_sesquilinearOp (c • B) fun v ↦ ?_).symm
  simp [inner_smul_right]

end RieszOperator

/-! ### Complex Sesquilinear Lax--Milgram Theorem -/

section LaxMilgram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}

/-- Lower bound `α * ‖u‖ ≤ ‖sesquilinearOp B u‖` for a norm-coercive sesquilinear form. -/
theorem IsSesquilinearCoerciveWith.norm_le_sesquilinearOp
    (hB : IsSesquilinearCoerciveWith α B) (u : H) :
    α * ‖u‖ ≤ ‖sesquilinearOp B u‖ := by
  by_cases hu : 0 < ‖u‖
  · refine (mul_le_mul_iff_left₀ hu).mp ?_
    calc
      α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
      _ ≤ ‖B u u‖ := hB.bound u
      _ = ‖⟪u, sesquilinearOp B u⟫_ℂ‖ := by rw [inner_sesquilinearOp]
      _ ≤ ‖u‖ * ‖sesquilinearOp B u‖ := norm_inner_le_norm u (sesquilinearOp B u)
      _ = ‖sesquilinearOp B u‖ * ‖u‖ := mul_comm _ _
  · have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hu) (norm_nonneg u))
    simp [hu0]

/-- Antilipschitz bound for `sesquilinearOp B` under `IsSesquilinearCoerciveWith α B`. -/
theorem IsSesquilinearCoerciveWith.antilipschitz_sesquilinearOp
    (hB : IsSesquilinearCoerciveWith α B) :
    AntilipschitzWith α⁻¹.toNNReal (sesquilinearOp B) := by
  refine ContinuousLinearMap.antilipschitz_of_bound (sesquilinearOp B) fun u ↦ ?_
  have hinv : 0 < α⁻¹ := inv_pos.mpr hB.pos
  rw [Real.coe_toNNReal _ hinv.le, ← inv_mul_le_iff₀ hinv, inv_inv]
  exact hB.norm_le_sesquilinearOp u

/-- Kernel triviality of `sesquilinearOp B` under norm coercivity. -/
theorem IsSesquilinearCoerciveWith.ker_sesquilinearOp_eq_bot
    (hB : IsSesquilinearCoerciveWith α B) :
    LinearMap.ker (sesquilinearOp B : H →ₗ[ℂ] H) = ⊥ :=
  LinearMap.ker_eq_bot.mpr hB.antilipschitz_sesquilinearOp.injective

/-- Closedness of the range of `sesquilinearOp B` under norm coercivity. -/
theorem IsSesquilinearCoerciveWith.isClosed_range_sesquilinearOp
    (hB : IsSesquilinearCoerciveWith α B) :
    IsClosed ((LinearMap.range (sesquilinearOp B : H →ₗ[ℂ] H)) : Set H) :=
  hB.antilipschitz_sesquilinearOp.isClosed_range (sesquilinearOp B).uniformContinuous

/-- Surjectivity of `sesquilinearOp B` on a complete complex Hilbert space under norm
coercivity. -/
theorem IsSesquilinearCoerciveWith.range_sesquilinearOp_eq_top
    (hB : IsSesquilinearCoerciveWith α B) :
    LinearMap.range (sesquilinearOp B : H →ₗ[ℂ] H) = ⊤ := by
  have := hB.isClosed_range_sesquilinearOp.completeSpace_coe
  rw [← (LinearMap.range (sesquilinearOp B : H →ₗ[ℂ] H)).orthogonal_orthogonal,
    Submodule.eq_top_iff']
  intro v w hw
  have hw0 : w = 0 := by
    have hle : α * ‖w‖ ^ 2 ≤ 0 := by
      have hbw : B w w = 0 := by
        rw [← inner_sesquilinearOp]
        exact (Submodule.mem_orthogonal' _ _).mp hw (sesquilinearOp B w) ⟨w, rfl⟩
      simpa [hbw] using hB.bound w
    have hnn : 0 ≤ α * ‖w‖ ^ 2 := mul_nonneg hB.pos.le (sq_nonneg _)
    have hmul : α * ‖w‖ ^ 2 = 0 := le_antisymm hle hnn
    have hsq : ‖w‖ ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_left hB.pos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  simp [hw0]

/-- Continuous linear automorphism `H ≃L[ℂ] H` induced by `sesquilinearOp B` for a coercive
continuous sesquilinear form `B : H →L[ℂ] H →L⋆[ℂ] ℂ`. -/
def IsSesquilinearCoerciveWith.sesquilinearOpEquiv
    (hB : IsSesquilinearCoerciveWith α B) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofBijective (sesquilinearOp B)
    hB.ker_sesquilinearOp_eq_bot hB.range_sesquilinearOp_eq_top

/-- Definitional expansion of `IsSesquilinearCoerciveWith.sesquilinearOpEquiv`. -/
theorem IsSesquilinearCoerciveWith.sesquilinearOpEquiv_def
    (hB : IsSesquilinearCoerciveWith α B) :
    hB.sesquilinearOpEquiv =
      ContinuousLinearEquiv.ofBijective (sesquilinearOp B)
        hB.ker_sesquilinearOp_eq_bot hB.range_sesquilinearOp_eq_top := by
  unfold IsSesquilinearCoerciveWith.sesquilinearOpEquiv; rfl

/-- Underlying continuous linear map of `IsSesquilinearCoerciveWith.sesquilinearOpEquiv`. -/
theorem IsSesquilinearCoerciveWith.sesquilinearOpEquiv_toContinuousLinearMap
    (hB : IsSesquilinearCoerciveWith α B) :
    (hB.sesquilinearOpEquiv : H →L[ℂ] H) = sesquilinearOp B := by
  rw [hB.sesquilinearOpEquiv_def]; rfl

@[simp]
theorem IsSesquilinearCoerciveWith.sesquilinearOpEquiv_apply
    (hB : IsSesquilinearCoerciveWith α B) (u : H) :
    hB.sesquilinearOpEquiv u = sesquilinearOp B u := by
  rw [hB.sesquilinearOpEquiv_def]; rfl

@[simp]
theorem IsSesquilinearCoerciveWith.sesquilinearOpEquiv_symm_sesquilinearOp
    (hB : IsSesquilinearCoerciveWith α B) (u : H) :
    hB.sesquilinearOpEquiv.symm (sesquilinearOp B u) = u := by
  rw [← hB.sesquilinearOpEquiv_apply]
  exact hB.sesquilinearOpEquiv.symm_apply_apply u

@[simp]
theorem IsSesquilinearCoerciveWith.sesquilinearOp_sesquilinearOpEquiv_symm
    (hB : IsSesquilinearCoerciveWith α B) (w : H) :
    sesquilinearOp B (hB.sesquilinearOpEquiv.symm w) = w := by
  rw [← hB.sesquilinearOpEquiv_apply]
  exact hB.sesquilinearOpEquiv.apply_symm_apply w

/-- Continuous `ℂ`-linear solution operator `(H →L⋆[ℂ] ℂ) →L[ℂ] H` sending each continuous
antilinear functional `L` to the unique `u : H` satisfying `B u v = L v` for all `v : H`. -/
def IsSesquilinearCoerciveWith.solutionCLM
    (hB : IsSesquilinearCoerciveWith α B) : (H →L⋆[ℂ] ℂ) →L[ℂ] H :=
  (hB.sesquilinearOpEquiv.symm : H →L[ℂ] H).comp
    (((toDual ℂ H).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (ContinuousLinearMap.compSL H ℂ ℂ (starRingEnd ℂ) (starRingEnd ℂ)
        ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ)))

/-- Definitional expansion of `IsSesquilinearCoerciveWith.solutionCLM`. -/
theorem IsSesquilinearCoerciveWith.solutionCLM_def
    (hB : IsSesquilinearCoerciveWith α B) :
    hB.solutionCLM =
      (hB.sesquilinearOpEquiv.symm : H →L[ℂ] H).comp
        (((toDual ℂ H).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (ContinuousLinearMap.compSL H ℂ ℂ (starRingEnd ℂ) (starRingEnd ℂ)
            ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ))) := by
  unfold IsSesquilinearCoerciveWith.solutionCLM; rfl

/-- Pointwise evaluation of `IsSesquilinearCoerciveWith.solutionCLM`. -/
theorem IsSesquilinearCoerciveWith.solutionCLM_apply
    (hB : IsSesquilinearCoerciveWith α B) (L : H →L⋆[ℂ] ℂ) :
    hB.solutionCLM L = hB.sesquilinearOpEquiv.symm
      ((toDual ℂ H).symm (((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ).comp L)) := by
  rw [hB.solutionCLM_def]; rfl

/-- Variational identity satisfied by `IsSesquilinearCoerciveWith.solutionCLM`. -/
@[simp]
theorem IsSesquilinearCoerciveWith.apply_solutionCLM
    (hB : IsSesquilinearCoerciveWith α B) (L : H →L⋆[ℂ] ℂ) (v : H) :
    B (hB.solutionCLM L) v = L v := by
  rw [← inner_sesquilinearOp, hB.solutionCLM_apply,
    hB.sesquilinearOp_sesquilinearOpEquiv_symm, ← inner_conj_symm, toDual_symm_apply]
  simp

/-- Uniqueness of the variational solution `B u = L`. -/
theorem IsSesquilinearCoerciveWith.eq_solutionCLM
    (hB : IsSesquilinearCoerciveWith α B) {L : H →L⋆[ℂ] ℂ} {u : H}
    (hu : ∀ v : H, B u v = L v) :
    u = hB.solutionCLM L := by
  rw [hB.solutionCLM_apply, ContinuousLinearEquiv.eq_symm_apply,
    hB.sesquilinearOpEquiv_apply]
  refine (unique_sesquilinearOp B fun v ↦ ?_).symm
  rw [← inner_conj_symm, toDual_symm_apply]
  simp [hu v]

/-- Applying `solutionCLM` to the functional `B u` recovers `u`. -/
@[simp]
theorem IsSesquilinearCoerciveWith.solutionCLM_apply_form
    (hB : IsSesquilinearCoerciveWith α B) (u : H) :
    hB.solutionCLM (B u) = u :=
  (hB.eq_solutionCLM fun _ ↦ rfl).symm

/-- Existence and uniqueness of the variational solution for any continuous antilinear
functional `L : H →L⋆[ℂ] ℂ`. -/
theorem IsSesquilinearCoerciveWith.existsUnique_solution
    (hB : IsSesquilinearCoerciveWith α B) (L : H →L⋆[ℂ] ℂ) :
    ∃! u : H, ∀ v : H, B u v = L v :=
  ⟨hB.solutionCLM L, hB.apply_solutionCLM L, fun _ hu ↦ hB.eq_solutionCLM hu⟩

/-- Existence of a variational solution for any continuous antilinear functional
`L : H →L⋆[ℂ] ℂ`. -/
theorem IsSesquilinearCoerciveWith.exists_solution
    (hB : IsSesquilinearCoerciveWith α B) (L : H →L⋆[ℂ] ℂ) :
    ∃ u : H, ∀ v : H, B u v = L v :=
  (hB.existsUnique_solution L).exists

/-- A priori stability estimate `‖hB.solutionCLM L‖ ≤ α⁻¹ * ‖L‖`. -/
theorem IsSesquilinearCoerciveWith.norm_solutionCLM_le
    (hB : IsSesquilinearCoerciveWith α B) (L : H →L⋆[ℂ] ℂ) :
    ‖hB.solutionCLM L‖ ≤ α⁻¹ * ‖L‖ :=
  hB.norm_le_of_forall_eq (hB.apply_solutionCLM L)

/-- Operator norm bound `‖hB.solutionCLM‖ ≤ α⁻¹` for the Lax--Milgram solution operator. -/
theorem IsSesquilinearCoerciveWith.opNorm_solutionCLM_le
    (hB : IsSesquilinearCoerciveWith α B) :
    ‖hB.solutionCLM‖ ≤ α⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hB.pos).le hB.norm_solutionCLM_le

/-- Complex Lax--Milgram topological linear isomorphism `H ≃L[ℂ] (H →L⋆[ℂ] ℂ)` sending
`u` to the continuous antilinear functional `B u`, with inverse `hB.solutionCLM`. -/
def IsSesquilinearCoerciveWith.solutionEquiv
    (hB : IsSesquilinearCoerciveWith α B) : H ≃L[ℂ] (H →L⋆[ℂ] ℂ) where
  toFun := fun u ↦ B u
  invFun := hB.solutionCLM
  left_inv := hB.solutionCLM_apply_form
  right_inv := fun L ↦ by ext v; exact hB.apply_solutionCLM L v
  map_add' := fun u₁ u₂ ↦ map_add B u₁ u₂
  map_smul' := fun c u ↦ map_smul B c u
  continuous_toFun := B.continuous
  continuous_invFun := hB.solutionCLM.continuous

/-- Definitional expansion of `IsSesquilinearCoerciveWith.solutionEquiv` as a continuous
linear equivalence. -/
theorem IsSesquilinearCoerciveWith.solutionEquiv_def
    (hB : IsSesquilinearCoerciveWith α B) :
    (hB.solutionEquiv : H →L[ℂ] (H →L⋆[ℂ] ℂ)) = B := by
  unfold IsSesquilinearCoerciveWith.solutionEquiv; rfl

@[simp]
theorem IsSesquilinearCoerciveWith.solutionEquiv_apply
    (hB : IsSesquilinearCoerciveWith α B) (u : H) :
    hB.solutionEquiv u = B u := by
  change (hB.solutionEquiv : H →L[ℂ] (H →L⋆[ℂ] ℂ)) u = B u
  rw [hB.solutionEquiv_def]

@[simp]
theorem IsSesquilinearCoerciveWith.solutionEquiv_symm_apply
    (hB : IsSesquilinearCoerciveWith α B) (L : H →L⋆[ℂ] ℂ) :
    hB.solutionEquiv.symm L = hB.solutionCLM L := by
  unfold IsSesquilinearCoerciveWith.solutionEquiv; rfl

/-- Underlying continuous linear map of the inverse of `solutionEquiv`. -/
theorem IsSesquilinearCoerciveWith.solutionEquiv_symm_toContinuousLinearMap
    (hB : IsSesquilinearCoerciveWith α B) :
    (hB.solutionEquiv.symm : (H →L⋆[ℂ] ℂ) →L[ℂ] H) = hB.solutionCLM := by
  ext L
  exact hB.solutionEquiv_symm_apply L

/-- Existence and uniqueness of a variational solution under unquantified coercivity
`IsSesquilinearCoercive B`. -/
theorem IsSesquilinearCoercive.existsUnique_solution
    (hB : IsSesquilinearCoercive B) (L : H →L⋆[ℂ] ℂ) :
    ∃! u : H, ∀ v : H, B u v = L v :=
  let ⟨_, hα⟩ := hB
  hα.existsUnique_solution L

end LaxMilgram

/-! ### Adjoint forms, subspace restrictions, dissipative sums, and complex rotations -/

section Operations

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]

/-- Adjoint continuous sesquilinear form `B^*(u, v) = star (B(v, u))`. -/
def adjointSesquilinear (B : H →L[ℂ] H →L⋆[ℂ] ℂ) : H →L[ℂ] H →L⋆[ℂ] ℂ :=
  (ContinuousLinearMap.compSL H ℂ ℂ (RingHom.id ℂ) (starRingEnd ℂ)
    ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ)).comp B.flip

/-- Definitional expansion of `InnerProductSpace.adjointSesquilinear`. -/
theorem adjointSesquilinear_def (B : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    adjointSesquilinear B =
      (ContinuousLinearMap.compSL H ℂ ℂ (RingHom.id ℂ) (starRingEnd ℂ)
        ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ)).comp B.flip := by
  unfold adjointSesquilinear; rfl

@[simp]
theorem adjointSesquilinear_apply (B : H →L[ℂ] H →L⋆[ℂ] ℂ) (u v : H) :
    adjointSesquilinear B u v = starRingEnd ℂ (B v u) := by
  rw [adjointSesquilinear_def]; rfl

@[simp]
theorem adjointSesquilinear_adjointSesquilinear (B : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    adjointSesquilinear (adjointSesquilinear B) = B := by
  ext u v
  simp

/-- Taking the adjoint preserves the operator norm: `‖adjointSesquilinear B‖ = ‖B‖`. -/
theorem norm_adjointSesquilinear (B : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    ‖adjointSesquilinear B‖ = ‖B‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg B) fun u ↦ opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simpa [mul_assoc, mul_comm ‖v‖ ‖u‖] using B.le_opNorm₂ v u
  · refine opNorm_le_bound _ (norm_nonneg _) fun v ↦ opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have h := (adjointSesquilinear B).le_opNorm₂ u v
    simpa [mul_assoc, mul_comm ‖u‖ ‖v‖] using h

/-- Taking the adjoint preserves norm coercivity. -/
theorem IsSesquilinearCoerciveWith.adjoint {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoerciveWith α B) :
    IsSesquilinearCoerciveWith α (adjointSesquilinear B) :=
  (isSesquilinearCoerciveWith_def α _).mpr ⟨hB.pos, fun u ↦ by simpa using hB.bound u⟩

/-- Taking the adjoint preserves unquantified norm coercivity. -/
theorem IsSesquilinearCoercive.adjoint {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoercive B) :
    IsSesquilinearCoercive (adjointSesquilinear B) :=
  let ⟨α, hα⟩ := hB
  ⟨α, hα.adjoint⟩

/-- Taking the adjoint preserves real-part coercivity. -/
theorem IsReCoerciveWith.adjoint {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsReCoerciveWith α B) :
    IsReCoerciveWith α (adjointSesquilinear B) :=
  (isReCoerciveWith_def α _).mpr ⟨hB.pos, fun u ↦ by simpa using hB.bound u⟩

/-- Restriction of a continuous sesquilinear form `B` to a `ℂ`-submodule `V`. -/
def restrictSesquilinear (V : Submodule ℂ H) (B : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    V →L[ℂ] V →L⋆[ℂ] ℂ :=
  B.bilinearComp V.subtypeL V.subtypeL

/-- Definitional expansion of `InnerProductSpace.restrictSesquilinear`. -/
theorem restrictSesquilinear_def (V : Submodule ℂ H) (B : H →L[ℂ] H →L⋆[ℂ] ℂ) :
    restrictSesquilinear V B = B.bilinearComp V.subtypeL V.subtypeL := by
  unfold restrictSesquilinear; rfl

@[simp]
theorem restrictSesquilinear_apply (V : Submodule ℂ H) (B : H →L[ℂ] H →L⋆[ℂ] ℂ)
    (u v : V) :
    restrictSesquilinear V B u v = B (u : H) (v : H) := by
  rw [restrictSesquilinear_def]; rfl

/-- Restriction to any `ℂ`-submodule preserves `IsSesquilinearCoerciveWith`. -/
theorem IsSesquilinearCoerciveWith.restrict (V : Submodule ℂ H)
    {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ} (hB : IsSesquilinearCoerciveWith α B) :
    IsSesquilinearCoerciveWith α (restrictSesquilinear V B) :=
  (isSesquilinearCoerciveWith_def α _).mpr ⟨hB.pos, fun u ↦ by
    simpa only [restrictSesquilinear_apply, Submodule.norm_coe] using hB.bound (u : H)⟩

/-- Restriction to any `ℂ`-submodule preserves `IsSesquilinearCoercive`. -/
theorem IsSesquilinearCoercive.restrict (V : Submodule ℂ H) {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoercive B) :
    IsSesquilinearCoercive (restrictSesquilinear V B) :=
  let ⟨α, hα⟩ := hB
  ⟨α, hα.restrict V⟩

/-- Restriction to any `ℂ`-submodule preserves `IsReCoerciveWith`. -/
theorem IsReCoerciveWith.restrict (V : Submodule ℂ H)
    {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ} (hB : IsReCoerciveWith α B) :
    IsReCoerciveWith α (restrictSesquilinear V B) :=
  (isReCoerciveWith_def α _).mpr ⟨hB.pos, fun u ↦ by
    simpa only [restrictSesquilinear_apply, Submodule.norm_coe] using hB.bound (u : H)⟩

/-- Adding a dissipative/accretive sesquilinear form `C` with `0 ≤ (C u u).re` preserves
`IsReCoerciveWith α`. -/
theorem IsReCoerciveWith.add_nonneg_re {α : ℝ} {B C : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsReCoerciveWith α B) (hC : ∀ u : H, 0 ≤ (C u u).re) :
    IsReCoerciveWith α (B + C) :=
  (isReCoerciveWith_def α _).mpr ⟨hB.pos, fun u ↦ by simpa using add_le_add (hB.bound u) (hC u)⟩

/-- Sum of two real-part coercive sesquilinear forms. -/
theorem IsReCoerciveWith.add {α β : ℝ} {B C : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsReCoerciveWith α B) (hC : IsReCoerciveWith β C) :
    IsReCoerciveWith (α + β) (B + C) :=
  (isReCoerciveWith_def (α + β) _).mpr ⟨add_pos hB.pos hC.pos, fun u ↦ by
    simpa [add_mul] using add_le_add (hB.bound u) (hC.bound u)⟩

/-- Multiplying a norm-coercive form by a nonzero complex scalar `c` scales the coercivity
constant by `‖c‖` (in particular, phase factors `‖c‖ = 1` preserve `α`). -/
theorem IsSesquilinearCoerciveWith.smul {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoerciveWith α B) {c : ℂ} (hc : c ≠ 0) :
    IsSesquilinearCoerciveWith (‖c‖ * α) (c • B) := by
  refine (isSesquilinearCoerciveWith_def _ _).mpr
    ⟨mul_pos (norm_pos_iff.mpr hc) hB.pos, fun u ↦ ?_⟩
  simpa [mul_assoc, norm_mul] using mul_le_mul_of_nonneg_left (hB.bound u) (norm_nonneg c)

/-- Multiplying a norm-coercive form by a unit-modulus complex phase `c` (`‖c‖ = 1`)
preserves norm coercivity with the exact same constant `α`. -/
theorem IsSesquilinearCoerciveWith.smul_of_norm_eq_one {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoerciveWith α B) {c : ℂ} (hc : ‖c‖ = 1) :
    IsSesquilinearCoerciveWith α (c • B) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by simp [hc])
  simpa [hc] using hB.smul hc0

/-- Unit-modulus complex phase rotation preserves `IsSesquilinearCoerciveWith α` in both
directions. -/
theorem isSesquilinearCoerciveWith_smul_iff_of_norm_eq_one {α : ℝ}
    {B : H →L[ℂ] H →L⋆[ℂ] ℂ} {c : ℂ} (hc : ‖c‖ = 1) :
    IsSesquilinearCoerciveWith α (c • B) ↔ IsSesquilinearCoerciveWith α B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_of_norm_eq_one hc⟩
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by simp [hc])
  have hc_inv : ‖c⁻¹‖ = 1 := by simp [hc]
  simpa [inv_smul_smul₀ hc0] using h.smul_of_norm_eq_one hc_inv

/-- Nonzero complex scalar multiplication preserves `IsSesquilinearCoercive`. -/
theorem IsSesquilinearCoercive.smul {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoercive B) {c : ℂ} (hc : c ≠ 0) :
    IsSesquilinearCoercive (c • B) :=
  let ⟨α, hα⟩ := hB
  ⟨‖c‖ * α, hα.smul hc⟩

/-- Nonzero complex scalar multiplication preserves `IsSesquilinearCoercive` in both
directions. -/
theorem isSesquilinearCoercive_smul_iff {B : H →L[ℂ] H →L⋆[ℂ] ℂ} {c : ℂ} (hc : c ≠ 0) :
    IsSesquilinearCoercive (c • B) ↔ IsSesquilinearCoercive B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hc⟩
  simpa [inv_smul_smul₀ hc] using h.smul (inv_ne_zero hc)

end Seminormed

section HilbertOperations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adjoint intertwining identity for `sesquilinearOp`:
`⟪v, sesquilinearOp (adjointSesquilinear B) u⟫_ℂ = ⟪sesquilinearOp B v, u⟫_ℂ`. -/
theorem inner_sesquilinearOp_adjoint (B : H →L[ℂ] H →L⋆[ℂ] ℂ) (u v : H) :
    ⟪v, sesquilinearOp (adjointSesquilinear B) u⟫_ℂ = ⟪sesquilinearOp B v, u⟫_ℂ := by
  rw [inner_sesquilinearOp, adjointSesquilinear_apply, inner_sesquilinearOp_left]

/-- Galerkin / closed-subspace Lax--Milgram theorem: for any closed `ℂ`-submodule `V` of `H`,
a coercive form `B` admits a unique variational solution in `V` for every `L : V →L⋆[ℂ] ℂ`. -/
theorem IsSesquilinearCoerciveWith.existsUnique_solution_on (V : Submodule ℂ H)
    (hV : IsClosed (V : Set H)) {α : ℝ} {B : H →L[ℂ] H →L⋆[ℂ] ℂ}
    (hB : IsSesquilinearCoerciveWith α B) (L : V →L⋆[ℂ] ℂ) :
    ∃! u : V, ∀ v : V, B (u : H) (v : H) = L v := by
  have := hV.completeSpace_coe
  simpa only [restrictSesquilinear_apply] using (hB.restrict V).existsUnique_solution L

end HilbertOperations

end Operations

/-! ### Compiled positive and negative witnesses -/

section Witnesses

/-- Positive witness on an arbitrary complex inner product space: `innerSLFlip ℂ` (mapping
`(u, v) ↦ ⟪v, u⟫_ℂ`) satisfies `IsReCoerciveWith 1`. -/
theorem isReCoerciveWith_innerSLFlip {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    IsReCoerciveWith 1 (innerSLFlip ℂ (E := H)) := by
  refine (isReCoerciveWith_def 1 _).mpr ⟨zero_lt_one, fun u ↦ ?_⟩
  rw [one_mul, innerSLFlip_apply_apply, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- Positive witness: `innerSLFlip ℂ` satisfies `IsSesquilinearCoerciveWith 1`. -/
theorem isSesquilinearCoerciveWith_innerSLFlip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    IsSesquilinearCoerciveWith 1 (innerSLFlip ℂ (E := H)) :=
  isReCoerciveWith_innerSLFlip.isSesquilinearCoerciveWith

/-- Explicit unique solution witness on `ℂ`: for the canonical inner-product sesquilinear form
`innerSLFlip ℂ`, the unique solution to `⟪v, u⟫_ℂ = L v` is `u = L 1`. -/
theorem solutionCLM_innerSLFlip_complex (L : ℂ →L⋆[ℂ] ℂ) :
    isSesquilinearCoerciveWith_innerSLFlip.solutionCLM L = L 1 := by
  symm
  refine isSesquilinearCoerciveWith_innerSLFlip.eq_solutionCLM fun v ↦ ?_
  have hv : v = v • (1 : ℂ) := by simp
  conv_rhs => rw [hv, map_smulₛₗ]
  simp [innerSLFlip_apply_apply, RCLike.inner_apply, mul_comm]

/-- Positive non-Hermitian witness on any complex inner product space: adding the imaginary
damping factor `1 + i` preserves `IsReCoerciveWith 1`. -/
theorem isReCoerciveWith_one_add_I_smul_innerSLFlip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    IsReCoerciveWith 1 (((1 : ℂ) + Complex.I) • innerSLFlip ℂ (E := H)) := by
  refine (isReCoerciveWith_def 1 _).mpr ⟨zero_lt_one, fun u ↦ ?_⟩
  rw [one_mul, smul_apply, smul_apply, smul_eq_mul, innerSLFlip_apply_apply,
    inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- Explicit unique solution witness on `EuclideanSpace ℂ (Fin 2)` for the non-Hermitian
form `((1 : ℂ) + Complex.I) • innerSLFlip ℂ`. -/
theorem solutionCLM_one_add_I_smul_innerSLFlip_fin2
    (L : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] ℂ) :
    (isReCoerciveWith_one_add_I_smul_innerSLFlip
      (H := EuclideanSpace ℂ (Fin 2))).isSesquilinearCoerciveWith.solutionCLM L =
      ∑ i : Fin 2,
        (((1 : ℂ) + Complex.I)⁻¹ * L (EuclideanSpace.single i 1)) •
          EuclideanSpace.single i 1 := by
  symm
  refine (isReCoerciveWith_one_add_I_smul_innerSLFlip
    (H := EuclideanSpace ℂ (Fin 2))).isSesquilinearCoerciveWith.eq_solutionCLM fun v ↦ ?_
  have hne : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hv : v = ∑ i : Fin 2, v i • EuclideanSpace.single i (1 : ℂ) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two]
  have hL : L v = ∑ i : Fin 2, starRingEnd ℂ (v i) * L (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv]
    simp [map_smulₛₗ]
  rw [smul_apply, smul_apply, smul_eq_mul, innerSLFlip_apply_apply, inner_sum, Finset.mul_sum]
  rw [hL]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [one_mul, starRingEnd_apply]
  field_simp [hne]

/-- Negative witness: on any nontrivial normed space over `ℂ`, the zero form fails
`IsSesquilinearCoercive`. -/
theorem not_isSesquilinearCoercive_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [Nontrivial H] :
    ¬ IsSesquilinearCoercive (0 : H →L[ℂ] H →L⋆[ℂ] ℂ) := by
  rintro ⟨α, hα⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hle : α * ‖u‖ ^ 2 ≤ 0 := by simpa using hα.bound u
  have hpos : 0 < α * ‖u‖ ^ 2 := mul_pos hα.pos (sq_pos_of_pos (norm_pos_iff.mpr hu))
  linarith

/-- Negative witness specialized to `ℂ`: the zero sesquilinear form fails
`IsSesquilinearCoercive`. -/
theorem not_isSesquilinearCoercive_zero_complex :
    ¬ IsSesquilinearCoercive (0 : ℂ →L[ℂ] ℂ →L⋆[ℂ] ℂ) :=
  not_isSesquilinearCoercive_zero

/-- Indefinite Hermitian sesquilinear form `(u, v) ↦ u 0 * star (v 0) - u 1 * star (v 1)` on
`EuclideanSpace ℂ (Fin 2)`. -/
def indefiniteFormFin2 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] ℂ :=
  (innerSLFlip ℂ (E := ℂ)).bilinearComp
      (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0)
      (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0) -
    (innerSLFlip ℂ (E := ℂ)).bilinearComp
      (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 1)
      (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 1)

/-- Definitional expansion of `InnerProductSpace.indefiniteFormFin2`. -/
theorem indefiniteFormFin2_def :
    indefiniteFormFin2 =
      (innerSLFlip ℂ (E := ℂ)).bilinearComp
          (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0)
          (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0) -
        (innerSLFlip ℂ (E := ℂ)).bilinearComp
          (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 1)
          (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 1) := by
  unfold indefiniteFormFin2; rfl

@[simp]
theorem indefiniteFormFin2_apply (u v : EuclideanSpace ℂ (Fin 2)) :
    indefiniteFormFin2 u v = u 0 * star (v 0) - u 1 * star (v 1) := by
  rw [indefiniteFormFin2_def]
  simp [RCLike.inner_apply]

/-- Negative witness: the indefinite sesquilinear form `indefiniteFormFin2` on
`EuclideanSpace ℂ (Fin 2)` fails `IsSesquilinearCoercive`, as witnessed by the null vector
`e₀ + e₁`. -/
theorem not_isSesquilinearCoercive_indefiniteFormFin2 :
    ¬ IsSesquilinearCoercive indefiniteFormFin2 := by
  rintro ⟨α, hα⟩
  let u : EuclideanSpace ℂ (Fin 2) :=
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hu0 : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
    simp [u] at h0
  have hdiag : indefiniteFormFin2 u u = 0 := by
    simp [u]
  have hle : α * ‖u‖ ^ 2 ≤ 0 := by
    simpa [hdiag] using hα.bound u
  have hpos : 0 < α * ‖u‖ ^ 2 := mul_pos hα.pos (sq_pos_of_pos (norm_pos_iff.mpr hu0))
  linarith

end Witnesses

end InnerProductSpace
