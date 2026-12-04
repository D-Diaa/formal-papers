/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.ConjugateMinimizer
public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Hilbert-Adjoint Dual Maps and Composite Dual `L`-Smoothness

Composite dual objectives `lam ↦ (f⋆ (hilbertAdjointDual A lam)).toReal - ⟪lam, y⟫` induced
by a continuous linear forward operator `A : X →L[ℝ] Y` from a real Banach space `X` into a real
inner product space `Y` (not assumed complete) and a proper, lower semicontinuous, `μ`-strongly
convex functional `f : X → EReal` (`0 < μ`). Continuity of the dual-to-primal map, global
convexity, global Fréchet differentiability, and `HasLipschitzGrad (‖A‖ ^ 2 / μ)` smoothness of the
composite dual objective follow directly from Banach conjugate differentiability.

## Main declarations

* `Optimization.hilbertAdjointDual`, `Optimization.hilbertAdjointDual_def`,
  `Optimization.hilbertAdjointDual_apply`, `Optimization.norm_hilbertAdjointDual_le`,
  `Optimization.opNorm_hilbertAdjointDual`.
* `Optimization.dualCompositeObj`, `Optimization.dualCompositeObj_def`,
  `Optimization.continuous_conjMinimizer_hilbertAdjointDual`,
  `Optimization.convexOn_dualCompositeObj`, `Optimization.hasFDerivAt_dualCompositeObj`,
  `Optimization.hasLipschitzGrad_dualCompositeObj`.
* `Optimization.lp_two_dualCompositeObj_hasLipschitzGrad` (example on `ℓ²(ℕ, ℝ)`).
-/

public section

noncomputable section

open Convex Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Optimization

open TauCeti

/-! ### Hilbert-adjoint dual map and composite dual `L`-smoothness -/

section MapAndNorm

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Dual precomposition map `Y →L[ℝ] StrongDual ℝ X` induced by a continuous linear operator
`A : X →L[ℝ] Y` into a real inner product space `Y` (without requiring completeness of `Y`),
sending `lam ↦ (innerSL ℝ lam).comp A`. -/
def hilbertAdjointDual (A : X →L[ℝ] Y) : Y →L[ℝ] StrongDual ℝ X :=
  LinearMap.mkContinuous
    { toFun := fun lam ↦ (innerSL ℝ lam).comp A
      map_add' := fun lam₁ lam₂ ↦ by ext x; simp
      map_smul' := fun c lam ↦ by ext x; simp }
    ‖A‖
    (fun lam ↦ by
      refine ((innerSL ℝ lam).opNorm_comp_le A).trans ?_
      rw [innerSL_apply_norm, mul_comm])

/-- Defining formula for `Optimization.hilbertAdjointDual`. -/
theorem hilbertAdjointDual_def (A : X →L[ℝ] Y) (lam : Y) :
    hilbertAdjointDual A lam = (innerSL ℝ lam).comp A := (rfl)

/-- Evaluation of `Optimization.hilbertAdjointDual A lam` at `x` equals `⟪lam, A x⟫`. -/
@[simp, grind =]
theorem hilbertAdjointDual_apply (A : X →L[ℝ] Y) (lam : Y) (x : X) :
    hilbertAdjointDual A lam x = ⟪lam, A x⟫ := (rfl)

/-- Operator-norm bound `‖hilbertAdjointDual A lam‖ ≤ ‖A‖ * ‖lam‖`. -/
theorem norm_hilbertAdjointDual_le (A : X →L[ℝ] Y) (lam : Y) :
    ‖hilbertAdjointDual A lam‖ ≤ ‖A‖ * ‖lam‖ := by
  refine ((innerSL ℝ lam).opNorm_comp_le A).trans ?_
  rw [innerSL_apply_norm, mul_comm]

/-- Exact operator norm identity `‖hilbertAdjointDual A‖ = ‖A‖` (without completeness of `Y`). -/
theorem opNorm_hilbertAdjointDual (A : X →L[ℝ] Y) : ‖hilbertAdjointDual A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (norm_hilbertAdjointDual_le A)
  · refine ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg (A x)) with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : ‖A x‖ ^ 2 = hilbertAdjointDual A (A x) x := by
        rw [hilbertAdjointDual_apply, real_inner_self_eq_norm_sq]
      have h2 : hilbertAdjointDual A (A x) x ≤ ‖hilbertAdjointDual A (A x)‖ * ‖x‖ :=
        (le_abs_self _).trans ((hilbertAdjointDual A (A x)).le_opNorm x)
      have h3 : ‖hilbertAdjointDual A (A x)‖ * ‖x‖ ≤
          (‖hilbertAdjointDual A‖ * ‖A x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((hilbertAdjointDual A).le_opNorm (A x)) (norm_nonneg x)
      have hmul : ‖A x‖ * ‖A x‖ ≤ (‖hilbertAdjointDual A‖ * ‖x‖) * ‖A x‖ := by
        calc ‖A x‖ * ‖A x‖ = ‖A x‖ ^ 2 := by ring
          _ ≤ (‖hilbertAdjointDual A‖ * ‖A x‖) * ‖x‖ := h1 ▸ h2.trans h3
          _ = (‖hilbertAdjointDual A‖ * ‖x‖) * ‖A x‖ := by ring
      exact le_of_mul_le_mul_right hmul hpos

/-- Composite dual objective `lam ↦ (f⋆ (hilbertAdjointDual A lam)).toReal - ⟪lam, y⟫` for
a bounded linear operator `A : X →L[ℝ] Y`, potential `f : X → EReal`, and target `y : Y`. -/
def dualCompositeObj (A : X →L[ℝ] Y) (f : X → EReal) (y lam : Y) : ℝ :=
  (fenchelConjugate strongDualPairing f (hilbertAdjointDual A lam)).toReal - ⟪lam, y⟫

/-- Defining formula for `Optimization.dualCompositeObj`. -/
theorem dualCompositeObj_def (A : X →L[ℝ] Y) (f : X → EReal) (y lam : Y) :
    dualCompositeObj A f y lam =
      (fenchelConjugate strongDualPairing f (hilbertAdjointDual A lam)).toReal - ⟪lam, y⟫ :=
  (rfl)

end MapAndNorm

section CompositeSmoothness

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {A : X →L[ℝ] Y} {f : X → EReal} {μ : ℝ}

/-- Continuity of `lam ↦ conjMinimizer f (hilbertAdjointDual A lam)` on `Y`. -/
theorem continuous_conjMinimizer_hilbertAdjointDual (hf_prop : IsProper f)
    (hf_lsc : LowerSemicontinuous f) (hf_sc : IsStrongConvexEReal μ f) (hμ : 0 < μ) :
    Continuous (fun lam : Y ↦ conjMinimizer f (hilbertAdjointDual A lam)) :=
  (continuous_conjMinimizer hf_prop hf_lsc hf_sc hμ).comp (hilbertAdjointDual A).continuous

/-- Global convexity of the composite dual objective `dualCompositeObj A f y` on `Y`. -/
theorem convexOn_dualCompositeObj (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_sc : IsStrongConvexEReal μ f) (hμ : 0 < μ) (y : Y) :
    _root_.ConvexOn ℝ univ (dualCompositeObj A f y) := by
  have h1 : _root_.ConvexOn ℝ univ
      (fun lam : Y ↦ (fenchelConjugate strongDualPairing f (hilbertAdjointDual A lam)).toReal) :=
    (convexOn_toReal_fenchelConjugate_strongDual hf_prop hf_lsc hf_sc hμ).comp_linearMap
      (hilbertAdjointDual A).toLinearMap
  have h2 : _root_.ConvexOn ℝ univ (fun lam : Y ↦ -⟪lam, y⟫) := by
    have hlin : (fun lam : Y ↦ -⟪lam, y⟫) = ⇑((-innerSL ℝ y).toLinearMap) := by
      ext lam; simp [real_inner_comm]
    rw [hlin]
    exact (-innerSL ℝ y).toLinearMap.convexOn convex_univ
  have heq : dualCompositeObj A f y =
      fun lam : Y ↦ (fenchelConjugate strongDualPairing f (hilbertAdjointDual A lam)).toReal +
        (-⟪lam, y⟫) := by
    ext lam; rw [dualCompositeObj_def, sub_eq_add_neg]
  rw [heq]
  exact h1.add h2

/-- Global Fréchet differentiability of `dualCompositeObj A f y` at `lam : Y`, with gradient
`A (conjMinimizer f (hilbertAdjointDual A lam)) - y`. -/
theorem hasFDerivAt_dualCompositeObj (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_sc : IsStrongConvexEReal μ f) (hμ : 0 < μ) (y lam : Y) :
    HasFDerivAt (dualCompositeObj A f y)
      (innerSL ℝ (A (conjMinimizer f (hilbertAdjointDual A lam)) - y)) lam := by
  have hconj := hasFDerivAt_toReal_fenchelConjugate_conjMinimizer hf_prop hf_lsc hf_sc hμ
    (hilbertAdjointDual A lam)
  have hcomp := hconj.comp lam (hilbertAdjointDual A).hasFDerivAt
  have hlin : HasFDerivAt (fun w : Y ↦ ⟪w, y⟫) (innerSL ℝ y) lam := by
    have heq : (fun w : Y ↦ ⟪w, y⟫) = ⇑(innerSL ℝ y) := by
      ext w; rw [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ y).hasFDerivAt
  have hsub := hcomp.sub hlin
  have hfun : dualCompositeObj A f y =
      (fun w : Y ↦ (fenchelConjugate strongDualPairing f (hilbertAdjointDual A w)).toReal) -
        fun w : Y ↦ ⟪w, y⟫ := by
    ext w; rw [dualCompositeObj_def, Pi.sub_apply]
  rw [hfun]
  refine hsub.congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.comp_apply, NormedSpace.dual_def,
    hilbertAdjointDual_apply, innerSL_apply_apply, real_inner_comm v, inner_sub_right]

/-- **Composite dual `L`-smoothness**: `dualCompositeObj A f y` satisfies
`HasLipschitzGrad (‖A‖ ^ 2 / μ)` with gradient field
`fun lam ↦ A (conjMinimizer f (hilbertAdjointDual A lam)) - y` (without requiring
`[CompleteSpace Y]`). -/
theorem hasLipschitzGrad_dualCompositeObj (hf_prop : IsProper f)
    (hf_lsc : LowerSemicontinuous f) (hf_sc : IsStrongConvexEReal μ f) (hμ : 0 < μ) (y : Y) :
    HasLipschitzGrad (‖A‖ ^ 2 / μ) (dualCompositeObj A f y)
      (fun lam ↦ A (conjMinimizer f (hilbertAdjointDual A lam)) - y) := by
  refine ⟨by positivity, fun lam ↦ hasFDerivAt_dualCompositeObj hf_prop hf_lsc hf_sc hμ y lam,
    fun lam₁ lam₂ ↦ ?_⟩
  have hsub : (A (conjMinimizer f (hilbertAdjointDual A lam₁)) - y) -
      (A (conjMinimizer f (hilbertAdjointDual A lam₂)) - y) =
      A (conjMinimizer f (hilbertAdjointDual A lam₁) -
        conjMinimizer f (hilbertAdjointDual A lam₂)) := by
    rw [map_sub]; abel
  rw [hsub]
  calc ‖A (conjMinimizer f (hilbertAdjointDual A lam₁) -
        conjMinimizer f (hilbertAdjointDual A lam₂))‖
      ≤ ‖A‖ * ‖conjMinimizer f (hilbertAdjointDual A lam₁) -
          conjMinimizer f (hilbertAdjointDual A lam₂)‖ := A.le_opNorm _
    _ ≤ ‖A‖ * ((1 / μ) * ‖hilbertAdjointDual A lam₁ - hilbertAdjointDual A lam₂‖) :=
        mul_le_mul_of_nonneg_left
          (norm_conjMinimizer_sub_le hf_prop hf_lsc hf_sc hμ _ _) (norm_nonneg A)
    _ = ‖A‖ * ((1 / μ) * ‖hilbertAdjointDual A (lam₁ - lam₂)‖) := by rw [← map_sub]
    _ ≤ ‖A‖ * ((1 / μ) * (‖A‖ * ‖lam₁ - lam₂‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_hilbertAdjointDual_le A _) (one_div_nonneg.2 hμ.le))
          (norm_nonneg A)
    _ = (‖A‖ ^ 2 / μ) * ‖lam₁ - lam₂‖ := by ring

end CompositeSmoothness

/-! ### Infinite-dimensional composite dual smoothness example -/

section Example

/-- Infinite-dimensional example on `X = ℓ²(ℕ, ℝ)` with `A = ContinuousLinearMap.id ℝ X` and
`f x = (1 / 2) * ‖x‖ ^ 2`: `dualCompositeObj A f y` is convex and `1`-smooth with explicit gradient
`fun lam ↦ lam - y`. -/
theorem lp_two_dualCompositeObj_hasLipschitzGrad (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let A := ContinuousLinearMap.id ℝ X
    let f : X → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    _root_.ConvexOn ℝ univ (dualCompositeObj A f y) ∧
      HasLipschitzGrad 1 (dualCompositeObj A f y) (fun lam : X ↦ lam - y) := by
  dsimp only
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  let A := ContinuousLinearMap.id ℝ X
  let f : X → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  rcases lp_two_strongConvex_duality_witness with ⟨_, _, hf_prop, hf_lsc, hf_sc, _⟩
  have hconv := convexOn_dualCompositeObj hf_prop hf_lsc hf_sc zero_lt_one (A := A) y
  have hgrad := hasLipschitzGrad_dualCompositeObj hf_prop hf_lsc hf_sc zero_lt_one (A := A) y
  have _inst : Nontrivial X := by
    refine ⟨⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, 0, ?_⟩⟩
    intro h0
    have := congrArg (fun u : X ↦ u 0) h0
    simp at this
  have hnormA : ‖A‖ = 1 := ContinuousLinearMap.norm_id
  have hL : ‖A‖ ^ 2 / (1 : ℝ) = 1 := by rw [hnormA]; norm_num
  have hfun : (fun lam : X ↦ A (conjMinimizer f (hilbertAdjointDual A lam)) - y) =
      fun lam : X ↦ lam - y := by
    funext lam
    rw [lp_two_conjMinimizer_eq_toDual_symm (hilbertAdjointDual A lam)]
    simp only [A, ContinuousLinearMap.id_apply]
    have hsymm : (InnerProductSpace.toDual ℝ X).symm (hilbertAdjointDual A lam) = lam := by
      apply (InnerProductSpace.toDual ℝ X).injective
      ext x
      rw [(InnerProductSpace.toDual ℝ X).apply_symm_apply]
      simp [hilbertAdjointDual_apply, A]
    rw [hsymm]
  rw [hL, hfun] at hgrad
  exact ⟨hconv, hgrad⟩

end Example

end Optimization

end
