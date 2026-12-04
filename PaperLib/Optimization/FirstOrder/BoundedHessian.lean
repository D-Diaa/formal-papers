/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Bounded Hessians, Smoothness, Descent Lemmas, and Non-Convex Gradient Descent

Second-order smoothness (`C²` bounded-Hessian and `α`-smoothness) on real inner product spaces
and Riemannian manifolds, quadratic descent bounds, gradient-descent step decrease, and
first-order stationarity convergence for non-convex objectives:

- **`Optimization.HasBoundedHessianOn`**: `f` is `C²` (`ContDiffAt ℝ 2 f x`) at every `x ∈ S`
  and `-α * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) x v, v⟫_ℝ ≤ α * ‖v‖ ^ 2`, guaranteeing
  differentiability and self-adjointness of the Hessian on arbitrary (even non-open) sets `S`.
- **`Optimization.IsAlphaSmoothOn`**: bounded Hessian plus `0 ≤ ⟪fderiv ℝ (gradient f) x v, v⟫_ℝ`
  on `S`, implying `ConvexOn ℝ S f` whenever `Convex ℝ S`.
- **`Optimization.HasBoundedRiemannianHessianOn`**: `ContMDiffAt` regularity of order `2` and
  quadratic-form bounds on `TauCeti.Manifold.hessian I f x`, bilinear polarization bounds via
  `hessian_symm`, and equivalence with `HasBoundedHessianOn` on Euclidean model spaces `𝓘(ℝ, F)`.
- **Quadratic descent and non-convex gradient descent**: segment and global descent inequalities,
  single-step decrease for step `α⁻¹`, `O(1 / √(t + 1))` stationarity, and sharpness witnesses.

## Main declarations

* `Optimization.HasBoundedHessianOn`, `Optimization.hasBoundedHessianOn_def`,
  `Optimization.hasBoundedHessianOn_iff`, `Optimization.hasBoundedHessianOn_iff_abs_inner_le`,
  `Optimization.hasBoundedHessianOn_iff_bilin_abs_le`,
  `Optimization.hasBoundedHessianOn_iff_opNorm_le`,
  `Optimization.hasBoundedHessianOn_iff_iteratedFDeriv`, `Optimization.hasBoundedHessianOn_mono`,
  `Optimization.HasBoundedHessianOn.nonneg`, `Optimization.HasBoundedHessianOn.of_contDiffOn`,
  `Optimization.HasBoundedHessianOn.of_contDiff`
* `Optimization.IsAlphaSmoothOn`, `Optimization.isAlphaSmoothOn_def`,
  `Optimization.isAlphaSmoothOn_iff`, `Optimization.IsAlphaSmoothOn.to_hasBoundedHessianOn`,
  `Optimization.IsAlphaSmoothOn.convexOn`
* `Optimization.HasBoundedRiemannianHessianOn`, `Optimization.hasBoundedRiemannianHessianOn_def`,
  `Optimization.hasBoundedRiemannianHessianOn_iff`,
  `Optimization.hasBoundedRiemannianHessianOn_iff_abs_le`,
  `Optimization.hasBoundedRiemannianHessianOn_modelSpace_iff`
* `Optimization.sub_le_inner_add_half_mul_norm_sq_of_hasBoundedHessianOn`,
  `Optimization.sub_le_inner_add_half_mul_norm_sq_of_hasBoundedHessian`,
  `Optimization.sub_sub_ge_div_two_mul_norm_sq_of_hasBoundedHessianOn`,
  `Optimization.sub_sub_ge_div_two_mul_norm_sq_of_hasBoundedHessian`,
  `Optimization.min_norm_gradient_sq_le_of_hasBoundedHessianOn`,
  `Optimization.min_norm_gradient_sq_le_of_hasBoundedHessian`,
  `Optimization.min_norm_gradient_le_sqrt_of_hasBoundedHessianOn`,
  `Optimization.min_norm_gradient_le_sqrt_of_hasBoundedHessian`
* `Optimization.hasBoundedHessianOn_half_mul_norm_sq`,
  `Optimization.isAlphaSmoothOn_half_mul_norm_sq`,
  `Optimization.hasBoundedRiemannianHessianOn_half_mul_norm_sq`,
  `Optimization.not_hasBoundedHessianOn_half_mul_norm_sq_of_lt`,
  `Optimization.sub_sub_eq_div_two_mul_norm_sq_half_mul_norm_sq`
-/

public noncomputable section

namespace Optimization

open Bundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace

/-! ### 1. Polarization and Second-Derivative Helpers -/

section Helpers

private lemma bilin_abs_le_iff_diag {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : V → V → ℝ} {α : ℝ}
    (hadd_l : ∀ u₁ u₂ w, B (u₁ + u₂) w = B u₁ w + B u₂ w)
    (hsmul_l : ∀ c u w, B (c • u) w = c * B u w)
    (hadd_r : ∀ u w₁ w₂, B u (w₁ + w₂) = B u w₁ + B u w₂)
    (hsmul_r : ∀ c u w, B u (c • w) = c * B u w)
    (hsymm : ∀ u w, B u w = B w u) :
    (∀ u w, |B u w| ≤ α * ‖u‖ * ‖w‖) ↔
      (∀ v, -α * ‖v‖ ^ 2 ≤ B v v ∧ B v v ≤ α * ‖v‖ ^ 2) := by
  constructor
  · intro h v; have hv := h v v
    rw [mul_assoc, ← sq, abs_le] at hv; simpa [neg_mul] using hv
  · intro h v w
    have hdiag : ∀ z, |B z z| ≤ α * ‖z‖ ^ 2 := fun z ↦ abs_le.mpr (by simpa [neg_mul] using h z)
    by_cases hv : v = 0
    · subst hv; simp [show B 0 w = 0 by simpa using hsmul_l 0 0 w]
    by_cases hw : w = 0
    · subst hw; simp [show B v 0 = 0 by simpa using hsmul_r 0 v 0]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let v' : V := ‖v‖⁻¹ • v; let w' : V := ‖w‖⁻¹ • w
    have hv'_norm : ‖v'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hw'_norm : ‖w'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hsub_r : ∀ a b c : V, B a (b - c) = B a b - B a c := fun a b c ↦ by
      rw [sub_eq_add_neg, hadd_r, ← neg_one_smul ℝ c, hsmul_r, neg_one_mul, ← sub_eq_add_neg]
    have hsub_l : ∀ a b c : V, B (a - b) c = B a c - B b c := fun a b c ↦ by
      rw [sub_eq_add_neg, hadd_l, ← neg_one_smul ℝ b, hsmul_l, neg_one_mul, ← sub_eq_add_neg]
    have hpol : B (v' + w') (v' + w') - B (v' - w') (v' - w') = 4 * B v' w' := by
      rw [hadd_l, hadd_r, hadd_r, hsub_l, hsub_r, hsub_r, hsymm w' v']; ring
    have h4 : 4 * |B v' w'| ≤ 4 * α := by
      calc 4 * |B v' w'| = |4 * B v' w'| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = |B (v' + w') (v' + w') - B (v' - w') (v' - w')| := by rw [hpol]
        _ ≤ |B (v' + w') (v' + w')| + |B (v' - w') (v' - w')| := abs_sub _ _
        _ ≤ α * ‖v' + w'‖ ^ 2 + α * ‖v' - w'‖ ^ 2 := add_le_add (hdiag _) (hdiag _)
        _ = α * (‖v' + w'‖ ^ 2 + ‖v' - w'‖ ^ 2) := by ring
        _ = α * (2 * (‖v'‖ ^ 2 + ‖w'‖ ^ 2)) := by rw [parallelogram_law_with_norm ℝ v' w']
        _ = 4 * α := by rw [hv'_norm, hw'_norm]; ring
    have hscale : B v w = (‖v‖ * ‖w‖) * B v' w' := by
      have hv_eq : v = ‖v‖ • v' := by
        dsimp [v']; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      have hw_eq : w = ‖w‖ • w' := by
        dsimp [w']; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      conv_lhs => rw [hv_eq, hw_eq]
      rw [hsmul_l, hsmul_r]; ring
    calc |B v w| = |(‖v‖ * ‖w‖) * B v' w'| := by rw [hscale]
      _ = (‖v‖ * ‖w‖) * |B v' w'| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w))]
      _ ≤ (‖v‖ * ‖w‖) * α :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (norm_nonneg v) (norm_nonneg w))
      _ = α * ‖v‖ * ‖w‖ := by ring

private lemma inner_fderiv_gradient_eq_iteratedFDeriv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (f : F → ℝ) (x v w : F) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = iteratedFDeriv ℝ 2 f x ![v, w] := by
  rw [← InnerProductSpace.toDual_apply_apply]
  calc (InnerProductSpace.toDual ℝ F (fderiv ℝ (gradient f) x v)) w
        = fderiv ℝ ((InnerProductSpace.toDual ℝ F) ∘ gradient f) x v w := by
            rw [(InnerProductSpace.toDual ℝ F).comp_fderiv]; rfl
    _ = fderiv ℝ (fderiv ℝ f) x v w := by rw [toDual_comp_gradient]
    _ = iteratedFDeriv ℝ 2 f x ![v, w] := (iteratedFDeriv_two_apply f x ![v, w]).symm

private lemma norm_iteratedFDeriv_two_eq_norm_fderiv_gradient {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (f : F → ℝ) (x : F) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (gradient f) x‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
    have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    rw [hm, ← inner_fderiv_gradient_eq_iteratedFDeriv, Real.norm_eq_abs, Fin.prod_univ_two]
    calc |inner ℝ (fderiv ℝ (gradient f) x (m 0)) (m 1)|
          ≤ ‖fderiv ℝ (gradient f) x (m 0)‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ (gradient f) x‖ * ‖m 0‖) * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (gradient f) x‖ * (‖![m 0, m 1] 0‖ * ‖![m 0, m 1] 1‖) := by simp [mul_assoc]
  · refine ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg _) fun u w hu hw ↦ ?_
    rw [RCLike.re_to_real, inner_fderiv_gradient_eq_iteratedFDeriv]
    calc iteratedFDeriv ℝ 2 f x ![u, w] ≤ |iteratedFDeriv ℝ 2 f x ![u, w]| := le_abs_self _
      _ = ‖iteratedFDeriv ℝ 2 f x ![u, w]‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ∏ i : Fin 2, ‖![u, w] i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 f x‖ := by rw [Fin.prod_univ_two]; simp [hu, hw]

end Helpers

/-! ### 2. Euclidean Bounded-Hessian Functions (`HasBoundedHessianOn`) -/

section BoundedHessian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A function `f : F → ℝ` has `α`-bounded Hessian on `S : Set F` if `f` is `C²` at every
point `x ∈ S` and `-α * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) x v, v⟫_ℝ ≤ α * ‖v‖ ^ 2` for all
`x ∈ S` and `v : F`. -/
def HasBoundedHessianOn (f : F → ℝ) (S : Set F) (α : ℝ) : Prop :=
  (∀ x ∈ S, ContDiffAt ℝ 2 f x) ∧
    ∀ x ∈ S, ∀ v : F,
      -α * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v ∧
        inner ℝ (fderiv ℝ (gradient f) x v) v ≤ α * ‖v‖ ^ 2

/-- Definitional unfolding of `Optimization.HasBoundedHessianOn`. -/
theorem hasBoundedHessianOn_def (f : F → ℝ) (S : Set F) (α : ℝ) :
    HasBoundedHessianOn f S α =
      ((∀ x ∈ S, ContDiffAt ℝ 2 f x) ∧
        ∀ x ∈ S, ∀ v : F,
          -α * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v ∧
            inner ℝ (fderiv ℝ (gradient f) x v) v ≤ α * ‖v‖ ^ 2) := by
  rw [HasBoundedHessianOn]

/-- Characterization of `Optimization.HasBoundedHessianOn`. -/
theorem hasBoundedHessianOn_iff {f : F → ℝ} {S : Set F} {α : ℝ} :
    HasBoundedHessianOn f S α ↔
      (∀ x ∈ S, ContDiffAt ℝ 2 f x) ∧
        ∀ x ∈ S, ∀ v : F,
          -α * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v ∧
            inner ℝ (fderiv ℝ (gradient f) x v) v ≤ α * ‖v‖ ^ 2 :=
  Iff.rfl

/-- Constructor for `HasBoundedHessianOn` from `ContDiffOn ℝ 2 f S` on an open set `S`. -/
theorem HasBoundedHessianOn.of_contDiffOn {f : F → ℝ} {S : Set F} {α : ℝ}
    (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S)
    (hbdd : ∀ x ∈ S, ∀ v : F,
      -α * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v ∧
        inner ℝ (fderiv ℝ (gradient f) x v) v ≤ α * ‖v‖ ^ 2) :
    HasBoundedHessianOn f S α :=
  ⟨fun _ hx ↦ hf.contDiffAt (hS.mem_nhds hx), hbdd⟩

/-- Constructor for `HasBoundedHessianOn` from global `ContDiff ℝ 2 f`. -/
theorem HasBoundedHessianOn.of_contDiff {f : F → ℝ} {S : Set F} {α : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hbdd : ∀ x ∈ S, ∀ v : F,
      -α * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v ∧
        inner ℝ (fderiv ℝ (gradient f) x v) v ≤ α * ‖v‖ ^ 2) :
    HasBoundedHessianOn f S α :=
  ⟨fun _ _ ↦ hf.contDiffAt, hbdd⟩

/-- Pointwise `C²` regularity extracted from `HasBoundedHessianOn`. -/
theorem HasBoundedHessianOn.contDiffAt {f : F → ℝ} {S : Set F} {α : ℝ}
    (h : HasBoundedHessianOn f S α) {x : F} (hx : x ∈ S) : ContDiffAt ℝ 2 f x :=
  h.1 x hx

/-- Pointwise differentiability of `f` extracted from `HasBoundedHessianOn`. -/
theorem HasBoundedHessianOn.differentiableAt {f : F → ℝ} {S : Set F} {α : ℝ}
    (h : HasBoundedHessianOn f S α) {x : F} (hx : x ∈ S) : DifferentiableAt ℝ f x :=
  (h.contDiffAt hx).differentiableAt (by norm_num)

/-- Pointwise differentiability of `gradient f` extracted from `HasBoundedHessianOn`. -/
theorem HasBoundedHessianOn.differentiableAt_gradient {f : F → ℝ} {S : Set F} {α : ℝ}
    (h : HasBoundedHessianOn f S α) {x : F} (hx : x ∈ S) :
    DifferentiableAt ℝ (gradient f) x :=
  (h.contDiffAt hx).hasFDerivAt_gradient.differentiableAt

/-- Symmetry of the Hessian operator `fderiv ℝ (gradient f) x` for `x ∈ S`. -/
theorem HasBoundedHessianOn.isSymmetric_fderiv_gradient {f : F → ℝ} {S : Set F} {α : ℝ}
    (h : HasBoundedHessianOn f S α) {x : F} (hx : x ∈ S) :
    (fderiv ℝ (gradient f) x : F →ₗ[ℝ] F).IsSymmetric :=
  (show IsSelfAdjoint (fderiv ℝ (gradient f) x) by
    rw [TauCeti.fderiv_gradient]
    exact (h.contDiffAt hx).isSelfAdjoint_hessianOperator).isSymmetric

/-- Self-adjointness of `fderiv ℝ (gradient f) x` for `x ∈ S`. -/
theorem HasBoundedHessianOn.isSelfAdjoint_fderiv_gradient {f : F → ℝ} {S : Set F} {α : ℝ}
    (h : HasBoundedHessianOn f S α) {x : F} (hx : x ∈ S) :
    IsSelfAdjoint (fderiv ℝ (gradient f) x) :=
  (h.isSymmetric_fderiv_gradient hx).isSelfAdjoint

/-- Monotonicity of `HasBoundedHessianOn` in both the domain (`T ⊆ S`) and bound (`α ≤ β`). -/
theorem hasBoundedHessianOn_mono {f : F → ℝ} {S T : Set F} {α β : ℝ}
    (h : HasBoundedHessianOn f S α) (hTS : T ⊆ S) (hαβ : α ≤ β) :
    HasBoundedHessianOn f T β := by
  refine ⟨fun x hx ↦ h.1 x (hTS hx), fun x hx v ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h.2 x (hTS hx) v
  have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg ‖v‖
  refine ⟨?_, hhi.trans (mul_le_mul_of_nonneg_right hαβ hv2)⟩
  calc -β * ‖v‖ ^ 2 ≤ -α * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (neg_le_neg hαβ) hv2
    _ ≤ inner ℝ (fderiv ℝ (gradient f) x v) v := hlo

/-- Domain-subset monotonicity of `HasBoundedHessianOn`. -/
theorem HasBoundedHessianOn.mono_set {f : F → ℝ} {S T : Set F} {α : ℝ}
    (h : HasBoundedHessianOn f S α) (hTS : T ⊆ S) : HasBoundedHessianOn f T α :=
  hasBoundedHessianOn_mono h hTS le_rfl

/-- Constant monotonicity of `HasBoundedHessianOn`. -/
theorem HasBoundedHessianOn.mono {f : F → ℝ} {S : Set F} {α β : ℝ}
    (h : HasBoundedHessianOn f S α) (hαβ : α ≤ β) : HasBoundedHessianOn f S β :=
  hasBoundedHessianOn_mono h Subset.rfl hαβ

/-- When `F` is nontrivial and `S` is nonempty, `HasBoundedHessianOn f S α` forces `0 ≤ α`. -/
theorem HasBoundedHessianOn.nonneg [Nontrivial F] {f : F → ℝ} {S : Set F} {α : ℝ}
    (h : HasBoundedHessianOn f S α) (hS : S.Nonempty) : 0 ≤ α := by
  obtain ⟨x, hx⟩ := hS; obtain ⟨v, hv⟩ := exists_ne (0 : F)
  obtain ⟨hlo, hhi⟩ := h.2 x hx v
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

/-- Negating `f` preserves `HasBoundedHessianOn`. -/
theorem HasBoundedHessianOn.neg {f : F → ℝ} {S : Set F} {α : ℝ}
    (h : HasBoundedHessianOn f S α) : HasBoundedHessianOn (-f) S α := by
  refine ⟨fun x hx ↦ (h.1 x hx).neg, fun x hx v ↦ ?_⟩
  have hgrad : gradient (-f) = -gradient f := funext fun _ ↦ TauCeti.gradient_neg
  rw [hgrad, fderiv_neg, neg_apply, inner_neg_left]
  obtain ⟨hlo, hhi⟩ := h.2 x hx v
  exact ⟨by linarith, by linarith⟩

/-- Characterization of `HasBoundedHessianOn` using absolute value of the quadratic form. -/
theorem hasBoundedHessianOn_iff_abs_inner_le {f : F → ℝ} {S : Set F} {α : ℝ} :
    HasBoundedHessianOn f S α ↔
      (∀ x ∈ S, ContDiffAt ℝ 2 f x) ∧
        ∀ x ∈ S, ∀ v : F, |inner ℝ (fderiv ℝ (gradient f) x v) v| ≤ α * ‖v‖ ^ 2 := by
  rw [hasBoundedHessianOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ ?_
  rw [abs_le, neg_mul]

/-- Characterization of `HasBoundedHessianOn` as a bilinear bound
`|⟪fderiv ℝ (gradient f) x u, w⟫_ℝ| ≤ α * ‖u‖ * ‖w‖` by polarization of the symmetric Hessian
operator. -/
theorem hasBoundedHessianOn_iff_bilin_abs_le {f : F → ℝ} {S : Set F} {α : ℝ} :
    HasBoundedHessianOn f S α ↔
      (∀ x ∈ S, ContDiffAt ℝ 2 f x) ∧
        ∀ x ∈ S, ∀ u w : F, |inner ℝ (fderiv ℝ (gradient f) x u) w| ≤ α * ‖u‖ * ‖w‖ := by
  rw [hasBoundedHessianOn_iff]
  refine and_congr_right fun hf ↦ forall₂_congr fun x hx ↦ ?_
  have hsymm : (fderiv ℝ (gradient f) x : F →ₗ[ℝ] F).IsSymmetric := by
    have hsa : IsSelfAdjoint (fderiv ℝ (gradient f) x) := by
      rw [TauCeti.fderiv_gradient]; exact (hf x hx).isSelfAdjoint_hessianOperator
    exact hsa.isSymmetric
  exact (bilin_abs_le_iff_diag (fun u₁ u₂ w ↦ by simp [map_add, inner_add_left])
    (fun c u w ↦ by simp [map_smul, real_inner_smul_left])
    (fun u w₁ w₂ ↦ by simp [inner_add_right]) (fun c u w ↦ by simp [real_inner_smul_right])
    (fun u w ↦ by simpa [real_inner_comm] using hsymm u w)).symm

/-- Operator-norm characterization of `HasBoundedHessianOn` when `0 ≤ α`. -/
theorem hasBoundedHessianOn_iff_opNorm_le_of_nonneg {f : F → ℝ} {S : Set F} {α : ℝ}
    (hα : 0 ≤ α) :
    HasBoundedHessianOn f S α ↔
      (∀ x ∈ S, ContDiffAt ℝ 2 f x) ∧ ∀ x ∈ S, ‖fderiv ℝ (gradient f) x‖ ≤ α := by
  rw [hasBoundedHessianOn_iff_bilin_abs_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨fun h ↦ ?_, fun h u w ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_of_re_inner_le hα fun u w hu hw ↦ ?_
    rw [RCLike.re_to_real]
    calc inner ℝ (fderiv ℝ (gradient f) x u) w ≤ |inner ℝ (fderiv ℝ (gradient f) x u) w| :=
          le_abs_self _
      _ ≤ α * ‖u‖ * ‖w‖ := h u w
      _ = α := by simp [hu, hw]
  · calc |inner ℝ (fderiv ℝ (gradient f) x u) w| ≤ ‖fderiv ℝ (gradient f) x u‖ * ‖w‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ (gradient f) x‖ * ‖u‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (α * ‖u‖) * ‖w‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)
      _ = α * ‖u‖ * ‖w‖ := by ring

/-- Operator-norm characterization of `HasBoundedHessianOn` on nontrivial spaces. -/
theorem hasBoundedHessianOn_iff_opNorm_le [Nontrivial F] {f : F → ℝ} {S : Set F} {α : ℝ} :
    HasBoundedHessianOn f S α ↔
      (∀ x ∈ S, ContDiffAt ℝ 2 f x) ∧ ∀ x ∈ S, ‖fderiv ℝ (gradient f) x‖ ≤ α := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [hasBoundedHessianOn_iff]
  refine ⟨fun h ↦ (hasBoundedHessianOn_iff_opNorm_le_of_nonneg (h.nonneg hS)).mp h, ?_⟩
  rintro ⟨hf, hnorm⟩; obtain ⟨x₀, hx₀⟩ := hS
  exact (hasBoundedHessianOn_iff_opNorm_le_of_nonneg
    ((norm_nonneg _).trans (hnorm x₀ hx₀))).mpr ⟨hf, hnorm⟩

/-- Characterization of `HasBoundedHessianOn` via `iteratedFDeriv ℝ 2 f x ![v, v]`. -/
theorem hasBoundedHessianOn_iff_iteratedFDeriv {f : F → ℝ} {S : Set F} {α : ℝ} :
    HasBoundedHessianOn f S α ↔
      (∀ x ∈ S, ContDiffAt ℝ 2 f x) ∧
        ∀ x ∈ S, ∀ v : F, |iteratedFDeriv ℝ 2 f x ![v, v]| ≤ α * ‖v‖ ^ 2 := by
  rw [hasBoundedHessianOn_iff_abs_inner_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall_congr' fun v ↦ ?_
  rw [inner_fderiv_gradient_eq_iteratedFDeriv]

/-- Operator-norm characterization of `HasBoundedHessianOn` via `‖iteratedFDeriv ℝ 2 f x‖ ≤ α`
on nontrivial spaces. -/
theorem hasBoundedHessianOn_iff_norm_iteratedFDeriv_le [Nontrivial F] {f : F → ℝ} {S : Set F}
    {α : ℝ} :
    HasBoundedHessianOn f S α ↔
      (∀ x ∈ S, ContDiffAt ℝ 2 f x) ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ 2 f x‖ ≤ α := by
  rw [hasBoundedHessianOn_iff_opNorm_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [norm_iteratedFDeriv_two_eq_norm_fderiv_gradient]

end BoundedHessian

/-! ### 3. Convex `α`-Smoothness (`IsAlphaSmoothOn`) -/

section AlphaSmooth

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A function `f : F → ℝ` is convex `α`-smooth on `S : Set F` if it has `α`-bounded
Hessian on `S` and positive-semidefinite Hessian quadratic form
`0 ≤ ⟪fderiv ℝ (gradient f) x v, v⟫_ℝ` for all `x ∈ S` and `v : F`.
(For non-convex `α`-smoothness without the positive-semidefinite assumption, see
`HasBoundedHessianOn`.) -/
def IsAlphaSmoothOn (f : F → ℝ) (S : Set F) (α : ℝ) : Prop :=
  HasBoundedHessianOn f S α ∧
    ∀ x ∈ S, ∀ v : F, 0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v

/-- Definitional unfolding of `Optimization.IsAlphaSmoothOn`. -/
theorem isAlphaSmoothOn_def (f : F → ℝ) (S : Set F) (α : ℝ) :
    IsAlphaSmoothOn f S α =
      (HasBoundedHessianOn f S α ∧
        ∀ x ∈ S, ∀ v : F, 0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v) := by
  rw [IsAlphaSmoothOn]

/-- Characterization of `Optimization.IsAlphaSmoothOn`. -/
theorem isAlphaSmoothOn_iff {f : F → ℝ} {S : Set F} {α : ℝ} :
    IsAlphaSmoothOn f S α ↔
      HasBoundedHessianOn f S α ∧
        ∀ x ∈ S, ∀ v : F, 0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v :=
  Iff.rfl

/-- Characterization of `Optimization.IsAlphaSmoothOn` directly via
`0 ≤ ⟪fderiv ℝ (gradient f) x v, v⟫ ≤ α * ‖v‖ ^ 2`. -/
theorem isAlphaSmoothOn_iff_nonneg_le {f : F → ℝ} {S : Set F} {α : ℝ} :
    IsAlphaSmoothOn f S α ↔
      (∀ x ∈ S, ContDiffAt ℝ 2 f x) ∧
        ∀ x ∈ S, ∀ v : F,
          0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v ∧
            inner ℝ (fderiv ℝ (gradient f) x v) v ≤ α * ‖v‖ ^ 2 := by
  rw [isAlphaSmoothOn_iff, hasBoundedHessianOn_iff]
  constructor
  · rintro ⟨⟨hf, hbdd⟩, hpos⟩; exact ⟨hf, fun x hx v ↦ ⟨hpos x hx v, (hbdd x hx v).2⟩⟩
  · rintro ⟨hf, h⟩
    refine ⟨⟨hf, fun x hx v ↦ ?_⟩, fun x hx v ↦ (h x hx v).1⟩
    obtain ⟨h0, hle⟩ := h x hx v; exact ⟨by linarith, hle⟩

/-- Forget convexity / positive semidefiniteness to obtain `HasBoundedHessianOn`. -/
theorem IsAlphaSmoothOn.to_hasBoundedHessianOn {f : F → ℝ} {S : Set F} {α : ℝ}
    (h : IsAlphaSmoothOn f S α) : HasBoundedHessianOn f S α :=
  h.1

/-- Constructor for `IsAlphaSmoothOn` from `ContDiffOn ℝ 2 f S` on an open set `S`. -/
theorem IsAlphaSmoothOn.of_contDiffOn {f : F → ℝ} {S : Set F} {α : ℝ}
    (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S)
    (hbdd : ∀ x ∈ S, ∀ v : F,
      0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v ∧
        inner ℝ (fderiv ℝ (gradient f) x v) v ≤ α * ‖v‖ ^ 2) :
    IsAlphaSmoothOn f S α :=
  isAlphaSmoothOn_iff_nonneg_le.mpr ⟨fun _ hx ↦ hf.contDiffAt (hS.mem_nhds hx), hbdd⟩

/-- Constructor for `IsAlphaSmoothOn` from global `ContDiff ℝ 2 f`. -/
theorem IsAlphaSmoothOn.of_contDiff {f : F → ℝ} {S : Set F} {α : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hbdd : ∀ x ∈ S, ∀ v : F,
      0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v ∧
        inner ℝ (fderiv ℝ (gradient f) x v) v ≤ α * ‖v‖ ^ 2) :
    IsAlphaSmoothOn f S α :=
  isAlphaSmoothOn_iff_nonneg_le.mpr ⟨fun _ _ ↦ hf.contDiffAt, hbdd⟩

/-- Monotonicity of `IsAlphaSmoothOn` in the domain (`T ⊆ S`) and constant (`α ≤ β`). -/
theorem IsAlphaSmoothOn.mono {f : F → ℝ} {S T : Set F} {α β : ℝ}
    (h : IsAlphaSmoothOn f S α) (hTS : T ⊆ S) (hαβ : α ≤ β) :
    IsAlphaSmoothOn f T β :=
  ⟨hasBoundedHessianOn_mono h.to_hasBoundedHessianOn hTS hαβ, fun x hx v ↦ h.2 x (hTS hx) v⟩

/-- Nonnegativity of the smoothness parameter `α` on a nonempty domain in a nontrivial space. -/
theorem IsAlphaSmoothOn.nonneg [Nontrivial F] {f : F → ℝ} {S : Set F} {α : ℝ}
    (h : IsAlphaSmoothOn f S α) (hS : S.Nonempty) : 0 ≤ α :=
  h.to_hasBoundedHessianOn.nonneg hS

/-- **Second-order convexity criterion:** an `α`-smooth function on a convex set `S` (not
necessarily open) is convex on `S`. -/
theorem IsAlphaSmoothOn.convexOn {f : F → ℝ} {S : Set F} {α : ℝ}
    (h : IsAlphaSmoothOn f S α) (hS : Convex ℝ S) : ConvexOn ℝ S f := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let γ : ℝ → F := fun t ↦ x + t • (y - x)
  let g : ℝ → ℝ := f ∘ γ
  let g' : ℝ → ℝ := fun t ↦ inner ℝ (y - x) (gradient f (γ t))
  let g'' : ℝ → ℝ := fun t ↦ inner ℝ (y - x) (fderiv ℝ (gradient f) (γ t) (y - x))
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
    hS.segment_subset hx hy ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
  have hγ_deriv : ∀ t, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hg₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hcomp := (h.to_hasBoundedHessianOn.differentiableAt
      (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    rw [← inner_gradient_left, real_inner_comm] at hcomp; exact hcomp
  have hg₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have hdgrad := (h.to_hasBoundedHessianOn.differentiableAt_gradient (hγ_mem t ht)).hasFDerivAt
    exact (innerSL ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t
      (hdgrad.comp_hasDerivAt t (hγ_deriv t))
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hg₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg₁ t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (hg₂ t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; dsimp [g'']; rw [real_inner_comm]
    exact h.2 (γ t) (hγ_mem t (Ioo_subset_Icc_self ht)) (y - x)
  have h01 := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have hγb : γ b = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    dsimp [γ]; rw [ha']; module
  have h0_eq : g 0 = f x := by simp [g, γ]
  have h1_eq : g 1 = f y := by simp [g, γ]
  have hb_eq : g (a * 0 + b * 1) = f (a • x + b • y) := by
    simp only [mul_zero, zero_add, mul_one, g, Function.comp_apply, hγb]
  simpa only [smul_eq_mul, h0_eq, h1_eq, hb_eq] using h01

end AlphaSmooth

/-! ### 4. Riemannian Bounded-Hessian Functions (`HasBoundedRiemannianHessianOn`) -/

section RiemannianBoundedHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A function `f : M → ℝ` on a `C²` Riemannian manifold `(M, I)` has `α`-bounded Riemannian
Hessian on `S : Set M` if `f` is `ContMDiffAt I 𝓘(ℝ) 2 f x` at every `x ∈ S` and
`-α * ‖v‖ ^ 2 ≤ TauCeti.Manifold.hessian I f x v v ≤ α * ‖v‖ ^ 2` for all `x ∈ S` and
`v : TangentSpace I x`. -/
def HasBoundedRiemannianHessianOn (f : M → ℝ) (S : Set M) (α : ℝ) : Prop :=
  (∀ x ∈ S, ContMDiffAt I 𝓘(ℝ) 2 f x) ∧
    ∀ x ∈ S, ∀ v : TangentSpace I x,
      -α * ‖v‖ ^ 2 ≤ TauCeti.Manifold.hessian I f x v v ∧
        TauCeti.Manifold.hessian I f x v v ≤ α * ‖v‖ ^ 2

/-- Definitional unfolding of `Optimization.HasBoundedRiemannianHessianOn`. -/
theorem hasBoundedRiemannianHessianOn_def (f : M → ℝ) (S : Set M) (α : ℝ) :
    HasBoundedRiemannianHessianOn I f S α =
      ((∀ x ∈ S, ContMDiffAt I 𝓘(ℝ) 2 f x) ∧
        ∀ x ∈ S, ∀ v : TangentSpace I x,
          -α * ‖v‖ ^ 2 ≤ TauCeti.Manifold.hessian I f x v v ∧
            TauCeti.Manifold.hessian I f x v v ≤ α * ‖v‖ ^ 2) := by
  rw [HasBoundedRiemannianHessianOn]

end RiemannianBoundedHessian

section RiemannianProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Characterization of `Optimization.HasBoundedRiemannianHessianOn`. -/
theorem hasBoundedRiemannianHessianOn_iff {f : M → ℝ} {S : Set M} {α : ℝ} :
    HasBoundedRiemannianHessianOn I f S α ↔
      (∀ x ∈ S, ContMDiffAt I 𝓘(ℝ) 2 f x) ∧
        ∀ x ∈ S, ∀ v : TangentSpace I x,
          -α * ‖v‖ ^ 2 ≤ TauCeti.Manifold.hessian I f x v v ∧
            TauCeti.Manifold.hessian I f x v v ≤ α * ‖v‖ ^ 2 :=
  Iff.rfl

/-- Characterization of `HasBoundedRiemannianHessianOn` via the absolute value of the
diagonal Hessian form `|TauCeti.Manifold.hessian I f x v v| ≤ α * ‖v‖ ^ 2`. -/
theorem hasBoundedRiemannianHessianOn_iff_abs_diag_le {f : M → ℝ} {S : Set M} {α : ℝ} :
    HasBoundedRiemannianHessianOn I f S α ↔
      (∀ x ∈ S, ContMDiffAt I 𝓘(ℝ) 2 f x) ∧
        ∀ x ∈ S, ∀ v : TangentSpace I x,
          |TauCeti.Manifold.hessian I f x v v| ≤ α * ‖v‖ ^ 2 := by
  rw [hasBoundedRiemannianHessianOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall_congr' fun v ↦ ?_
  rw [abs_le, neg_mul]

/-- Bilinear polarization characterization of `HasBoundedRiemannianHessianOn`: using symmetry
of the Levi–Civita Hessian (`TauCeti.Manifold.hessian_symm`), quadratic bounds are equivalent to
`|TauCeti.Manifold.hessian I f x u w| ≤ α * ‖u‖ * ‖w‖` for all `u, w : TangentSpace I x`. -/
theorem hasBoundedRiemannianHessianOn_iff_abs_le {f : M → ℝ} {S : Set M} {α : ℝ} :
    HasBoundedRiemannianHessianOn I f S α ↔
      (∀ x ∈ S, ContMDiffAt I 𝓘(ℝ) 2 f x) ∧
        ∀ x ∈ S, ∀ u w : TangentSpace I x,
          |TauCeti.Manifold.hessian I f x u w| ≤ α * ‖u‖ * ‖w‖ := by
  rw [hasBoundedRiemannianHessianOn_iff]
  refine and_congr_right fun hf ↦ forall₂_congr fun x hx ↦ ?_
  exact (bilin_abs_le_iff_diag
    (fun u₁ u₂ w ↦ TauCeti.Manifold.hessian_add_left I f x u₁ u₂ w)
    (fun c u w ↦ TauCeti.Manifold.hessian_smul_left I f x c u w)
    (fun u w₁ w₂ ↦ TauCeti.Manifold.hessian_add_right I f x u w₁ w₂)
    (fun c u w ↦ TauCeti.Manifold.hessian_smul_right I f x c u w)
    (fun u w ↦ TauCeti.Manifold.hessian_symm x (hf x hx) u w)).symm

/-- Monotonicity of `HasBoundedRiemannianHessianOn` in domain (`T ⊆ S`) and bound (`α ≤ β`). -/
theorem hasBoundedRiemannianHessianOn_mono {f : M → ℝ} {S T : Set M} {α β : ℝ}
    (h : HasBoundedRiemannianHessianOn I f S α) (hTS : T ⊆ S) (hαβ : α ≤ β) :
    HasBoundedRiemannianHessianOn I f T β := by
  refine ⟨fun x hx ↦ h.1 x (hTS hx), fun x hx v ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h.2 x (hTS hx) v
  have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg ‖v‖
  refine ⟨?_, hhi.trans (mul_le_mul_of_nonneg_right hαβ hv2)⟩
  calc -β * ‖v‖ ^ 2 ≤ -α * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (neg_le_neg hαβ) hv2
    _ ≤ TauCeti.Manifold.hessian I f x v v := hlo

/-- Nonnegativity of `α` for `HasBoundedRiemannianHessianOn` on a nonempty subset when the
model space `E` is nontrivial. -/
theorem HasBoundedRiemannianHessianOn.nonneg [Nontrivial E] {f : M → ℝ} {S : Set M} {α : ℝ}
    (h : HasBoundedRiemannianHessianOn I f S α) (hS : S.Nonempty) : 0 ≤ α := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let v : TangentSpace I x := (tangentSpaceCastModel I x).symm e
  have hv : v ≠ 0 := fun h0 ↦ he (by simpa [v] using congrArg (tangentSpaceCastModel I x) h0)
  obtain ⟨hlo, hhi⟩ := h.2 x hx v
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hle : -α * ‖v‖ ^ 2 ≤ α * ‖v‖ ^ 2 := hlo.trans hhi
  nlinarith

end RiemannianProps

/-- On a finite-dimensional real inner product space `F` equipped with its standard flat
Riemannian metric on `𝓘(ℝ, F)`, `HasBoundedRiemannianHessianOn 𝓘(ℝ, F) f S α` is equivalent
to `HasBoundedHessianOn f S α`. -/
theorem hasBoundedRiemannianHessianOn_modelSpace_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : F → ℝ} {S : Set F} {α : ℝ} :
    HasBoundedRiemannianHessianOn 𝓘(ℝ, F) f S α ↔ HasBoundedHessianOn f S α := by
  rw [hasBoundedRiemannianHessianOn_iff, hasBoundedHessianOn_iff]
  constructor
  · rintro ⟨hf, hbdd⟩
    have hf' : ∀ x ∈ S, ContDiffAt ℝ 2 f x := fun x hx ↦ contMDiffAt_iff_contDiffAt.mp (hf x hx)
    refine ⟨hf', fun x hx u ↦ ?_⟩
    have hgrad := (hf' x hx).hasFDerivAt_gradient.differentiableAt
    let v : TangentSpace 𝓘(ℝ, F) x := (NormedSpace.fromTangentSpace x).symm u
    have hhess : TauCeti.Manifold.hessian 𝓘(ℝ, F) f x v v =
        inner ℝ (fderiv ℝ (gradient f) x u) u := by
      rw [TauCeti.Manifold.hessian_eq_iteratedFDeriv_model_space hgrad v v,
        ← inner_fderiv_gradient_eq_iteratedFDeriv]; simp [v]
    have hnorm : ‖v‖ = ‖u‖ := by rw [norm_tangentSpace_vectorSpace]; simp [v]
    simpa [hhess, hnorm] using hbdd x hx v
  · rintro ⟨hf, hbdd⟩
    refine ⟨fun x hx ↦ contMDiffAt_iff_contDiffAt.mpr (hf x hx), fun x hx v ↦ ?_⟩
    have hgrad := (hf x hx).hasFDerivAt_gradient.differentiableAt
    have hhess : TauCeti.Manifold.hessian 𝓘(ℝ, F) f x v v =
        inner ℝ (fderiv ℝ (gradient f) x (NormedSpace.fromTangentSpace x v))
          (NormedSpace.fromTangentSpace x v) := by
      rw [TauCeti.Manifold.hessian_eq_iteratedFDeriv_model_space hgrad v v,
        ← inner_fderiv_gradient_eq_iteratedFDeriv]
    rw [hhess, norm_tangentSpace_vectorSpace]
    exact hbdd x hx (NormedSpace.fromTangentSpace x v)

/-! ### 5. Descent Lemma, Gradient Step Decrease, and Non-Convex GD Convergence -/

section DescentAndGD

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Quadratic upper bound (Descent Lemma) along a segment:** if `HasBoundedHessianOn f S α`
and `segment ℝ x y ⊆ S`, then `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2`. -/
theorem sub_le_inner_add_half_mul_norm_sq_of_hasBoundedHessianOn {f : F → ℝ} {S : Set F}
    {α : ℝ} (hf : HasBoundedHessianOn f S α) {x y : F} (hxy : segment ℝ x y ⊆ S) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + (α / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → F := fun t ↦ x + t • (y - x)
  let φ : ℝ → ℝ := fun t ↦
    (α / 2 * ‖y - x‖ ^ 2) * t ^ 2 + f x + inner ℝ (gradient f x) (y - x) * t - f (γ t)
  let φ' : ℝ → ℝ := fun t ↦
    (α * ‖y - x‖ ^ 2) * t + inner ℝ (gradient f x) (y - x) - inner ℝ (y - x) (gradient f (γ t))
  let φ'' : ℝ → ℝ := fun t ↦
    α * ‖y - x‖ ^ 2 - inner ℝ (y - x) (fderiv ℝ (gradient f) (γ t) (y - x))
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
    hxy ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
  have hγ_deriv : ∀ t, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hφ₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hpoly : HasDerivAt
        (fun s : ℝ ↦ (α / 2 * ‖y - x‖ ^ 2) * s ^ 2 + f x + inner ℝ (gradient f x) (y - x) * s)
        ((α * ‖y - x‖ ^ 2) * t + inner ℝ (gradient f x) (y - x)) t := by
      have h1 := ((hasDerivAt_pow 2 t).const_mul (α / 2 * ‖y - x‖ ^ 2)).add_const (f x)
      have h2 := (hasDerivAt_id t).const_mul (inner ℝ (gradient f x) (y - x))
      exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp; ring)
    have hfγ : HasDerivAt (fun s : ℝ ↦ f (γ s)) (inner ℝ (y - x) (gradient f (γ t))) t := by
      have hcomp := (hf.differentiableAt (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      rw [← inner_gradient_left, real_inner_comm] at hcomp; exact hcomp
    exact hpoly.sub hfγ
  have hφ₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have hlin : HasDerivAt
        (fun s : ℝ ↦ (α * ‖y - x‖ ^ 2) * s + inner ℝ (gradient f x) (y - x))
        (α * ‖y - x‖ ^ 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (α * ‖y - x‖ ^ 2)).add_const
        (inner ℝ (gradient f x) (y - x))
    have hgradγ : HasDerivAt (fun s : ℝ ↦ inner ℝ (y - x) (gradient f (γ s)))
        (inner ℝ (y - x) (fderiv ℝ (gradient f) (γ t) (y - x))) t :=
      (innerSL ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t
        ((hf.differentiableAt_gradient (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t))
    exact hlin.sub hgradγ
  have hφ'_mono : MonotoneOn φ' (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hφ₂ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ₂ t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have hle := (hf.2 (γ t) (hγ_mem t (interior_subset ht)) (y - x)).2
    rw [real_inner_comm] at hle; dsimp [φ'']; linarith
  have hφ'_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ' t := fun t ht ↦ by
    have h0 : φ' 0 = 0 := by simp [φ', γ]
    rw [← h0]; exact hφ'_mono (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hφ_mono : MonotoneOn φ (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hφ₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ₁ t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ hφ'_nonneg t (interior_subset ht)
  have h01 := hφ_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ, γ]
  have hφ1 : φ 1 = α / 2 * ‖y - x‖ ^ 2 + f x + inner ℝ (gradient f x) (y - x) - f y := by
    simp [φ, γ]
  rw [hφ0, hφ1] at h01; linarith

/-- **Quadratic upper bound on a convex set:** if `HasBoundedHessianOn f S α` and `Convex ℝ S`,
then for all `x, y ∈ S`, `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2`. -/
theorem HasBoundedHessianOn.sub_le_inner_add_half_mul_norm_sq_of_convex {f : F → ℝ} {S : Set F}
    {α : ℝ} (hf : HasBoundedHessianOn f S α) (hS : Convex ℝ S) {x y : F}
    (hx : x ∈ S) (hy : y ∈ S) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + (α / 2) * ‖y - x‖ ^ 2 :=
  sub_le_inner_add_half_mul_norm_sq_of_hasBoundedHessianOn hf (hS.segment_subset hx hy)

/-- **Global quadratic upper bound (Descent Lemma):** if `HasBoundedHessianOn f Set.univ α`,
then for all `x, y : F`, `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2`. -/
theorem sub_le_inner_add_half_mul_norm_sq_of_hasBoundedHessian {f : F → ℝ} {α : ℝ}
    (hf : HasBoundedHessianOn f Set.univ α) (x y : F) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + (α / 2) * ‖y - x‖ ^ 2 :=
  sub_le_inner_add_half_mul_norm_sq_of_hasBoundedHessianOn hf (subset_univ _)

/-- **Two-sided quadratic smoothness sandwich along a segment.** -/
theorem abs_sub_sub_inner_le_of_hasBoundedHessianOn {f : F → ℝ} {S : Set F} {α : ℝ}
    (hf : HasBoundedHessianOn f S α) {x y : F} (hxy : segment ℝ x y ⊆ S) :
    |f y - f x - inner ℝ (gradient f x) (y - x)| ≤ (α / 2) * ‖y - x‖ ^ 2 := by
  refine abs_le.mpr
    ⟨?_, by linarith [sub_le_inner_add_half_mul_norm_sq_of_hasBoundedHessianOn hf hxy]⟩
  have hneg := sub_le_inner_add_half_mul_norm_sq_of_hasBoundedHessianOn hf.neg hxy
  have hgrad : gradient (-f) x = -gradient f x := TauCeti.gradient_neg
  simp only [Pi.neg_apply, hgrad, inner_neg_left] at hneg; linarith

/-- **Global two-sided quadratic smoothness sandwich.** -/
theorem abs_sub_sub_inner_le_of_hasBoundedHessian {f : F → ℝ} {α : ℝ}
    (hf : HasBoundedHessianOn f Set.univ α) (x y : F) :
    |f y - f x - inner ℝ (gradient f x) (y - x)| ≤ (α / 2) * ‖y - x‖ ^ 2 :=
  abs_sub_sub_inner_le_of_hasBoundedHessianOn hf (subset_univ _)

/-- **Single-step gradient descent decrease along a segment:** for `0 < α`, if
`HasBoundedHessianOn f S α` and `segment ℝ x (x - α⁻¹ • gradient f x) ⊆ S`, then
`(1 / (2 * α)) * ‖gradient f x‖ ^ 2 ≤ f x - f (x - α⁻¹ • gradient f x)`. -/
theorem sub_sub_ge_div_two_mul_norm_sq_of_hasBoundedHessianOn {f : F → ℝ} {S : Set F}
    {α : ℝ} (hf : HasBoundedHessianOn f S α) (hα : 0 < α) {x : F}
    (hseg : segment ℝ x (x - α⁻¹ • gradient f x) ⊆ S) :
    (1 / (2 * α)) * ‖gradient f x‖ ^ 2 ≤ f x - f (x - α⁻¹ • gradient f x) := by
  set y : F := x - α⁻¹ • gradient f x
  have hdesc := sub_le_inner_add_half_mul_norm_sq_of_hasBoundedHessianOn hf hseg
  have hyx : y - x = -(α⁻¹ • gradient f x) := by dsimp [y]; abel
  have hin : inner ℝ (gradient f x) (y - x) = -α⁻¹ * ‖gradient f x‖ ^ 2 := by
    rw [hyx, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm : ‖y - x‖ ^ 2 = (α⁻¹) ^ 2 * ‖gradient f x‖ ^ 2 := by
    rw [hyx, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), mul_pow]
  rw [hin, hnorm] at hdesc
  have hα0 : α ≠ 0 := hα.ne'
  have halg : -α⁻¹ * ‖gradient f x‖ ^ 2 + (α / 2) * ((α⁻¹) ^ 2 * ‖gradient f x‖ ^ 2) =
      -((1 / (2 * α)) * ‖gradient f x‖ ^ 2) := by field_simp; ring
  linarith

/-- **Global single-step gradient descent decrease:** for `0 < α` and
`HasBoundedHessianOn f Set.univ α`,
`(1 / (2 * α)) * ‖gradient f x‖ ^ 2 ≤ f x - f (x - α⁻¹ • gradient f x)`. -/
theorem sub_sub_ge_div_two_mul_norm_sq_of_hasBoundedHessian {f : F → ℝ} {α : ℝ}
    (hf : HasBoundedHessianOn f Set.univ α) (hα : 0 < α) (x : F) :
    (1 / (2 * α)) * ‖gradient f x‖ ^ 2 ≤ f x - f (x - α⁻¹ • gradient f x) :=
  sub_sub_ge_div_two_mul_norm_sq_of_hasBoundedHessianOn hf hα (subset_univ _)

/-- **Non-convex gradient descent convergence along segments in `S` (squared-norm form):**
under `HasBoundedHessianOn f S α` with `0 < α`, `fStar ≤ f x` on `S`, and gradient descent
iterates `xSeq (k + 1) = xSeq k - α⁻¹ • gradient f (xSeq k)` whose segments remain in `S`, for
every `t : ℕ` there exists `k ≤ t` with
`‖gradient f (xSeq k)‖ ^ 2 ≤ 2 * α * (f (xSeq 0) - fStar) / (t + 1)`. -/
theorem min_norm_gradient_sq_le_of_hasBoundedHessianOn {f : F → ℝ} {S : Set F} {α fStar : ℝ}
    (hf : HasBoundedHessianOn f S α) (hα : 0 < α) {xSeq : ℕ → F} (t : ℕ)
    (hbound : ∀ x ∈ S, fStar ≤ f x)
    (hseg : ∀ k ≤ t, segment ℝ (xSeq k) (xSeq (k + 1)) ⊆ S)
    (hstep : ∀ k ≤ t, xSeq (k + 1) = xSeq k - α⁻¹ • gradient f (xSeq k)) :
    ∃ k ≤ t, ‖gradient f (xSeq k)‖ ^ 2 ≤ 2 * α * (f (xSeq 0) - fStar) / (t + 1) := by
  have hsum_step : ∑ k ∈ Finset.range (t + 1), (1 / (2 * α)) * ‖gradient f (xSeq k)‖ ^ 2 ≤
      ∑ k ∈ Finset.range (t + 1), (f (xSeq k) - f (xSeq (k + 1))) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hstep k hkt]
    exact sub_sub_ge_div_two_mul_norm_sq_of_hasBoundedHessianOn hf hα
      (by simpa [hstep k hkt] using hseg k hkt)
  have htele : ∑ k ∈ Finset.range (t + 1), (f (xSeq k) - f (xSeq (k + 1))) =
      f (xSeq 0) - f (xSeq (t + 1)) := by
    simpa using Finset.sum_range_sub' (fun k ↦ f (xSeq k)) (t + 1)
  have hsum_le : (1 / (2 * α)) * ∑ k ∈ Finset.range (t + 1), ‖gradient f (xSeq k)‖ ^ 2 ≤
      f (xSeq 0) - fStar := by
    rw [Finset.mul_sum]
    exact hsum_step.trans (htele ▸ sub_le_sub_left
      (hbound _ (hseg t le_rfl (right_mem_segment _ _ _))) _)
  have hsum_sq : ∑ k ∈ Finset.range (t + 1), ‖gradient f (xSeq k)‖ ^ 2 ≤
      2 * α * (f (xSeq 0) - fStar) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * α)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * α ≠ 0), one_mul] at hmul
  by_contra! hgt
  have hsum_gt : ∑ _k ∈ Finset.range (t + 1), (2 * α * (f (xSeq 0) - fStar) / (t + 1)) <
      ∑ k ∈ Finset.range (t + 1), ‖gradient f (xSeq k)‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
      fun k hk ↦ hgt k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by positivity)] at hsum_gt
  linarith

/-- **Global non-convex gradient descent convergence (squared-norm form):** if
`HasBoundedHessianOn f Set.univ α` with `0 < α`, `∀ x, fStar ≤ f x`, and
`xSeq (k + 1) = xSeq k - α⁻¹ • gradient f (xSeq k)`, then for every `t : ℕ` there exists
`k ≤ t` with `‖gradient f (xSeq k)‖ ^ 2 ≤ 2 * α * (f (xSeq 0) - fStar) / (t + 1)`. -/
theorem min_norm_gradient_sq_le_of_hasBoundedHessian {f : F → ℝ} {α fStar : ℝ}
    (hf : HasBoundedHessianOn f Set.univ α) (hα : 0 < α) {xSeq : ℕ → F}
    (hbound : ∀ x, fStar ≤ f x)
    (hstep : ∀ k, xSeq (k + 1) = xSeq k - α⁻¹ • gradient f (xSeq k)) (t : ℕ) :
    ∃ k ≤ t, ‖gradient f (xSeq k)‖ ^ 2 ≤ 2 * α * (f (xSeq 0) - fStar) / (t + 1) :=
  min_norm_gradient_sq_le_of_hasBoundedHessianOn hf hα t (fun x _ ↦ hbound x)
    (fun _ _ ↦ subset_univ _) (fun k _ ↦ hstep k)

/-- **Non-convex gradient descent convergence along segments in `S` (norm form):**
under the hypotheses of `min_norm_gradient_sq_le_of_hasBoundedHessianOn`, for every `t : ℕ`
there exists `k ≤ t` with
`‖gradient f (xSeq k)‖ ≤ Real.sqrt (2 * α * (f (xSeq 0) - fStar) / (t + 1))`. -/
theorem min_norm_gradient_le_sqrt_of_hasBoundedHessianOn {f : F → ℝ} {S : Set F} {α fStar : ℝ}
    (hf : HasBoundedHessianOn f S α) (hα : 0 < α) {xSeq : ℕ → F} (t : ℕ)
    (hbound : ∀ x ∈ S, fStar ≤ f x)
    (hseg : ∀ k ≤ t, segment ℝ (xSeq k) (xSeq (k + 1)) ⊆ S)
    (hstep : ∀ k ≤ t, xSeq (k + 1) = xSeq k - α⁻¹ • gradient f (xSeq k)) :
    ∃ k ≤ t,
      ‖gradient f (xSeq k)‖ ≤ Real.sqrt (2 * α * (f (xSeq 0) - fStar) / (t + 1)) := by
  obtain ⟨k, hkt, hk⟩ := min_norm_gradient_sq_le_of_hasBoundedHessianOn hf hα t hbound hseg hstep
  exact ⟨k, hkt, by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hk⟩

/-- **Global non-convex gradient descent convergence (norm form):** for
`HasBoundedHessianOn f Set.univ α` with `0 < α`, `∀ x, fStar ≤ f x`, and
`xSeq (k + 1) = xSeq k - α⁻¹ • gradient f (xSeq k)`, for every `t : ℕ` there exists `k ≤ t`
with `‖gradient f (xSeq k)‖ ≤ Real.sqrt (2 * α * (f (xSeq 0) - fStar) / (t + 1))`. -/
theorem min_norm_gradient_le_sqrt_of_hasBoundedHessian {f : F → ℝ} {α fStar : ℝ}
    (hf : HasBoundedHessianOn f Set.univ α) (hα : 0 < α) {xSeq : ℕ → F}
    (hbound : ∀ x, fStar ≤ f x)
    (hstep : ∀ k, xSeq (k + 1) = xSeq k - α⁻¹ • gradient f (xSeq k)) (t : ℕ) :
    ∃ k ≤ t,
      ‖gradient f (xSeq k)‖ ≤ Real.sqrt (2 * α * (f (xSeq 0) - fStar) / (t + 1)) :=
  min_norm_gradient_le_sqrt_of_hasBoundedHessianOn hf hα t (fun x _ ↦ hbound x)
    (fun _ _ ↦ subset_univ _) (fun k _ ↦ hstep k)

end DescentAndGD

/-! ### 6. Quadratic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma inner_fderiv_gradient_half_mul_norm_sq (α : ℝ) (x v : F) :
    inner ℝ (fderiv ℝ (gradient fun y : F ↦ (α / 2) * ‖y‖ ^ 2) x v) v = α * ‖v‖ ^ 2 := by
  have hgrad : gradient (fun y : F ↦ (α / 2) * ‖y‖ ^ 2) =
      ⇑(α • ContinuousLinearMap.id ℝ F) := by
    funext y; simpa [smul_apply] using TauCeti.gradient_mul_norm_sq_add (E := F) α 0 y
  rw [hgrad, (α • ContinuousLinearMap.id ℝ F).hasFDerivAt.fderiv]
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

/-- **Non-vacuity witness:** for `0 ≤ α`, the quadratic `x ↦ (α / 2) * ‖x‖ ^ 2` has
`α`-bounded Hessian on any subset `S : Set F`. -/
theorem hasBoundedHessianOn_half_mul_norm_sq {α : ℝ} (hα : 0 ≤ α) (S : Set F) :
    HasBoundedHessianOn (fun x : F ↦ (α / 2) * ‖x‖ ^ 2) S α := by
  refine HasBoundedHessianOn.of_contDiff
    (contDiff_const.mul (contDiff_norm_sq ℝ (E := F) (n := 2))) fun _ _ v ↦ ?_
  rw [inner_fderiv_gradient_half_mul_norm_sq]
  have h0 : 0 ≤ α * ‖v‖ ^ 2 := mul_nonneg hα (sq_nonneg _); exact ⟨by linarith, le_rfl⟩

/-- **Convex `α`-smoothness witness:** for `0 ≤ α`, the quadratic `x ↦ (α / 2) * ‖x‖ ^ 2` is
`α`-smooth on any subset `S : Set F`. -/
theorem isAlphaSmoothOn_half_mul_norm_sq {α : ℝ} (hα : 0 ≤ α) (S : Set F) :
    IsAlphaSmoothOn (fun x : F ↦ (α / 2) * ‖x‖ ^ 2) S α := by
  refine ⟨hasBoundedHessianOn_half_mul_norm_sq hα S, fun _ _ v ↦ ?_⟩
  rw [inner_fderiv_gradient_half_mul_norm_sq]; exact mul_nonneg hα (sq_nonneg _)

/-- **Riemannian bounded-Hessian witness:** on a finite-dimensional real inner product space `E`
with its standard flat metric, `x ↦ (α / 2) * ‖x‖ ^ 2` has `α`-bounded Riemannian Hessian on
every subset `S : Set E` for `0 ≤ α`. -/
theorem hasBoundedRiemannianHessianOn_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 ≤ α) (S : Set E) :
    HasBoundedRiemannianHessianOn 𝓘(ℝ, E) (fun x : E ↦ (α / 2) * ‖x‖ ^ 2) S α :=
  hasBoundedRiemannianHessianOn_modelSpace_iff.mpr (hasBoundedHessianOn_half_mul_norm_sq hα S)

/-- **Sharpness witness:** on a nontrivial space `F` and nonempty subset `S : Set F`, the
quadratic `x ↦ (α / 2) * ‖x‖ ^ 2` does not have `β`-bounded Hessian on `S` for any `β < α`. -/
theorem not_hasBoundedHessianOn_half_mul_norm_sq_of_lt [Nontrivial F] {α β : ℝ}
    (hβα : β < α) {S : Set F} (hS : S.Nonempty) :
    ¬ HasBoundedHessianOn (fun x : F ↦ (α / 2) * ‖x‖ ^ 2) S β := by
  intro h; obtain ⟨x, hx⟩ := hS; obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hle := (h.2 x hx v).2; rw [inner_fderiv_gradient_half_mul_norm_sq] at hle
  have : α ≤ β := le_of_mul_le_mul_right hle hv2; linarith

/-- **Descent-step sharpness witness:** for `0 < α`, the quadratic `f x = (α / 2) * ‖x‖ ^ 2`
achieves exact equality in the gradient-descent step decrease inequality. -/
theorem sub_sub_eq_div_two_mul_norm_sq_half_mul_norm_sq {α : ℝ} (hα : 0 < α) (x : F) :
    let f : F → ℝ := fun y ↦ (α / 2) * ‖y‖ ^ 2
    f x - f (x - α⁻¹ • gradient f x) = (1 / (2 * α)) * ‖gradient f x‖ ^ 2 := by
  intro f
  have hgrad : gradient f x = α • x := by
    simpa [f] using TauCeti.gradient_mul_norm_sq_add (E := F) α 0 x
  have hstep : x - α⁻¹ • gradient f x = 0 := by
    rw [hgrad, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, sub_self]
  rw [hstep, hgrad]; dsimp [f]
  rw [norm_zero, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
  have hα0 : α ≠ 0 := hα.ne'; field_simp; ring

end Witnesses

end Optimization
