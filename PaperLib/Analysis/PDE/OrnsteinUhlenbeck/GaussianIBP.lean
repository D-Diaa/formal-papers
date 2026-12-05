/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.Basic
public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.ShiftedGaussianNorm
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Ornstein–Uhlenbeck Drift Operator, Gaussian Integration by Parts, and Shifted Gaussian Norms

Differential, spectral, and shifted-norm calculus for the normalized Gaussian weight
`ρ(y) = (4π)^{-n/2} exp(-‖y‖² / 4)` (`TauCeti.PDE.ouGaussian n`) on `EuclideanSpace ℝ (Fin n)`,
proved under standard Lean axioms:

* **Operators**: `ornsteinUhlenbeckDriftOp u y = Δ u y - (1 / 2) * ⟪y, ∇ u y⟫_ℝ` and
  `ornsteinUhlenbeckShiftOp u y = ornsteinUhlenbeckDriftOp u y + u y`, with linearity and
  orthogonal invariance under `LinearIsometryEquiv`.
* **Gaussian integration by parts**: `HasModerateGaussianGrowth`, closure laws, integrability
  against `ouGaussian n`, and `∫ (ornsteinUhlenbeckDriftOp u) v ρ = -∫ ⟪∇u, ∇v⟫_ℝ ρ`, yielding
  the self-energy identity and `L^2_ρ` symmetry of `ornsteinUhlenbeckShiftOp`.
* **Rescaled Hermite eigenfunctions**: `rescaledHermite`, `rescaledHermite_eq_hermiteℝ`, the 1D
  Hermite ODE, `mvRescaledHermite`, `ornsteinUhlenbeckShiftOp_mvRescaledHermite`, `L^2_ρ`
  orthogonality `integral_mvRescaledHermite_mul_eq_zero_of_ne`, and squared-norm positivity.
* **Shifted Gaussian norms `L^{q, r}_ρ`**: `shiftedGaussianNorm`, radius-zero reduction,
  monotonicity, `L^∞` bounds, action on constants, and `continuousOn_shiftedGaussianNorm_two`.

## Main declarations

* `MeasureTheory.ornsteinUhlenbeckDriftOp`, `MeasureTheory.ornsteinUhlenbeckShiftOp`.
* `MeasureTheory.HasModerateGaussianGrowth`,
  `MeasureTheory.integral_ornsteinUhlenbeckDriftOp_mul_ouGaussian`,
  `MeasureTheory.integral_ornsteinUhlenbeckDriftOp_self_mul_ouGaussian`,
  `MeasureTheory.integral_ornsteinUhlenbeckShiftOp_symm`.
* `MeasureTheory.rescaledHermite`, `MeasureTheory.rescaledHermite_eq_hermiteℝ`,
  `MeasureTheory.mvRescaledHermite`, `MeasureTheory.ornsteinUhlenbeckShiftOp_mvRescaledHermite`,
  `MeasureTheory.integral_mvRescaledHermite_mul_eq_zero_of_ne`,
  `MeasureTheory.integral_mvRescaledHermite_sq_pos`.
* `MeasureTheory.shiftedGaussianNorm_zero_radius` (bridging
  `PaperLib.MeasureTheory.shiftedGaussianNorm` from
  `PaperLib.Analysis.PDE.OrnsteinUhlenbeck.ShiftedGaussianNorm` to `TauCeti.PDE.ouGaussian`).
-/

public section

namespace MeasureTheory

open InnerProductSpace Laplacian ProbabilityTheory Real
open scoped ENNReal Gradient Nat NNReal RealInnerProductSpace Topology

/-! ### Part 1: Ornstein–Uhlenbeck Drift and Shifted Operators -/

section Operators

/-- The Ornstein–Uhlenbeck drift operator `ℒ₀ u(y) = Δ u(y) - (1 / 2) ⟪y, ∇ u(y)⟫_ℝ` on `ℝ^n`. -/
noncomputable def ornsteinUhlenbeckDriftOp {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Δ u y - (1 / 2 : ℝ) * ⟪y, ∇ u y⟫_ℝ

/-- Unapplied defining equation for `ornsteinUhlenbeckDriftOp`. -/
theorem ornsteinUhlenbeckDriftOp_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    ornsteinUhlenbeckDriftOp u = fun y ↦ Δ u y - (1 / 2 : ℝ) * ⟪y, ∇ u y⟫_ℝ := by rfl

@[simp]
theorem ornsteinUhlenbeckDriftOp_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckDriftOp u y = Δ u y - (1 / 2 : ℝ) * ⟪y, ∇ u y⟫_ℝ := by rfl

/-- `ornsteinUhlenbeckDriftOp` vanishes on constant functions. -/
theorem ornsteinUhlenbeckDriftOp_const {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckDriftOp (fun _ ↦ c) y = 0 := by
  simp [ornsteinUhlenbeckDriftOp_apply, InnerProductSpace.laplacian_const, gradient_fun_const]

/-- Additivity of `ornsteinUhlenbeckDriftOp` on `C^2` functions at a point. -/
theorem ornsteinUhlenbeckDriftOp_add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) :
    ornsteinUhlenbeckDriftOp (u + v) y =
      ornsteinUhlenbeckDriftOp u y + ornsteinUhlenbeckDriftOp v y := by
  simp only [ornsteinUhlenbeckDriftOp_apply, hu.laplacian_add hv,
    TauCeti.gradient_add (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide)),
    inner_add_right]
  ring

/-- Negation invariance of `ornsteinUhlenbeckDriftOp`. -/
theorem ornsteinUhlenbeckDriftOp_neg {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckDriftOp (-u) y = -ornsteinUhlenbeckDriftOp u y := by
  simp only [ornsteinUhlenbeckDriftOp_apply, InnerProductSpace.laplacian_neg, Pi.neg_apply,
    TauCeti.gradient_neg, inner_neg_right]
  ring

/-- Subtraction linearity of `ornsteinUhlenbeckDriftOp` on `C^2` functions at a point. -/
theorem ornsteinUhlenbeckDriftOp_sub {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) :
    ornsteinUhlenbeckDriftOp (u - v) y =
      ornsteinUhlenbeckDriftOp u y - ornsteinUhlenbeckDriftOp v y := by
  simp only [ornsteinUhlenbeckDriftOp_apply, hu.laplacian_sub hv,
    TauCeti.gradient_sub (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide)),
    inner_sub_right]
  ring

/-- Scalar homogeneity of `ornsteinUhlenbeckDriftOp`. -/
theorem ornsteinUhlenbeckDriftOp_const_mul {n : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckDriftOp (fun z ↦ c * u z) y = c * ornsteinUhlenbeckDriftOp u y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := (c * ·), invFun := (c⁻¹ * ·)
        left_inv := inv_mul_cancel_left₀ hc, right_inv := mul_inv_cancel_left₀ hc
        map_add' := mul_add c, map_smul' := fun r x ↦ by simp [smul_eq_mul, mul_left_comm]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hlap : Δ (fun z ↦ c * u z) y = c * Δ u y :=
      congr_fun (InnerProductSpace.laplacian_CLE_comp_left (l := e) (f := u)) y
    have hgrad : ∇ (fun z ↦ c * u z) y = c • ∇ u y := by
      change ∇ (c • u) y = _; rw [TauCeti.gradient_const_smul, RCLike.conj_to_real]
    simp only [ornsteinUhlenbeckDriftOp_apply, hlap, hgrad, real_inner_smul_right]; ring

/-- Orthogonal covariance of `ornsteinUhlenbeckDriftOp` under any linear isometry equivalence. -/
theorem ornsteinUhlenbeckDriftOp_comp_linearIsometryEquiv {n : ℕ}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckDriftOp (u ∘ R) y = ornsteinUhlenbeckDriftOp u (R y) := by
  have hlap : Δ (u ∘ R) y = Δ u (R y) :=
    congr_fun (TauCeti.laplacian_comp_linearIsometryEquiv_right R u) y
  have hgrad : ∇ (u ∘ R) y = R.symm (∇ u (R y)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right R u y
  simp only [ornsteinUhlenbeckDriftOp_apply, hlap, hgrad,
    ← R.inner_map_map y (R.symm (∇ u (R y))), R.apply_symm_apply]

/-- The shifted Ornstein–Uhlenbeck operator `ℒ u(y) = Δ u(y) - (1 / 2) ⟪y, ∇ u(y)⟫_ℝ + u(y)`. -/
noncomputable def ornsteinUhlenbeckShiftOp {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ornsteinUhlenbeckDriftOp u y + u y

/-- Unapplied defining equation for `ornsteinUhlenbeckShiftOp`. -/
theorem ornsteinUhlenbeckShiftOp_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    ornsteinUhlenbeckShiftOp u = fun y ↦ ornsteinUhlenbeckDriftOp u y + u y := by rfl

@[simp]
theorem ornsteinUhlenbeckShiftOp_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckShiftOp u y = ornsteinUhlenbeckDriftOp u y + u y := by rfl

/-- `ornsteinUhlenbeckShiftOp` fixes constant functions (`λ₀ = 1` eigenvalue on constants). -/
theorem ornsteinUhlenbeckShiftOp_const {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckShiftOp (fun _ ↦ c) y = c := by simp [ornsteinUhlenbeckShiftOp_apply]

/-- Additivity of `ornsteinUhlenbeckShiftOp` on `C^2` functions at a point. -/
theorem ornsteinUhlenbeckShiftOp_add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) :
    ornsteinUhlenbeckShiftOp (u + v) y =
      ornsteinUhlenbeckShiftOp u y + ornsteinUhlenbeckShiftOp v y := by
  simp only [ornsteinUhlenbeckShiftOp_apply, ornsteinUhlenbeckDriftOp_add hu hv, Pi.add_apply]
  ring

/-- Subtraction linearity of `ornsteinUhlenbeckShiftOp` on `C^2` functions at a point. -/
theorem ornsteinUhlenbeckShiftOp_sub {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) :
    ornsteinUhlenbeckShiftOp (u - v) y =
      ornsteinUhlenbeckShiftOp u y - ornsteinUhlenbeckShiftOp v y := by
  simp only [ornsteinUhlenbeckShiftOp_apply, ornsteinUhlenbeckDriftOp_sub hu hv, Pi.sub_apply]
  ring

/-- Scalar homogeneity of `ornsteinUhlenbeckShiftOp`. -/
theorem ornsteinUhlenbeckShiftOp_const_mul {n : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckShiftOp (fun z ↦ c * u z) y = c * ornsteinUhlenbeckShiftOp u y := by
  simp only [ornsteinUhlenbeckShiftOp_apply, ornsteinUhlenbeckDriftOp_const_mul]; ring

/-- Orthogonal covariance of `ornsteinUhlenbeckShiftOp` under any linear isometry equivalence. -/
theorem ornsteinUhlenbeckShiftOp_comp_linearIsometryEquiv {n : ℕ}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckShiftOp (u ∘ R) y = ornsteinUhlenbeckShiftOp u (R y) := by
  simp only [ornsteinUhlenbeckShiftOp_apply, ornsteinUhlenbeckDriftOp_comp_linearIsometryEquiv,
    Function.comp_apply]

end Operators

/-! ### Part 2: Moderate Polynomial Growth and Multidimensional Gaussian IBP -/

section ModerateGrowthAndIBP

/-- Moderate (at most polynomial) growth on `ℝ^n`: `|f(y)| ≤ C (1 + ‖y‖^k)` for some `C > 0`
and `k : ℕ`. -/
def HasModerateGaussianGrowth {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ C > 0, ∃ k : ℕ, ∀ y : EuclideanSpace ℝ (Fin n), |f y| ≤ C * (1 + ‖y‖ ^ k)

@[simp]
theorem hasModerateGaussianGrowth_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasModerateGaussianGrowth f ↔
      ∃ C > 0, ∃ k : ℕ, ∀ y : EuclideanSpace ℝ (Fin n), |f y| ≤ C * (1 + ‖y‖ ^ k) := Iff.rfl

private theorem one_add_pow_le_two_mul_one_add_pow {t : ℝ} (ht : 0 ≤ t) {j k : ℕ} (hjk : j ≤ k) :
    1 + t ^ j ≤ 2 * (1 + t ^ k) := by
  have hk : 0 ≤ t ^ k := pow_nonneg ht k
  rcases le_or_gt t 1 with ht1 | ht1
  · linarith [pow_le_one₀ ht ht1 (n := j)]
  · linarith [pow_le_pow_right₀ ht1.le hjk]

/-- Pointwise domination transfers `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.mono {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasModerateGaussianGrowth g) (hle : ∀ y, |f y| ≤ |g y|) :
    HasModerateGaussianGrowth f := by
  rcases hg with ⟨C, hC, k, hk⟩; exact ⟨C, hC, k, fun y ↦ (hle y).trans (hk y)⟩

/-- Any uniformly bounded function satisfies `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.of_bdd {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∃ M, ∀ y, |f y| ≤ M) : HasModerateGaussianGrowth f := by
  rcases h with ⟨M, hM⟩; refine ⟨max M 0 + 1, by positivity, 0, fun y ↦ ?_⟩
  simp only [pow_zero]; linarith [hM y, le_max_left M 0, le_max_right M 0]

/-- Constant functions satisfy `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.const {n : ℕ} (c : ℝ) :
    HasModerateGaussianGrowth (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
  .of_bdd ⟨|c|, fun _ ↦ le_rfl⟩

/-- The Euclidean norm `y ↦ ‖y‖` satisfies `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.norm {n : ℕ} :
    HasModerateGaussianGrowth (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) :=
  ⟨1, one_pos, 1, fun y ↦ by rw [abs_of_nonneg (norm_nonneg y), pow_one, one_mul]; linarith⟩

/-- Negation preserves `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasModerateGaussianGrowth f) : HasModerateGaussianGrowth (-f) := hf.mono fun _ ↦ by simp

/-- Absolute value preserves `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.abs {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasModerateGaussianGrowth f) : HasModerateGaussianGrowth (fun y ↦ |f y|) :=
  hf.mono fun _ ↦ by simp

/-- Sums preserve `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasModerateGaussianGrowth f) (hg : HasModerateGaussianGrowth g) :
    HasModerateGaussianGrowth (fun y ↦ f y + g y) := by
  rcases hf with ⟨C₁, hC₁, k₁, hk₁⟩; rcases hg with ⟨C₂, hC₂, k₂, hk₂⟩
  refine ⟨2 * (C₁ + C₂), by positivity, max k₁ k₂, fun y ↦ ?_⟩
  have h1 := one_add_pow_le_two_mul_one_add_pow (norm_nonneg y) (le_max_left k₁ k₂)
  have h2 := one_add_pow_le_two_mul_one_add_pow (norm_nonneg y) (le_max_right k₁ k₂)
  exact ((abs_add_le _ _).trans (add_le_add (hk₁ y) (hk₂ y))).trans
    ((add_le_add (mul_le_mul_of_nonneg_left h1 hC₁.le)
      (mul_le_mul_of_nonneg_left h2 hC₂.le)).trans_eq (by ring))

/-- Differences preserve `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasModerateGaussianGrowth f) (hg : HasModerateGaussianGrowth g) :
    HasModerateGaussianGrowth (fun y ↦ f y - g y) := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.const_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasModerateGaussianGrowth f) (c : ℝ) : HasModerateGaussianGrowth (fun y ↦ c * f y) := by
  rcases hf with ⟨C, hC, k, hk⟩; refine ⟨(|c| + 1) * C, by positivity, k, fun y ↦ ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul (by linarith) (hk y) (abs_nonneg _) (by positivity)

/-- Products preserve `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasModerateGaussianGrowth f) (hg : HasModerateGaussianGrowth g) :
    HasModerateGaussianGrowth (fun y ↦ f y * g y) := by
  rcases hf with ⟨C₁, hC₁, k₁, hk₁⟩; rcases hg with ⟨C₂, hC₂, k₂, hk₂⟩
  refine ⟨5 * C₁ * C₂, by positivity, k₁ + k₂, fun y ↦ ?_⟩
  have h1 := one_add_pow_le_two_mul_one_add_pow (norm_nonneg y) (Nat.le_add_right k₁ k₂)
  have h2 := one_add_pow_le_two_mul_one_add_pow (norm_nonneg y) (Nat.le_add_left k₂ k₁)
  rw [abs_mul]
  calc |f y| * |g y| ≤ (C₁ * (1 + ‖y‖ ^ k₁)) * (C₂ * (1 + ‖y‖ ^ k₂)) :=
        mul_le_mul (hk₁ y) (hk₂ y) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + ‖y‖ ^ k₁) + (1 + ‖y‖ ^ k₂) + ‖y‖ ^ (k₁ + k₂) - 1) := by rw [pow_add]; ring
    _ ≤ C₁ * C₂ * (5 * (1 + ‖y‖ ^ (k₁ + k₂))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 5 * C₁ * C₂ * (1 + ‖y‖ ^ (k₁ + k₂)) := by ring

/-- Natural powers preserve `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.pow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasModerateGaussianGrowth f) (m : ℕ) : HasModerateGaussianGrowth (fun y ↦ f y ^ m) := by
  induction m with
  | zero => simpa using HasModerateGaussianGrowth.const 1
  | succ m ih => simpa [pow_succ] using ih.mul hf

/-- Finite sums preserve `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, HasModerateGaussianGrowth (f i)) :
    HasModerateGaussianGrowth (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasModerateGaussianGrowth.const 0
  | @insert a s ha ih =>
      simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite products preserve `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, HasModerateGaussianGrowth (f i)) :
    HasModerateGaussianGrowth (fun y ↦ ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasModerateGaussianGrowth.const 1
  | @insert a s ha ih =>
      simpa [Finset.prod_insert ha] using (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Real power `y ↦ |f y| ^ q` (`q ≥ 0`) preserves `HasModerateGaussianGrowth`. -/
theorem HasModerateGaussianGrowth.rpow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasModerateGaussianGrowth f) {q : ℝ} (hq : 0 ≤ q) :
    HasModerateGaussianGrowth (fun y ↦ |f y| ^ q) := by
  let m : ℕ := ⌈q⌉₊
  refine ((HasModerateGaussianGrowth.const 1).add (hf.abs.pow m)).mono fun y ↦ ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |f y| ^ m)]
  rcases le_or_gt |f y| 1 with hy | hy
  · linarith [Real.rpow_le_one (abs_nonneg _) hy hq, pow_nonneg (abs_nonneg (f y)) m]
  · have hlem := Real.rpow_le_rpow_of_exponent_le hy.le (Nat.le_ceil q)
    rw [Real.rpow_natCast] at hlem; linarith

private theorem pow_le_const_mul_exp_sq_div_eight (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k ≤ (1 + (8 * ((k : ℝ) + 1)) ^ k) * Real.exp (t ^ 2 / 8) := by
  have hbase : t ^ 2 / (8 * ((k : ℝ) + 1)) ≤ Real.exp (t ^ 2 / (8 * ((k : ℝ) + 1))) := by
    linarith [Real.add_one_le_exp (t ^ 2 / (8 * ((k : ℝ) + 1)))]
  have hpow : (t ^ 2 / (8 * ((k : ℝ) + 1))) ^ k ≤ Real.exp (t ^ 2 / 8) := by
    refine (pow_le_pow_left₀ (by positivity) hbase k).trans ?_
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg t]
  have ht2k : (t ^ 2) ^ k ≤ (8 * ((k : ℝ) + 1)) ^ k * Real.exp (t ^ 2 / 8) := by
    have heq : (t ^ 2) ^ k = (8 * ((k : ℝ) + 1)) ^ k * (t ^ 2 / (8 * ((k : ℝ) + 1))) ^ k := by
      rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
    exact heq ▸ mul_le_mul_of_nonneg_left hpow (by positivity)
  have hexp1 : 1 ≤ Real.exp (t ^ 2 / 8) := Real.one_le_exp (by positivity)
  have h8nn : 0 ≤ (8 * ((k : ℝ) + 1)) ^ k := by positivity
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (pow_le_one₀ ht ht1).trans ((by linarith : (1 : ℝ) ≤ 1 * Real.exp (t ^ 2 / 8)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
  · exact (pow_le_pow_left₀ ht (by nlinarith) k).trans
      (ht2k.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))

/-- Any a.e. strongly measurable function with `HasModerateGaussianGrowth` is integrable against
`TauCeti.PDE.ouGaussian n`. -/
theorem HasModerateGaussianGrowth.integrable_mul_ouGaussian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HasModerateGaussianGrowth f)
    (hmeas : AEStronglyMeasurable f volume) :
    Integrable (fun y ↦ f y * TauCeti.PDE.ouGaussian n y) := by
  rcases hf with ⟨C, hC, k, hk⟩
  set K : ℝ := C * (2 + (8 * ((k : ℝ) + 1)) ^ k) * (4 * Real.pi) ^ (-(n : ℝ) / 2)
  have hmeas_g : AEStronglyMeasurable (TauCeti.PDE.ouGaussian n) volume :=
    (TauCeti.PDE.contDiff_ouGaussian (k := ⊤) n).continuous.aestronglyMeasurable
  refine ((TauCeti.PDE.integrable_exp_neg_mul_norm_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul
    K).mono' (hmeas.mul hmeas_g) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.PDE.ouGaussian_pos n y),
    TauCeti.PDE.ouGaussian_def]
  have h1pow : 1 + ‖y‖ ^ k ≤ (2 + (8 * ((k : ℝ) + 1)) ^ k) * Real.exp (‖y‖ ^ 2 / 8) := by
    linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ ‖y‖ ^ 2 / 8),
      pow_le_const_mul_exp_sq_div_eight k (norm_nonneg y)]
  calc |f y| * ((4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4))
      ≤ (C * ((2 + (8 * ((k : ℝ) + 1)) ^ k) * Real.exp (‖y‖ ^ 2 / 8))) *
          ((4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right ((hk y).trans (mul_le_mul_of_nonneg_left h1pow hC.le))
          (by positivity)
    _ = K * (Real.exp (‖y‖ ^ 2 / 8) * Real.exp (-‖y‖ ^ 2 / 4)) := by simp only [K]; ring
    _ = K * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by rw [← Real.exp_add]; congr 2; ring

/-- Integrability of `⟪∇ u y, ∇ v y⟫_ℝ * ouGaussian n y` under `C^1` regularity and moderate
growth of `∇ u` and `∇ v`. -/
theorem integrable_inner_gradient_mul_ouGaussian {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ u y‖))
    (hv1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ v y‖)) :
    Integrable (fun y ↦ ⟪∇ u y, ∇ v y⟫_ℝ * TauCeti.PDE.ouGaussian n y) := by
  refine ((hu1.mul hv1).mono fun y ↦ ?_).integrable_mul_ouGaussian
    ((hu.continuous_gradient one_ne_zero).inner
      (hv.continuous_gradient one_ne_zero)).aestronglyMeasurable
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact abs_real_inner_le_norm (∇ u y) (∇ v y)

/-- Integrability of `ornsteinUhlenbeckDriftOp u y * v y * ouGaussian n y` under `C^2` / `C^1`
regularity and moderate growth. -/
theorem integrable_ornsteinUhlenbeckDriftOp_mul_ouGaussian {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hu1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ u y‖))
    (hu2 : HasModerateGaussianGrowth (fun y ↦ ‖fderiv ℝ (fderiv ℝ u) y‖))
    (hv0 : HasModerateGaussianGrowth v) :
    Integrable (fun y ↦ ornsteinUhlenbeckDriftOp u y * v y * TauCeti.PDE.ouGaussian n y) := by
  have hlap : HasModerateGaussianGrowth (fun y ↦ Δ u y) :=
    (hu2.const_mul (n : ℝ)).mono fun y ↦ by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg (fderiv ℝ (fderiv ℝ u) y)))]
      simpa [Real.norm_eq_abs, finrank_euclideanSpace_fin] using TauCeti.norm_laplacian_le u y
  have hdrift : HasModerateGaussianGrowth (fun y ↦ (1 / 2 : ℝ) * ⟪y, ∇ u y⟫_ℝ) :=
    ((HasModerateGaussianGrowth.norm.mul hu1).const_mul (1 / 2 : ℝ)).mono fun y ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y (∇ u y)) (by positivity)
  exact ((hlap.sub hdrift).mul hv0).integrable_mul_ouGaussian
    ((hu.continuous_laplacian.sub
      (continuous_const.mul (continuous_id.inner (hu.continuous_gradient (by decide))))).mul
        hv.continuous).aestronglyMeasurable

/-! #### Coordinate Gaussian Product Measure Bridge -/
private noncomputable def ouPiMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 2

private instance instIsProbabilityMeasureOuPi (n : ℕ) :
    IsProbabilityMeasure (ouPiMeasure n) := by unfold ouPiMeasure; infer_instance

private theorem gaussianPDFReal_zero_two (t : ℝ) :
    gaussianPDFReal 0 2 t = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4) := by
  rw [gaussianPDFReal_def]; dsimp only
  have h2 : (2 : ℝ) * Real.pi * ((2 : ℝ≥0) : ℝ) = 4 * Real.pi := by push_cast; ring
  have h4 : (2 : ℝ) * ((2 : ℝ≥0) : ℝ) = 4 := by push_cast; norm_num
  rw [sub_zero, h2, h4, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; congr 2; ring

private theorem prod_gaussianPDFReal_zero_two {n : ℕ} (x : Fin n → ℝ) :
    (∏ i : Fin n, gaussianPDFReal 0 2 (x i)) =
      TauCeti.PDE.ouGaussian n (WithLp.toLp 2 x) := by
  have hconst : ((4 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ n = (4 * Real.pi) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [gaussianPDFReal_zero_two]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, hconst, TauCeti.PDE.ouGaussian_def, hnorm, ← Finset.sum_div,
    Finset.sum_neg_distrib, neg_div]

private theorem ouPiMeasure_eq_withDensity (n : ℕ) :
    ouPiMeasure n = (volume : Measure (Fin n → ℝ)).withDensity
      fun x ↦ ENNReal.ofReal (TauCeti.PDE.ouGaussian n (WithLp.toLp 2 x)) := by
  have hγ : (volume.withDensity fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 2 t)) =
      (gaussianReal 0 2 : Measure ℝ) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (2 : ℝ≥0) ≠ 0), gaussianPDF_def]
  have : IsProbabilityMeasure
      (volume.withDensity fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 2 t)) := hγ.symm ▸ inferInstance
  unfold ouPiMeasure
  rw [show (fun _ : Fin n ↦ (gaussianReal 0 2 : Measure ℝ)) =
      fun _ ↦ volume.withDensity fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 2 t) from
      funext fun _ ↦ hγ.symm,
    TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ)) fun _ ↦
      (measurable_gaussianPDFReal 0 2).ennreal_ofReal]
  change ((volume : Measure (Fin n → ℝ)).withDensity _) = _
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 2 (x i),
    prod_gaussianPDFReal_zero_two]

private theorem measurable_ofReal_ouGaussian_toLp (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦
      ENNReal.ofReal (TauCeti.PDE.ouGaussian n (WithLp.toLp 2 x))) :=
  ((TauCeti.PDE.contDiff_ouGaussian (k := ⊤) n).continuous.measurable.comp
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable).ennreal_ofReal

private theorem integrable_ouPiMeasure_iff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ} :
    Integrable (fun x : Fin n → ℝ ↦ F (WithLp.toLp 2 x)) (ouPiMeasure n) ↔
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ F y * TauCeti.PDE.ouGaussian n y) volume := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  rw [ouPiMeasure_eq_withDensity, integrable_withDensity_iff (measurable_ofReal_ouGaussian_toLp n)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  exact integrable_congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [Function.comp_apply, MeasurableEquiv.coe_toLp, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (TauCeti.PDE.ouGaussian_pos n (WithLp.toLp 2 x)).le, mul_comm])

private theorem integral_mul_ouGaussian_eq_ouPiMeasure {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin n), F y * TauCeti.PDE.ouGaussian n y =
      ∫ x : Fin n → ℝ, F (WithLp.toLp 2 x) ∂ouPiMeasure n := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  rw [ouPiMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
      (measurable_ofReal_ouGaussian_toLp n)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [Function.comp_apply, MeasurableEquiv.coe_toLp, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (TauCeti.PDE.ouGaussian_pos n (WithLp.toLp 2 x)).le, mul_comm])

private theorem integral_sum_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫ x, (∑ i : ι, f i x) ∂μ = ∑ i : ι, ∫ x, f i x ∂μ := by
  classical
  have h : ∀ s : Finset ι, (∀ i ∈ s, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
        ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
        have ha_int := hs a (Finset.mem_insert_self a s)
        simp_rw [Finset.sum_insert ha]
        exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
  exact (h Finset.univ fun i _ ↦ hf i).2

/-! #### Coordinate Slices on `EuclideanSpace ℝ (Fin n)` -/
private theorem fderiv_dir_eq {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdf : Differentiable ℝ (fderiv ℝ u)) (y v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ fderiv ℝ u z v) y w = fderiv ℝ (fderiv ℝ u) y w v := by
  have h : (fun z ↦ fderiv ℝ u z v) = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ u := rfl
  rw [h, ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y (hdf y).hasFDerivAt).fderiv]; rfl

private noncomputable def coordLine {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update x i t)

private theorem coordLine_eq_add_smul {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    coordLine x i t = WithLp.toLp 2 x + (t - x i) • EuclideanSpace.basisFun (Fin n) ℝ i := by
  ext j; simp only [coordLine, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply]
  by_cases hji : j = i <;> simp [hji]

private theorem coordLine_self {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    coordLine x i (x i) = WithLp.toLp 2 x := by simp [coordLine]

private theorem coordLine_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (s t : ℝ) :
    coordLine (Function.update x i s) i t = coordLine x i t := by simp [coordLine]

private theorem hasDerivAt_coordLine {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (coordLine x i) (EuclideanSpace.basisFun (Fin n) ℝ i) t := by
  rw [funext (coordLine_eq_add_smul x i)]
  simpa using (((hasDerivAt_id t).sub_const (x i)).smul_const
    (EuclideanSpace.basisFun (Fin n) ℝ i)).const_add (WithLp.toLp 2 x)

private theorem continuous_coordLine {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Continuous (coordLine x i) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_coordLine x i t).differentiableAt

private theorem hasDerivAt_comp_coordLine {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Differentiable ℝ u) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ u (coordLine x i s))
      (fderiv ℝ u (coordLine x i t) (EuclideanSpace.basisFun (Fin n) ℝ i)) t :=
  (hu (coordLine x i t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coordLine x i t)

private theorem deriv_comp_coordLine {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Differentiable ℝ u) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    deriv (fun s ↦ u (coordLine x i s)) t =
      ⟪∇ u (coordLine x i t), EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ := by
  rw [(hasDerivAt_comp_coordLine hu x i t).deriv, inner_gradient_left]

private theorem deriv_deriv_comp_coordLine {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    deriv (deriv (fun s ↦ u (coordLine x i s))) t =
      fderiv ℝ (fderiv ℝ u) (coordLine x i t)
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have hdu : Differentiable ℝ u := hu.differentiable (by decide)
  have hdf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hd_dir : Differentiable ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.basisFun (Fin n) ℝ i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).differentiable.comp hdf
  rw [show deriv (fun s ↦ u (coordLine x i s)) =
      (fun y ↦ fderiv ℝ u y (EuclideanSpace.basisFun (Fin n) ℝ i)) ∘ coordLine x i from
      funext fun s ↦ (hasDerivAt_comp_coordLine hdu x i s).deriv]
  exact (((hd_dir (coordLine x i t)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_coordLine x i t)).deriv).trans (fderiv_dir_eq hdf _ _ _)

private theorem laplacian_eq_sum_deriv_deriv_coordLine {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : Fin n → ℝ) :
    Δ u (WithLp.toLp 2 x) = ∑ i : Fin n, deriv (deriv (fun s ↦ u (coordLine x i s))) (x i) := by
  have hdf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ)
    (hdf (WithLp.toLp 2 x))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [deriv_deriv_comp_coordLine hu x i (x i), coordLine_self, fderiv_dir_eq hdf]

private theorem inner_toLp_gradient_eq_sum_coordLine {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Differentiable ℝ u) (x : Fin n → ℝ) :
    ⟪(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)), ∇ u (WithLp.toLp 2 x)⟫_ℝ =
      ∑ i : Fin n, x i * deriv (fun s ↦ u (coordLine x i s)) (x i) := by
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner (WithLp.toLp 2 x)
    (∇ u (WithLp.toLp 2 x))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv_comp_coordLine hu x i (x i), coordLine_self, real_inner_comm (∇ u (WithLp.toLp 2 x))]
  congr 1; simp [PiLp.inner_apply]

private theorem inner_gradient_eq_sum_coordLine {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (x : Fin n → ℝ) :
    ⟪∇ u (WithLp.toLp 2 x), ∇ v (WithLp.toLp 2 x)⟫_ℝ =
      ∑ i : Fin n, deriv (fun s ↦ u (coordLine x i s)) (x i) *
        deriv (fun s ↦ v (coordLine x i s)) (x i) := by
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner
    (∇ u (WithLp.toLp 2 x)) (∇ v (WithLp.toLp 2 x))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [deriv_comp_coordLine hu x i (x i), deriv_comp_coordLine hv x i (x i), coordLine_self,
      real_inner_comm (∇ v (WithLp.toLp 2 x))]

private theorem integrable_slice_gaussianReal_of_moderateGrowth {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : HasModerateGaussianGrowth F)
    (hcont : Continuous F) (x : Fin n → ℝ) (i : Fin n) :
    Integrable (fun t ↦ F (coordLine x i t)) (gaussianReal 0 2) := by
  rcases hF with ⟨C, hC, k, hk⟩
  set A : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ + |x i| + 1
  have hA : 1 ≤ A := by
    have : 0 ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ + |x i| := by positivity
    linarith
  have hnorm_le : ∀ t : ℝ, ‖coordLine x i t‖ ≤ A * (1 + |t|) := fun t ↦ by
    rw [coordLine_eq_add_smul]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i, mul_one]
    have h1 : 1 * |t| ≤ A * |t| := mul_le_mul_of_nonneg_right hA (abs_nonneg t)
    simp only [A] at h1 ⊢; linarith [abs_sub t (x i)]
  have hdom : Integrable
      (fun t : ℝ ↦ C * (1 + (4 * A) ^ k * (1 + t ^ (2 * k)))) (gaussianReal 0 2) :=
    ((integrable_const 1).add (((integrable_const 1).add
      (TauCeti.integrable_pow_gaussianReal 0 2 (2 * k))).const_mul ((4 * A) ^ k))).const_mul C
  refine hdom.mono' (hcont.comp (continuous_coordLine x i)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1t : 1 + |t| ≤ 4 * max 1 (t ^ 2) := by
    rcases le_or_gt |t| 1 with ht1 | ht1
    · linarith [le_max_left 1 (t ^ 2)]
    · linarith [show |t| ≤ t ^ 2 by nlinarith [sq_abs t], le_max_right 1 (t ^ 2)]
  have hmax_pow : (max 1 (t ^ 2)) ^ k ≤ 1 + t ^ (2 * k) := by
    rcases le_total 1 (t ^ 2) with hm | hm
    · rw [max_eq_right hm, ← pow_mul]; linarith [pow_nonneg (sq_nonneg t) k]
    · rw [max_eq_left hm, one_pow, pow_mul]; linarith [pow_nonneg (sq_nonneg t) k]
  have hpow : ‖coordLine x i t‖ ^ k ≤ (4 * A) ^ k * (1 + t ^ (2 * k)) := by
    refine ((pow_le_pow_left₀ (norm_nonneg _) (hnorm_le t) k).trans
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h1t (by positivity)) k)).trans ?_
    rw [← mul_assoc, mul_comm A 4, mul_pow]
    exact mul_le_mul_of_nonneg_left hmax_pow (by positivity)
  exact (hk _).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)

private theorem hasModerateGaussianGrowth_d2_mul {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu2 : HasModerateGaussianGrowth (fun y ↦ ‖fderiv ℝ (fderiv ℝ u) y‖))
    (hv0 : HasModerateGaussianGrowth v) (i : Fin n) :
    HasModerateGaussianGrowth (fun y ↦ fderiv ℝ (fderiv ℝ u) y
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i) * v y) := by
  refine (hu2.mul hv0.abs).mono fun y ↦ ?_
  rw [abs_mul, abs_of_nonneg
    (mul_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ u) y)) (abs_nonneg (v y)))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  simpa [Real.norm_eq_abs, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i] using
    ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ u) y)
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i)

private theorem hasModerateGaussianGrowth_coord_grad_mul {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ u y‖))
    (hv0 : HasModerateGaussianGrowth v) (i : Fin n) :
    HasModerateGaussianGrowth (fun y ↦
      y i * (⟪∇ u y, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ * v y)) := by
  refine ((HasModerateGaussianGrowth.norm.mul hu1).mul hv0.abs).mono fun y ↦ ?_
  rw [abs_mul, abs_mul, abs_of_nonneg
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  · simpa [(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i] using
      abs_real_inner_le_norm (∇ u y) (EuclideanSpace.basisFun (Fin n) ℝ i)

private theorem hasModerateGaussianGrowth_grad_coord_mul {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ u y‖))
    (hv1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ v y‖)) (i : Fin n) :
    HasModerateGaussianGrowth (fun y ↦
      ⟪∇ u y, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
        ⟪∇ v y, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) := by
  refine (hu1.mul hv1).mono fun y ↦ ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
  · simpa [(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i] using
      abs_real_inner_le_norm (∇ u y) (EuclideanSpace.basisFun (Fin n) ℝ i)
  · simpa [(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i] using
      abs_real_inner_le_norm (∇ v y) (EuclideanSpace.basisFun (Fin n) ℝ i)

private theorem integral_coordLine_ibp_gaussianReal {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hu1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ u y‖))
    (hu2 : HasModerateGaussianGrowth (fun y ↦ ‖fderiv ℝ (fderiv ℝ u) y‖))
    (hv0 : HasModerateGaussianGrowth v) (hv1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ v y‖))
    (x : Fin n → ℝ) (i : Fin n) :
    ∫ t, (deriv (deriv (fun s ↦ u (coordLine x i s))) t -
        (1 / 2 : ℝ) * t * deriv (fun s ↦ u (coordLine x i s)) t) *
        v (coordLine x i t) ∂(gaussianReal 0 2) =
      -∫ t, deriv (fun s ↦ u (coordLine x i s)) t *
          deriv (fun s ↦ v (coordLine x i s)) t ∂(gaussianReal 0 2) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set u₁ : ℝ → ℝ := fun s ↦ u (coordLine x i s)
  set v₁ : ℝ → ℝ := fun s ↦ v (coordLine x i s)
  have hdu : Differentiable ℝ u := hu.differentiable (by decide)
  have hdv : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hdf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hd_dir : Differentiable ℝ (fun y ↦ fderiv ℝ u y (b i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).differentiable.comp hdf
  have hdv₁ : ∀ t, HasDerivAt v₁ (deriv v₁ t) t := fun t ↦ by
    have h := hasDerivAt_comp_coordLine hdv x i t; exact h.deriv ▸ h
  have hd2u₁ : ∀ t, HasDerivAt (deriv u₁) (deriv (deriv u₁) t) t := fun t ↦ by
    have h1 : deriv u₁ = (fun y ↦ fderiv ℝ u y (b i)) ∘ coordLine x i :=
      funext fun s ↦ (hasDerivAt_comp_coordLine hdu x i s).deriv
    have h2 := (hd_dir (coordLine x i t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coordLine x i t)
    rw [← h1] at h2; exact h2.deriv ▸ h2
  have hc_f2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hc_d2 : Continuous (fun y ↦ fderiv ℝ (fderiv ℝ u) y (b i) (b i) * v y) :=
    (((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ (b i)).continuous.comp hc_f2)).mul hv.continuous)
  have hc_td1 : Continuous (fun y ↦ y i * (⟪∇ u y, b i⟫_ℝ * v y)) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.mul
      (((hu.continuous_gradient (by decide)).inner continuous_const).mul hv.continuous)
  have hc_gg : Continuous (fun y ↦ ⟪∇ u y, b i⟫_ℝ * ⟪∇ v y, b i⟫_ℝ) :=
    ((hu.continuous_gradient (by decide)).inner continuous_const).mul
      ((hv.continuous_gradient one_ne_zero).inner continuous_const)
  have hint_d2 : Integrable (fun t ↦ deriv (deriv u₁) t * v₁ t) (gaussianReal 0 2) :=
    (integrable_slice_gaussianReal_of_moderateGrowth
      (hasModerateGaussianGrowth_d2_mul hu2 hv0 i) hc_d2 x i).congr
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [u₁, v₁, deriv_deriv_comp_coordLine hu x i t])
  have hint_gg : Integrable (fun t ↦ deriv u₁ t * deriv v₁ t) (gaussianReal 0 2) :=
    (integrable_slice_gaussianReal_of_moderateGrowth
      (hasModerateGaussianGrowth_grad_coord_mul hu1 hv1 i) hc_gg x i).congr
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [u₁, v₁, deriv_comp_coordLine hdu x i t, deriv_comp_coordLine hdv x i t])
  have hint_td1 : Integrable (fun t ↦ (t - 0) * (deriv u₁ t * v₁ t)) (gaussianReal 0 2) :=
    (integrable_slice_gaussianReal_of_moderateGrowth
      (hasModerateGaussianGrowth_coord_grad_mul hu1 hv0 i) hc_td1 x i).congr
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [u₁, v₁]; rw [deriv_comp_coordLine hdu x i t, sub_zero]; simp [coordLine])
  have hder_eq : deriv (fun s ↦ deriv u₁ s * v₁ s) =
      fun t ↦ deriv (deriv u₁) t * v₁ t + deriv u₁ t * deriv v₁ t :=
    funext fun t ↦ ((hd2u₁ t).mul (hdv₁ t)).deriv
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal 0 2
    (fun s ↦ deriv u₁ s * v₁ s) (fun t ↦ ((hd2u₁ t).mul (hdv₁ t)).differentiableAt) hint_td1
    (by rw [hder_eq]; exact hint_d2.add hint_gg)
  simp only [sub_zero, NNReal.coe_ofNat] at hibp
  rw [hder_eq, integral_add hint_d2 hint_gg] at hibp
  have hint_t2 : Integrable (fun t ↦ t * (deriv u₁ t * v₁ t)) (gaussianReal 0 2) := by
    simpa [sub_zero] using hint_td1
  rw [show (fun t ↦ (deriv (deriv u₁) t - (1 / 2 : ℝ) * t * deriv u₁ t) * v₁ t) =
      fun t ↦ deriv (deriv u₁) t * v₁ t - (1 / 2 : ℝ) * (t * (deriv u₁ t * v₁ t)) from
      funext fun _ ↦ by ring,
    integral_sub hint_d2 (hint_t2.const_mul (1 / 2 : ℝ)), integral_const_mul]
  linarith

/-- **Multidimensional Gaussian integration by parts** for `ornsteinUhlenbeckDriftOp`:
`∫ (Δ u - (1/2) ⟪y, ∇u⟫) v ρ = -∫ ⟪∇u, ∇v⟫ ρ` under `C^2` / `C^1` regularity and moderate
polynomial growth of `∇u`, `D²u`, `v`, and `∇v`. -/
theorem integral_ornsteinUhlenbeckDriftOp_mul_ouGaussian {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hu1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ u y‖))
    (hu2 : HasModerateGaussianGrowth (fun y ↦ ‖fderiv ℝ (fderiv ℝ u) y‖))
    (hv0 : HasModerateGaussianGrowth v) (hv1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ v y‖)) :
    ∫ y, ornsteinUhlenbeckDriftOp u y * v y * TauCeti.PDE.ouGaussian n y =
      -∫ y, ⟪∇ u y, ∇ v y⟫_ℝ * TauCeti.PDE.ouGaussian n y := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdu : Differentiable ℝ u := hu.differentiable (by decide)
  have hdv : Differentiable ℝ v := hv.differentiable one_ne_zero
  rw [integral_mul_ouGaussian_eq_ouPiMeasure (fun y ↦ ornsteinUhlenbeckDriftOp u y * v y),
    integral_mul_ouGaussian_eq_ouPiMeasure (fun y ↦ ⟪∇ u y, ∇ v y⟫_ℝ)]
  let L : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦
    (deriv (deriv (fun s ↦ u (coordLine x i s))) (x i) -
      (1 / 2 : ℝ) * x i * deriv (fun s ↦ u (coordLine x i s)) (x i)) * v (WithLp.toLp 2 x)
  let R : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦
    deriv (fun s ↦ u (coordLine x i s)) (x i) * deriv (fun s ↦ v (coordLine x i s)) (x i)
  have hL_sum : ∀ x : Fin n → ℝ,
      ornsteinUhlenbeckDriftOp u (WithLp.toLp 2 x) * v (WithLp.toLp 2 x) = ∑ i : Fin n, L i x :=
    fun x ↦ by
      rw [ornsteinUhlenbeckDriftOp_apply, laplacian_eq_sum_deriv_deriv_coordLine hu x,
        inner_toLp_gradient_eq_sum_coordLine hdu x, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [L]; ring
  have hR_sum := inner_gradient_eq_sum_coordLine hdu hdv
  have hc_f2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hL_int : ∀ i : Fin n, Integrable (L i) (ouPiMeasure n) := fun i ↦ by
    let F_i : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      fderiv ℝ (fderiv ℝ u) y (b i) (b i) * v y - (1 / 2 : ℝ) * (y i * (⟪∇ u y, b i⟫_ℝ * v y))
    have hL_eq : L i = fun x ↦ F_i (WithLp.toLp 2 x) := funext fun x ↦ by
      simp only [L, F_i, deriv_deriv_comp_coordLine hu x i (x i),
        deriv_comp_coordLine hdu x i (x i), coordLine_self, b]; ring
    have hcF : Continuous F_i :=
      ((((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        ((ContinuousLinearMap.apply ℝ _ (b i)).continuous.comp hc_f2)).mul hv.continuous)).sub
        (continuous_const.mul
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.mul
            (((hu.continuous_gradient (by decide)).inner continuous_const).mul hv.continuous)))
    rw [hL_eq, integrable_ouPiMeasure_iff]
    exact ((hasModerateGaussianGrowth_d2_mul hu2 hv0 i).sub
      ((hasModerateGaussianGrowth_coord_grad_mul hu1 hv0 i).const_mul (1 / 2 : ℝ))
        |>.integrable_mul_ouGaussian hcF.aestronglyMeasurable)
  have hR_int : ∀ i : Fin n, Integrable (R i) (ouPiMeasure n) := fun i ↦ by
    let G_i : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪∇ u y, b i⟫_ℝ * ⟪∇ v y, b i⟫_ℝ
    have hR_eq : R i = fun x ↦ G_i (WithLp.toLp 2 x) := funext fun x ↦ by
      simp only [R, G_i, deriv_comp_coordLine hdu x i (x i),
        deriv_comp_coordLine hdv x i (x i), coordLine_self, b]
    rw [hR_eq, integrable_ouPiMeasure_iff]
    exact (hasModerateGaussianGrowth_grad_coord_mul hu1 hv1 i).integrable_mul_ouGaussian
      (((hu.continuous_gradient (by decide)).inner continuous_const).mul
        ((hv.continuous_gradient one_ne_zero).inner continuous_const)).aestronglyMeasurable
  simp_rw [hL_sum, hR_sum]
  rw [integral_sum_univ (ouPiMeasure n) hL_int, integral_sum_univ (ouPiMeasure n) hR_int,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold ouPiMeasure
  rw [← TauCeti.integral_integral_update_pi _ i (hL_int i),
    ← TauCeti.integral_integral_update_pi _ i (hR_int i), ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hLup : ∀ t, L i (Function.update x i t) =
      (deriv (deriv (fun s ↦ u (coordLine x i s))) t -
        (1 / 2 : ℝ) * t * deriv (fun s ↦ u (coordLine x i s)) t) * v (coordLine x i t) :=
    fun t ↦ by simp only [L, Function.update_self, coordLine_update]; rfl
  have hRup : ∀ t, R i (Function.update x i t) =
      deriv (fun s ↦ u (coordLine x i s)) t * deriv (fun s ↦ v (coordLine x i s)) t :=
    fun t ↦ by simp only [R, Function.update_self, coordLine_update]
  simp_rw [hLup, hRup]
  exact integral_coordLine_ibp_gaussianReal hu hv hu1 hu2 hv0 hv1 x i

/-- Self-energy specialization of Gaussian integration by parts:
`∫ (ornsteinUhlenbeckDriftOp u y) * u y * ρ(y) dy = -∫ ‖∇ u y‖² * ρ(y) dy`. -/
theorem integral_ornsteinUhlenbeckDriftOp_self_mul_ouGaussian {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hu0 : HasModerateGaussianGrowth u)
    (hu1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ u y‖))
    (hu2 : HasModerateGaussianGrowth (fun y ↦ ‖fderiv ℝ (fderiv ℝ u) y‖)) :
    ∫ y, ornsteinUhlenbeckDriftOp u y * u y * TauCeti.PDE.ouGaussian n y =
      -∫ y, ‖∇ u y‖ ^ 2 * TauCeti.PDE.ouGaussian n y := by
  simpa [real_inner_self_eq_norm_sq] using
    integral_ornsteinUhlenbeckDriftOp_mul_ouGaussian hu (hu.of_le one_le_two) hu1 hu2 hu0 hu1

/-- Symmetry of `ornsteinUhlenbeckShiftOp` in `L^2_ρ(ℝ^n)`:
`∫ (ℒ u) v ρ = ∫ u (ℒ v) ρ` for `C^2` functions of moderate polynomial growth up to order `2`. -/
theorem integral_ornsteinUhlenbeckShiftOp_symm {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu0 : HasModerateGaussianGrowth u) (hu1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ u y‖))
    (hu2 : HasModerateGaussianGrowth (fun y ↦ ‖fderiv ℝ (fderiv ℝ u) y‖))
    (hv0 : HasModerateGaussianGrowth v) (hv1 : HasModerateGaussianGrowth (fun y ↦ ‖∇ v y‖))
    (hv2 : HasModerateGaussianGrowth (fun y ↦ ‖fderiv ℝ (fderiv ℝ v) y‖)) :
    ∫ y, ornsteinUhlenbeckShiftOp u y * v y * TauCeti.PDE.ouGaussian n y =
      ∫ y, u y * ornsteinUhlenbeckShiftOp v y * TauCeti.PDE.ouGaussian n y := by
  have hint_uv : Integrable (fun y ↦ u y * v y * TauCeti.PDE.ouGaussian n y) :=
    (hu0.mul hv0).integrable_mul_ouGaussian (hu.continuous.mul hv.continuous).aestronglyMeasurable
  have hint_du := integrable_ornsteinUhlenbeckDriftOp_mul_ouGaussian hu (hv.of_le one_le_two)
    hu1 hu2 hv0
  have hint_dv := integrable_ornsteinUhlenbeckDriftOp_mul_ouGaussian hv (hu.of_le one_le_two)
    hv1 hv2 hu0
  have hL : (fun y ↦ ornsteinUhlenbeckShiftOp u y * v y * TauCeti.PDE.ouGaussian n y) =
      fun y ↦ ornsteinUhlenbeckDriftOp u y * v y * TauCeti.PDE.ouGaussian n y +
        u y * v y * TauCeti.PDE.ouGaussian n y := funext fun y ↦ by
    rw [ornsteinUhlenbeckShiftOp_apply]; ring
  have hR : (fun y ↦ u y * ornsteinUhlenbeckShiftOp v y * TauCeti.PDE.ouGaussian n y) =
      fun y ↦ ornsteinUhlenbeckDriftOp v y * u y * TauCeti.PDE.ouGaussian n y +
        u y * v y * TauCeti.PDE.ouGaussian n y := funext fun y ↦ by
    rw [ornsteinUhlenbeckShiftOp_apply]; ring
  rw [hL, hR, integral_add hint_du hint_uv, integral_add hint_dv hint_uv,
    integral_ornsteinUhlenbeckDriftOp_mul_ouGaussian hu (hv.of_le one_le_two) hu1 hu2 hv0 hv1,
    integral_ornsteinUhlenbeckDriftOp_mul_ouGaussian hv (hu.of_le one_le_two) hv1 hv2 hu0 hu1]
  congr 2
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_comm])

end ModerateGrowthAndIBP

/-! ### Part 3: Rescaled Hermite Polynomials and Eigenfunctions on `ℝ^n` -/

section RescaledHermite

/-- The 1D rescaled Hermite polynomial `H̃_m(t) = (√2)^m H_m(t / √2)`, normalized to be monic and
orthogonal with respect to the Gaussian weight `(4π)^{-1/2} exp(-t² / 4)`. -/
noncomputable def rescaledHermite (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m / 2 + 1),
    ((m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - 2 * k).factorial : ℝ))) *
      (-1 : ℝ) ^ k * t ^ (m - 2 * k)

/-- Unapplied defining equation for `rescaledHermite`. -/
theorem rescaledHermite_def (m : ℕ) :
    rescaledHermite m = fun t ↦ ∑ k ∈ Finset.range (m / 2 + 1),
      ((m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - 2 * k).factorial : ℝ))) *
        (-1 : ℝ) ^ k * t ^ (m - 2 * k) := by rfl

@[simp]
theorem rescaledHermite_apply (m : ℕ) (t : ℝ) :
    rescaledHermite m t = ∑ k ∈ Finset.range (m / 2 + 1),
      ((m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - 2 * k).factorial : ℝ))) *
        (-1 : ℝ) ^ k * t ^ (m - 2 * k) := by rfl

/-- Explicit degree-zero rescaled Hermite polynomial `H̃_0(t) = 1`. -/
theorem rescaledHermite_zero (t : ℝ) : rescaledHermite 0 t = 1 := by simp [rescaledHermite_apply]

/-- Explicit linear rescaled Hermite polynomial `H̃_1(t) = t`. -/
theorem rescaledHermite_one (t : ℝ) : rescaledHermite 1 t = t := by simp [rescaledHermite_apply]

/-- Explicit quadratic rescaled Hermite polynomial `H̃_2(t) = t² - 2`. -/
theorem rescaledHermite_two (t : ℝ) : rescaledHermite 2 t = t ^ 2 - 2 := by
  rw [rescaledHermite_apply]; norm_num [Finset.sum_range_succ]; ring

private theorem nat_doubleFactorial_choose_id {m k : ℕ} (hk : 2 * k ≤ m) :
    ((2 * k - 1)‼ : ℝ) * (m.choose (m - 2 * k) : ℝ) * (2 : ℝ) ^ k =
      (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - 2 * k).factorial : ℝ)) := by
  have h2k_fac : (2 * k).factorial = 2 ^ k * k.factorial * (2 * k - 1)‼ := by
    cases k with
    | zero => simp
    | succ k' =>
        have h1 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
        have h2 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
        rw [h2, h1, Nat.factorial_eq_mul_doubleFactorial (2 * k' + 1), ← h1,
          Nat.doubleFactorial_two_mul (k' + 1)]
  have hchoose := Nat.add_choose_mul_factorial_mul_factorial (2 * k) (m - 2 * k)
  rw [Nat.add_sub_of_le hk] at hchoose
  have hnat : (2 * k - 1)‼ * m.choose (m - 2 * k) * 2 ^ k *
      (k.factorial * (m - 2 * k).factorial) = m.factorial := by
    rw [show (2 * k - 1)‼ * m.choose (m - 2 * k) * 2 ^ k * (k.factorial * (m - 2 * k).factorial) =
      m.choose (m - 2 * k) * (2 ^ k * k.factorial * (2 * k - 1)‼) * (m - 2 * k).factorial by ring,
      ← h2k_fac, hchoose]
  exact (eq_div_iff (by positivity)).mpr (by exact_mod_cast hnat)

/-- Bridge from `rescaledHermite m` to `TauCeti.hermiteℝ m`:
`rescaledHermite m t = (√2)^m * (TauCeti.hermiteℝ m).eval (t / √2)`. -/
theorem rescaledHermite_eq_hermiteℝ (m : ℕ) (t : ℝ) :
    rescaledHermite m t = (Real.sqrt 2) ^ m * (TauCeti.hermiteℝ m).eval (t / Real.sqrt 2) := by
  classical
  rw [TauCeti.eval_hermiteℝ,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_hermite.le)]
  simp_rw [zsmul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_filter_of_ne (p := fun j ↦ Even (m + j)) (fun j _ hne ↦ by
    by_contra hodd
    rw [Polynomial.coeff_hermite_of_odd_add (Nat.not_even_iff_odd.mp hodd)] at hne
    simp at hne), rescaledHermite_apply]
  refine Finset.sum_bij (fun k _ ↦ m - 2 * k)
    (fun k hk ↦ by
      have := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨m - k, by omega⟩⟩)
    (fun k₁ hk₁ k₂ hk₂ _ ↦ by
      have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
    (fun j hj ↦ by
      rcases (Finset.mem_filter.mp hj).2 with ⟨r, hr⟩
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact ⟨(m - j) / 2, Finset.mem_range.mpr (by omega), by omega⟩) fun k hk ↦ ?_
  have hk' : 2 * k ≤ m := by have := Finset.mem_range.mp hk; omega
  have hm_eq : m = 2 * k + (m - 2 * k) := (Nat.add_sub_of_le hk').symm
  have hcoeff : (Polynomial.hermite m).coeff (m - 2 * k) =
      (-1 : ℤ) ^ k * ((2 * k - 1)‼ : ℤ) * (m.choose (m - 2 * k) : ℤ) := by
    have hce := Polynomial.coeff_hermite_explicit k (m - 2 * k); rwa [← hm_eq] at hce
  have hpow_sqrt : (Real.sqrt 2) ^ m * (t / Real.sqrt 2) ^ (m - 2 * k) =
      (2 : ℝ) ^ k * t ^ (m - 2 * k) := by
    conv_lhs => arg 1; rw [hm_eq, pow_add]
    rw [pow_mul (Real.sqrt 2) 2 k, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
      ← mul_pow, mul_div_cancel₀ t (by positivity)]
  rw [hcoeff]; push_cast; rw [← nat_doubleFactorial_choose_id hk']
  calc (((2 * k - 1)‼ : ℝ) * (m.choose (m - 2 * k) : ℝ) * (2 : ℝ) ^ k) *
        (-1 : ℝ) ^ k * t ^ (m - 2 * k)
      = (((2 * k - 1)‼ : ℝ) * (m.choose (m - 2 * k) : ℝ) *
          ((Real.sqrt 2) ^ m * (t / Real.sqrt 2) ^ (m - 2 * k))) * (-1 : ℝ) ^ k := by
        rw [hpow_sqrt]; ring
    _ = (Real.sqrt 2) ^ m * ((-1 : ℝ) ^ k * ((2 * k - 1)‼ : ℝ) * (m.choose (m - 2 * k) : ℝ) *
          (t / Real.sqrt 2) ^ (m - 2 * k)) := by ring

/-- Smoothness of `rescaledHermite m` of every order `k`. -/
theorem contDiff_rescaledHermite (m : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (rescaledHermite m) := by
  rw [rescaledHermite_def]; exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow _)

private theorem hasDerivAt_rescaledHermite (m : ℕ) (t : ℝ) :
    HasDerivAt (rescaledHermite m) ((m : ℝ) * rescaledHermite (m - 1) t) t := by
  let q : Polynomial ℝ := (Polynomial.hermite m).map (algebraMap ℤ ℝ)
  have hfun : rescaledHermite m = fun s ↦ (Real.sqrt 2) ^ m * q.eval ((Real.sqrt 2)⁻¹ * s) :=
    funext fun s ↦ by rw [rescaledHermite_eq_hermiteℝ, TauCeti.eval_hermiteℝ,
      Polynomial.eval_map_algebraMap, div_eq_inv_mul]
  rw [hfun]
  have hd_inner : HasDerivAt (fun s : ℝ ↦ (Real.sqrt 2)⁻¹ * s) (Real.sqrt 2)⁻¹ t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)⁻¹
  refine (((q.hasDerivAt ((Real.sqrt 2)⁻¹ * t)).comp t hd_inner).const_mul
    ((Real.sqrt 2) ^ m)).congr_deriv ?_
  rw [show q.derivative =
      (m : Polynomial ℝ) * ((Polynomial.hermite (m - 1)).map (algebraMap ℤ ℝ)) by
    rw [Polynomial.derivative_map, Polynomial.derivative_hermite, nsmul_eq_mul,
      Polynomial.map_mul, Polynomial.map_natCast],
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_map_algebraMap]
  cases m with
  | zero => simp
  | succ m' =>
      simp only [Nat.add_sub_cancel]
      have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
      rw [rescaledHermite_eq_hermiteℝ m' t, TauCeti.eval_hermiteℝ, div_eq_inv_mul, pow_succ]
      field_simp [hsqrt_ne]

/-- Appell derivative identity: `deriv (rescaledHermite m) t = m * rescaledHermite (m - 1) t`. -/
theorem deriv_rescaledHermite (m : ℕ) (t : ℝ) :
    deriv (rescaledHermite m) t = (m : ℝ) * rescaledHermite (m - 1) t :=
  (hasDerivAt_rescaledHermite m t).deriv

/-- Creation recurrence:
`rescaledHermite (m + 1) t = t * rescaledHermite m t - 2 * deriv (rescaledHermite m) t`. -/
theorem rescaledHermite_succ (m : ℕ) (t : ℝ) :
    rescaledHermite (m + 1) t = t * rescaledHermite m t - 2 * deriv (rescaledHermite m) t := by
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  rw [deriv_rescaledHermite, rescaledHermite_eq_hermiteℝ (m + 1) t,
    rescaledHermite_eq_hermiteℝ m t, rescaledHermite_eq_hermiteℝ (m - 1) t,
    TauCeti.eval_hermiteℝ, TauCeti.eval_hermiteℝ, TauCeti.eval_hermiteℝ,
    Polynomial.hermite_succ, Polynomial.derivative_hermite, nsmul_eq_mul, map_sub, map_mul,
    map_mul, map_natCast, Polynomial.aeval_X]
  cases m with
  | zero => simp [pow_one]; field_simp [hsqrt_ne]
  | succ m' =>
      simp only [Nat.add_sub_cancel]
      set A := (Polynomial.aeval (t / Real.sqrt 2)) (Polynomial.hermite (m' + 1))
      set B := (Polynomial.aeval (t / Real.sqrt 2)) (Polynomial.hermite m')
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [pow_succ (Real.sqrt 2) (m' + 1), pow_succ (Real.sqrt 2) m']
      calc (Real.sqrt 2 ^ m' * Real.sqrt 2 * Real.sqrt 2) *
            (t / Real.sqrt 2 * A - ((m' + 1 : ℕ) : ℝ) * B)
          = (Real.sqrt 2 ^ m' * Real.sqrt 2 * (t / Real.sqrt 2 * Real.sqrt 2)) * A -
            (Real.sqrt 2 * Real.sqrt 2) * ((m' + 1 : ℕ) : ℝ) * (Real.sqrt 2 ^ m' * B) := by ring
        _ = t * (Real.sqrt 2 ^ m' * Real.sqrt 2 * A) -
            2 * (((m' + 1 : ℕ) : ℝ) * (Real.sqrt 2 ^ m' * B)) := by
            rw [div_mul_cancel₀ t hsqrt_ne, hsq]; ring

/-- 1D Ornstein–Uhlenbeck Hermite differential equation:
`h_m''(t) - (t / 2) h_m'(t) = -(m / 2) h_m(t)`. -/
theorem deriv_deriv_rescaledHermite_sub (m : ℕ) (t : ℝ) :
    deriv (deriv (rescaledHermite m)) t - (t / 2) * deriv (rescaledHermite m) t =
      -((m : ℝ) / 2) * rescaledHermite m t := by
  have hd_lhs := hasDerivAt_rescaledHermite (m + 1) t
  have hd1 := ((contDiff_rescaledHermite m (k := 2)).differentiable (by decide) t).hasDerivAt
  have hd2 : HasDerivAt (deriv (rescaledHermite m)) (deriv (deriv (rescaledHermite m)) t) t := by
    simpa [Function.iterate_one] using
      (((contDiff_rescaledHermite m (k := 2)).iterate_deriv' 1 1).differentiable
        one_ne_zero t).hasDerivAt
  rw [funext (rescaledHermite_succ m)] at hd_lhs
  have h := hd_lhs.unique (((hasDerivAt_id t).mul hd1).sub (hd2.const_mul 2))
  dsimp only [id] at h; push_cast at h; linarith

private theorem integral_rescaledHermite_mul_gaussianReal_two (m₁ m₂ : ℕ) :
    ∫ t : ℝ, rescaledHermite m₁ t * rescaledHermite m₂ t ∂(gaussianReal 0 2) =
      if m₁ = m₂ then (2 : ℝ) ^ m₂ * (m₂.factorial : ℝ) else 0 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt 2 * x) = gaussianReal 0 2 := by
    rw [gaussianReal_map_const_mul (Real.sqrt 2), mul_zero]
    congr 1; ext; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmeas_f : AEStronglyMeasurable (fun t : ℝ ↦ rescaledHermite m₁ t * rescaledHermite m₂ t)
      ((gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt 2 * x)) :=
    ((contDiff_rescaledHermite m₁ (k := ⊤)).continuous.mul
      (contDiff_rescaledHermite m₂ (k := ⊤)).continuous).aestronglyMeasurable
  rw [← hmap, integral_map (continuous_const_mul (Real.sqrt 2)).measurable.aemeasurable hmeas_f,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    show (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
      (rescaledHermite m₁ (Real.sqrt 2 * x) * rescaledHermite m₂ (Real.sqrt 2 * x))) =
      fun x : ℝ ↦ ((Real.sqrt 2) ^ m₁ * (Real.sqrt 2) ^ m₂) *
        (Polynomial.aeval x (Polynomial.hermite m₁) *
          Polynomial.aeval x (Polynomial.hermite m₂) * gaussianPDFReal 0 1 x) from
      funext fun x ↦ by
        rw [smul_eq_mul, rescaledHermite_eq_hermiteℝ, rescaledHermite_eq_hermiteℝ,
          mul_div_cancel_left₀ x (by positivity), TauCeti.eval_hermiteℝ, TauCeti.eval_hermiteℝ]
        ring,
    integral_const_mul, TauCeti.integral_hermite_mul_hermite_mul_gaussianPDFReal]
  split_ifs with h
  · subst h; rw [← pow_add, ← two_mul, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · ring

/-- Multivariate rescaled Hermite polynomial `H̃_α(y) = ∏_{i = 1}^n H̃_{α_i}(y_i)` on `ℝ^n`. -/
noncomputable def mvRescaledHermite {n : ℕ} (α : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := ∏ i : Fin n, rescaledHermite (α i) (y i)

/-- Unapplied defining equation for `mvRescaledHermite`. -/
theorem mvRescaledHermite_def {n : ℕ} (α : Fin n → ℕ) :
    mvRescaledHermite α = fun y ↦ ∏ i : Fin n, rescaledHermite (α i) (y i) := by rfl

@[simp]
theorem mvRescaledHermite_apply {n : ℕ} (α : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    mvRescaledHermite α y = ∏ i : Fin n, rescaledHermite (α i) (y i) := by rfl

/-- Smoothness of `mvRescaledHermite α` of every order `k`. -/
theorem contDiff_mvRescaledHermite {n : ℕ} (α : Fin n → ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (mvRescaledHermite α) := by
  classical
  have hprod : ∀ s : Finset (Fin n),
      ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ s, rescaledHermite (α i) (y i)) :=
    fun s ↦ Finset.induction_on s (by simpa using contDiff_const (c := (1 : ℝ))) fun i s hi ih ↦ by
      simpa [Finset.prod_insert hi] using ((contDiff_rescaledHermite (α i)).comp
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).mul ih
  simpa [mvRescaledHermite_def] using hprod Finset.univ

private theorem hasModerateGaussianGrowth_rescaledHermite_coord {n : ℕ} (m : ℕ) (i : Fin n) :
    HasModerateGaussianGrowth (fun y : EuclideanSpace ℝ (Fin n) ↦ rescaledHermite m (y i)) := by
  have hyi : HasModerateGaussianGrowth (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
    HasModerateGaussianGrowth.norm.mono fun y ↦ by
      rw [abs_of_nonneg (norm_nonneg y)]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  simpa [rescaledHermite_apply, mul_assoc] using
    HasModerateGaussianGrowth.finset_sum (Finset.range (m / 2 + 1)) fun k _ ↦
      ((hyi.pow (m - 2 * k)).const_mul ((-1 : ℝ) ^ k)).const_mul
        ((m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - 2 * k).factorial : ℝ)))

/-- `mvRescaledHermite α` satisfies `HasModerateGaussianGrowth`. -/
theorem hasModerateGaussianGrowth_mvRescaledHermite {n : ℕ} (α : Fin n → ℕ) :
    HasModerateGaussianGrowth (mvRescaledHermite α) := by
  simpa [mvRescaledHermite_apply] using HasModerateGaussianGrowth.finset_prod Finset.univ fun i _ ↦
    hasModerateGaussianGrowth_rescaledHermite_coord (α i) i

private theorem mvRescaledHermite_coordLine {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    mvRescaledHermite α (coordLine x i t) =
      rescaledHermite (α i) t * ∏ j ∈ Finset.univ.erase i, rescaledHermite (α j) (x j) := by
  rw [mvRescaledHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1; · simp [coordLine]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [coordLine, Finset.ne_of_mem_erase hj]

private theorem inner_gradient_mvRescaledHermite_basisFun {n : ℕ} (α : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪∇ (mvRescaledHermite α) y, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ =
      (α i : ℝ) * mvRescaledHermite (Function.update α i (α i - 1)) y := by
  have hd : Differentiable ℝ (mvRescaledHermite α) :=
    (contDiff_mvRescaledHermite α (k := 1)).differentiable one_ne_zero
  have hy : WithLp.toLp 2 y.ofLp = y := WithLp.toLp_ofLp 2 y
  conv_lhs => rw [← hy, ← coordLine_self y.ofLp i, ← deriv_comp_coordLine hd y.ofLp i (y.ofLp i)]
  simp_rw [mvRescaledHermite_coordLine]
  rw [deriv_mul_const ((contDiff_rescaledHermite (α i) (k := 1)).differentiable one_ne_zero _),
    deriv_rescaledHermite, mvRescaledHermite_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self, mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

/-- The gradient norm `y ↦ ‖∇ (mvRescaledHermite α) y‖` satisfies `HasModerateGaussianGrowth`. -/
theorem hasModerateGaussianGrowth_norm_gradient_mvRescaledHermite {n : ℕ} (α : Fin n → ℕ) :
    HasModerateGaussianGrowth (fun y ↦ ‖∇ (mvRescaledHermite α) y‖) := by
  have hsum : HasModerateGaussianGrowth (fun y ↦ ∑ i : Fin n,
      |⟪∇ (mvRescaledHermite α) y, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ|) := by
    refine HasModerateGaussianGrowth.finset_sum Finset.univ fun i _ ↦ ?_
    simp_rw [inner_gradient_mvRescaledHermite_basisFun]
    exact ((hasModerateGaussianGrowth_mvRescaledHermite _).const_mul _).abs
  refine hsum.mono fun y ↦ ?_
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' (∇ (mvRescaledHermite α) y)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i, mul_one,
    real_inner_comm, Real.norm_eq_abs]

/-- The second-derivative norm `y ↦ ‖fderiv ℝ (fderiv ℝ (mvRescaledHermite α)) y‖` satisfies
`HasModerateGaussianGrowth`. -/
theorem hasModerateGaussianGrowth_norm_fderiv_fderiv_mvRescaledHermite {n : ℕ} (α : Fin n → ℕ) :
    HasModerateGaussianGrowth (fun y ↦ ‖fderiv ℝ (fderiv ℝ (mvRescaledHermite α)) y‖) := by
  have hdf : Differentiable ℝ (fderiv ℝ (mvRescaledHermite α)) :=
    ((contDiff_mvRescaledHermite α (k := 2)).fderiv_right (m := 1) le_rfl).differentiable
      one_ne_zero
  have hentry : ∀ i j : Fin n, HasModerateGaussianGrowth (fun y ↦
      |fderiv ℝ (fderiv ℝ (mvRescaledHermite α)) y (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)|) := fun i j ↦ by
    have hdir : ∀ y,
        fderiv ℝ (fderiv ℝ (mvRescaledHermite α)) y (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j) =
        ⟪∇ (fun z ↦ ⟪∇ (mvRescaledHermite α) z, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ) y,
          EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ := fun y ↦ by
      rw [inner_gradient_left,
        show (fun z ↦ ⟪∇ (mvRescaledHermite α) z, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ) =
          fun z ↦ fderiv ℝ (mvRescaledHermite α) z (EuclideanSpace.basisFun (Fin n) ℝ j) from
          funext fun _ ↦ inner_gradient_left, fderiv_dir_eq hdf]
    simp_rw [hdir, inner_gradient_mvRescaledHermite_basisFun]
    have hgrad_smul : ∀ y, ∇ (fun z ↦ (α j : ℝ) *
        mvRescaledHermite (Function.update α j (α j - 1)) z) y =
        (α j : ℝ) • ∇ (mvRescaledHermite (Function.update α j (α j - 1))) y := fun y ↦ by
      change ∇ ((α j : ℝ) • mvRescaledHermite (Function.update α j (α j - 1))) y = _
      rw [TauCeti.gradient_const_smul, RCLike.conj_to_real]
    simp_rw [hgrad_smul, real_inner_smul_left, inner_gradient_mvRescaledHermite_basisFun]
    exact (((hasModerateGaussianGrowth_mvRescaledHermite _).const_mul _).const_mul _).abs
  refine (HasModerateGaussianGrowth.finset_sum Finset.univ fun i _ ↦
      HasModerateGaussianGrowth.finset_sum Finset.univ fun j _ ↦ hentry i j).mono fun y ↦ ?_
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set B := fderiv ℝ (fderiv ℝ (mvRescaledHermite α)) y
  have hSnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |B (b i) (b j)| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [abs_of_nonneg (norm_nonneg B), abs_of_nonneg hSnn]
  refine ContinuousLinearMap.opNorm_le_bound B hSnn fun v ↦
    ContinuousLinearMap.opNorm_le_bound (B v) (mul_nonneg hSnn (norm_nonneg v)) fun w ↦ ?_
  have hexpand : B v w = ∑ i : Fin n, ⟪b i, v⟫_ℝ * ∑ j : Fin n, ⟪b j, w⟫_ℝ * B (b i) (b j) := by
    have h1 : B v = ∑ i : Fin n, ⟪b i, v⟫_ℝ • B (b i) := by
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul B _ _
    rw [h1, sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul]; congr 1
    conv_lhs => rw [← b.sum_repr' w]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hexpand, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, Finset.sum_mul, Finset.sum_mul]
  have hvi : |⟪b i, v⟫_ℝ| ≤ ‖v‖ := by simpa [b.norm_eq_one i] using abs_real_inner_le_norm (b i) v
  refine (mul_le_mul hvi (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (norm_nonneg v)).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul]
  have hwj : |⟪b j, w⟫_ℝ| ≤ ‖w‖ := by simpa [b.norm_eq_one j] using abs_real_inner_le_norm (b j) w
  calc ‖v‖ * (|⟪b j, w⟫_ℝ| * |B (b i) (b j)|) = |B (b i) (b j)| * ‖v‖ * |⟪b j, w⟫_ℝ| := by ring
    _ ≤ |B (b i) (b j)| * ‖v‖ * ‖w‖ :=
        mul_le_mul_of_nonneg_left hwj (mul_nonneg (abs_nonneg _) (norm_nonneg v))

/-- Action of `ornsteinUhlenbeckDriftOp` on `mvRescaledHermite α`: `ℒ₀ H̃_α = -(|α| / 2) H̃_α`. -/
theorem ornsteinUhlenbeckDriftOp_mvRescaledHermite {n : ℕ} (α : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckDriftOp (mvRescaledHermite α) y =
      -((∑ i, α i : ℝ) / 2) * mvRescaledHermite α y := by
  have hc2 : ContDiff ℝ 2 (mvRescaledHermite α) := contDiff_mvRescaledHermite α
  have hdu : Differentiable ℝ (mvRescaledHermite α) := hc2.differentiable (by decide)
  have hy : WithLp.toLp 2 y.ofLp = y := WithLp.toLp_ofLp 2 y
  rw [← hy, ornsteinUhlenbeckDriftOp_apply, laplacian_eq_sum_deriv_deriv_coordLine hc2 y.ofLp,
    inner_toLp_gradient_eq_sum_coordLine hdu y.ofLp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n,
      deriv (deriv (fun s ↦ mvRescaledHermite α (coordLine y.ofLp i s))) (y.ofLp i) -
        (1 / 2 : ℝ) * (y.ofLp i *
          deriv (fun s ↦ mvRescaledHermite α (coordLine y.ofLp i s)) (y.ofLp i)) =
      -((α i : ℝ) / 2) * mvRescaledHermite α (WithLp.toLp 2 y.ofLp) := fun i ↦ by
    simp_rw [mvRescaledHermite_coordLine]
    set P : ℝ := ∏ j ∈ Finset.univ.erase i, rescaledHermite (α j) (y.ofLp j)
    have hd1 := (contDiff_rescaledHermite (α i) (k := 1)).differentiable one_ne_zero
    have hd2 : Differentiable ℝ (deriv (rescaledHermite (α i))) := by
      simpa [Function.iterate_one] using
        ((contDiff_rescaledHermite (α i) (k := 2)).iterate_deriv' 1 1).differentiable one_ne_zero
    have h1 : deriv (fun s ↦ rescaledHermite (α i) s * P) =
        fun s ↦ deriv (rescaledHermite (α i)) s * P := funext fun s ↦ deriv_mul_const (hd1 s) P
    have h2 : deriv (deriv (fun s ↦ rescaledHermite (α i) s * P)) (y.ofLp i) =
        deriv (deriv (rescaledHermite (α i))) (y.ofLp i) * P := by
      rw [h1, deriv_mul_const (hd2 (y.ofLp i)) P]
    have hprod : rescaledHermite (α i) (y.ofLp i) * P =
        mvRescaledHermite α (WithLp.toLp 2 y.ofLp) := by
      rw [mvRescaledHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [h2, h1, show deriv (deriv (rescaledHermite (α i))) (y.ofLp i) * P -
        (1 / 2 : ℝ) * (y.ofLp i * (deriv (rescaledHermite (α i)) (y.ofLp i) * P)) =
      (deriv (deriv (rescaledHermite (α i))) (y.ofLp i) -
        (y.ofLp i / 2) * deriv (rescaledHermite (α i)) (y.ofLp i)) * P by ring,
      deriv_deriv_rescaledHermite_sub, mul_assoc, hprod]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, Finset.sum_neg_distrib,
    ← Finset.sum_div]

/-- **Multivariate Hermite eigenfunction theorem** for `ornsteinUhlenbeckShiftOp`:
`ℒ (H̃_α)(y) = (1 - (∑ i, α_i) / 2) * H̃_α(y)`. -/
theorem ornsteinUhlenbeckShiftOp_mvRescaledHermite {n : ℕ} (α : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckShiftOp (mvRescaledHermite α) y =
      (1 - (∑ i, α i : ℝ) / 2) * mvRescaledHermite α y := by
  rw [ornsteinUhlenbeckShiftOp_apply, ornsteinUhlenbeckDriftOp_mvRescaledHermite]; ring

/-- Exact `L^2_ρ` inner product of multivariate rescaled Hermite polynomials:
`∫ H̃_α(y) H̃_β(y) ρ(y) dy = ∏_i (2^{α_i} α_i!)` if `α = β`, and `0` if `α ≠ β`. -/
theorem integral_mvRescaledHermite_mul_ouGaussian {n : ℕ} (α β : Fin n → ℕ) :
    ∫ y, mvRescaledHermite α y * mvRescaledHermite β y * TauCeti.PDE.ouGaussian n y =
      if α = β then ∏ i : Fin n, (2 : ℝ) ^ (α i) * ((α i).factorial : ℝ) else 0 := by
  rw [integral_mul_ouGaussian_eq_ouPiMeasure
    (fun y ↦ mvRescaledHermite α y * mvRescaledHermite β y)]
  unfold ouPiMeasure
  rw [show (fun x : Fin n → ℝ ↦ mvRescaledHermite α (WithLp.toLp 2 x) *
      mvRescaledHermite β (WithLp.toLp 2 x)) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, (rescaledHermite (α i) (x i) *
        rescaledHermite (β i) (x i)) from
      funext fun _ ↦ by simp only [mvRescaledHermite_apply, Finset.prod_mul_distrib],
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun i t ↦ rescaledHermite (α i) t * rescaledHermite (β i) t)]
  simp_rw [integral_rescaledHermite_mul_gaussianReal_two]
  by_cases hαβ : α = β
  · subst hαβ; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hαβ h).elim]
    have hex : ∃ i : Fin n, α i ≠ β i := by
      by_contra hall; push Not at hall; exact hαβ (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ (hi h).elim)

/-- **`L^2_ρ` orthogonality of multivariate rescaled Hermite polynomials**:
if `α ≠ β`, then `∫ H̃_α(y) H̃_β(y) ρ(y) dy = 0`. -/
theorem integral_mvRescaledHermite_mul_eq_zero_of_ne {n : ℕ} {α β : Fin n → ℕ} (h : α ≠ β) :
    ∫ y, mvRescaledHermite α y * mvRescaledHermite β y * TauCeti.PDE.ouGaussian n y = 0 := by
  rw [integral_mvRescaledHermite_mul_ouGaussian, ite_eq_right_iff.mpr fun hab ↦ (h hab).elim]

/-- Exact `L^2_ρ` squared norm of `mvRescaledHermite α`: `∫ H̃_α² ρ = ∏_i 2^{α_i} α_i!`. -/
theorem integral_mvRescaledHermite_sq_ouGaussian {n : ℕ} (α : Fin n → ℕ) :
    ∫ y, (mvRescaledHermite α y) ^ 2 * TauCeti.PDE.ouGaussian n y =
      ∏ i : Fin n, (2 : ℝ) ^ (α i) * ((α i).factorial : ℝ) := by
  simpa [sq] using integral_mvRescaledHermite_mul_ouGaussian α α

/-- Strict positivity of the `L^2_ρ` squared norm of `mvRescaledHermite α`. -/
theorem integral_mvRescaledHermite_sq_pos {n : ℕ} (α : Fin n → ℕ) :
    0 < ∫ y, (mvRescaledHermite α y) ^ 2 * TauCeti.PDE.ouGaussian n y := by
  rw [integral_mvRescaledHermite_sq_ouGaussian]; exact Finset.prod_pos fun _ _ ↦ by positivity

end RescaledHermite

/-! ### Part 4: Zero-Radius Bridge for `PaperLib.MeasureTheory.shiftedGaussianNorm` -/

/-- At radius `r = 0`, `PaperLib.MeasureTheory.shiftedGaussianNorm q 0 f` reduces to
`(∫ |f y|^q ρ(y) dy)^{1/q}` against `TauCeti.PDE.ouGaussian n`. -/
theorem shiftedGaussianNorm_zero_radius {n : ℕ} {q : ℝ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    PaperLib.MeasureTheory.shiftedGaussianNorm q 0 f =
      (∫ y, |f y| ^ q * TauCeti.PDE.ouGaussian n y) ^ (1 / q) := by
  rw [PaperLib.MeasureTheory.shiftedGaussianNorm_zero_radius_heatKernel]
  simp [TauCeti.PDE.ouGaussian_eq_heatKernel_one]

end MeasureTheory
