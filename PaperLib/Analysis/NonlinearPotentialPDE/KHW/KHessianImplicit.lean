/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianOp
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.HolderCompact
public import PaperLib.Analysis.ParabolicEllipticSchauder.EllipticIsomorphism.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KrylovHarnack
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Holder.Algebra

/-!
# Implicit Function Step for Global $k$-Hessian Equations

Establishes the Banach fixed-point / openness step of the continuity method for the whole-space
$k$-Hessian family $F_k(D^2 u + (\varepsilon - c u + t q) I) = (1 - t) c_k \varepsilon + t f$ in
`C2HolderSpace α (ℝ^{n+1}) ℝ` (`0 < α < 1`):

1. **Ellipticity and Hölder-space bridges**: Cauchy–Schwarz upgrade from symmetric quadratic-form
   ellipticity to `UniformlyEllipticOn`, embedding `c2ToHolderSpace` of `C2HolderSpace` into
   `HolderSpace`, and Pi-space matrix field bounds for `kHessianMatPi`.
2. **Banach fixed-point openness (`exists_open_ball_solution_kHessian`)**: around any solution
   `u₀ : C2HolderSpace α (ℝ^{n+1}) ℝ` at `t₀` whose matrix field stays in
   `kHessianCompactSet k ε M_A`, linearizing via `c2HolderEllipticOperatorCLE` and controlling the
   nonlinear Taylor remainder via `norm_and_holderWith_taylor_remainder_le` yields a contraction on
   a small closed ball in `C2HolderSpace α (ℝ^{n+1}) ℝ` for all `|t - t₀| < δ_t`.

## Main declarations

* `TauCeti.PDE.uniformlyEllipticOn_of_isHermitian_norm_bounds`: bilinear upper bound via symmetric
  positive-definite Cauchy–Schwarz.
* `TauCeti.PDE.c2ToHolderSpace`: embedding of `C2HolderSpace α E ℝ` into `HolderSpace α E ℝ`.
* `TauCeti.PDE.kHessianMatPi`: Pi-space matrix field $D^2 u(x) + (\varepsilon - c(x) u(x) +
  t q(x)) I$ for a `C2HolderSpace` function.
* `TauCeti.PDE.exists_open_ball_solution_kHessian`: openness of the solvable parameter set in
  `C2HolderSpace α (ℝ^{n+1}) ℝ`.

## Source correspondence

* D. Gilbarg & N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 17; D. A. Labutin (2002), Duke Math. J. 111, 1–49; N. C. Phuc & I. E. Verbitsky (2008),
  Ann. of Math. 168, 859–914.
-/

public section

noncomputable section

open Matrix Metric Set Topology
open scoped NNReal BoundedContinuousFunction

namespace TauCeti.PDE

/-! ### 1. Symmetric Ellipticity, `C2HolderSpace → HolderSpace`, and Matrix Fields -/

section ImplicitHelpers

/-- Cauchy–Schwarz for symmetric uniformly elliptic matrices: a symmetric matrix field satisfying
`lam * ‖ξ‖² ≤ ξᵀ a(x) ξ ≤ Lam * ‖ξ‖²` satisfies `UniformlyEllipticOn Ω a lam Lam`. -/
theorem uniformlyEllipticOn_of_isHermitian_norm_bounds {X : Type*} {N : ℕ} {Ω : Set X}
    {a : X → Matrix (Fin N) (Fin N) ℝ} {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hherm : ∀ x ∈ Ω, (a x).IsHermitian)
    (hlo : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N), lam * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp))
    (hhi : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp) ≤ Lam * ‖ξ‖ ^ 2) :
    UniformlyEllipticOn Ω a lam Lam := by
  refine UniformlyEllipticOn.of_bounds hlam hlamLam
    (fun {x} hx ξ ↦ by simpa [Matrix.toQuadraticForm'_apply] using hlo x hx ξ)
    (fun {x} hx η ξ ↦ ?_)
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin N),
      u.ofLp ⬝ᵥ (a x *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (a x *ᵥ u.ofLp) := fun u v ↦ by
    have hA : (a x)ᵀ = a x := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hherm x hx
    calc u.ofLp ⬝ᵥ (a x *ᵥ v.ofLp) = (u.ofLp ᵥ* a x) ⬝ᵥ v.ofLp := dotProduct_mulVec _ _ _
      _ = ((a x)ᵀ *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by rw [Matrix.mulVec_transpose]
      _ = (a x *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by rw [hA]
      _ = v.ofLp ⬝ᵥ (a x *ᵥ u.ofLp) := dotProduct_comm _ _
  have hcs : (η.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp)) ^ 2 ≤
      (η.ofLp ⬝ᵥ (a x *ᵥ η.ofLp)) * (ξ.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp)) := by
    let p : ℝ := η.ofLp ⬝ᵥ (a x *ᵥ η.ofLp)
    let q : ℝ := η.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp)
    let r : ℝ := ξ.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp)
    have hp_nn : 0 ≤ p := (mul_nonneg hlam.le (sq_nonneg _)).trans (hlo x hx η)
    have hquad : ∀ t : ℝ, 0 ≤ p * t ^ 2 + 2 * q * t + r := fun t ↦ by
      have hv : (t • η + ξ).ofLp = t • η.ofLp + ξ.ofLp := by ext i; simp
      have h0 : 0 ≤ (t • η + ξ).ofLp ⬝ᵥ (a x *ᵥ (t • η + ξ).ofLp) :=
        (mul_nonneg hlam.le (sq_nonneg _)).trans (hlo x hx (t • η + ξ))
      have hexp : (t • η + ξ).ofLp ⬝ᵥ (a x *ᵥ (t • η + ξ).ofLp) =
          p * t ^ 2 + 2 * q * t + r := by
        rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          hsymm ξ η]
        simp only [p, q, r, smul_eq_mul]; ring
      linarith
    rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
    · have hq0 : q = 0 := by
        by_contra hqne
        have h1 := hquad (-(r + 1) / (2 * q))
        have h2 : p * (-(r + 1) / (2 * q)) ^ 2 + 2 * q * (-(r + 1) / (2 * q)) + r = -1 := by
          rw [← hp0, zero_mul, zero_add]
          have h2q : 2 * q ≠ 0 := mul_ne_zero two_ne_zero hqne
          field_simp; ring
        linarith
      change q ^ 2 ≤ p * r
      rw [hq0, zero_pow two_ne_zero, ← hp0, zero_mul]
    · have h1 := hquad (-q / p)
      have h2 : p * (-q / p) ^ 2 + 2 * q * (-q / p) + r = (p * r - q ^ 2) / p := by
        have hpne : p ≠ 0 := hp_pos.ne'
        field_simp; ring
      rw [h2, le_div_iff₀ hp_pos, zero_mul] at h1
      linarith
  have hsq : (η.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp)) ^ 2 ≤ (Lam * ‖η‖ * ‖ξ‖) ^ 2 := by
    have hη_nn : 0 ≤ η.ofLp ⬝ᵥ (a x *ᵥ η.ofLp) :=
      (mul_nonneg hlam.le (sq_nonneg _)).trans (hlo x hx η)
    have hξ_nn : 0 ≤ ξ.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp) :=
      (mul_nonneg hlam.le (sq_nonneg _)).trans (hlo x hx ξ)
    calc (η.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp)) ^ 2
        ≤ (η.ofLp ⬝ᵥ (a x *ᵥ η.ofLp)) * (ξ.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp)) := hcs
      _ ≤ (Lam * ‖η‖ ^ 2) * (Lam * ‖ξ‖ ^ 2) :=
          mul_le_mul (hhi x hx η) (hhi x hx ξ) hξ_nn (by positivity)
      _ = (Lam * ‖η‖ * ‖ξ‖) ^ 2 := by ring
  have hnn : 0 ≤ Lam * ‖η‖ * ‖ξ‖ := by positivity
  nlinarith [sq_abs (η.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp)), abs_nonneg (η.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp))]

/-- Embed a `C2HolderSpace α E ℝ` function into `HolderSpace α E ℝ` (for `α ≤ 1`). -/
def c2ToHolderSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    (hα : α ≤ 1) (v : C2HolderSpace α E ℝ) : HolderSpace α E ℝ :=
  holderSpaceOfBounds (M := ‖v‖₊) (K := max (2 * ‖v‖₊) ‖v‖₊)
    v.contDiff_two.continuous
    (fun x ↦ by
      rw [← v.toBoundedContinuousFunction_apply x]
      exact (v.toBoundedContinuousFunction.norm_coe_le_norm x).trans
        v.norm_toBoundedContinuousFunction_le)
    (holderWith_of_norm_le_of_lipschitzWith hα
      (fun x ↦ by
        rw [← v.toBoundedContinuousFunction_apply x]
        exact (v.toBoundedContinuousFunction.norm_coe_le_norm x).trans
          v.norm_toBoundedContinuousFunction_le)
      (lipschitzWith_of_nnNorm_fderiv_le v.differentiable fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, v.fderiv_eq x]
        exact (v.fderiv.norm_coe_le_norm x).trans v.norm_fderiv_le))

@[simp]
theorem c2ToHolderSpace_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    (hα : α ≤ 1) (v : C2HolderSpace α E ℝ) (x : E) :
    c2ToHolderSpace hα v x = v x :=
  holderSpaceOfBounds_apply _ _ _ x

/-- Explicit `HolderSpace` norm bound `‖c2ToHolderSpace hα v‖ ≤ 3 * ‖v‖`. -/
theorem norm_c2ToHolderSpace_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    (hα : α ≤ 1) (v : C2HolderSpace α E ℝ) :
    ‖c2ToHolderSpace hα v‖ ≤ 3 * ‖v‖ := by
  have h := norm_holderSpaceOfBounds_le
    (g := (v : E → ℝ)) (M := ‖v‖₊) (K := max (2 * ‖v‖₊) ‖v‖₊)
    v.contDiff_two.continuous
    (fun x ↦ by
      rw [← v.toBoundedContinuousFunction_apply x]
      exact (v.toBoundedContinuousFunction.norm_coe_le_norm x).trans
        v.norm_toBoundedContinuousFunction_le)
    (holderWith_of_norm_le_of_lipschitzWith hα
      (fun x ↦ by
        rw [← v.toBoundedContinuousFunction_apply x]
        exact (v.toBoundedContinuousFunction.norm_coe_le_norm x).trans
          v.norm_toBoundedContinuousFunction_le)
      (lipschitzWith_of_nnNorm_fderiv_le v.differentiable fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, v.fderiv_eq x]
        exact (v.fderiv.norm_coe_le_norm x).trans v.norm_fderiv_le))
  have hmax : max (2 * ‖v‖₊) ‖v‖₊ = 2 * ‖v‖₊ := max_eq_left (by
    rw [← NNReal.coe_le_coe]; push_cast; linarith [norm_nonneg v])
  change ‖c2ToHolderSpace hα v‖ ≤ 3 * ‖v‖
  calc ‖c2ToHolderSpace hα v‖ ≤ (‖v‖₊ : ℝ) + ((max (2 * ‖v‖₊) ‖v‖₊ : ℝ≥0) : ℝ) := h
    _ = ‖v‖ + 2 * ‖v‖ := by rw [hmax]; push_cast; rfl
    _ = 3 * ‖v‖ := by ring

/-- Pointwise evaluation of a difference in `C2HolderSpace`. -/
theorem c2HolderSpace_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (u v : C2HolderSpace α E F) (x : E) :
    (u - v) x = u x - v x := by
  rw [sub_eq_add_neg, C2HolderSpace.add_apply, ← neg_one_smul ℝ v, C2HolderSpace.smul_apply,
    neg_one_smul, sub_eq_add_neg]

/-- Second derivative linearity for a difference in `C2HolderSpace`. -/
theorem hessianMatrix_c2HolderSpace_sub {N : ℕ} {α : ℝ≥0}
    (u v : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (x : EuclideanSpace ℝ (Fin N))
    (i j : Fin N) :
    euclidHessian ((u - v : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
        EuclideanSpace ℝ (Fin N) → ℝ) x i j =
      euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x i j -
        euclidHessian (v : EuclideanSpace ℝ (Fin N) → ℝ) x i j := by
  have hheq : ∀ w : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ,
      euclidHessian (w : EuclideanSpace ℝ (Fin N) → ℝ) x i j =
        w.secondFDeriv x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun w ↦ by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (w : EuclideanSpace ℝ (Fin N) → ℝ)) x := by
      rw [w.fderiv_eq_fderiv]; exact (w.hasFDerivAt_fderiv x).differentiableAt
    rw [← fderiv_fderiv_single_eq_hessianMatrix hdiff, w.fderiv_eq_fderiv, w.fderiv_fderiv_eq]
  rw [hheq (u - v), hheq u, hheq v, sub_eq_add_neg, C2HolderSpace.secondFDeriv_add,
    ← neg_one_smul ℝ v, C2HolderSpace.secondFDeriv_smul]
  simp only [HolderSpace.add_apply, add_apply, neg_one_smul, HolderSpace.neg_apply, neg_apply,
    sub_eq_add_neg]

/-- Second derivative linearity for a sum in `C2HolderSpace`. -/
theorem hessianMatrix_c2HolderSpace_add {N : ℕ} {α : ℝ≥0}
    (u v : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (x : EuclideanSpace ℝ (Fin N))
    (i j : Fin N) :
    euclidHessian ((u + v : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
        EuclideanSpace ℝ (Fin N) → ℝ) x i j =
      euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x i j +
        euclidHessian (v : EuclideanSpace ℝ (Fin N) → ℝ) x i j := by
  have hheq : ∀ w : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ,
      euclidHessian (w : EuclideanSpace ℝ (Fin N) → ℝ) x i j =
        w.secondFDeriv x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun w ↦ by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (w : EuclideanSpace ℝ (Fin N) → ℝ)) x := by
      rw [w.fderiv_eq_fderiv]; exact (w.hasFDerivAt_fderiv x).differentiableAt
    rw [← fderiv_fderiv_single_eq_hessianMatrix hdiff, w.fderiv_eq_fderiv, w.fderiv_fderiv_eq]
  rw [hheq (u + v), hheq u, hheq v, C2HolderSpace.secondFDeriv_add]
  simp only [HolderSpace.add_apply, add_apply]

/-- Pi-space matrix field $A_t(u)(x) = D^2 u(x) + (\varepsilon - c(x) u(x) + t q(x)) I$ for a
`C2HolderSpace` function `u`. -/
def kHessianMatPi {N : ℕ} {α : ℝ≥0}
    (c q : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (ε t : ℝ)
    (u : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Fin N → Fin N → ℝ :=
  fun i j ↦ euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x i j +
    if i = j then ε - c x * u x + t * q x else 0

@[simp]
theorem kHessianMatPi_apply {N : ℕ} {α : ℝ≥0}
    (c q : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (ε t : ℝ)
    (u : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (x : EuclideanSpace ℝ (Fin N))
    (i j : Fin N) :
    kHessianMatPi c q ε t u x i j =
      euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x i j +
        if i = j then ε - c x * u x + t * q x else 0 := by rfl

/-- `Matrix.of (kHessianMatPi c q ε t u x)` equals the classical matrix
`euclidHessian u x + (ε - c x * u x + t * q x) • 1`. -/
theorem matrixOf_kHessianMatPi {N : ℕ} {α : ℝ≥0}
    (c q : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (ε t : ℝ)
    (u : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Matrix.of (kHessianMatPi c q ε t u x) =
      euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x +
        (ε - c x * u x + t * q x) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  simp only [Matrix.of_apply, kHessianMatPi_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `Matrix.of (kHessianMatPi c q ε t u x)` is symmetric (`IsHermitian`). -/
theorem isHermitian_kHessianMatPi {N : ℕ} {α : ℝ≥0}
    (c q : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (ε t : ℝ)
    (u : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (Matrix.of (kHessianMatPi c q ε t u x)).IsHermitian := by
  rw [matrixOf_kHessianMatPi]
  exact (hessianMatrix_isHermitian_of_contDiffAt (u.contDiff_two.contDiffAt (x := x))).add
    (isHermitian_smul_real Matrix.isHermitian_one _)

/-- Pi-space difference bound (both pointwise sup-norm and global `α`-Hölder constant) for
`kHessianMatPi c q ε t₁ u₁ - kHessianMatPi c q ε t₂ u₂`. -/
theorem norm_and_holderWith_kHessianMatPi_sub {N : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    (c q : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (ε t₁ t₂ : ℝ)
    (u₁ u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
    let B : ℝ≥0 := ⟨(1 + 3 * ‖c‖) * ‖u₁ - u₂‖ + |t₁ - t₂| * ‖q‖, by positivity⟩
    (∀ x, ‖kHessianMatPi c q ε t₁ u₁ x - kHessianMatPi c q ε t₂ u₂ x‖ ≤ B) ∧
    HolderWith B α (fun x ↦ kHessianMatPi c q ε t₁ u₁ x - kHessianMatPi c q ε t₂ u₂ x) := by
  intro B
  let φ : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ :=
    -(c * c2ToHolderSpace hα (u₁ - u₂)) + (t₁ - t₂) • q
  have hφ_norm : ‖φ‖ ≤ 3 * ‖c‖ * ‖u₁ - u₂‖ + |t₁ - t₂| * ‖q‖ := by
    calc ‖φ‖ ≤ ‖-(c * c2ToHolderSpace hα (u₁ - u₂))‖ + ‖(t₁ - t₂) • q‖ := norm_add_le _ _
      _ = ‖c * c2ToHolderSpace hα (u₁ - u₂)‖ + |t₁ - t₂| * ‖q‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖c‖ * ‖c2ToHolderSpace hα (u₁ - u₂)‖ + |t₁ - t₂| * ‖q‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ ‖c‖ * (3 * ‖u₁ - u₂‖) + |t₁ - t₂| * ‖q‖ := by
          gcongr; exact norm_c2ToHolderSpace_le hα (u₁ - u₂)
      _ = 3 * ‖c‖ * ‖u₁ - u₂‖ + |t₁ - t₂| * ‖q‖ := by ring
  have hentry : ∀ x i j, (kHessianMatPi c q ε t₁ u₁ x - kHessianMatPi c q ε t₂ u₂ x) i j =
      euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
        EuclideanSpace ℝ (Fin N) → ℝ) x i j + if i = j then φ x else 0 := fun x i j ↦ by
    simp only [Pi.sub_apply, kHessianMatPi_apply, hessianMatrix_c2HolderSpace_sub,
      φ, HolderSpace.add_apply, HolderSpace.neg_apply, HolderSpace.mul_apply,
      HolderSpace.smul_apply, c2ToHolderSpace_apply, c2HolderSpace_sub_apply, smul_eq_mul]
    split_ifs <;> ring
  have hbd_u := hessianMatrix_bounds_of_c2HolderSpace (u₁ - u₂)
  constructor
  · intro x
    rw [pi_norm_le_iff_of_nonneg B.coe_nonneg]
    intro i
    rw [pi_norm_le_iff_of_nonneg B.coe_nonneg]
    intro j
    rw [Real.norm_eq_abs, hentry x i j]
    have hdiag : |if i = j then φ x else 0| ≤ ‖φ‖ := by
      split_ifs
      · rw [← Real.norm_eq_abs]; exact φ.norm_apply_le x
      · rw [abs_zero]; exact norm_nonneg φ
    calc |euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
              EuclideanSpace ℝ (Fin N) → ℝ) x i j + if i = j then φ x else 0|
        ≤ |euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
              EuclideanSpace ℝ (Fin N) → ℝ) x i j| + |if i = j then φ x else 0| := abs_add_le _ _
      _ ≤ ‖u₁ - u₂‖ + ‖φ‖ := add_le_add (hbd_u.2.2.1 x i j) hdiag
      _ ≤ (1 + 3 * ‖c‖) * ‖u₁ - u₂‖ + |t₁ - t₂| * ‖q‖ := by linarith
  · refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg B.coe_nonneg (by positivity))]
    intro i
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg B.coe_nonneg (by positivity))]
    intro j
    rw [Real.norm_eq_abs]
    change |(kHessianMatPi c q ε t₁ u₁ x - kHessianMatPi c q ε t₂ u₂ x) i j -
        (kHessianMatPi c q ε t₁ u₁ y - kHessianMatPi c q ε t₂ u₂ y) i j| ≤ _
    rw [hentry x i j, hentry y i j]
    have hdiag : |(if i = j then φ x else 0) - (if i = j then φ y else 0)| ≤
        ‖φ‖ * dist x y ^ (α : ℝ) := by
      split_ifs
      · simpa [Real.dist_eq] using φ.holderWith_nnnorm.dist_le x y
      · rw [sub_self, abs_zero]; exact mul_nonneg (norm_nonneg φ) (by positivity)
    have hsplit : (euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
            EuclideanSpace ℝ (Fin N) → ℝ) x i j + if i = j then φ x else 0) -
          (euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
            EuclideanSpace ℝ (Fin N) → ℝ) y i j + if i = j then φ y else 0) =
        (euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
            EuclideanSpace ℝ (Fin N) → ℝ) x i j -
          euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
            EuclideanSpace ℝ (Fin N) → ℝ) y i j) +
        ((if i = j then φ x else 0) - (if i = j then φ y else 0)) := by ring
    rw [hsplit]
    calc |(euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
              EuclideanSpace ℝ (Fin N) → ℝ) x i j -
            euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
              EuclideanSpace ℝ (Fin N) → ℝ) y i j) +
          ((if i = j then φ x else 0) - (if i = j then φ y else 0))|
        ≤ |euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
              EuclideanSpace ℝ (Fin N) → ℝ) x i j -
            euclidHessian ((u₁ - u₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
              EuclideanSpace ℝ (Fin N) → ℝ) y i j| +
          |(if i = j then φ x else 0) - (if i = j then φ y else 0)| := abs_add_le _ _
      _ ≤ ‖u₁ - u₂‖ * dist x y ^ (α : ℝ) + ‖φ‖ * dist x y ^ (α : ℝ) :=
          add_le_add (hbd_u.2.2.2 x y i j) hdiag
      _ = (‖u₁ - u₂‖ + ‖φ‖) * dist x y ^ (α : ℝ) := by ring
      _ ≤ (B : ℝ) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (by
            change ‖u₁ - u₂‖ + ‖φ‖ ≤ (1 + 3 * ‖c‖) * ‖u₁ - u₂‖ + |t₁ - t₂| * ‖q‖
            linarith) (by positivity)

/-- Global `α`-Hölder bound for `kHessianMatPi c q ε t u`. -/
theorem holderWith_kHessianMatPi {N : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    (c q : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (ε t : ℝ)
    (u : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
    HolderWith ⟨(1 + 3 * ‖c‖) * ‖u‖ + |t| * ‖q‖, by positivity⟩ α (kHessianMatPi c q ε t u) := by
  have h := (norm_and_holderWith_kHessianMatPi_sub hα c q ε t 0 u 0).2
  have h0 : ∀ x y, dist (kHessianMatPi c q ε t u x) (kHessianMatPi c q ε t u y) =
      dist (kHessianMatPi c q ε t u x - kHessianMatPi c q ε 0 0 x)
        (kHessianMatPi c q ε t u y - kHessianMatPi c q ε 0 0 y) := fun x y ↦ by
    have hconst : kHessianMatPi c q ε 0 (0 : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) x =
        kHessianMatPi c q ε 0 0 y := by
      ext i j
      simp [kHessianMatPi_apply]
    rw [dist_eq_norm, dist_eq_norm, hconst, sub_sub_sub_cancel_right]
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [h0 x y]
  simpa only [sub_zero] using h.dist_le x y

end ImplicitHelpers

/-! ### 2. Openness of the Solvable Parameter Set via Banach Contraction -/

section OpennessStep

/-- Build the linearized coercive elliptic continuous linear equivalence `L₀` and trace field
`trA₀` at a background solution `u₀` whose matrix field stays in `kHessianCompactSet k ε M_A`. -/
private theorem exists_linearized_cle_kHessian {n k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {ε γ₀ M_A : ℝ} (hε : 0 < ε) (hγ₀ : 0 < γ₀)
    {α₀ : ℝ≥0} (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    (c q : HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hc_lo : ∀ x, γ₀ ≤ c x) {t₀ : ℝ}
    (u₀ : C2HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hu₀_K : ∀ x, Matrix.of (kHessianMatPi c q ε t₀ u₀ x) ∈ kHessianCompactSet k ε M_A) :
    ∃ (L₀CLE : C2HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ ≃L[ℝ]
        HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
      (trA₀ : HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ),
      (∀ x, trA₀ x = (kHessianRpowGrad k (Matrix.of (kHessianMatPi c q ε t₀ u₀ x))).trace) ∧
      (∀ (v : C2HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
          (x : EuclideanSpace ℝ (Fin (n + 1))),
        L₀CLE v x = kHessianRpowGradPi k (kHessianMatPi c q ε t₀ u₀ x)
          (fun i j ↦ euclidHessian (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x i j -
            if i = j then c x * v x else 0)) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let V := Fin (n + 1) → Fin (n + 1) → ℝ
  let A₀ : E → V := kHessianMatPi c q ε t₀ u₀
  let K₀ : Set V := (matrixOfCLM (n + 1)) ⁻¹' kHessianCompactSet k ε M_A
  have hK₀_comp : IsCompact K₀ := isCompact_preimage_kHessianCompactSet ε M_A
  have hK₀_conv : Convex ℝ K₀ := convex_preimage_kHessianCompactSet hk1 hkN ε M_A
  have hK₀_pos : ∀ M ∈ K₀, 0 < elemSymmMatrix k (Matrix.of M) := fun M hM ↦ by
    have hM' : Matrix.of M ∈ kHessianCompactSet k ε M_A := by
      simpa only [K₀, Set.mem_preimage, matrixOfCLM_apply] using hM
    exact ((isStrictKAdmKW_iff k _).mp
      (isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε hM')).2 k hk1 le_rfl
  obtain ⟨D2F, L₂, -, hD2F_has, -, hL₂, -⟩ :=
    exists_deriv_bounds_kHessianRpowPi_on_compact hK₀_comp hK₀_conv hK₀_pos
  have hDF_cont : ContinuousOn (kHessianRpowGradPi (N := n + 1) k) K₀ := fun M hM ↦
    (hD2F_has M hM).continuousAt.continuousWithinAt
  have hDF_lip : ∀ M₁ ∈ K₀, ∀ M₂ ∈ K₀,
      ‖kHessianRpowGradPi k M₁ - kHessianRpowGradPi k M₂‖ ≤ (L₂ : ℝ) * ‖M₁ - M₂‖ :=
    fun M₁ hM₁ M₂ hM₂ ↦
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun M hM ↦ (hD2F_has M hM).hasFDerivWithinAt) hL₂ hK₀_conv hM₂ hM₁
  obtain ⟨C_DF, hC_DF⟩ := hK₀_comp.exists_bound_of_continuousOn hDF_cont
  let M_DF : ℝ≥0 := ⟨max C_DF 0, le_max_right _ _⟩
  have hDF_bd : ∀ M ∈ K₀, ‖kHessianRpowGradPi k M‖ ≤ M_DF := fun M hM ↦
    (hC_DF M hM).trans (le_max_left _ _)
  have hA₀_K0 : ∀ x, A₀ x ∈ K₀ := fun x ↦ by
    simpa only [K₀, Set.mem_preimage, matrixOfCLM_apply] using hu₀_K x
  let H_A₀ : ℝ≥0 := ⟨(1 + 3 * ‖c‖) * ‖u₀‖ + |t₀| * ‖q‖, by positivity⟩
  have hA₀_hol : HolderWith H_A₀ α₀ A₀ := holderWith_kHessianMatPi hα₀1.le c q ε t₀ u₀
  have ha₀_hol : ∀ i j : Fin (n + 1),
      HolderWith (L₂ * H_A₀) α₀ (fun x : E ↦ kHessianRpowGrad k (Matrix.of (A₀ x)) i j) :=
      fun i j ↦ by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    rw [Real.dist_eq]
    calc |kHessianRpowGrad k (Matrix.of (A₀ x)) i j -
            kHessianRpowGrad k (Matrix.of (A₀ y)) i j|
        ≤ ‖kHessianRpowGradPi k (A₀ x) - kHessianRpowGradPi k (A₀ y)‖ :=
          abs_kHessianRpowGrad_sub_le_opNorm (A₀ x) (A₀ y) i j
      _ ≤ (L₂ : ℝ) * ‖A₀ x - A₀ y‖ := hDF_lip (A₀ x) (hA₀_K0 x) (A₀ y) (hA₀_K0 y)
      _ = (L₂ : ℝ) * dist (A₀ x) (A₀ y) := by rw [dist_eq_norm]
      _ ≤ (L₂ : ℝ) * ((H_A₀ : ℝ) * dist x y ^ (α₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (hA₀_hol.dist_le x y) L₂.coe_nonneg
      _ = ((L₂ * H_A₀ : ℝ≥0) : ℝ) * dist x y ^ (α₀ : ℝ) := by push_cast; ring
  let a₀ : Fin (n + 1) → Fin (n + 1) → HolderSpace α₀ E ℝ := fun i j ↦
    holderSpaceOfBounds (M := M_DF) (K := L₂ * H_A₀) ((ha₀_hol i j).continuous hα₀)
      (fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_kHessianRpowGrad_le_opNorm (A₀ x) i j).trans (hDF_bd (A₀ x) (hA₀_K0 x)))
      (ha₀_hol i j)
  have ha₀_apply : ∀ i j x, a₀ i j x = kHessianRpowGrad k (Matrix.of (A₀ x)) i j := fun i j x ↦
    holderSpaceOfBounds_apply _ _ _ x
  let trA₀ : HolderSpace α₀ E ℝ := ∑ i : Fin (n + 1), a₀ i i
  have htrA₀_apply : ∀ x, trA₀ x = (kHessianRpowGrad k (Matrix.of (A₀ x))).trace := fun x ↦ by
    simp only [trA₀, HolderSpace.sum_apply, ha₀_apply, Matrix.trace, Matrix.diag_apply]
  let c₀ : HolderSpace α₀ E ℝ := -(trA₀ * c)
  have hc₀_neg : ∀ x, c₀ x ≤ -γ₀ := fun x ↦ by
    simp only [c₀, HolderSpace.neg_apply, HolderSpace.mul_apply, htrA₀_apply]
    have htr1 : 1 ≤ (kHessianRpowGrad k (Matrix.of (A₀ x))).trace :=
      one_le_trace_kHessianRpowGrad hk1 hkN
        (isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε (hu₀_K x))
    have hprod : γ₀ ≤ (kHessianRpowGrad k (Matrix.of (A₀ x))).trace * c x := by
      have h1 : 1 * γ₀ ≤ (kHessianRpowGrad k (Matrix.of (A₀ x))).trace * c x :=
        mul_le_mul htr1 (hc_lo x) hγ₀.le (zero_le_one.trans htr1)
      linarith
    linarith
  obtain ⟨lam₀, Lam₀, hlam₀, hlam₀Lam₀, hK0_ell⟩ :=
    exists_uniform_ellipticity_kHessianRpowGrad_on_compact (N := n + 1) hk1 hkN
      (isCompact_kHessianCompactSet ε M_A)
      (fun M hM ↦ isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε hM)
  have hEll₀ : UniformlyEllipticOn univ (fun x : E ↦ Matrix.of fun i j ↦ a₀ i j x) lam₀ Lam₀ := by
    have hmat_eq : ∀ x : E, (Matrix.of fun i j ↦ a₀ i j x) =
        kHessianRpowGrad k (Matrix.of (A₀ x)) := fun x ↦ by
      ext i j; simp [ha₀_apply]
    refine uniformlyEllipticOn_of_isHermitian_norm_bounds hlam₀ hlam₀Lam₀ (fun x _ ↦ ?_)
      (fun x _ ξ ↦ ?_) (fun x _ ξ ↦ ?_)
    · rw [hmat_eq x]
      exact kHessianRpowGrad_isHermitian k (isHermitian_kHessianMatPi c q ε t₀ u₀ x)
    · rw [hmat_eq x]
      have hξsq : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [← hξsq]; exact (hK0_ell _ (hu₀_K x) ξ.ofLp).1
    · rw [hmat_eq x]
      have hξsq : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [← hξsq]; exact (hK0_ell _ (hu₀_K x) ξ.ofLp).2
  let L₀CLE := c2HolderEllipticOperatorCLE hα₀ hα₀1 hγ₀ a₀ 0 c₀ hEll₀ hc₀_neg
  refine ⟨L₀CLE, trA₀, htrA₀_apply, fun v x ↦ ?_⟩
  rw [c2HolderEllipticOperatorCLE_apply, c2HolderEllipticOperatorL_apply,
    kHessianRpowGradPi_apply]
  have hsum1 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      a₀ i j x * fderiv ℝ (fderiv ℝ (v : E → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (kHessianRpowGrad k (Matrix.of (A₀ x)) * euclidHessian (v : E → ℝ) x).trace := by
    have heq : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a₀ i j x * fderiv ℝ (fderiv ℝ (v : E → ℝ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          kHessianRpowGrad k (Matrix.of (A₀ x)) i j * fderiv ℝ (fderiv ℝ (v : E → ℝ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [ha₀_apply]
    rw [heq]
    exact sum_mul_fderiv_fderiv_eq_trace_hessianMatrix
      (kHessianRpowGrad_isHermitian k (isHermitian_kHessianMatPi c q ε t₀ u₀ x))
      v.contDiff_two.contDiffAt
  have hsum0 : ∑ i : Fin (n + 1), (0 : Fin (n + 1) → HolderSpace α₀ E ℝ) i x *
      fderiv ℝ (v : E → ℝ) x (EuclideanSpace.single i 1) = 0 := by simp
  have hmat_split : Matrix.of (fun i j : Fin (n + 1) ↦
        euclidHessian (v : E → ℝ) x i j - if i = j then c x * v x else 0) =
      euclidHessian (v : E → ℝ) x - (c x * v x) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; split_ifs <;> ring
  rw [hsum1, hsum0, add_zero, hmat_split, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  simp only [c₀, HolderSpace.neg_apply, HolderSpace.mul_apply, htrA₀_apply]
  ring

/-- Unified `HolderSpace` Taylor remainder bound for `kHessianRpowPi k` on a compact convex subset
`K₁` of Pi-space. -/
private theorem exists_taylor_rem_kHessian {N k : ℕ} (hk1 : 1 ≤ k) {α₀ : ℝ≥0} (hα₀ : 0 < α₀)
    {K₁ : Set (Fin N → Fin N → ℝ)} (hK₁_conv : Convex ℝ K₁)
    (hK₁_pos : ∀ M ∈ K₁, 0 < elemSymmMatrix k (Matrix.of M))
    {D2F : (Fin N → Fin N → ℝ) → (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) →L[ℝ] ℝ}
    {L₂ L₃ : ℝ≥0}
    (hD2F_has : ∀ M ∈ K₁, HasFDerivAt (kHessianRpowGradPi (N := N) k) (D2F M) M)
    (hDF_cont : ContinuousOn (kHessianRpowGradPi (N := N) k) K₁)
    (hD2F_cont : ContinuousOn D2F K₁)
    (hL₂ : ∀ M ∈ K₁, ‖D2F M‖ ≤ L₂)
    (hL₃ : ∀ M₁ ∈ K₁, ∀ M₂ ∈ K₁, ‖D2F M₁ - D2F M₂‖ ≤ L₃ * ‖M₁ - M₂‖)
    {A B A₀ : EuclideanSpace ℝ (Fin N) → (Fin N → Fin N → ℝ)}
    {H_A H_B H_A₀ rB MΔ : ℝ≥0}
    (hA_K : ∀ x, A x ∈ K₁) (hB_K : ∀ x, B x ∈ K₁) (hA₀_K : ∀ x, A₀ x ∈ K₁)
    (hA_hol : HolderWith H_A α₀ A) (hB_hol : HolderWith H_B α₀ B)
    (hA₀_hol : HolderWith H_A₀ α₀ A₀)
    (hrA : ∀ x, ‖A x - A₀ x‖ ≤ rB) (hrB : ∀ x, ‖B x - A₀ x‖ ≤ rB)
    (hHrA : HolderWith rB α₀ (fun x ↦ A x - A₀ x))
    (hHrB : HolderWith rB α₀ (fun x ↦ B x - A₀ x))
    (hΔ : ∀ x, ‖A x - B x‖ ≤ MΔ) (hHΔ : HolderWith MΔ α₀ (fun x ↦ A x - B x)) :
    ∃ rem : HolderSpace α₀ (EuclideanSpace ℝ (Fin N)) ℝ,
      (∀ x, rem x = kHessianRpowPi k (A x) - kHessianRpowPi k (B x) -
        kHessianRpowGradPi k (A₀ x) (A x - B x)) ∧
      ‖rem‖ ≤ (3 * (L₂ : ℝ) + (L₃ : ℝ) * ((H_A : ℝ) + H_B + H_A₀)) * (rB : ℝ) * (MΔ : ℝ) := by
  have hpair := norm_and_holderWith_taylor_remainder_le (α := α₀) hK₁_conv
    (fun M hM ↦ hasFDerivAt_kHessianRpowPi hk1 (hK₁_pos M hM))
    hD2F_has hDF_cont hD2F_cont hL₂ hL₃
    hA_K hB_K hA₀_K hA_hol hB_hol hA₀_hol hrA hrB hHrA hHrB hΔ hHΔ
  let remH : HolderSpace α₀ (EuclideanSpace ℝ (Fin N)) ℝ :=
    holderSpaceOfBounds (M := L₂ * rB * MΔ)
      (K := L₂ * rB * MΔ + (L₂ * rB + L₃ * (H_A + H_B + H_A₀) * rB) * MΔ)
      (hpair.2.continuous hα₀)
      (fun x ↦ by rw [Real.norm_eq_abs]; exact hpair.1 x)
      hpair.2
  refine ⟨remH, fun x ↦ holderSpaceOfBounds_apply _ _ _ x, ?_⟩
  have hnorm := norm_holderSpaceOfBounds_le (M := L₂ * rB * MΔ)
    (K := L₂ * rB * MΔ + (L₂ * rB + L₃ * (H_A + H_B + H_A₀) * rB) * MΔ)
    (hpair.2.continuous hα₀)
    (fun x ↦ by rw [Real.norm_eq_abs]; exact hpair.1 x) hpair.2
  refine hnorm.trans (le_of_eq ?_)
  push_cast
  ring

/-- **Openness step of the continuity method**: around any global `C^{2,α₀}` solution `u₀` at
parameter `t₀` whose matrix field stays in `kHessianCompactSet k ε M_A`, the nonlinear equation
$F_k(D^2 u + (\varepsilon - c u + t q) I) = (1 - t) c_k \varepsilon + t f$ admits a global
`C^{2,α₀}` solution `u` with $A_t(u)(x) \in \Gamma_k$ for all $t$ in an open neighborhood of
`t₀`. -/
theorem exists_open_ball_solution_kHessian {n k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {ε γ₀ M_A : ℝ} (hε : 0 < ε) (hγ₀ : 0 < γ₀)
    {α₀ : ℝ≥0} (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    (c q f : HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hc_lo : ∀ x, γ₀ ≤ c x)
    {t₀ : ℝ} (u₀ : C2HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hu₀_K : ∀ x, euclidHessian (u₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
      (ε - c x * u₀ x + t₀ * q x) • 1 ∈ kHessianCompactSet k ε M_A)
    (hu₀_eq : ∀ x, kHessianRpow k (euclidHessian (u₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
      (ε - c x * u₀ x + t₀ * q x) • 1) =
      (1 - t₀) * ((Nat.choose (n + 1) k : ℝ) ^ ((k : ℝ)⁻¹) * ε) + t₀ * f x) :
    ∃ δ_t : ℝ, 0 < δ_t ∧
      ∀ t : ℝ, |t - t₀| < δ_t →
        ∃ u : C2HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
          (∀ x, IsKAdmissibleMatrix k
            (euclidHessian (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
              (ε - c x * u x + t * q x) • 1)) ∧
          (∀ x, kHessianRpow k
            (euclidHessian (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
              (ε - c x * u x + t * q x) • 1) =
            (1 - t) * ((Nat.choose (n + 1) k : ℝ) ^ ((k : ℝ)⁻¹) * ε) + t * f x) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let V := Fin (n + 1) → Fin (n + 1) → ℝ
  set ck : ℝ := (Nat.choose (n + 1) k : ℝ) ^ ((k : ℝ)⁻¹)
  let A₀ : E → V := kHessianMatPi c q ε t₀ u₀
  have hA₀_K0 : ∀ x, Matrix.of (A₀ x) ∈ kHessianCompactSet k ε M_A := fun x ↦ by
    rw [matrixOf_kHessianMatPi]; exact hu₀_K x
  -- Step 1: Compact convex neighborhood `K₁` in Pi-space and `C^{2,1}` derivative bounds on `K₁`.
  obtain ⟨δ_K, hδ_K_pos, hball_K⟩ :=
    exists_pos_ball_pi_subset_kHessianCompactSet (N := n + 1) hk1 hkN (M := M_A) hε
  let K₁ : Set V := (matrixOfCLM (n + 1)) ⁻¹' kHessianCompactSet k (ε / 2) (M_A + 1)
  have hK₁_comp : IsCompact K₁ := isCompact_preimage_kHessianCompactSet (ε / 2) (M_A + 1)
  have hK₁_conv : Convex ℝ K₁ := convex_preimage_kHessianCompactSet hk1 hkN (ε / 2) (M_A + 1)
  have hK₁_strict : ∀ M ∈ K₁, IsStrictKAdmKW k (Matrix.of M) := fun M hM ↦ by
    have hM' : Matrix.of M ∈ kHessianCompactSet k (ε / 2) (M_A + 1) := by
      simpa only [K₁, Set.mem_preimage, matrixOfCLM_apply] using hM
    exact isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN (half_pos hε) hM'
  have hK₁_pos : ∀ M ∈ K₁, 0 < elemSymmMatrix k (Matrix.of M) := fun M hM ↦
    ((isStrictKAdmKW_iff k _).mp (hK₁_strict M hM)).2 k hk1 le_rfl
  obtain ⟨D2F, L₂, L₃, hD2F_has, hD2F_cont, hL₂, hL₃⟩ :=
    exists_deriv_bounds_kHessianRpowPi_on_compact hK₁_comp hK₁_conv hK₁_pos
  have hDF_cont : ContinuousOn (kHessianRpowGradPi (N := n + 1) k) K₁ := fun M hM ↦
    (hD2F_has M hM).continuousAt.continuousWithinAt
  have hA₀_K1 : ∀ x, A₀ x ∈ K₁ := fun x ↦ by
    have h0 := hball_K (A₀ x) (hA₀_K0 x) 0 (by
      have h0m : Matrix.of (0 : V) = 0 := rfl
      rw [h0m]; exact Matrix.isHermitian_zero) (by simpa using hδ_K_pos)
    simpa only [K₁, Set.mem_preimage, matrixOfCLM_apply, add_zero] using h0
  let H_A₀ : ℝ≥0 := ⟨(1 + 3 * ‖c‖) * ‖u₀‖ + |t₀| * ‖q‖, by positivity⟩
  have hA₀_hol : HolderWith H_A₀ α₀ A₀ := holderWith_kHessianMatPi hα₀1.le c q ε t₀ u₀
  -- Step 2: Obtain linearized operator `L₀CLE` and trace field `trA₀`.
  obtain ⟨L₀CLE, trA₀, htrA₀_apply, hL₀_apply⟩ :=
    exists_linearized_cle_kHessian hk1 hkN hε hγ₀ hα₀ hα₀1 c q hc_lo u₀ hA₀_K0
  let L₀inv : HolderSpace α₀ E ℝ →L[ℝ] C2HolderSpace α₀ E ℝ := L₀CLE.symm.toContinuousLinearMap
  -- Step 3: Quantitative constants for the contraction on `closedBall 0 r`.
  set C_inv : ℝ := ‖L₀inv‖
  have hC_inv_nn : 0 ≤ C_inv := norm_nonneg L₀inv
  let g_lin : HolderSpace α₀ E ℝ := f - HolderSpace.const (ck * ε) - trA₀ * q
  set C_lin : ℝ := ‖g_lin‖
  have hC_lin_nn : 0 ≤ C_lin := norm_nonneg g_lin
  set C_A : ℝ := 1 + 3 * ‖c‖
  have hC_A_pos : 0 < C_A := by positivity
  set C_q : ℝ := ‖q‖
  have hC_q_nn : 0 ≤ C_q := norm_nonneg q
  set K_H : ℝ := 3 * H_A₀ + 2 * (C_A + C_q)
  have hK_H_nn : 0 ≤ K_H := by positivity
  set C_quad : ℝ := (3 * (L₂ : ℝ) + (L₃ : ℝ) * K_H) * (C_A + C_q) ^ 2
  have hC_quad_nn : 0 ≤ C_quad := by positivity
  set r : ℝ := min (min 1 (δ_K / (2 * (C_A + C_q + 1))))
    (1 / (4 * (C_inv + 1) * (C_quad + 1)))
  have hr_pos : 0 < r :=
    lt_min (lt_min zero_lt_one (div_pos hδ_K_pos (by positivity)))
      (div_pos zero_lt_one (by positivity))
  have hr_le1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_K : (C_A + C_q) * r < δ_K / 2 := by
    have hr1 : r ≤ δ_K / (2 * (C_A + C_q + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    calc (C_A + C_q) * r ≤ (C_A + C_q) * (δ_K / (2 * (C_A + C_q + 1))) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ < (C_A + C_q + 1) * (δ_K / (2 * (C_A + C_q + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hδ_K_pos (by positivity))
      _ = δ_K / 2 := by
          have hne : C_A + C_q + 1 ≠ 0 := by positivity
          field_simp
  have hr_contr : C_inv * C_quad * (2 * r) ≤ 1 / 2 := by
    have hr2 : r ≤ 1 / (4 * (C_inv + 1) * (C_quad + 1)) := min_le_right _ _
    have h1 : C_inv * C_quad * (2 * r) ≤
        (C_inv + 1) * (C_quad + 1) * (2 * (1 / (4 * (C_inv + 1) * (C_quad + 1)))) := by
      gcongr <;> linarith
    have h2 : (C_inv + 1) * (C_quad + 1) *
        (2 * (1 / (4 * (C_inv + 1) * (C_quad + 1)))) = 1 / 2 := by
      have hne1 : C_inv + 1 ≠ 0 := by positivity
      have hne2 : C_quad + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith
  set δ_t : ℝ := min r (r / (2 * (C_inv + 1) * (C_lin + C_quad + 1)))
  have hδ_t_pos : 0 < δ_t := lt_min hr_pos (div_pos hr_pos (by positivity))
  refine ⟨δ_t, hδ_t_pos, fun t ht ↦ ?_⟩
  have ht_le_r : |t - t₀| ≤ r := ht.le.trans (min_le_left _ _)
  have ht_small : C_inv * (C_lin * |t - t₀| + C_quad * |t - t₀| ^ 2) ≤ r / 2 := by
    have ht_le1 : |t - t₀| ≤ 1 := ht_le_r.trans hr_le1
    have ht_sq : |t - t₀| ^ 2 ≤ |t - t₀| := by
      rw [sq]; exact (mul_le_mul_of_nonneg_left ht_le1 (abs_nonneg _)).trans (by rw [mul_one])
    have hbound : |t - t₀| ≤ r / (2 * (C_inv + 1) * (C_lin + C_quad + 1)) :=
      ht.le.trans (min_le_right _ _)
    calc C_inv * (C_lin * |t - t₀| + C_quad * |t - t₀| ^ 2)
        ≤ C_inv * (C_lin * |t - t₀| + C_quad * |t - t₀|) := by gcongr
      _ ≤ (C_inv + 1) * ((C_lin + C_quad + 1) * |t - t₀|) := by
          have h1 : C_lin * |t - t₀| + C_quad * |t - t₀| ≤ (C_lin + C_quad + 1) * |t - t₀| := by
            have hadd : C_lin + C_quad ≤ C_lin + C_quad + 1 := by linarith
            calc C_lin * |t - t₀| + C_quad * |t - t₀| = (C_lin + C_quad) * |t - t₀| := by ring
              _ ≤ (C_lin + C_quad + 1) * |t - t₀| :=
                  mul_le_mul_of_nonneg_right hadd (abs_nonneg _)
          exact mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ ≤ (C_inv + 1) * ((C_lin + C_quad + 1) *
            (r / (2 * (C_inv + 1) * (C_lin + C_quad + 1)))) := by gcongr
      _ = r / 2 := by
          have hne1 : C_inv + 1 ≠ 0 := by positivity
          have hne2 : C_lin + C_quad + 1 ≠ 0 := by positivity
          field_simp
  -- Step 4: Bounds on `At v` and Taylor remainders via `exists_taylor_rem_kHessian`.
  let At : C2HolderSpace α₀ E ℝ → E → V := fun v ↦ kHessianMatPi c q ε t (u₀ + v)
  have hAt_sub_le : ∀ v : C2HolderSpace α₀ E ℝ, ‖v‖ ≤ r →
      (1 + 3 * ‖c‖) * ‖u₀ + v - u₀‖ + |t - t₀| * ‖q‖ ≤ (C_A + C_q) * r := fun v hv ↦ by
    rw [add_sub_cancel_left]
    have h1 : C_A * ‖v‖ ≤ C_A * r := mul_le_mul_of_nonneg_left hv hC_A_pos.le
    have h2 : |t - t₀| * C_q ≤ r * C_q := mul_le_mul_of_nonneg_right ht_le_r hC_q_nn
    dsimp only [C_A, C_q] at h1 h2 ⊢
    linarith
  have hAt_K1 : ∀ v : C2HolderSpace α₀ E ℝ, ‖v‖ ≤ r → ∀ x, At v x ∈ K₁ := fun v hv x ↦ by
    have hsub_bd := (norm_and_holderWith_kHessianMatPi_sub hα₀1.le c q ε t t₀ (u₀ + v) u₀).1 x
    have hnorm_lt : ‖At v x - A₀ x‖ < δ_K :=
      ((hsub_bd.trans (hAt_sub_le v hv)).trans_lt hr_K).trans (half_lt_self hδ_K_pos)
    have hherm_sub : (Matrix.of (At v x - A₀ x)).IsHermitian := by
      have hof : Matrix.of (At v x - A₀ x) = Matrix.of (At v x) - Matrix.of (A₀ x) := rfl
      rw [hof]
      exact (isHermitian_kHessianMatPi c q ε t (u₀ + v) x).sub
        (isHermitian_kHessianMatPi c q ε t₀ u₀ x)
    have hmem := hball_K (A₀ x) (hA₀_K0 x) (At v x - A₀ x) hherm_sub hnorm_lt
    simpa only [K₁, Set.mem_preimage, matrixOfCLM_apply, add_sub_cancel] using hmem
  let H_At : ℝ≥0 := ⟨H_A₀ + (C_A + C_q), by positivity⟩
  have hAt_hol : ∀ v : C2HolderSpace α₀ E ℝ, ‖v‖ ≤ r → HolderWith H_At α₀ (At v) := fun v hv ↦ by
    have hsub := (norm_and_holderWith_kHessianMatPi_sub hα₀1.le c q ε t t₀ (u₀ + v) u₀).2
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    have htri : dist (At v x) (At v y) ≤
        dist (A₀ x) (A₀ y) + dist (At v x - A₀ x) (At v y - A₀ y) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have heq : At v x - At v y = (A₀ x - A₀ y) + ((At v x - A₀ x) - (At v y - A₀ y)) := by abel
      rw [heq]; exact norm_add_le _ _
    have h2 : dist (At v x - A₀ x) (At v y - A₀ y) ≤ (C_A + C_q) * dist x y ^ (α₀ : ℝ) := by
      refine (hsub.dist_le x y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (hAt_sub_le v hv).trans
        ((mul_le_mul_of_nonneg_left hr_le1 (by positivity)).trans (by rw [mul_one]))
    calc dist (At v x) (At v y)
        ≤ (H_A₀ : ℝ) * dist x y ^ (α₀ : ℝ) + (C_A + C_q) * dist x y ^ (α₀ : ℝ) :=
          htri.trans (add_le_add (hA₀_hol.dist_le x y) h2)
      _ = (H_At : ℝ) * dist x y ^ (α₀ : ℝ) := by
          have hHAt_coe : (H_At : ℝ) = (H_A₀ : ℝ) + (C_A + C_q) := rfl
          rw [hHAt_coe]; ring
  have hHAt_coe : (H_At : ℝ) = (H_A₀ : ℝ) + (C_A + C_q) := rfl
  have htaylor_pair : ∀ (v w : C2HolderSpace α₀ E ℝ), ‖v‖ ≤ r → ‖w‖ ≤ r →
      ∃ rem : HolderSpace α₀ E ℝ,
        (∀ x, rem x = kHessianRpowPi k (At v x) - kHessianRpowPi k (At w x) -
          kHessianRpowGradPi k (A₀ x) (At v x - At w x)) ∧
        ‖rem‖ ≤ C_quad * (2 * r) * ‖v - w‖ := fun v w hv hw ↦ by
    let rB : ℝ≥0 := ⟨(C_A + C_q) * r, by positivity⟩
    let MΔ : ℝ≥0 := ⟨C_A * ‖v - w‖, by positivity⟩
    have hsub_v := norm_and_holderWith_kHessianMatPi_sub hα₀1.le c q ε t t₀ (u₀ + v) u₀
    have hsub_w := norm_and_holderWith_kHessianMatPi_sub hα₀1.le c q ε t t₀ (u₀ + w) u₀
    have hsub_vw := norm_and_holderWith_kHessianMatPi_sub hα₀1.le c q ε t t (u₀ + v) (u₀ + w)
    have hle_v : (1 + 3 * ‖c‖) * ‖u₀ + v - u₀‖ + |t - t₀| * ‖q‖ ≤ (rB : ℝ) := hAt_sub_le v hv
    have hle_w : (1 + 3 * ‖c‖) * ‖u₀ + w - u₀‖ + |t - t₀| * ‖q‖ ≤ (rB : ℝ) := hAt_sub_le w hw
    have hle_vw : (1 + 3 * ‖c‖) * ‖u₀ + v - (u₀ + w)‖ + |t - t| * ‖q‖ ≤ (MΔ : ℝ) := by
      have huvw : u₀ + v - (u₀ + w) = v - w := by abel
      rw [huvw, sub_self, abs_zero, zero_mul, add_zero]; rfl
    obtain ⟨rem, hrem_eq, hrem_norm⟩ := exists_taylor_rem_kHessian hk1 hα₀ hK₁_conv hK₁_pos
      hD2F_has hDF_cont hD2F_cont hL₂ hL₃
      (hAt_K1 v hv) (hAt_K1 w hw) hA₀_K1 (hAt_hol v hv) (hAt_hol w hw) hA₀_hol
      (fun x ↦ (hsub_v.1 x).trans hle_v)
      (fun x ↦ (hsub_w.1 x).trans hle_w)
      (hsub_v.2.mono hle_v) (hsub_w.2.mono hle_w)
      (fun x ↦ (hsub_vw.1 x).trans hle_vw) (hsub_vw.2.mono hle_vw)
    refine ⟨rem, hrem_eq, hrem_norm.trans ?_⟩
    have hsum_H : (H_At : ℝ) + (H_At : ℝ) + (H_A₀ : ℝ) = K_H := by
      rw [hHAt_coe]; dsimp only [K_H]; ring
    rw [hsum_H]
    have hCA_le : C_A ≤ C_A + C_q := le_add_of_nonneg_right hC_q_nn
    have hr2 : r ≤ 2 * r := by linarith [hr_pos]
    have h1 : (rB : ℝ) * (MΔ : ℝ) ≤ (C_A + C_q) ^ 2 * (2 * r) * ‖v - w‖ := by
      change ((C_A + C_q) * r) * (C_A * ‖v - w‖) ≤ (C_A + C_q) ^ 2 * (2 * r) * ‖v - w‖
      have ha : (C_A + C_q) * C_A * r ≤ (C_A + C_q) ^ 2 * (2 * r) := by
        rw [sq]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hCA_le (by positivity)) hr2
          hr_pos.le (by positivity)
      calc ((C_A + C_q) * r) * (C_A * ‖v - w‖) = ((C_A + C_q) * C_A * r) * ‖v - w‖ := by ring
        _ ≤ ((C_A + C_q) ^ 2 * (2 * r)) * ‖v - w‖ :=
            mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ = (C_A + C_q) ^ 2 * (2 * r) * ‖v - w‖ := by ring
    calc (3 * (L₂ : ℝ) + (L₃ : ℝ) * K_H) * (rB : ℝ) * (MΔ : ℝ)
        = (3 * (L₂ : ℝ) + (L₃ : ℝ) * K_H) * ((rB : ℝ) * (MΔ : ℝ)) := by ring
      _ ≤ (3 * (L₂ : ℝ) + (L₃ : ℝ) * K_H) * ((C_A + C_q) ^ 2 * (2 * r) * ‖v - w‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_quad * (2 * r) * ‖v - w‖ := by dsimp only [C_quad]; ring
  have h0_le_r : ‖(0 : C2HolderSpace α₀ E ℝ)‖ ≤ r := by rw [norm_zero]; exact hr_pos.le
  have htaylor_zero : ∃ rem₀ : HolderSpace α₀ E ℝ,
      (∀ x, rem₀ x = kHessianRpowPi k (At 0 x) - kHessianRpowPi k (A₀ x) -
        kHessianRpowGradPi k (A₀ x) (At 0 x - A₀ x)) ∧
      ‖rem₀‖ ≤ C_quad * |t - t₀| ^ 2 := by
    let r0 : ℝ≥0 := ⟨C_q * |t - t₀|, by positivity⟩
    have hr0_coe : (r0 : ℝ) = C_q * |t - t₀| := rfl
    have hsub0 := norm_and_holderWith_kHessianMatPi_sub hα₀1.le c q ε t t₀ (u₀ + 0) u₀
    have hle0 : (1 + 3 * ‖c‖) * ‖u₀ + 0 - u₀‖ + |t - t₀| * ‖q‖ ≤ (r0 : ℝ) := by
      change _ ≤ C_q * |t - t₀|
      rw [add_zero, sub_self, norm_zero, mul_zero, zero_add]; dsimp only [C_q]; linarith
    obtain ⟨rem₀, hrem₀_eq, hrem₀_norm⟩ := exists_taylor_rem_kHessian hk1 hα₀ hK₁_conv hK₁_pos
      hD2F_has hDF_cont hD2F_cont hL₂ hL₃
      (hAt_K1 0 h0_le_r) hA₀_K1 hA₀_K1 (hAt_hol 0 h0_le_r) hA₀_hol hA₀_hol
      (fun x ↦ (hsub0.1 x).trans hle0) (fun x ↦ by simp)
      (hsub0.2.mono hle0)
      (holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ by
        simp only [sub_self, dist_self]; positivity))
      (fun x ↦ (hsub0.1 x).trans hle0) (hsub0.2.mono hle0)
    refine ⟨rem₀, hrem₀_eq, hrem₀_norm.trans ?_⟩
    have hH_le : (H_At : ℝ) + (H_A₀ : ℝ) + (H_A₀ : ℝ) ≤ K_H := by
      rw [hHAt_coe]; dsimp only [K_H]; linarith [hC_A_pos, hC_q_nn]
    have h1 : 3 * (L₂ : ℝ) + (L₃ : ℝ) * ((H_At : ℝ) + H_A₀ + H_A₀) ≤
        3 * (L₂ : ℝ) + (L₃ : ℝ) * K_H :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hH_le L₃.coe_nonneg)
    have hCq_le : C_q ^ 2 ≤ (C_A + C_q) ^ 2 := by
      have hc : C_q ≤ C_A + C_q := by linarith [hC_A_pos]
      rw [sq, sq]; exact mul_le_mul hc hc hC_q_nn (by positivity)
    have hr0_sq : (r0 : ℝ) * (r0 : ℝ) = C_q ^ 2 * |t - t₀| ^ 2 := by
      rw [hr0_coe]; ring
    calc (3 * (L₂ : ℝ) + (L₃ : ℝ) * ((H_At : ℝ) + H_A₀ + H_A₀)) * (r0 : ℝ) * (r0 : ℝ)
        = (3 * (L₂ : ℝ) + (L₃ : ℝ) * ((H_At : ℝ) + H_A₀ + H_A₀)) * (C_q ^ 2 * |t - t₀| ^ 2) := by
            rw [mul_assoc, hr0_sq]
      _ ≤ (3 * (L₂ : ℝ) + (L₃ : ℝ) * K_H) * ((C_A + C_q) ^ 2 * |t - t₀| ^ 2) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right hCq_le (sq_nonneg _))
              (by positivity) (by positivity)
      _ = C_quad * |t - t₀| ^ 2 := by dsimp only [C_quad]; ring
  -- Step 5: Define contraction `Φ` on `s = closedBall 0 r` and apply Banach fixed-point theorem.
  classical
  obtain ⟨rem₀, hrem₀_apply, hrem₀_norm⟩ := htaylor_zero
  let R_t : ∀ v : C2HolderSpace α₀ E ℝ, ‖v‖ ≤ r → HolderSpace α₀ E ℝ := fun v hv ↦
    (t - t₀) • g_lin - (Classical.choose (htaylor_pair v 0 hv h0_le_r) + rem₀)
  have hR_t_apply : ∀ (v : C2HolderSpace α₀ E ℝ) (hv : ‖v‖ ≤ r) (x : E),
      R_t v hv x = (t - t₀) * g_lin x -
        (kHessianRpowPi k (At v x) - kHessianRpowPi k (A₀ x) -
          kHessianRpowGradPi k (A₀ x) (At v x - A₀ x)) := fun v hv x ↦ by
    have hspec := (Classical.choose_spec (htaylor_pair v 0 hv h0_le_r)).1 x
    have hlin : kHessianRpowGradPi k (A₀ x) (At v x - A₀ x) =
        kHessianRpowGradPi k (A₀ x) (At v x - At 0 x) +
        kHessianRpowGradPi k (A₀ x) (At 0 x - A₀ x) := by
      rw [← map_add]; congr 1; abel
    simp only [R_t, HolderSpace.sub_apply, HolderSpace.smul_apply, HolderSpace.add_apply,
      smul_eq_mul, hspec, hrem₀_apply x, hlin]
    ring
  have hR_t_sub : ∀ (v w : C2HolderSpace α₀ E ℝ) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r),
      ‖R_t v hv - R_t w hw‖ ≤ C_quad * (2 * r) * ‖v - w‖ := fun v w hv hw ↦ by
    obtain ⟨rem_vw, hrem_vw_apply, hrem_vw_norm⟩ := htaylor_pair v w hv hw
    have heq : R_t v hv - R_t w hw = -rem_vw := by
      ext x
      have hlin : kHessianRpowGradPi k (A₀ x) (At v x - At w x) =
          kHessianRpowGradPi k (A₀ x) (At v x - A₀ x) -
          kHessianRpowGradPi k (A₀ x) (At w x - A₀ x) := by
        rw [← map_sub]; congr 1; abel
      simp only [HolderSpace.sub_apply, HolderSpace.neg_apply, hR_t_apply v hv x,
        hR_t_apply w hw x, hrem_vw_apply x, hlin]
      ring
    rw [heq, norm_neg]
    exact hrem_vw_norm
  let s : Set (C2HolderSpace α₀ E ℝ) := Metric.closedBall 0 r
  let Φ : C2HolderSpace α₀ E ℝ → C2HolderSpace α₀ E ℝ := fun v ↦
    if hv : ‖v‖ ≤ r then L₀inv (R_t v hv) else 0
  have hΦ_lip : ∀ v ∈ s, ∀ w ∈ s, ‖Φ v - Φ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖ := fun v hv w hw ↦ by
    have hv' : ‖v‖ ≤ r := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hv
    have hw' : ‖w‖ ≤ r := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hw
    simp only [Φ, hv', hw', ↓reduceDIte, ← map_sub]
    calc ‖L₀inv (R_t v hv' - R_t w hw')‖
        ≤ C_inv * ‖R_t v hv' - R_t w hw'‖ := L₀inv.le_opNorm _
      _ ≤ C_inv * (C_quad * (2 * r) * ‖v - w‖) :=
          mul_le_mul_of_nonneg_left (hR_t_sub v w hv' hw') hC_inv_nn
      _ = (C_inv * C_quad * (2 * r)) * ‖v - w‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v - w‖ := mul_le_mul_of_nonneg_right hr_contr (norm_nonneg _)
  have hΦ_zero : ‖Φ 0‖ ≤ r / 2 := by
    have hrem_zero : Classical.choose (htaylor_pair 0 0 h0_le_r h0_le_r) = 0 := by
      ext x
      have hspec := (Classical.choose_spec (htaylor_pair 0 0 h0_le_r h0_le_r)).1 x
      rw [hspec, sub_self, sub_self, map_zero, sub_zero, HolderSpace.zero_apply]
    have hR0 : R_t 0 h0_le_r = (t - t₀) • g_lin - rem₀ := by
      simp only [R_t, hrem_zero, zero_add]
    simp only [Φ, h0_le_r, ↓reduceDIte, hR0]
    calc ‖L₀inv ((t - t₀) • g_lin - rem₀)‖
        ≤ C_inv * ‖(t - t₀) • g_lin - rem₀‖ := L₀inv.le_opNorm _
      _ ≤ C_inv * (‖(t - t₀) • g_lin‖ + ‖rem₀‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC_inv_nn
      _ ≤ C_inv * (C_lin * |t - t₀| + C_quad * |t - t₀| ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hrem₀_norm) hC_inv_nn
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
      _ ≤ r / 2 := ht_small
  have h0s : (0 : C2HolderSpace α₀ E ℝ) ∈ s := by
    simp [s, Metric.mem_closedBall, hr_pos.le]
  have hmaps : Set.MapsTo Φ s s := fun v hv ↦ by
    have hv' : ‖v‖ ≤ r := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hv
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖Φ v‖ = ‖(Φ v - Φ 0) + Φ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖Φ v - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖v - 0‖ + r / 2 := add_le_add (hΦ_lip v hv 0 h0s) hΦ_zero
      _ ≤ (1 / 2 : ℝ) * r + r / 2 := by rw [sub_zero]; linarith
      _ = r := by ring
  let K_c : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hcontr : ContractingWith K_c (hmaps.restrict Φ s s) := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun ⟨v, hv⟩ ⟨w, hw⟩ ↦ ?_
    change dist (Φ v) (Φ w) ≤ (1 / 2 : ℝ) * dist v w
    rw [dist_eq_norm, dist_eq_norm]
    exact hΦ_lip v hv w hw
  obtain ⟨v, hv_mem, hv_fix, -, -⟩ :=
    hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps h0s (edist_ne_top _ _)
  have hv_norm : ‖v‖ ≤ r := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hv_mem
  have hv_eq_symm : L₀CLE.symm (R_t v hv_norm) = v := by
    have hfix : Φ v = v := hv_fix
    simpa only [Φ, hv_norm, ↓reduceDIte, L₀inv, ContinuousLinearEquiv.coe_coe] using hfix
  have hv_L₀ : L₀CLE v = R_t v hv_norm := by
    have h := congrArg L₀CLE hv_eq_symm
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm
  -- Step 6: Verify `u = u₀ + v` solves the nonlinear equation and lies in `Γ_k`.
  refine ⟨u₀ + v, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hstrict : IsStrictKAdmKW k (Matrix.of (At v x)) :=
      hK₁_strict (At v x) (hAt_K1 v hv_norm x)
    rw [matrixOf_kHessianMatPi] at hstrict
    exact hstrict.isKAdmissibleMatrix
  · have hL₀_x : L₀CLE v x = R_t v hv_norm x := by rw [hv_L₀]
    have hAt_sub : At v x - A₀ x =
        (fun i j ↦ euclidHessian (v : E → ℝ) x i j - if i = j then c x * v x else 0) +
        (fun i j ↦ if i = j then (t - t₀) * q x else 0) := by
      ext i j
      have hhess : euclidHessian ((u₀ + v : C2HolderSpace α₀ E ℝ) : E → ℝ) x i j =
          euclidHessian (u₀ : E → ℝ) x i j + euclidHessian (v : E → ℝ) x i j :=
        hessianMatrix_c2HolderSpace_add u₀ v x i j
      change At v x i j - A₀ x i j =
        (euclidHessian (v : E → ℝ) x i j - if i = j then c x * v x else 0) +
        (if i = j then (t - t₀) * q x else 0)
      simp only [At, A₀, kHessianMatPi_apply, hhess, C2HolderSpace.add_apply]
      split_ifs <;> ring
    have hDF_q : kHessianRpowGradPi k (A₀ x) (fun i j ↦ if i = j then (t - t₀) * q x else 0) =
        (t - t₀) * (trA₀ x * q x) := by
      rw [kHessianRpowGradPi_apply]
      have hmat : Matrix.of (fun i j : Fin (n + 1) ↦ if i = j then (t - t₀) * q x else 0) =
          ((t - t₀) * q x) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
        ext i j; simp [Matrix.one_apply]
      rw [hmat, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, htrA₀_apply]
      ring
    have hDF_split : kHessianRpowGradPi k (A₀ x) (At v x - A₀ x) =
        L₀CLE v x + (t - t₀) * (trA₀ x * q x) := by
      rw [hAt_sub, map_add, hL₀_apply v x, hDF_q]
    have hglin_x : g_lin x = f x - ck * ε - trA₀ x * q x := by
      simp only [g_lin, HolderSpace.sub_apply, HolderSpace.const_apply, HolderSpace.mul_apply]
    have hF_A0 : kHessianRpowPi k (A₀ x) = (1 - t₀) * (ck * ε) + t₀ * f x := by
      rw [kHessianRpowPi_apply, matrixOf_kHessianMatPi]
      exact hu₀_eq x
    have hR_x := hR_t_apply v hv_norm x
    rw [hDF_split, hglin_x, hF_A0] at hR_x
    have hF_At : kHessianRpowPi k (At v x) = (1 - t) * (ck * ε) + t * f x := by
      linarith
    rw [kHessianRpowPi_apply, matrixOf_kHessianMatPi] at hF_At
    exact hF_At

end OpennessStep

end TauCeti.PDE


