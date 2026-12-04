/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Coercive Quadratic Penalties and Linear-Growth Infimal Convolution

Finite-dimensional quadratic and quartic localization penalties on coordinate spaces `ι → ℝ` and
space-time cylinders `ℝ × (ι → ℝ)`, together with global attainment under quadratic coercivity and
real-valued Euclidean quadratic infimal convolution under linear growth.

## Main declarations

* `TauCeti.euclidSq`: the Euclidean squared norm `∑ i, (x i) ^ 2` on `ι → ℝ`, with norm
  comparisons (`TauCeti.norm_sq_le_euclidSq`, `TauCeti.euclidSq_le_card_mul_norm_sq`,
  `TauCeti.euclidSq_sub_euclidSq_le`), `C^m` regularity (`TauCeti.contDiff_euclidSq`), and
  Fréchet derivatives (`TauCeti.fderiv_euclidSq_apply`, `TauCeti.fderiv_two_euclidSq_diag`,
  `TauCeti.fderiv_two_add_smul_euclidSq_diag`).
* `TauCeti.quarticPenalty`: the quartic spatial penalty `∑ i, (x i - x₀ i) ^ 4`, with
  `TauCeti.norm_pow_four_le_quarticPenalty`, `TauCeti.contDiff_quarticPenalty`, and vanishing
  first and second Fréchet derivatives at `x₀` (`TauCeti.fderiv_quarticPenalty_self`,
  `TauCeti.fderiv_two_quarticPenalty_self`, `TauCeti.fderiv_two_add_smul_quarticPenalty_diag`).
* `TauCeti.uncurrySpaceTime` and `TauCeti.spaceTimeQuarticPenalty`: space-time uncurrying
  regularity (`TauCeti.contDiff_space_of_contDiff_uncurrySpaceTime`,
  `TauCeti.differentiableAt_time_of_contDiff_uncurrySpaceTime`) and the space-time quartic
  penalty `(t - t₀) ^ 4 + quarticPenalty x₀ x`.
* `TauCeti.exists_isMaxOn_univ_sub_add_smul_euclidSq`: global maximum attainment for
  `x ↦ u x - (v x + ε * euclidSq x)` under semicontinuity and one-sided linear growth.
* `TauCeti.quadraticInfConv`: real-valued Euclidean quadratic infimal convolution on `ι → ℝ`,
  bridged to `TauCeti.moreauYosida` on `EuclideanSpace ℝ ι`
  (`TauCeti.quadraticInfConv_eq_toReal_moreauYosida`), with linear-growth attainment
  (`TauCeti.exists_quadraticInfConv_minimizer`), monotonicity (`TauCeti.quadraticInfConv_mono`),
  minimizer localization near a Lipschitz profile (`TauCeti.norm_sub_le_of_quadraticInfConv_eq`),
  and Lipschitz preservation (`TauCeti.lipschitzWith_quadraticInfConv`).
* `TauCeti.quadraticInfConv_half_euclidSq` and
  `TauCeti.not_bddBelow_range_quadraticInfConv_neg_euclidSq`: exact quadratic envelope formula and
  sharpness witness showing unboundedness below under superlinear negative quadratic growth.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff NNReal

namespace TauCeti

/-! ### Euclidean quadratic energy -/

section EuclidSq

variable {ι : Type*} [Fintype ι]

/-- The Euclidean squared norm `∑ i, (x i) ^ 2` of a finite coordinate vector `x : ι → ℝ`. -/
def euclidSq (x : ι → ℝ) : ℝ := ∑ i, (x i) ^ 2

/-- Defining formula for `euclidSq`. -/
theorem euclidSq_def : euclidSq = fun x : ι → ℝ ↦ ∑ i, (x i) ^ 2 := (rfl)

/-- Pointwise evaluation formula for `euclidSq`. -/
@[simp, grind =]
theorem euclidSq_apply (x : ι → ℝ) : euclidSq x = ∑ i, (x i) ^ 2 := (rfl)

/-- The Euclidean squared norm of the zero vector is zero. -/
@[grind =]
theorem euclidSq_zero : euclidSq (0 : ι → ℝ) = 0 := by simp

/-- The Euclidean squared norm is invariant under negation. -/
@[grind =]
theorem euclidSq_neg (x : ι → ℝ) : euclidSq (-x) = euclidSq x := by simp

/-- Symmetry of the Euclidean squared distance `euclidSq (x - y) = euclidSq (y - x)`. -/
theorem euclidSq_sub_comm (x y : ι → ℝ) : euclidSq (x - y) = euclidSq (y - x) := by
  rw [← euclidSq_neg, neg_sub]

/-- The Euclidean squared norm is nonnegative. -/
theorem euclidSq_nonneg (x : ι → ℝ) : 0 ≤ euclidSq x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

/-- The Euclidean squared norm vanishes if and only if the vector is zero. -/
@[grind =]
theorem euclidSq_eq_zero_iff (x : ι → ℝ) : euclidSq x = 0 ↔ x = 0 := by
  rw [euclidSq_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))]
  simp [funext_iff]

/-- The squared sup-norm `‖x‖ ^ 2` on `ι → ℝ` is bounded above by `euclidSq x`. -/
theorem norm_sq_le_euclidSq (x : ι → ℝ) : ‖x‖ ^ 2 ≤ euclidSq x := by
  have hsqrt : ‖x‖ ≤ Real.sqrt (euclidSq x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j ↦ (x j) ^ 2)
        (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
  calc ‖x‖ ^ 2 ≤ Real.sqrt (euclidSq x) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hsqrt 2
    _ = euclidSq x := Real.sq_sqrt (euclidSq_nonneg x)

/-- The Euclidean squared norm is bounded above by `Fintype.card ι * ‖x‖ ^ 2`. -/
theorem euclidSq_le_card_mul_norm_sq (x : ι → ℝ) : euclidSq x ≤ Fintype.card ι * ‖x‖ ^ 2 := by
  rw [euclidSq_apply]
  calc ∑ i : ι, (x i) ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x i)) hi 2
    _ = Fintype.card ι * ‖x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Quantitative difference bound
`euclidSq x - euclidSq y ≤ Fintype.card ι * ‖x - y‖ * (‖x‖ + ‖y‖)`. -/
theorem euclidSq_sub_euclidSq_le (x y : ι → ℝ) :
    euclidSq x - euclidSq y ≤ Fintype.card ι * ‖x - y‖ * (‖x‖ + ‖y‖) := by
  rw [euclidSq_apply, euclidSq_apply, ← Finset.sum_sub_distrib]
  calc ∑ i : ι, ((x i) ^ 2 - (y i) ^ 2) ≤ ∑ _i : ι, (‖x - y‖ * (‖x‖ + ‖y‖)) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hdiff : |x i - y i| ≤ ‖x - y‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
          have hx : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
          have hy : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
          calc (x i) ^ 2 - (y i) ^ 2 = (x i - y i) * (x i + y i) := by ring
            _ ≤ |(x i - y i) * (x i + y i)| := le_abs_self _
            _ = |x i - y i| * |x i + y i| := abs_mul _ _
            _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) :=
                mul_le_mul hdiff ((abs_add_le _ _).trans (add_le_add hx hy))
                  (abs_nonneg _) (norm_nonneg _)
    _ = Fintype.card ι * ‖x - y‖ * (‖x‖ + ‖y‖) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- The Euclidean squared norm `euclidSq` is `C^m` for every smoothness order `m`. -/
theorem contDiff_euclidSq {m : WithTop ℕ∞} : ContDiff ℝ m (euclidSq (ι := ι)) := by
  rw [euclidSq_def]
  exact ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).pow 2

/-- Quadratic expansion of `euclidSq` along the affine line `s ↦ x₀ + s • d`. -/
theorem euclidSq_comp_line (x₀ d : ι → ℝ) (s : ℝ) :
    euclidSq (x₀ + s • d) = euclidSq x₀ + (2 * ∑ i, x₀ i * d i) * s + euclidSq d * s ^ 2 := by
  simp only [euclidSq_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hexp (i : ι) :
      (x₀ i + s * d i) ^ 2 = (x₀ i) ^ 2 + 2 * (x₀ i * d i) * s + (d i) ^ 2 * s ^ 2 := by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma hasFDerivAt_euclidSq (x : ι → ℝ) :
    HasFDerivAt (euclidSq (ι := ι))
      (∑ i : ι, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  rw [euclidSq_def]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  simpa [pow_one, mul_comm] using
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.pow 2

/-- Explicit first Fréchet derivative of `euclidSq` at `x` in direction `v`. -/
theorem fderiv_euclidSq_apply (x v : ι → ℝ) :
    fderiv ℝ euclidSq x v = 2 * ∑ i, x i * v i := by
  rw [(hasFDerivAt_euclidSq x).fderiv]
  simp [Finset.mul_sum, mul_assoc]

/-- Diagonal second Fréchet derivative of `euclidSq`:
`fderiv ℝ (fderiv ℝ euclidSq) x d d = 2 * euclidSq d`. -/
theorem fderiv_two_euclidSq_diag (x d : ι → ℝ) :
    fderiv ℝ (fderiv ℝ euclidSq) x d d = 2 * euclidSq d := by
  let L : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) :=
    ∑ i : ι, ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
  have hL : fderiv ℝ (euclidSq (ι := ι)) = fun z ↦ L z := by
    ext z v
    rw [fderiv_euclidSq_apply]
    simp [L, Finset.mul_sum, mul_assoc]
  rw [hL, L.hasFDerivAt.fderiv]
  simp [L, Finset.mul_sum, sq, mul_assoc]

/-- Adding `ε * euclidSq` to `v` shifts the diagonal second Fréchet derivative at `x₀` in
direction `d` by `2 * ε * euclidSq d`. -/
theorem fderiv_two_add_smul_euclidSq_diag {v : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    (hv₁ : Differentiable ℝ v) (hv₂ : DifferentiableAt ℝ (fderiv ℝ v) x₀) (ε : ℝ) (d : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun x ↦ v x + ε * euclidSq x)) x₀ d d =
      fderiv ℝ (fderiv ℝ v) x₀ d d + 2 * ε * euclidSq d := by
  have hq₁ : Differentiable ℝ (euclidSq (ι := ι)) :=
    (contDiff_euclidSq (m := 1)).differentiable one_ne_zero
  have hq₂ : DifferentiableAt ℝ (fderiv ℝ (euclidSq (ι := ι))) x₀ :=
    ((contDiff_euclidSq (m := 2)).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x₀
  have hf1 : fderiv ℝ (fun x ↦ v x + ε * euclidSq x) =
      fun x ↦ fderiv ℝ v x + ε • fderiv ℝ euclidSq x := by
    ext x w
    rw [((hv₁ x).hasFDerivAt.fun_add ((hq₁ x).hasFDerivAt.const_mul ε)).fderiv]
  have hd2 : HasFDerivAt (fun x ↦ fderiv ℝ v x + ε • fderiv ℝ euclidSq x)
      (fderiv ℝ (fderiv ℝ v) x₀ + ε • fderiv ℝ (fderiv ℝ euclidSq) x₀) x₀ :=
    hv₂.hasFDerivAt.fun_add (hq₂.hasFDerivAt.fun_const_smul ε)
  rw [hf1, hd2.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_two_euclidSq_diag]
  ring

end EuclidSq

/-! ### Quartic spatial localization penalty -/

section QuarticPenalty

variable {ι : Type*} [Fintype ι]

/-- The quartic spatial localization penalty `∑ i, (x i - x₀ i) ^ 4` centered at `x₀ : ι → ℝ`. -/
def quarticPenalty (x₀ x : ι → ℝ) : ℝ := ∑ i, (x i - x₀ i) ^ 4

/-- Defining formula for `quarticPenalty`. -/
theorem quarticPenalty_def (x₀ : ι → ℝ) :
    quarticPenalty x₀ = fun x ↦ ∑ i, (x i - x₀ i) ^ 4 := (rfl)

/-- Pointwise evaluation formula for `quarticPenalty`. -/
@[simp, grind =]
theorem quarticPenalty_apply (x₀ x : ι → ℝ) :
    quarticPenalty x₀ x = ∑ i, (x i - x₀ i) ^ 4 := (rfl)

/-- The quartic localization penalty vanishes at its center. -/
@[grind =]
theorem quarticPenalty_self (x₀ : ι → ℝ) : quarticPenalty x₀ x₀ = 0 := by simp

/-- The quartic localization penalty is nonnegative. -/
theorem quarticPenalty_nonneg (x₀ x : ι → ℝ) : 0 ≤ quarticPenalty x₀ x :=
  Finset.sum_nonneg fun i _ ↦ by positivity

/-- The quartic localization penalty is strictly positive away from its center `x₀`. -/
theorem quarticPenalty_pos_of_ne {x₀ x : ι → ℝ} (h : x ≠ x₀) : 0 < quarticPenalty x₀ x := by
  have hex : ∃ i, x i ≠ x₀ i := by by_contra! hall; exact h (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hne : x i - x₀ i ≠ 0 := sub_ne_zero.2 hi
  rw [quarticPenalty_apply]
  exact lt_of_lt_of_le (by positivity)
    (Finset.single_le_sum (f := fun j ↦ (x j - x₀ j) ^ 4) (fun j _ ↦ by positivity)
      (Finset.mem_univ i))

/-- Fourth-power sup-norm lower bound `‖x - x₀‖ ^ 4 ≤ quarticPenalty x₀ x`, valid for every
`[Fintype ι]`. -/
theorem norm_pow_four_le_quarticPenalty (x₀ x : ι → ℝ) :
    ‖x - x₀‖ ^ 4 ≤ quarticPenalty x₀ x := by
  by_cases hempty : IsEmpty ι
  · have hzero : x - x₀ = 0 := Subsingleton.elim _ _
    simp [hzero]
  · have hne : (Finset.univ : Finset ι).Nonempty :=
      Finset.univ_nonempty_iff.2 (not_isEmpty_iff.1 hempty)
    rw [Pi.norm_def]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j ↦ ‖(x - x₀) j‖₊)
    rw [hi, coe_nnNorm, Pi.sub_apply, Real.norm_eq_abs, quarticPenalty_apply]
    have habs4 : |x i - x₀ i| ^ 4 = (x i - x₀ i) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [habs4]
    exact Finset.single_le_sum (f := fun j ↦ (x j - x₀ j) ^ 4) (fun j _ ↦ by positivity)
      (Finset.mem_univ i)

/-- The quartic localization penalty `quarticPenalty x₀` is `C^m` for every smoothness order `m`. -/
theorem contDiff_quarticPenalty {m : WithTop ℕ∞} (x₀ : ι → ℝ) :
    ContDiff ℝ m (quarticPenalty x₀) := by
  rw [quarticPenalty_def]
  exact ContDiff.sum fun i _ ↦ ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).sub contDiff_const).pow 4

/-- Scaling formula for `quarticPenalty x₀` along the ray `s ↦ x₀ + s • d`. -/
theorem quarticPenalty_comp_line (x₀ d : ι → ℝ) (s : ℝ) :
    quarticPenalty x₀ (x₀ + s • d) = (∑ i, (d i) ^ 4) * s ^ 4 := by
  simp only [quarticPenalty_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasFDerivAt_quarticPenalty (x₀ x : ι → ℝ) :
    HasFDerivAt (quarticPenalty x₀)
      (∑ i : ι, (4 * (x i - x₀ i) ^ 3 : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  rw [quarticPenalty_def]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hsub :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt (x := x)).sub_const
      (x₀ i)
  simpa [mul_comm] using hsub.pow 4

/-- The first Fréchet derivative of `quarticPenalty x₀` vanishes at `x₀`. -/
theorem fderiv_quarticPenalty_self (x₀ : ι → ℝ) : fderiv ℝ (quarticPenalty x₀) x₀ = 0 := by
  rw [(hasFDerivAt_quarticPenalty x₀ x₀).fderiv]
  simp

/-- The second Fréchet derivative of `quarticPenalty x₀` vanishes at `x₀`. -/
theorem fderiv_two_quarticPenalty_self (x₀ : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (quarticPenalty x₀)) x₀ = 0 := by
  have hf1 : fderiv ℝ (quarticPenalty x₀) =
      fun x : ι → ℝ ↦ ∑ i : ι, (4 * (x i - x₀ i) ^ 3 : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := by
    ext x v
    rw [(hasFDerivAt_quarticPenalty x₀ x).fderiv]
  rw [hf1]
  have hsum : HasFDerivAt
      (fun x : ι → ℝ ↦ ∑ i : ι, (4 * (x i - x₀ i) ^ 3 : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      (∑ _i : ι, (0 : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ))) x₀ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hsub :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt (x := x₀)).sub_const
        (x₀ i)
    have hcoeff :
        HasFDerivAt (fun z : ι → ℝ ↦ 4 * (z i - x₀ i) ^ 3) (0 : (ι → ℝ) →L[ℝ] ℝ) x₀ := by
      simpa using (hsub.pow 3).const_mul (4 : ℝ)
    simpa using
      hcoeff.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
  simpa using hsum.fderiv

/-- Adding a scalar multiple of `quarticPenalty x₀` to a `C^2` function `ψ` leaves the diagonal
second Fréchet derivative at `x₀` unchanged. -/
theorem fderiv_two_add_smul_quarticPenalty_diag {ψ : (ι → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (c : ℝ) (x₀ d : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun x ↦ ψ x + c * quarticPenalty x₀ x)) x₀ d d =
      fderiv ℝ (fderiv ℝ ψ) x₀ d d := by
  have hψ₁ : Differentiable ℝ ψ := (hψ.of_le (by norm_num)).differentiable one_ne_zero
  have hψ₂ : DifferentiableAt ℝ (fderiv ℝ ψ) x₀ :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x₀
  have hq₁ : Differentiable ℝ (quarticPenalty x₀) :=
    (contDiff_quarticPenalty (m := 1) x₀).differentiable one_ne_zero
  have hq₂ : DifferentiableAt ℝ (fderiv ℝ (quarticPenalty x₀)) x₀ :=
    ((contDiff_quarticPenalty (m := 2) x₀).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x₀
  have hf1 : fderiv ℝ (fun x ↦ ψ x + c * quarticPenalty x₀ x) =
      fun x ↦ fderiv ℝ ψ x + c • fderiv ℝ (quarticPenalty x₀) x := by
    ext x w
    rw [((hψ₁ x).hasFDerivAt.fun_add ((hq₁ x).hasFDerivAt.const_mul c)).fderiv]
  have hd2 : HasFDerivAt (fun x ↦ fderiv ℝ ψ x + c • fderiv ℝ (quarticPenalty x₀) x)
      (fderiv ℝ (fderiv ℝ ψ) x₀ + c • fderiv ℝ (fderiv ℝ (quarticPenalty x₀)) x₀) x₀ :=
    hψ₂.hasFDerivAt.fun_add (hq₂.hasFDerivAt.fun_const_smul c)
  rw [hf1, hd2.fderiv, fderiv_two_quarticPenalty_self, smul_zero, add_zero]

end QuarticPenalty

/-! ### Space-time uncurrying and space-time quartic penalty -/

section SpaceTime

/-- Uncurry a time-indexed family `w : ℝ → X → α` into a function on `ℝ × X`. -/
def uncurrySpaceTime {X α : Type*} (w : ℝ → X → α) (p : ℝ × X) : α := w p.1 p.2

/-- Defining formula for `uncurrySpaceTime`. -/
theorem uncurrySpaceTime_def {X α : Type*} (w : ℝ → X → α) :
    uncurrySpaceTime w = fun p : ℝ × X ↦ w p.1 p.2 := (rfl)

/-- Pointwise evaluation formula for `uncurrySpaceTime`. -/
@[simp, grind =]
theorem uncurrySpaceTime_apply {X α : Type*} (w : ℝ → X → α) (p : ℝ × X) :
    uncurrySpaceTime w p = w p.1 p.2 := (rfl)

/-- If `uncurrySpaceTime w` is `C^m` on `ℝ × X`, then each spatial slice `w t` is `C^m` on `X`. -/
theorem contDiff_space_of_contDiff_uncurrySpaceTime {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {w : ℝ → X → E} (hw : ContDiff ℝ m (uncurrySpaceTime w)) (t : ℝ) :
    ContDiff ℝ m (w t) :=
  hw.comp (contDiff_const.prodMk contDiff_id)

/-- If `uncurrySpaceTime w` is `C^m` with `m ≠ 0`, then each temporal fiber `s ↦ w s x` is
differentiable at every `t : ℝ`. -/
theorem differentiableAt_time_of_contDiff_uncurrySpaceTime {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {w : ℝ → X → E} (hw : ContDiff ℝ m (uncurrySpaceTime w))
    (hm : m ≠ 0) (t : ℝ) (x : X) :
    DifferentiableAt ℝ (fun s ↦ w s x) t :=
  (hw.comp (contDiff_id.prodMk contDiff_const)).differentiable hm t

variable {ι : Type*} [Fintype ι]

/-- The space-time quartic localization penalty `(t - t₀) ^ 4 + quarticPenalty x₀ x` centered at
`(t₀, x₀) : ℝ × (ι → ℝ)`. -/
def spaceTimeQuarticPenalty (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  (t - t₀) ^ 4 + quarticPenalty x₀ x

/-- Defining formula for `spaceTimeQuarticPenalty`. -/
theorem spaceTimeQuarticPenalty_def (t₀ : ℝ) (x₀ : ι → ℝ) :
    spaceTimeQuarticPenalty t₀ x₀ = fun t x ↦ (t - t₀) ^ 4 + quarticPenalty x₀ x := (rfl)

/-- Pointwise evaluation formula for `spaceTimeQuarticPenalty`. -/
@[simp, grind =]
theorem spaceTimeQuarticPenalty_apply (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    spaceTimeQuarticPenalty t₀ x₀ t x = (t - t₀) ^ 4 + quarticPenalty x₀ x := (rfl)

/-- The space-time quartic localization penalty vanishes at its center `(t₀, x₀)`. -/
@[grind =]
theorem spaceTimeQuarticPenalty_self (t₀ : ℝ) (x₀ : ι → ℝ) :
    spaceTimeQuarticPenalty t₀ x₀ t₀ x₀ = 0 := by simp

/-- The space-time quartic localization penalty is nonnegative. -/
theorem spaceTimeQuarticPenalty_nonneg (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    0 ≤ spaceTimeQuarticPenalty t₀ x₀ t x :=
  add_nonneg (by positivity) (quarticPenalty_nonneg x₀ x)

/-- The space-time quartic localization penalty is strictly positive whenever
`(t, x) ≠ (t₀, x₀)`. -/
theorem spaceTimeQuarticPenalty_pos_of_ne {t₀ t : ℝ} {x₀ x : ι → ℝ} (h : (t, x) ≠ (t₀, x₀)) :
    0 < spaceTimeQuarticPenalty t₀ x₀ t x := by
  by_cases ht : t = t₀
  · have hx : x ≠ x₀ := fun hxeq ↦ h (Prod.ext ht hxeq)
    have hpos := quarticPenalty_pos_of_ne hx
    rw [spaceTimeQuarticPenalty_apply]
    simpa [ht] using hpos
  · have hne : t - t₀ ≠ 0 := sub_ne_zero.2 ht
    rw [spaceTimeQuarticPenalty_apply]
    exact add_pos_of_pos_of_nonneg (by positivity) (quarticPenalty_nonneg x₀ x)

/-- Fourth-power product-metric lower bound
`dist (t, x) (t₀, x₀) ^ 4 ≤ spaceTimeQuarticPenalty t₀ x₀ t x`. -/
theorem dist_pow_four_le_spaceTimeQuarticPenalty (t₀ t : ℝ) (x₀ x : ι → ℝ) :
    dist (t, x) (t₀, x₀) ^ 4 ≤ spaceTimeQuarticPenalty t₀ x₀ t x := by
  rw [Prod.dist_eq, spaceTimeQuarticPenalty_apply]
  rcases max_cases (dist t t₀) (dist x x₀) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax, Real.dist_eq, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    exact le_add_of_nonneg_right (quarticPenalty_nonneg x₀ x)
  · rw [hmax, dist_eq_norm]
    exact le_add_of_nonneg_of_le (by positivity) (norm_pow_four_le_quarticPenalty x₀ x)

/-- The uncurried space-time quartic penalty is `C^m` on `ℝ × (ι → ℝ)` for every order `m`. -/
theorem contDiff_uncurrySpaceTime_spaceTimeQuarticPenalty {m : WithTop ℕ∞}
    (t₀ : ℝ) (x₀ : ι → ℝ) :
    ContDiff ℝ m (uncurrySpaceTime (spaceTimeQuarticPenalty t₀ x₀)) :=
  ((contDiff_fst.sub contDiff_const).pow 4).add
    ((contDiff_quarticPenalty x₀).comp contDiff_snd)

end SpaceTime

/-! ### Global coercive attainment and quadratic infimal convolution -/

section CoerciveQuadraticInfConv

variable {ι : Type*} [Fintype ι]

/-- **Global maximum attainment under quadratic penalization.** If `u` is upper semicontinuous
with at-most-linear growth from above, `v` is lower semicontinuous with at-most-linear growth
from below, and `0 < ε`, then `x ↦ u x - (v x + ε * euclidSq x)` attains a global maximum on
`ι → ℝ`. -/
theorem exists_isMaxOn_univ_sub_add_smul_euclidSq {u v : (ι → ℝ) → ℝ}
    (hu : UpperSemicontinuous u) (hv : LowerSemicontinuous v)
    (hu_growth : ∃ C₁ C₂ : ℝ, ∀ x, u x ≤ C₁ * ‖x‖ + C₂)
    (hv_growth : ∃ D₁ D₂ : ℝ, ∀ x, -D₁ * ‖x‖ - D₂ ≤ v x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ι → ℝ, IsMaxOn (fun x ↦ u x - (v x + ε * euclidSq x)) univ x₀ := by
  rcases hu_growth with ⟨C₁, C₂, hC⟩
  rcases hv_growth with ⟨D₁, D₂, hD⟩
  let f : (ι → ℝ) → ℝ := fun x ↦ u x - (v x + ε * euclidSq x)
  have hf_usc : UpperSemicontinuous f := by
    have hq_cont : Continuous (fun x : ι → ℝ ↦ ε * euclidSq x) :=
      continuous_const.mul (contDiff_euclidSq (m := 0)).continuous
    have heq : f = fun x ↦ u x + -(v x + ε * euclidSq x) := by ext x; simp [f, sub_eq_add_neg]
    rw [heq]
    exact hu.add (hv.add hq_cont.lowerSemicontinuous).neg
  let a : ℝ := |C₁ + D₁|
  let b : ℝ := C₂ + D₂
  let R : ℝ := max 1 ((a + |b - f 0|) / ε)
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have h0_mem : (0 : ι → ℝ) ∈ Metric.closedBall (0 : ι → ℝ) R :=
    Metric.mem_closedBall_self (by linarith)
  obtain ⟨x₀, _, hx₀_max⟩ :=
    (hf_usc.upperSemicontinuousOn _).exists_isMaxOn ⟨0, h0_mem⟩ (isCompact_closedBall 0 R)
  refine ⟨x₀, isMaxOn_univ_iff.2 fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : ι → ℝ) R
  · exact hx₀_max hx
  · have hnorm_gt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hnorm_ge_one : 1 ≤ ‖x‖ := le_of_lt (hR_ge_one.trans_lt hnorm_gt)
    have hεx : a + |b - f 0| < ε * ‖x‖ := by
      linarith [(div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hnorm_gt)]
    have hquad : a * ‖x‖ + |b - f 0| < ε * ‖x‖ ^ 2 := by
      have h1 : (a + |b - f 0|) * ‖x‖ < (ε * ‖x‖) * ‖x‖ :=
        mul_lt_mul_of_pos_right hεx (by linarith)
      have h2 : |b - f 0| ≤ |b - f 0| * ‖x‖ :=
        le_mul_of_one_le_right (abs_nonneg _) hnorm_ge_one
      nlinarith
    have hlin : u x - v x ≤ a * ‖x‖ + b := by
      have h3 : (C₁ + D₁) * ‖x‖ ≤ a * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg x)
      linarith [hC x, hD x]
    have hfx_le_f0 : f x ≤ f 0 := by
      have hq : ε * ‖x‖ ^ 2 ≤ ε * euclidSq x :=
        mul_le_mul_of_nonneg_left (norm_sq_le_euclidSq x) hε.le
      dsimp only [f]
      linarith [le_abs_self (b - f 0)]
    exact hfx_le_f0.trans (hx₀_max h0_mem)

/-- Convenience specialization of `exists_isMaxOn_univ_sub_add_smul_euclidSq` when `v` is
continuous. -/
theorem exists_isMaxOn_univ_sub_add_smul_euclidSq_of_continuous {u v : (ι → ℝ) → ℝ}
    (hu : UpperSemicontinuous u) (hv : Continuous v)
    (hu_growth : ∃ C₁ C₂ : ℝ, ∀ x, u x ≤ C₁ * ‖x‖ + C₂)
    (hv_growth : ∃ D₁ D₂ : ℝ, ∀ x, -D₁ * ‖x‖ - D₂ ≤ v x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ι → ℝ, IsMaxOn (fun x ↦ u x - (v x + ε * euclidSq x)) univ x₀ :=
  exists_isMaxOn_univ_sub_add_smul_euclidSq hu hv.lowerSemicontinuous hu_growth hv_growth hε

/-- Real-valued Euclidean quadratic infimal convolution of `w : (ι → ℝ) → ℝ` with scale `γ : ℝ`:
`quadraticInfConv γ w x = sInf (Set.range fun y ↦ w y + (1 / (2 * γ)) * euclidSq (x - y))`. -/
def quadraticInfConv (γ : ℝ) (w : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  sInf (Set.range fun y : ι → ℝ ↦ w y + (1 / (2 * γ)) * euclidSq (x - y))

/-- Defining formula for `quadraticInfConv`. -/
theorem quadraticInfConv_def (γ : ℝ) (w : (ι → ℝ) → ℝ) :
    quadraticInfConv γ w =
      fun x ↦ sInf (Set.range fun y : ι → ℝ ↦ w y + (1 / (2 * γ)) * euclidSq (x - y)) := (rfl)

/-- Pointwise evaluation formula for `quadraticInfConv`. -/
@[simp, grind =]
theorem quadraticInfConv_apply (γ : ℝ) (w : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    quadraticInfConv γ w x =
      sInf (Set.range fun y : ι → ℝ ↦ w y + (1 / (2 * γ)) * euclidSq (x - y)) := (rfl)

private lemma dist_sq_euclideanSpace_symm (x y : ι → ℝ) :
    dist ((WithLp.equiv 2 (ι → ℝ)).symm x) ((WithLp.equiv 2 (ι → ℝ)).symm y) ^ 2 =
      euclidSq (x - y) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Coercion bridge between `quadraticInfConv` on `ι → ℝ` and `TauCeti.moreauYosida` on
`EuclideanSpace ℝ ι`, whenever `0 < γ` and the penalized objective is bounded below. -/
theorem coe_quadraticInfConv_eq_moreauYosida {γ : ℝ} {w : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hγ : 0 < γ)
    (hbdd : BddBelow (Set.range fun y : ι → ℝ ↦ w y + (1 / (2 * γ)) * euclidSq (x - y))) :
    ((quadraticInfConv γ w x : ℝ) : EReal) =
      moreauYosida (fun z : EuclideanSpace ℝ ι ↦ (w (WithLp.equiv 2 (ι → ℝ) z) : EReal))
        (Real.toNNReal γ) ((WithLp.equiv 2 (ι → ℝ)).symm x) := by
  let τ : ℝ≥0 := Real.toNNReal γ
  have hτ : 0 < τ := Real.toNNReal_pos.2 hγ
  have hτ_eq : (τ : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  let φ : EuclideanSpace ℝ ι → EReal := fun z ↦ (w (WithLp.equiv 2 (ι → ℝ) z) : EReal)
  have hterm (z : EuclideanSpace ℝ ι) :
      φ z + (edist ((WithLp.equiv 2 (ι → ℝ)).symm x) z ^ 2 / (2 * τ) : ENNReal) =
        ((w (WithLp.equiv 2 (ι → ℝ) z) +
          (1 / (2 * γ)) * euclidSq (x - WithLp.equiv 2 (ι → ℝ) z) : ℝ) : EReal) := by
    rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, ← EReal.coe_add]
    have hz : z = (WithLp.equiv 2 (ι → ℝ)).symm (WithLp.equiv 2 (ι → ℝ) z) := by simp
    conv_lhs => rw [hz]
    rw [dist_sq_euclideanSpace_symm]
    simp [hτ_eq, div_eq_inv_mul, mul_comm]
  have hle : ((quadraticInfConv γ w x : ℝ) : EReal) ≤
      moreauYosida φ τ ((WithLp.equiv 2 (ι → ℝ)).symm x) := by
    refine le_moreauYosida_iff.2 fun z _ ↦ ?_
    rw [hterm z, EReal.coe_le_coe_iff, quadraticInfConv_apply]
    exact csInf_le hbdd ⟨WithLp.equiv 2 (ι → ℝ) z, rfl⟩
  have hne_bot : moreauYosida φ τ ((WithLp.equiv 2 (ι → ℝ)).symm x) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  have hne_top : moreauYosida φ τ ((WithLp.equiv 2 (ι → ℝ)).symm x) ≠ ⊤ := by
    have h0 := moreauYosida_le φ τ (x := (WithLp.equiv 2 (ι → ℝ)).symm x)
      (y := (WithLp.equiv 2 (ι → ℝ)).symm x) (edist_ne_top _ _)
    rw [hterm] at h0
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h0
  refine le_antisymm hle ?_
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff, quadraticInfConv_apply]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  have hy := moreauYosida_le φ τ (x := (WithLp.equiv 2 (ι → ℝ)).symm x)
    (y := (WithLp.equiv 2 (ι → ℝ)).symm y) (edist_ne_top _ _)
  rw [hterm, Equiv.apply_symm_apply, ← EReal.coe_toReal hne_top hne_bot,
    EReal.coe_le_coe_iff] at hy
  exact hy

/-- Real-valued bridge equating `quadraticInfConv γ w x` with the `.toReal` of
`TauCeti.moreauYosida` on `EuclideanSpace ℝ ι`. -/
theorem quadraticInfConv_eq_toReal_moreauYosida {γ : ℝ} {w : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hγ : 0 < γ)
    (hbdd : BddBelow (Set.range fun y : ι → ℝ ↦ w y + (1 / (2 * γ)) * euclidSq (x - y))) :
    quadraticInfConv γ w x =
      (moreauYosida (fun z : EuclideanSpace ℝ ι ↦ (w (WithLp.equiv 2 (ι → ℝ) z) : EReal))
        (Real.toNNReal γ) ((WithLp.equiv 2 (ι → ℝ)).symm x)).toReal := by
  rw [← coe_quadraticInfConv_eq_moreauYosida hγ hbdd, EReal.toReal_coe]

/-- Under a linear lower bound on `w` and `0 < γ`, the quadratically penalized range is bounded
below at every `x : ι → ℝ`. -/
theorem bddBelow_range_quadraticInfConv_penalized {γ : ℝ} {w : (ι → ℝ) → ℝ}
    (hγ : 0 < γ) (hw_lower : ∃ D₁ D₂ : ℝ, ∀ y, -D₁ * ‖y‖ - D₂ ≤ w y) (x : ι → ℝ) :
    BddBelow (Set.range fun y : ι → ℝ ↦ w y + (1 / (2 * γ)) * euclidSq (x - y)) := by
  rcases hw_lower with ⟨D₁, D₂, hD⟩
  let A : ℝ := |D₁|
  refine ⟨-A * ‖x‖ - D₂ - γ * A ^ 2 / 2, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hy_norm : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
    have htri := norm_add_le (y - x) x
    simpa [sub_add_cancel, norm_sub_rev] using htri
  have hw_ge : -A * (‖x - y‖ + ‖x‖) - D₂ ≤ w y := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self D₁) (norm_nonneg y)
    have h2 := mul_le_mul_of_nonneg_left hy_norm (abs_nonneg D₁)
    linarith [hD y]
  have hq_ge : (1 / (2 * γ)) * ‖x - y‖ ^ 2 ≤ (1 / (2 * γ)) * euclidSq (x - y) :=
    mul_le_mul_of_nonneg_left (norm_sq_le_euclidSq (x - y)) (by positivity)
  have hsq : -γ * A ^ 2 / 2 ≤ (1 / (2 * γ)) * ‖x - y‖ ^ 2 - A * ‖x - y‖ := by
    have hid : (1 / (2 * γ)) * ‖x - y‖ ^ 2 - A * ‖x - y‖ + γ * A ^ 2 / 2 =
        (1 / (2 * γ)) * (‖x - y‖ - γ * A) ^ 2 := by field_simp; ring
    have hnn : 0 ≤ (1 / (2 * γ)) * (‖x - y‖ - γ * A) ^ 2 := by positivity
    linarith
  linarith

/-- **Existence of a minimizer for `quadraticInfConv`.** If `w : (ι → ℝ) → ℝ` is lower
semicontinuous with a linear lower bound and `0 < γ`, then at every `x : ι → ℝ` the infimal
convolution `quadraticInfConv γ w x` is attained at a global minimizer `y₀ : ι → ℝ`. -/
theorem exists_quadraticInfConv_minimizer {γ : ℝ} {w : (ι → ℝ) → ℝ}
    (hw_lsc : LowerSemicontinuous w) (hw_lower : ∃ D₁ D₂ : ℝ, ∀ y, -D₁ * ‖y‖ - D₂ ≤ w y)
    (hγ : 0 < γ) (x : ι → ℝ) :
    ∃ y₀ : ι → ℝ,
      IsMinOn (fun y ↦ w y + (1 / (2 * γ)) * euclidSq (x - y)) univ y₀ ∧
      quadraticInfConv γ w x = w y₀ + (1 / (2 * γ)) * euclidSq (x - y₀) := by
  let ε : ℝ := 1 / (2 * γ)
  have hε : 0 < ε := by positivity
  let v : (ι → ℝ) → ℝ := fun y ↦ ε * (euclidSq x - 2 * ∑ i, x i * y i)
  have hv_cont : Continuous v := by fun_prop
  have hv_lower : ∃ E₁ E₂ : ℝ, ∀ y, -E₁ * ‖y‖ - E₂ ≤ v y := by
    refine ⟨2 * ε * Fintype.card ι * ‖x‖, -ε * euclidSq x, fun y ↦ ?_⟩
    have hdot : ∑ i, x i * y i ≤ Fintype.card ι * ‖x‖ * ‖y‖ := by
      calc ∑ i : ι, x i * y i ≤ ∑ _i : ι, (‖x‖ * ‖y‖) := Finset.sum_le_sum fun i _ ↦ by
            have hx : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
            have hy : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
            calc x i * y i ≤ |x i * y i| := le_abs_self _
              _ = |x i| * |y i| := abs_mul _ _
              _ ≤ ‖x‖ * ‖y‖ := mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)
        _ = Fintype.card ι * ‖x‖ * ‖y‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    dsimp only [v]; nlinarith
  have hu_growth : ∃ C₁ C₂ : ℝ, ∀ y, (-w) y ≤ C₁ * ‖y‖ + C₂ := by
    rcases hw_lower with ⟨D₁, D₂, hD⟩
    exact ⟨D₁, D₂, fun y ↦ by dsimp; linarith [hD y]⟩
  obtain ⟨y₀, hy₀_max⟩ := exists_isMaxOn_univ_sub_add_smul_euclidSq
    hw_lsc.neg hv_cont.lowerSemicontinuous hu_growth hv_lower hε
  have hident (y : ι → ℝ) :
      (-w) y - (v y + ε * euclidSq y) = -(w y + (1 / (2 * γ)) * euclidSq (x - y)) := by
    have hq : euclidSq (x - y) = euclidSq x - 2 * ∑ i, x i * y i + euclidSq y := by
      have hline := euclidSq_comp_line x y (-1)
      have hsub : x + (-1 : ℝ) • y = x - y := by ext i; simp [sub_eq_add_neg]
      rw [hsub] at hline; linarith
    dsimp only [v, ε, Pi.neg_apply]; rw [hq]; ring
  have hy₀_min : IsMinOn (fun y ↦ w y + (1 / (2 * γ)) * euclidSq (x - y)) univ y₀ := by
    refine isMinOn_univ_iff.2 fun y ↦ ?_
    have hmax := isMaxOn_univ_iff.1 hy₀_max y
    rw [hident y, hident y₀] at hmax; linarith
  refine ⟨y₀, hy₀_min, ?_⟩
  rw [quadraticInfConv_apply]
  refine le_antisymm (csInf_le ⟨_, by rintro _ ⟨y, rfl⟩; exact isMinOn_univ_iff.1 hy₀_min y⟩
    ⟨y₀, rfl⟩) (le_csInf ⟨_, ⟨y₀, rfl⟩⟩ (by rintro _ ⟨y, rfl⟩; exact isMinOn_univ_iff.1 hy₀_min y))

/-- Pointwise upper bound for `quadraticInfConv` against any competitor `y : ι → ℝ`. -/
theorem quadraticInfConv_le_apply {γ : ℝ} {w : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hbdd : BddBelow (Set.range fun y : ι → ℝ ↦ w y + (1 / (2 * γ)) * euclidSq (x - y)))
    (y : ι → ℝ) :
    quadraticInfConv γ w x ≤ w y + (1 / (2 * γ)) * euclidSq (x - y) := by
  rw [quadraticInfConv_apply]; exact csInf_le hbdd ⟨y, rfl⟩

/-- Pointwise domination `quadraticInfConv γ w x ≤ w x` whenever the penalized range is bounded
below. -/
theorem quadraticInfConv_le_self {γ : ℝ} {w : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hbdd : BddBelow (Set.range fun y : ι → ℝ ↦ w y + (1 / (2 * γ)) * euclidSq (x - y))) :
    quadraticInfConv γ w x ≤ w x := by
  have h := quadraticInfConv_le_apply hbdd x
  simpa using h

/-- Monotonicity of `quadraticInfConv` with respect to pointwise order on `w`. -/
theorem quadraticInfConv_mono {γ : ℝ} {w₁ w₂ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (h : ∀ y, w₁ y ≤ w₂ y)
    (hbdd : BddBelow (Set.range fun y : ι → ℝ ↦ w₁ y + (1 / (2 * γ)) * euclidSq (x - y))) :
    quadraticInfConv γ w₁ x ≤ quadraticInfConv γ w₂ x := by
  rw [quadraticInfConv_apply (w := w₂)]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  exact (quadraticInfConv_le_apply hbdd y).trans (by linarith [h y])

/-- Quantitative localization `‖x - y₀‖ ≤ 2 * γ * K + 2 * Real.sqrt (γ * M)` for any competitor
`y₀` satisfying `w y₀ + (1 / (2 * γ)) * euclidSq (x - y₀) ≤ w x`, when `|w - v| ≤ M` for a
`K`-Lipschitz profile `v`. -/
theorem norm_sub_le_of_add_smul_euclidSq_le {K : ℝ≥0} {w v : (ι → ℝ) → ℝ} {γ M : ℝ}
    {x y₀ : ι → ℝ} (hγ : 0 < γ) (hv : LipschitzWith K v) (hM : 0 ≤ M)
    (hwv : ∀ z, |w z - v z| ≤ M)
    (hle : w y₀ + (1 / (2 * γ)) * euclidSq (x - y₀) ≤ w x) :
    ‖x - y₀‖ ≤ 2 * γ * K + 2 * Real.sqrt (γ * M) := by
  let d : ℝ := ‖x - y₀‖
  have hwx : w x ≤ v x + M := by linarith [(abs_le.1 (hwv x)).2]
  have hwy₀ : v y₀ - M ≤ w y₀ := by linarith [(abs_le.1 (hwv y₀)).1]
  have hv_lip : v x - v y₀ ≤ K * d := by
    have hd := hv.dist_le_mul x y₀
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact (le_abs_self _).trans hd
  have hquad : (1 / (2 * γ)) * d ^ 2 ≤ K * d + 2 * M := by
    have hq := mul_le_mul_of_nonneg_left (norm_sq_le_euclidSq (x - y₀))
      (by positivity : (0 : ℝ) ≤ 1 / (2 * γ))
    linarith
  have hd_quad : d ^ 2 ≤ 2 * γ * K * d + 4 * γ * M := by
    have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : (0 : ℝ) ≤ 2 * γ)
    have hcancel : 2 * γ * (1 / (2 * γ) * d ^ 2) = d ^ 2 := by field_simp
    linarith
  by_contra! hd_gt
  have hsqrt_nn : 0 ≤ Real.sqrt (γ * M) := Real.sqrt_nonneg _
  have hd_pos : 0 < d := by linarith [(by positivity : (0 : ℝ) ≤ 2 * γ * K + 2 * Real.sqrt (γ * M))]
  have hd_ge_sqrt : 2 * Real.sqrt (γ * M) ≤ d := by
    linarith [(by positivity : (0 : ℝ) ≤ 2 * γ * K)]
  have h4γM : 4 * γ * M ≤ 2 * Real.sqrt (γ * M) * d := by
    have hsq : (2 * Real.sqrt (γ * M)) ^ 2 = 4 * γ * M := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hγ.le hM)]; ring
    rw [← hsq, sq]
    exact mul_le_mul_of_nonneg_left hd_ge_sqrt (by positivity)
  have hstrict := mul_lt_mul_of_pos_right hd_gt hd_pos
  nlinarith

/-- Quantitative localization `‖x - y₀‖ ≤ 2 * γ * K + 2 * Real.sqrt (γ * M)` for any point `y₀`
attaining `quadraticInfConv γ w x`, when `|w - v| ≤ M` for a `K`-Lipschitz profile `v`. -/
theorem norm_sub_le_of_quadraticInfConv_eq {K : ℝ≥0} {w v : (ι → ℝ) → ℝ} {γ M : ℝ}
    {x y₀ : ι → ℝ} (hγ : 0 < γ) (hv : LipschitzWith K v) (hM : 0 ≤ M)
    (hwv : ∀ z, |w z - v z| ≤ M)
    (heq : quadraticInfConv γ w x = w y₀ + (1 / (2 * γ)) * euclidSq (x - y₀)) :
    ‖x - y₀‖ ≤ 2 * γ * K + 2 * Real.sqrt (γ * M) := by
  have hw_lower : ∃ D₁ D₂ : ℝ, ∀ y, -D₁ * ‖y‖ - D₂ ≤ w y := by
    refine ⟨K, M - v 0, fun y ↦ ?_⟩
    have hlip := hv.dist_le_mul 0 y
    rw [Real.dist_eq, dist_zero_left] at hlip
    linarith [(abs_le.1 hlip).2, (abs_le.1 (hwv y)).1]
  exact norm_sub_le_of_add_smul_euclidSq_le hγ hv hM hwv
    (heq ▸ quadraticInfConv_le_self (bddBelow_range_quadraticInfConv_penalized hγ hw_lower x))

/-- **Lipschitz preservation under quadratic infimal convolution.** If `w : (ι → ℝ) → ℝ` is
`K`-Lipschitz and `0 < γ`, then `quadraticInfConv γ w` is also `K`-Lipschitz. -/
theorem lipschitzWith_quadraticInfConv {K : ℝ≥0} {w : (ι → ℝ) → ℝ} {γ : ℝ}
    (hw : LipschitzWith K w) (hγ : 0 < γ) :
    LipschitzWith K (quadraticInfConv γ w) := by
  have hw_lower : ∃ D₁ D₂ : ℝ, ∀ y, -D₁ * ‖y‖ - D₂ ≤ w y := by
    refine ⟨K, -w 0, fun y ↦ ?_⟩
    have hlip := hw.dist_le_mul 0 y
    rw [Real.dist_eq, dist_zero_left] at hlip
    linarith [(abs_le.1 hlip).2]
  have hstep (x₁ x₂ : ι → ℝ) :
      quadraticInfConv γ w x₁ - quadraticInfConv γ w x₂ ≤ K * ‖x₁ - x₂‖ := by
    have hbdd₁ := bddBelow_range_quadraticInfConv_penalized hγ hw_lower x₁
    have hle : quadraticInfConv γ w x₁ - K * ‖x₁ - x₂‖ ≤ quadraticInfConv γ w x₂ := by
      rw [quadraticInfConv_apply (w := w) (x := x₂)]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      have h1 := quadraticInfConv_le_apply hbdd₁ (y + (x₁ - x₂))
      rw [show x₁ - (y + (x₁ - x₂)) = x₂ - y by abel] at h1
      have hlip := hw.dist_le_mul (y + (x₁ - x₂)) y
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hlip
      linarith [(le_abs_self _).trans hlip]
    linarith
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  exact ⟨by have h2 := hstep x₂ x₁; rw [norm_sub_rev] at h2; linarith, hstep x₁ x₂⟩

end CoerciveQuadraticInfConv

/-! ### Exact computation and sharpness witnesses -/

section Witnesses

variable {ι : Type*} [Fintype ι]

/-- **Exact quadratic infimal convolution of `(1 / 2) * euclidSq`.** For `0 < γ` and every
`x : ι → ℝ`,
`quadraticInfConv γ (fun y ↦ (1 / 2) * euclidSq y) x = (1 / (2 * (1 + γ))) * euclidSq x`. -/
@[grind =]
theorem quadraticInfConv_half_euclidSq {γ : ℝ} (hγ : 0 < γ) (x : ι → ℝ) :
    quadraticInfConv γ (fun y ↦ (1 / 2 : ℝ) * euclidSq y) x =
      (1 / (2 * (1 + γ))) * euclidSq x := by
  have hbdd : BddBelow (Set.range fun y : ι → ℝ ↦
      (1 / 2 : ℝ) * euclidSq y + (1 / (2 * γ)) * euclidSq (x - y)) :=
    ⟨0, by
      rintro _ ⟨y, rfl⟩
      exact add_nonneg (mul_nonneg (by positivity) (euclidSq_nonneg y))
        (mul_nonneg (by positivity) (euclidSq_nonneg (x - y)))⟩
  rw [quadraticInfConv_eq_toReal_moreauYosida hγ hbdd]
  have hfun : (fun z : EuclideanSpace ℝ ι ↦
      (((1 / 2 : ℝ) * euclidSq (WithLp.equiv 2 (ι → ℝ) z) : ℝ) : EReal)) =
      (fun z : EuclideanSpace ℝ ι ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) := by
    ext z; congr 1
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
  rw [hfun, moreauYosida_half_norm_sq, EReal.toReal_coe, Real.coe_toNNReal γ hγ.le]
  have hnorm : ‖(WithLp.equiv 2 (ι → ℝ)).symm x‖ ^ 2 = euclidSq x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  simp [div_eq_inv_mul, mul_comm]

/-- **Sharpness witness for linear lower growth.** On any nonempty finite coordinate space
`ι → ℝ`, taking `w y = -euclidSq y` and `γ = 1` makes the penalized objective
`y ↦ -euclidSq y + (1 / (2 * 1)) * euclidSq (x - y)` unbounded below at every `x : ι → ℝ`. -/
theorem not_bddBelow_range_quadraticInfConv_neg_euclidSq [Nonempty ι] (x : ι → ℝ) :
    ¬ BddBelow (Set.range fun y : ι → ℝ ↦
      -euclidSq y + (1 / (2 * (1 : ℝ))) * euclidSq (x - y)) := by
  rintro ⟨M, hM⟩
  let S : ℝ := ∑ i : ι, x i
  let Q : ℝ := euclidSq x
  let c : ℝ := (Fintype.card ι : ℝ)
  have hc : 1 ≤ c := Nat.one_le_cast.2 Fintype.card_pos
  let t : ℝ := 2 * (|S| + |Q| + |M| + 1)
  have ht_ge_one : 1 ≤ t := by dsimp only [t]; linarith [abs_nonneg S, abs_nonneg Q, abs_nonneg M]
  let y : ι → ℝ := fun _ ↦ t
  have hy_mem : M ≤ -euclidSq y + (1 / (2 * (1 : ℝ))) * euclidSq (x - y) := hM ⟨y, rfl⟩
  have hqy : euclidSq y = c * t ^ 2 := by
    simp [y, c, Finset.sum_const, nsmul_eq_mul]
  have hqxy : euclidSq (x - y) = Q - 2 * S * t + c * t ^ 2 := by
    simp only [euclidSq_apply, Pi.sub_apply, y, Q, S, c]
    have hexp (i : ι) : (x i - t) ^ 2 = (x i) ^ 2 - 2 * x i * t + t ^ 2 := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hqy, hqxy] at hy_mem
  have hct : (1 / 2 : ℝ) * t ^ 2 ≤ (c / 2) * t ^ 2 := by nlinarith [sq_nonneg t]
  have hSt : -S * t ≤ |S| * t := by nlinarith [neg_le_abs S]
  have hQ : Q / 2 ≤ |Q| * t := by
    linarith [le_abs_self Q, abs_nonneg Q, le_mul_of_one_le_right (abs_nonneg Q) ht_ge_one]
  have hMabs : -|M| * t ≤ M := by
    linarith [neg_abs_le M, le_mul_of_one_le_right (abs_nonneg M) ht_ge_one]
  nlinarith [sq_nonneg t]

end Witnesses

end TauCeti
