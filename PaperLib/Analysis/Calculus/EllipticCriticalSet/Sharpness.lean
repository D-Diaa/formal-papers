/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticCriticalSet.HolderBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.EllipticCriticalSet.Counterexample
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Base-Case Examples and Hypothesis-Sharpness Counterexamples for Critical-Set Bounds

This module provides base-case examples and sharp necessity counterexamples (proved unconditionally
under standard Lean axioms) calibrating the uniform unit-ball codimension-two critical-set estimate
`PaperLib.Analysis.EllipticCriticalSet.HasUniformCriticalSetBound` for divergence-form elliptic
equations $\mathrm{div}(A \nabla u) = 0$:

1. **Zero-dimensional collapse and planar harmonic quadratic saddle**:
   `PaperLib.EllipticCriticalSet.not_hasUniformCriticalSetBound_zero` ($d = 0$ failure) and
   `PaperLib.EllipticCriticalSet.not_exists_ne_on_unitBall_zero_dim` (zero-dimensional unit-ball
   constancy); the planar harmonic quadratic saddle
   `PaperLib.EllipticCriticalSet.harmonicSaddleTwoDim` ($u(x_0, x_1) = x_0^2 - x_1^2$), its
   smoothness, Fréchet derivative, weak harmonicity, singleton critical set $\{0\}$ with
   $\mathcal{H}^{2-2}$-measure $1$, normalized ball $L^2$-oscillation doubling with $N_0 = 2$, and
   the combined nonempty-critical-set existence theorem
   `PaperLib.EllipticCriticalSet.exists_nontrivial_nonempty_criticalSet`.
2. **Sharpness counterexamples for every hypothesis of**
   `PaperLib.Analysis.EllipticCriticalSet.HasUniformCriticalSetBound`:
   - *Necessity of non-constancy*:
     `PaperLib.EllipticCriticalSet.not_exists_uniform_criticalSet_bound_without_nonconst` via the
     constant solution $u \equiv 0$ in any dimension $d \in \mathbb{N}$.
   - *Necessity of oscillation doubling*: the planar harmonic wave family
     `PaperLib.EllipticCriticalSet.harmonicWaveTwoDim k`
     ($u_k(x_0, x_1) = \cos(k x_0) \cosh(k x_1)$) producing arbitrarily many critical points in
     $B_1(0)$ and disproving any uniform bound without doubling.
   - *Necessity of uniform ellipticity and the elliptic PDE*: the one-coordinate quadratic
     `PaperLib.EllipticCriticalSet.quadraticCoordTwoDim` ($u(x_0, x_1) = x_0^2$), which has
     normalized doubling $N_0 = 2$ and infinite $\mathcal{H}^{2-2}$-measure critical set
     $\{0\} \times (-1, 1) \subset B_1(0)$, disproving any uniform bound without uniform ellipticity
     ($A \equiv 0$) or without the PDE ($A \equiv I_2$).

## Main definitions

* `PaperLib.EllipticCriticalSet.harmonicSaddleTwoDim`: planar harmonic quadratic saddle
  $u(x_0, x_1) = x_0^2 - x_1^2$.
* `PaperLib.EllipticCriticalSet.harmonicWaveTwoDim`: planar harmonic wave family
  $u_k(x_0, x_1) = \cos(k x_0) \cosh(k x_1)$.
* `PaperLib.EllipticCriticalSet.quadraticCoordTwoDim`: one-coordinate planar quadratic
  $u(x_0, x_1) = x_0^2$.

## Main results

* `PaperLib.EllipticCriticalSet.not_hasUniformCriticalSetBound_zero`: unconditional $d = 0$ failure
  of `PaperLib.Analysis.EllipticCriticalSet.HasUniformCriticalSetBound`.
* `PaperLib.EllipticCriticalSet.not_exists_ne_on_unitBall_zero_dim`: unconditional zero-dimensional
  constancy on $B_4(0) \subseteq \mathbb{R}^0$.
* `PaperLib.EllipticCriticalSet.contDiff_harmonicSaddleTwoDim`,
  `PaperLib.EllipticCriticalSet.hasFDerivAt_harmonicSaddleTwoDim`,
  `PaperLib.EllipticCriticalSet.isWeakDivFormSolutionOn_harmonicSaddleTwoDim`,
  `PaperLib.EllipticCriticalSet.ellipticCriticalSet_harmonicSaddleTwoDim`,
  `PaperLib.EllipticCriticalSet.ellipticCriticalSet_harmonicSaddleTwoDim_inter_ball`,
  `PaperLib.EllipticCriticalSet.hausdorffMeasure_ellipticCriticalSet_harmonicSaddleTwoDim_ball`,
  `PaperLib.EllipticCriticalSet.hasNormalizedBallL2DoublingOn_harmonicSaddleTwoDim`,
  `PaperLib.EllipticCriticalSet.exists_nontrivial_nonempty_criticalSet`: planar harmonic quadratic
  saddle properties and nonempty-critical-set admissibility.
* `PaperLib.EllipticCriticalSet.not_exists_uniform_criticalSet_bound_without_nonconst`: necessity of
  non-constancy.
* `PaperLib.EllipticCriticalSet.contDiff_harmonicWaveTwoDim`,
  `PaperLib.EllipticCriticalSet.isWeakDivFormSolutionOn_harmonicWaveTwoDim`,
  `PaperLib.EllipticCriticalSet.exists_ne_on_ball_harmonicWaveTwoDim`,
  `PaperLib.EllipticCriticalSet.mem_ellipticCriticalSet_harmonicWaveTwoDim_of_nat`,
  `PaperLib.EllipticCriticalSet.natCast_le_hausdorffMeasure_ellipticCriticalSet_harmonicWaveTwoDim`,
  `PaperLib.EllipticCriticalSet.not_exists_uniform_criticalSet_bound_without_doubling`: necessity of
  oscillation doubling.
* `PaperLib.EllipticCriticalSet.hasNormalizedBallL2DoublingOn_quadraticCoordTwoDim`,
  `PaperLib.EllipticCriticalSet.isWeakDivFormSolutionOn_zero_quadraticCoordTwoDim`,
  `PaperLib.EllipticCriticalSet.hausdorffMeasure_ellipticCriticalSet_quadraticCoordTwoDim_ball`,
  `PaperLib.EllipticCriticalSet.not_exists_uniform_criticalSet_bound_without_ellipticity`,
  `PaperLib.EllipticCriticalSet.not_exists_uniform_criticalSet_bound_without_pde`: necessity of
  uniform ellipticity and the divergence-form PDE.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (2001),
  Classics in Mathematics, Chapters 2 and 8, ISBN 978-3-540-41160-4.
* L. C. Evans, *Partial Differential Equations* (2010), Graduate Studies in Mathematics 19, Chapters
  2 and 6, ISBN 978-0-8218-4974-3.
* [L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of
  Functions*][lawrenceronald2025] (2025), Textbooks in Mathematics, Chapter 2,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, Zbl 1569.28001.

## Tags

elliptic PDE, critical set, Hausdorff measure, oscillation doubling, sharpness counterexample
-/

public section

namespace PaperLib.EllipticCriticalSet

section ZeroDimAndHarmonicSaddle

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

/-- Zero-dimensional collapse of
`PaperLib.Analysis.EllipticCriticalSet.HasUniformCriticalSetBound`: since the predicate requires
$d \ge 2$, it fails at $d = 0$ for all real parameters $\lambda_0, \alpha, M, N_0 \in \mathbb{R}$,
avoiding any negative Hausdorff dimension. -/
theorem not_hasUniformCriticalSetBound_zero (lam α M N₀ : ℝ) :
    ¬ PaperLib.Analysis.EllipticCriticalSet.HasUniformCriticalSetBound 0 lam α M N₀ :=
  PaperLib.Analysis.EllipticCriticalSet.not_hasUniformCriticalSetBound_of_lt_two
    (by decide) lam α M N₀

/-- Zero-dimensional unit-ball constancy: every real-valued function
$u : \mathbb{R}^0 \to \mathbb{R}$ fails non-constancy on $B_4(0) \subseteq \mathbb{R}^0$. -/
theorem not_exists_ne_on_unitBall_zero_dim (u : EuclideanSpace ℝ (Fin 0) → ℝ) :
    ¬ (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 0)) 4,
      ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 0)) 4, u x ≠ u y) :=
  not_exists_ne_on_zero_dim u (ball 0 4)

private lemma setIntegral_ball_zero_odd_eq_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hodd : ∀ w, f (-w) = -(f w)) (ρ : ℝ) :
    (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) ρ, f w) = 0 := by
  have : (volume : Measure (EuclideanSpace ℝ (Fin d))).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq⟩
  have := Measure.isNegInvariant_restrict (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (s := ball (0 : EuclideanSpace ℝ (Fin d)) ρ) (by simp [neg_ball])
  exact MeasureTheory.integral_eq_zero_of_odd hodd

private lemma setIntegral_ball_zero_two_mul_sq {f : EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℝ}
    (hf_two : ∀ w, f ((2 : ℝ) • w) = c * f w) (r : ℝ) :
    (∫ w in ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * r), (f w) ^ 2) =
      4 * c ^ 2 * ∫ w in ball (0 : EuclideanSpace ℝ (Fin 2)) r, (f w) ^ 2 := by
  have h := setIntegral_ball_comp_add_smul (fun w ↦ (f w) ^ 2) 0 0 zero_lt_two (r := r)
  have hfun : (fun w ↦ (f (0 + (2 : ℝ) • w)) ^ 2) = fun w ↦ c ^ 2 * (f w) ^ 2 := by
    ext w
    rw [zero_add, hf_two w]
    ring
  rw [hfun, integral_const_mul, smul_zero, add_zero] at h
  linarith

private lemma hasNormalizedBallL2DoublingOn_two_of_linear_quadratic
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hdecomp : ∀ x w, u (x + w) - u x = L x w + Q w)
    (hL_neg : ∀ x w, L x (-w) = -(L x w))
    (hL_two : ∀ x w, L x ((2 : ℝ) • w) = 2 * L x w)
    (hQ_neg : ∀ w, Q (-w) = Q w)
    (hQ_two : ∀ w, Q ((2 : ℝ) • w) = 4 * Q w)
    (hL_cont : ∀ x, Continuous (L x))
    (hQ_cont : Continuous Q) :
    HasNormalizedBallL2DoublingOn u 0 1 2 := by
  refine ⟨zero_lt_one, by norm_num, fun x _ r _ ↦ ?_⟩
  -- Step 1: Decompose the `L²`-oscillation by parity orthogonality on centered balls `ball 0 ρ`.
  have hsplit : ∀ ρ : ℝ, (∫ y in ball x ρ, (u y - u x) ^ 2) =
      (∫ w in ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, (L x w) ^ 2) +
        (∫ w in ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, (Q w) ^ 2) := fun ρ ↦ by
    have hshift : (∫ y in ball x ρ, (u y - u x) ^ 2) =
        ∫ w in ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, (u (x + w) - u x) ^ 2 := by
      have h := setIntegral_ball_comp_add_smul (fun y ↦ (u y - u x) ^ 2) x 0 zero_lt_one (r := ρ)
      simpa using h.symm
    have hfun : (fun w ↦ (u (x + w) - u x) ^ 2) =
        fun w ↦ ((L x w) ^ 2 + (Q w) ^ 2) + 2 * (L x w * Q w) := by
      ext w; rw [hdecomp x w]; ring
    have hiL : IntegrableOn (fun w ↦ (L x w) ^ 2) (ball 0 ρ) volume :=
      (((hL_cont x).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall
    have hiQ : IntegrableOn (fun w ↦ (Q w) ^ 2) (ball 0 ρ) volume :=
      ((hQ_cont.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall
    have hiSum : IntegrableOn (fun w ↦ (L x w) ^ 2 + (Q w) ^ 2) (ball 0 ρ) volume := hiL.add hiQ
    have hiLQ : IntegrableOn (fun w ↦ 2 * (L x w * Q w)) (ball 0 ρ) volume :=
      ((continuous_const.mul ((hL_cont x).mul hQ_cont)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall
    have hodd : (∫ w in ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, 2 * (L x w * Q w)) = 0 :=
      setIntegral_ball_zero_odd_eq_zero (fun w ↦ by rw [hL_neg, hQ_neg]; ring) ρ
    rw [hshift, hfun, integral_add hiSum hiLQ, hodd, add_zero, integral_add hiL hiQ]
  -- Step 2: Scale the homogeneous linear (`16`) and quadratic (`64`) parts from `r` to `2 * r`.
  have hscaleL := setIntegral_ball_zero_two_mul_sq (hL_two x) r
  have hscaleQ := setIntegral_ball_zero_two_mul_sq hQ_two r
  have hI₁ : 0 ≤ ∫ w in ball (0 : EuclideanSpace ℝ (Fin 2)) r, (L x w) ^ 2 :=
    integral_nonneg fun w ↦ sq_nonneg (L x w)
  have hpow : (2 : ℝ) ^ (((2 : ℕ) : ℝ) + 2 * (2 : ℝ)) = 64 := by norm_num
  rw [hsplit (2 * r), hsplit r, hscaleL, hscaleQ, hpow]
  linarith

private lemma hasFDerivAt_sq_proj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y i) ^ 2)
      ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x i) (x i) := by
    simpa using hasDerivAt_pow 2 (x i)
  exact (hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma smul_single_mem_ball_zero {i : Fin 2} {c R : ℝ} (hc : |c| < R) :
    c • EuclideanSpace.single i (1 : ℝ) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
  rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  exact hc

/-- Planar harmonic quadratic saddle $u(x_0, x_1) = x_0^2 - x_1^2$ on $\mathbb{R}^2$, serving as a
smooth non-constant harmonic example with nonempty singleton critical set $\{0\}$. -/
@[expose] def harmonicSaddleTwoDim (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 - (x 1) ^ 2

/-- Pointwise evaluation formula $u(x_0, x_1) = x_0^2 - x_1^2$ for `harmonicSaddleTwoDim`. -/
@[grind =]
theorem harmonicSaddleTwoDim_apply (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicSaddleTwoDim x = (x 0) ^ 2 - (x 1) ^ 2 := rfl

/-- Smoothness $u \in C^\infty(\mathbb{R}^2)$ of `harmonicSaddleTwoDim`. -/
theorem contDiff_harmonicSaddleTwoDim : ContDiff ℝ (⊤ : ℕ∞) harmonicSaddleTwoDim :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

/-- Explicit Fréchet derivative $Du(x)(v) = 2 x_0 v_0 - 2 x_1 v_1$ of `harmonicSaddleTwoDim`. -/
theorem hasFDerivAt_harmonicSaddleTwoDim (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt harmonicSaddleTwoDim
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
  ((hasFDerivAt_sq_proj 0 x).sub (hasFDerivAt_sq_proj 1 x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- `harmonicSaddleTwoDim` is a weak harmonic solution ($\mathrm{div}(I_2 \nabla u) = 0$) on every
open subset $U \subseteq \mathbb{R}^2$. -/
theorem isWeakDivFormSolutionOn_harmonicSaddleTwoDim {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) :
    IsWeakDivFormSolutionOn (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) harmonicSaddleTwoDim U := by
  refine isWeakDivFormSolutionOn_one_of_laplacian_eq_zero hU
    (contDiff_harmonicSaddleTwoDim.of_le (by simp)).contDiffOn fun x _ ↦ ?_
  have hd0 : (fun y ↦ fderiv ℝ harmonicSaddleTwoDim y (EuclideanSpace.single 0 1)) =
      fun y ↦ 2 * y 0 := funext fun y ↦ by
    rw [(hasFDerivAt_harmonicSaddleTwoDim y).fderiv]; simp
  have hd1 : (fun y ↦ fderiv ℝ harmonicSaddleTwoDim y (EuclideanSpace.single 1 1)) =
      fun y ↦ -(2 * y 1) := funext fun y ↦ by
    rw [(hasFDerivAt_harmonicSaddleTwoDim y).fderiv]; simp
  have hdd0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0) x
      (EuclideanSpace.single 0 1) = 2 := by
    have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul 2
    simpa using DFunLike.congr_fun hfd.fderiv (EuclideanSpace.single 0 (1 : ℝ))
  have hdd1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(2 * y 1)) x
      (EuclideanSpace.single 1 1) = -2 := by
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(2 * y 1))
        ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul
        (-2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)
    rw [hfd.fderiv]; simp
  rw [Fin.sum_univ_two, hd0, hd1, hdd0, hdd1]
  ring

/-- Exact critical-set formula for `harmonicSaddleTwoDim` on any subset $U \subseteq \mathbb{R}^2$:
$\mathcal{C}(u, U) = \{x \in U : x = 0\}$. -/
theorem ellipticCriticalSet_harmonicSaddleTwoDim (U : Set (EuclideanSpace ℝ (Fin 2))) :
    ellipticCriticalSet harmonicSaddleTwoDim U = {x ∈ U | x = 0} := by
  ext x
  rw [mem_ellipticCriticalSet_iff, (hasFDerivAt_harmonicSaddleTwoDim x).fderiv]
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h0 ↦ ?_, fun hx ↦ ?_⟩
  · have hx0 : 2 * x 0 = 0 := by
      simpa using DFunLike.congr_fun h0 (EuclideanSpace.single 0 (1 : ℝ))
    have hx1 : -(2 * x 1) = 0 := by
      simpa using DFunLike.congr_fun h0 (EuclideanSpace.single 1 (1 : ℝ))
    ext i
    fin_cases i
    · change x 0 = 0; linarith
    · change x 1 = 0; linarith
  · subst hx
    ext v
    simp

/-- On the unit ball $B_1(0) \subset B_4(0) \subseteq \mathbb{R}^2$, the critical set of
`harmonicSaddleTwoDim` is the singleton $\{0\}$. -/
theorem ellipticCriticalSet_harmonicSaddleTwoDim_inter_ball :
    ellipticCriticalSet harmonicSaddleTwoDim (ball 0 4) ∩ ball 0 1 = {0} := by
  rw [ellipticCriticalSet_harmonicSaddleTwoDim]
  ext x
  simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, rfl⟩, _⟩; rfl
  · rintro rfl; exact ⟨⟨mem_ball_self (by norm_num), rfl⟩, mem_ball_self zero_lt_one⟩

/-- Exact planar $(2 - 2)$-Hausdorff measure of the unit-ball critical set of
`harmonicSaddleTwoDim`: $\mathcal{H}^{2 - 2}(\mathcal{C}(u, B_4(0)) \cap B_1(0)) = 1$. -/
theorem hausdorffMeasure_ellipticCriticalSet_harmonicSaddleTwoDim_ball :
    μH[(2 - 2 : ℝ)] (ellipticCriticalSet harmonicSaddleTwoDim (ball 0 4) ∩ ball 0 1) = 1 := by
  rw [ellipticCriticalSet_harmonicSaddleTwoDim_inter_ball,
    hausdorffMeasure_planar_codim_two_eq_count, Measure.count_singleton]

/-- Normalized ball $L^2$-oscillation doubling at $(0, 1)$ with frequency parameter $N_0 = 2$ for
`harmonicSaddleTwoDim`. -/
theorem hasNormalizedBallL2DoublingOn_harmonicSaddleTwoDim :
    HasNormalizedBallL2DoublingOn harmonicSaddleTwoDim 0 1 2 :=
  hasNormalizedBallL2DoublingOn_two_of_linear_quadratic
    (L := fun x w ↦ 2 * x 0 * w 0 - 2 * x 1 * w 1)
    (Q := fun w ↦ (w 0) ^ 2 - (w 1) ^ 2)
    (fun x w ↦ by simp [harmonicSaddleTwoDim_apply]; ring)
    (fun x w ↦ by simp; ring)
    (fun x w ↦ by simp; ring)
    (fun w ↦ by simp)
    (fun w ↦ by simp; ring)
    (fun x ↦ (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.pow 2))

/-- Existence of a nontrivial planar solution with nonempty critical set for
`PaperLib.Analysis.EllipticCriticalSet.HasUniformCriticalSetBound`:
for every $\alpha \in (0, 1]$, the pair $(I_2, \mathrm{harmonicSaddleTwoDim})$ satisfies all
unit-ball elliptic, Hölder, weak-solution, doubling ($N_0 = 2$), and non-constancy hypotheses with
nonempty critical set $\mathcal{C}(u, B_4(0)) \cap B_1(0) = \{0\}$ of $\mathcal{H}^{2-2}$-measure
$1$. -/
theorem exists_nontrivial_nonempty_criticalSet {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsUniformlyEllipticMatrixField 1 A (ball 0 4) ∧
      HasHolderMatrixBound α 0 A (ball 0 4) ∧
      IsWeakDivFormSolutionOn A u (ball 0 4) ∧
      HasNormalizedBallL2DoublingOn u 0 1 2 ∧
      (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
        ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4, u x ≠ u y) ∧
      (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1).Nonempty ∧
      μH[(2 - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) = 1 := by
  refine ⟨fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ), harmonicSaddleTwoDim,
    isUniformlyEllipticMatrixField_one 2 (ball 0 4),
    hasHolderMatrixBound_const hα_pos hα_le 1 (ball 0 4),
    isWeakDivFormSolutionOn_harmonicSaddleTwoDim isOpen_ball,
    hasNormalizedBallL2DoublingOn_harmonicSaddleTwoDim,
    ?_,
    by rw [ellipticCriticalSet_harmonicSaddleTwoDim_inter_ball]; exact ⟨0, rfl⟩,
    hausdorffMeasure_ellipticCriticalSet_harmonicSaddleTwoDim_ball⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • EuclideanSpace.single 0 1
  refine ⟨0, mem_ball_self (by norm_num), e₀, smul_single_mem_ball_zero (by norm_num), ?_⟩
  simp [e₀, harmonicSaddleTwoDim_apply]

end ZeroDimAndHarmonicSaddle

section SharpnessCounterexamples

open MeasureTheory Metric Set Finset
open scoped ContDiff ENNReal

/-- Sharpness counterexample 1 (necessity of non-constancy): for every dimension $d \in \mathbb{N}$
and all admissible parameters $\lambda_0 \in (0, 1]$, $\alpha \in (0, 1]$, $M \ge 0$, and
$N_0 \ge 0$, omitting the non-constancy hypothesis destroys any finite uniform bound on
$\mathcal{H}^{d-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0))$ (realized by $A \equiv I_d$ and
$u \equiv 0$). -/
theorem not_exists_uniform_criticalSet_bound_without_nonconst {d : ℕ} {lam α M N₀ : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) :
    ¬ ∃ C : ℝ,
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C := by
  rintro ⟨C, hC⟩
  have hdoub : HasNormalizedBallL2DoublingOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) 0 1 N₀ :=
    ⟨zero_lt_one, hN₀, fun _ _ _ _ ↦ by simp⟩
  have hle := hC (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ ↦ 0)
    ((isUniformlyEllipticMatrixField_one d (ball 0 4)).mono_ellipticity hlam_pos hlam_le)
    ((hasHolderMatrixBound_const hα_pos hα_le 1 (ball 0 4)).mono_const hM)
    (isWeakDivFormSolutionOn_const _ 0 isOpen_ball) hdoub
  rw [hausdorffMeasure_ellipticCriticalSet_const_inter_ball_eq_top 0 0 zero_lt_one (by norm_num),
    top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

/-- Planar harmonic wave family $u_k(x_0, x_1) = \cos(k x_0) \cosh(k x_1)$ on $\mathbb{R}^2$,
accumulating arbitrarily many interior critical points in $B_1(0)$ as the frequency $k \to \infty$.
-/
@[expose] noncomputable def harmonicWaveTwoDim (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (k * x 0) * Real.cosh (k * x 1)

/-- Pointwise evaluation formula $u_k(x_0, x_1) = \cos(k x_0) \cosh(k x_1)$ for
`harmonicWaveTwoDim`. -/
@[grind =]
theorem harmonicWaveTwoDim_apply (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicWaveTwoDim k x = Real.cos (k * x 0) * Real.cosh (k * x 1) := rfl

/-- Smoothness $u_k \in C^\infty(\mathbb{R}^2)$ of `harmonicWaveTwoDim k`. -/
theorem contDiff_harmonicWaveTwoDim (k : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (harmonicWaveTwoDim k) :=
  (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
    (Real.contDiff_cosh.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))

private lemma hasFDerivAt_mul_proj_twoDim {f g : ℝ → ℝ} {f' g' : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1))
      ((f' * g (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (f (x 0) * g') • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hf_comp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0))
      (f' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (hf.comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg_comp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 1))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (hg.comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hL : (f (x 0)) • (g' • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
      (g (x 1)) • (f' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
      (f' * g (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (f (x 0) * g') • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  exact hL ▸ hf_comp.mul hg_comp

private lemma hasFDerivAt_harmonicWaveTwoDim (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (harmonicWaveTwoDim k)
      ((-(k * Real.sin (k * x 0) * Real.cosh (k * x 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (k * Real.cos (k * x 0) * Real.sinh (k * x 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (k * t)) (-(k * Real.sin (k * x 0))) (x 0) := by
    have h := (Real.hasDerivAt_cos (k * x 0)).comp (x 0) ((hasDerivAt_id (x 0)).const_mul k)
    exact h.congr_deriv (by ring)
  have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (k * t)) (k * Real.sinh (k * x 1)) (x 1) := by
    have h := (Real.hasDerivAt_cosh (k * x 1)).comp (x 1) ((hasDerivAt_id (x 1)).const_mul k)
    exact h.congr_deriv (by ring)
  have hL : (-(k * Real.sin (k * x 0)) * Real.cosh (k * x 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (Real.cos (k * x 0) * (k * Real.sinh (k * x 1))) •
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
      (-(k * Real.sin (k * x 0) * Real.cosh (k * x 1))) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (k * Real.cos (k * x 0) * Real.sinh (k * x 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  exact (hL ▸ hasFDerivAt_mul_proj_twoDim hcos hcosh).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- `harmonicWaveTwoDim k` is a weak harmonic solution ($\mathrm{div}(I_2 \nabla u_k) = 0$) on
every open subset $U \subseteq \mathbb{R}^2$. -/
theorem isWeakDivFormSolutionOn_harmonicWaveTwoDim (k : ℝ) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) :
    IsWeakDivFormSolutionOn (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (harmonicWaveTwoDim k) U := by
  refine isWeakDivFormSolutionOn_one_of_laplacian_eq_zero hU
    ((contDiff_harmonicWaveTwoDim k).of_le (by simp)).contDiffOn fun x _ ↦ ?_
  -- Step 1: Identify first coordinate partial derivatives of `harmonicWaveTwoDim k`.
  have hd0 : (fun y ↦ fderiv ℝ (harmonicWaveTwoDim k) y (EuclideanSpace.single 0 1)) =
      fun y ↦ (-(k * Real.sin (k * y 0))) * Real.cosh (k * y 1) := funext fun y ↦ by
    rw [(hasFDerivAt_harmonicWaveTwoDim k y).fderiv]; simp
  have hd1 : (fun y ↦ fderiv ℝ (harmonicWaveTwoDim k) y (EuclideanSpace.single 1 1)) =
      fun y ↦ (k * Real.cos (k * y 0)) * Real.sinh (k * y 1) := funext fun y ↦ by
    rw [(hasFDerivAt_harmonicWaveTwoDim k y).fderiv]; simp
  -- Step 2: Evaluate pure second coordinate partials and cancel via `Δ u_k = 0`.
  have hdd0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (-(k * Real.sin (k * y 0))) * Real.cosh (k * y 1)) x (EuclideanSpace.single 0 1) =
      -(k ^ 2 * Real.cos (k * x 0) * Real.cosh (k * x 1)) := by
    have hf : HasDerivAt (fun t : ℝ ↦ -(k * Real.sin (k * t)))
        (-(k ^ 2 * Real.cos (k * x 0))) (x 0) := by
      have h := (((Real.hasDerivAt_sin (k * x 0)).comp (x 0)
        ((hasDerivAt_id (x 0)).const_mul k)).const_mul k).neg
      exact h.congr_deriv (by ring)
    have hg : HasDerivAt (fun t : ℝ ↦ Real.cosh (k * t)) (k * Real.sinh (k * x 1)) (x 1) := by
      have h := (Real.hasDerivAt_cosh (k * x 1)).comp (x 1) ((hasDerivAt_id (x 1)).const_mul k)
      exact h.congr_deriv (by ring)
    rw [(hasFDerivAt_mul_proj_twoDim hf hg).fderiv]; simp
  have hdd1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (k * Real.cos (k * y 0)) * Real.sinh (k * y 1)) x (EuclideanSpace.single 1 1) =
      k ^ 2 * Real.cos (k * x 0) * Real.cosh (k * x 1) := by
    have hf : HasDerivAt (fun t : ℝ ↦ k * Real.cos (k * t))
        (-(k ^ 2 * Real.sin (k * x 0))) (x 0) := by
      have h := ((Real.hasDerivAt_cos (k * x 0)).comp (x 0)
        ((hasDerivAt_id (x 0)).const_mul k)).const_mul k
      exact h.congr_deriv (by ring)
    have hg : HasDerivAt (fun t : ℝ ↦ Real.sinh (k * t)) (k * Real.cosh (k * x 1)) (x 1) := by
      have h := (Real.hasDerivAt_sinh (k * x 1)).comp (x 1) ((hasDerivAt_id (x 1)).const_mul k)
      exact h.congr_deriv (by ring)
    rw [(hasFDerivAt_mul_proj_twoDim hf hg).fderiv]; simp; ring
  rw [Fin.sum_univ_two, hd0, hd1, hdd0, hdd1]
  ring

/-- Non-constancy of `harmonicWaveTwoDim k` on $B_4(0) \subseteq \mathbb{R}^2$ for all $k \ge 1$.
-/
theorem exists_ne_on_ball_harmonicWaveTwoDim {k : ℝ} (hk : 1 ≤ k) :
    ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
      ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
        harmonicWaveTwoDim k x ≠ harmonicWaveTwoDim k y := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  let y : EuclideanSpace ℝ (Fin 2) := (Real.pi / k) • EuclideanSpace.single 0 1
  have hy_mem : y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4 :=
    smul_single_mem_ball_zero (by
      rw [abs_of_pos (div_pos Real.pi_pos hk_pos)]
      exact (div_le_self Real.pi_pos.le hk).trans_lt Real.pi_lt_four)
  refine ⟨0, mem_ball_self (by norm_num), y, hy_mem, ?_⟩
  have hy0 : k * y 0 = Real.pi := by
    simp only [y, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
    exact mul_div_cancel₀ Real.pi hk_pos.ne'
  have hy1 : k * y 1 = 0 := by simp [y]
  simp only [harmonicWaveTwoDim_apply, PiLp.zero_apply, mul_zero, Real.cos_zero, Real.cosh_zero,
    mul_one, hy0, hy1, Real.cos_pi]
  norm_num

/-- Every lattice point $(m \pi / k, 0)$ with $m \in \mathbb{N}$ and $m \pi / k < 1$ ($k > 0$) is an
interior critical point of `harmonicWaveTwoDim k` inside $B_1(0) \subset B_4(0)$. -/
theorem mem_ellipticCriticalSet_harmonicWaveTwoDim_of_nat {k : ℝ} (hk : 0 < k) {m : ℕ}
    (hm : (m : ℝ) * Real.pi / k < 1) :
    ((m : ℝ) * Real.pi / k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      ellipticCriticalSet (harmonicWaveTwoDim k) (ball 0 4) ∩ ball 0 1 := by
  set x : EuclideanSpace ℝ (Fin 2) := ((m : ℝ) * Real.pi / k) • EuclideanSpace.single 0 1
  have hx_nonneg : 0 ≤ (m : ℝ) * Real.pi / k :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le) hk.le
  have hx1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    smul_single_mem_ball_zero (by rwa [abs_of_nonneg hx_nonneg])
  have hx4 : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4 :=
    ball_subset_ball (by norm_num) hx1
  refine ⟨mem_ellipticCriticalSet_iff.mpr ⟨hx4, ?_⟩, hx1⟩
  rw [(hasFDerivAt_harmonicWaveTwoDim k x).fderiv]
  have hx0 : k * x 0 = (m : ℝ) * Real.pi := by
    simp only [x, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
    exact mul_div_cancel₀ ((m : ℝ) * Real.pi) hk.ne'
  have hx1_coord : k * x 1 = 0 := by simp [x]
  ext v
  simp [hx0, hx1_coord, Real.sin_nat_mul_pi]

/-- Lower bound on the critical-set cardinality of `harmonicWaveTwoDim (4 * (n + 1))` in $B_1(0)$:
for every $n \in \mathbb{N}$,
$n \le \mathcal{H}^{2 - 2}(\mathcal{C}(u_{4(n+1)}, B_4(0)) \cap B_1(0))$. -/
theorem natCast_le_hausdorffMeasure_ellipticCriticalSet_harmonicWaveTwoDim (n : ℕ) :
    (n : ℝ≥0∞) ≤
      μH[(2 - 2 : ℝ)]
        (ellipticCriticalSet (harmonicWaveTwoDim (4 * (n + 1 : ℝ))) (ball 0 4) ∩ ball 0 1) := by
  let k : ℝ := 4 * (n + 1 : ℝ)
  have hk_pos : 0 < k := by positivity
  let f : Fin n → EuclideanSpace ℝ (Fin 2) :=
    fun m ↦ ((m : ℝ) * Real.pi / k) • EuclideanSpace.single 0 1
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp only [f, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one] at h0
    have hmul : (m₁ : ℝ) * Real.pi = (m₂ : ℝ) * Real.pi := (div_left_inj₀ hk_pos.ne').mp h0
    have hcast : (m₁ : ℝ) = (m₂ : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hmul
    exact Fin.ext (Nat.cast_injective hcast)
  have hsub : ((Finset.univ.image f : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ellipticCriticalSet (harmonicWaveTwoDim k) (ball 0 4) ∩ ball 0 1 := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨m, -, rfl⟩
    have hm_lt : (m : ℝ) * Real.pi / k < 1 := by
      rw [div_lt_one hk_pos]
      have hm_n : (m : ℝ) < (n + 1 : ℝ) := by
        have hm' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr m.isLt
        linarith
      nlinarith [Real.pi_lt_four, Nat.cast_nonneg (α := ℝ) m]
    exact mem_ellipticCriticalSet_harmonicWaveTwoDim_of_nat hk_pos hm_lt
  have hcard : μH[(2 - 2 : ℝ)]
      ((Finset.univ.image f : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = (n : ℝ≥0∞) := by
    rw [hausdorffMeasure_planar_codim_two_eq_count, Measure.count_apply_finset,
      Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  exact hcard.symm.trans_le (measure_mono hsub)

/-- Sharpness counterexample 2 (necessity of oscillation doubling): in dimension $d = 2$, for all
admissible $\lambda_0 \in (0, 1]$, $\alpha \in (0, 1]$, and $M \ge 0$, omitting the normalized ball
$L^2$-oscillation doubling bound destroys any finite uniform bound on
$\mathcal{H}^{2-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0))$ (realized by $A \equiv I_2$ and
$u =$ `harmonicWaveTwoDim (4 * (n + 1))` as $n \to \infty$). -/
theorem not_exists_uniform_criticalSet_bound_without_doubling {lam α M : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM : 0 ≤ M) :
    ¬ ∃ C : ℝ,
      ∀ (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
        (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4, u x ≠ u y) →
        μH[(2 - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C := by
  rintro ⟨C, hC⟩
  let n : ℕ := ⌊max C 0⌋₊ + 1
  have hn_gt : max C 0 < (n : ℝ) := by
    simpa [n] using Nat.lt_floor_add_one (max C 0)
  have hk_ge : (1 : ℝ) ≤ 4 * (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hupper := hC (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (harmonicWaveTwoDim (4 * (n + 1 : ℝ)))
    ((isUniformlyEllipticMatrixField_one 2 (ball 0 4)).mono_ellipticity hlam_pos hlam_le)
    ((hasHolderMatrixBound_const hα_pos hα_le 1 (ball 0 4)).mono_const hM)
    (isWeakDivFormSolutionOn_harmonicWaveTwoDim (4 * (n + 1 : ℝ)) isOpen_ball)
    (exists_ne_on_ball_harmonicWaveTwoDim hk_ge)
  have hle : (n : ℝ≥0∞) ≤ ENNReal.ofReal (max C 0) :=
    (natCast_le_hausdorffMeasure_ellipticCriticalSet_harmonicWaveTwoDim n).trans
      (hupper.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
  have hreal : (n : ℝ) ≤ max C 0 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (le_max_right C 0)] at h
    exact h
  linarith

/-- One-coordinate planar quadratic $u(x_0, x_1) = x_0^2$ on $\mathbb{R}^2$, which is smooth,
non-constant, and satisfies normalized ball $L^2$-oscillation doubling with $N_0 = 2$ while
having the infinite vertical critical segment $\{0\} \times (-1, 1) \subset B_1(0)$. -/
@[expose] def quadraticCoordTwoDim (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2

/-- Pointwise evaluation formula $u(x_0, x_1) = x_0^2$ for `quadraticCoordTwoDim`. -/
@[grind =]
theorem quadraticCoordTwoDim_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadraticCoordTwoDim x = (x 0) ^ 2 := rfl

private lemma hasFDerivAt_quadraticCoordTwoDim (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quadraticCoordTwoDim
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
  hasFDerivAt_sq_proj 0 x

private lemma exists_ne_on_ball_quadraticCoordTwoDim :
    ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
      ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
        quadraticCoordTwoDim x ≠ quadraticCoordTwoDim y := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • EuclideanSpace.single 0 1
  refine ⟨0, mem_ball_self (by norm_num), e₀, smul_single_mem_ball_zero (by norm_num), ?_⟩
  simp [e₀, quadraticCoordTwoDim_apply]

/-- Normalized ball $L^2$-oscillation doubling at $(0, 1)$ with frequency parameter $N_0 = 2$ for
`quadraticCoordTwoDim`. -/
theorem hasNormalizedBallL2DoublingOn_quadraticCoordTwoDim :
    HasNormalizedBallL2DoublingOn quadraticCoordTwoDim 0 1 2 :=
  hasNormalizedBallL2DoublingOn_two_of_linear_quadratic
    (L := fun x w ↦ 2 * x 0 * w 0)
    (Q := fun w ↦ (w 0) ^ 2)
    (fun x w ↦ by simp [quadraticCoordTwoDim_apply]; ring)
    (fun x w ↦ by simp)
    (fun x w ↦ by simp; ring)
    (fun w ↦ by simp)
    (fun w ↦ by simp; ring)
    (fun x ↦ continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)

/-- `quadraticCoordTwoDim` is a degenerate weak solution of $\mathrm{div}(0 \cdot \nabla u) = 0$
on every open subset $U \subseteq \mathbb{R}^2$. -/
theorem isWeakDivFormSolutionOn_zero_quadraticCoordTwoDim {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) :
    IsWeakDivFormSolutionOn (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) quadraticCoordTwoDim U :=
  ⟨hU, ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).contDiffOn,
    fun _ _ _ _ ↦ by simp⟩

/-- The unit-ball critical set of `quadraticCoordTwoDim` has infinite $(2 - 2)$-Hausdorff measure:
$\mathcal{H}^{2 - 2}(\mathcal{C}(u, B_4(0)) \cap B_1(0)) = \infty$. -/
theorem hausdorffMeasure_ellipticCriticalSet_quadraticCoordTwoDim_ball :
    μH[(2 - 2 : ℝ)] (ellipticCriticalSet quadraticCoordTwoDim (ball 0 4) ∩ ball 0 1) = ⊤ := by
  rw [hausdorffMeasure_planar_codim_two_eq_count]
  refine Measure.count_apply_infinite ?_
  let ι : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ (1 / (n + 2 : ℝ)) • EuclideanSpace.single 1 1
  have hinj : Function.Injective ι := fun n₁ n₂ h ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp only [ι, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one,
      one_div, inv_inj] at h1
    exact Nat.cast_injective (by linarith : (n₁ : ℝ) = (n₂ : ℝ))
  refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
  have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hlt1 : 1 / (n + 2 : ℝ) < 1 := by
    rw [div_lt_one hpos]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmem1 : ι n ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    smul_single_mem_ball_zero (by rwa [abs_of_pos (div_pos zero_lt_one hpos)])
  have hmem4 : ι n ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4 :=
    ball_subset_ball (by norm_num) hmem1
  refine ⟨mem_ellipticCriticalSet_iff.mpr ⟨hmem4, ?_⟩, hmem1⟩
  rw [(hasFDerivAt_quadraticCoordTwoDim (ι n)).fderiv]
  ext v
  simp [ι]

/-- Sharpness counterexample 3 (necessity of uniform ellipticity): in dimension $d = 2$, for all
$\alpha \in (0, 1]$, $M \ge 0$, and $N_0 \ge 2$, weakening uniform ellipticity to symmetry alone
destroys any finite uniform bound on $\mathcal{H}^{2-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0))$
(realized by $A \equiv 0$ and $u =$ `quadraticCoordTwoDim`). -/
theorem not_exists_uniform_criticalSet_bound_without_ellipticity {α M N₀ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM : 0 ≤ M) (hN₀ : 2 ≤ N₀) :
    ¬ ∃ C : ℝ,
      ∀ (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
        (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4, (A x).IsSymm) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4, u x ≠ u y) →
        μH[(2 - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C := by
  rintro ⟨C, hC⟩
  have hle := hC (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) quadraticCoordTwoDim
    (fun _ _ ↦ Matrix.isSymm_zero)
    ((hasHolderMatrixBound_const hα_pos hα_le 0 (ball 0 4)).mono_const hM)
    (isWeakDivFormSolutionOn_zero_quadraticCoordTwoDim isOpen_ball)
    (hasNormalizedBallL2DoublingOn_quadraticCoordTwoDim.mono_freq hN₀)
    exists_ne_on_ball_quadraticCoordTwoDim
  rw [hausdorffMeasure_ellipticCriticalSet_quadraticCoordTwoDim_ball, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

/-- Sharpness counterexample 4 (necessity of the elliptic PDE): in dimension $d = 2$, for all
$\lambda_0 \in (0, 1]$, $\alpha \in (0, 1]$, $M \ge 0$, and $N_0 \ge 2$, weakening
`IsWeakDivFormSolutionOn A u (ball 0 4)` to $C^1$ regularity alone destroys any finite uniform
bound on $\mathcal{H}^{2-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0))$ (realized by $A \equiv I_2$ and
$u =$ `quadraticCoordTwoDim`). -/
theorem not_exists_uniform_criticalSet_bound_without_pde {lam α M N₀ : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hM : 0 ≤ M) (hN₀ : 2 ≤ N₀) :
    ¬ ∃ C : ℝ,
      ∀ (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
        (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        ContDiffOn ℝ 1 u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4, u x ≠ u y) →
        μH[(2 - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C := by
  rintro ⟨C, hC⟩
  have hle := hC (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) quadraticCoordTwoDim
    ((isUniformlyEllipticMatrixField_one 2 (ball 0 4)).mono_ellipticity hlam_pos hlam_le)
    ((hasHolderMatrixBound_const hα_pos hα_le 1 (ball 0 4)).mono_const hM)
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).contDiffOn
    (hasNormalizedBallL2DoublingOn_quadraticCoordTwoDim.mono_freq hN₀)
    exists_ne_on_ball_quadraticCoordTwoDim
  rw [hausdorffMeasure_ellipticCriticalSet_quadraticCoordTwoDim_ball, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

end SharpnessCounterexamples

end PaperLib.EllipticCriticalSet

end
