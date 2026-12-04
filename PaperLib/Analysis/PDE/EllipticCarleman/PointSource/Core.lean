/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Point-Source Elliptic Carleman Normals, Cauchy Data, and Rellich--Morawetz Calculus

This module develops intrinsic outward unit normals via the Peano tangent half-space condition,
vanishing-Cauchy-data derivative rigidity, exponential Laplacian conjugation, and the exact
pointwise and integrated Rellich--Morawetz divergence identities on bounded `C^{1,1}` domains in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) under standard Lean axioms.

## Main definitions

* `PaperLib.EllipticCarleman.IsIntrinsicOutwardNormal`,
  `PaperLib.EllipticCarleman.intrinsicOutwardNormal`: intrinsic outward unit normal at a boundary
  point and canonical normal selector (`0` when none exists).
* `PaperLib.EllipticCarleman.pointSourceCarlemanWeight`: singular exterior point-source Carleman
  weight `exp (2 * lam * ‖x - x₀‖ ^ (-β))`.
* `PaperLib.EllipticCarleman.complexGradNormSq`, `PaperLib.EllipticCarleman.complexLaplacian`:
  squared gradient norm and componentwise Laplacian for complex-valued functions on `ℝ^d`.
* `PaperLib.EllipticCarleman.divergence`: coordinate divergence of a vector field on `ℝ^d`.
* `PaperLib.EllipticCarleman.rellichMorawetzPotQ`, `PaperLib.EllipticCarleman.rellichMorawetzPotA`,
  `PaperLib.EllipticCarleman.rellichMorawetzSymOp`,
  `PaperLib.EllipticCarleman.rellichMorawetzSkewOp`,
  `PaperLib.EllipticCarleman.rellichMorawetzFlux`: conjugate potentials, symmetric/skew-symmetric
  operators, and elliptic Rellich--Morawetz flux field.

## Main results

* `PaperLib.EllipticCarleman.IsIntrinsicOutwardNormal.unique`,
  `PaperLib.EllipticCarleman.IsIntrinsicOutwardNormal.uniqueDiffWithinAt_closure`,
  `PaperLib.EllipticCarleman.frontier_ball_eq_sphere`,
  `PaperLib.EllipticCarleman.intrinsicOutwardNormal_ball`,
  `PaperLib.EllipticCarleman.IsC11Domain.isIntrinsicOutwardNormal`,
  `PaperLib.EllipticCarleman.IsC11Domain.intrinsicOutwardNormal_eq_c1OutwardNormal`,
  `PaperLib.EllipticCarleman.IsC11Domain.uniqueDiffOn_closure`,
  `PaperLib.EllipticCarleman.eq_zero_of_hasFDerivWithinAt_of_vanishing_cauchy`,
  `PaperLib.EllipticCarleman.fderivWithin_eq_zero_of_vanishing_cauchy`: uniqueness, ball and
  `C^{1,1}` existence, unique differentiability on `closure Ω`, and vanishing of full boundary
  Fréchet derivatives under homogeneous Cauchy data.
* `PaperLib.EllipticCarleman.exp_mul_laplacian_eq_rellichMorawetz_add`,
  `PaperLib.EllipticCarleman.rellich_morawetz_pointwise_identity`,
  `PaperLib.EllipticCarleman.contDiff_and_hasCompactSupport_indicator_rellichMorawetzFlux`,
  `PaperLib.EllipticCarleman.integrableOn_divergence_rellichMorawetzFlux`,
  `PaperLib.EllipticCarleman.integral_divergence_rellichMorawetzFlux_eq_zero`: exponential
  conjugation, exact pointwise Rellich--Morawetz multiplier identity, compactly supported `C¹` zero
  extension of the Rellich--Morawetz flux, and vanishing interior divergence integral.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  `doi:10.1007/978-3-642-61497-2`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 2007
  (orig. 1985), `doi:10.1007/978-3-540-49938-1`.
* J. Le Rousseau and G. Lebeau, *On Carleman estimates for elliptic and parabolic operators.
  Applications to unique continuation and control of parabolic equations*, ESAIM Control Optim.
  Calc. Var. **18** (2012), no. 3, 712–747, `doi:10.1051/cocv/2011168`.
* G. Lebeau and L. Robbiano, *Contrôle exact de l'équation de la chaleur*, Comm. Partial
  Differential Equations **20** (1995), no. 1–2, 335–356, `doi:10.1080/03605309508821097`.
* D. Jerison and C. E. Kenig, *Unique Continuation and Absence of Positive Eigenvalues for
  Schrodinger Operators*, Ann. of Math. (2) **121** (1985), no. 3, 463–494,
  `doi:10.2307/1971205`.
-/

public section

noncomputable section

namespace PaperLib.EllipticCarleman

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Intrinsic outward unit normal, Carleman weight, and complex operators -/

section Definitions

variable {d : ℕ}

/-- A vector `ν ∈ ℝ^d` is an intrinsic outward unit normal to `Ω ⊆ ℝ^d` at `x` if `‖ν‖ = 1`, rays
from `x` in directions `w` with `⟪ν, w⟫_ℝ < 0` initially enter `Ω`, and rays in directions `w` with
`0 < ⟪ν, w⟫_ℝ` initially stay outside `closure Ω`. -/
def IsIntrinsicOutwardNormal (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x ν : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖ν‖ = 1 ∧
    ∀ w : EuclideanSpace ℝ (Fin d),
      (⟪ν, w⟫_ℝ < 0 → ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, x + t • w ∈ Ω) ∧
      (0 < ⟪ν, w⟫_ℝ → ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, x + t • w ∉ closure Ω)

theorem isIntrinsicOutwardNormal_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x ν : EuclideanSpace ℝ (Fin d)) :
    IsIntrinsicOutwardNormal Ω x ν =
      (‖ν‖ = 1 ∧ ∀ w : EuclideanSpace ℝ (Fin d),
        (⟪ν, w⟫_ℝ < 0 → ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, x + t • w ∈ Ω) ∧
        (0 < ⟪ν, w⟫_ℝ → ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, x + t • w ∉ closure Ω)) := by
  rw [IsIntrinsicOutwardNormal]

@[grind =]
theorem isIntrinsicOutwardNormal_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x ν : EuclideanSpace ℝ (Fin d)) :
    IsIntrinsicOutwardNormal Ω x ν ↔
      ‖ν‖ = 1 ∧ ∀ w : EuclideanSpace ℝ (Fin d),
        (⟪ν, w⟫_ℝ < 0 → ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, x + t • w ∈ Ω) ∧
        (0 < ⟪ν, w⟫_ℝ → ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, x + t • w ∉ closure Ω) := by
  rw [IsIntrinsicOutwardNormal]

/-- Every intrinsic outward unit normal has unit norm. -/
theorem IsIntrinsicOutwardNormal.norm_eq_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x ν : EuclideanSpace ℝ (Fin d)} (hν : IsIntrinsicOutwardNormal Ω x ν) : ‖ν‖ = 1 :=
  (isIntrinsicOutwardNormal_iff Ω x ν).mp hν |>.1

/-- Any point admitting an intrinsic outward unit normal to `Ω` lies in `frontier Ω`. -/
theorem IsIntrinsicOutwardNormal.mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x ν : EuclideanSpace ℝ (Fin d)} (hν : IsIntrinsicOutwardNormal Ω x ν) : x ∈ frontier Ω := by
  obtain ⟨hunit, hspec⟩ := (isIntrinsicOutwardNormal_iff Ω x ν).mp hν
  have hself : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hunit, one_pow]
  obtain ⟨ε₁, hε₁, hin⟩ := (hspec (-ν)).1 (by rw [inner_neg_right, hself]; norm_num)
  obtain ⟨ε₂, hε₂, hout⟩ := (hspec ν).2 (by rw [hself]; exact zero_lt_one)
  refine ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_, fun hx_int ↦ ?_⟩
  · let t : ℝ := min (ε₁ / 2) (r / 2)
    have ht_pos : 0 < t := by positivity
    refine ⟨x + t • (-ν), hin t ⟨ht_pos, (min_le_left _ _).trans_lt (half_lt_self hε₁)⟩, ?_⟩
    rw [dist_comm, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_neg, hunit,
      mul_one]
    exact (min_le_right _ _).trans_lt (half_lt_self hr)
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_int)
    let t : ℝ := min (ε₂ / 2) (r / 2)
    have ht_pos : 0 < t := by positivity
    have ht_ball : x + t • ν ∈ ball x r := by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hunit, mul_one]
      exact (min_le_right _ _).trans_lt (half_lt_self hr)
    exact hout t ⟨ht_pos, (min_le_left _ _).trans_lt (half_lt_self hε₂)⟩
      (subset_closure (interior_subset (hball ht_ball)))

/-- Canonical intrinsic outward unit normal `ν_Ω(x)` to `Ω` at `x`: returns the intrinsic outward
unit normal when one exists, and `0` otherwise. -/
def intrinsicOutwardNormal (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ ν, IsIntrinsicOutwardNormal Ω x ν then h.choose else 0

theorem intrinsicOutwardNormal_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    intrinsicOutwardNormal Ω x = by
      classical
      exact if h : ∃ ν, IsIntrinsicOutwardNormal Ω x ν then h.choose else 0 := by
  rw [intrinsicOutwardNormal]

theorem intrinsicOutwardNormal_of_not_exists {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (h : ¬ ∃ ν, IsIntrinsicOutwardNormal Ω x ν) :
    intrinsicOutwardNormal Ω x = 0 := by
  rw [intrinsicOutwardNormal_def]; exact dite_eq_right_of_eq_false (eq_false h)

@[simp, grind =]
theorem intrinsicOutwardNormal_of_notMem_frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ frontier Ω) :
    intrinsicOutwardNormal Ω x = 0 :=
  intrinsicOutwardNormal_of_not_exists fun ⟨_, hν⟩ ↦ hx hν.mem_frontier

/-- Singular exterior point-source Carleman weight `exp (2 * lam * ‖x - x₀‖ ^ (-β))`. -/
def pointSourceCarlemanWeight (x₀ : EuclideanSpace ℝ (Fin d)) (lam β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (2 * lam * ‖x - x₀‖ ^ (-β))

theorem pointSourceCarlemanWeight_def (x₀ : EuclideanSpace ℝ (Fin d)) (lam β : ℝ) :
    pointSourceCarlemanWeight x₀ lam β = fun x ↦ Real.exp (2 * lam * ‖x - x₀‖ ^ (-β)) := by
  ext x; rw [pointSourceCarlemanWeight]

@[grind =]
theorem pointSourceCarlemanWeight_apply (x₀ : EuclideanSpace ℝ (Fin d)) (lam β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointSourceCarlemanWeight x₀ lam β x = Real.exp (2 * lam * ‖x - x₀‖ ^ (-β)) := by
  rw [pointSourceCarlemanWeight]

/-- The point-source Carleman weight is strictly positive everywhere. -/
theorem pointSourceCarlemanWeight_pos (x₀ : EuclideanSpace ℝ (Fin d)) (lam β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < pointSourceCarlemanWeight x₀ lam β x := by
  rw [pointSourceCarlemanWeight_apply]; exact Real.exp_pos _

/-- Coordinate squared gradient norm `∑ i, ‖∂_i v(x)‖^2` of `v : ℝ^d → ℂ`. -/
def complexGradNormSq (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2

theorem complexGradNormSq_def (v : EuclideanSpace ℝ (Fin d) → ℂ) :
    complexGradNormSq v =
      fun x ↦ ∑ i : Fin d, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2 := by
  ext x; rw [complexGradNormSq]

@[grind =]
theorem complexGradNormSq_apply (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexGradNormSq v x = ∑ i : Fin d, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [complexGradNormSq]

/-- Nonnegativity of `complexGradNormSq`. -/
theorem complexGradNormSq_nonneg (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ complexGradNormSq v x := by
  rw [complexGradNormSq_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- When `v : ℝ^d → ℂ` is `ℝ`-differentiable at `x`, `complexGradNormSq v x` equals the sum of
squared Euclidean gradient norms of the real and imaginary parts of `v`. -/
theorem complexGradNormSq_eq_add_norm_gradient_sq {v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) :
    complexGradNormSq v x =
      ‖gradient (fun y ↦ (v y).re) x‖ ^ 2 + ‖gradient (fun y ↦ (v y).im) x‖ ^ 2 := by
  have hre : fderiv ℝ (fun y ↦ (v y).re) x = Complex.reCLM.comp (fderiv ℝ v x) :=
    (Complex.reCLM.hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  have him : fderiv ℝ (fun y ↦ (v y).im) x = Complex.imCLM.comp (fderiv ℝ v x) :=
    (Complex.imCLM.hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  have hnorm_grad : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ‖gradient g x‖ ^ 2 = ∑ i : Fin d, (fderiv ℝ g x (EuclideanSpace.single i 1)) ^ 2 := fun g ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, show (∇ g x).ofLp i = ⟪∇ g x, EuclideanSpace.single i 1⟫_ℝ by
      rw [PiLp.inner_apply]; simp [PiLp.single_apply], inner_gradient_left]
  rw [complexGradNormSq_apply, hnorm_grad, hnorm_grad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hre, him, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.sq_norm, Complex.normSq_apply]; ring

/-- Componentwise Euclidean Laplacian `Δ(Re v)(x) + i Δ(Im v)(x)` of `v : ℝ^d → ℂ`. -/
def complexLaplacian (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((Δ (fun y ↦ (v y).re) x : ℝ) : ℂ) + Complex.I * ((Δ (fun y ↦ (v y).im) x : ℝ) : ℂ)

theorem complexLaplacian_def (v : EuclideanSpace ℝ (Fin d) → ℂ) :
    complexLaplacian v = fun x ↦
      ((Δ (fun y ↦ (v y).re) x : ℝ) : ℂ) + Complex.I * ((Δ (fun y ↦ (v y).im) x : ℝ) : ℂ) := by
  ext x; rw [complexLaplacian]

@[grind =]
theorem complexLaplacian_apply (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexLaplacian v x =
      ((Δ (fun y ↦ (v y).re) x : ℝ) : ℂ) + Complex.I * ((Δ (fun y ↦ (v y).im) x : ℝ) : ℂ) := by
  rw [complexLaplacian]

theorem complexLaplacian_re (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (complexLaplacian v x).re = Δ (fun y ↦ (v y).re) x := by simp [complexLaplacian_apply]

theorem complexLaplacian_im (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (complexLaplacian v x).im = Δ (fun y ↦ (v y).im) x := by simp [complexLaplacian_apply]

/-- Squared complex norm of `complexLaplacian v x` as the sum of squared real Laplacians. -/
theorem norm_complexLaplacian_sq (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖complexLaplacian v x‖ ^ 2 =
      ‖Δ (fun y ↦ (v y).re) x‖ ^ 2 + ‖Δ (fun y ↦ (v y).im) x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, complexLaplacian_re, complexLaplacian_im,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring

end Definitions

/-! ### Section 2: Uniqueness, `C^{1,1}` existence, unique differentiability, and Cauchy data -/

section NormalAndCauchy

variable {d : ℕ}

/-- Uniqueness of the intrinsic outward unit normal to `Ω` at any point `x ∈ ℝ^d`. -/
theorem IsIntrinsicOutwardNormal.unique {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x ν₁ ν₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : IsIntrinsicOutwardNormal Ω x ν₁) (h₂ : IsIntrinsicOutwardNormal Ω x ν₂) :
    ν₁ = ν₂ := by
  by_contra hne
  obtain ⟨hn₁, hs₁⟩ := (isIntrinsicOutwardNormal_iff Ω x ν₁).mp h₁
  obtain ⟨hn₂, hs₂⟩ := (isIntrinsicOutwardNormal_iff Ω x ν₂).mp h₂
  let w : EuclideanSpace ℝ (Fin d) := ν₂ - ν₁
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have hw_sq : ‖w‖ ^ 2 = 2 - 2 * ⟪ν₁, ν₂⟫_ℝ := by
    rw [show w = ν₂ - ν₁ from rfl, norm_sub_sq_real, hn₂, hn₁, real_inner_comm ν₁ ν₂]; ring
  have hin₁ : ⟪ν₁, w⟫_ℝ < 0 := by
    rw [show w = ν₂ - ν₁ from rfl, inner_sub_right, real_inner_self_eq_norm_sq, hn₁]; linarith
  have hout₂ : 0 < ⟪ν₂, w⟫_ℝ := by
    rw [show w = ν₂ - ν₁ from rfl, inner_sub_right, real_inner_self_eq_norm_sq, hn₂,
      real_inner_comm ν₁ ν₂]; linarith
  obtain ⟨ε₁, hε₁, hmem₁⟩ := (hs₁ w).1 hin₁
  obtain ⟨ε₂, hε₂, hmem₂⟩ := (hs₂ w).2 hout₂
  let t : ℝ := min ε₁ ε₂ / 2
  exact hmem₂ t ⟨by positivity,
    (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt (half_lt_self hε₂)⟩
    (subset_closure (hmem₁ t ⟨by positivity,
      (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans_lt (half_lt_self hε₁)⟩))

/-- If `ν` is an intrinsic outward unit normal to `Ω` at `x`, then `intrinsicOutwardNormal Ω x`
equals `ν`. -/
theorem IsIntrinsicOutwardNormal.intrinsicOutwardNormal_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x ν : EuclideanSpace ℝ (Fin d)} (hν : IsIntrinsicOutwardNormal Ω x ν) :
    intrinsicOutwardNormal Ω x = ν := by
  have hex : ∃ μ, IsIntrinsicOutwardNormal Ω x μ := ⟨ν, hν⟩
  rw [intrinsicOutwardNormal_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique hν

/-- If `Ω` admits an intrinsic outward unit normal at `x`, then `intrinsicOutwardNormal Ω x` is
that unique intrinsic outward unit normal. -/
theorem isIntrinsicOutwardNormal_intrinsicOutwardNormal_of_exists
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (h : ∃ ν, IsIntrinsicOutwardNormal Ω x ν) :
    IsIntrinsicOutwardNormal Ω x (intrinsicOutwardNormal Ω x) := by
  obtain ⟨ν, hν⟩ := h; rwa [hν.intrinsicOutwardNormal_eq]

/-- If `x ∈ closure Ω` admits an intrinsic outward unit normal to `Ω`, then `closure Ω` has unique
derivatives at `x`. -/
theorem IsIntrinsicOutwardNormal.uniqueDiffWithinAt_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x ν : EuclideanSpace ℝ (Fin d)} (hν : IsIntrinsicOutwardNormal Ω x ν)
    (hx : x ∈ closure Ω) :
    UniqueDiffWithinAt ℝ (closure Ω) x := by
  obtain ⟨hunit, hspec⟩ := (isIntrinsicOutwardNormal_iff Ω x ν).mp hν
  have hself : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hunit, one_pow]
  have hcone : ∀ w : EuclideanSpace ℝ (Fin d), ⟪ν, w⟫_ℝ < 0 →
      w ∈ tangentConeAt ℝ (closure Ω) x := fun w hw ↦ by
    obtain ⟨ε, hε, hin⟩ := (hspec w).1 hw
    have hc₀ : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0),
        eventually_mem_nhdsWithin.mono fun _ ht ↦ ne_of_gt ht⟩
    exact mem_tangentConeAt_of_add_smul_mem hc₀
      (eventually_of_mem (Ioo_mem_nhdsGT hε) fun t ht ↦ subset_closure (hin t ht))
  have hspan_top : Submodule.span ℝ (tangentConeAt ℝ (closure Ω) x) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro z
    let a : ℝ := |⟪ν, z⟫_ℝ| + 1
    have hw₁ : ⟪ν, z - a • ν⟫_ℝ < 0 := by
      rw [inner_sub_right, real_inner_smul_right, hself, mul_one]; linarith [le_abs_self ⟪ν, z⟫_ℝ]
    have hw₂ : ⟪ν, -(a • ν)⟫_ℝ < 0 := by
      rw [inner_neg_right, real_inner_smul_right, hself, mul_one]; linarith [abs_nonneg ⟪ν, z⟫_ℝ]
    rw [show z = (z - a • ν) - -(a • ν) by simp]
    exact Submodule.sub_mem _ (Submodule.subset_span (hcone _ hw₁))
      (Submodule.subset_span (hcone _ hw₂))
  refine ⟨?_, by rwa [closure_closure]⟩
  rw [hspan_top]; exact dense_univ

/-- The frontier of an open Euclidean ball `ball c R` (`R > 0`) equals `sphere c R`. -/
theorem frontier_ball_eq_sphere (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    frontier (ball c R) = sphere c R :=
  frontier_ball c hR.ne'

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x w : E) : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 :=
  (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x).congr_deriv (one_smul ℝ w)

/-- On any bounded `C^{1,1}` domain `Ω`, the chart-based normal `c1OutwardNormal hd Ω x` is an
intrinsic outward unit normal at every `x ∈ frontier Ω`. -/
theorem IsC11Domain.isIntrinsicOutwardNormal_c1OutwardNormal {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    IsIntrinsicOutwardNormal Ω x₀ (c1OutwardNormal hd Ω x₀) := by
  have hC1 : IsC1Domain hd Ω := hΩ.isC1Domain
  obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
    (isC1Domain_iff hd Ω).mp hC1 |>.2.2.2 x₀ hx₀
  have hν_eq := c1OutwardNormal_eq_of_chart hC1.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart
    hx₀U hx₀
  have hν_unit : ‖c1OutwardNormal hd Ω x₀‖ = 1 := norm_c1OutwardNormal hC1 hx₀
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Φ z ⟨0, hd⟩
  let g : EuclideanSpace ℝ (Fin d) := ∇ φ x₀
  have hg_pos : 0 < ‖g‖ := by
    by_contra hle
    have hg0 : g = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg g))
    have : ‖c1OutwardNormal hd Ω x₀‖ = 0 := by simp [hν_eq, g, φ, hg0]
    linarith
  have hcl_nonneg : ∀ z ∈ U, z ∈ closure Ω → 0 ≤ φ z := fun z hzU hzcl ↦ by
    by_contra hlt; push Not at hlt
    let W : Set (EuclideanSpace ℝ (Fin d)) := U ∩ φ ⁻¹' Iio 0
    have hW : IsOpen W := ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨0, hd⟩).comp_continuousOn
      hΦcd.continuousOn).isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨y, hyW, hyΩ⟩ := _root_.mem_closure_iff.mp hzcl W hW ⟨hzU, hlt⟩
    linarith [(hchart y hyW.1).mp hyΩ, show φ y < 0 from hyW.2]
  have hφ0 : φ x₀ = 0 := le_antisymm
    (not_lt.mp fun hpos ↦ hx₀.2 (by rwa [hC1.isOpen.interior_eq, hchart x₀ hx₀U]))
    (hcl_nonneg x₀ hx₀U hx₀.1)
  have hφ_diff : DifferentiableAt ℝ φ x₀ := by
    let p0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
    exact show DifferentiableAt ℝ φ x₀ from p0.differentiableAt.comp x₀
      ((hΦcd.contDiffAt (hU.mem_nhds hx₀U)).differentiableAt one_ne_zero)
  rw [isIntrinsicOutwardNormal_iff]
  refine ⟨hν_unit, fun w ↦ ?_⟩
  have hd_line : HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • w)) ⟪g, w⟫_ℝ 0 := by
    have hf0 : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (0 : ℝ) • w) := by
      simpa using hφ_diff.hasFDerivAt
    exact (hf0.comp_hasDerivAt 0 (hasDerivAt_line x₀ w)).congr_deriv (by rw [← inner_gradient_left])
  have hinner_ν : ⟪c1OutwardNormal hd Ω x₀, w⟫_ℝ = -‖g‖⁻¹ * ⟪g, w⟫_ℝ := by
    rw [hν_eq]; change ⟪-(‖g‖⁻¹ • g), w⟫_ℝ = -‖g‖⁻¹ * ⟪g, w⟫_ℝ
    rw [inner_neg_left, real_inner_smul_left, neg_mul]
  have hevU : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + t • w ∈ U :=
    nhdsWithin_le_nhds (((continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      (x := (0 : ℝ))).preimage_mem_nhds (by simpa using hU.mem_nhds hx₀U))
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · have hgw_pos : 0 < ⟪g, w⟫_ℝ := by rw [hinner_ν] at hneg; nlinarith [inv_pos.mpr hg_pos]
    have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < φ (x₀ + t • w) := by
      filter_upwards [hd_line.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hgw_pos),
        self_mem_nhdsWithin] with t ht ht0
      simp only [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul] at ht
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr (mem_Ioi.mp ht0))).mp ht
    obtain ⟨ε, hε, hmem⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hevU.and hev_pos))
    refine ⟨ε, hε, fun t ht ↦ ?_⟩
    obtain ⟨htU, htφ⟩ := hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1
    exact (hchart _ htU).mpr htφ
  · have hgw_neg : ⟪g, w⟫_ℝ < 0 := by rw [hinner_ν] at hpos; nlinarith [inv_pos.mpr hg_pos]
    have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, φ (x₀ + t • w) < 0 := by
      filter_upwards [hd_line.tendsto_slope_zero_right.eventually (Iio_mem_nhds hgw_neg),
        self_mem_nhdsWithin] with t ht ht0
      rw [mem_Ioi] at ht0
      simp only [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul] at ht
      have hmul := mul_lt_mul_of_pos_left ht ht0
      rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
    obtain ⟨ε, hε, hmem⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hevU.and hev_neg))
    refine ⟨ε, hε, fun t ht hcl ↦ ?_⟩
    obtain ⟨htU, htφ⟩ := hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1
    linarith [hcl_nonneg _ htU hcl]

/-- On any bounded `C^{1,1}` domain `Ω`, `intrinsicOutwardNormal Ω` agrees everywhere with
`c1OutwardNormal hd Ω`. -/
theorem IsC11Domain.intrinsicOutwardNormal_eq_c1OutwardNormal {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    intrinsicOutwardNormal Ω x = c1OutwardNormal hd Ω x := by
  by_cases hx : x ∈ frontier Ω
  · exact (IsC11Domain.isIntrinsicOutwardNormal_c1OutwardNormal hΩ hx).intrinsicOutwardNormal_eq
  · rw [intrinsicOutwardNormal_of_notMem_frontier Ω hx, c1OutwardNormal_of_notMem_frontier hd Ω hx]

/-- On any bounded `C^{1,1}` domain `Ω`, every boundary point `x ∈ frontier Ω` satisfies
`IsIntrinsicOutwardNormal Ω x (intrinsicOutwardNormal Ω x)`. -/
theorem IsC11Domain.isIntrinsicOutwardNormal {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) :
    IsIntrinsicOutwardNormal Ω x (intrinsicOutwardNormal Ω x) := by
  rw [IsC11Domain.intrinsicOutwardNormal_eq_c1OutwardNormal hΩ x]
  exact IsC11Domain.isIntrinsicOutwardNormal_c1OutwardNormal hΩ hx

/-- On any bounded `C^{1,1}` domain `Ω`, `‖intrinsicOutwardNormal Ω x‖ = 1` on `frontier Ω`. -/
theorem IsC11Domain.norm_intrinsicOutwardNormal {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) :
    ‖intrinsicOutwardNormal Ω x‖ = 1 :=
  (IsC11Domain.isIntrinsicOutwardNormal hΩ hx).norm_eq_one

/-- For any bounded `C^{1,1}` domain `Ω`, `closure Ω` has unique derivatives at every point. -/
theorem IsC11Domain.uniqueDiffOn_closure {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω) :
    UniqueDiffOn ℝ (closure Ω) := fun x hx ↦ by
  by_cases hxΩ : x ∈ Ω
  · exact uniqueDiffWithinAt_of_mem_nhds
      (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hxΩ) subset_closure)
  · exact (IsC11Domain.isIntrinsicOutwardNormal hΩ ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩)
      |>.uniqueDiffWithinAt_closure hx

/-- On any open Euclidean ball `ball c R` (`R > 0`, `d ≥ 1`) and any `x ∈ frontier (ball c R)`,
`intrinsicOutwardNormal (ball c R) x = R⁻¹ • (x - c)`. -/
theorem intrinsicOutwardNormal_ball (hd : 0 < d) (c : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (ball c R)) :
    intrinsicOutwardNormal (ball c R) x = R⁻¹ • (x - c) := by
  rw [IsC11Domain.intrinsicOutwardNormal_eq_c1OutwardNormal (isC11Domain_ball hd c hR),
    c1OutwardNormal_ball hd c hR hx]

/-- On any open Euclidean ball `ball c R` (`R > 0`, `d ≥ 1`) and any `x ∈ frontier (ball c R)`,
the radial unit vector `R⁻¹ • (x - c)` is the unique intrinsic outward unit normal. -/
theorem isIntrinsicOutwardNormal_ball (hd : 0 < d) {c : EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (ball c R)) :
    IsIntrinsicOutwardNormal (ball c R) x (R⁻¹ • (x - c)) := by
  rw [← intrinsicOutwardNormal_ball hd c hR hx]
  exact IsC11Domain.isIntrinsicOutwardNormal (isC11Domain_ball hd c hR) hx

/-- Vanishing Cauchy data rigidity: if `x₀ ∈ frontier Ω` admits an intrinsic outward unit normal
`ν`, `v : ℝ^d → F` has Fréchet derivative `L` within `closure Ω` at `x₀`, `v` vanishes on
`frontier Ω`, and `L ν = 0`, then `L = 0`. -/
theorem eq_zero_of_hasFDerivWithinAt_of_vanishing_cauchy
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ ν : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d) → F} {L : EuclideanSpace ℝ (Fin d) →L[ℝ] F}
    (hx₀ : x₀ ∈ frontier Ω) (hν : IsIntrinsicOutwardNormal Ω x₀ ν)
    (hv : HasFDerivWithinAt v L (closure Ω) x₀)
    (hbd : ∀ y ∈ frontier Ω, v y = 0) (hLν : L ν = 0) :
    L = 0 := by
  obtain ⟨hunit, hspec⟩ := (isIntrinsicOutwardNormal_iff Ω x₀ ν).mp hν
  have hself : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hunit, one_pow]
  have hv0 : v x₀ = 0 := hbd x₀ hx₀
  have horth : ∀ u : EuclideanSpace ℝ (Fin d), ⟪ν, u⟫_ℝ = 0 → L u = 0 := fun u hu ↦ by
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_lt_add fun η hη ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨ε₁, hε₁, hin⟩ := (hspec (u - ν)).1 (by rw [inner_sub_right, hu, hself]; norm_num)
    obtain ⟨ε₂, hε₂, hout⟩ := (hspec (u + ν)).2 (by rw [inner_add_right, hu, hself]; norm_num)
    let ε' : ℝ := η / (‖u‖ + 2)
    have hε'_pos : 0 < ε' := div_pos hη (by positivity)
    have hlo := hv.isLittleO.def hε'_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlo
    obtain ⟨r, hr_pos, hr⟩ := hlo
    let t : ℝ := min (min ε₁ ε₂) (r / (‖u‖ + 2)) / 2
    have ht_pos : 0 < t := by positivity
    have ht_ε₁ : t < ε₁ :=
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two).trans_lt
        (half_lt_self hε₁)
    have ht_ε₂ : t < ε₂ :=
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two).trans_lt
        (half_lt_self hε₂)
    have ht_r : t * (‖u‖ + 1) < r := by
      have h1 : t < r / (‖u‖ + 2) :=
        (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt
          (half_lt_self (div_pos hr_pos (by positivity)))
      have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < ‖u‖ + 2)
      rw [div_mul_cancel₀ _ (by positivity)] at h2; nlinarith [ht_pos]
    let a_t : EuclideanSpace ℝ (Fin d) := x₀ + t • (u - ν)
    let b_t : EuclideanSpace ℝ (Fin d) := x₀ + t • (u + ν)
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ (1 - τ) • a_t + τ • b_t
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let S : Set ℝ := Icc 0 1 ∩ γ ⁻¹' closure Ω
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_closure.preimage hγ_cont)
    have h0S : (0 : ℝ) ∈ S :=
      ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using subset_closure (hin t ⟨ht_pos, ht_ε₁⟩)⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ hτ ↦ hτ.1.2⟩
    let τ_t : ℝ := sSup S
    have hτ_mem : τ_t ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have hτ_lt1 : τ_t < 1 := lt_of_le_of_ne hτ_mem.1.2 fun h1 ↦
      hout t ⟨ht_pos, ht_ε₂⟩ (by simpa [γ, b_t, h1] using hτ_mem.2)
    have hy_front : γ τ_t ∈ frontier Ω := by
      refine ⟨hτ_mem.2, fun hint ↦ ?_⟩
      obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhds_iff.mp
        (hγ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint))
      let τ' : ℝ := min ((τ_t + 1) / 2) (τ_t + δ / 2)
      have hτ'_gt : τ_t < τ' := lt_min (by linarith) (by linarith)
      have hτ'_ball : τ' ∈ ball τ_t δ := by
        rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hτ'_gt)]
        linarith [min_le_right ((τ_t + 1) / 2) (τ_t + δ / 2)]
      have hτ'_S : τ' ∈ S := ⟨⟨hτ_mem.1.1.trans hτ'_gt.le, (min_le_left _ _).trans (by linarith)⟩,
        subset_closure (interior_subset (hδ_mem hτ'_ball))⟩
      linarith [le_csSup hS_bdd hτ'_S]
    let s_t : ℝ := 2 * τ_t - 1
    have hs_abs : |s_t| ≤ 1 := abs_le.mpr ⟨by linarith [hτ_mem.1.1], by linarith [hτ_mem.1.2]⟩
    have hγ_diff : γ τ_t - x₀ = t • u + (t * s_t) • ν := by simp only [γ, a_t, b_t, s_t]; module
    have hnorm_le : ‖γ τ_t - x₀‖ ≤ t * (‖u‖ + 1) := by
      rw [hγ_diff]
      calc ‖t • u + (t * s_t) • ν‖ ≤ ‖t • u‖ + ‖(t * s_t) • ν‖ := norm_add_le _ _
        _ = t * ‖u‖ + t * |s_t| := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs,
              abs_mul, abs_of_pos ht_pos, hunit, mul_one]
        _ ≤ t * (‖u‖ + 1) := by nlinarith
    have hbd_est := hr (by rw [dist_eq_norm]; exact hnorm_le.trans_lt ht_r) hy_front.1
    have hL_diff : L (γ τ_t - x₀) = t • L u := by
      rw [hγ_diff, map_add, map_smul, map_smul, hLν, smul_zero, add_zero]
    rw [hbd (γ τ_t) hy_front, hv0, sub_zero, zero_sub, norm_neg, hL_diff, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hbd_est
    have hprod_le := hbd_est.trans (mul_le_mul_of_nonneg_left hnorm_le hε'_pos.le)
    have hLu_le : ‖L u‖ ≤ ε' * (‖u‖ + 1) := le_of_mul_le_mul_left (by linarith) ht_pos
    exact hLu_le.trans_lt (by
      dsimp only [ε']; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
  ext z
  have hz : z = (z - ⟪ν, z⟫_ℝ • ν) + ⟪ν, z⟫_ℝ • ν := by abel
  have hz_orth : ⟪ν, z - ⟪ν, z⟫_ℝ • ν⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hself, mul_one, sub_self]
  rw [hz, map_add, horth _ hz_orth, map_smul, hLν, smul_zero, add_zero, zero_apply]

/-- Corollary of `eq_zero_of_hasFDerivWithinAt_of_vanishing_cauchy` for `fderivWithin`. -/
theorem fderivWithin_eq_zero_of_vanishing_cauchy
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ ν : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d) → F}
    (hx₀ : x₀ ∈ frontier Ω) (hν : IsIntrinsicOutwardNormal Ω x₀ ν)
    (hv : DifferentiableWithinAt ℝ v (closure Ω) x₀)
    (hbd : ∀ y ∈ frontier Ω, v y = 0)
    (hν_deriv : fderivWithin ℝ v (closure Ω) x₀ ν = 0) :
    fderivWithin ℝ v (closure Ω) x₀ = 0 :=
  eq_zero_of_hasFDerivWithinAt_of_vanishing_cauchy hx₀ hν hv.hasFDerivWithinAt hbd hν_deriv

end NormalAndCauchy

/-! ### Section 3: Exponential conjugation, Rellich--Morawetz identity, and zero-extension flux -/

section RellichMorawetz

variable {d : ℕ}

/-- Coordinate divergence `∑ i, ∂_i F_i(x)` of a vector field `F : ℝ^d → ℝ^d`. -/
def divergence (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

theorem divergence_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    divergence F =
      fun x ↦ ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
  ext x; rw [divergence]

@[grind =]
theorem divergence_apply (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divergence F x = ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
  rw [divergence]

/-- Conjugate potential `Q(x) = ‖∇ψ(x)‖^2 - γ(x)` in the elliptic Rellich--Morawetz splitting. -/
def rellichMorawetzPotQ (ψ γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖gradient ψ x‖ ^ 2 - γ x

theorem rellichMorawetzPotQ_def (ψ γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    rellichMorawetzPotQ ψ γ = fun x ↦ ‖gradient ψ x‖ ^ 2 - γ x := by
  ext x; rw [rellichMorawetzPotQ]

@[grind =]
theorem rellichMorawetzPotQ_apply (ψ γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rellichMorawetzPotQ ψ γ x = ‖gradient ψ x‖ ^ 2 - γ x := by rw [rellichMorawetzPotQ]

/-- Auxiliary shift potential `A(x) = Δψ(x) - γ(x)` in the elliptic Rellich--Morawetz splitting. -/
def rellichMorawetzPotA (ψ γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ ψ x - γ x

theorem rellichMorawetzPotA_def (ψ γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    rellichMorawetzPotA ψ γ = fun x ↦ Δ ψ x - γ x := by ext x; rw [rellichMorawetzPotA]

@[grind =]
theorem rellichMorawetzPotA_apply (ψ γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rellichMorawetzPotA ψ γ x = Δ ψ x - γ x := by rw [rellichMorawetzPotA]

/-- Formally symmetric part `M₁ w(x) = Δw(x) + Q(x) w(x)` of the conjugated Laplacian. -/
def rellichMorawetzSymOp (ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ w x + rellichMorawetzPotQ ψ γ x * w x

theorem rellichMorawetzSymOp_def (ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ) :
    rellichMorawetzSymOp ψ γ w = fun x ↦ Δ w x + rellichMorawetzPotQ ψ γ x * w x := by
  ext x; rw [rellichMorawetzSymOp]

@[grind =]
theorem rellichMorawetzSymOp_apply (ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rellichMorawetzSymOp ψ γ w x = Δ w x + rellichMorawetzPotQ ψ γ x * w x := by
  rw [rellichMorawetzSymOp]

/-- Formally skew-symmetric part `M₂ w(x) = -2 ⟪∇ψ(x), ∇w(x)⟫ - A(x) w(x)`. -/
def rellichMorawetzSkewOp (ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -2 * ⟪gradient ψ x, gradient w x⟫_ℝ - rellichMorawetzPotA ψ γ x * w x

theorem rellichMorawetzSkewOp_def (ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ) :
    rellichMorawetzSkewOp ψ γ w =
      fun x ↦ -2 * ⟪gradient ψ x, gradient w x⟫_ℝ - rellichMorawetzPotA ψ γ x * w x := by
  ext x; rw [rellichMorawetzSkewOp]

@[grind =]
theorem rellichMorawetzSkewOp_apply (ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rellichMorawetzSkewOp ψ γ w x =
      -2 * ⟪gradient ψ x, gradient w x⟫_ℝ - rellichMorawetzPotA ψ γ x * w x := by
  rw [rellichMorawetzSkewOp]

/-- Elliptic Rellich--Morawetz flux vector field
`F_{ψ,γ}(w) = -4 ⟪∇ψ, ∇w⟫ ∇w + 2 ‖∇w‖^2 ∇ψ - 2 A w ∇w + w^2 ∇A - 2 Q w^2 ∇ψ`. -/
def rellichMorawetzFlux (ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (-4 * ⟪gradient ψ x, gradient w x⟫_ℝ) • gradient w x +
    (2 * ‖gradient w x‖ ^ 2) • gradient ψ x -
    (2 * rellichMorawetzPotA ψ γ x * w x) • gradient w x +
    (w x ^ 2) • gradient (rellichMorawetzPotA ψ γ) x -
    (2 * rellichMorawetzPotQ ψ γ x * w x ^ 2) • gradient ψ x

theorem rellichMorawetzFlux_def (ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ) :
    rellichMorawetzFlux ψ γ w = fun x ↦
      (-4 * ⟪gradient ψ x, gradient w x⟫_ℝ) • gradient w x +
        (2 * ‖gradient w x‖ ^ 2) • gradient ψ x -
        (2 * rellichMorawetzPotA ψ γ x * w x) • gradient w x +
        (w x ^ 2) • gradient (rellichMorawetzPotA ψ γ) x -
        (2 * rellichMorawetzPotQ ψ γ x * w x ^ 2) • gradient ψ x := by
  ext x; rw [rellichMorawetzFlux]

@[grind =]
theorem rellichMorawetzFlux_apply (ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rellichMorawetzFlux ψ γ w x =
      (-4 * ⟪gradient ψ x, gradient w x⟫_ℝ) • gradient w x +
        (2 * ‖gradient w x‖ ^ 2) • gradient ψ x -
        (2 * rellichMorawetzPotA ψ γ x * w x) • gradient w x +
        (w x ^ 2) • gradient (rellichMorawetzPotA ψ γ) x -
        (2 * rellichMorawetzPotQ ψ γ x * w x ^ 2) • gradient ψ x := by
  rw [rellichMorawetzFlux]

private lemma gradient_coord_eq_fderiv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∇ f x).ofLp i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [show (∇ f x).ofLp i = ⟪∇ f x, EuclideanSpace.single i 1⟫_ℝ by
    rw [PiLp.inner_apply]; simp [PiLp.single_apply], inner_gradient_left]

private lemma divergence_add_at {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y + G y) x = divergence F x + divergence G x := by
  simp only [divergence_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hFi : DifferentiableAt ℝ (fun y ↦ (F y).ofLp i) x := pi.differentiableAt.comp x hF
  have hGi : DifferentiableAt ℝ (fun y ↦ (G y).ofLp i) x := pi.differentiableAt.comp x hG
  simp only [PiLp.add_apply]; rw [fderiv_fun_add hFi hGi]; simp

private lemma divergence_sub_at {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y - G y) x = divergence F x - divergence G x := by
  simp only [divergence_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hFi : DifferentiableAt ℝ (fun y ↦ (F y).ofLp i) x := pi.differentiableAt.comp x hF
  have hGi : DifferentiableAt ℝ (fun y ↦ (G y).ofLp i) x := pi.differentiableAt.comp x hG
  simp only [PiLp.sub_apply]; rw [fderiv_fun_sub hFi hGi]; simp

private lemma divergence_smul_gradient_at {a f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (ha : DifferentiableAt ℝ a x) (hf : ContDiffAt ℝ 2 f x) :
    divergence (fun y ↦ a y • gradient f y) x =
      ⟪gradient a x, gradient f x⟫_ℝ + a x * Δ f x := by
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hlap : Δ f x =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf']
    exact Finset.sum_congr rfl fun i _ ↦ by simp [b, EuclideanSpace.basisFun_apply]
  have hinner : ⟪gradient a x, gradient f x⟫_ℝ =
      ∑ i : Fin d, fderiv ℝ a x (EuclideanSpace.single i 1) *
        fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, gradient_coord_eq_fderiv, gradient_coord_eq_fderiv,
      mul_comm]
  rw [divergence_apply, hlap, hinner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (fun y ↦ (a y • gradient f y) i) =
      fun y ↦ a y * fderiv ℝ f y (EuclideanSpace.single i 1) := by
    ext y; simp [PiLp.smul_apply, gradient_coord_eq_fderiv]
  have hfi := hf'.clm_apply (differentiableAt_const (EuclideanSpace.single i (1 : ℝ)))
  rw [hcoord, (ha.hasFDerivAt.fun_mul hfi.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma divergence_rellich_main_at {ψ w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hψ : ContDiffAt ℝ 2 ψ x) (hw : ContDiffAt ℝ 2 w x) :
    divergence (fun y ↦ (-4 * ⟪gradient ψ y, gradient w y⟫_ℝ) • gradient w y +
        (2 * ‖gradient w y‖ ^ 2) • gradient ψ y) x =
      -4 * fderiv ℝ (fderiv ℝ ψ) x (gradient w x) (gradient w x) -
        4 * ⟪gradient ψ x, gradient w x⟫_ℝ * Δ w x +
        2 * ‖gradient w x‖ ^ 2 * Δ ψ x := by
  have hgψ := hψ.gradient_right (m := 1) le_rfl
  have hgw := hw.gradient_right (m := 1) le_rfl
  have ha₁ : DifferentiableAt ℝ (fun y ↦ -4 * ⟪gradient ψ y, gradient w y⟫_ℝ) x :=
    ((contDiffAt_const (c := (-4 : ℝ))).mul (hgψ.inner ℝ hgw)).differentiableAt one_ne_zero
  have ha₂ : DifferentiableAt ℝ (fun y ↦ 2 * ‖gradient w y‖ ^ 2) x :=
    ((contDiffAt_const (c := (2 : ℝ))).mul (hgw.norm_sq ℝ)).differentiableAt one_ne_zero
  rw [divergence_add_at (ha₁.fun_smul (hgw.differentiableAt one_ne_zero))
      (ha₂.fun_smul (hgψ.differentiableAt one_ne_zero)),
    divergence_smul_gradient_at ha₁ hw, divergence_smul_gradient_at ha₂ hψ]
  have hψ' := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hw' := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hHψ : ∀ i j : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) :=
    fun i j ↦ by rw [fderiv_clm_apply hψ' (differentiableAt_const _)]; simp
  have hHw : ∀ i j : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) :=
    fun i j ↦ by rw [fderiv_clm_apply hw' (differentiableAt_const _)]; simp
  have hg1 : ∀ j : Fin d, (∇ (fun y ↦ -4 * ⟪gradient ψ y, gradient w y⟫_ℝ) x).ofLp j =
      -4 * ∑ i : Fin d,
        (fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) *
            (∇ w x).ofLp i +
          (∇ ψ x).ofLp i *
            fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) := by
    intro j; rw [gradient_coord_eq_fderiv]
    have hrew : (fun y ↦ -4 * ⟪gradient ψ y, gradient w y⟫_ℝ) =
        fun y ↦ -4 * ∑ i : Fin d, fderiv ℝ ψ y (EuclideanSpace.single i 1) *
          fderiv ℝ w y (EuclideanSpace.single i 1) := by
      ext y; rw [PiLp.inner_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, gradient_coord_eq_fderiv, gradient_coord_eq_fderiv,
        mul_comm]
    have hsum : HasFDerivAt
        (fun y ↦ ∑ i : Fin d, fderiv ℝ ψ y (EuclideanSpace.single i 1) *
          fderiv ℝ w y (EuclideanSpace.single i 1))
        (∑ i : Fin d, (fderiv ℝ ψ x (EuclideanSpace.single i 1) •
            fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single i 1)) x +
          fderiv ℝ w x (EuclideanSpace.single i 1) •
            fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦
        (hψ'.clm_apply (differentiableAt_const _)).hasFDerivAt.fun_mul
          (hw'.clm_apply (differentiableAt_const _)).hasFDerivAt
    rw [hrew, (hsum.const_mul (-4)).fderiv, smul_apply, smul_eq_mul, sum_apply]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hHw i j, hHψ i j,
      ← gradient_coord_eq_fderiv, ← gradient_coord_eq_fderiv]; ring
  have hg2 : ∀ j : Fin d, (∇ (fun y ↦ 2 * ‖gradient w y‖ ^ 2) x).ofLp j =
      4 * ∑ i : Fin d, (∇ w x).ofLp i *
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    intro j; rw [gradient_coord_eq_fderiv]
    have hrew : (fun y ↦ 2 * ‖gradient w y‖ ^ 2) =
        fun y ↦ 2 * ∑ i : Fin d, (fderiv ℝ w y (EuclideanSpace.single i 1)) ^ 2 := by
      ext y; rw [EuclideanSpace.norm_sq_eq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, gradient_coord_eq_fderiv]
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin d, (fderiv ℝ w y (EuclideanSpace.single i 1)) ^ 2)
        (∑ i : Fin d, (2 * fderiv ℝ w x (EuclideanSpace.single i 1)) •
          fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single i 1)) x) x :=
      HasFDerivAt.fun_sum fun i _ ↦ by
        simpa [pow_one] using ((hw'.clm_apply (differentiableAt_const _)).hasFDerivAt.pow 2)
    rw [hrew, (hsum.const_mul 2).fderiv, smul_apply, smul_eq_mul, sum_apply, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, hHw i j, ← gradient_coord_eq_fderiv]; ring
  have hquad : fderiv ℝ (fderiv ℝ ψ) x (gradient w x) (gradient w x) =
      ∑ j : Fin d, ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) *
          (∇ w x).ofLp i * (∇ w x).ofLp j := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let vg := gradient w x
    have hrepr : vg = ∑ k : Fin d, (∇ w x).ofLp k • EuclideanSpace.single k 1 := by
      conv_lhs => rw [← b.sum_repr vg]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [vg, b, EuclideanSpace.basisFun_apply]
    change fderiv ℝ (fderiv ℝ ψ) x vg vg = _
    nth_rw 1 [hrepr]; rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrepr, map_smul, smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; ring
  have hcancel :
      ⟪gradient (fun y ↦ -4 * ⟪gradient ψ y, gradient w y⟫_ℝ) x, gradient w x⟫_ℝ +
        ⟪gradient (fun y ↦ 2 * ‖gradient w y‖ ^ 2) x, gradient ψ x⟫_ℝ =
        -4 * fderiv ℝ (fderiv ℝ ψ) x (gradient w x) (gradient w x) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, hquad, Finset.mul_sum]
    simp_rw [RCLike.inner_apply, conj_trivial, hg1, hg2]
    have hw_symm : ∀ i j : Fin d,
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
          fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
      fun i j ↦ hw.isSymmSndFDerivAt (by simp) _ _
    have hS1 : (∑ j : Fin d, (∇ w x).ofLp j *
          (-4 * ∑ i : Fin d, (fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single i 1) * (∇ w x).ofLp i +
            (∇ ψ x).ofLp i * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single i 1)))) =
        (∑ j : Fin d, (-4 : ℝ) * ∑ i : Fin d,
          (fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single i 1) * (∇ w x).ofLp i * (∇ w x).ofLp j)) -
        (∑ j : Fin d, ∑ i : Fin d,
          4 * ((∇ ψ x).ofLp i * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * (∇ w x).ofLp j)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_symm i j]; ring
    have hS2 : (∑ j : Fin d, (∇ ψ x).ofLp j *
          (4 * ∑ i : Fin d, (∇ w x).ofLp i * fderiv ℝ (fderiv ℝ w) x
            (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))) =
        ∑ j : Fin d, ∑ i : Fin d,
          4 * ((∇ ψ x).ofLp i * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * (∇ w x).ofLp j) := by
      rw [show (∑ j : Fin d, (∇ ψ x).ofLp j *
            (4 * ∑ i : Fin d, (∇ w x).ofLp i * fderiv ℝ (fderiv ℝ w) x
              (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))) =
          ∑ j : Fin d, ∑ i : Fin d, 4 * ((∇ ψ x).ofLp j * fderiv ℝ (fderiv ℝ w) x
            (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) * (∇ w x).ofLp i) from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
        Finset.sum_comm]
    rw [hS1, hS2]; ring
  linarith [hcancel]

private lemma gradient_mul_at {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y * g y) x = g x • gradient f x + f x • gradient g x := by
  rw [gradient, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv, map_add, map_smul, map_smul,
    add_comm]; rfl

private lemma gradient_sq_at {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ f y ^ 2) x = (2 * f x) • gradient f x := by
  have h : HasFDerivAt (fun y ↦ f y ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
    simpa [pow_one] using hf.hasFDerivAt.pow 2
  rw [gradient, h.fderiv, map_smul]; rfl

/-- Exponential conjugation of the Laplacian: on an open set `Ω ⊆ ℝ^d`, for `ψ ∈ C^4(ℝ^d)`,
any `γ : ℝ^d → ℝ`, and `v ∈ C^2(Ω)`, setting `w = e^ψ v` yields
`e^{ψ(x)} Δv(x) = M₁ w(x) + M₂ w(x)` at every `x ∈ Ω`. -/
theorem exp_mul_laplacian_eq_rellichMorawetz_add {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {ψ γ v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hv : ContDiffOn ℝ 2 v Ω) :
    ∀ x ∈ Ω, Real.exp (ψ x) * Δ v x =
      rellichMorawetzSymOp ψ γ (fun y ↦ Real.exp (ψ y) * v y) x +
        rellichMorawetzSkewOp ψ γ (fun y ↦ Real.exp (ψ y) * v y) x := by
  intro x hx
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (ψ y) * v y
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hw_at : ContDiffAt ℝ 2 w x := hψ2.exp.contDiffAt.mul (hv.contDiffAt (hΩ.mem_nhds hx))
  have hexp_neg : ContDiffAt ℝ 2 (fun y ↦ Real.exp (-ψ y)) x := hψ2.neg.exp.contDiffAt
  have hv_eq : v = fun y ↦ Real.exp (-ψ y) * w y := by
    ext y; dsimp only [w]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hgrad_exp : gradient (fun y ↦ Real.exp (-ψ y)) x = (-Real.exp (-ψ x)) • gradient ψ x := by
    have hdψ : DifferentiableAt ℝ ψ x := hψ2.differentiable (by norm_num) x
    have hf : HasFDerivAt (fun y ↦ Real.exp (-ψ y)) ((-Real.exp (-ψ x)) • fderiv ℝ ψ x) x :=
      hdψ.hasFDerivAt.fun_neg.exp.congr_fderiv (by ext u; simp)
    rw [gradient, hf.fderiv, map_smul]; rfl
  have hlap_exp : Δ (fun y ↦ Real.exp (-ψ y)) x =
      Real.exp (-ψ x) * (‖gradient ψ x‖ ^ 2 - Δ ψ x) := by
    let F : ℝ → ℝ := fun r ↦ Real.exp (-r)
    have hF : ContDiff ℝ ∞ F := contDiff_id.neg.exp
    have hF1 : ∀ r, deriv F r = -Real.exp (-r) := fun r ↦
      ((hasDerivAt_id r).fun_neg.exp.congr_deriv (by simp)).deriv
    have hF2 : ∀ r, deriv (deriv F) r = Real.exp (-r) := fun r ↦ by
      rw [show deriv F = fun u ↦ -Real.exp (-u) from funext hF1]
      exact (((hasDerivAt_id r).fun_neg.exp.fun_neg).congr_deriv (by simp)).deriv
    rw [show (fun y ↦ Real.exp (-ψ y)) = F ∘ ψ from rfl,
      (hF.contDiffAt.of_le (by simp)).laplacian_comp hψ2.contDiffAt, hF1, hF2]; ring
  have hlap_v : Δ v x = Real.exp (-ψ x) *
      (Δ w x - 2 * ⟪gradient ψ x, gradient w x⟫_ℝ + (‖gradient ψ x‖ ^ 2 - Δ ψ x) * w x) := by
    conv_lhs => rw [hv_eq]
    rw [hexp_neg.laplacian_fun_mul hw_at, hgrad_exp, hlap_exp, real_inner_smul_left]; ring
  have hexp_cancel : Real.exp (ψ x) * Real.exp (-ψ x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hlap_v, rellichMorawetzSymOp_apply, rellichMorawetzSkewOp_apply,
    rellichMorawetzPotQ_apply, rellichMorawetzPotA_apply]
  linear_combination
    (Δ w x - 2 * ⟪gradient ψ x, gradient w x⟫_ℝ + (‖gradient ψ x‖ ^ 2 - Δ ψ x) * w x) * hexp_cancel

/-- Exact pointwise elliptic Rellich--Morawetz divergence identity on an open set `Ω ⊆ ℝ^d` for
`ψ ∈ C^4(ℝ^d)`, `γ ∈ C^2(ℝ^d)`, and `w ∈ C^2(Ω)`. -/
theorem rellich_morawetz_pointwise_identity {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hγ : ContDiff ℝ 2 γ) (hw : ContDiffOn ℝ 2 w Ω) :
    ∀ x ∈ Ω,
      2 * rellichMorawetzSymOp ψ γ w x * rellichMorawetzSkewOp ψ γ w x -
          divergence (rellichMorawetzFlux ψ γ w) x =
        4 * fderiv ℝ (fderiv ℝ ψ) x (gradient w x) (gradient w x) -
          2 * γ x * ‖gradient w x‖ ^ 2 +
          (2 * ⟪gradient (rellichMorawetzPotQ ψ γ) x, gradient ψ x⟫_ℝ +
            2 * rellichMorawetzPotQ ψ γ x * γ x -
            Δ (rellichMorawetzPotA ψ γ) x) * w x ^ 2 := by
  intro x hx
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hw_at : ContDiffAt ℝ 2 w x := hw.contDiffAt (hΩ.mem_nhds hx)
  have hw_d : DifferentiableAt ℝ w x := hw_at.differentiableAt (by norm_num)
  have hgw_d := (hw_at.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgψ_cd : ContDiff ℝ 3 (gradient ψ) := hψ.gradient_right (by norm_num)
  have hgψ_d := (hgψ_cd.of_le (by norm_num)).differentiable one_ne_zero x
  have hA_cd : ContDiff ℝ 2 (rellichMorawetzPotA ψ γ) := by
    rw [rellichMorawetzPotA_def]; exact (hψ.laplacian (by norm_num)).sub hγ
  have hA_d := hA_cd.differentiable (by norm_num) x
  have hgA_d := (hA_cd.gradient_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hQ_cd : ContDiff ℝ 2 (rellichMorawetzPotQ ψ γ) := by
    rw [rellichMorawetzPotQ_def]; exact ((hgψ_cd.of_le (by norm_num)).norm_sq ℝ).sub hγ
  have hQ_d := hQ_cd.differentiable (by norm_num) x
  let F₁₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (-4 * ⟪gradient ψ y, gradient w y⟫_ℝ) • gradient w y +
      (2 * ‖gradient w y‖ ^ 2) • gradient ψ y
  let F₃ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ ((2 * rellichMorawetzPotA ψ γ y) * w y) • gradient w y
  let F₄ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (w y ^ 2) • gradient (rellichMorawetzPotA ψ γ) y
  let F₅ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ ((2 * rellichMorawetzPotQ ψ γ y) * (w y ^ 2)) • gradient ψ y
  have hF₁₂_d : DifferentiableAt ℝ F₁₂ x :=
    (((differentiableAt_const (-4)).fun_mul (hgψ_d.inner ℝ hgw_d)).fun_smul hgw_d).fun_add
      (((differentiableAt_const 2).fun_mul (hgw_d.norm_sq ℝ)).fun_smul hgψ_d)
  have ha₃_d := ((differentiableAt_const 2).fun_mul hA_d).fun_mul hw_d
  have ha₄_d : DifferentiableAt ℝ (fun y ↦ w y ^ 2) x := hw_d.pow 2
  have ha₅_d := ((differentiableAt_const 2).fun_mul hQ_d).fun_mul ha₄_d
  have hdiv₃ : divergence F₃ x =
      2 * w x * ⟪gradient (rellichMorawetzPotA ψ γ) x, gradient w x⟫_ℝ +
        2 * rellichMorawetzPotA ψ γ x * ‖gradient w x‖ ^ 2 +
        2 * rellichMorawetzPotA ψ γ x * w x * Δ w x := by
    dsimp only [F₃]
    rw [divergence_smul_gradient_at ha₃_d hw_at,
      gradient_mul_at ((differentiableAt_const 2).fun_mul hA_d) hw_d]
    have hg2A : gradient (fun y ↦ 2 * rellichMorawetzPotA ψ γ y) x =
        (2 : ℝ) • gradient (rellichMorawetzPotA ψ γ) x := by
      rw [gradient, fderiv_const_mul hA_d 2, map_smul]; rfl
    rw [hg2A, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; ring
  have hdiv₄ : divergence F₄ x =
      2 * w x * ⟪gradient (rellichMorawetzPotA ψ γ) x, gradient w x⟫_ℝ +
        w x ^ 2 * Δ (rellichMorawetzPotA ψ γ) x := by
    dsimp only [F₄]
    rw [divergence_smul_gradient_at ha₄_d hA_cd.contDiffAt, gradient_sq_at hw_d,
      real_inner_smul_left, real_inner_comm (gradient w x)]
  have hdiv₅ : divergence F₅ x =
      2 * w x ^ 2 * ⟪gradient (rellichMorawetzPotQ ψ γ) x, gradient ψ x⟫_ℝ +
        4 * rellichMorawetzPotQ ψ γ x * w x * ⟪gradient ψ x, gradient w x⟫_ℝ +
        2 * rellichMorawetzPotQ ψ γ x * w x ^ 2 * Δ ψ x := by
    dsimp only [F₅]
    rw [divergence_smul_gradient_at ha₅_d hψ2.contDiffAt,
      gradient_mul_at ((differentiableAt_const 2).fun_mul hQ_d) ha₄_d, gradient_sq_at hw_d]
    have hg2Q : gradient (fun y ↦ 2 * rellichMorawetzPotQ ψ γ y) x =
        (2 : ℝ) • gradient (rellichMorawetzPotQ ψ γ) x := by
      rw [gradient, fderiv_const_mul hQ_d 2, map_smul]; rfl
    rw [hg2Q, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm (gradient w x) (gradient ψ x)]
    ring
  have hflux_eq : rellichMorawetzFlux ψ γ w = fun y ↦ F₁₂ y - F₃ y + F₄ y - F₅ y := by
    ext y; simp [rellichMorawetzFlux_apply, F₁₂, F₃, F₄, F₅, mul_assoc]
  rw [hflux_eq, divergence_sub_at (F := fun y ↦ F₁₂ y - F₃ y + F₄ y) (G := F₅)
      ((hF₁₂_d.fun_sub (ha₃_d.fun_smul hgw_d)).fun_add (ha₄_d.fun_smul hgA_d))
      (ha₅_d.fun_smul hgψ_d),
    divergence_add_at (F := fun y ↦ F₁₂ y - F₃ y) (G := F₄)
      (hF₁₂_d.fun_sub (ha₃_d.fun_smul hgw_d)) (ha₄_d.fun_smul hgA_d),
    divergence_sub_at hF₁₂_d (ha₃_d.fun_smul hgw_d),
    divergence_rellich_main_at hψ2.contDiffAt hw_at,
    hdiv₃, hdiv₄, hdiv₅, rellichMorawetzSymOp_apply, rellichMorawetzSkewOp_apply]
  have hA_sub : rellichMorawetzPotA ψ γ x - Δ ψ x = -γ x := by rw [rellichMorawetzPotA_apply]; ring
  linear_combination (2 * ‖gradient w x‖ ^ 2 - 2 * rellichMorawetzPotQ ψ γ x * w x ^ 2) * hA_sub

/-- Pointwise Rellich--Morawetz identity specialized directly to `w = e^ψ v` for `v ∈ C^2(Ω)`. -/
theorem rellich_morawetz_pointwise_identity_exp_mul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {ψ γ v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hγ : ContDiff ℝ 2 γ) (hv : ContDiffOn ℝ 2 v Ω) :
    let w := fun y ↦ Real.exp (ψ y) * v y
    ∀ x ∈ Ω,
      2 * rellichMorawetzSymOp ψ γ w x * rellichMorawetzSkewOp ψ γ w x -
          divergence (rellichMorawetzFlux ψ γ w) x =
        4 * fderiv ℝ (fderiv ℝ ψ) x (gradient w x) (gradient w x) -
          2 * γ x * ‖gradient w x‖ ^ 2 +
          (2 * ⟪gradient (rellichMorawetzPotQ ψ γ) x, gradient ψ x⟫_ℝ +
            2 * rellichMorawetzPotQ ψ γ x * γ x -
            Δ (rellichMorawetzPotA ψ γ) x) * w x ^ 2 :=
  rellich_morawetz_pointwise_identity hΩ hψ hγ (((hψ.of_le (by norm_num)).exp.contDiffOn).mul hv)

private lemma contDiff_one_indicator_clm₂
    {E G₁ G₂ H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hUD : UniqueDiffOn ℝ (closure Ω))
    (L : G₁ →L[ℝ] G₂ →L[ℝ] H) {u₁ : E → G₁} {u₂ : E → G₂}
    (hu₁ : ContDiffOn ℝ 1 u₁ (closure Ω)) (hu₂ : ContDiffOn ℝ 1 u₂ (closure Ω))
    (hu₁_bd : ∀ x ∈ frontier Ω, u₁ x = 0) (hu₂_bd : ∀ x ∈ frontier Ω, u₂ x = 0) :
    ContDiff ℝ 1 (Ω.indicator fun y ↦ L (u₁ y) (u₂ y)) ∧
      ∀ x ∉ Ω, HasFDerivAt (Ω.indicator fun y ↦ L (u₁ y) (u₂ y)) (0 : E →L[ℝ] H) x := by
  let f : E → H := Ω.indicator fun y ↦ L (u₁ y) (u₂ y)
  let D : E → E →L[ℝ] H := fun y ↦
    (L (u₁ y)).comp (fderivWithin ℝ u₂ (closure Ω) y) +
      (L.flip (u₂ y)).comp (fderivWithin ℝ u₁ (closure Ω) y)
  let f' : E → E →L[ℝ] H := Ω.indicator D
  have hD_cont : ContinuousOn D (closure Ω) :=
    ((ContinuousLinearMap.compL ℝ E G₂ H).isBoundedBilinearMap.continuous.comp_continuousOn
      ((L.continuous.comp_continuousOn hu₁.continuousOn).prodMk
        (hu₂.continuousOn_fderivWithin hUD le_rfl))).add
    ((ContinuousLinearMap.compL ℝ E G₁ H).isBoundedBilinearMap.continuous.comp_continuousOn
      ((L.flip.continuous.comp_continuousOn hu₂.continuousOn).prodMk
        (hu₁.continuousOn_fderivWithin hUD le_rfl)))
  have hf'_cont : Continuous f' := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hxΩ : x ∈ Ω
    · exact ((hD_cont.mono subset_closure).continuousAt (hΩ_open.mem_nhds hxΩ)).congr
        (eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun y hy ↦ (indicator_of_mem hy D).symm)
    · by_cases hxf : x ∈ frontier Ω
      · rw [ContinuousAt]; dsimp only [f']; rw [indicator_of_notMem hxΩ, Metric.tendsto_nhds]
        intro ε hε
        have hc := hD_cont x hxf.1
        rw [ContinuousWithinAt, show D x = 0 by simp [D, hu₁_bd x hxf, hu₂_bd x hxf],
          Metric.tendsto_nhdsWithin_nhds] at hc
        obtain ⟨δ, hδ, hδ_est⟩ := hc ε hε
        filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
        by_cases hyΩ : y ∈ Ω
        · simpa [f', indicator_of_mem hyΩ] using hδ_est (subset_closure hyΩ) hy
        · simp [indicator_of_notMem hyΩ, hε]
      · have hx_not_cl : x ∉ closure Ω := fun hcl ↦ hxf ⟨hcl, by rwa [hΩ_open.interior_eq]⟩
        exact continuousAt_const.congr (eventually_of_mem
          (isClosed_closure.isOpen_compl.mem_nhds hx_not_cl) fun y hy ↦
            (indicator_of_notMem (fun hyΩ ↦ hy (subset_closure hyΩ)) D).symm)
  have hf_off : ∀ x ∉ Ω, HasFDerivAt f (0 : E →L[ℝ] H) x := fun x hxΩ ↦ by
    by_cases hxf : x ∈ frontier Ω
    · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      have hlo₁ :=
        ((hu₁ x hxf.1).differentiableWithinAt one_ne_zero).hasFDerivWithinAt.isLittleO.def
          zero_lt_one
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlo₁
      obtain ⟨δ₁, hδ₁, hr₁⟩ := hlo₁
      let K : ℝ := ‖L‖ * (‖fderivWithin ℝ u₁ (closure Ω) x‖ + 1) + 1
      have hK_pos : 0 < K := by positivity
      have hc₂ := hu₂.continuousOn x hxf.1
      rw [ContinuousWithinAt, hu₂_bd x hxf, Metric.tendsto_nhdsWithin_nhds] at hc₂
      obtain ⟨δ₂, hδ₂, hr₂⟩ := hc₂ (c / K) (div_pos hc hK_pos)
      filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hδ₁ hδ₂)] with h hh
      rw [mem_ball_zero_iff] at hh
      simp only [f, indicator_of_notMem hxΩ, sub_zero, zero_apply]
      by_cases hhΩ : x + h ∈ Ω
      · rw [indicator_of_mem hhΩ]
        have hh_cl : x + h ∈ closure Ω := subset_closure hhΩ
        have hd_xh : dist (x + h) x = ‖h‖ := by rw [dist_eq_norm, add_sub_cancel_left]
        have hu₁_est := hr₁ (by rw [hd_xh]; exact hh.trans_le (min_le_left _ _)) hh_cl
        rw [hu₁_bd x hxf, sub_zero, add_sub_cancel_left, one_mul] at hu₁_est
        have hu₁_norm : ‖u₁ (x + h)‖ ≤ (‖fderivWithin ℝ u₁ (closure Ω) x‖ + 1) * ‖h‖ := by
          linarith [norm_sub_norm_le (u₁ (x + h)) (fderivWithin ℝ u₁ (closure Ω) x h),
            (fderivWithin ℝ u₁ (closure Ω) x).le_opNorm h]
        have hu₂_norm : ‖u₂ (x + h)‖ ≤ c / K := le_of_lt (by
          simpa [dist_zero_right] using
            hr₂ hh_cl (by rw [hd_xh]; exact hh.trans_le (min_le_right _ _)))
        calc ‖L (u₁ (x + h)) (u₂ (x + h))‖
            ≤ ‖L‖ * ‖u₁ (x + h)‖ * ‖u₂ (x + h)‖ := L.le_opNorm₂ _ _
          _ ≤ ‖L‖ * ((‖fderivWithin ℝ u₁ (closure Ω) x‖ + 1) * ‖h‖) * (c / K) := by gcongr
          _ ≤ (K * ‖h‖) * (c / K) := by
              have : ‖L‖ * (‖fderivWithin ℝ u₁ (closure Ω) x‖ + 1) * ‖h‖ ≤ K * ‖h‖ := by
                dsimp only [K]; nlinarith [norm_nonneg h]
              linarith [mul_le_mul_of_nonneg_right this (div_pos hc hK_pos).le]
          _ = c * ‖h‖ := by field_simp [hK_pos.ne']
      · rw [indicator_of_notMem hhΩ, norm_zero]; positivity
    · have hx_not_cl : x ∉ closure Ω := fun hcl ↦ hxf ⟨hcl, by rwa [hΩ_open.interior_eq]⟩
      exact (hasFDerivAt_const (0 : H) x).congr_of_eventuallyEq
        (eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx_not_cl) fun y hy ↦
          indicator_of_notMem (fun hyΩ ↦ hy (subset_closure hyΩ)) _)
  have hf_all : ∀ x, HasFDerivAt f (f' x) x := fun x ↦ by
    by_cases hxΩ : x ∈ Ω
    · have hnhds_cl : closure Ω ∈ 𝓝 x :=
        Filter.mem_of_superset (hΩ_open.mem_nhds hxΩ) subset_closure
      have hdu₁ := ((hu₁ x (subset_closure hxΩ)).differentiableWithinAt one_ne_zero)
        |>.hasFDerivWithinAt.hasFDerivAt hnhds_cl
      have hdu₂ := ((hu₂ x (subset_closure hxΩ)).differentiableWithinAt one_ne_zero)
        |>.hasFDerivWithinAt.hasFDerivAt hnhds_cl
      have hbilin := L.isBoundedBilinearMap.hasFDerivAt (u₁ x, u₂ x) |>.comp x (hdu₁.prodMk hdu₂)
      have hD_eq : f' x = (L.isBoundedBilinearMap.deriv (u₁ x, u₂ x)).comp
          ((fderivWithin ℝ u₁ (closure Ω) x).prod (fderivWithin ℝ u₂ (closure Ω) x)) := by
        rw [show f' x = D x from indicator_of_mem hxΩ D]
        ext v; simp [D, IsBoundedBilinearMap.deriv]
      rw [hD_eq]
      exact hbilin.congr_of_eventuallyEq
        (eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun y hy ↦ indicator_of_mem hy _)
    · simpa [f', indicator_of_notMem hxΩ] using hf_off x hxΩ
  exact ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨f', hf'_cont, hf_all⟩, hf_off⟩

private lemma contDiff_and_hasFDerivAt_off_indicator_rellichMorawetzFlux
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hUD : UniqueDiffOn ℝ (closure Ω))
    {ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 4 ψ) (hγ : ContDiff ℝ 2 γ)
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbd : ∀ x ∈ frontier Ω, w x = 0 ∧ fderivWithin ℝ w (closure Ω) x = 0) :
    ContDiff ℝ 1 (Ω.indicator (rellichMorawetzFlux ψ γ w)) ∧
      ∀ x ∉ Ω, HasFDerivAt (Ω.indicator (rellichMorawetzFlux ψ γ w))
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) x := by
  let E := EuclideanSpace ℝ (Fin d)
  let gw : E → E := fun y ↦ (toDual ℝ E).symm (fderivWithin ℝ w (closure Ω) y)
  have hw1 : ContDiffOn ℝ 1 w (closure Ω) := hw.of_le one_le_two
  have hgw_cd : ContDiffOn ℝ 1 gw (closure Ω) :=
    (toDual ℝ E).symm.contDiff.comp_contDiffOn (hw.fderivWithin hUD (m := 1) le_rfl)
  have hw_bd : ∀ x ∈ frontier Ω, w x = 0 := fun x hx ↦ (hbd x hx).1
  have hgw_bd : ∀ x ∈ frontier Ω, gw x = 0 := fun x hx ↦ by simp [gw, (hbd x hx).2]
  have hgw_eq_on_Ω : ∀ y ∈ Ω, gw y = gradient w y := fun y hy ↦ by
    dsimp only [gw, gradient]
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hΩ_open.mem_nhds hy) subset_closure)]
  have hgψ : ContDiff ℝ 3 (gradient ψ) := hψ.gradient_right (by norm_num)
  have hgψ1 : ContDiff ℝ 1 (gradient ψ) := hgψ.of_le (by norm_num)
  have hA_cd : ContDiff ℝ 2 (rellichMorawetzPotA ψ γ) := by
    rw [rellichMorawetzPotA_def]; exact (hψ.laplacian (by norm_num)).sub hγ
  have hgA1 : ContDiff ℝ 1 (gradient (rellichMorawetzPotA ψ γ)) := hA_cd.gradient_right le_rfl
  have hQ1 : ContDiff ℝ 1 (rellichMorawetzPotQ ψ γ) := by
    rw [rellichMorawetzPotQ_def]
    exact (((hgψ.of_le (by norm_num)).norm_sq ℝ).sub hγ).of_le one_le_two
  let u₁ : E → ℝ := fun y ↦ -4 * ⟪gradient ψ y, gw y⟫_ℝ
  have hu₁_cd : ContDiffOn ℝ 1 u₁ (closure Ω) :=
    (contDiffOn_const (c := (-4 : ℝ))).mul (hgψ1.contDiffOn.inner ℝ hgw_cd)
  obtain ⟨hcd₁, hoff₁⟩ := contDiff_one_indicator_clm₂ hΩ_open hUD (ContinuousLinearMap.lsmul ℝ ℝ)
    hu₁_cd hgw_cd (fun x hx ↦ by simp [u₁, hgw_bd x hx]) hgw_bd
  obtain ⟨hcd₂_sc, hoff₂_sc⟩ := contDiff_one_indicator_clm₂ hΩ_open hUD (innerSL ℝ)
    (contDiffOn_const (c := (2 : ℝ)).smul hgw_cd) hgw_cd
    (fun x hx ↦ by simp [hgw_bd x hx]) hgw_bd
  let u₃ : E → ℝ := fun y ↦ 2 * rellichMorawetzPotA ψ γ y * w y
  have hu₃_cd : ContDiffOn ℝ 1 u₃ (closure Ω) :=
    ((contDiffOn_const (c := (2 : ℝ))).mul (hA_cd.of_le one_le_two).contDiffOn).mul hw1
  obtain ⟨hcd₃, hoff₃⟩ := contDiff_one_indicator_clm₂ hΩ_open hUD (ContinuousLinearMap.lsmul ℝ ℝ)
    hu₃_cd hgw_cd (fun x hx ↦ by simp [u₃, hw_bd x hx]) hgw_bd
  obtain ⟨hcd_w2, hoff_w2⟩ := contDiff_one_indicator_clm₂ hΩ_open hUD
    (ContinuousLinearMap.mul ℝ ℝ) hw1 hw1 hw_bd hw_bd
  let V₅ : E → E := fun y ↦ (2 * rellichMorawetzPotQ ψ γ y) • gradient ψ y
  have hV₅_cd : ContDiff ℝ 1 V₅ := (contDiff_const.mul hQ1).smul hgψ1
  have hind_eq : Ω.indicator (rellichMorawetzFlux ψ γ w) = fun y ↦
      ((Ω.indicator (fun z ↦ ContinuousLinearMap.lsmul ℝ ℝ (u₁ z) (gw z)) y +
          (Ω.indicator (fun z ↦ innerSL ℝ ((2 : ℝ) • gw z) (gw z)) y) • gradient ψ y) -
        Ω.indicator (fun z ↦ ContinuousLinearMap.lsmul ℝ ℝ (u₃ z) (gw z)) y +
        (Ω.indicator (fun z ↦ ContinuousLinearMap.mul ℝ ℝ (w z) (w z)) y) •
          gradient (rellichMorawetzPotA ψ γ) y) -
        (Ω.indicator (fun z ↦ ContinuousLinearMap.mul ℝ ℝ (w z) (w z)) y) • V₅ y := by
    ext y
    by_cases hyΩ : y ∈ Ω
    · simp only [indicator_of_mem hyΩ, rellichMorawetzFlux_apply, ← hgw_eq_on_Ω y hyΩ,
        u₁, u₃, V₅, ContinuousLinearMap.lsmul_apply, innerSL_apply_apply,
        ContinuousLinearMap.mul_apply', real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
        smul_smul]
      ring_nf
    · simp [indicator_of_notMem hyΩ]
  rw [hind_eq]
  refine ⟨(((hcd₁.add (hcd₂_sc.smul hgψ1)).sub hcd₃).add (hcd_w2.smul hgA1)).sub
    (hcd_w2.smul hV₅_cd), fun x hx ↦ ?_⟩
  have h2 := (hoff₂_sc x hx).fun_smul (hgψ1.differentiable one_ne_zero x).hasFDerivAt
  have h4 := (hoff_w2 x hx).fun_smul (hgA1.differentiable one_ne_zero x).hasFDerivAt
  have h5 := (hoff_w2 x hx).fun_smul (hV₅_cd.differentiable one_ne_zero x).hasFDerivAt
  exact (((((hoff₁ x hx).fun_add h2).fun_sub (hoff₃ x hx)).fun_add h4).fun_sub h5).congr_fderiv
    (by simp [indicator_of_notMem hx])

private lemma integrable_and_integral_divergence_eq_zero_of_hasCompactSupport
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (divergence F) ∧ ∫ x, divergence F x = 0 := by
  cases d with
  | zero =>
    have hzero : divergence F = fun _ ↦ 0 := by ext x; simp [divergence_apply]
    rw [hzero]; exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | succ n =>
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ e (F (e.symm u))
    have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
    have hfc : HasCompactSupport f := by
      change HasCompactSupport ((e ∘ F) ∘ e.toHomeomorph.symm)
      exact (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
    obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
    have hdiv_eq : ∀ u : Fin (n + 1) → ℝ,
        (∑ j : Fin (n + 1), fderiv ℝ f u (Pi.single j 1) j) = divergence F (e.symm u) := fun u ↦ by
      rw [divergence_apply]
      have hfd : DifferentiableAt ℝ f u := hf.differentiable one_ne_zero u
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let pj : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      let qj : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hproj := pj.hasFDerivAt.comp u hfd.hasFDerivAt
      have hchain := ((qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)).hasFDerivAt.comp
        u e.symm.hasFDerivAt
      have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
      have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
      simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
    let me : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    have hmp : MeasurePreserving me volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
    have hme_eq : ∀ u : Fin (n + 1) → ℝ, me u = e.symm u := fun _ ↦ rfl
    refine ⟨?_, ?_⟩
    · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
      exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
    · rw [← hmp.integral_comp me.measurableEmbedding]
      simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

/-- Under homogeneous Dirichlet and full-derivative boundary conditions on a bounded open set `Ω`
with `UniqueDiffOn ℝ (closure Ω)`, the zero extension of `rellichMorawetzFlux ψ γ w` outside `Ω`
belongs to `C^1_c(ℝ^d; ℝ^d)`. -/
theorem contDiff_and_hasCompactSupport_indicator_rellichMorawetzFlux
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hγ : ContDiff ℝ 2 γ) (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbd : ∀ x ∈ frontier Ω, w x = 0 ∧ fderivWithin ℝ w (closure Ω) x = 0) :
    ContDiff ℝ 1 (Ω.indicator (rellichMorawetzFlux ψ γ w)) ∧
      HasCompactSupport (Ω.indicator (rellichMorawetzFlux ψ γ w)) :=
  ⟨(contDiff_and_hasFDerivAt_off_indicator_rellichMorawetzFlux hΩ_open hUD hψ hγ hw hbd).1,
    HasCompactSupport.of_support_subset_isCompact hΩ_bdd.isCompact_closure
      ((Set.support_indicator_subset).trans subset_closure)⟩

private lemma divergence_indicator_eq_on_open {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    divergence (Ω.indicator F) x = divergence F x := by
  simp only [divergence_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun y ↦ Ω.indicator F y i) =ᶠ[𝓝 x] (fun y ↦ F y i) :=
    eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ by simp [indicator_of_mem hy]
  rw [hev.fderiv_eq]

/-- Under homogeneous Dirichlet and full-derivative boundary conditions on a bounded open set `Ω`
with `UniqueDiffOn ℝ (closure Ω)`, `divergence (rellichMorawetzFlux ψ γ w)` is integrable on
`Ω`. -/
theorem integrableOn_divergence_rellichMorawetzFlux
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hγ : ContDiff ℝ 2 γ) (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbd : ∀ x ∈ frontier Ω, w x = 0 ∧ fderivWithin ℝ w (closure Ω) x = 0) :
    IntegrableOn (divergence (rellichMorawetzFlux ψ γ w)) Ω volume := by
  obtain ⟨hcd, hcpt⟩ := contDiff_and_hasCompactSupport_indicator_rellichMorawetzFlux
    hΩ_open hΩ_bdd hUD hψ hγ hw hbd
  obtain ⟨hint, _⟩ := integrable_and_integral_divergence_eq_zero_of_hasCompactSupport hcd hcpt
  exact hint.integrableOn.congr_fun
    (fun x hx ↦ divergence_indicator_eq_on_open hΩ_open _ hx) hΩ_open.measurableSet

/-- Under homogeneous Dirichlet and full-derivative boundary conditions on a bounded open set `Ω`
with `UniqueDiffOn ℝ (closure Ω)`, the integral of `divergence (rellichMorawetzFlux ψ γ w)` over
`Ω` vanishes. -/
theorem integral_divergence_rellichMorawetzFlux_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {ψ γ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hγ : ContDiff ℝ 2 γ) (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbd : ∀ x ∈ frontier Ω, w x = 0 ∧ fderivWithin ℝ w (closure Ω) x = 0) :
    ∫ x in Ω, divergence (rellichMorawetzFlux ψ γ w) x = 0 := by
  let F_tilde := Ω.indicator (rellichMorawetzFlux ψ γ w)
  obtain ⟨hcd, hoff⟩ := contDiff_and_hasFDerivAt_off_indicator_rellichMorawetzFlux
    hΩ_open hUD hψ hγ hw hbd
  obtain ⟨_, hcpt⟩ := contDiff_and_hasCompactSupport_indicator_rellichMorawetzFlux
    hΩ_open hΩ_bdd hUD hψ hγ hw hbd
  obtain ⟨_, hint_zero⟩ := integrable_and_integral_divergence_eq_zero_of_hasCompactSupport hcd hcpt
  have hcongr : ∫ x in Ω, divergence (rellichMorawetzFlux ψ γ w) x =
      ∫ x in Ω, divergence F_tilde x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦
      (divergence_indicator_eq_on_open hΩ_open _ hx).symm
  have hoff_div : ∀ x ∉ Ω, divergence F_tilde x = 0 := fun x hx ↦ by
    simp only [divergence_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hdi : HasFDerivAt (fun y ↦ (F_tilde y).ofLp i) (pi.comp 0) x :=
      pi.hasFDerivAt.comp x (hoff x hx)
    rw [hdi.fderiv]; simp
  rw [hcongr, setIntegral_eq_integral_of_forall_compl_eq_zero hoff_div, hint_zero]

end RellichMorawetz

end PaperLib.EllipticCarleman
