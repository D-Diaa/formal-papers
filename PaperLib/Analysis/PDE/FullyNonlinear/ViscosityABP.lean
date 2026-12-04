/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.EllipticLiouville
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci
public import PaperLib.Analysis.Viscosity.SupConvolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.PDE.FullyNonlinear.SpectralTrace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Viscosity Pucci Calculus, Inf-Convolution, and the Semiconvex ABP Measure Estimate

Viscosity calculus for Pucci's extremal operators on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι`: antitone Pucci viscosity PDE operators `pucciSubOp` and `pucciSuperOp`,
negation duality, positive scaling, additive-constant invariance, subtraction of a `C²` function
from a homogeneous Pucci supersolution, monotonicity and supersolution preservation under
quadratic inf-convolution, global convex extension of truncated semiconvex functions on a ball,
the Aleksandrov–Bakelman–Pucci measure estimate for semiconvex Pucci viscosity subsolutions via
Alexandrov's second-differentiability theorem and the area formula, and concrete `Fin 2`
non-vacuity and sharpness witnesses.

## Main declarations

* `FullyNonlinearElliptic.pucciSubOp`, `FullyNonlinearElliptic.pucciSuperOp` (with `_def` and
  `@[simp, grind =]` `_apply` lemmas): Pucci maximal and minimal viscosity PDE operators in the
  antitone convention of `TauCeti.PDE.IsEllipticViscositySubsolutionOn`.
* `FullyNonlinearElliptic.isEllipticViscositySupersolutionOn_pucciSuperOp_neg_iff`,
  `FullyNonlinearElliptic.isEllipticViscositySubsolutionOn_pucciSubOp_neg_iff`,
  `FullyNonlinearElliptic.isEllipticViscositySupersolutionOn_pucciSuperOp_smul`,
  `FullyNonlinearElliptic.isEllipticViscositySubsolutionOn_pucciSubOp_smul`,
  `FullyNonlinearElliptic.isEllipticViscositySupersolutionOn_pucciSuperOp_add_const`,
  `FullyNonlinearElliptic.isEllipticViscositySupersolutionOn_pucciSuperOp_sub_const`,
  `FullyNonlinearElliptic.isEllipticViscositySubsolutionOn_pucciSubOp_add_const`,
  `FullyNonlinearElliptic.isEllipticViscositySubsolutionOn_pucciSubOp_sub_const`,
  `FullyNonlinearElliptic.isEllipticViscositySubsolutionOn_sub_of_c2_and_supersol`: viscosity
  algebra and symmetries for Pucci operators.
* `FullyNonlinearElliptic.infConvOn_antitone_eps`,
  `FullyNonlinearElliptic.isEllipticViscositySupersolutionOn_infConvOn`: parameter monotonicity
  and preservation of homogeneous Pucci viscosity supersolutions under quadratic inf-convolution.
* `FullyNonlinearElliptic.convexOn_univ_zeroExt_posPart_add_sq`: global convex extension of a
  ball-semiconvex function whose positive part vanishes on the boundary sphere.
* `FullyNonlinearElliptic.volume_ball_le_setLIntegral_semiconvex_pucciSub`: the viscosity
  Aleksandrov–Bakelman–Pucci measure estimate for semiconvex Pucci subsolutions.
* `FullyNonlinearElliptic.witness_semiconvex_pucciSub_fin2`,
  `FullyNonlinearElliptic.witness_not_pucciSub_zero_fin2`: `Fin 2` non-vacuity and sharpness
  witnesses.
-/

public section

noncomputable section

namespace FullyNonlinearElliptic

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal

/-! ### Section 1: Pucci Viscosity PDE Operators -/

section PucciOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pucci maximal viscosity PDE operator `F(x, r, p, M) = g(x) - ℳ⁺_{λ, Λ}(M)`. In the antitone
sign convention of `TauCeti.PDE.IsEllipticViscositySubsolutionOn`, a function `v` is a viscosity
subsolution of `pucciSubOp lam Lam g` on `Ω` iff `ℳ⁺_{λ, Λ}(D² φ(x₀)) ≥ g(x₀)` whenever a `C²`
test function `φ` touches `v` from above at `x₀ ∈ Ω`. -/
def pucciSubOp (lam Lam : ℝ) (g : EuclideanSpace ℝ ι → ℝ) :
    EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ :=
  fun x _ _ M ↦ g x - TauCeti.PDE.pucciMax lam Lam M

/-- Definitional unfolding of `FullyNonlinearElliptic.pucciSubOp`. -/
theorem pucciSubOp_def (lam Lam : ℝ) (g : EuclideanSpace ℝ ι → ℝ) :
    pucciSubOp lam Lam g = fun x _ _ M ↦ g x - TauCeti.PDE.pucciMax lam Lam M := by
  rfl

@[simp, grind =]
theorem pucciSubOp_apply (lam Lam : ℝ) (g : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) :
    pucciSubOp lam Lam g x r p M = g x - TauCeti.PDE.pucciMax lam Lam M := by
  rw [pucciSubOp_def]

/-- Pucci minimal viscosity PDE operator `F(x, r, p, M) = g(x) - ℳ⁻_{λ, Λ}(M)`. In the antitone
sign convention of `TauCeti.PDE.IsEllipticViscositySupersolutionOn`, a function `u` is a viscosity
supersolution of `pucciSuperOp lam Lam g` on `Ω` iff `ℳ⁻_{λ, Λ}(D² φ(x₀)) ≤ g(x₀)` whenever a `C²`
test function `φ` touches `u` from below at `x₀ ∈ Ω`. -/
def pucciSuperOp (lam Lam : ℝ) (g : EuclideanSpace ℝ ι → ℝ) :
    EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ :=
  fun x _ _ M ↦ g x - TauCeti.PDE.pucciMin lam Lam M

/-- Definitional unfolding of `FullyNonlinearElliptic.pucciSuperOp`. -/
theorem pucciSuperOp_def (lam Lam : ℝ) (g : EuclideanSpace ℝ ι → ℝ) :
    pucciSuperOp lam Lam g = fun x _ _ M ↦ g x - TauCeti.PDE.pucciMin lam Lam M := by
  rfl

@[simp, grind =]
theorem pucciSuperOp_apply (lam Lam : ℝ) (g : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) :
    pucciSuperOp lam Lam g x r p M = g x - TauCeti.PDE.pucciMin lam Lam M := by
  rw [pucciSuperOp_def]

end PucciOperators

/-! ### Section 2: Basic Viscosity Pucci Algebra and Symmetries -/

section PucciAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma touchesFromBelow_neg_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι} :
    TauCeti.PDE.TouchesFromBelow Ω (-u) (-φ) y₀ ↔ TauCeti.PDE.TouchesFromAbove Ω u φ y₀ := by
  rw [TauCeti.PDE.touchesFromBelow_iff, TauCeti.PDE.touchesFromAbove_iff]
  simp only [Pi.neg_apply, neg_inj, neg_le_neg_iff]

/-- Negation duality between `pucciSuperOp` viscosity supersolutions and `pucciSubOp` viscosity
subsolutions for `lam ≤ Lam`. -/
theorem isEllipticViscositySupersolutionOn_pucciSuperOp_neg_iff
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} (hlam : lam ≤ Lam)
    {g u : EuclideanSpace ℝ ι → ℝ} :
    TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω (pucciSuperOp lam Lam (-g)) (-u) ↔
      TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (pucciSubOp lam Lam g) u := by
  rw [TauCeti.PDE.isEllipticViscositySupersolutionOn_iff,
    TauCeti.PDE.isEllipticViscositySubsolutionOn_iff]
  constructor
  · intro hsup y₀ hy₀ φ hφ htouch
    have hφn : ContDiffAt ℝ 2 (-φ) y₀ := hφ.neg
    have h := hsup hy₀ hφn (touchesFromBelow_neg_iff.mpr htouch)
    rw [pucciSuperOp_apply, Pi.neg_apply, TauCeti.PDE.ellipticHessianMatrix_neg,
      TauCeti.PDE.pucciMin_neg hlam] at h
    rw [pucciSubOp_apply]
    linarith
  · intro hsub y₀ hy₀ φ hφ htouch
    have htouch' : TauCeti.PDE.TouchesFromAbove Ω u (-φ) y₀ := by
      rw [← neg_neg u] at htouch
      have := TauCeti.PDE.touchesFromAbove_neg_iff.mpr htouch
      simpa only [neg_neg] using this
    have hφn : ContDiffAt ℝ 2 (-φ) y₀ := hφ.neg
    have h := hsub hy₀ hφn htouch'
    rw [pucciSubOp_apply, TauCeti.PDE.ellipticHessianMatrix_neg,
      TauCeti.PDE.pucciMax_neg hlam] at h
    rw [pucciSuperOp_apply, Pi.neg_apply]
    linarith

/-- Dual negation equivalence between `pucciSubOp` viscosity subsolutions and `pucciSuperOp`
viscosity supersolutions for `lam ≤ Lam`. -/
theorem isEllipticViscositySubsolutionOn_pucciSubOp_neg_iff
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} (hlam : lam ≤ Lam)
    {g u : EuclideanSpace ℝ ι → ℝ} :
    TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (pucciSubOp lam Lam (-g)) (-u) ↔
      TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω (pucciSuperOp lam Lam g) u := by
  simpa only [neg_neg] using
    (isEllipticViscositySupersolutionOn_pucciSuperOp_neg_iff hlam (g := -g) (u := -u)).symm

/-- Positive scaling preserves `pucciSuperOp` viscosity supersolutions for `lam ≤ Lam` and
`0 < c`. -/
theorem isEllipticViscositySupersolutionOn_pucciSuperOp_smul
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : 0 < c)
    {g u : EuclideanSpace ℝ ι → ℝ}
    (hu : TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω (pucciSuperOp lam Lam g) u) :
    TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω
      (pucciSuperOp lam Lam (fun x ↦ c * g x)) (fun x ↦ c * u x) := by
  rw [TauCeti.PDE.isEllipticViscositySupersolutionOn_iff] at hu ⊢
  intro y₀ hy₀ φ hφ htouch
  obtain ⟨heq, δ, hδ, hle⟩ := TauCeti.PDE.touchesFromBelow_iff.mp htouch
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have htouch' : TauCeti.PDE.TouchesFromBelow Ω u (c⁻¹ • φ) y₀ := by
    rw [TauCeti.PDE.touchesFromBelow_iff]
    refine ⟨?_, δ, hδ, fun y hy hnorm ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← heq, inv_mul_cancel_left₀ hc.ne']
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left (hle hy hnorm) hcinv.le
      rwa [inv_mul_cancel_left₀ hc.ne'] at hmul
  have hφs : ContDiffAt ℝ 2 (c⁻¹ • φ) y₀ := hφ.const_smul c⁻¹
  have h := hu hy₀ hφs htouch'
  rw [pucciSuperOp_apply, TauCeti.PDE.ellipticHessianMatrix_smul,
    TauCeti.PDE.pucciMin_smul_of_nonneg hlam hcinv.le] at h
  rw [pucciSuperOp_apply]
  have hmul := mul_le_mul_of_nonneg_left h hc.le
  rw [mul_zero, mul_sub, mul_inv_cancel_left₀ hc.ne'] at hmul
  exact hmul

/-- Positive scaling preserves `pucciSubOp` viscosity subsolutions for `lam ≤ Lam` and `0 < c`. -/
theorem isEllipticViscositySubsolutionOn_pucciSubOp_smul
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : 0 < c)
    {g u : EuclideanSpace ℝ ι → ℝ}
    (hu : TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (pucciSubOp lam Lam g) u) :
    TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω
      (pucciSubOp lam Lam (fun x ↦ c * g x)) (fun x ↦ c * u x) := by
  rw [← isEllipticViscositySupersolutionOn_pucciSuperOp_neg_iff hlam] at hu ⊢
  have hg : -(fun x ↦ c * g x) = fun x ↦ c * (-g) x := by ext x; simp
  have hu' : -(fun x ↦ c * u x) = fun x ↦ c * (-u) x := by ext x; simp
  rw [hg, hu']
  exact isEllipticViscositySupersolutionOn_pucciSuperOp_smul hlam hc hu

/-- Adding a constant preserves `pucciSuperOp` viscosity supersolutions. -/
theorem isEllipticViscositySupersolutionOn_pucciSuperOp_add_const
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} {g u : EuclideanSpace ℝ ι → ℝ} (c : ℝ)
    (hu : TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω (pucciSuperOp lam Lam g) u) :
    TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω
      (pucciSuperOp lam Lam g) (fun x ↦ u x + c) := by
  rw [TauCeti.PDE.isEllipticViscositySupersolutionOn_iff] at hu ⊢
  intro y₀ hy₀ φ hφ htouch
  have htouch' : TauCeti.PDE.TouchesFromBelow Ω u (fun x ↦ φ x + (-c)) y₀ := by
    simpa only [add_neg_cancel_right] using htouch.add_const (-c)
  have h := hu hy₀ (hφ.add contDiffAt_const) htouch'
  simpa only [pucciSuperOp_apply, TauCeti.PDE.ellipticHessianMatrix_add_const] using h

/-- Subtracting a constant preserves `pucciSuperOp` viscosity supersolutions. -/
theorem isEllipticViscositySupersolutionOn_pucciSuperOp_sub_const
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} {g u : EuclideanSpace ℝ ι → ℝ} (c : ℝ)
    (hu : TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω (pucciSuperOp lam Lam g) u) :
    TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω
      (pucciSuperOp lam Lam g) (fun x ↦ u x - c) := by
  simpa only [sub_eq_add_neg] using
    isEllipticViscositySupersolutionOn_pucciSuperOp_add_const (-c) hu

/-- Adding a constant preserves `pucciSubOp` viscosity subsolutions. -/
theorem isEllipticViscositySubsolutionOn_pucciSubOp_add_const
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} {g u : EuclideanSpace ℝ ι → ℝ} (c : ℝ)
    (hu : TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (pucciSubOp lam Lam g) u) :
    TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω
      (pucciSubOp lam Lam g) (fun x ↦ u x + c) := by
  rw [TauCeti.PDE.isEllipticViscositySubsolutionOn_iff] at hu ⊢
  intro y₀ hy₀ φ hφ htouch
  have htouch' : TauCeti.PDE.TouchesFromAbove Ω u (fun x ↦ φ x + (-c)) y₀ := by
    simpa only [add_neg_cancel_right] using htouch.add_const (-c)
  have h := hu hy₀ (hφ.add contDiffAt_const) htouch'
  simpa only [pucciSubOp_apply, TauCeti.PDE.ellipticHessianMatrix_add_const] using h

/-- Subtracting a constant preserves `pucciSubOp` viscosity subsolutions. -/
theorem isEllipticViscositySubsolutionOn_pucciSubOp_sub_const
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} {g u : EuclideanSpace ℝ ι → ℝ} (c : ℝ)
    (hu : TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (pucciSubOp lam Lam g) u) :
    TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω
      (pucciSubOp lam Lam g) (fun x ↦ u x - c) := by
  simpa only [sub_eq_add_neg] using
    isEllipticViscositySubsolutionOn_pucciSubOp_add_const (-c) hu

/-- Subtracting a homogeneous `pucciSuperOp` viscosity supersolution `u` from a `C²` function `ψ`
on an open set `Ω` yields a `pucciSubOp` viscosity subsolution with right-hand side
`x ↦ ℳ⁻_{λ, Λ}(D² ψ(x))`. -/
theorem isEllipticViscositySubsolutionOn_sub_of_c2_and_supersol
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {lam Lam : ℝ} (hlam : lam ≤ Lam)
    {ψ u : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hu : TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω (pucciSuperOp lam Lam 0) u) :
    TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω
      (pucciSubOp lam Lam (fun x ↦
        TauCeti.PDE.pucciMin lam Lam (TauCeti.PDE.ellipticHessianMatrix ψ x)))
      (fun x ↦ ψ x - u x) := by
  rw [TauCeti.PDE.isEllipticViscositySupersolutionOn_iff] at hu
  rw [TauCeti.PDE.isEllipticViscositySubsolutionOn_iff]
  intro y₀ hy₀ φ hφ htouch
  obtain ⟨heq, δ, hδ, hle⟩ := TauCeti.PDE.touchesFromAbove_iff.mp htouch
  have hψ₀ : ContDiffAt ℝ 2 ψ y₀ := hψ.contDiffAt (hΩ.mem_nhds hy₀)
  have htouch' : TauCeti.PDE.TouchesFromBelow Ω u (ψ - φ) y₀ := by
    rw [TauCeti.PDE.touchesFromBelow_iff]
    refine ⟨by simp only [Pi.sub_apply]; linarith, δ, hδ, fun y hy hnorm ↦ ?_⟩
    simp only [Pi.sub_apply]
    linarith [hle hy hnorm]
  have hψφ : ContDiffAt ℝ 2 (ψ - φ) y₀ := hψ₀.sub hφ
  have hsup := hu hy₀ hψφ htouch'
  rw [pucciSuperOp_apply, Pi.zero_apply, zero_sub, Left.nonneg_neg_iff] at hsup
  have hhess : TauCeti.PDE.ellipticHessianMatrix (ψ - φ) y₀ =
      TauCeti.PDE.ellipticHessianMatrix ψ y₀ - TauCeti.PDE.ellipticHessianMatrix φ y₀ := by
    have hsub_eq : ψ - φ = ψ + (-φ) := sub_eq_add_neg ψ φ
    have hφn : ContDiffAt ℝ 2 (-φ) y₀ := hφ.neg
    rw [hsub_eq, TauCeti.PDE.ellipticHessianMatrix_add hψ₀ hφn,
      TauCeti.PDE.ellipticHessianMatrix_neg, ← sub_eq_add_neg]
  rw [hhess] at hsup
  have hdiff := TauCeti.PDE.pucciMin_sub_pucciMin_le_pucciMax_sub hlam
    (TauCeti.PDE.ellipticHessianMatrix ψ y₀)
    (TauCeti.PDE.ellipticHessianMatrix ψ y₀ - TauCeti.PDE.ellipticHessianMatrix φ y₀)
  rw [sub_sub_cancel] at hdiff
  rw [pucciSubOp_apply]
  linarith

end PucciAlgebra

/-! ### Section 3: Inf-Convolution Preservation for Homogeneous Pucci Supersolutions -/

section InfConvolution

private lemma ellipticHessianMatrix_comp_add_right {ι : Type*} [Finite ι] [DecidableEq ι]
    (φ : EuclideanSpace ℝ ι → ℝ) (a y : EuclideanSpace ℝ ι) :
    TauCeti.PDE.ellipticHessianMatrix (fun z ↦ φ (z + a)) y =
      TauCeti.PDE.ellipticHessianMatrix φ (y + a) := by
  have := Fintype.ofFinite ι
  ext i j
  have h1 : fderiv ℝ (fun z ↦ φ (z + a)) = fun z ↦ fderiv ℝ φ (z + a) :=
    funext fun z ↦ fderiv_comp_add_right a
  simp only [TauCeti.PDE.ellipticHessianMatrix_apply, h1, fderiv_comp_add_right]

/-- Quadratic inf-convolution is antitone in the regularization parameter `ε > 0`. -/
theorem infConvOn_antitone_eps {E : Type*} [NormedAddCommGroup E] {s : Set E}
    (hs : s.Nonempty) {u : E → ℝ} {ε₁ ε₂ M : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂)
    (hM : ∀ y ∈ s, M ≤ u y) (x : E) :
    TauCeti.PDE.infConvOn s u ε₂ x ≤ TauCeti.PDE.infConvOn s u ε₁ x := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hle
  rw [TauCeti.PDE.infConvOn_eq_sInf s u ε₁ x]
  refine le_csInf (hs.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hdiv : ‖x - y‖ ^ 2 / (2 * ε₂) ≤ ‖x - y‖ ^ 2 / (2 * ε₁) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  linarith [TauCeti.PDE.infConvOn_le_add_sq hε₂ hM (x := x) hy]

/-- Quadratic inf-convolution preserves homogeneous `pucciSuperOp` viscosity supersolutions on
the shrunk ball `ball c (R - √(4 ε M))`. -/
theorem isEllipticViscositySupersolutionOn_infConvOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam Lam R M ε : ℝ} {c : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι → ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (closedBall c R)) (hM : ∀ z ∈ closedBall c R, |u z| ≤ M)
    (hu : TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c R) (pucciSuperOp lam Lam 0) u) :
    TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c (R - Real.sqrt (4 * ε * M)))
      (pucciSuperOp lam Lam 0) (TauCeti.PDE.infConvOn (closedBall c R) u ε) := by
  rw [TauCeti.PDE.isEllipticViscositySupersolutionOn_iff] at hu ⊢
  intro x₀ hx₀ φ hφ htouch
  set rε := Real.sqrt (4 * ε * M)
  have hx₀_cb : x₀ ∈ closedBall c R := by
    rw [mem_closedBall]
    have hlt : dist x₀ c < R - rε := mem_ball.mp hx₀
    have hr0 : 0 ≤ rε := Real.sqrt_nonneg _
    linarith
  obtain ⟨y₀, hy₀_cb, heq_inf⟩ := TauCeti.PDE.exists_mem_eq_infConvOn
    (isCompact_closedBall c R) ⟨c, mem_closedBall_self hR.le⟩ hu_cont ε x₀
  have hdisp : ‖x₀ - y₀‖ ≤ rε :=
    TauCeti.PDE.norm_sub_le_sqrt_of_eq_infConvOn hε hM hx₀_cb hy₀_cb heq_inf
  have hy₀_ball : y₀ ∈ ball c R := by
    rw [mem_ball]
    have htri : dist y₀ c ≤ dist y₀ x₀ + dist x₀ c := dist_triangle y₀ x₀ c
    rw [dist_comm y₀ x₀, dist_eq_norm x₀ y₀] at htri
    linarith [mem_ball.mp hx₀]
  obtain ⟨heq_touch, δ₁, hδ₁, hle_touch⟩ := TauCeti.PDE.touchesFromBelow_iff.mp htouch
  obtain ⟨δ₂, hδ₂, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x₀ hx₀
  set ψ : EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ φ (z + (x₀ - y₀)) + (u y₀ - TauCeti.PDE.infConvOn (closedBall c R) u ε x₀)
  have hshift_eq : y₀ + (x₀ - y₀) = x₀ := by abel
  have hψ_c2 : ContDiffAt ℝ 2 ψ y₀ := by
    have hcomp : ContDiffAt ℝ 2 (fun z ↦ φ (z + (x₀ - y₀))) y₀ := by
      have hφ' : ContDiffAt ℝ 2 φ (y₀ + (x₀ - y₀)) := by rwa [hshift_eq]
      exact hφ'.comp y₀ (contDiffAt_id.add contDiffAt_const)
    exact hcomp.add contDiffAt_const
  have hM_low : ∀ z ∈ closedBall c R, -M ≤ u z := fun z hz ↦ (abs_le.mp (hM z hz)).1
  have hψ_touch : TauCeti.PDE.TouchesFromBelow (ball c R) u ψ y₀ := by
    rw [TauCeti.PDE.touchesFromBelow_iff]
    refine ⟨?_, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hnorm ↦ ?_⟩
    · simp only [ψ, hshift_eq, ← heq_touch]
      ring
    · set x := z + (x₀ - y₀)
      have hxx₀ : x - x₀ = z - y₀ := by simp only [x]; abel
      have hx_norm₁ : ‖x - x₀‖ < δ₁ := by
        rw [hxx₀]; exact lt_of_lt_of_le hnorm (min_le_left _ _)
      have hx_ball : x ∈ ball c (R - rε) := hball_sub <| by
        rw [mem_ball, dist_eq_norm, hxx₀]
        exact lt_of_lt_of_le hnorm (min_le_right _ _)
      have hφ_le := hle_touch hx_ball hx_norm₁
      have hinf_le := TauCeti.PDE.infConvOn_le_add_sq hε hM_low (x := x)
        (ball_subset_closedBall hz)
      have hxz : x - z = x₀ - y₀ := by simp only [x]; abel
      rw [hxz] at hinf_le
      simp only [ψ]
      linarith
  have hsup := hu hy₀_ball hψ_c2 hψ_touch
  have hhess : TauCeti.PDE.ellipticHessianMatrix ψ y₀ =
      TauCeti.PDE.ellipticHessianMatrix φ x₀ := by
    simp only [ψ, TauCeti.PDE.ellipticHessianMatrix_add_const,
      ellipticHessianMatrix_comp_add_right, hshift_eq]
  simpa only [pucciSuperOp_apply, Pi.zero_apply, hhess] using hsup

end InfConvolution

/-! ### Section 4: Global Convex Extension of Truncated Semiconvex Functions -/

section ConvexExtension

private lemma convexOn_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ℝ} (hC : 0 ≤ C) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (C / 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have h1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 + a * b * (‖x‖ - ‖y‖) ^ 2 =
        (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) := by ring
    rw [hab, one_mul] at h2
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ C / 2 by positivity)
  linarith

/-- Global convex extension of a ball-semiconvex function whose positive part vanishes on the
boundary sphere: if `0 ≤ C`, `v ≤ 0` on `sphere c R`, and `x ↦ v x + (C / 2) * ‖x‖ ^ 2` is convex
on `closedBall c R`, then extending `max (v x) 0` by `0` outside `ball c R` yields a function
whose sum with `(C / 2) * ‖x‖ ^ 2` is convex on all of `E`. -/
theorem convexOn_univ_zeroExt_posPart_add_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E} {R C : ℝ} (hC : 0 ≤ C) {v : E → ℝ}
    (hv_bdry : ∀ z ∈ sphere c R, v z ≤ 0)
    (hv_conv : ConvexOn ℝ (closedBall c R) (fun x ↦ v x + (C / 2) * ‖x‖ ^ 2)) :
    ConvexOn ℝ Set.univ
      (fun x ↦ Set.indicator (ball c R) (fun y ↦ max (v y) 0) x + (C / 2) * ‖x‖ ^ 2) := by
  classical
  have hind : (fun x ↦ Set.indicator (ball c R) (fun y ↦ max (v y) 0) x + (C / 2) * ‖x‖ ^ 2) =
      fun x ↦ (if x ∈ ball c R then max (v x) 0 else 0) + (C / 2) * ‖x‖ ^ 2 := by
    ext x; simp [Set.indicator]
  rw [hind]
  set q : E → ℝ := fun x ↦ (C / 2) * ‖x‖ ^ 2
  set w : E → ℝ := fun x ↦ if x ∈ ball c R then max (v x) 0 else 0
  set h : E → ℝ := fun x ↦ w x + q x
  have hq_conv : ConvexOn ℝ Set.univ q := convexOn_half_mul_norm_sq hC
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ by
    dsimp only [w]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hq_le_h : ∀ x, q x ≤ h x := fun x ↦ by
    dsimp only [h]; linarith [hw_nonneg x]
  have hh_eq_q : ∀ {x}, x ∉ ball c R → h x = q x := fun hx ↦ by
    simp only [h, w, hx, ↓reduceIte, zero_add]
  have hh_conv_cb : ConvexOn ℝ (closedBall c R) h := by
    have hsup := hv_conv.sup (hq_conv.subset (subset_univ _) (convex_closedBall c R))
    refine ⟨convex_closedBall c R, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have heq : ∀ z ∈ closedBall c R, h z = max (v z + q z) (q z) := fun z hz ↦ by
      by_cases hzb : z ∈ ball c R
      · simp only [h, w, hzb, ↓reduceIte]
        rw [← max_add_add_right, zero_add]
      · have hzs : z ∈ sphere c R := by
          rw [mem_sphere]
          exact le_antisymm (mem_closedBall.mp hz) (not_lt.mp (by rwa [mem_ball] at hzb))
        rw [hh_eq_q hzb, eq_comm, max_eq_right_iff]
        linarith [hv_bdry z hzs]
    rw [heq _ (convex_closedBall c R hx hy ha hb hab), heq x hx, heq y hy]
    exact hsup.2 hx hy ha hb hab
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z := a • x + b • y
  by_cases hz : z ∈ ball c R
  · set γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
    have hγ_cont : Continuous fun t ↦ dist (γ t) c :=
      ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)).dist continuous_const
    have hγ_b : γ b = z := by
      have ha' : 1 - b = a := by linarith
      simp only [γ, z, ha']
    have hγ_bound : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ ball c R →
        h (γ t) ≤ (1 - t) * h x + t * h y := fun t ht hnot ↦ by
      rw [hh_eq_q hnot]
      have hqt := hq_conv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2) ht.1 (by ring)
      simp only [smul_eq_mul] at hqt
      exact hqt.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hq_le_h x) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (hq_le_h y) ht.1))
    have hex₁ : ∃ u₁ ∈ Icc (0 : ℝ) b, γ u₁ ∈ closedBall c R ∧
        h (γ u₁) ≤ (1 - u₁) * h x + u₁ * h y := by
      by_cases hx : x ∈ closedBall c R
      · exact ⟨0, ⟨le_rfl, hb⟩, by simpa [γ] using hx, by simp [γ]⟩
      · have hdist_gt : R < dist (γ 0) c := by
          simpa [γ, mem_closedBall] using hx
        have hdist_lt : dist (γ b) c < R := by rwa [hγ_b, ← mem_ball]
        obtain ⟨u₁, hu₁, hdist₁⟩ := intermediate_value_Icc' hb hγ_cont.continuousOn
          ⟨hdist_lt.le, hdist_gt.le⟩
        dsimp only at hdist₁
        have hu₁_01 : u₁ ∈ Icc (0 : ℝ) 1 := ⟨hu₁.1, hu₁.2.trans (by linarith)⟩
        exact ⟨u₁, hu₁, mem_closedBall.mpr hdist₁.le,
          hγ_bound u₁ hu₁_01 (by rw [mem_ball, hdist₁]; exact lt_irrefl R)⟩
    have hex₂ : ∃ u₂ ∈ Icc b (1 : ℝ), γ u₂ ∈ closedBall c R ∧
        h (γ u₂) ≤ (1 - u₂) * h x + u₂ * h y := by
      by_cases hy : y ∈ closedBall c R
      · exact ⟨1, ⟨by linarith, le_rfl⟩, by simpa [γ] using hy, by simp [γ]⟩
      · have hdist_gt : R < dist (γ 1) c := by
          simpa [γ, mem_closedBall] using hy
        have hdist_lt : dist (γ b) c < R := by rwa [hγ_b, ← mem_ball]
        obtain ⟨u₂, hu₂, hdist₂⟩ := intermediate_value_Icc (show b ≤ 1 by linarith)
          hγ_cont.continuousOn ⟨hdist_lt.le, hdist_gt.le⟩
        dsimp only at hdist₂
        have hu₂_01 : u₂ ∈ Icc (0 : ℝ) 1 := ⟨hb.trans hu₂.1, hu₂.2⟩
        exact ⟨u₂, hu₂, mem_closedBall.mpr hdist₂.le,
          hγ_bound u₂ hu₂_01 (by rw [mem_ball, hdist₂]; exact lt_irrefl R)⟩
    obtain ⟨u₁, hu₁, hcb₁, hle₁⟩ := hex₁
    obtain ⟨u₂, hu₂, hcb₂, hle₂⟩ := hex₂
    rcases (hu₁.2.trans hu₂.1).eq_or_lt with h12 | h12
    · have hb1 : b = u₁ := le_antisymm (h12 ▸ hu₂.1) hu₁.2
      rw [← hγ_b, hb1]
      have ha' : a = 1 - u₁ := by linarith
      rw [ha']
      exact hle₁
    · set d := u₂ - u₁
      have hd : 0 < d := sub_pos.mpr h12
      set θ₁ := (u₂ - b) / d
      set θ₂ := (b - u₁) / d
      have hθ₁ : 0 ≤ θ₁ := div_nonneg (sub_nonneg.mpr hu₂.1) hd.le
      have hθ₂ : 0 ≤ θ₂ := div_nonneg (sub_nonneg.mpr hu₁.2) hd.le
      have hθ_sum : θ₁ + θ₂ = 1 := by
        simp only [θ₁, θ₂, d]; field_simp [hd.ne']; ring
      have hz_comb : θ₁ • γ u₁ + θ₂ • γ u₂ = z := by
        have h1 : θ₁ * (1 - u₁) + θ₂ * (1 - u₂) = a := by
          simp only [θ₁, θ₂, d]; field_simp [hd.ne']
          linear_combination (u₂ - u₁) * hab.symm
        have h2 : θ₁ * u₁ + θ₂ * u₂ = b := by
          simp only [θ₁, θ₂, d]; field_simp [hd.ne']; ring
        calc θ₁ • γ u₁ + θ₂ • γ u₂
            = (θ₁ * (1 - u₁) + θ₂ * (1 - u₂)) • x + (θ₁ * u₁ + θ₂ * u₂) • y := by
              simp only [γ, smul_add, smul_smul, add_smul]
              abel
          _ = z := by rw [h1, h2]
      have hconv_step := hh_conv_cb.2 hcb₁ hcb₂ hθ₁ hθ₂ hθ_sum
      simp only [smul_eq_mul, hz_comb] at hconv_step
      have hlin : θ₁ * ((1 - u₁) * h x + u₁ * h y) + θ₂ * ((1 - u₂) * h x + u₂ * h y) =
          a * h x + b * h y := by
        simp only [θ₁, θ₂, d]; field_simp [hd.ne']
        linear_combination (u₂ - u₁) * (h x) * hab.symm
      calc h z ≤ θ₁ * h (γ u₁) + θ₂ * h (γ u₂) := hconv_step
        _ ≤ θ₁ * ((1 - u₁) * h x + u₁ * h y) + θ₂ * ((1 - u₂) * h x + u₂ * h y) :=
          add_le_add (mul_le_mul_of_nonneg_left hle₁ hθ₁) (mul_le_mul_of_nonneg_left hle₂ hθ₂)
        _ = a * h x + b * h y := hlin
  · rw [hh_eq_q hz]
    have hqz := hq_conv.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hqz
    exact hqz.trans (add_le_add (mul_le_mul_of_nonneg_left (hq_le_h x) ha)
      (mul_le_mul_of_nonneg_left (hq_le_h y) hb))

end ConvexExtension

/-! ### Section 5: Viscosity ABP Measure Estimate for Semiconvex Pucci Subsolutions -/

section ViscosityABP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma contDiff_quadratic_and_ellipticHessianMatrix
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hT : T.IsSymmetric)
    (a : ℝ) (p x₀ : EuclideanSpace ℝ ι) :
    ContDiff ℝ 2 (fun y ↦ a + ⟪p, y - x₀⟫_ℝ + ⟪T (y - x₀), y - x₀⟫_ℝ / 2) ∧
      ∀ y, TauCeti.PDE.ellipticHessianMatrix
          (fun z ↦ a + ⟪p, z - x₀⟫_ℝ + ⟪T (z - x₀), z - x₀⟫_ℝ / 2) y =
        Matrix.of fun i j ↦ (T (EuclideanSpace.single j 1)).ofLp i := by
  set φ : EuclideanSpace ℝ ι → ℝ :=
    fun y ↦ a + ⟪p, y - x₀⟫_ℝ + ⟪T (y - x₀), y - x₀⟫_ℝ / 2
  have hc2 : ContDiff ℝ 2 φ := by
    have hsub : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ y - x₀) :=
      contDiff_id.sub contDiff_const
    have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ ⟪p, y - x₀⟫_ℝ) :=
      contDiff_const.inner ℝ hsub
    have hquad : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ ⟪T (y - x₀), y - x₀⟫_ℝ / 2) :=
      ((T.contDiff.comp hsub).inner ℝ hsub).div_const 2
    exact (contDiff_const.add hlin).add hquad
  have hfderiv : ∀ y, fderiv ℝ φ y = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
      (p + T (y - x₀)) := fun y ↦ by
    have hsub : HasFDerivAt (fun z ↦ z - x₀) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y :=
      (hasFDerivAt_id y).sub_const x₀
    have hlin : HasFDerivAt (fun z ↦ ⟪p, z - x₀⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) p) y := by
      have h := (innerSL ℝ p).hasFDerivAt.comp y hsub
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [InnerProductSpace.toDual_apply_apply]
    have hquad : HasFDerivAt (fun z ↦ ⟪T (z - x₀), z - x₀⟫_ℝ / 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (T (y - x₀))) y := by
      have h1 : HasFDerivAt (fun z ↦ T (z - x₀)) T y := by
        have hcomp := T.hasFDerivAt.comp y hsub
        rwa [ContinuousLinearMap.comp_id] at hcomp
      have h2 := (h1.inner ℝ hsub).const_mul (1 / 2 : ℝ)
      have hfun_q : (fun z ↦ (1 / 2 : ℝ) * ⟪T (z - x₀), z - x₀⟫_ℝ) =
          (fun z ↦ ⟪T (z - x₀), z - x₀⟫_ℝ / 2) := funext fun z ↦ by ring
      rw [hfun_q] at h2
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, InnerProductSpace.toDual_apply_apply]
      have hsym : ⟪T v, y - x₀⟫_ℝ = ⟪v, T (y - x₀)⟫_ℝ := hT v (y - x₀)
      rw [hsym, real_inner_comm v (T (y - x₀))]
      ring
    have htot : HasFDerivAt φ
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (p + T (y - x₀))) y := by
      have h := ((hasFDerivAt_const a y).add hlin).add hquad
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [InnerProductSpace.toDual_apply_apply]
    exact htot.fderiv
  refine ⟨hc2, fun y ↦ ?_⟩
  have h2 : HasFDerivAt (fderiv ℝ φ)
      ((innerSL ℝ (E := EuclideanSpace ℝ ι)).comp T) y := by
    have hfun : fderiv ℝ φ = fun z ↦
        innerSL ℝ (p - T x₀) + ((innerSL ℝ (E := EuclideanSpace ℝ ι)).comp T) z := by
      ext z v
      rw [hfderiv z]
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, map_sub]
      ring
    rw [hfun]
    have hadd := (hasFDerivAt_const (innerSL ℝ (p - T x₀)) y).add
      (((innerSL ℝ (E := EuclideanSpace ℝ ι)).comp T).hasFDerivAt (x := y))
    rwa [zero_add] at hadd
  ext i j
  rw [TauCeti.PDE.ellipticHessianMatrix_apply, h2.fderiv, Matrix.of_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hTs : ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ⟪EuclideanSpace.single i 1, T (EuclideanSpace.single j 1)⟫_ℝ :=
    hT (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [hTs]
  simpa using EuclideanSpace.inner_single_left i (1 : ℝ) (T (EuclideanSpace.single j 1))

private lemma isClosed_contactSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {w : E → ℝ} (hw : Continuous w) (c : E) (R r : ℝ) :
    IsClosed {x : E | ∃ p ∈ closedBall (0 : E) r,
      ∀ z ∈ ball c (2 * R), w z ≤ w x + ⟪p, z - x⟫_ℝ} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hux
  choose p hp_ball hp_le using hu
  obtain ⟨p₀, hp₀_ball, φ, hφ_mono, hpφ⟩ :=
    (isCompact_closedBall (0 : E) r).tendsto_subseq hp_ball
  refine ⟨p₀, hp₀_ball, fun z hz ↦ ?_⟩
  have hlim : Tendsto (fun n ↦ w (u (φ n)) + ⟪p (φ n), z - u (φ n)⟫_ℝ) atTop
      (𝓝 (w x + ⟪p₀, z - x⟫_ℝ)) :=
    (hw.continuousAt.tendsto.comp (hux.comp hφ_mono.tendsto_atTop)).add
      (hpφ.inner (tendsto_const_nhds.sub (hux.comp hφ_mono.tendsto_atTop)))
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hp_le (φ n) z hz)

private lemma hasGradientAt_of_contact_and_semiconvex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {w : E → ℝ} {c x p : E} {R C : ℝ} (hC : 0 ≤ C)
    (hh_conv : ConvexOn ℝ Set.univ (fun z ↦ w z + (C / 2) * ‖z‖ ^ 2))
    (hx : x ∈ ball c (2 * R)) (hcontact : ∀ z ∈ ball c (2 * R), w z ≤ w x + ⟪p, z - x⟫_ℝ) :
    HasGradientAt w p x ∧
      HasGradientAt (fun z ↦ w z + (C / 2) * ‖z‖ ^ 2) (p + C • x) x := by
  obtain ⟨q, hq⟩ := hh_conv.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  have hlow : ∀ z : E, w x + ⟪q - C • x, z - x⟫_ℝ - (C / 2) * ‖z - x‖ ^ 2 ≤ w z := fun z ↦ by
    have hqz := hq z (mem_univ z)
    have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, z - x⟫_ℝ + ‖z - x‖ ^ 2 := by
      conv_lhs => rw [show z = x + (z - x) by abel]
      rw [norm_add_sq_real]
    rw [real_inner_comm q (z - x), hsq] at hqz
    rw [inner_sub_left, real_inner_smul_left]
    linarith
  have hqp : q - C • x = p := by
    have hineq : ∀ u : E, ⟪q - C • x - p, u⟫_ℝ ≤ 0 := fun u ↦ by
      have hlim : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝[>] 0) (𝓝 x) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
          (by simp)).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪q - C • x - p, u⟫_ℝ ≤ (C / 2) * t * ‖u‖ ^ 2 := by
        filter_upwards [self_mem_nhdsWithin, hlim.eventually (isOpen_ball.mem_nhds hx)]
          with t ht htb
        have ht0 : 0 < t := ht
        have hl := hlow (x + t • u)
        have hu := hcontact (x + t • u) htb
        simp only [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht0, mul_pow] at hl hu
        rw [inner_sub_left]
        exact le_of_mul_le_mul_left (by nlinarith) ht0
      have hcont : Continuous (fun t : ℝ ↦ (C / 2) * t * ‖u‖ ^ 2) := by fun_prop
      have hzero : Tendsto (fun t : ℝ ↦ (C / 2) * t * ‖u‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto hzero hev
    have h0 := hineq (q - C • x - p)
    rw [real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (q - C • x - p)]))
  have hw_grad : HasGradientAt w p x := by
    rw [hasGradientAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [isOpen_ball.mem_nhds hx,
      ball_mem_nhds x (show 0 < ε / (C + 1) by positivity)] with z hzb hzd
    rw [Real.norm_eq_abs, abs_le]
    have hl := hlow z
    rw [hqp] at hl
    have hu := hcontact z hzb
    have hnorm : ‖z - x‖ < ε / (C + 1) := by simpa [mem_ball, dist_eq_norm] using hzd
    have hC_le : (C / 2) * ‖z - x‖ ≤ ε := by
      have h1 : (C / 2) * ‖z - x‖ ≤ (C + 1) * (ε / (C + 1)) := by
        nlinarith [norm_nonneg (z - x)]
      have h2 : (C + 1) * (ε / (C + 1)) = ε := mul_div_cancel₀ ε (by positivity)
      linarith
    exact ⟨by nlinarith [norm_nonneg (z - x)], by nlinarith [norm_nonneg (z - x)]⟩
  have hquad_grad : HasGradientAt (fun z : E ↦ (C / 2) * ‖z‖ ^ 2) (C • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (C / 2)
    have hfun : (fun z : E ↦ (C / 2) * ⟪id z, id z⟫_ℝ) = (fun z : E ↦ (C / 2) * ‖z‖ ^ 2) :=
      funext fun z ↦ congrArg ((C / 2) * ·) (real_inner_self_eq_norm_sq z)
    rw [hfun] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, id_eq]
    rw [real_inner_comm x v]
    ring
  refine ⟨hw_grad, hasGradientAt_iff_hasFDerivAt.mpr ?_⟩
  rw [map_add]
  exact hw_grad.hasFDerivAt.fun_add hquad_grad.hasFDerivAt

private lemma lipschitzOnWith_gradient_contactSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {w : E → ℝ} {c : E} {R C r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hh_conv : ConvexOn ℝ Set.univ (fun z ↦ w z + (C / 2) * ‖z‖ ^ 2))
    {S : Set E}
    (hS_ball : ∀ x ∈ S, x ∈ ball c R)
    (hS_norm : ∀ x ∈ S, ‖∇ w x‖ ≤ r)
    (hS_grad : ∀ x ∈ S, DifferentiableAt ℝ (fun z ↦ w z + (C / 2) * ‖z‖ ^ 2) x ∧
      ∇ (fun z ↦ w z + (C / 2) * ‖z‖ ^ 2) x = ∇ w x + C • x)
    (hS_contact : ∀ x ∈ S, ∀ z ∈ ball c (2 * R), w z ≤ w x + ⟪∇ w x, z - x⟫_ℝ) :
    LipschitzOnWith (max C (2 * r / R + 1)).toNNReal (∇ w) S := by
  set C' := max C (2 * r / R + 1)
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hC_le : C ≤ C' := le_max_left _ _
  have h2r_lt : 2 * r < C' * R := by
    have h1 : 2 * r / R < C' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rwa [div_lt_iff₀ hR] at h1
  have hsub_ineq : ∀ x ∈ S, ∀ z : E,
      w x + ⟪∇ w x, z - x⟫_ℝ - (C / 2) * ‖z - x‖ ^ 2 ≤ w z := fun x hx z ↦ by
    have hsub := hh_conv.inner_gradient_sub_le (hS_grad x hx).1 z
    rw [(hS_grad x hx).2] at hsub
    have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, z - x⟫_ℝ + ‖z - x‖ ^ 2 := by
      conv_lhs => rw [show z = x + (z - x) by abel]
      rw [norm_add_sq_real]
    rw [inner_add_left, real_inner_smul_left, hsq] at hsub
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [Real.coe_toNNReal _ hC'_pos.le, dist_eq_norm, dist_eq_norm]
  set p₁ := ∇ w x₁
  set p₂ := ∇ w x₂
  set u := C'⁻¹ • (p₁ - p₂)
  have hp_diff : ‖p₁ - p₂‖ ≤ 2 * r := by
    calc ‖p₁ - p₂‖ ≤ ‖p₁‖ + ‖p₂‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith [hS_norm x₁ hx₁, hS_norm x₂ hx₂]
  have hu_norm : ‖u‖ < R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC'_pos)]
    calc C'⁻¹ * ‖p₁ - p₂‖ ≤ C'⁻¹ * (2 * r) :=
          mul_le_mul_of_nonneg_left hp_diff (inv_nonneg.mpr hC'_pos.le)
      _ < C'⁻¹ * (C' * R) := mul_lt_mul_of_pos_left h2r_lt (inv_pos.mpr hC'_pos)
      _ = R := inv_mul_cancel_left₀ hC'_pos.ne' R
  have hz₁ : x₁ + u ∈ ball c (2 * R) := by
    rw [mem_ball, dist_eq_norm]
    calc ‖x₁ + u - c‖ = ‖(x₁ - c) + u‖ := by abel_nf
      _ ≤ ‖x₁ - c‖ + ‖u‖ := norm_add_le _ _
      _ < R + R := add_lt_add (by simpa [mem_ball, dist_eq_norm] using hS_ball x₁ hx₁) hu_norm
      _ = 2 * R := by ring
  have hz₂ : x₂ - u ∈ ball c (2 * R) := by
    rw [mem_ball, dist_eq_norm]
    calc ‖x₂ - u - c‖ = ‖(x₂ - c) - u‖ := by abel_nf
      _ ≤ ‖x₂ - c‖ + ‖u‖ := norm_sub_le _ _
      _ < R + R := add_lt_add (by simpa [mem_ball, dist_eq_norm] using hS_ball x₂ hx₂) hu_norm
      _ = 2 * R := by ring
  have h1 := (hsub_ineq x₁ hx₁ (x₁ + u)).trans (hS_contact x₂ hx₂ (x₁ + u) hz₁)
  have h2 := (hsub_ineq x₂ hx₂ (x₂ - u)).trans (hS_contact x₁ hx₁ (x₂ - u) hz₂)
  rw [add_sub_cancel_left] at h1
  rw [sub_sub_cancel_left, norm_neg, inner_neg_right] at h2
  have hinner₁ : ⟪p₂, x₁ + u - x₂⟫_ℝ = ⟪p₂, x₁ - x₂⟫_ℝ + ⟪p₂, u⟫_ℝ := by
    rw [show x₁ + u - x₂ = (x₁ - x₂) + u by abel, inner_add_right]
  have hinner₂ : ⟪p₁, x₂ - u - x₁⟫_ℝ = -⟪p₁, x₁ - x₂⟫_ℝ - ⟪p₁, u⟫_ℝ := by
    rw [show x₂ - u - x₁ = -(x₁ - x₂) - u by abel, inner_sub_right, inner_neg_right]
  rw [hinner₁] at h1
  rw [hinner₂] at h2
  have hcomb : 2 * ⟪p₁ - p₂, u⟫_ℝ + ⟪p₁ - p₂, x₁ - x₂⟫_ℝ ≤ C' * ‖u‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_left]
    have hCu : C * ‖u‖ ^ 2 ≤ C' * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
    linarith
  have hu_inner : ⟪p₁ - p₂, u⟫_ℝ = C'⁻¹ * ‖p₁ - p₂‖ ^ 2 := by
    simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hu_sq : C' * ‖u‖ ^ 2 = C'⁻¹ * ‖p₁ - p₂‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC'_pos), mul_pow]
    field_simp [hC'_pos.ne']
  rw [hu_inner, hu_sq] at hcomb
  have hcs : -⟪p₁ - p₂, x₁ - x₂⟫_ℝ ≤ ‖p₁ - p₂‖ * ‖x₁ - x₂‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hsq_bound : ‖p₁ - p₂‖ ^ 2 ≤ C' * ‖p₁ - p₂‖ * ‖x₁ - x₂‖ := by
    have hmul := mul_le_mul_of_nonneg_left (show C'⁻¹ * ‖p₁ - p₂‖ ^ 2 ≤
      ‖p₁ - p₂‖ * ‖x₁ - x₂‖ by linarith) hC'_pos.le
    rw [mul_inv_cancel_left₀ hC'_pos.ne'] at hmul
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (p₁ - p₂)) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left (by linarith) hpos

private lemma isPositive_neg_of_isLittleO_and_contact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E → ℝ} {x p : E} {B : E →L[ℝ] E} (hBsymm : B.IsSymmetric)
    (hcontact : ∀ᶠ z in 𝓝 x, w z ≤ w x + ⟪p, z - x⟫_ℝ)
    (hlittleO : (fun z ↦ w z - w x - ⟪p, z - x⟫_ℝ - ⟪B (z - x), z - x⟫_ℝ / 2)
      =o[𝓝 x] (fun z ↦ ‖z - x‖ ^ 2)) :
    (-B.toLinearMap).IsPositive := by
  have hle0 : ∀ u : E, ⟪B u, u⟫_ℝ ≤ 0 := fun u ↦ by
    have hfor_eta : ∀ η > 0, ⟪B u, u⟫_ℝ ≤ 2 * η * ‖u‖ ^ 2 := fun η hη ↦ by
      have hray : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝[>] 0) (𝓝 x) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
          (by simp)).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪B u, u⟫_ℝ / 2 ≤ η * ‖u‖ ^ 2 := by
        filter_upwards [self_mem_nhdsWithin, hray.eventually hcontact,
          hray.eventually (hlittleO.bound hη)] with t ht hct hlo
        have ht0 : 0 < t := ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg ‖x + t • u - x‖)] at hlo
        have h1 := (abs_le.mp hlo).1
        simp only [add_sub_cancel_left, real_inner_smul_right, map_smul, real_inner_smul_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at h1 hct
        exact le_of_mul_le_mul_left (by nlinarith) (sq_pos_of_pos ht0)
      obtain ⟨_, ht⟩ := hev.exists
      linarith
    by_contra hgt
    push Not at hgt
    by_cases hu : u = 0
    · simp [hu] at hgt
    · have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      have hcontra := hfor_eta (⟪B u, u⟫_ℝ / (4 * ‖u‖ ^ 2)) (by positivity)
      have hmul : 2 * (⟪B u, u⟫_ℝ / (4 * ‖u‖ ^ 2)) * ‖u‖ ^ 2 = ⟪B u, u⟫_ℝ / 2 := by
        field_simp [hu2.ne']; ring
      linarith
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, inner_neg_left, inner_neg_right,
      neg_inj]
    exact hBsymm u v
  · simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, inner_neg_left,
      RCLike.re_to_real, Left.nonneg_neg_iff]
    exact hle0 u

private lemma abs_det_le_of_pucciSub_and_taylor
    {lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ ι)} {v w g : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} {B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hxΩ : x ∈ Ω)
    (hgx : 0 ≤ g x) (hwv : ∀ y ∈ Ω, w y = v y) (hBneg : (-B.toLinearMap).IsPositive)
    (hsub : TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω
      (pucciSubOp lam Lam (fun z ↦ -g z)) v)
    (hlittleO : (fun z ↦ w z - w x - ⟪∇ w x, z - x⟫_ℝ - ⟪B (z - x), z - x⟫_ℝ / 2)
      =o[𝓝 x] (fun z ↦ ‖z - x‖ ^ 2)) :
    |B.det| ≤ (g x / (Fintype.card ι * lam)) ^ Fintype.card ι := by
  have hBsymm : B.IsSymmetric := fun u v ↦ by
    have h := hBneg.isSymmetric u v
    simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, inner_neg_left, inner_neg_right,
      neg_inj] at h
    exact h
  set M_B : Matrix ι ι ℝ := Matrix.of fun i j ↦ (B (EuclideanSpace.single j 1)).ofLp i
  have hpucci_eta : ∀ η : ℝ, 0 < η → -g x ≤ TauCeti.PDE.pucciMax lam Lam (M_B + η • 1) :=
    fun η hη ↦ by
    set T := B + η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)
    have hTsymm : T.IsSymmetric := by
      intro u v
      simp only [T, ContinuousLinearMap.coe_coe, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      have hBuv : ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := hBsymm u v
      rw [hBuv]
    set φ : EuclideanSpace ℝ ι → ℝ :=
      fun y ↦ v x + ⟪∇ w x, y - x⟫_ℝ + ⟪T (y - x), y - x⟫_ℝ / 2
    obtain ⟨hφ_c2, hφ_hess⟩ :=
      contDiff_quadratic_and_ellipticHessianMatrix T hTsymm (v x) (∇ w x) x
    have htouch : TauCeti.PDE.TouchesFromAbove Ω v φ x := by
      rw [TauCeti.PDE.touchesFromAbove_iff]
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hlittleO.bound (half_pos hη))
      refine ⟨by simp [φ], δ, hδ, fun y hy hnorm ↦ ?_⟩
      have hlo := hball (by rwa [dist_eq_norm])
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖)] at hlo
      have hupper := (abs_le.mp hlo).2
      rw [hwv y hy, hwv x hxΩ] at hupper
      have hTquad : ⟪T (y - x), y - x⟫_ℝ = ⟪B (y - x), y - x⟫_ℝ + η * ‖y - x‖ ^ 2 := by
        rw [show T (y - x) = B (y - x) + η • (y - x) by simp [T], inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [φ, hTquad]
      linarith
    have hvisc := (TauCeti.PDE.isEllipticViscositySubsolutionOn_iff.mp hsub) hxΩ hφ_c2.contDiffAt
      htouch
    have hhess_eq : TauCeti.PDE.ellipticHessianMatrix φ x = M_B + η • 1 := by
      rw [hφ_hess x]
      ext i j
      simp only [M_B, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        T, add_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply]
      simp
    rw [pucciSubOp_apply, hhess_eq] at hvisc
    linarith
  have hpucci_lim : -g x ≤ TauCeti.PDE.pucciMax lam Lam M_B := by
    have hcont : Continuous (fun η : ℝ ↦ TauCeti.PDE.pucciMax lam Lam (M_B + η • 1)) :=
      (PaperLib.FullyNonlinearElliptic.continuous_pucciMax lam Lam).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have htend : Tendsto (fun η : ℝ ↦ TauCeti.PDE.pucciMax lam Lam (M_B + η • 1)) (𝓝[>] 0)
        (𝓝 (TauCeti.PDE.pucciMax lam Lam M_B)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin fun η hη ↦ hpucci_eta η hη)
  have hMB_symm : M_B.IsSymm := by
    ext i j
    simp only [M_B, transpose_apply, Matrix.of_apply]
    have h1 : (B (EuclideanSpace.single j 1)).ofLp i =
        ⟪EuclideanSpace.single i 1, B (EuclideanSpace.single j 1)⟫_ℝ := by
      simpa using (EuclideanSpace.inner_single_left i (1 : ℝ)
        (B (EuclideanSpace.single j 1))).symm
    have h2 : (B (EuclideanSpace.single i 1)).ofLp j =
        ⟪EuclideanSpace.single j 1, B (EuclideanSpace.single i 1)⟫_ℝ := by
      simpa using (EuclideanSpace.inner_single_left j (1 : ℝ)
        (B (EuclideanSpace.single i 1))).symm
    have hB_ij : ⟪B (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        ⟪EuclideanSpace.single i 1, B (EuclideanSpace.single j 1)⟫_ℝ :=
      hBsymm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [h1, h2, real_inner_comm, hB_ij]
  have hMB_le0 : TauCeti.PDE.coefficientSymmetricPart M_B ≤ 0 := by
    rw [TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hMB_symm, Matrix.le_iff, zero_sub]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr hMB_symm.neg) fun u ↦ ?_
    set eu : EuclideanSpace ℝ ι := WithLp.toLp 2 u
    have hBeu : (B eu).ofLp = M_B *ᵥ u := by
      have heu_sum : eu = ∑ j : ι, u j • EuclideanSpace.single j (1 : ℝ) := by
        ext k
        simp only [eu, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        simp
      ext i
      conv_lhs => rw [heu_sum, map_sum]
      simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mulVec, dotProduct, M_B, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hpos := hBneg.inner_nonneg_left eu
    simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, inner_neg_left] at hpos
    have hdot : u ⬝ᵥ (-M_B *ᵥ u) = -⟪B eu, eu⟫_ℝ := by
      rw [neg_mulVec, dotProduct_neg, ← hBeu, EuclideanSpace.inner_eq_star_dotProduct]
      simp [eu]
    simpa [star_trivial, hdot] using hpos
  have htr := (TauCeti.PDE.pucciMax_le_mul_trace_and_nonpos_of_nonpos hlam.le hlamLam hMB_le0).1
  have hsum_eq : ∑ i, ∑ j, (lam • (1 : Matrix ι ι ℝ)) i j *
      (B.toLinearMap (EuclideanSpace.single j 1)) i = lam * M_B.trace := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, M_B, Matrix.diag_apply,
      Matrix.of_apply, ContinuousLinearMap.coe_coe]
  have hA_pd : (lam • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  have habs := TauCeti.PDE.abs_det_le_negPart_div_card_pow_div_det hBneg hA_pd
    (c := -g x) (by rw [hsum_eq]; exact hpucci_lim.trans htr)
  have hnegPart : (-g x)⁻ = g x := by
    rw [negPart_def, neg_neg, max_eq_left hgx]
  have hdetA : (lam • (1 : Matrix ι ι ℝ)).det = lam ^ Fintype.card ι := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
  rw [hnegPart, hdetA, ← div_pow, div_div] at habs
  exact habs

/-- **Viscosity Aleksandrov–Bakelman–Pucci measure estimate** for a semiconvex Pucci viscosity
subsolution: if `0 < lam ≤ Lam`, `0 < R`, `0 ≤ C`, `v ≤ 0` on `sphere c R`,
`x ↦ v x + (C / 2) * ‖x‖ ^ 2` is convex on `closedBall c R`, `0 ≤ g` on `ball c R`, and `v` is a
viscosity subsolution of `pucciSubOp lam Lam (-g)` on `{x ∈ ball c R | 0 < v x}`, then for every
`x₀ ∈ ball c R` with `0 < v x₀`,
`volume (ball 0 (v x₀ / (4 * R))) ≤ ∫⁻ x in {x ∈ ball c R | 0 < v x}, ((g x) / (n * lam)) ^ n`. -/
theorem volume_ball_le_setLIntegral_semiconvex_pucciSub
    {lam Lam R C : ℝ} {c x₀ : EuclideanSpace ℝ ι} {v g : EuclideanSpace ℝ ι → ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hR : 0 < R) (hC : 0 ≤ C)
    (hv_bdry : ∀ z ∈ sphere c R, v z ≤ 0)
    (hv_conv : ConvexOn ℝ (closedBall c R) (fun x ↦ v x + (C / 2) * ‖x‖ ^ 2))
    (hg : ∀ x ∈ ball c R, 0 ≤ g x)
    (hsub : TauCeti.PDE.IsEllipticViscositySubsolutionOn {x ∈ ball c R | 0 < v x}
      (pucciSubOp lam Lam (fun x ↦ -g x)) v)
    (hx₀ : x₀ ∈ ball c R) (hvx₀ : 0 < v x₀) :
    volume (ball (0 : EuclideanSpace ℝ ι) (v x₀ / (4 * R))) ≤
      ∫⁻ x in {x ∈ ball c R | 0 < v x},
        ENNReal.ofReal ((g x / (Fintype.card ι * lam)) ^ Fintype.card ι) := by
  classical
  let E := EuclideanSpace ℝ ι
  set w : E → ℝ := fun x ↦ if x ∈ ball c R then max (v x) 0 else 0
  set h : E → ℝ := fun x ↦ w x + (C / 2) * ‖x‖ ^ 2
  set f : E → EReal := fun x ↦ (h x : EReal)
  set Ω_pos : Set E := {x ∈ ball c R | 0 < v x}
  set r_p : ℝ := v x₀ / (4 * R)
  have hr_p : 0 < r_p := div_pos hvx₀ (by positivity)
  have hh_conv : ConvexOn ℝ Set.univ h := by
    have h1 := convexOn_univ_zeroExt_posPart_add_sq hC hv_bdry hv_conv
    convert h1 using 1
    ext x; simp [h, w, Set.indicator]
  have hh_cont : Continuous h := hh_conv.locallyLipschitz.continuous
  have hw_cont : Continuous w := by
    have hq_cont : Continuous (fun x : E ↦ (C / 2) * ‖x‖ ^ 2) := by fun_prop
    convert hh_cont.sub hq_cont using 1
    ext x; simp [h]
  have hwv : ∀ y ∈ Ω_pos, w y = v y := fun y hy ↦ by
    simp only [w, hy.1, ↓reduceIte, max_eq_left hy.2.le]
  have hΩ_pos_open : IsOpen Ω_pos := by
    have heq : Ω_pos = ball c R ∩ w ⁻¹' Ioi 0 := by
      ext x
      simp only [Ω_pos, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, w]
      constructor
      · rintro ⟨hxb, hxv⟩; exact ⟨hxb, by simpa [hxb] using hxv⟩
      · rintro ⟨hxb, hxw⟩
        simp only [hxb, ↓reduceIte, lt_max_iff, lt_self_iff_false, or_false] at hxw
        exact ⟨hxb, hxw⟩
    rw [heq]
    exact isOpen_ball.inter (isOpen_Ioi.preimage hw_cont)
  set K_contact : Set E :=
    {x : E | ∃ p ∈ closedBall (0 : E) r_p, ∀ z ∈ ball c (2 * R), w z ≤ w x + ⟪p, z - x⟫_ℝ}
  set S : Set E := Ω_pos ∩ K_contact
  have hS_meas : MeasurableSet S :=
    hΩ_pos_open.measurableSet.inter (isClosed_contactSet hw_cont c R r_p).measurableSet
  have hS_props : ∀ x ∈ S, HasGradientAt w (∇ w x) x ∧
      HasGradientAt h (∇ w x + C • x) x ∧ ‖∇ w x‖ ≤ r_p ∧
      ∀ z ∈ ball c (2 * R), w z ≤ w x + ⟪∇ w x, z - x⟫_ℝ := fun x hx ↦ by
    obtain ⟨p, hp_ball, hp_le⟩ := hx.2
    have hx_2R : x ∈ ball c (2 * R) := ball_subset_ball (by linarith) hx.1.1
    obtain ⟨hw_g, hh_g⟩ := hasGradientAt_of_contact_and_semiconvex hC hh_conv hx_2R hp_le
    have hgp : p = ∇ w x := hw_g.gradient.symm
    rw [hgp] at hw_g hh_g hp_ball hp_le
    exact ⟨hw_g, hh_g, mem_closedBall_zero_iff.mp hp_ball, hp_le⟩
  have hball_sub : ball (0 : E) r_p ⊆ ∇ w '' S := fun p hp ↦ by
    have hcont_p : ContinuousOn (fun z : E ↦ w z - ⟪p, z⟫_ℝ) (closedBall c (2 * R)) :=
      (hw_cont.sub (innerSL ℝ p).continuous).continuousOn
    obtain ⟨y, hy_cb, hymax⟩ := (isCompact_closedBall c (2 * R)).exists_isMaxOn
      ⟨c, mem_closedBall_self (by positivity)⟩ hcont_p
    have hx₀_cb : x₀ ∈ closedBall c (2 * R) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hx₀)
    have hle_x₀ : w x₀ - ⟪p, x₀⟫_ℝ ≤ w y - ⟪p, y⟫_ℝ := hymax hx₀_cb
    have hdist : ‖x₀ - y‖ ≤ 3 * R := by
      have h1 : ‖x₀ - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx₀
      have h2 : ‖y - c‖ ≤ 2 * R := by simpa [mem_closedBall, dist_eq_norm] using hy_cb
      calc ‖x₀ - y‖ = ‖(x₀ - c) - (y - c)‖ := by abel_nf
        _ ≤ ‖x₀ - c‖ + ‖y - c‖ := norm_sub_le _ _
        _ ≤ 3 * R := by linarith
    have hp_lt : ‖p‖ < r_p := by simpa [mem_ball, dist_zero_right] using hp
    have hinner_lt : ⟪p, x₀ - y⟫_ℝ < (3 / 4 : ℝ) * v x₀ := by
      calc ⟪p, x₀ - y⟫_ℝ ≤ ‖p‖ * ‖x₀ - y‖ := real_inner_le_norm _ _
        _ ≤ ‖p‖ * (3 * R) := mul_le_mul_of_nonneg_left hdist (norm_nonneg p)
        _ < r_p * (3 * R) := mul_lt_mul_of_pos_right hp_lt (by positivity)
        _ = (3 / 4 : ℝ) * v x₀ := by simp only [r_p]; field_simp [hR.ne']
    have hwy_pos : 0 < w y := by
      have hwx₀ : w x₀ = v x₀ := hwv x₀ ⟨hx₀, hvx₀⟩
      have hsub_inner : ⟪p, x₀⟫_ℝ - ⟪p, y⟫_ℝ = ⟪p, x₀ - y⟫_ℝ := (inner_sub_right p x₀ y).symm
      linarith
    have hy_Ω : y ∈ Ω_pos := by
      by_cases hyb : y ∈ ball c R
      · simp only [w, hyb, ↓reduceIte, lt_max_iff, lt_self_iff_false, or_false] at hwy_pos
        exact ⟨hyb, hwy_pos⟩
      · simp only [w, hyb, ↓reduceIte] at hwy_pos
        exact absurd hwy_pos (lt_irrefl 0)
    have hy_contact : ∀ z ∈ ball c (2 * R), w z ≤ w y + ⟪p, z - y⟫_ℝ := fun z hz ↦ by
      have hm : w z - ⟪p, z⟫_ℝ ≤ w y - ⟪p, y⟫_ℝ := hymax (ball_subset_closedBall hz)
      rw [inner_sub_right]
      linarith
    have hyS : y ∈ S := ⟨hy_Ω, p, ball_subset_closedBall hp, hy_contact⟩
    have hy_grad : ∇ w y = p :=
      (hasGradientAt_of_contact_and_semiconvex hC hh_conv
        (ball_subset_ball (by linarith) hy_Ω.1) hy_contact).1.gradient
    exact ⟨y, hyS, hy_grad⟩
  have hlip : LipschitzOnWith (max C (2 * r_p / R + 1)).toNNReal (∇ w) S :=
    lipschitzOnWith_gradient_contactSet hR hr_p hh_conv
      (fun x hx ↦ hx.1.1) (fun x hx ↦ (hS_props x hx).2.2.1)
      (fun x hx ↦ ⟨(hS_props x hx).2.1.differentiableAt, (hS_props x hx).2.1.gradient⟩)
      (fun x hx ↦ (hS_props x hx).2.2.2)
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
    convert hh_conv.convex_epigraph using 1
    ext ⟨x, t⟩
    simp [f, EReal.coe_le_coe_iff]
  have hf_bot : ∀ x, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hf_toReal : (fun x' ↦ (f x').toReal) = h := funext fun _ ↦ EReal.toReal_coe _
  have hae := TauCeti.ae_existsUnique_isPositive_forall_mem_subdifferential_norm_sub_le
    (μ := volume) hf_conv hf_bot
  set P : E → Prop := fun x ↦ ∃! A : E →L[ℝ] E, A.IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
    ∀ y' ∈ TauCeti.subdifferential (innerₗ E) f x',
      ‖y' - ∇ (fun z ↦ (f z).toReal) x - A (x' - x)‖ ≤ ε * ‖x' - x‖
  have hP_ae : ∀ᵐ x ∂(volume : Measure E), P x := by
    filter_upwards [hae] with x hx
    exact hx (EReal.coe_ne_top _)
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null (ae_iff.mp hP_ae)
  set S₀ : Set E := S \ N
  have hS₀_meas : MeasurableSet S₀ := hS_meas.diff hN_meas
  have hSN_null : volume (∇ w '' (S ∩ N)) = 0 :=
    (hlip.mono inter_subset_left).addHaar_image_eq_zero volume volume le_rfl
      (measure_mono_null inter_subset_right hN_vol)
  let Aop : E → E →L[ℝ] E := fun x ↦ if hx : P x then hx.exists.choose else 0
  have hAop_spec : ∀ x ∈ S₀, (Aop x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
      ∀ y' ∈ TauCeti.subdifferential (innerₗ E) f x',
        ‖y' - ∇ (fun z ↦ (f z).toReal) x - Aop x (x' - x)‖ ≤ ε * ‖x' - x‖ := fun x hx ↦ by
    have hPx : P x := by
      by_contra hnot
      exact hx.2 (hN_sub hnot)
    simp only [Aop, hPx, ↓reduceDIte]
    exact hPx.exists.choose_spec
  set Bop : E → E →L[ℝ] E := fun x ↦ Aop x - C • ContinuousLinearMap.id ℝ E
  have hsubdiff_S₀ : ∀ x' ∈ S₀,
      ∇ (fun z ↦ (f z).toReal) x' ∈ TauCeti.subdifferential (innerₗ E) f x' := fun x' hx' ↦ by
    refine TauCeti.gradient_toReal_mem_subdifferential hf_conv hf_bot (EReal.coe_ne_top _) ?_
    rw [hf_toReal]
    exact (hS_props x' hx'.1).2.1.differentiableAt
  have hderiv_S₀ : ∀ x ∈ S₀, HasFDerivWithinAt (∇ w) (Bop x) S₀ x := fun x hx ↦ by
    have hh_fd : HasFDerivWithinAt (∇ h) (Aop x) S₀ x := by
      simpa only [hf_toReal] using
        TauCeti.hasFDerivWithinAt_gradient_toReal_of_forall_mem_subdifferential_norm_sub_le
          hsubdiff_S₀ (hAop_spec x hx).2
    have hCx_fd : HasFDerivWithinAt (fun z : E ↦ C • z)
        (C • ContinuousLinearMap.id ℝ E) S₀ x :=
      ((hasFDerivAt_id x).const_smul C).hasFDerivWithinAt
    refine (hh_fd.sub hCx_fd).congr (fun z hz ↦ ?_) ?_
    · simp only [Pi.sub_apply, (hS_props z hz.1).2.1.gradient, add_sub_cancel_right]
    · simp only [Pi.sub_apply, (hS_props x hx.1).2.1.gradient, add_sub_cancel_right]
  have hdet_S₀ : ∀ x ∈ S₀,
      |(Bop x).det| ≤ (g x / (Fintype.card ι * lam)) ^ Fintype.card ι := fun x hx ↦ by
    have hne_sub : ∀ᶠ x' in 𝓝 x, (TauCeti.subdifferential (innerₗ E) f x').Nonempty :=
      TauCeti.eventually_nonempty_subdifferential hf_conv hf_bot
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
    have hh_o := TauCeti.isLittleO_of_forall_mem_subdifferential_norm_sub_le
      hne_sub (hAop_spec x hx).2
    simp only [f, EReal.toReal_coe] at hh_o
    have hrem_eq : ∀ z : E,
        w z - w x - ⟪∇ w x, z - x⟫_ℝ - ⟪Bop x (z - x), z - x⟫_ℝ / 2 =
          h z - h x - ⟪∇ h x, z - x⟫_ℝ - ⟪Aop x (z - x), z - x⟫_ℝ / 2 := fun z ↦ by
      have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, z - x⟫_ℝ + ‖z - x‖ ^ 2 := by
        conv_lhs => rw [show z = x + (z - x) by abel]
        rw [norm_add_sq_real]
      have hBval : ⟪Bop x (z - x), z - x⟫_ℝ = ⟪Aop x (z - x), z - x⟫_ℝ - C * ‖z - x‖ ^ 2 := by
        rw [show Bop x (z - x) = Aop x (z - x) - C • (z - x) by simp [Bop], inner_sub_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hgrad_h : ⟪∇ h x, z - x⟫_ℝ = ⟪∇ w x, z - x⟫_ℝ + C * ⟪x, z - x⟫_ℝ := by
        rw [(hS_props x hx.1).2.1.gradient, inner_add_left, real_inner_smul_left]
      simp only [h, hBval, hgrad_h, hsq]
      ring
    have hw_o : (fun z ↦ w z - w x - ⟪∇ w x, z - x⟫_ℝ - ⟪Bop x (z - x), z - x⟫_ℝ / 2)
        =o[𝓝 x] (fun z ↦ ‖z - x‖ ^ 2) :=
      hh_o.congr_left fun z ↦ (hrem_eq z).symm
    have hBsymm : (Bop x).IsSymmetric := by
      intro u₁ u₂
      simp only [Bop, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right]
      have hAuv : ⟪Aop x u₁, u₂⟫_ℝ = ⟪u₁, Aop x u₂⟫_ℝ := (hAop_spec x hx).1.isSymmetric u₁ u₂
      rw [hAuv]
    have hcontact_nhds : ∀ᶠ z in 𝓝 x, w z ≤ w x + ⟪∇ w x, z - x⟫_ℝ :=
      eventually_of_mem (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx.1.1.1))
        (hS_props x hx.1).2.2.2
    have hBneg : (-(Bop x).toLinearMap).IsPositive :=
      isPositive_neg_of_isLittleO_and_contact hBsymm hcontact_nhds hw_o
    exact abs_det_le_of_pucciSub_and_taylor hlam hlamLam hx.1.1 (hg x hx.1.1.1) hwv hBneg
      hsub hw_o
  calc volume (ball (0 : E) r_p)
      ≤ volume (∇ w '' S) := measure_mono hball_sub
    _ ≤ volume (∇ w '' S₀ ∪ ∇ w '' (S ∩ N)) := by
        refine measure_mono ?_
        rw [← Set.image_union]
        exact Set.image_mono fun x hx ↦ by
          by_cases hxN : x ∈ N
          · exact Or.inr ⟨hx, hxN⟩
          · exact Or.inl ⟨hx, hxN⟩
    _ ≤ volume (∇ w '' S₀) + volume (∇ w '' (S ∩ N)) := measure_union_le _ _
    _ = volume (∇ w '' S₀) := by rw [hSN_null, add_zero]
    _ ≤ ∫⁻ x in S₀, ENNReal.ofReal |(Bop x).det| :=
        addHaar_image_le_lintegral_abs_det_fderiv volume hS₀_meas hderiv_S₀
    _ ≤ ∫⁻ x in S₀, ENNReal.ofReal ((g x / (Fintype.card ι * lam)) ^ Fintype.card ι) :=
        setLIntegral_mono' hS₀_meas fun x hx ↦ ENNReal.ofReal_le_ofReal (hdet_S₀ x hx)
    _ ≤ ∫⁻ x in Ω_pos, ENNReal.ofReal ((g x / (Fintype.card ι * lam)) ^ Fintype.card ι) :=
        lintegral_mono_set (sdiff_subset.trans inter_subset_left)

end ViscosityABP

/-! ### Section 6: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma pucciMax_neg_two_one_fin2 :
    TauCeti.PDE.pucciMax (1 : ℝ) 2 ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = -4 := by
  have h1 : TauCeti.PDE.pucciMin (1 : ℝ) 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
    have hmem : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
        TauCeti.PDE.pucciAdmissibleSet (Fin 2) 1 2 :=
      TauCeti.PDE.smul_one_mem_pucciAdmissibleSet le_rfl (by norm_num)
    refine le_antisymm ?_ ?_
    · have hle := TauCeti.PDE.pucciMin_le_trace_mul hmem (1 : Matrix (Fin 2) (Fin 2) ℝ)
      simpa [Matrix.trace_one] using hle
    · obtain ⟨A, hA, hAtr⟩ :=
        TauCeti.PDE.exists_mem_pucciAdmissibleSet_trace_eq_pucciMin (ι := Fin 2)
          (by norm_num : (1 : ℝ) ≤ 2) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have hlo : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
        simpa using (TauCeti.PDE.mem_pucciAdmissibleSet_iff.mp hA).2.1
      have htr : 0 ≤ (A - 1).trace := (Matrix.le_iff.mp hlo).trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_one] at htr
      rw [mul_one] at hAtr
      norm_num at htr
      linarith
  rw [TauCeti.PDE.pucciMax_smul_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (-2 : ℝ) ≤ 0), h1]
  norm_num

private lemma quad_one_sub_norm_sq_hessian (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2) ∧
      TauCeti.PDE.ellipticHessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2) x =
        (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  set T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hTsymm : T.IsSymmetric := fun u v ↦ by
    simp [T, real_inner_smul_left, real_inner_smul_right]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2) =
      (fun y ↦ 1 + ⟪(0 : EuclideanSpace ℝ (Fin 2)), y - 0⟫_ℝ +
        ⟪T (y - 0), y - 0⟫_ℝ / 2) := by
    ext y
    simp only [T, sub_zero, inner_zero_left, add_zero, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [hfun]
  obtain ⟨hc2, hhess⟩ := contDiff_quadratic_and_ellipticHessianMatrix T hTsymm 1 0 0
  refine ⟨hc2, ?_⟩
  rw [hhess x]
  ext i j
  simp only [T, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul]
  simp

/-- **Positive non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)`, the concave paraboloid
`v(x) = 1 - ‖x‖²` satisfies every hypothesis of `volume_ball_le_setLIntegral_semiconvex_pucciSub`
with `λ = 1`, `Λ = 2`, `R = 1`, `C = 4`, `c = 0`, `x₀ = 0`, and `g ≡ 4`, yielding the explicit
measure bound `volume (ball 0 (1 / 4)) ≤ ∫⁻ x in {x ∈ ball 0 1 | 0 < 1 - ‖x‖²}, 4`. -/
theorem witness_semiconvex_pucciSub_fin2 :
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 4
    (∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, v z ≤ 0) ∧
    ConvexOn ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun x ↦ v x + (4 / 2) * ‖x‖ ^ 2) ∧
    TauCeti.PDE.IsEllipticViscositySubsolutionOn
      {x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 < v x}
      (pucciSubOp 1 2 (fun x ↦ -g x)) v ∧
    volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (v 0 / (4 * 1))) ≤
      ∫⁻ x in {x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 < v x},
        ENNReal.ofReal ((g x / (Fintype.card (Fin 2) * 1)) ^ Fintype.card (Fin 2)) := by
  set v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 4
  have hbdry : ∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, v z ≤ 0 := fun z hz ↦ by
    have hnorm : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
    simp [v, hnorm]
  have hconv : ConvexOn ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun x ↦ v x + (4 / 2) * ‖x‖ ^ 2) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ v x + (4 / 2) * ‖x‖ ^ 2) =
        (fun x ↦ 1 + (2 / 2 : ℝ) * ‖x‖ ^ 2) := by
      ext x; simp only [v]; ring
    rw [hfun]
    exact ((convexOn_const 1 convex_univ).add
      (convexOn_half_mul_norm_sq (by norm_num : (0 : ℝ) ≤ 2))).subset
      (subset_univ _) (convex_closedBall 0 1)
  have hΩ_open : IsOpen {x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 < v x} := by
    have hv_cont : Continuous v := by fun_prop
    exact isOpen_ball.inter (isOpen_Ioi.preimage hv_cont)
  have hsub : TauCeti.PDE.IsEllipticViscositySubsolutionOn
      {x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 < v x}
      (pucciSubOp 1 2 (fun x ↦ -g x)) v := by
    rw [TauCeti.PDE.isEllipticViscositySubsolutionOn_iff_classical hΩ_open
      (fun y _ r p M N hM hN hle ↦ by
        simp only [pucciSubOp_apply]
        have hmono := TauCeti.PDE.pucciMax_mono_of_le (lam := 1) (Lam := 2) (M := M) (N := N)
          zero_le_one (by norm_num)
          (by rwa [TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hM,
            TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hN])
        linarith)
      (fun y _ ↦ (quad_one_sub_norm_sq_hessian y).1.contDiffAt)]
    intro y _
    rw [pucciSubOp_apply, (quad_one_sub_norm_sq_hessian y).2, pucciMax_neg_two_one_fin2]
    norm_num [g]
  have habp := volume_ball_le_setLIntegral_semiconvex_pucciSub
    (lam := 1) (Lam := 2) (R := 1) (C := 4) (c := 0) (x₀ := 0) (v := v) (g := g)
    zero_lt_one (by norm_num) zero_lt_one (by norm_num) hbdry hconv
    (fun _ _ ↦ by norm_num [g]) hsub (by simp) (by simp [v])
  exact ⟨hbdry, hconv, hsub, habp⟩

/-- **Sharpness witness**: on `EuclideanSpace ℝ (Fin 2)`, `v(x) = 1 - ‖x‖²` is not a viscosity
subsolution of the homogeneous operator `pucciSubOp 1 2 0` on `{x ∈ ball 0 1 | 0 < 1 - ‖x‖²}`,
since `ℳ⁺_{1, 2}(D² v(0)) = ℳ⁺_{1, 2}(-2 I₂) = -4 < 0`. -/
theorem witness_not_pucciSub_zero_fin2 :
    ¬ TauCeti.PDE.IsEllipticViscositySubsolutionOn
        {x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 < 1 - ‖x‖ ^ 2}
        (pucciSubOp 1 2 0) (fun x ↦ 1 - ‖x‖ ^ 2) := by
  intro hsub
  have h := (TauCeti.PDE.isEllipticViscositySubsolutionOn_iff.mp hsub)
    (y₀ := 0) (by simp) (φ := fun x ↦ 1 - ‖x‖ ^ 2)
    (quad_one_sub_norm_sq_hessian 0).1.contDiffAt
    (TauCeti.PDE.touchesFromAbove_iff.mpr ⟨rfl, 1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩)
  rw [pucciSubOp_apply, Pi.zero_apply, (quad_one_sub_norm_sq_hessian 0).2,
    pucciMax_neg_two_one_fin2] at h
  norm_num at h

end Witnesses

end FullyNonlinearElliptic
