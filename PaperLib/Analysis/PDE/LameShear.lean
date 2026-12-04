/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.NitscheKorn

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PaperLib.Analysis.EllipticBoundarySystems.ElasticityInvariance
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Flattened Lamé Shear Tensor, Normal Acoustic Inverse, and Blended Coercivity

Constructs the flattened Hooke--Lamé bilinear form `PaperLib.Analysis.PDE.lameShearForm` and
four-index coefficient tensor `PaperLib.Analysis.PDE.lameShearCoeff` induced by a `C^k`
graph-flattening shear map `Φ(z) = (z', z_d + ψ(z'))`, establishes the explicit formula
`PaperLib.Analysis.PDE.lameShearCoeff_last_last` and closed-form normal acoustic inverse
`PaperLib.Analysis.PDE.lameAcousticInv`, proves frozen-coefficient Korn coercivity
`PaperLib.Analysis.PDE.lameShear_frozen_coercive` on both the upper half-space
`euclideanUpperHalfSpaceOpens d` and `⊤`, and constructs the globally coercive, globally
Lipschitz convex-blended tensor `PaperLib.Analysis.PDE.exists_lameBlendedCoeff` under standard
Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.shearProfileDeriv`: tangential partial derivatives `∂_j ψ(z')` extended
  by zero in the normal slot `j = d - 1`.
* `PaperLib.Analysis.PDE.shearJacEntry`: inverse-transpose Jacobian matrix entries `B_{j,m}(z)` of
  the graph-flattening shear map.
* `PaperLib.Analysis.PDE.lameShearForm`: pointwise flattened Hooke--Lamé bilinear form on gradient
  matrices.
* `PaperLib.Analysis.PDE.lameShearCoeff`: four-index flattened Hooke--Lamé coefficient tensor
  `A_{aα,bβ}(z)`.
* `PaperLib.Analysis.PDE.shearNormalVec`: normal covector `ν(z) = (-∇ψ(z'), 1)` of the sheared
  boundary.
* `PaperLib.Analysis.PDE.lameAcousticInv`: explicit closed-form inverse `M(z)⁻¹_{a,b}` of the
  normal acoustic block `A_{a,last,b,last}(z)`.

## Main results

* `PaperLib.Analysis.PDE.lameShearCoeff_symm`: symmetry `A_{aα,bβ}(z) = A_{bβ,aα}(z)`.
* `PaperLib.Analysis.PDE.lameShearCoeff_shift`: tangential translation equivariance of the
  flattened coefficients.
* `PaperLib.Analysis.PDE.lameShearForm_eq_sum_coeff`: bilinear expansion of `lameShearForm` in
  terms of `lameShearCoeff`.
* `PaperLib.Analysis.PDE.contDiff_lameShearCoeff`: `C^n` regularity of `lameShearCoeff` when `ψ`
  is `C^{n+1}`.
* `PaperLib.Analysis.PDE.one_le_norm_sq_shearNormalVec`: uniform unit lower bound
  `1 ≤ ‖shearNormalVec hd ψ z‖²`.
* `PaperLib.Analysis.PDE.lameShearCoeff_last_last`: explicit representation of the normal acoustic
  matrix `M(z)_{a,b} = μ ‖ν(z)‖² δ_{a,b} + (μ + λ) ν(z)_a ν(z)_b`.
* `PaperLib.Analysis.PDE.sum_lameAcousticInv_mul_coeff`: algebraic left-inverse identity
  `∑_b M(z)⁻¹_{a,b} M(z)_{b,c} = δ_{a,c}`.
* `PaperLib.Analysis.PDE.contDiff_lameAcousticInv`: `C^n` regularity of `lameAcousticInv` when `ψ`
  is `C^{n+1}`.
* `PaperLib.Analysis.PDE.fderiv_lameAcousticInv_last`: vanishing of the normal derivative of
  `lameAcousticInv`.
* `PaperLib.Analysis.PDE.lameShear_frozen_coercive`: frozen-coefficient Korn coercivity on the
  upper half-space and whole space.
* `PaperLib.Analysis.PDE.exists_lameBlendedCoeff`: existence of a symmetric, `C¹`, globally
  bounded, globally Lipschitz, globally coercive convex-blended elasticity tensor agreeing with
  `lameShearCoeff` on a ball around `0`.

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions II*, Comm. Pure Appl. Math.
  17 (1964), 35–92, doi:10.1002/cpa.3160170104.
* G. Duvaut, J.-L. Lions, *Inequalities in Mechanics and Physics*, Springer (1976),
  doi:10.1007/978-3-642-66165-5.
* H. C. Simpson, S. J. Spector, *On copositive matrices and strong ellipticity for isotropic
  elastic materials*, Arch. Ration. Mech. Anal. 84 (1983), 55–68, doi:10.1007/bf00251549.
* B. E. J. Dahlberg, C. E. Kenig, G. C. Verchota, *Boundary value problems for the systems of
  elastostatics in Lipschitz domains*, Duke Math. J. 57 (1988), 795–818,
  doi:10.1215/s0012-7094-88-05735-3.
* O. A. Oleinik, A. S. Shamaev, G. A. Yosifian, *Mathematical Problems in Elasticity and
  Homogenization*, Elsevier (1992), doi:10.1016/s0168-2024(08)x7009-2.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.PDE

/-! ### Flattened Lamé Shear Tensor, Acoustic Inverse, and Blended Global Coercivity -/

section LameShearTensor

/-- Tangential partial derivative `∂_j ψ(z')` (and `0` when `j = d - 1`). -/
def shearProfileDeriv {d : ℕ} (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  if h : j.val < d - 1 then
    fderiv ℝ ψ (tangentialCoord z) (EuclideanSpace.single ⟨j.val, h⟩ (1 : ℝ))
  else 0

/-- Unfolding identity for `shearProfileDeriv`. -/
theorem shearProfileDeriv_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    shearProfileDeriv ψ z j =
      if h : j.val < d - 1 then
        fderiv ℝ ψ (tangentialCoord z) (EuclideanSpace.single ⟨j.val, h⟩ (1 : ℝ))
      else 0 := by rfl

@[simp]
theorem shearProfileDeriv_last {d : ℕ} (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    shearProfileDeriv ψ z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 0 := by
  simp [shearProfileDeriv]

/-- Inverse-transpose Jacobian matrix entry `B_{j,m}(z)` of the shear map
`Φ(z) = (z', z_d + ψ(z'))`. -/
def shearJacEntry {d : ℕ} (hd : 0 < d) (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (j m : Fin d) : ℝ :=
  (if j = m then (1 : ℝ) else 0) -
    (if m = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then shearProfileDeriv ψ z j else 0)

/-- Unfolding identity for `shearJacEntry` in terms of `shearProfileDeriv`. -/
theorem shearJacEntry_def {d : ℕ} (hd : 0 < d) (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (j m : Fin d) :
    shearJacEntry hd ψ z j m =
      (if j = m then (1 : ℝ) else 0) -
        (if m = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then shearProfileDeriv ψ z j else 0) := by rfl

@[simp]
theorem shearJacEntry_last_row {d : ℕ} (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    shearJacEntry hd ψ z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ m =
      if (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d) = m then 1 else 0 := by
  simp [shearJacEntry, shearProfileDeriv_last hd]

/-- Pointwise flattened Hooke--Lamé bilinear form `a_ψ(z; G, H)` on gradient matrices
`G, H : Fin d → Fin d → ℝ` (`G a m = ∂_m u_a`). -/
def lameShearForm {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (G H : Fin d → Fin d → ℝ) : ℝ :=
  let P : (Fin d → Fin d → ℝ) → Fin d → Fin d → ℝ :=
    fun M a j ↦ ∑ m : Fin d, shearJacEntry hd ψ z j m * M a m
  let symE : (Fin d → Fin d → ℝ) → Fin d → Fin d → ℝ :=
    fun M a j ↦ (1 / 2 : ℝ) * (P M a j + P M j a)
  2 * μ * (∑ a : Fin d, ∑ j : Fin d, symE G a j * symE H a j) +
    lam * (∑ a : Fin d, P G a a) * (∑ a : Fin d, P H a a)

/-- Expanded unfolding identity for `lameShearForm` in terms of `shearJacEntry`. -/
theorem lameShearForm_def {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (G H : Fin d → Fin d → ℝ) :
    lameShearForm hd μ lam ψ z G H =
      2 * μ * (∑ a : Fin d, ∑ j : Fin d,
        ((1 / 2 : ℝ) *
          ((∑ m : Fin d, shearJacEntry hd ψ z j m * G a m) +
            (∑ m : Fin d, shearJacEntry hd ψ z a m * G j m))) *
        ((1 / 2 : ℝ) *
          ((∑ m : Fin d, shearJacEntry hd ψ z j m * H a m) +
            (∑ m : Fin d, shearJacEntry hd ψ z a m * H j m)))) +
      lam * (∑ a : Fin d, ∑ m : Fin d, shearJacEntry hd ψ z a m * G a m) *
        (∑ a : Fin d, ∑ m : Fin d, shearJacEntry hd ψ z a m * H a m) := by rfl

/-- Four-index coefficient tensor `A_{aα,bβ}(z)` of the flattened Hooke--Lamé bilinear form. -/
def lameShearCoeff {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (a α b β : Fin d) : ℝ :=
  lameShearForm hd μ lam ψ z
    (fun i m ↦ if i = a ∧ m = α then 1 else 0)
    (fun i m ↦ if i = b ∧ m = β then 1 else 0)

/-- Unfolding identity for `lameShearCoeff` in terms of `lameShearForm`. -/
theorem lameShearCoeff_def {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (a α b β : Fin d) :
    lameShearCoeff hd μ lam ψ z a α b β =
      lameShearForm hd μ lam ψ z
        (fun i m ↦ if i = a ∧ m = α then 1 else 0)
        (fun i m ↦ if i = b ∧ m = β then 1 else 0) := by rfl

/-- Symmetry of the flattened Lamé coefficient tensor: `A_{aα,bβ}(z) = A_{bβ,aα}(z)`. -/
theorem lameShearCoeff_symm {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (a α b β : Fin d) :
    lameShearCoeff hd μ lam ψ z a α b β = lameShearCoeff hd μ lam ψ z b β a α := by
  simp only [lameShearCoeff, lameShearForm]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · ring

/-- Translation equivariance of sheared Lamé coefficients: shifting the profile argument by
`tangentialCoord z₀` shifts the evaluation point by `z₀`. -/
theorem lameShearCoeff_shift {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z₀ y : EuclideanSpace ℝ (Fin d)) (a α b β : Fin d) :
    lameShearCoeff hd μ lam (fun y' ↦ ψ (y' + tangentialCoord z₀)) y a α b β =
      lameShearCoeff hd μ lam ψ (y + z₀) a α b β := by
  have hpd : ∀ γ : Fin d,
      shearProfileDeriv (fun y' ↦ ψ (y' + tangentialCoord z₀)) y γ =
        shearProfileDeriv ψ (y + z₀) γ := fun γ ↦ by
    unfold shearProfileDeriv
    split_ifs with hγ
    · rw [tangentialCoord_add, fderiv_comp_add_right (tangentialCoord z₀)]
    · rfl
  have hjac : ∀ i j : Fin d,
      shearJacEntry hd (fun y' ↦ ψ (y' + tangentialCoord z₀)) y i j =
        shearJacEntry hd ψ (y + z₀) i j := fun i j ↦ by
    unfold shearJacEntry; rw [hpd i]
  unfold lameShearCoeff lameShearForm
  simp only [hjac]

/-- Bilinear expansion of `lameShearForm` in terms of `lameShearCoeff`. -/
theorem lameShearForm_eq_sum_coeff {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (G H : Fin d → Fin d → ℝ) :
    lameShearForm hd μ lam ψ z G H =
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        lameShearCoeff hd μ lam ψ z a α b β * G a α * H b β := by
  let P : (Fin d → Fin d → ℝ) → Fin d → Fin d → ℝ :=
    fun M i j ↦ ∑ m : Fin d, shearJacEntry hd ψ z j m * M i m
  let e : Fin d → Fin d → Fin d → Fin d → ℝ :=
    fun a α i m ↦ if i = a ∧ m = α then 1 else 0
  have hP_lin (M : Fin d → Fin d → ℝ) (i j : Fin d) :
      P M i j = ∑ a : Fin d, ∑ α : Fin d, M a α * P (e a α) i j := by
    dsimp only [P, e]
    have hPe (a α : Fin d) :
        (∑ m : Fin d, shearJacEntry hd ψ z j m * (if i = a ∧ m = α then (1 : ℝ) else 0)) =
          if i = a then shearJacEntry hd ψ z j α else 0 := by
      by_cases hia : i = a
      · simp [hia]
      · simp [hia]
    simp_rw [hPe]
    have hsum :
        (∑ a : Fin d, ∑ α : Fin d,
          M a α * (if i = a then shearJacEntry hd ψ z j α else 0)) =
        ∑ a : Fin d, if i = a then
          ∑ α : Fin d, shearJacEntry hd ψ z j α * M a α
        else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hia : i = a
      · simp only [hia, ↓reduceIte]
        exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      · simp [hia]
    rw [hsum]; simp
  have hsym_lin (M : Fin d → Fin d → ℝ) (i j : Fin d) :
      (1 / 2 : ℝ) * (P M i j + P M j i) =
        ∑ a : Fin d, ∑ α : Fin d,
          M a α * ((1 / 2 : ℝ) * (P (e a α) i j + P (e a α) j i)) := by
    rw [hP_lin M i j, hP_lin M j i, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hdiv_lin (M : Fin d → Fin d → ℝ) :
      (∑ i : Fin d, P M i i) =
        ∑ a : Fin d, ∑ α : Fin d, M a α * (∑ i : Fin d, P (e a α) i i) := by
    conv_lhs =>
      arg 2; ext i; rw [hP_lin M i i]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.mul_sum]
  change 2 * μ * (∑ i : Fin d, ∑ j : Fin d,
      ((1 / 2 : ℝ) * (P G i j + P G j i)) * ((1 / 2 : ℝ) * (P H i j + P H j i))) +
      lam * (∑ i : Fin d, P G i i) * (∑ i : Fin d, P H i i) =
    ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
      (2 * μ * (∑ i : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * (P (e a α) i j + P (e a α) j i)) *
            ((1 / 2 : ℝ) * (P (e b β) i j + P (e b β) j i))) +
        lam * (∑ i : Fin d, P (e a α) i i) * (∑ i : Fin d, P (e b β) i i)) *
        G a α * H b β
  have h1 :
      2 * μ * (∑ i : Fin d, ∑ j : Fin d,
        ((1 / 2 : ℝ) * (P G i j + P G j i)) * ((1 / 2 : ℝ) * (P H i j + P H j i))) =
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        (2 * μ * (∑ i : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * (P (e a α) i j + P (e a α) j i)) *
            ((1 / 2 : ℝ) * (P (e b β) i j + P (e b β) j i)))) * G a α * H b β := by
    have hlhs : ∀ f : Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → ℝ,
        (∑ i, ∑ j, ∑ a, ∑ α, ∑ b, ∑ β, f i j a α b β) =
        ∑ a, ∑ α, ∑ b, ∑ β, ∑ i, ∑ j, f i j a α b β := fun f ↦ by
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_lhs =>
        arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      conv_lhs =>
        arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      conv_lhs =>
        arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_comm]
    have hprod (i j : Fin d) :
        ((1 / 2 : ℝ) * (P G i j + P G j i)) * ((1 / 2 : ℝ) * (P H i j + P H j i)) =
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          (G a α * ((1 / 2 : ℝ) * (P (e a α) i j + P (e a α) j i))) *
            (H b β * ((1 / 2 : ℝ) * (P (e b β) i j + P (e b β) j i))) := by
      rw [hsym_lin G i j, hsym_lin H i j]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [hprod]
    rw [hlhs, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 :
      lam * (∑ i : Fin d, P G i i) * (∑ i : Fin d, P H i i) =
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        (lam * (∑ i : Fin d, P (e a α) i i) * (∑ i : Fin d, P (e b β) i i)) *
          G a α * H b β := by
    let D : Fin d → Fin d → ℝ := fun a α ↦ ∑ i : Fin d, P (e a α) i i
    change lam * (∑ i : Fin d, P G i i) * (∑ i : Fin d, P H i i) =
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        (lam * D a α * D b β) * G a α * H b β
    have hG : (∑ i : Fin d, P G i i) =
        ∑ a : Fin d, ∑ α : Fin d, G a α * D a α := hdiv_lin G
    have hH : (∑ i : Fin d, P H i i) =
        ∑ b : Fin d, ∑ β : Fin d, H b β * D b β := hdiv_lin H
    rw [hG, hH, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [h1, h2]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

private def verticalCoordCLM {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearMap.comp
      (euclideanSplitEquiv hd).toContinuousLinearMap)

private def tangentialCoordCLM {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearMap.comp
      (euclideanSplitEquiv hd).toContinuousLinearMap)

private theorem verticalCoordCLM_apply {d : ℕ} (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    verticalCoordCLM hd z = verticalCoord z := by
  simp [verticalCoordCLM]

private theorem tangentialCoordCLM_apply {d : ℕ} (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    tangentialCoordCLM hd z = tangentialCoord z := by
  simp [tangentialCoordCLM]

private theorem contDiff_tangentialCoord {d : ℕ} (hd : 0 < d) :
    ContDiff ℝ ∞ (tangentialCoord (n := d)) := by
  have heq : (tangentialCoord (n := d)) = tangentialCoordCLM hd :=
    funext fun z ↦ (tangentialCoordCLM_apply hd z).symm
  rw [heq]
  exact (tangentialCoordCLM hd).contDiff

/-- Smoothness (`C^n`) of `lameShearCoeff` when `ψ` is `C^{n+1}`. -/
theorem contDiff_lameShearCoeff {d n : ℕ} (hd : 0 < d) (μ lam : ℝ)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (n + 1 : ℕ) ψ)
    (a α b β : Fin d) :
    ContDiff ℝ n
      (fun z : EuclideanSpace ℝ (Fin d) ↦ lameShearCoeff hd μ lam ψ z a α b β) := by
  have htan : ContDiff ℝ ∞ (tangentialCoord (n := d)) := contDiff_tangentialCoord hd
  have hB (j m : Fin d) : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin d) ↦
      shearJacEntry hd ψ z j m) := by
    unfold shearJacEntry shearProfileDeriv
    refine contDiff_const.sub ?_
    split_ifs with hm hj
    · have hfd : ContDiff ℝ n
          (fun y' ↦ fderiv ℝ ψ y' (EuclideanSpace.single ⟨j.val, hj⟩ (1 : ℝ))) :=
        (hψ.fderiv_right (by norm_cast)).clm_apply contDiff_const
      exact hfd.comp (htan.of_le (by simp))
    · exact contDiff_const
    · exact contDiff_const
  unfold lameShearCoeff lameShearForm
  dsimp only
  refine (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)).add
    ((contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun m _ ↦
      (hB i m).mul contDiff_const)).mul
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun m _ ↦ (hB i m).mul contDiff_const))
  exact (contDiff_const.mul ((ContDiff.sum fun m _ ↦ (hB j m).mul contDiff_const).add
      (ContDiff.sum fun m _ ↦ (hB i m).mul contDiff_const))).mul
    (contDiff_const.mul ((ContDiff.sum fun m _ ↦ (hB j m).mul contDiff_const).add
      (ContDiff.sum fun m _ ↦ (hB i m).mul contDiff_const)))

/-- Normal vector `ν(z) = (-∇ψ(z'), 1)` appearing in the acoustic tensor of the flattened
Lamé operator. -/
def shearNormalVec {d : ℕ} (hd : 0 < d) (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ shearJacEntry hd ψ z j ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

/-- Coordinate evaluation of the sheared boundary normal vector `shearNormalVec`. -/
@[simp]
theorem shearNormalVec_apply {d : ℕ} (hd : 0 < d) (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    shearNormalVec hd ψ z j =
      shearJacEntry hd ψ z j ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by rfl

/-- Uniform unit lower bound `1 ≤ ‖ν(z)‖²` for the sheared boundary normal vector. -/
theorem one_le_norm_sq_shearNormalVec {d : ℕ} (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    1 ≤ ‖shearNormalVec hd ψ z‖ ^ 2 := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  rw [EuclideanSpace.norm_sq_eq]
  have hlast : ‖shearNormalVec hd ψ z last‖ ^ 2 = 1 := by
    simp [shearNormalVec, last, shearJacEntry, shearProfileDeriv_last hd]
  rw [← hlast]
  exact Finset.single_le_sum (f := fun j : Fin d ↦ ‖shearNormalVec hd ψ z j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ last)

/-- Explicit formula for the normal acoustic matrix `M(z)_{a,b} = A_{a,last,b,last}(z)`:
`M(z)_{a,b} = μ ‖ν(z)‖² δ_{a,b} + (μ + λ) ν(z)_a ν(z)_b`. -/
theorem lameShearCoeff_last_last {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    lameShearCoeff hd μ lam ψ z a ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
        b ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ =
      μ * ‖shearNormalVec hd ψ z‖ ^ 2 * (if a = b then 1 else 0) +
        (μ + lam) * shearNormalVec hd ψ z a * shearNormalVec hd ψ z b := by
  let ν : Fin d → ℝ := fun j ↦ shearNormalVec hd ψ z j
  have hP (c i j : Fin d) :
      (∑ m : Fin d, shearJacEntry hd ψ z j m *
        (if i = c ∧ m = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then (1 : ℝ) else 0)) =
        if i = c then ν j else 0 := by
    by_cases hic : i = c
    · simp [hic, ν, shearNormalVec]
    · simp [hic]
  unfold lameShearCoeff lameShearForm
  dsimp only
  simp_rw [hP]
  have hdiv (c : Fin d) : (∑ i : Fin d, if i = c then ν i else 0) = ν c := by simp
  rw [hdiv a, hdiv b]
  have hsum : (∑ i : Fin d, ∑ j : Fin d,
      ((1 / 2 : ℝ) * ((if i = a then ν j else 0) + (if j = a then ν i else 0))) *
      ((1 / 2 : ℝ) * ((if i = b then ν j else 0) + (if j = b then ν i else 0)))) =
      (1 / 2 : ℝ) * ((if a = b then 1 else 0) * (∑ j : Fin d, ν j ^ 2) + ν a * ν b) := by
    have hsplit (i j : Fin d) :
        ((1 / 2 : ℝ) * ((if i = a then ν j else 0) + (if j = a then ν i else 0))) *
        ((1 / 2 : ℝ) * ((if i = b then ν j else 0) + (if j = b then ν i else 0))) =
        (1 / 4 : ℝ) *
          ((if i = a then ν j else 0) * (if i = b then ν j else 0) +
           (if i = a then ν j else 0) * (if j = b then ν i else 0) +
           (if j = a then ν i else 0) * (if i = b then ν j else 0) +
           (if j = a then ν i else 0) * (if j = b then ν i else 0)) := by ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin d, ∑ j : Fin d,
        (if i = a then ν j else 0) * (if i = b then ν j else 0)) =
        (if a = b then 1 else 0) * ∑ j : Fin d, ν j ^ 2 := by
      have hi (i : Fin d) :
          (∑ j : Fin d, (if i = a then ν j else 0) * (if i = b then ν j else 0)) =
          if i = a then (if i = b then ∑ j : Fin d, ν j ^ 2 else 0) else 0 := by
        by_cases hia : i = a <;> by_cases hib : i = b <;> simp [hia, hib, sq]
      simp_rw [hi]; simp
    have h2 : (∑ i : Fin d, ∑ j : Fin d,
        (if i = a then ν j else 0) * (if j = b then ν i else 0)) = ν b * ν a := by
      have hi (i : Fin d) :
          (∑ j : Fin d, (if i = a then ν j else 0) * (if j = b then ν i else 0)) =
          if i = a then ν b * ν i else 0 := by
        by_cases hia : i = a
        · simp [hia]
        · simp [hia]
      simp_rw [hi]; simp
    have h3 : (∑ i : Fin d, ∑ j : Fin d,
        (if j = a then ν i else 0) * (if i = b then ν j else 0)) = ν b * ν a := by
      rw [Finset.sum_comm]
      have hj (j : Fin d) :
          (∑ i : Fin d, (if j = a then ν i else 0) * (if i = b then ν j else 0)) =
          if j = a then ν b * ν j else 0 := by
        by_cases hja : j = a
        · simp [hja]
        · simp [hja]
      simp_rw [hj]; simp
    have h4 : (∑ i : Fin d, ∑ j : Fin d,
        (if j = a then ν i else 0) * (if j = b then ν i else 0)) =
        (if a = b then 1 else 0) * ∑ i : Fin d, ν i ^ 2 := by
      rw [Finset.sum_comm]; exact h1
    rw [h1, h2, h3, h4]; ring
  have hnorm : (∑ j : Fin d, ν j ^ 2) = ‖shearNormalVec hd ψ z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [ν, Real.norm_eq_abs, sq_abs]
  rw [hsum, hnorm]; ring

/-- Explicit closed-form inverse `M(z)⁻¹_{a,b}` of the normal acoustic matrix `M(z)`. -/
def lameAcousticInv {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (a b : Fin d) : ℝ :=
  let s : ℝ := ‖shearNormalVec hd ψ z‖ ^ 2
  (μ * s)⁻¹ * (if a = b then 1 else 0) -
    (μ + lam) / (μ * (2 * μ + lam) * s ^ 2) *
      shearNormalVec hd ψ z a * shearNormalVec hd ψ z b

/-- Unfolding identity for `lameAcousticInv`. -/
theorem lameAcousticInv_def {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    lameAcousticInv hd μ lam ψ z a b =
      (μ * ‖shearNormalVec hd ψ z‖ ^ 2)⁻¹ * (if a = b then 1 else 0) -
        (μ + lam) / (μ * (2 * μ + lam) * (‖shearNormalVec hd ψ z‖ ^ 2) ^ 2) *
          shearNormalVec hd ψ z a * shearNormalVec hd ψ z b := by rfl

/-- Left-inverse identity `∑_b M(z)⁻¹_{a,b} M(z)_{b,c} = δ_{a,c}`. -/
theorem sum_lameAcousticInv_mul_coeff {d : ℕ} (hd : 0 < d) {μ lam : ℝ}
    (hμ : μ ≠ 0) (h2μlam : 2 * μ + lam ≠ 0)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d)) (a c : Fin d) :
    ∑ b : Fin d,
      lameAcousticInv hd μ lam ψ z a b *
        lameShearCoeff hd μ lam ψ z
          b ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
          c ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ =
      if a = c then 1 else 0 := by
  let ν : Fin d → ℝ := fun j ↦ shearNormalVec hd ψ z j
  let s : ℝ := ‖shearNormalVec hd ψ z‖ ^ 2
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (one_le_norm_sq_shearNormalVec hd ψ z)
  have hν_sq : (∑ b : Fin d, ν b * ν b) = s := by
    rw [show s = ‖shearNormalVec hd ψ z‖ ^ 2 from rfl, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [ν, Real.norm_eq_abs, sq]
  have hstep : ∀ b : Fin d,
      lameAcousticInv hd μ lam ψ z a b *
        lameShearCoeff hd μ lam ψ z b ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
          c ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ =
      ((μ * s)⁻¹ * (if a = b then 1 else 0) -
          (μ + lam) / (μ * (2 * μ + lam) * s ^ 2) * ν a * ν b) *
        (μ * s * (if b = c then 1 else 0) + (μ + lam) * ν b * ν c) := fun b ↦ by
    rw [lameShearCoeff_last_last hd]; rfl
  simp_rw [hstep]
  have hexp : ∀ b : Fin d,
      ((μ * s)⁻¹ * (if a = b then 1 else 0) -
          (μ + lam) / (μ * (2 * μ + lam) * s ^ 2) * ν a * ν b) *
        (μ * s * (if b = c then 1 else 0) + (μ + lam) * ν b * ν c) =
      (if a = b then (if b = c then 1 else 0) else 0) +
      (if a = b then (μ * s)⁻¹ * (μ + lam) * ν b * ν c else 0) -
      (if b = c then (μ + lam) / (μ * (2 * μ + lam) * s ^ 2) * (μ * s) * ν a * ν b else 0) -
      (μ + lam) ^ 2 / (μ * (2 * μ + lam) * s ^ 2) * ν a * ν c * (ν b * ν b) := fun b ↦ by
    have hμs : (μ * s)⁻¹ * (μ * s) = 1 := inv_mul_cancel₀ (mul_ne_zero hμ hs_pos.ne')
    by_cases hab : a = b
    · by_cases hbc : b = c
      · subst hab; subst hbc; simp only [↓reduceIte]; linear_combination hμs
      · subst hab; simp only [↓reduceIte, hbc]; ring
    · by_cases hbc : b = c
      · subst hbc; simp only [↓reduceIte, hab]; ring
      · simp only [↓reduceIte, hab, hbc]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hν_sq]
  have h1 : (∑ b : Fin d, if a = b then (if b = c then (1 : ℝ) else 0) else 0) =
      if a = c then 1 else 0 := by simp
  have h2 : (∑ b : Fin d, if a = b then (μ * s)⁻¹ * (μ + lam) * ν b * ν c else 0) =
      (μ * s)⁻¹ * (μ + lam) * ν a * ν c := by simp
  have h3 : (∑ b : Fin d,
      if b = c then (μ + lam) / (μ * (2 * μ + lam) * s ^ 2) * (μ * s) * ν a * ν b else 0) =
      (μ + lam) / (μ * (2 * μ + lam) * s ^ 2) * (μ * s) * ν a * ν c := by simp
  rw [h1, h2, h3]
  have hcancel :
      (μ * s)⁻¹ * (μ + lam) * ν a * ν c -
      (μ + lam) / (μ * (2 * μ + lam) * s ^ 2) * (μ * s) * ν a * ν c -
      (μ + lam) ^ 2 / (μ * (2 * μ + lam) * s ^ 2) * ν a * ν c * s = 0 := by
    have hden : μ * (2 * μ + lam) * s ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hμ h2μlam) (pow_ne_zero 2 hs_pos.ne')
    have hμs : μ * s ≠ 0 := mul_ne_zero hμ hs_pos.ne'
    have h1' : (μ * s)⁻¹ * (μ + lam) * ν a * ν c =
        ((2 * μ + lam) * s * (μ + lam) * ν a * ν c) / (μ * (2 * μ + lam) * s ^ 2) := by
      rw [eq_div_iff hden]
      calc (μ * s)⁻¹ * (μ + lam) * ν a * ν c * (μ * (2 * μ + lam) * s ^ 2)
          = ((μ * s)⁻¹ * (μ * s)) * ((2 * μ + lam) * s * (μ + lam) * ν a * ν c) := by ring
        _ = (2 * μ + lam) * s * (μ + lam) * ν a * ν c := by rw [inv_mul_cancel₀ hμs, one_mul]
    have h2' : (μ + lam) / (μ * (2 * μ + lam) * s ^ 2) * (μ * s) * ν a * ν c =
        ((μ + lam) * (μ * s) * ν a * ν c) / (μ * (2 * μ + lam) * s ^ 2) := by ring
    have h3' : (μ + lam) ^ 2 / (μ * (2 * μ + lam) * s ^ 2) * ν a * ν c * s =
        ((μ + lam) ^ 2 * ν a * ν c * s) / (μ * (2 * μ + lam) * s ^ 2) := by ring
    rw [h1', h2', h3', ← sub_div, ← sub_div]
    convert zero_div (μ * (2 * μ + lam) * s ^ 2) using 1
    ring
  linarith

/-- Smoothness (`C^n`) of `lameAcousticInv` when `ψ` is `C^{n+1}`. -/
theorem contDiff_lameAcousticInv {d n : ℕ} (hd : 0 < d) {μ lam : ℝ}
    (hμ : μ ≠ 0) (h2μlam : 2 * μ + lam ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (n + 1 : ℕ) ψ)
    (a b : Fin d) :
    ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin d) ↦
      lameAcousticInv hd μ lam ψ z a b) := by
  have htan : ContDiff ℝ ∞ (tangentialCoord (n := d)) := contDiff_tangentialCoord hd
  have hν (j : Fin d) : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin d) ↦
      shearNormalVec hd ψ z j) := by
    unfold shearNormalVec shearJacEntry shearProfileDeriv
    dsimp only [WithLp.ofLp_toLp]
    refine contDiff_const.sub ?_
    simp only [↓reduceIte]
    split_ifs with hj
    · exact ((hψ.fderiv_right (by norm_cast)).clm_apply contDiff_const).comp
        (htan.of_le (by simp))
    · exact contDiff_const
  have hs_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖shearNormalVec hd ψ z‖ ^ 2) =
      fun z ↦ ∑ j : Fin d, (shearNormalVec hd ψ z j) ^ 2 := by
    funext z; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hs : ContDiff ℝ n
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖shearNormalVec hd ψ z‖ ^ 2) := by
    rw [hs_eq]; exact ContDiff.sum fun j _ ↦ (hν j).pow 2
  have hs_ne : ∀ z, ‖shearNormalVec hd ψ z‖ ^ 2 ≠ 0 := fun z ↦
    (lt_of_lt_of_le zero_lt_one (one_le_norm_sq_shearNormalVec hd ψ z)).ne'
  unfold lameAcousticInv
  dsimp only
  refine (((contDiff_const.mul hs).inv
    (fun z ↦ mul_ne_zero hμ (hs_ne z))).mul contDiff_const).sub ?_
  refine ((contDiff_const.div ((contDiff_const.mul (hs.pow 2)))
    (fun z ↦ mul_ne_zero (mul_ne_zero hμ h2μlam) (pow_ne_zero 2 (hs_ne z)))).mul
    (hν a)).mul (hν b)

/-- `lameAcousticInv` is independent of the vertical coordinate `z_{d-1}`, so under the
non-degeneracy hypotheses `μ ≠ 0`, `2 * μ + lam ≠ 0`, and `ψ ∈ C^2`, its Fréchet derivative in
the normal direction vanishes identically. -/
theorem fderiv_lameAcousticInv_last {d : ℕ} (hd : 0 < d) {μ lam : ℝ}
    (hμ : μ ≠ 0) (h2μlam : 2 * μ + lam ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (2 : ℕ) ψ)
    (z : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ lameAcousticInv hd μ lam ψ y a b) z
      (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)) = 0 := by
  let eLast : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lameAcousticInv hd μ lam ψ y a b
  have hconst : ∀ t : ℝ, g (z + t • eLast) = g z := fun t ↦ by
    have htan : tangentialCoord (z + t • eLast) = tangentialCoord z := by
      ext k
      simp only [tangentialCoord_apply, PiLp.add_apply, PiLp.smul_apply, eLast,
        PiLp.single_apply]
      have hne : (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le d 1)⟩ : Fin d) ≠
          ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]
    simp only [g, lameAcousticInv, shearNormalVec, shearJacEntry, shearProfileDeriv, htan]
  have hdiff : DifferentiableAt ℝ g z :=
    (contDiff_lameAcousticInv (n := 1) hd hμ h2μlam hψ a b).differentiable one_ne_zero z
  have h1 : HasDerivAt (fun t : ℝ ↦ z + t • eLast) eLast 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eLast).const_add z
  have hdiff' : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • eLast) := by
    simpa using hdiff.hasFDerivAt
  have hder := hdiff'.comp_hasDerivAt 0 h1
  have hfun : (g ∘ fun t : ℝ ↦ z + t • eLast) = fun _ ↦ g z := funext hconst
  rw [hfun] at hder
  exact hder.unique (hasDerivAt_const (0 : ℝ) (g z))

/-- Linear shear equivalence `(z', z_last) ↦ (z', z_last + ⟪g₀, z'⟫)` on `ℝ^d`. -/
private def linearShearEquiv {d : ℕ} (hd : 0 < d) (g₀ : EuclideanSpace ℝ (Fin (d - 1))) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let e := euclideanSplitEquiv hd
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))
  let v := verticalCoordCLM hd
  let t := tangentialCoordCLM hd
  let ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (innerSL ℝ g₀).comp t
  let f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    e.symm.toContinuousLinearMap.comp (P.symm.toContinuousLinearMap.comp ((v + ℓ).prod t))
  let g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    e.symm.toContinuousLinearMap.comp (P.symm.toContinuousLinearMap.comp ((v - ℓ).prod t))
  { toLinearMap := f.toLinearMap
    invFun := g
    left_inv := fun z ↦ by
      apply e.injective; apply WithLp.ofLp_injective 2; ext1
      · simp [f, g, e, P, v, t, ℓ, verticalCoordCLM, tangentialCoordCLM,
          verticalCoord_euclideanSplitJoin hd, tangentialCoord_euclideanSplitJoin]
      · simp [f, g, e, P, v, t, ℓ, tangentialCoordCLM, tangentialCoord_euclideanSplitJoin]
    right_inv := fun y ↦ by
      apply e.injective; apply WithLp.ofLp_injective 2; ext1
      · simp [f, g, e, P, v, t, ℓ, verticalCoordCLM, tangentialCoordCLM,
          verticalCoord_euclideanSplitJoin hd, tangentialCoord_euclideanSplitJoin]
      · simp [f, g, e, P, v, t, ℓ, tangentialCoordCLM, tangentialCoord_euclideanSplitJoin]
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

private theorem linearShearEquiv_apply {d : ℕ} (hd : 0 < d)
    (g₀ : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    linearShearEquiv hd g₀ z = (euclideanSplitEquiv hd).symm
      (WithLp.toLp 2 (verticalCoord z + ⟪g₀, tangentialCoord z⟫_ℝ,
        tangentialCoord z)) := by
  simp [linearShearEquiv, verticalCoordCLM_apply, tangentialCoordCLM_apply]

private theorem linearShearEquiv_symm_apply {d : ℕ} (hd : 0 < d)
    (g₀ : EuclideanSpace ℝ (Fin (d - 1))) (y : EuclideanSpace ℝ (Fin d)) :
    (linearShearEquiv hd g₀).symm y = (euclideanSplitEquiv hd).symm
      (WithLp.toLp 2 (verticalCoord y - ⟪g₀, tangentialCoord y⟫_ℝ,
        tangentialCoord y)) := by
  change (linearShearEquiv hd g₀).invFun y = _
  simp [linearShearEquiv, verticalCoordCLM_apply, tangentialCoordCLM_apply]

private theorem measurePreserving_linearShearEquiv {d : ℕ} (hd : 0 < d)
    (g₀ : EuclideanSpace ℝ (Fin (d - 1))) :
    MeasurePreserving (linearShearEquiv hd g₀) volume volume := by
  let e := euclideanSplitEquiv hd
  let φ : C(EuclideanSpace ℝ (Fin (d - 1)), ℝ) :=
    ⟨fun y' ↦ ⟪g₀, y'⟫_ℝ, continuous_const.inner continuous_id⟩
  have hfun : (linearShearEquiv hd g₀ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun z ↦ e.symm ((graphFlattening φ φ.continuous).symm (e z)) := by
    funext z
    rw [linearShearEquiv_apply]
    apply e.injective; apply WithLp.ofLp_injective 2
    ext1 <;> simp [e, φ, graphFlattening_symm_apply]
  rw [hfun]
  exact e.symm.measurePreserving.comp
    ((measurePreserving_graphFlattening_symm φ φ.continuous).comp e.measurePreserving)

private theorem measurePreserving_linearShearEquiv_symm {d : ℕ} (hd : 0 < d)
    (g₀ : EuclideanSpace ℝ (Fin (d - 1))) :
    MeasurePreserving (linearShearEquiv hd g₀).symm volume volume := by
  let e := euclideanSplitEquiv hd
  let φ : C(EuclideanSpace ℝ (Fin (d - 1)), ℝ) :=
    ⟨fun y' ↦ ⟪g₀, y'⟫_ℝ, continuous_const.inner continuous_id⟩
  have hfun : ((linearShearEquiv hd g₀).symm :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun y ↦ e.symm (graphFlattening φ φ.continuous (e y)) := by
    funext y
    rw [linearShearEquiv_symm_apply]
    apply e.injective; apply WithLp.ofLp_injective 2
    ext1 <;> simp [e, φ, graphFlattening_apply]
  rw [hfun]
  exact e.symm.measurePreserving.comp
    ((measurePreserving_graphFlattening φ φ.continuous).comp e.measurePreserving)

private theorem verticalCoord_linearShearEquiv_symm {d : ℕ} (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    let g₀ : EuclideanSpace ℝ (Fin (d - 1)) :=
      WithLp.toLp 2 fun k : Fin (d - 1) ↦
        fderiv ℝ ψ (tangentialCoord (0 : EuclideanSpace ℝ (Fin d)))
          (EuclideanSpace.single k (1 : ℝ))
    verticalCoord ((linearShearEquiv hd g₀).symm y) = ⟪y, shearNormalVec hd ψ 0⟫_ℝ := by
  intro g₀
  rw [linearShearEquiv_symm_apply, euclideanSplitEquiv_symm_apply hd,
    verticalCoord_euclideanSplitJoin hd]
  change verticalCoord y - ⟪g₀, tangentialCoord y⟫_ℝ = ⟪y, shearNormalVec hd ψ 0⟫_ℝ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  cases d with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have hlast_eq : (Fin.last m : Fin (m + 1)) =
        ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩ := by ext; simp
    have hlast_val : shearNormalVec (Nat.succ_pos m) ψ 0 (Fin.last m) = 1 := by
      rw [hlast_eq, shearNormalVec_apply, shearJacEntry_last_row (Nat.succ_pos m)]
      simp
    have hcast_val (k : Fin m) :
        shearNormalVec (Nat.succ_pos m) ψ 0 k.castSucc =
          -fderiv ℝ ψ (tangentialCoord (0 : EuclideanSpace ℝ (Fin (m + 1))))
            (EuclideanSpace.single k (1 : ℝ)) := by
      rw [shearNormalVec_apply, shearJacEntry, shearProfileDeriv]
      have hne : k.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := Fin.castSucc_ne_last k
      simp [hne, k.isLt]
    rw [hlast_val]
    simp only [hcast_val, RCLike.inner_apply, conj_trivial,
      verticalCoord_apply_of_pos (Nat.succ_pos m), hlast_eq, tangentialCoord_apply, g₀]
    have hsum_eq :
        (∑ x : Fin m, -(fderiv ℝ ψ (tangentialCoord 0) (EuclideanSpace.single x 1)) *
          y x.castSucc) =
        -(∑ x : Fin m, y ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ *
          fderiv ℝ ψ (tangentialCoord 0) (EuclideanSpace.single x 1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        change -(fderiv ℝ ψ (tangentialCoord 0) (EuclideanSpace.single x 1)) *
            y ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = _
        ring
    rw [hsum_eq, one_mul]
    exact sub_eq_neg_add _ _

private theorem linearShearEquiv_symm_single {d : ℕ} (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (j m : Fin d) :
    let g₀ : EuclideanSpace ℝ (Fin (d - 1)) :=
      WithLp.toLp 2 fun k : Fin (d - 1) ↦
        fderiv ℝ ψ (tangentialCoord (0 : EuclideanSpace ℝ (Fin d)))
          (EuclideanSpace.single k (1 : ℝ))
    ((linearShearEquiv hd g₀).symm (EuclideanSpace.single j (1 : ℝ))) m =
      shearJacEntry hd ψ 0 j m := by
  intro g₀
  rw [linearShearEquiv_symm_apply, euclideanSplitEquiv_symm_apply hd, euclideanSplitJoin_apply]
  by_cases hm : m.val < d - 1
  · simp only [hm, ↓reduceDIte]
    have hml : m ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [shearJacEntry, hml, ↓reduceIte, sub_zero]
    change (tangentialCoord (EuclideanSpace.single j (1 : ℝ))) ⟨m.val, hm⟩ = _
    rw [tangentialCoord_apply]
    have hm' : (⟨m.val, Nat.lt_of_lt_of_le hm (Nat.sub_le d 1)⟩ : Fin d) = m := rfl
    rw [hm', PiLp.single_apply]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [hjm, Ne.symm hjm]
  · simp only [hm, ↓reduceDIte]
    have hm_eq : m = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
      ext; change m.val = d - 1; have := m.isLt; omega
    subst hm_eq
    change verticalCoord (EuclideanSpace.single j (1 : ℝ)) -
        ⟪g₀, tangentialCoord (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      shearJacEntry hd ψ 0 j ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    by_cases hj : j.val < d - 1
    · have hjl : j ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hvert0 : verticalCoord (EuclideanSpace.single j (1 : ℝ)) = 0 := by
        rw [verticalCoord_apply_of_pos hd, PiLp.single_apply]
        simp [hjl.symm]
      have htan : tangentialCoord (EuclideanSpace.single j (1 : ℝ)) =
          EuclideanSpace.single ⟨j.val, hj⟩ (1 : ℝ) := by
        ext k
        simp only [tangentialCoord_apply, PiLp.single_apply]
        by_cases hk : k.val = j.val
        · have h2 : k = ⟨j.val, hj⟩ := by ext; exact hk
          simp [h2]
        · have h1 : (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le d 1)⟩ : Fin d) ≠ j := by
            intro h; exact hk (congrArg Fin.val h)
          have h2 : k ≠ ⟨j.val, hj⟩ := by intro h; exact hk (congrArg Fin.val h)
          simp [h1, h2]
      rw [hvert0, htan, EuclideanSpace.inner_single_right, one_mul,
        shearJacEntry, shearProfileDeriv]
      simp only [hjl, hj, ↓reduceIte, ↓reduceDIte]
      rfl
    · have hj_eq : j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
        ext; change j.val = d - 1; have := j.isLt; omega
      subst hj_eq
      have htan0 : tangentialCoord (EuclideanSpace.single
          (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d) (1 : ℝ)) = 0 := by
        ext k
        simp only [tangentialCoord_apply, PiLp.single_apply, PiLp.zero_apply]
        have hne : (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le d 1)⟩ : Fin d) ≠
            ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      rw [verticalCoord_apply_of_pos hd, PiLp.single_apply, htan0, inner_zero_right, sub_zero,
        shearJacEntry_last_row hd]

private theorem sobolevSymmStrainL_apply_ae_local {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1Vec Ω) (a j : Fin d) :
    ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevSymmStrainL u a j y =
        (1 / 2 : ℝ) * (w1pPartialDerivL j (u a) y + w1pPartialDerivL a (u j) y) := by
  rw [sobolevSymmStrainL_apply]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (w1pPartialDerivL j (u a) + w1pPartialDerivL a (u j)),
    Lp.coeFn_add (w1pPartialDerivL j (u a)) (w1pPartialDerivL a (u j))] with y hy1 hy2
  rw [hy1, Pi.smul_apply, hy2, Pi.add_apply, smul_eq_mul]

private theorem coeFn_sobolevSymmStrainL_sq_integrable {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1Vec Ω) (a j : Fin d) :
    Integrable (fun y ↦
        ((1 / 2 : ℝ) * (w1pPartialDerivL j (u a) y + w1pPartialDerivL a (u j) y)) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine ((Lp.memLp (sobolevSymmStrainL u a j)).norm.integrable_sq).congr ?_
  filter_upwards [sobolevSymmStrainL_apply_ae_local u a j] with y hy
  rw [hy, Real.norm_eq_abs, sq_abs]

private theorem norm_sobolevSymmStrainL_sq_eq_integral {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1Vec Ω) :
    ‖sobolevSymmStrainL u‖ ^ 2 =
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * (w1pPartialDerivL j (u a) y + w1pPartialDerivL a (u j) y)) ^ 2 := by
  symm
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ coeFn_sobolevSymmStrainL_sq_integrable u a j]
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ coeFn_sobolevSymmStrainL_sq_integrable u a j,
    PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (sobolevSymmStrainL u a j)]
  refine integral_congr_ae ?_
  filter_upwards [sobolevSymmStrainL_apply_ae_local u a j] with y hy
  rw [hy, Real.norm_eq_abs, sq_abs]

private theorem sobolevDivL_apply_ae_local {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1Vec Ω) :
    ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u y = ∑ a : Fin d, w1pPartialDerivL a (u a) y := by
  rw [sobolevDivL_apply]
  exact Lp.coeFn_fun_finsetSum Finset.univ (fun a : Fin d ↦ w1pPartialDerivL a (u a))

private theorem coeFn_sobolevDivL_sq_integrable {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1Vec Ω) :
    Integrable (fun y ↦ (∑ a : Fin d, w1pPartialDerivL a (u a) y) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine ((Lp.memLp (sobolevDivL u)).norm.integrable_sq).congr ?_
  filter_upwards [sobolevDivL_apply_ae_local u] with y hy
  rw [hy, Real.norm_eq_abs, sq_abs]

private theorem norm_sobolevDivL_sq_eq_integral {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1Vec Ω) :
    ‖sobolevDivL u‖ ^ 2 =
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (∑ a : Fin d, w1pPartialDerivL a (u a) y) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (sobolevDivL u)]
  refine integral_congr_ae ?_
  filter_upwards [sobolevDivL_apply_ae_local u] with y hy
  rw [hy, Real.norm_eq_abs, sq_abs]

private theorem norm_sobolevGradL_sq_eq_integral {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (w : SobolevH1Vec Ω) :
    ‖sobolevGradL w‖ ^ 2 =
      ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ α : Fin d, (w1pPartialDerivL α (w a) z) ^ 2 := by
  have hint (a α : Fin d) : Integrable (fun z ↦ (w1pPartialDerivL α (w a) z) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (w1pPartialDerivL α (w a))).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  symm
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun α _ ↦ hint a α, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun α _ ↦ hint a α, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [sobolevGradL_apply, ← Lp.integral_norm_sq_eq_norm_sq (w1pPartialDerivL α (w a))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp [Real.norm_eq_abs, sq_abs])

private theorem isotropicElasticBilin_eq_lameShearForm_of_deriv {d : ℕ} (hd : 0 < d)
    {μ lam : ℝ} (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    {H H' : Opens (EuclideanSpace ℝ (Fin d))}
    (L₀ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hmp_H : MeasurePreserving L₀ (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (H' : Set (EuclideanSpace ℝ (Fin d)))))
    (w : SobolevH1Vec H) (u : SobolevH1Vec H')
    (hu_deriv : ∀ a j : Fin d,
      ∀ᵐ z ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))),
        w1pPartialDerivL j (u a) (L₀ z) =
          ∑ m : Fin d, shearJacEntry hd ψ 0 j m * w1pPartialDerivL m (w a) z) :
    isotropicElasticBilin μ lam u u =
      ∫ z in (H : Set (EuclideanSpace ℝ (Fin d))),
        lameShearForm hd μ lam ψ 0 (fun a m ↦ w1pPartialDerivL m (w a) z)
          (fun a m ↦ w1pPartialDerivL m (w a) z) := by
  let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ∑ a : Fin d, ∑ j : Fin d,
      ((1 / 2 : ℝ) * (w1pPartialDerivL j (u a) y + w1pPartialDerivL a (u j) y)) ^ 2
  let f2 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (∑ a : Fin d, w1pPartialDerivL a (u a) y) ^ 2
  have hf1 : Integrable f1 (volume.restrict (H' : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ coeFn_sobolevSymmStrainL_sq_integrable u a j
  have hf2 : Integrable f2 (volume.restrict (H' : Set (EuclideanSpace ℝ (Fin d)))) :=
    coeFn_sobolevDivL_sq_integrable u
  rw [isotropicElasticBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_sobolevSymmStrainL_sq_eq_integral u, norm_sobolevDivL_sq_eq_integral u]
  change (2 * μ) * (∫ y in (H' : Set (EuclideanSpace ℝ (Fin d))), f1 y) +
    lam * (∫ y in (H' : Set (EuclideanSpace ℝ (Fin d))), f2 y) = _
  rw [← integral_const_mul (2 * μ) f1, ← integral_const_mul lam f2,
    ← integral_add (hf1.const_mul (2 * μ)) (hf2.const_mul lam),
    ← hmp_H.integral_comp L₀.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦ hu_deriv a j]
    with z hz
  unfold lameShearForm
  dsimp only [f1, f2]
  simp_rw [hz, sq, mul_assoc]

private theorem norm_sobolevGradL_le_of_linearShear_pullback {d : ℕ}
    {H H' : Opens (EuclideanSpace ℝ (Fin d))}
    (L₀ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hH' : (H' : Set (EuclideanSpace ℝ (Fin d))) = L₀.symm ⁻¹' H)
    (hmp_L₀ : MeasurePreserving
      (L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) volume volume)
    (hmp_L₀m : MeasurePreserving
      (L₀.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) volume volume)
    (hmp_H : MeasurePreserving L₀ (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (H' : Set (EuclideanSpace ℝ (Fin d)))))
    (w : SobolevH1Vec H) (u : SobolevH1Vec H')
    (hu : ∀ a : Fin d, u a = W1p.compMeasurePreservingL (M := ‖(L₀.symm :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖)
      hmp_L₀m hH'
      (L₀.symm : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d)).lipschitzWith.locallyLipschitz.locallyLipschitzOn
      (fun x _ ↦ by rw [ContinuousLinearMap.fderiv]) (w a)) :
    let K : ℝ :=
      ‖(L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1
    ‖sobolevGradL w‖ ^ 2 ≤ K ^ 2 * ‖sobolevGradL u‖ ^ 2 := by
  intro K
  let L₀p : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := L₀
  let L₀m : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := L₀.symm
  rw [norm_sobolevGradL_sq_eq, norm_sobolevGradL_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hpreH : (H : Set (EuclideanSpace ℝ (Fin d))) = L₀p ⁻¹' H' := by
    ext z; simp [hH', L₀p]
  have hwa_eq : W1p.compMeasurePreservingL (M := ‖L₀p‖) hmp_L₀ hpreH
      L₀p.lipschitzWith.locallyLipschitz.locallyLipschitzOn
      (fun x _ ↦ by rw [L₀p.fderiv]) (u a) = w a := by
    rw [hu a]
    exact W1p.compMeasurePreservingL_compMeasurePreservingL hmp_L₀ hpreH _ _ hmp_L₀m hH' _ _
      (fun z _ ↦ L₀.symm_apply_apply z) (w a)
  have hgrad_ae : W1p.gradient (w a) =ᵐ[volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))]
      fun z ↦ L₀p.adjoint (W1p.gradient (u a) (L₀ z)) := by
    rw [← hwa_eq]
    filter_upwards [W1p.gradient_compMeasurePreservingL_ae (p := 2) (M := ‖L₀p‖)
      hmp_L₀ hpreH L₀p.lipschitzWith.locallyLipschitz.locallyLipschitzOn
      (fun x _ ↦ by rw [L₀p.fderiv]) (u a)] with z hz
    rw [hz, L₀p.fderiv]
    rfl
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (w a),
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u a),
    ← hmp_H.integral_comp L₀.toHomeomorph.measurableEmbedding
      (fun y ↦ ‖W1p.gradient (u a) y‖ ^ 2),
    ← integral_const_mul]
  refine integral_mono_ae
    ((Lp.memLp (W1p.gradient (w a))).norm.integrable_sq)
    (((hmp_H.integrable_comp_emb L₀.toHomeomorph.measurableEmbedding).mpr
      (Lp.memLp (W1p.gradient (u a))).norm.integrable_sq).const_mul _) ?_
  filter_upwards [hgrad_ae] with z hz
  rw [hz]
  have hle : ‖L₀p.adjoint (W1p.gradient (u a) (L₀ z))‖ ≤
      K * ‖W1p.gradient (u a) (L₀ z)‖ := by
    calc ‖L₀p.adjoint (W1p.gradient (u a) (L₀ z))‖
        ≤ ‖L₀p.adjoint‖ * ‖W1p.gradient (u a) (L₀ z)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖L₀p‖ * ‖W1p.gradient (u a) (L₀ z)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ K * ‖W1p.gradient (u a) (L₀ z)‖ := by gcongr; dsimp only [K, L₀p]; linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rwa [mul_pow] at hsq

private theorem korn_first_inequality_modelDomain {d : ℕ} (hd : 0 < d)
    {H : Opens (EuclideanSpace ℝ (Fin d))}
    (hH : H = euclideanUpperHalfSpaceOpens d ∨ H = ⊤) (u : SobolevH1Vec H) :
    ‖sobolevGradL u‖ ^ 2 ≤ 288 * ‖sobolevSymmStrainL u‖ ^ 2 := by
  rcases hH with rfl | rfl
  · exact korn_first_inequality_halfSpace hd u
  · linarith [korn_first_inequality_top u, sq_nonneg ‖sobolevSymmStrainL u‖]

private theorem preimage_householder_linearShear_eq {d : ℕ} (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    {H : Opens (EuclideanSpace ℝ (Fin d))}
    (hH : H = euclideanUpperHalfSpaceOpens d ∨ H = ⊤)
    (hν₀_pos : 0 < ‖shearNormalVec hd ψ 0‖)
    (hu₀ : ‖‖shearNormalVec hd ψ 0‖⁻¹ • shearNormalVec hd ψ 0‖ = 1) :
    let g₀ : EuclideanSpace ℝ (Fin (d - 1)) :=
      WithLp.toLp 2 fun k : Fin (d - 1) ↦
        fderiv ℝ ψ (tangentialCoord (0 : EuclideanSpace ℝ (Fin d)))
          (EuclideanSpace.single k (1 : ℝ))
    let Q :=
      householderToLast hd (‖shearNormalVec hd ψ 0‖⁻¹ • shearNormalVec hd ψ 0) hu₀
    (H : Set (EuclideanSpace ℝ (Fin d))) =
      Q.symm.toAffineIsometryEquiv ⁻¹'
        ((linearShearEquiv hd g₀).symm ⁻¹' (H : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro g₀ Q
  let ν₀ : EuclideanSpace ℝ (Fin d) := shearNormalVec hd ψ 0
  let u₀ : EuclideanSpace ℝ (Fin d) := ‖ν₀‖⁻¹ • ν₀
  rcases hH with rfl | rfl
  · ext x
    simp only [mem_preimage, coe_euclideanUpperHalfSpaceOpens,
      mem_euclideanUpperHalfSpace, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    rw [verticalCoord_linearShearEquiv_symm hd ψ (Q.symm x)]
    have hinner : ⟪Q.symm x, ν₀⟫_ℝ = ‖ν₀‖ * verticalCoord x := by
      have hν_eq : ν₀ = ‖ν₀‖ • u₀ := by
        dsimp only [u₀]
        rw [smul_smul, mul_inv_cancel₀ (show ‖ν₀‖ ≠ 0 from hν₀_pos.ne'), one_smul]
      conv_lhs => rw [hν_eq]
      rw [inner_smul_right, ← Q.inner_map_map, Q.apply_symm_apply,
        householderToLast_apply_self hd u₀ hu₀, EuclideanSpace.inner_single_right, one_mul,
        verticalCoord_apply_of_pos hd]
      simp [conj_trivial]
    rw [hinner]
    exact ⟨fun hx ↦ mul_pos hν₀_pos hx, fun hx ↦ pos_of_mul_pos_right hx hν₀_pos.le⟩
  · ext x; simp

private theorem frozen_coercive_arith {c_el K gw gu ge b : ℝ}
    (hc_el : 0 < c_el) (hK : 0 < K)
    (hKorn : gu ≤ 288 * ge) (hstrain : c_el * ge ≤ b) (hgrad : gw ≤ K ^ 2 * gu) :
    (c_el / (288 * K ^ 2)) * gw ≤ b := by
  have h1 : (c_el / 288) * gu ≤ b := by
    calc (c_el / 288) * gu
        ≤ (c_el / 288) * (288 * ge) := mul_le_mul_of_nonneg_left hKorn (by positivity)
      _ = c_el * ge := by ring
      _ ≤ b := hstrain
  have h2 : (c_el / (288 * K ^ 2)) * gw ≤ (c_el / 288) * gu := by
    calc (c_el / (288 * K ^ 2)) * gw
        ≤ (c_el / (288 * K ^ 2)) * (K ^ 2 * gu) :=
          mul_le_mul_of_nonneg_left hgrad (by positivity)
      _ = (c_el / 288) * gu := by field_simp [hK.ne']
  exact h2.trans h1

/-- **Frozen-coefficient Korn coercivity** of `lameShearForm hd μ lam ψ 0` on both the upper
half-space `H = euclideanUpperHalfSpaceOpens d` and the whole space `⊤`. -/
theorem lameShear_frozen_coercive {d : ℕ} (hd : 0 < d) {μ lam : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    {H : Opens (EuclideanSpace ℝ (Fin d))}
    (hH : H = euclideanUpperHalfSpaceOpens d ∨ H = ⊤) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : SobolevH1Vec H,
      c₀ * ‖sobolevGradL w‖ ^ 2 ≤
        ∫ z in (H : Set (EuclideanSpace ℝ (Fin d))),
          lameShearForm hd μ lam ψ 0 (fun a m ↦ w1pPartialDerivL m (w a) z)
            (fun a m ↦ w1pPartialDerivL m (w a) z) := by
  let g₀ : EuclideanSpace ℝ (Fin (d - 1)) :=
    WithLp.toLp 2 fun k : Fin (d - 1) ↦
      fderiv ℝ ψ (tangentialCoord (0 : EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace.single k (1 : ℝ))
  let L₀ := linearShearEquiv hd g₀
  let L₀p : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := L₀
  let L₀m : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := L₀.symm
  have hmp_L₀ : MeasurePreserving L₀p volume volume :=
    measurePreserving_linearShearEquiv hd g₀
  have hmp_L₀m : MeasurePreserving L₀m volume volume :=
    measurePreserving_linearShearEquiv_symm hd g₀
  let H' : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨L₀.symm ⁻¹' (H : Set (EuclideanSpace ℝ (Fin d))),
      H.isOpen.preimage L₀.symm.continuous⟩
  have hH'_eq : (H' : Set (EuclideanSpace ℝ (Fin d))) = L₀m ⁻¹' H := rfl
  let ν₀ : EuclideanSpace ℝ (Fin d) := shearNormalVec hd ψ 0
  have hν₀_pos : 0 < ‖ν₀‖ := by
    have h1 := one_le_norm_sq_shearNormalVec hd ψ 0
    nlinarith [norm_nonneg ν₀]
  let u₀ : EuclideanSpace ℝ (Fin d) := ‖ν₀‖⁻¹ • ν₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν₀_pos),
      inv_mul_cancel₀ hν₀_pos.ne']
  let Q := householderToLast hd u₀ hu₀
  have hQH' : (H : Set (EuclideanSpace ℝ (Fin d))) = Q.symm.toAffineIsometryEquiv ⁻¹' H' :=
    preimage_householder_linearShear_eq hd ψ hH hν₀_pos hu₀
  let c_el : ℝ := min (2 * μ) (2 * μ + (d : ℝ) * lam)
  have hc_el : 0 < c_el := (isotropicElasticBilin_strain_coercive (d := d) (Ω := H) hμ hbulk).left
  let K : ℝ := ‖L₀p‖ + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨c_el / (288 * K ^ 2), div_pos hc_el (mul_pos (by norm_num) (sq_pos_of_pos hK)),
    fun w ↦ ?_⟩
  let pull_L₀ : W1p volume H 2 →L[ℝ] W1p volume H' 2 :=
    W1p.compMeasurePreservingL (M := ‖L₀m‖) hmp_L₀m hH'_eq
      L₀m.lipschitzWith.locallyLipschitz.locallyLipschitzOn (fun x _ ↦ by rw [L₀m.fderiv])
  let u : SobolevH1Vec H' := WithLp.toLp 2 fun a : Fin d ↦ pull_L₀ (w a)
  have hmp_H : MeasurePreserving L₀ (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (H' : Set (EuclideanSpace ℝ (Fin d)))) := by
    have h := (measurePreserving_linearShearEquiv hd g₀).restrict_preimage H'.isOpen.measurableSet
    have hpre : L₀ ⁻¹' (H' : Set (EuclideanSpace ℝ (Fin d))) = H := by ext z; simp [H']
    rwa [hpre] at h
  have hu_deriv (a j : Fin d) :
      ∀ᵐ z ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))),
        w1pPartialDerivL j (u a) (L₀ z) =
          ∑ m : Fin d, shearJacEntry hd ψ 0 j m * w1pPartialDerivL m (w a) z := by
    have h1 := hmp_H.quasiMeasurePreserving.ae (w1pPartialDerivL_apply_ae j (u a))
    have h2 := hmp_H.quasiMeasurePreserving.ae
      (W1p.gradient_compMeasurePreservingL_ae (p := 2) (M := ‖L₀m‖) hmp_L₀m hH'_eq
        L₀m.lipschitzWith.locallyLipschitz.locallyLipschitzOn
        (fun x _ ↦ by rw [L₀m.fderiv]) (w a))
    filter_upwards [h1, h2, ae_all_iff.mpr fun m : Fin d ↦ w1pPartialDerivL_apply_ae m (w a)]
      with z hz1 hz2 hz3
    rw [hz1]
    change ⟪W1p.gradient (pull_L₀ (w a)) (L₀ z), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
    rw [hz2, L₀m.fderiv, ContinuousLinearMap.adjoint_inner_left]
    change ⟪W1p.gradient (w a) (L₀.symm (L₀ z)),
      L₀.symm (EuclideanSpace.single j (1 : ℝ))⟫_ℝ = _
    rw [L₀.symm_apply_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : w1pPartialDerivL m (w a) z = W1p.gradient (w a) z m := by
      simpa [EuclideanSpace.inner_single_right] using hz3 m
    rw [hm, RCLike.inner_apply, conj_trivial]
    change (L₀.symm (EuclideanSpace.single j (1 : ℝ))) m * _ = _
    rw [linearShearEquiv_symm_single hd ψ j m]
  have hbilin_eq : isotropicElasticBilin μ lam u u =
      ∫ z in (H : Set (EuclideanSpace ℝ (Fin d))),
        lameShearForm hd μ lam ψ 0 (fun a m ↦ w1pPartialDerivL m (w a) z)
          (fun a m ↦ w1pPartialDerivL m (w a) z) :=
    isotropicElasticBilin_eq_lameShearForm_of_deriv hd ψ L₀ hmp_H w u hu_deriv
  let u_rot : SobolevH1Vec H := pullVecAffineL Q.symm.toAffineIsometryEquiv hQH' u
  have hgrad_rot := norm_sobolevGradL_pullVecAffineL_sq Q.symm.toAffineIsometryEquiv hQH' u
  have hbilin_rot := isotropicElasticBilin_pullVecAffineL Q.symm.toAffineIsometryEquiv hQH'
    μ lam u u
  have hKorn_rot : ‖sobolevGradL u_rot‖ ^ 2 ≤ 288 * ‖sobolevSymmStrainL u_rot‖ ^ 2 :=
    korn_first_inequality_modelDomain hd hH u_rot
  have hstrain_rot := (isotropicElasticBilin_strain_coercive (Ω := H) hμ hbulk).right u_rot
  have hgrad_w_le : ‖sobolevGradL w‖ ^ 2 ≤ K ^ 2 * ‖sobolevGradL u‖ ^ 2 :=
    norm_sobolevGradL_le_of_linearShear_pullback L₀ hH'_eq hmp_L₀ hmp_L₀m hmp_H w u
      (fun _ ↦ rfl)
  rw [← hbilin_eq, ← hbilin_rot]
  rw [← hgrad_rot] at hgrad_w_le
  exact frozen_coercive_arith hc_el hK hKorn_rot hstrain_rot hgrad_w_le

private theorem pointwise_tensor_perturbation_le {d : ℕ} {c₀ : ℝ}
    {A0 At : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hpert : (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
      |At a α b β - A0 a α b β|) ≤ c₀ / 2)
    (G : Fin d → Fin d → ℝ) :
    (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        A0 a α b β * G a α * G b β) -
      (c₀ / 2) * (∑ a : Fin d, ∑ α : Fin d, G a α ^ 2) ≤
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        At a α b β * G a α * G b β := by
  let S : ℝ := ∑ a : Fin d, ∑ α : Fin d, G a α ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_le (a α b β : Fin d) : |G a α * G b β| ≤ S := by
    have ha : G a α ^ 2 ≤ S :=
      le_trans (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α))
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ a))
    have hb : G b β ^ 2 ≤ S :=
      le_trans (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ β))
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ b))
    rw [abs_mul]
    nlinarith [sq_nonneg (|G a α| - |G b β|), sq_abs (G a α), sq_abs (G b β)]
  have hdiff :
      |(∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        (At a α b β - A0 a α b β) * G a α * G b β)| ≤ (c₀ / 2) * S := by
    calc |(∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          (At a α b β - A0 a α b β) * G a α * G b β)|
        ≤ ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            |(At a α b β - A0 a α b β) * G a α * G b β| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            |At a α b β - A0 a α b β| * S := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun α _ ↦
            Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
          rw [mul_assoc, abs_mul]
          exact mul_le_mul_of_nonneg_left (hprod_le a α b β) (abs_nonneg _)
      _ = (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            |At a α b β - A0 a α b β|) * S := by
          simp_rw [← Finset.sum_mul]
      _ ≤ (c₀ / 2) * S := mul_le_mul_of_nonneg_right hpert hS_nn
  have hsum_diff :
      (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          At a α b β * G a α * G b β) -
      (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          A0 a α b β * G a α * G b β) =
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        (At a α b β - A0 a α b β) * G a α * G b β := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [(neg_abs_le _).trans_eq hsum_diff.symm]

private theorem blendedCoeff_coercive_step {d : ℕ}
    {H : Opens (EuclideanSpace ℝ (Fin d))} {c₀ M_A : ℝ}
    {A0 : Fin d → Fin d → Fin d → Fin d → ℝ}
    {Atilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hM_A_nn : 0 ≤ M_A)
    (hAtilde_cont : ∀ a α b β, Continuous (fun z ↦ Atilde z a α b β))
    (hM_A_bound : ∀ z a α b β, |Atilde z a α b β| ≤ M_A)
    (hpert_global : ∀ z, (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
      |Atilde z a α b β - A0 a α b β|) ≤ c₀ / 2)
    (w : SobolevH1Vec H)
    (hfrozen : c₀ * ‖sobolevGradL w‖ ^ 2 ≤
      ∫ z in (H : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          A0 a α b β * w1pPartialDerivL α (w a) z * w1pPartialDerivL β (w b) z) :
    (c₀ / 2) * ‖sobolevGradL w‖ ^ 2 ≤
      ∫ z in (H : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          Atilde z a α b β * w1pPartialDerivL α (w a) z * w1pPartialDerivL β (w b) z := by
  have hint_prod (a α b β : Fin d) (c : EuclideanSpace ℝ (Fin d) → ℝ)
      (hc_cont : Continuous c) (hc_bdd : ∀ z, |c z| ≤ M_A + |A0 a α b β|) :
      Integrable (fun z ↦ c z * w1pPartialDerivL α (w a) z * w1pPartialDerivL β (w b) z)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hmul := (Lp.memLp (w1pPartialDerivL α (w a))).integrable_mul
      (Lp.memLp (w1pPartialDerivL β (w b)))
    refine Integrable.mono' (hmul.norm.const_mul (M_A + |A0 a α b β|)) ?_ ?_
    · exact ((hc_cont.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
    · filter_upwards with z
      rw [mul_assoc, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc_bdd z) (norm_nonneg _)
  have hint_Atilde : Integrable (fun z ↦
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        Atilde z a α b β * w1pPartialDerivL α (w a) z * w1pPartialDerivL β (w b) z)
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun α _ ↦
      integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun β _ ↦
        hint_prod a α b β (fun z ↦ Atilde z a α b β) (hAtilde_cont a α b β)
          (fun z ↦ (hM_A_bound z a α b β).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hint_A0 : Integrable (fun z ↦
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        A0 a α b β * w1pPartialDerivL α (w a) z * w1pPartialDerivL β (w b) z)
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun α _ ↦
      integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun β _ ↦
        hint_prod a α b β (fun _ ↦ A0 a α b β) continuous_const
          (fun _ ↦ le_add_of_nonneg_left hM_A_nn)
  have hint_grad : Integrable (fun z ↦ (c₀ / 2) * ∑ a : Fin d, ∑ α : Fin d,
      (w1pPartialDerivL α (w a) z) ^ 2)
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) :=
    Integrable.const_mul (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun α _ ↦
      ((Lp.memLp (w1pPartialDerivL α (w a))).norm.integrable_sq).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])) _
  have hpt_le (z : EuclideanSpace ℝ (Fin d)) :
      (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        A0 a α b β * w1pPartialDerivL α (w a) z * w1pPartialDerivL β (w b) z) -
        (c₀ / 2) * (∑ a : Fin d, ∑ α : Fin d, (w1pPartialDerivL α (w a) z) ^ 2) ≤
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        Atilde z a α b β * w1pPartialDerivL α (w a) z * w1pPartialDerivL β (w b) z :=
    pointwise_tensor_perturbation_le (hpert_global z) (fun a α ↦ w1pPartialDerivL α (w a) z)
  have hint_le := integral_mono (hint_A0.sub hint_grad) hint_Atilde hpt_le
  dsimp only [Pi.sub_apply] at hint_le
  rw [integral_sub hint_A0 hint_grad, integral_const_mul,
    ← norm_sobolevGradL_sq_eq_integral w] at hint_le
  linarith

private theorem continuous_sum_fin {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  exact Finset.induction_on Finset.univ (by simp [continuous_const]) fun i s hi ih ↦ by
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [heq]
    exact (hf i).add ih

/-- **Convex-blended globally coercive, globally Lipschitz elasticity tensor `Ã`**:
given a `C^2` graph profile `ψ` and a target radius `R > 0`, there exist `r_s ∈ (0, R]`,
coercivity constant `c₁ > 0`, global bound `M_A ≥ 0`, global Lipschitz constant `L_A ≥ 0`,
and a symmetric tensor `Ã` that agrees with `lameShearCoeff hd μ lam ψ` on `ball 0 (r_s / 2)`,
is globally coercive on `H` (either `euclideanUpperHalfSpaceOpens d` or `⊤`), and is globally
bounded and globally Lipschitz on all of `ℝ^d`. -/
theorem exists_lameBlendedCoeff {d : ℕ} (hd : 0 < d) {μ lam R : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) (hR : 0 < R)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (2 : ℕ) ψ)
    {H : Opens (EuclideanSpace ℝ (Fin d))}
    (hH : H = euclideanUpperHalfSpaceOpens d ∨ H = ⊤) :
    ∃ (r_s c₁ M_A L_A : ℝ)
      (Atilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ),
      0 < r_s ∧ r_s ≤ R ∧ 0 < c₁ ∧ 0 ≤ M_A ∧ 0 ≤ L_A ∧
      (∀ z a α b β, Atilde z a α b β = Atilde z b β a α) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (r_s / 2), ∀ a α b β,
        Atilde z a α b β = lameShearCoeff hd μ lam ψ z a α b β) ∧
      (∀ z a α b β, |Atilde z a α b β| ≤ M_A) ∧
      (∀ x y a α b β, |Atilde x a α b β - Atilde y a α b β| ≤ L_A * ‖x - y‖) ∧
      (∀ a α b β, ContDiff ℝ 1 (fun z ↦ Atilde z a α b β)) ∧
      (∀ w : SobolevH1Vec H,
        c₁ * ‖sobolevGradL w‖ ^ 2 ≤
          ∫ z in (H : Set (EuclideanSpace ℝ (Fin d))),
            ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
              Atilde z a α b β * w1pPartialDerivL α (w a) z * w1pPartialDerivL β (w b) z) := by
  obtain ⟨c₀, hc₀, hcoerc0⟩ := lameShear_frozen_coercive hd hμ hbulk ψ hH
  let A : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ :=
    lameShearCoeff hd μ lam ψ
  have hA_c1 (a α b β : Fin d) : ContDiff ℝ (1 : ℕ) (fun z ↦ A z a α b β) :=
    contDiff_lameShearCoeff (n := 1) hd μ lam hψ a α b β
  let err : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, |A z a α b β - A 0 a α b β|
  have herr_cont : Continuous err :=
    continuous_sum_fin fun a ↦ continuous_sum_fin fun α ↦
      continuous_sum_fin fun b ↦ continuous_sum_fin fun β ↦
        ((hA_c1 a α b β).continuous.sub continuous_const).abs
  have herr_0 : err 0 = 0 := by simp [err]
  have hball : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₁,
      err z ≤ c₀ / 2 := by
    rw [Metric.continuous_iff] at herr_cont
    obtain ⟨δ, hδ, hmap⟩ := herr_cont 0 (c₀ / 2) (half_pos hc₀)
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hlt := hmap z (by simpa [Metric.mem_ball] using hz)
    rw [herr_0, Real.dist_eq, sub_zero, abs_of_nonneg] at hlt
    · exact hlt.le
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨r₁, hr₁, herr_le⟩ := hball
  let r_s : ℝ := min R r₁
  have hr_s : 0 < r_s := lt_min hR hr₁
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨r_s / 2, 3 * r_s / 4, by positivity, by linarith⟩
  let Atilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ :=
    fun z a α b β ↦ A 0 a α b β + χ z * (A z a α b β - A 0 a α b β)
  have hAtilde_c1 (a α b β : Fin d) : ContDiff ℝ 1 (fun z ↦ Atilde z a α b β) :=
    contDiff_const.add (χ.contDiff.mul ((hA_c1 a α b β).sub contDiff_const))
  have hAtilde_symm (z : EuclideanSpace ℝ (Fin d)) (a α b β : Fin d) :
      Atilde z a α b β = Atilde z b β a α := by
    simp only [Atilde, A, lameShearCoeff_symm]
  have hAtilde_eq (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ ball 0 (r_s / 2))
      (a α b β : Fin d) : Atilde z a α b β = A z a α b β := by
    have hχ1 : χ z = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp only [Atilde, hχ1, one_mul, add_sub_cancel]
  have hAtilde_const_out (z : EuclideanSpace ℝ (Fin d)) (hz : 3 * r_s / 4 ≤ ‖z‖)
      (a α b β : Fin d) : Atilde z a α b β = A 0 a α b β := by
    have hχ0 : χ z = 0 := χ.zero_of_le_dist (by simpa [dist_eq_norm] using hz)
    simp only [Atilde, hχ0, zero_mul, add_zero]
  have hbound_each (a α b β : Fin d) :
      ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
        (∀ z, |Atilde z a α b β| ≤ M) ∧
        (∀ x y, |Atilde x a α b β - Atilde y a α b β| ≤ L * ‖x - y‖) := by
    let Kset : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 (3 * r_s / 4 + 1)
    have hK_cpt : IsCompact Kset := isCompact_closedBall _ _
    have hK_ne : Kset.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨zM, -, hMmax⟩ := hK_cpt.exists_isMaxOn hK_ne
      (hAtilde_c1 a α b β).continuous.abs.continuousOn
    obtain ⟨zL, -, hLmax⟩ := hK_cpt.exists_isMaxOn hK_ne
      ((hAtilde_c1 a α b β).continuous_fderiv one_ne_zero).norm.continuousOn
    refine ⟨max |Atilde zM a α b β| |A 0 a α b β|,
      ‖fderiv ℝ (fun z ↦ Atilde z a α b β) zL‖,
      le_trans (abs_nonneg _) (le_max_left _ _), norm_nonneg _, fun z ↦ ?_, fun x y ↦ ?_⟩
    · by_cases hz : ‖z‖ ≤ 3 * r_s / 4 + 1
      · exact (hMmax (mem_closedBall_zero_iff.mpr hz)).trans (le_max_left _ _)
      · rw [hAtilde_const_out z (by linarith) a α b β]
        exact le_max_right _ _
    · have hfd_le : ∀ z, ‖fderiv ℝ (fun w ↦ Atilde w a α b β) z‖ ≤
          ‖fderiv ℝ (fun w ↦ Atilde w a α b β) zL‖ := fun z ↦ by
        by_cases hz : ‖z‖ ≤ 3 * r_s / 4 + 1
        · exact hLmax (mem_closedBall_zero_iff.mpr hz)
        · have hloc : (fun w ↦ Atilde w a α b β) =ᶠ[𝓝 z] fun _ ↦ A 0 a α b β := by
            filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_norm)
              (show 3 * r_s / 4 < ‖z‖ by linarith)] with w hw
            exact hAtilde_const_out w hw.le a α b β
          rw [hloc.fderiv_eq, fderiv_const_apply, norm_zero]
          exact norm_nonneg _
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ ((hAtilde_c1 a α b β).differentiable one_ne_zero z))
          (fun z _ ↦ hfd_le z) (mem_univ y) (mem_univ x)
  choose M_each L_each hM_nn hL_nn hM_le hL_le using hbound_each
  let M_A : ℝ := ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, M_each a α b β
  let L_A : ℝ := ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, L_each a α b β
  have hM_A_nn : 0 ≤ M_A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM_nn _ _ _ _
  have hL_A_nn : 0 ≤ L_A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hL_nn _ _ _ _
  have hM_A_bound (z : EuclideanSpace ℝ (Fin d)) (a α b β : Fin d) :
      |Atilde z a α b β| ≤ M_A := by
    refine (hM_le a α b β z).trans ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun a' ↦ ∑ α' : Fin d, ∑ b' : Fin d, ∑ β' : Fin d, M_each a' α' b' β')
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hM_nn _ _ _ _) (Finset.mem_univ a))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun α' ↦ ∑ b' : Fin d, ∑ β' : Fin d, M_each a α' b' β')
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM_nn _ _ _ _)
      (Finset.mem_univ α))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun b' ↦ ∑ β' : Fin d, M_each a α b' β')
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM_nn _ _ _ _) (Finset.mem_univ b))
    exact Finset.single_le_sum (f := fun β' ↦ M_each a α b β')
      (fun _ _ ↦ hM_nn _ _ _ _) (Finset.mem_univ β)
  have hL_A_bound (x y : EuclideanSpace ℝ (Fin d)) (a α b β : Fin d) :
      |Atilde x a α b β - Atilde y a α b β| ≤ L_A * ‖x - y‖ := by
    refine (hL_le a α b β x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun a' ↦ ∑ α' : Fin d, ∑ b' : Fin d, ∑ β' : Fin d, L_each a' α' b' β')
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hL_nn _ _ _ _) (Finset.mem_univ a))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun α' ↦ ∑ b' : Fin d, ∑ β' : Fin d, L_each a α' b' β')
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hL_nn _ _ _ _)
      (Finset.mem_univ α))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun b' ↦ ∑ β' : Fin d, L_each a α b' β')
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hL_nn _ _ _ _) (Finset.mem_univ b))
    exact Finset.single_le_sum (f := fun β' ↦ L_each a α b β')
      (fun _ _ ↦ hL_nn _ _ _ _) (Finset.mem_univ β)
  have hpert_global (z : EuclideanSpace ℝ (Fin d)) :
      (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        |Atilde z a α b β - A 0 a α b β|) ≤ c₀ / 2 := by
    by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r_s
    · have hle : (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          |Atilde z a α b β - A 0 a α b β|) ≤ err z := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun α _ ↦
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
        simp only [Atilde, add_sub_cancel_left, abs_mul, abs_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
      exact hle.trans (herr_le z (Metric.ball_subset_ball (min_le_right R r₁) hz))
    · have hnorm : 3 * r_s / 4 ≤ ‖z‖ := by
        rw [mem_ball_zero_iff, not_lt] at hz; linarith
      have h0 : (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          |Atilde z a α b β - A 0 a α b β|) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun α _ ↦
          Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
        rw [hAtilde_const_out z hnorm a α b β, sub_self, abs_zero]
      rw [h0]; positivity
  refine ⟨r_s, c₀ / 2, M_A, L_A, Atilde, hr_s, min_le_left R r₁, half_pos hc₀,
    hM_A_nn, hL_A_nn, hAtilde_symm, hAtilde_eq, hM_A_bound, hL_A_bound, hAtilde_c1, fun w ↦ ?_⟩
  have hfrozen := hcoerc0 w
  simp_rw [lameShearForm_eq_sum_coeff hd μ lam ψ 0] at hfrozen
  exact blendedCoeff_coercive_step hM_A_nn (fun a α b β ↦ (hAtilde_c1 a α b β).continuous)
    hM_A_bound hpert_global w hfrozen

end LameShearTensor

end PaperLib.Analysis.PDE
