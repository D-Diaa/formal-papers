/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Schauder.LowerOrderOperator
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace

/-!
# Coordinate-Matrix Bridges and Inner-Product Lower-Order Schauder Estimates

This module connects continuous linear endomorphisms `A : E →L[ℝ] E` on Euclidean space
`E = EuclideanSpace ℝ (Fin n)` to their orthonormal-basis coordinate matrices, and extends the
scaled interior `C^{2,α}` Schauder estimate (`0 < α < 1`) to non-divergence operators written with
inner-product drift `⟪b y, ∇ u y⟫_ℝ` and constant zeroth-order term `-c * u y`.

## Main declarations

* `PaperLib.PDE.Schauder.operatorMatrix`: coordinate matrix of `A : E →L[ℝ] E` in the standard
  orthonormal basis.
* `PaperLib.PDE.Schauder.operatorMatrix_mulVec_dotProduct`,
  `PaperLib.PDE.Schauder.operatorMatrix_toQuadraticForm'`: quadratic-form and matrix-vector
  product identities for `operatorMatrix`.
* `PaperLib.PDE.Schauder.trace_comp_fderiv_gradient_eq_sum`: trace expansion
  `tr(A ∘ D(∇ u)(y)) = ∑ᵢ ∑ⱼ (operatorMatrix A)_{ij} D²u(y)(eᵢ, eⱼ)` for symmetric `A`.
* `PaperLib.PDE.Schauder.holderOnWith_operatorMatrix_entry`: entrywise `C^{0,α}` Hölder bound for
  `operatorMatrix (A y)` for arbitrary `α : ℝ≥0`.
* `PaperLib.PDE.Schauder.uniformlyEllipticOn_operatorMatrix`: uniform ellipticity of
  `y ↦ operatorMatrix (A y)` with sharp constants `lam ≤ Lam`.
* `PaperLib.PDE.Schauder.exists_holderOnWith_iteratedFDeriv_two_closedBall_innerDrift`:
  fixed-radius interior `C^{2,α}` Schauder estimate (`0 < α < 1`) with bounded `C^{0,α}` drift
  and constant zeroth-order term.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Gradient

namespace PaperLib.PDE.Schauder

/-! ### Orthonormal-basis matrix bridges -/

section CoordHelpers

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Coordinate matrix of a continuous linear endomorphism `A : E →L[ℝ] E` in the standard
orthonormal basis. -/
@[expose] def operatorMatrix (A : E →L[ℝ] E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ⟪A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ

/-- Entry evaluation of `operatorMatrix`. -/
@[simp] lemma operatorMatrix_apply (A : E →L[ℝ] E) (i j : Fin n) :
    operatorMatrix A i j = ⟪A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := rfl

private lemma operatorMatrix_apply_eq (A : E →L[ℝ] E) (i j : Fin n) :
    operatorMatrix A i j = (A (EuclideanSpace.single j 1)) i := by
  rw [operatorMatrix_apply, EuclideanSpace.inner_single_right]; simp

private lemma trace_toLinearMap_eq_operatorMatrix_trace (A : E →L[ℝ] E) :
    LinearMap.trace ℝ E A.toLinearMap = (operatorMatrix A).trace := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap = operatorMatrix A := by
    ext i j
    rw [LinearMap.toMatrix_apply, operatorMatrix_apply_eq]
    simp [b, EuclideanSpace.basisFun_apply]
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis A.toLinearMap, hmat]

/-- Inner product `⟪A ξ, η⟫` expressed via the coordinate matrix action `operatorMatrix A *ᵥ ξ`. -/
lemma operatorMatrix_mulVec_dotProduct (A : E →L[ℝ] E) (η ξ : E) :
    η.ofLp ⬝ᵥ (operatorMatrix A *ᵥ ξ.ofLp) = ⟪A ξ, η⟫_ℝ := by
  have h1 : ∀ i : Fin n, (operatorMatrix A *ᵥ ξ.ofLp) i = (A ξ).ofLp i := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    have hexp : ξ = ∑ j : Fin n, ξ.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hexp]
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, WithLp.ofLp_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [operatorMatrix_apply, EuclideanSpace.inner_single_right]
    simp [mul_comm]
  rw [dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h1 i]

/-- Quadratic form of `operatorMatrix A` evaluated at `ξ` equals `⟪A ξ, ξ⟫`. -/
lemma operatorMatrix_toQuadraticForm' (A : E →L[ℝ] E) (ξ : E) :
    (operatorMatrix A).toQuadraticForm' ξ = ⟪A ξ, ξ⟫_ℝ := by
  rw [Matrix.toQuadraticForm'_apply]
  exact operatorMatrix_mulVec_dotProduct A ξ ξ

/-- Expansion of `tr(A ∘ D(∇ u)(y))` in the standard orthonormal basis for symmetric `A`. -/
lemma trace_comp_fderiv_gradient_eq_sum {A : E →L[ℝ] E} (hA : A.toLinearMap.IsSymmetric)
    {u : E → ℝ} {y : E} (hu : ContDiffAt ℝ 2 u y) :
    LinearMap.trace ℝ E ((A ∘L fderiv ℝ (∇ u) y).toLinearMap) =
      ∑ i : Fin n, ∑ j : Fin n, operatorMatrix A i j •
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [trace_toLinearMap_eq_operatorMatrix_trace, Matrix.trace]
  simp only [Matrix.diag_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [operatorMatrix_apply, ContinuousLinearMap.comp_apply]
  have hsym := hA (fderiv ℝ (∇ u) y (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)
  change ⟪A (fderiv ℝ (∇ u) y (EuclideanSpace.single i 1)), EuclideanSpace.single i 1⟫_ℝ =
    ⟪fderiv ℝ (∇ u) y (EuclideanSpace.single i 1), A (EuclideanSpace.single i 1)⟫_ℝ at hsym
  rw [hsym]
  have hexp : A (EuclideanSpace.single i 1) =
      ∑ j : Fin n, operatorMatrix A i j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp only [operatorMatrix_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hki := hA (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
    change ⟪A (EuclideanSpace.single k 1), EuclideanSpace.single i 1⟫_ℝ =
      ⟪EuclideanSpace.single k 1, A (EuclideanSpace.single i 1)⟫_ℝ at hki
    rw [hki, real_inner_comm, EuclideanSpace.inner_single_right]
    simp
  conv_lhs => rw [hexp]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right]
  congr 1
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : fderiv ℝ (∇ u) y =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ u) y) := by
    change fderiv ℝ ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ u) y = _
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp y
      hdiff.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)),
    EuclideanSpace.single j 1⟫_ℝ = _
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Entrywise `α`-Hölder continuity of `y ↦ operatorMatrix (A y)` for any `α : ℝ≥0`. -/
lemma holderOnWith_operatorMatrix_entry {s : Set E} {A : E → (E →L[ℝ] E)} {K α : ℝ≥0}
    (hA : HolderOnWith K α A s) (i j : Fin n) :
    HolderOnWith K α (fun y ↦ operatorMatrix (A y) i j) s := by
  rw [holderOnWith_iff_dist_le]
  intro y₁ hy₁ y₂ hy₂
  rw [Real.dist_eq, operatorMatrix_apply, operatorMatrix_apply, ← inner_sub_left]
  set ei : E := EuclideanSpace.single i (1 : ℝ)
  set ej : E := EuclideanSpace.single j (1 : ℝ)
  have h1 : ‖ei‖ = 1 := by
    have hsq : ‖ei‖ ^ 2 = 1 := by
      dsimp only [ei]; rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]; simp
    nlinarith [norm_nonneg ei]
  have h2 : ‖ej‖ = 1 := by
    have hsq : ‖ej‖ ^ 2 = 1 := by
      dsimp only [ej]; rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]; simp
    nlinarith [norm_nonneg ej]
  have hdist := hA.dist_le hy₁ hy₂
  rw [dist_eq_norm] at hdist
  calc |⟪A y₁ ej - A y₂ ej, ei⟫_ℝ|
      ≤ ‖(A y₁ - A y₂) ej‖ * ‖ei‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖A y₁ - A y₂‖ * ‖ej‖) * ‖ei‖ := by gcongr; exact (A y₁ - A y₂).le_opNorm ej
    _ = ‖A y₁ - A y₂‖ := by rw [h1, h2, mul_one, mul_one]
    _ ≤ (K : ℝ) * dist y₁ y₂ ^ (α : ℝ) := hdist

/-- Uniform ellipticity of the coordinate-matrix field `y ↦ operatorMatrix (A y)` on `s` from
coercivity `lam * ‖w‖^2 ≤ ⟪A y w, w⟫` and operator-norm bound `‖A y‖ ≤ Lam`. -/
lemma uniformlyEllipticOn_operatorMatrix {s : Set E} {A : E → (E →L[ℝ] E)}
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hbound : ∀ y ∈ s, (∀ w : E, lam * ‖w‖ ^ 2 ≤ ⟪A y w, w⟫_ℝ) ∧ ‖A y‖ ≤ Lam) :
    TauCeti.PDE.UniformlyEllipticOn s (fun y ↦ operatorMatrix (A y)) lam Lam := by
  rw [TauCeti.PDE.uniformlyEllipticOn_iff]
  refine ⟨hlam, hLam, fun y hy ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [operatorMatrix_toQuadraticForm']
    exact (hbound y hy).1 ξ
  · rw [operatorMatrix_mulVec_dotProduct]
    calc |⟪A y ξ, η⟫_ℝ|
        ≤ ‖A y ξ‖ * ‖η‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A y‖ * ‖ξ‖) * ‖η‖ := by gcongr; exact (A y).le_opNorm ξ
      _ ≤ (Lam * ‖ξ‖) * ‖η‖ := by gcongr; exact (hbound y hy).2
      _ = Lam * ‖η‖ * ‖ξ‖ := by ring

end CoordHelpers

/-! ### Fixed-radius scaled Schauder estimate with inner-product drift -/

section InnerProductSchauder

/-- **Fixed-radius interior `C^{2,α}` Schauder estimate with inner-product drift and constant
mass** on `ℝ^{m+1}` for arbitrary Hölder exponent `0 < α < 1`. The constant `C ≥ 0` depends only
on `m`, `α`, `r`, `lam`, `Lam`, `Ka`, `Mb`, `Kb`, and `|c|`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_innerDrift {m : ℕ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {r : ℝ} (hr : 0 < r) (lam Lam : ℝ) (Ka Mb Kb : ℝ≥0) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {Mu K : ℝ≥0}
        {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        TauCeti.PDE.UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
        (∀ i j, HolderOnWith Ka α (fun y ↦ a y i j) (ball x₀ (2 * r))) →
        (∀ y ∈ ball x₀ (2 * r), ‖b y‖ ≤ Mb) →
        HolderOnWith Kb α b (ball x₀ (2 * r)) →
        ContDiffOn ℝ 2 u (ball x₀ (2 * r)) →
        (∀ y ∈ ball x₀ (2 * r), |u y| ≤ Mu) →
        (∀ ρ < 2 * r, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
        HolderOnWith K α
          (fun y ↦ ∑ i, ∑ j, a y i j • fderiv ℝ (fderiv ℝ u) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ⟪b y, ∇ u y⟫_ℝ - c * u y) (ball x₀ (2 * r)) →
        HolderOnWith (C * (Mu + K)).toNNReal α
          (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  let M : ℝ≥0 := max Ka (max Mb (max Kb |c|.toNNReal))
  obtain ⟨C₁, hC₁, hEst⟩ :=
    _root_.PDE.Schauder.exists_holderOnWith_iteratedFDeriv_two_closedBall_fixedRadius
      (n := m) hα hα1 lam Lam M hr
  let S : ℝ := max (r ^ (-(2 + (α : ℝ)))) 1
  have hS : 0 ≤ S := by positivity
  refine ⟨C₁ * S, by positivity, ?_⟩
  intro a b x₀ Mu K u hEll hKa hbM hbH hu hMu hV hK
  have hM_Ka : Ka ≤ M := le_max_left _ _
  have hM_Mb : Mb ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_Kb : Kb ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM_c : |c|.toNNReal ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hc_bd : ∀ y ∈ ball x₀ (2 * r), |(-c : ℝ)| ≤ (M : ℝ) := fun y _ ↦ by
    rw [abs_neg]
    exact (Real.le_coe_toNNReal |c|).trans (NNReal.coe_le_coe.2 hM_c)
  have hc_hol : HolderOnWith M α (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ -c)
      (ball x₀ (2 * r)) := fun y₁ _ y₂ _ ↦ by
    simp [edist_self]
  have hop_eq : ∀ y,
      TauCeti.PDE.nonDivergenceOp a b (fun _ ↦ -c) u y =
        ∑ i, ∑ j, a y i j • fderiv ℝ (fderiv ℝ u) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ⟪b y, ∇ u y⟫_ℝ - c * u y := fun y ↦ by
    rw [TauCeti.PDE.nonDivergenceOp_apply]
    have hgrad : fderiv ℝ u y (b y) = ⟪b y, ∇ u y⟫_ℝ := by
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
    simp only [smul_eq_mul, hgrad]
    ring
  have hK' : HolderOnWith K α (TauCeti.PDE.nonDivergenceOp a b (fun _ ↦ -c) u)
      (ball x₀ (2 * r)) := fun y₁ hy₁ y₂ hy₂ ↦ by
    rw [hop_eq y₁, hop_eq y₂]
    exact hK y₁ hy₁ y₂ hy₂
  have hres := hEst hEll (fun i j ↦ (hKa i j).mono_const hM_Ka)
    (fun y hy ↦ (hbM y hy).trans (NNReal.coe_le_coe.2 hM_Mb)) (hbH.mono_const hM_Kb)
    hc_bd hc_hol hu hMu hV hK'
  refine hres.mono_const ?_
  rw [← NNReal.coe_le_coe]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hrpow : r ^ (-(2 + (α : ℝ))) ≤ S := le_max_left _ _
  have h1S : (1 : ℝ) ≤ S := le_max_right _ _
  have hMu_le : r ^ (-(2 + (α : ℝ))) * (Mu : ℝ) ≤ S * Mu :=
    mul_le_mul_of_nonneg_right hrpow Mu.coe_nonneg
  have hK_le : (K : ℝ) ≤ S * K := by nlinarith [K.coe_nonneg]
  calc C₁ * (r ^ (-(2 + (α : ℝ))) * Mu + K)
      ≤ C₁ * (S * Mu + S * K) := mul_le_mul_of_nonneg_left (add_le_add hMu_le hK_le) hC₁
    _ = C₁ * S * (Mu + K) := by ring

end InnerProductSchauder

end PaperLib.PDE.Schauder
