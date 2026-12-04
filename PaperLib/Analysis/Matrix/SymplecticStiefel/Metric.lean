/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.Analysis.Matrix.SymplecticStiefel.Basic

/-!
# Symplectic Stiefel Manifold: Canonical-Like and Euclidean Riemannian Metrics

This module develops the Riemannian geometry of the real symplectic Stiefel manifold
`Matrix.symplecticStiefel m l ℝ` in `namespace PaperLib.Matrix`, building on
`PaperLib.Analysis.Matrix.SymplecticStiefel.Basic`. All results are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.Matrix.spCanonicalNormalSubspace`, `PaperLib.Matrix.spCanonicalMetric`,
  `PaperLib.Matrix.spCanonicalProjPerp`, `PaperLib.Matrix.spCanonicalProj`,
  `PaperLib.Matrix.spCanonicalG`, `PaperLib.Matrix.spCanonicalH`,
  `PaperLib.Matrix.spCanonicalS`, `PaperLib.Matrix.spCanonicalGrad`: canonical-like normal
  subspace, Riemannian metric, orthogonal projections, metric matrix, Hamiltonian factors, and
  canonical-like Riemannian gradient.
* `PaperLib.Matrix.spEuclideanMetric`, `PaperLib.Matrix.spEuclideanNormalSubspace`,
  `PaperLib.Matrix.spEuclideanProjPerp`, `PaperLib.Matrix.spEuclideanProj`,
  `PaperLib.Matrix.spEuclideanGrad`: Euclidean Frobenius metric, normal subspace, Lyapunov-based
  projections, and Euclidean Riemannian gradient.

## Main results

* `PaperLib.Matrix.spCanonicalMetric_symm`,
  `PaperLib.Matrix.spCanonicalMetric_eq_trace_complement`,
  `PaperLib.Matrix.spCanonicalMetric_eq_trace_of_decomp`,
  `PaperLib.Matrix.spCanonicalMetric_nonneg`, `PaperLib.Matrix.spCanonicalMetric_eq_zero_iff`,
  `PaperLib.Matrix.spCanonicalMetric_pos`,
  `PaperLib.Matrix.spCanonicalMetric_eq_zero_of_mem_tangent_of_mem_normal`: symmetry, complement
  evaluation, positive definiteness, and tangent-normal orthogonality of the canonical-like metric.
* `PaperLib.Matrix.spCanonicalProjPerp_mem_spCanonicalNormalSubspace`,
  `PaperLib.Matrix.spCanonicalProj_mem_spTangentSubspace`,
  `PaperLib.Matrix.spCanonicalProj_eq_self_of_mem`, `PaperLib.Matrix.spCanonicalProj_idempotent`,
  `PaperLib.Matrix.spCanonicalProj_eq_zero_iff_mem_spCanonicalNormalSubspace`,
  `PaperLib.Matrix.mem_spCanonicalNormalSubspace_iff_forall_spCanonicalMetric_eq_zero`: canonical
  projection identities and orthogonal-complement characterization of the normal subspace.
* `PaperLib.Matrix.spCanonicalMetric_eq_trace_spCanonicalG`,
  `PaperLib.Matrix.posDef_spCanonicalG`, `PaperLib.Matrix.isSymm_spCanonicalH`,
  `PaperLib.Matrix.spCanonicalS_skewAdjoint`,
  `PaperLib.Matrix.spCanonicalS_mul_eq_spCanonicalGrad`,
  `PaperLib.Matrix.spCanonicalGrad_mem_spTangentSubspace`,
  `PaperLib.Matrix.spCanonicalMetric_spCanonicalGrad`: positive-definite metric matrix, Hamiltonian
  factor identities, and characteristic identity of the canonical-like Riemannian gradient.
* `PaperLib.Matrix.spEuclideanMetric_eq_zero_of_mem_tangent_of_mem_normal`,
  `PaperLib.Matrix.spEuclideanProjPerp_mem_spEuclideanNormalSubspace`,
  `PaperLib.Matrix.spEuclideanProj_mem_spTangentSubspace`,
  `PaperLib.Matrix.spEuclideanGrad_mem_spTangentSubspace`,
  `PaperLib.Matrix.spEuclideanProj_idempotent`,
  `PaperLib.Matrix.spEuclideanProj_eq_zero_iff_mem_spEuclideanNormalSubspace`,
  `PaperLib.Matrix.spEuclideanMetric_spEuclideanGrad`,
  `PaperLib.Matrix.mem_spEuclideanNormalSubspace_iff_forall_spEuclideanMetric_eq_zero`: Euclidean
  Frobenius orthogonality, Lyapunov-based projection properties, and Riemannian gradient identity.

## References

* Bin Gao, Nguyen Thanh Son, Pierre-Antoine Absil, and Tatjana Stykel, *Riemannian Optimization on
  the Symplectic Stiefel Manifold*, SIAM Journal on Optimization (2021),
  `doi:10.1137/20m1348522`.
* Alan Edelman, Tomás A. Arias, and Steven T. Smith, *The Geometry of Algorithms with Orthogonality
  Constraints*, SIAM Journal on Matrix Analysis and Applications (1998),
  `doi:10.1137/s0895479895290954`.
* Ernst Hairer, Christian Lubich, and Gerhard Wanner, *Geometric Numerical Integration*, Springer,
  2006, `doi:10.1007/3-540-30666-8`.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
-/

public section

open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Canonical-like metric, projections, and Riemannian gradient -/

section CanonicalMetric

private lemma trace_transpose_mul_comm {a b : Type*} [Fintype a] [Fintype b]
    (A B : Matrix a b ℝ) : (Aᵀ * B).trace = (Bᵀ * A).trace := by
  rw [← trace_transpose (Aᵀ * B), transpose_mul, transpose_transpose]

private lemma trace_transpose_mul_self_eq_zero_iff {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b ℝ) : (Aᵀ * A).trace = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsum : ∑ j : b, ∑ i : a, A i j * A i j = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply] using h
  have hj := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_self_nonneg (A i j)) |>.mp hsum
  ext i j; exact mul_self_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_self_nonneg (A i j)) |>.mp (hj j (Finset.mem_univ j)) i (Finset.mem_univ i))

private lemma trace_transpose_mul_self_nonneg {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b ℝ) : 0 ≤ (Aᵀ * A).trace := by
  have hsum : (Aᵀ * A).trace = ∑ j : b, ∑ i : a, A i j * A i j := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
  rw [hsum]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma trace_skew_mul_symm_eq_zero {r : Type*} [Fintype r] {A S : Matrix r r ℝ}
    (hA : Aᵀ = -A) (hS : S.IsSymm) : (A * S).trace = 0 := by
  have hneg : (A * S).trace = -(A * S).trace := calc
    (A * S).trace = ((A * S)ᵀ).trace := (trace_transpose _).symm
    _ = (S * (-A)).trace := by rw [transpose_mul, hA, hS.eq]
    _ = -(A * S).trace := by rw [Matrix.mul_neg, trace_neg, trace_mul_comm]
  linarith

section CanonicalNormal

/-- The canonical-like normal subspace `{X * stdSymplecticJ m ℝ * A | Aᵀ = -A}` at `X`. -/
def spCanonicalNormalSubspace {l m : Type*} [DecidableEq m] [Fintype m]
    (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) : Submodule ℝ (Matrix (l ⊕ l) (m ⊕ m) ℝ) where
  carrier := {N | ∃ A : Matrix (m ⊕ m) (m ⊕ m) ℝ, Aᵀ = -A ∧ N = X * stdSymplecticJ m ℝ * A}
  add_mem' := by rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩; exact
    ⟨A₁ + A₂, by rw [transpose_add, hA₁, hA₂, neg_add], by simp [Matrix.mul_add]⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' c := by rintro _ ⟨A, hA, rfl⟩; exact
    ⟨c • A, by rw [transpose_smul, hA, smul_neg], by simp [Matrix.mul_smul]⟩

theorem spCanonicalNormalSubspace_def {l m : Type*} [DecidableEq m] [Fintype m]
    (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    (spCanonicalNormalSubspace X : Set (Matrix (l ⊕ l) (m ⊕ m) ℝ)) =
      {N | ∃ A : Matrix (m ⊕ m) (m ⊕ m) ℝ, Aᵀ = -A ∧ N = X * stdSymplecticJ m ℝ * A} := by rfl

@[grind =] theorem mem_spCanonicalNormalSubspace_iff {l m : Type*} [DecidableEq m] [Fintype m]
    {X N : Matrix (l ⊕ l) (m ⊕ m) ℝ} : N ∈ spCanonicalNormalSubspace X ↔
      ∃ A : Matrix (m ⊕ m) (m ⊕ m) ℝ, Aᵀ = -A ∧ N = X * stdSymplecticJ m ℝ * A := by
  exact Iff.rfl

end CanonicalNormal

section CanonicalMetricDefs

variable {l m : Type*} [DecidableEq l] [DecidableEq m] [Fintype l] [Fintype m]

/-- The canonical-like metric `spCanonicalMetric ρ X Z₁ Z₂`. -/
noncomputable def spCanonicalMetric (ρ : ℝ) (X Z₁ Z₂ : Matrix (l ⊕ l) (m ⊕ m) ℝ) : ℝ :=
  let W₁ := Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z₁; let W₂ := Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z₂
  let P := (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ) - X * (Xᵀ * X)⁻¹ * Xᵀ
  let H₁ := P * (stdSymplecticJ l ℝ)ᵀ * (Z₁ - X * stdSymplecticJ m ℝ * W₁)
  let H₂ := P * (stdSymplecticJ l ℝ)ᵀ * (Z₂ - X * stdSymplecticJ m ℝ * W₂)
  (1 / ρ) * (W₁ᵀ * W₂).trace + (H₁ᵀ * H₂).trace

theorem spCanonicalMetric_def (ρ : ℝ) (X Z₁ Z₂ : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalMetric ρ X Z₁ Z₂ =
      let W₁ := Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z₁; let W₂ := Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z₂
      let P := (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ) - X * (Xᵀ * X)⁻¹ * Xᵀ
      let H₁ := P * (stdSymplecticJ l ℝ)ᵀ * (Z₁ - X * stdSymplecticJ m ℝ * W₁)
      let H₂ := P * (stdSymplecticJ l ℝ)ᵀ * (Z₂ - X * stdSymplecticJ m ℝ * W₂)
      (1 / ρ) * (W₁ᵀ * W₂).trace + (H₁ᵀ * H₂).trace := by rfl

/-- Symmetry of `PaperLib.Matrix.spCanonicalMetric`. -/
theorem spCanonicalMetric_symm (ρ : ℝ) (X Z₁ Z₂ : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalMetric ρ X Z₁ Z₂ = spCanonicalMetric ρ X Z₂ Z₁ := by
  have h : ∀ (W₁ W₂ : Matrix (m ⊕ m) (m ⊕ m) ℝ) (H₁ H₂ : Matrix (l ⊕ l) (m ⊕ m) ℝ),
      (1 / ρ) * (W₁ᵀ * W₂).trace + (H₁ᵀ * H₂).trace =
        (1 / ρ) * (W₂ᵀ * W₁).trace + (H₂ᵀ * H₁).trace := fun W₁ W₂ H₁ H₂ ↦ by
    rw [trace_transpose_mul_comm W₁ W₂, trace_transpose_mul_comm H₁ H₂]
  rw [spCanonicalMetric_def, spCanonicalMetric_def]
  exact h _ _ _ _

/-- Equal expression `(1 / ρ) * (W₁ᵀ * W₂).trace + (K₁ᵀ * K₂).trace` along `X_perp`. -/
theorem spCanonicalMetric_eq_trace_complement {p : Type*} [DecidableEq p] [Fintype p]
    (ρ : ℝ) {X : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hX : X ∈ symplecticStiefel m l ℝ)
    {X_perp : Matrix (l ⊕ l) p ℝ} (hXO : Xᵀ * X_perp = 0) (hOO : X_perpᵀ * X_perp = 1)
    (hcard : Fintype.card (m ⊕ m) + Fintype.card p = Fintype.card (l ⊕ l))
    (Z₁ Z₂ : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalMetric ρ X Z₁ Z₂ =
      let W₁ := Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z₁; let W₂ := Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z₂
      let K₁ := X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * (Z₁ - X * stdSymplecticJ m ℝ * W₁)
      let K₂ := X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * (Z₂ - X * stdSymplecticJ m ℝ * W₂)
      (1 / ρ) * (W₁ᵀ * W₂).trace + (K₁ᵀ * K₂).trace := by
  rw [spCanonicalMetric_def, ← mul_transpose_mul_inv_add_complement_eq_one
    (mulVec_injective_of_mem_symplecticStiefel hX) hXO hOO hcard, add_sub_cancel_left]
  have hprod : ∀ A₁ A₂ : Matrix (l ⊕ l) (m ⊕ m) ℝ,
      (X_perp * X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * A₁)ᵀ *
          (X_perp * X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * A₂) =
        (X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * A₁)ᵀ *
          (X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * A₂) := fun A₁ A₂ ↦ by
    calc (X_perp * X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * A₁)ᵀ *
            (X_perp * X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * A₂)
        = (A₁ᵀ * ((stdSymplecticJ l ℝ)ᵀ)ᵀ * X_perp * (X_perpᵀ * X_perp)) *
            (X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * A₂) := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * A₁)ᵀ *
            (X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * A₂) := by
          rw [hOO, Matrix.mul_one]
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  dsimp only; rw [hprod]

/-- Evaluation of `PaperLib.Matrix.spCanonicalMetric` on decomposed vectors. -/
theorem spCanonicalMetric_eq_trace_of_decomp {p : Type*} [DecidableEq p] [Fintype p]
    (ρ : ℝ) {X : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hX : X ∈ symplecticStiefel m l ℝ)
    {X_perp : Matrix (l ⊕ l) p ℝ} (hXO : Xᵀ * X_perp = 0) (hOO : X_perpᵀ * X_perp = 1)
    (hcard : Fintype.card (m ⊕ m) + Fintype.card p = Fintype.card (l ⊕ l))
    (W₁ W₂ : Matrix (m ⊕ m) (m ⊕ m) ℝ) (K₁ K₂ : Matrix p (m ⊕ m) ℝ) :
    spCanonicalMetric ρ X (X * stdSymplecticJ m ℝ * W₁ + stdSymplecticJ l ℝ * X_perp * K₁)
      (X * stdSymplecticJ m ℝ * W₂ + stdSymplecticJ l ℝ * X_perp * K₂) =
      (1 / ρ) * (W₁ᵀ * W₂).trace + (K₁ᵀ * K₂).trace := by
  rw [spCanonicalMetric_eq_trace_complement ρ hX hXO hOO hcard]
  have hW : ∀ (W : Matrix (m ⊕ m) (m ⊕ m) ℝ) (K : Matrix p (m ⊕ m) ℝ),
      Xᵀ * (stdSymplecticJ l ℝ)ᵀ *
        (X * stdSymplecticJ m ℝ * W + stdSymplecticJ l ℝ * X_perp * K) = W := fun W K ↦ by
    have hXJtX : Xᵀ * (stdSymplecticJ l ℝ)ᵀ * X = -stdSymplecticJ m ℝ := by
      rw [transpose_stdSymplecticJ, Matrix.mul_neg, Matrix.neg_mul,
        mem_symplecticStiefel_iff.mp hX]
    calc Xᵀ * (stdSymplecticJ l ℝ)ᵀ *
            (X * stdSymplecticJ m ℝ * W + stdSymplecticJ l ℝ * X_perp * K)
        = (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * X) * stdSymplecticJ m ℝ * W +
            Xᵀ * ((stdSymplecticJ l ℝ)ᵀ * stdSymplecticJ l ℝ) * X_perp * K := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = W := by
          rw [hXJtX, Matrix.neg_mul, stdSymplecticJ_mul_stdSymplecticJ, neg_neg, Matrix.one_mul,
            transpose_stdSymplecticJ_mul_self, Matrix.mul_one, hXO, Matrix.zero_mul, add_zero]
  have hK : ∀ (W : Matrix (m ⊕ m) (m ⊕ m) ℝ) (K : Matrix p (m ⊕ m) ℝ),
      X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ *
        ((X * stdSymplecticJ m ℝ * W + stdSymplecticJ l ℝ * X_perp * K) -
          X * stdSymplecticJ m ℝ * W) = K := fun W K ↦ by
    rw [add_sub_cancel_left]
    calc X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * (stdSymplecticJ l ℝ * X_perp * K)
        = (X_perpᵀ * ((stdSymplecticJ l ℝ)ᵀ * stdSymplecticJ l ℝ)) * X_perp * K := by
          simp only [Matrix.mul_assoc]
      _ = K := by rw [transpose_stdSymplecticJ_mul_self, Matrix.mul_one, hOO, Matrix.one_mul]
  dsimp only; rw [hW W₁ K₁, hW W₂ K₂, hK W₁ K₁, hK W₂ K₂]

/-- Nonnegativity of `PaperLib.Matrix.spCanonicalMetric` for `0 ≤ ρ`. -/
theorem spCanonicalMetric_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    0 ≤ spCanonicalMetric ρ X Z Z :=
  add_nonneg (mul_nonneg (one_div_nonneg.mpr hρ) (trace_transpose_mul_self_nonneg _))
    (trace_transpose_mul_self_nonneg _)

/-- Positive definiteness of `PaperLib.Matrix.spCanonicalMetric` for `0 < ρ`. -/
theorem spCanonicalMetric_eq_zero_iff {ρ : ℝ} (hρ : 0 < ρ) (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalMetric ρ X Z Z = 0 ↔ Z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0, spCanonicalMetric_def]⟩
  rw [spCanonicalMetric_def] at h0; dsimp only at h0
  set W := Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z
  set H := (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * (stdSymplecticJ l ℝ)ᵀ * (Z - X * stdSymplecticJ m ℝ * W)
  have h1 : 0 ≤ (1 / ρ) * (Wᵀ * W).trace :=
    mul_nonneg (one_div_pos.mpr hρ).le (trace_transpose_mul_self_nonneg _)
  have h2 : 0 ≤ (Hᵀ * H).trace := trace_transpose_mul_self_nonneg _
  have hW : W = 0 := (trace_transpose_mul_self_eq_zero_iff _).mp
    ((mul_eq_zero.mp (by linarith : (1 / ρ) * (Wᵀ * W).trace = 0)).resolve_left
      (one_div_pos.mpr hρ).ne')
  have hH : (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * (stdSymplecticJ l ℝ)ᵀ * Z = 0 := by
    have hh := (trace_transpose_mul_self_eq_zero_iff _).mp (by linarith : (Hᵀ * H).trace = 0)
    dsimp only [H] at hh; rwa [hW, Matrix.mul_zero, sub_zero] at hh
  have hJtZ : (stdSymplecticJ l ℝ)ᵀ * Z = 0 := by
    calc (stdSymplecticJ l ℝ)ᵀ * Z
        = X * (Xᵀ * X)⁻¹ * W + (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * (stdSymplecticJ l ℝ)ᵀ * Z := by
          simp only [W, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hW, hH, Matrix.mul_zero, add_zero]
  simpa only [← Matrix.mul_assoc, self_mul_transpose_stdSymplecticJ, Matrix.one_mul,
    Matrix.mul_zero] using congrArg (stdSymplecticJ l ℝ * ·) hJtZ

theorem spCanonicalMetric_pos {ρ : ℝ} (hρ : 0 < ρ)
    (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) {Z : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hZ : Z ≠ 0) :
    0 < spCanonicalMetric ρ X Z Z :=
  lt_of_le_of_ne (spCanonicalMetric_nonneg hρ.le X Z)
    (fun h ↦ hZ ((spCanonicalMetric_eq_zero_iff hρ X Z).mp h.symm))

/-- Tangents and canonical normals are orthogonal under `PaperLib.Matrix.spCanonicalMetric`. -/
theorem spCanonicalMetric_eq_zero_of_mem_tangent_of_mem_normal (ρ : ℝ)
    {X : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hX : X ∈ symplecticStiefel m l ℝ)
    {Z N : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hZ : Z ∈ spTangentSubspace X)
    (hN : N ∈ spCanonicalNormalSubspace X) : spCanonicalMetric ρ X N Z = 0 := by
  rcases hN with ⟨A, hA, rfl⟩; rw [spCanonicalMetric_def]
  have hWN : Xᵀ * (stdSymplecticJ l ℝ)ᵀ * (X * stdSymplecticJ m ℝ * A) = A := by
    have hXJtX : Xᵀ * (stdSymplecticJ l ℝ)ᵀ * X = -stdSymplecticJ m ℝ := by
      rw [transpose_stdSymplecticJ, Matrix.mul_neg, Matrix.neg_mul,
        mem_symplecticStiefel_iff.mp hX]
    calc Xᵀ * (stdSymplecticJ l ℝ)ᵀ * (X * stdSymplecticJ m ℝ * A)
        = (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * X) * stdSymplecticJ m ℝ * A := by
          simp only [Matrix.mul_assoc]
      _ = A := by
          rw [hXJtX, Matrix.neg_mul, stdSymplecticJ_mul_stdSymplecticJ, neg_neg, Matrix.one_mul]
  dsimp only; rw [hWN, sub_self, Matrix.mul_zero, transpose_zero, Matrix.zero_mul, trace_zero,
    add_zero, show Aᵀ = -A from hA, Matrix.neg_mul, trace_neg,
    trace_skew_mul_symm_eq_zero hA (isSymm_transpose_mul_sympJ_transpose_mul_of_mem_spTangent hZ),
    neg_zero, mul_zero]

/-- Canonical normal projection `spCanonicalProjPerp X Y`. -/
noncomputable def spCanonicalProjPerp (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) (m ⊕ m) ℝ :=
  -(1 / 2 : ℝ) •
    (X * stdSymplecticJ m ℝ * (Yᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Y))

/-- Canonical tangent projection `spCanonicalProj X Y = Y - spCanonicalProjPerp X Y`. -/
noncomputable def spCanonicalProj (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) (m ⊕ m) ℝ := Y - spCanonicalProjPerp X Y

theorem spCanonicalProjPerp_def (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) : spCanonicalProjPerp X Y =
    -(1 / 2 : ℝ) •
      (X * stdSymplecticJ m ℝ * (Yᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Y)) := by
  rfl

theorem spCanonicalProj_def (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalProj X Y = Y - spCanonicalProjPerp X Y := by rfl

@[simp] theorem spCanonicalProjPerp_zero_right (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalProjPerp X 0 = 0 := by simp [spCanonicalProjPerp_def]

@[simp] theorem spCanonicalProj_zero_right (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalProj X 0 = 0 := by simp [spCanonicalProj_def]

theorem spCanonicalProjPerp_mem_spCanonicalNormalSubspace (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalProjPerp X Y ∈ spCanonicalNormalSubspace X := by
  refine ⟨-(1 / 2 : ℝ) • (Yᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Y), ?_,
    by simp only [spCanonicalProjPerp_def, Matrix.mul_smul]⟩
  rw [transpose_smul, transpose_add, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, transpose_stdSymplecticJ]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← smul_neg, neg_add_rev, add_comm]

theorem spCanonicalProj_mem_spTangentSubspace {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalProj X Y ∈ spTangentSubspace X := by
  have hC := spTangentConstraintLin_rightInverse hX (spTangentConstraintLin X Y)
  have hperp : spCanonicalProjPerp X Y =
      -(1 / 2 : ℝ) • (X * stdSymplecticJ m ℝ * (spTangentConstraintLin X Y).1) := by
    rw [spCanonicalProjPerp_def, spTangentConstraintLin_def]
  rw [← ker_spTangentConstraintLin, LinearMap.mem_ker, spCanonicalProj_def, map_sub,
    hperp, hC, sub_self]

theorem spCanonicalProj_eq_self_of_mem {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hZ : Z ∈ spTangentSubspace X) : spCanonicalProj X Z = Z := by
  rw [spCanonicalProj_def, spCanonicalProjPerp_def, mem_spTangentSubspace_iff.mp hZ,
    Matrix.mul_zero, smul_zero, sub_zero]

theorem spCanonicalProj_idempotent {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalProj X (spCanonicalProj X Y) = spCanonicalProj X Y :=
  spCanonicalProj_eq_self_of_mem (spCanonicalProj_mem_spTangentSubspace hX Y)

theorem spCanonicalProj_eq_zero_iff_mem_spCanonicalNormalSubspace {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalProj X Y = 0 ↔ Y ∈ spCanonicalNormalSubspace X := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hmem := spCanonicalProjPerp_mem_spCanonicalNormalSubspace X Y
    rwa [show spCanonicalProjPerp X Y = Y from by
      rw [spCanonicalProj_def, sub_eq_zero] at h0; exact h0.symm] at hmem
  · rintro ⟨A, hA, rfl⟩
    have h1 : Xᵀ * stdSymplecticJ l ℝ * (X * stdSymplecticJ m ℝ * A) = -A := by
      calc Xᵀ * stdSymplecticJ l ℝ * (X * stdSymplecticJ m ℝ * A)
          = (Xᵀ * stdSymplecticJ l ℝ * X) * stdSymplecticJ m ℝ * A := by
            simp only [Matrix.mul_assoc]
        _ = -A := by
            rw [mem_symplecticStiefel_iff.mp hX, stdSymplecticJ_mul_stdSymplecticJ,
              Matrix.neg_mul, Matrix.one_mul]
    have h2 : (X * stdSymplecticJ m ℝ * A)ᵀ * stdSymplecticJ l ℝ * X = -A := by
      have htr := congrArg Matrix.transpose h1
      rw [transpose_mul (Xᵀ * stdSymplecticJ l ℝ), transpose_mul Xᵀ, transpose_transpose,
        transpose_stdSymplecticJ, transpose_neg, hA, neg_neg, Matrix.neg_mul, Matrix.mul_neg,
        neg_eq_iff_eq_neg, ← Matrix.mul_assoc] at htr
      exact htr
    rw [spCanonicalProj_def, spCanonicalProjPerp_def, h1, h2]
    have hsum : -A + -A = -(2 : ℝ) • A := by ext i j; simp; ring
    rw [hsum, Matrix.mul_smul, smul_smul]; norm_num

/-- Characterization of `spCanonicalNormalSubspace` as the `spCanonicalMetric`-orthogonal
complement of `spTangentSubspace`. -/
theorem mem_spCanonicalNormalSubspace_iff_forall_spCanonicalMetric_eq_zero {ρ : ℝ} (hρ : 0 < ρ)
    {X : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hX : X ∈ symplecticStiefel m l ℝ)
    {N : Matrix (l ⊕ l) (m ⊕ m) ℝ} :
    N ∈ spCanonicalNormalSubspace X ↔ ∀ Z ∈ spTangentSubspace X, spCanonicalMetric ρ X N Z = 0 := by
  refine ⟨fun hN Z hZ ↦ spCanonicalMetric_eq_zero_of_mem_tangent_of_mem_normal ρ hX hZ hN,
    fun h ↦ ?_⟩
  let Z := spCanonicalProj X N
  have hZ : Z ∈ spTangentSubspace X := spCanonicalProj_mem_spTangentSubspace hX N
  have hperp := spCanonicalMetric_eq_zero_of_mem_tangent_of_mem_normal ρ hX hZ
    (spCanonicalProjPerp_mem_spCanonicalNormalSubspace X N)
  have hlin : ∀ A B : Matrix (l ⊕ l) (m ⊕ m) ℝ,
      spCanonicalMetric ρ X (A - B) Z = spCanonicalMetric ρ X A Z - spCanonicalMetric ρ X B Z := by
    intro A B; simp only [spCanonicalMetric_def, Matrix.mul_sub, transpose_sub,
      Matrix.sub_mul, trace_sub]; ring
  have hZZ : spCanonicalMetric ρ X Z Z = 0 := by
    nth_rw 1 [show Z = N - spCanonicalProjPerp X N from spCanonicalProj_def X N]
    rw [hlin, h Z hZ, hperp, sub_zero]
  exact (spCanonicalProj_eq_zero_iff_mem_spCanonicalNormalSubspace hX N).mp
    ((spCanonicalMetric_eq_zero_iff hρ X Z).mp hZZ)

private lemma transpose_one_add_mul_sympJ (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    (1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ)ᵀ =
      1 + stdSymplecticJ l ℝ * X * stdSymplecticJ m ℝ * Xᵀ := by
  rw [transpose_add, transpose_one, transpose_mul, transpose_mul, transpose_mul,
    transpose_stdSymplecticJ, transpose_stdSymplecticJ, transpose_transpose]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

/-- The `2l × 2l` symmetric positive-definite metric matrix `spCanonicalG ρ X`. -/
noncomputable def spCanonicalG (ρ : ℝ) (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) (l ⊕ l) ℝ :=
  (1 / ρ) • (stdSymplecticJ l ℝ * X * Xᵀ * (stdSymplecticJ l ℝ)ᵀ) +
    (1 + stdSymplecticJ l ℝ * X * stdSymplecticJ m ℝ * Xᵀ) *
      (1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ)

theorem spCanonicalG_def (ρ : ℝ) (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) : spCanonicalG ρ X =
    (1 / ρ) • (stdSymplecticJ l ℝ * X * Xᵀ * (stdSymplecticJ l ℝ)ᵀ) +
      (1 + stdSymplecticJ l ℝ * X * stdSymplecticJ m ℝ * Xᵀ) *
        (1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ) := by rfl

/-- For `X ∈ symplecticStiefel m l ℝ`,
`spCanonicalMetric ρ X Z₁ Z₂ = (Z₁ᵀ * spCanonicalG ρ X * Z₂).trace`. -/
theorem spCanonicalMetric_eq_trace_spCanonicalG (ρ : ℝ) {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Z₁ Z₂ : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalMetric ρ X Z₁ Z₂ = (Z₁ᵀ * spCanonicalG ρ X * Z₂).trace := by
  have hP_perp : ∀ Z : Matrix (l ⊕ l) (m ⊕ m) ℝ,
      (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * (stdSymplecticJ l ℝ)ᵀ *
          (Z - X * stdSymplecticJ m ℝ * (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z)) =
        (stdSymplecticJ l ℝ)ᵀ * (1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ) * Z :=
    fun Z ↦ by
      have h0 := transpose_mul_sympJ_transpose_mul_self_mul hX Z
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
      calc (stdSymplecticJ l ℝ)ᵀ *
              (Z - X * stdSymplecticJ m ℝ * (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z)) -
            X * (Xᵀ * X)⁻¹ * Xᵀ * (stdSymplecticJ l ℝ)ᵀ *
              (Z - X * stdSymplecticJ m ℝ * (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z))
          = (stdSymplecticJ l ℝ)ᵀ *
              (Z - X * stdSymplecticJ m ℝ * (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z)) := by
            rw [Matrix.mul_assoc (X * (Xᵀ * X)⁻¹ * Xᵀ), Matrix.mul_assoc (X * (Xᵀ * X)⁻¹),
              h0, Matrix.mul_zero, sub_zero]
        _ = (stdSymplecticJ l ℝ)ᵀ *
              (1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ) * Z := by
            rw [Matrix.mul_add ((stdSymplecticJ l ℝ)ᵀ) 1, Matrix.mul_one, Matrix.add_mul,
              Matrix.mul_sub, transpose_stdSymplecticJ]
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
            rw [sub_eq_add_neg]
  rw [spCanonicalMetric_def]; dsimp only; rw [hP_perp Z₁, hP_perp Z₂]
  have hT3 :
      ((stdSymplecticJ l ℝ)ᵀ * (1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ) * Z₁)ᵀ *
        ((stdSymplecticJ l ℝ)ᵀ * (1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ) * Z₂) =
        Z₁ᵀ * ((1 + stdSymplecticJ l ℝ * X * stdSymplecticJ m ℝ * Xᵀ) *
          (1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ)) * Z₂ := by
    rw [transpose_mul, transpose_mul, transpose_one_add_mul_sympJ, transpose_transpose]
    calc Z₁ᵀ * ((1 + stdSymplecticJ l ℝ * X * stdSymplecticJ m ℝ * Xᵀ) * stdSymplecticJ l ℝ) *
          ((stdSymplecticJ l ℝ)ᵀ * (1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ) * Z₂)
        = Z₁ᵀ * ((1 + stdSymplecticJ l ℝ * X * stdSymplecticJ m ℝ * Xᵀ) *
            (stdSymplecticJ l ℝ * (stdSymplecticJ l ℝ)ᵀ) *
            (1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ)) * Z₂ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [self_mul_transpose_stdSymplecticJ, Matrix.mul_one]
  rw [hT3, spCanonicalG_def]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, Matrix.mul_assoc]

/-- For `0 < ρ` and `X ∈ symplecticStiefel m l ℝ`, `spCanonicalG ρ X` is positive definite. -/
theorem posDef_spCanonicalG {ρ : ℝ} (hρ : 0 < ρ) {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) : (spCanonicalG ρ X).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · have hT2 : (1 + stdSymplecticJ l ℝ * X * stdSymplecticJ m ℝ * Xᵀ)ᵀ =
        1 + X * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ := by
      simpa only [transpose_transpose] using
        congrArg Matrix.transpose (transpose_one_add_mul_sympJ X).symm
    rw [isHermitian_iff_isSymm, IsSymm, spCanonicalG_def, transpose_add, transpose_smul,
      transpose_mul, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_mul, transpose_one_add_mul_sympJ, hT2]
    simp only [Matrix.mul_assoc]
  · by_cases hm : Nonempty m
    · obtain ⟨j₀⟩ := hm
      let Z₀ : Matrix (l ⊕ l) (m ⊕ m) ℝ :=
        Matrix.of fun i (j : m ⊕ m) ↦ if j = Sum.inl j₀ then v i else 0
      have hZ' : Z₀ ≠ 0 := fun h0 ↦ hv <| funext fun i ↦ by
        simpa [Z₀] using congrFun (congrFun h0 i) (Sum.inl j₀)
      have hpos := spCanonicalMetric_pos hρ X hZ'
      rw [spCanonicalMetric_eq_trace_spCanonicalG ρ hX] at hpos
      have hZ0 : Z₀ *ᵥ Pi.single (Sum.inl j₀) 1 = v := by ext i; simp [Z₀]
      have htr : (Z₀ᵀ * spCanonicalG ρ X * Z₀).trace = star v ⬝ᵥ (spCanonicalG ρ X *ᵥ v) := by
        rw [Matrix.trace, Finset.sum_eq_single (Sum.inl j₀)
          (fun j _ hj ↦ by simp [Matrix.diag_apply, Matrix.mul_apply, Z₀, hj])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        calc (Z₀ᵀ * spCanonicalG ρ X * Z₀) (Sum.inl j₀) (Sum.inl j₀)
            = (Pi.single (Sum.inl j₀) 1) ⬝ᵥ
                ((Z₀ᵀ * spCanonicalG ρ X * Z₀) *ᵥ Pi.single (Sum.inl j₀) 1) := by
              rw [single_dotProduct, one_mul, mulVec_single_one]; rfl
          _ = ((Pi.single (Sum.inl j₀) 1) ᵥ* Z₀ᵀ) ⬝ᵥ
                (spCanonicalG ρ X *ᵥ (Z₀ *ᵥ Pi.single (Sum.inl j₀) 1)) := by
              rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
                vecMul_transpose, ← vecMul_transpose]
          _ = star v ⬝ᵥ (spCanonicalG ρ X *ᵥ v) := by rw [vecMul_transpose, hZ0, star_trivial]
      rwa [htr] at hpos
    · have : IsEmpty (m ⊕ m) := by rw [not_nonempty_iff] at hm; exact instIsEmptySum
      have hX0 : X = 0 := Matrix.ext fun _ j ↦ isEmptyElim j
      rw [show spCanonicalG ρ X = 1 by simp [spCanonicalG_def, hX0]]
      exact (PosDef.one (n := l ⊕ l) (R := ℝ)).dotProduct_mulVec_pos hv

/-- Symmetric Hamiltonian factor `spCanonicalH ρ X G`. -/
noncomputable def spCanonicalH (ρ : ℝ) (X G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) (l ⊕ l) ℝ :=
  let M := G + stdSymplecticJ l ℝ * X * (Xᵀ * X)⁻¹ * Xᵀ * stdSymplecticJ l ℝ * G
  (X * stdSymplecticJ m ℝ * Mᵀ - M * stdSymplecticJ m ℝ * Xᵀ) +
    (ρ / 2 : ℝ) • (X * (stdSymplecticJ m ℝ * Gᵀ * X - Xᵀ * G * stdSymplecticJ m ℝ) * Xᵀ)

/-- Hamiltonian Lie-algebra factor `spCanonicalS ρ X G = spCanonicalH ρ X G * stdSymplecticJ l ℝ`.
-/
noncomputable def spCanonicalS (ρ : ℝ) (X G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) (l ⊕ l) ℝ := spCanonicalH ρ X G * stdSymplecticJ l ℝ

/-- The canonical-like Riemannian gradient `spCanonicalGrad ρ X G`. -/
noncomputable def spCanonicalGrad (ρ : ℝ) (X G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) (m ⊕ m) ℝ :=
  G + stdSymplecticJ l ℝ * X * (Xᵀ * X)⁻¹ * Xᵀ * stdSymplecticJ l ℝ * G +
    (ρ / 2 : ℝ) • (X * Xᵀ * G + X * stdSymplecticJ m ℝ * Gᵀ * X * stdSymplecticJ m ℝ)

theorem spCanonicalH_def (ρ : ℝ) (X G : Matrix (l ⊕ l) (m ⊕ m) ℝ) : spCanonicalH ρ X G =
    let M := G + stdSymplecticJ l ℝ * X * (Xᵀ * X)⁻¹ * Xᵀ * stdSymplecticJ l ℝ * G
    (X * stdSymplecticJ m ℝ * Mᵀ - M * stdSymplecticJ m ℝ * Xᵀ) +
      (ρ / 2 : ℝ) • (X * (stdSymplecticJ m ℝ * Gᵀ * X - Xᵀ * G * stdSymplecticJ m ℝ) * Xᵀ) := by
  rfl

theorem spCanonicalS_def (ρ : ℝ) (X G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalS ρ X G = spCanonicalH ρ X G * stdSymplecticJ l ℝ := by rfl

theorem spCanonicalGrad_def (ρ : ℝ) (X G : Matrix (l ⊕ l) (m ⊕ m) ℝ) : spCanonicalGrad ρ X G =
    G + stdSymplecticJ l ℝ * X * (Xᵀ * X)⁻¹ * Xᵀ * stdSymplecticJ l ℝ * G +
      (ρ / 2 : ℝ) • (X * Xᵀ * G + X * stdSymplecticJ m ℝ * Gᵀ * X * stdSymplecticJ m ℝ) := by
  rfl

theorem isSymm_spCanonicalH (ρ : ℝ) (X G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    (spCanonicalH ρ X G).IsSymm := by
  rw [IsSymm, spCanonicalH_def]; dsimp only
  simp only [transpose_add, transpose_sub, transpose_smul, transpose_mul, transpose_transpose,
    transpose_stdSymplecticJ, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  abel_nf

theorem spCanonicalS_skewAdjoint (ρ : ℝ) (X G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    (spCanonicalS ρ X G)ᵀ * stdSymplecticJ l ℝ + stdSymplecticJ l ℝ * spCanonicalS ρ X G = 0 := by
  rw [spCanonicalS_def, transpose_mul, transpose_stdSymplecticJ, (isSymm_spCanonicalH ρ X G).eq]
  simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]

/-- For `X ∈ symplecticStiefel m l ℝ`, `spCanonicalS ρ X G * X = spCanonicalGrad ρ X G`. -/
theorem spCanonicalS_mul_eq_spCanonicalGrad (ρ : ℝ) {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalS ρ X G * X = spCanonicalGrad ρ X G := by
  let _ : Invertible (Xᵀ * X) :=
    (posDef_transpose_mul_self_of_mem_symplecticStiefel hX).isUnit.invertible
  let M := G + stdSymplecticJ l ℝ * X * (Xᵀ * X)⁻¹ * Xᵀ * stdSymplecticJ l ℝ * G
  have hXM : Xᵀ * stdSymplecticJ l ℝ * M = 0 := by
    have hmul : (Xᵀ * stdSymplecticJ l ℝ) * (stdSymplecticJ l ℝ * X) = -(Xᵀ * X) := by
      calc (Xᵀ * stdSymplecticJ l ℝ) * (stdSymplecticJ l ℝ * X)
          = Xᵀ * (stdSymplecticJ l ℝ * stdSymplecticJ l ℝ) * X := by
            simp only [Matrix.mul_assoc]
        _ = -(Xᵀ * X) := by
            rw [stdSymplecticJ_mul_stdSymplecticJ, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
    calc Xᵀ * stdSymplecticJ l ℝ * M = Xᵀ * stdSymplecticJ l ℝ * G +
            ((Xᵀ * stdSymplecticJ l ℝ) * (stdSymplecticJ l ℝ * X)) * (Xᵀ * X)⁻¹ *
              (Xᵀ * stdSymplecticJ l ℝ * G) := by
          simp only [M, Matrix.mul_add, Matrix.mul_assoc]
      _ = Xᵀ * stdSymplecticJ l ℝ * G -
            ((Xᵀ * X) * (Xᵀ * X)⁻¹) * (Xᵀ * stdSymplecticJ l ℝ * G) := by
          rw [hmul, Matrix.neg_mul, Matrix.neg_mul, sub_eq_add_neg]
      _ = 0 := by rw [mul_inv_of_invertible, Matrix.one_mul, sub_self]
  have hMX : Mᵀ * stdSymplecticJ l ℝ * X = 0 := by
    have htr := congrArg Matrix.transpose hXM
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_stdSymplecticJ,
      transpose_zero, Matrix.neg_mul, Matrix.mul_neg, neg_eq_zero, ← Matrix.mul_assoc] at htr
    exact htr
  rw [spCanonicalS_def, spCanonicalH_def, spCanonicalGrad_def]; dsimp only
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
  have hXJ : Xᵀ * stdSymplecticJ l ℝ * X = stdSymplecticJ m ℝ := mem_symplecticStiefel_iff.mp hX
  have hpart1 :
      (X * stdSymplecticJ m ℝ * Mᵀ * stdSymplecticJ l ℝ -
        M * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ) * X = M := by
    rw [Matrix.sub_mul]
    have ha : X * stdSymplecticJ m ℝ * Mᵀ * stdSymplecticJ l ℝ * X = 0 := by
      calc X * stdSymplecticJ m ℝ * Mᵀ * stdSymplecticJ l ℝ * X
          = X * stdSymplecticJ m ℝ * (Mᵀ * stdSymplecticJ l ℝ * X) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hMX, Matrix.mul_zero]
    have hb : M * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ * X = -M := by
      calc M * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ * X
          = M * stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * X) := by
            simp only [Matrix.mul_assoc]
        _ = -M := by
            rw [hXJ, Matrix.mul_assoc, stdSymplecticJ_mul_stdSymplecticJ,
              Matrix.mul_neg, Matrix.mul_one]
    rw [ha, hb, zero_sub, neg_neg]
  have hpart2 :
      X * (stdSymplecticJ m ℝ * Gᵀ * X - Xᵀ * G * stdSymplecticJ m ℝ) *
          Xᵀ * stdSymplecticJ l ℝ * X =
        X * Xᵀ * G + X * stdSymplecticJ m ℝ * Gᵀ * X * stdSymplecticJ m ℝ := by
    calc X * (stdSymplecticJ m ℝ * Gᵀ * X - Xᵀ * G * stdSymplecticJ m ℝ) *
            Xᵀ * stdSymplecticJ l ℝ * X
        = X * (stdSymplecticJ m ℝ * Gᵀ * X - Xᵀ * G * stdSymplecticJ m ℝ) *
            (Xᵀ * stdSymplecticJ l ℝ * X) := by
          simp only [Matrix.mul_assoc]
      _ = X * (stdSymplecticJ m ℝ * Gᵀ * X) * stdSymplecticJ m ℝ -
            X * Xᵀ * G * (stdSymplecticJ m ℝ * stdSymplecticJ m ℝ) := by
          rw [hXJ, Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = X * Xᵀ * G + X * stdSymplecticJ m ℝ * Gᵀ * X * stdSymplecticJ m ℝ := by
          rw [stdSymplecticJ_mul_stdSymplecticJ, Matrix.mul_neg, Matrix.mul_one,
            sub_neg_eq_add, add_comm]
          simp only [Matrix.mul_assoc]
  rw [hpart1, hpart2]

theorem spCanonicalGrad_mem_spTangentSubspace (ρ : ℝ) {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCanonicalGrad ρ X G ∈ spTangentSubspace X := by
  rw [← spCanonicalS_mul_eq_spCanonicalGrad ρ hX G, mem_spTangentSubspace_iff, transpose_mul]
  calc Xᵀ * (spCanonicalS ρ X G)ᵀ * stdSymplecticJ l ℝ * X +
          Xᵀ * stdSymplecticJ l ℝ * (spCanonicalS ρ X G * X)
      = Xᵀ * ((spCanonicalS ρ X G)ᵀ * stdSymplecticJ l ℝ +
          stdSymplecticJ l ℝ * spCanonicalS ρ X G) * X := by
        rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [spCanonicalS_skewAdjoint, Matrix.mul_zero, Matrix.zero_mul]

/-- **Characteristic identity of `spCanonicalGrad`**: for `ρ ≠ 0`,
`X ∈ symplecticStiefel m l ℝ`, and `Z ∈ spTangentSubspace X`,
`spCanonicalMetric ρ X (spCanonicalGrad ρ X G) Z = (Gᵀ * Z).trace`. -/
theorem spCanonicalMetric_spCanonicalGrad {ρ : ℝ} (hρ : ρ ≠ 0) {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (G : Matrix (l ⊕ l) (m ⊕ m) ℝ)
    {Z : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hZ : Z ∈ spTangentSubspace X) :
    spCanonicalMetric ρ X (spCanonicalGrad ρ X G) Z = (Gᵀ * Z).trace := by
  obtain ⟨X_perp, hXO, hOO, hcard⟩ := exists_orthogonal_complement_of_mem_symplecticStiefel hX
  obtain ⟨W, K, hW, rfl⟩ := (mem_spTangentSubspace_iff_exists_symm hX hXO hOO hcard Z).mp hZ
  let W_G := (ρ / 2 : ℝ) • (Gᵀ * X * stdSymplecticJ m ℝ - stdSymplecticJ m ℝ * Xᵀ * G)
  let K_G := X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * G
  have hP : stdSymplecticJ l ℝ * X_perp * K_G =
      G + stdSymplecticJ l ℝ * X * (Xᵀ * X)⁻¹ * Xᵀ * stdSymplecticJ l ℝ * G := by
    calc stdSymplecticJ l ℝ * X_perp * K_G
        = stdSymplecticJ l ℝ * (X_perp * X_perpᵀ) * (stdSymplecticJ l ℝ)ᵀ * G := by
          simp only [K_G, Matrix.mul_assoc]
      _ = (stdSymplecticJ l ℝ * (stdSymplecticJ l ℝ)ᵀ -
            stdSymplecticJ l ℝ * X * (Xᵀ * X)⁻¹ * Xᵀ * (stdSymplecticJ l ℝ)ᵀ) * G := by
          rw [eq_sub_of_add_eq' (mul_transpose_mul_inv_add_complement_eq_one
            (mulVec_injective_of_mem_symplecticStiefel hX) hXO hOO hcard),
            Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = G + stdSymplecticJ l ℝ * X * (Xᵀ * X)⁻¹ * Xᵀ * stdSymplecticJ l ℝ * G := by
          rw [self_mul_transpose_stdSymplecticJ, transpose_stdSymplecticJ, Matrix.mul_neg,
            sub_neg_eq_add, Matrix.add_mul, Matrix.one_mul]
  have hWG_mul : X * stdSymplecticJ m ℝ * W_G =
      (ρ / 2 : ℝ) • (X * Xᵀ * G + X * stdSymplecticJ m ℝ * Gᵀ * X * stdSymplecticJ m ℝ) := by
    simp only [W_G, Matrix.mul_smul, Matrix.mul_sub]; congr 1
    calc X * stdSymplecticJ m ℝ * (Gᵀ * X * stdSymplecticJ m ℝ) -
          X * stdSymplecticJ m ℝ * (stdSymplecticJ m ℝ * Xᵀ * G)
        = X * stdSymplecticJ m ℝ * Gᵀ * X * stdSymplecticJ m ℝ -
            X * (stdSymplecticJ m ℝ * stdSymplecticJ m ℝ) * Xᵀ * G := by
          simp only [Matrix.mul_assoc]
      _ = X * Xᵀ * G + X * stdSymplecticJ m ℝ * Gᵀ * X * stdSymplecticJ m ℝ := by
          rw [stdSymplecticJ_mul_stdSymplecticJ, Matrix.mul_neg, Matrix.mul_one,
            Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, add_comm]
  rw [show spCanonicalGrad ρ X G = X * stdSymplecticJ m ℝ * W_G + stdSymplecticJ l ℝ * X_perp * K_G
      by rw [spCanonicalGrad_def, ← hP, ← hWG_mul, add_comm],
    spCanonicalMetric_eq_trace_of_decomp ρ hX hXO hOO hcard W_G W K_G K]
  have hW_G_symm : W_Gᵀ = W_G := by
    rw [transpose_smul, transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, transpose_stdSymplecticJ]
    simp only [W_G, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]; abel_nf
  have htr_swap :
      (stdSymplecticJ m ℝ * Xᵀ * G * W).trace = -(Gᵀ * X * stdSymplecticJ m ℝ * W).trace := by
    calc (stdSymplecticJ m ℝ * Xᵀ * G * W).trace = ((stdSymplecticJ m ℝ * Xᵀ * G * W)ᵀ).trace :=
          (trace_transpose _).symm
      _ = (W * (Gᵀ * X * (-stdSymplecticJ m ℝ))).trace := by
          rw [transpose_mul, transpose_mul, transpose_mul, hW.eq, transpose_transpose,
            transpose_stdSymplecticJ]; simp only [Matrix.mul_assoc]
      _ = -((Gᵀ * X * stdSymplecticJ m ℝ * W).trace) := by
          rw [Matrix.mul_neg, Matrix.mul_neg, trace_neg, trace_mul_comm]
  have hpart1 : (1 / ρ) * (W_Gᵀ * W).trace = (Gᵀ * (X * stdSymplecticJ m ℝ * W)).trace := by
    rw [hW_G_symm]; simp only [W_G, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.sub_mul,
      trace_sub, htr_swap, sub_neg_eq_add]
    rw [← mul_assoc, show (1 / ρ) * (ρ / 2) = 1 / 2 by field_simp [hρ]]
    simp only [Matrix.mul_assoc]; ring
  have hpart2 : (K_Gᵀ * K).trace = (Gᵀ * (stdSymplecticJ l ℝ * X_perp * K)).trace := by
    simp only [K_G, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hpart1, hpart2, ← trace_add, ← Matrix.mul_add]

end CanonicalMetricDefs

end CanonicalMetric

/-! ### 2. Euclidean metric, normal space, and Lyapunov-based projections -/

section EuclideanMetric

section EuclideanMetricBase

variable {l m : Type*} [Fintype l] [Fintype m]

/-- The Euclidean (Frobenius) metric `spEuclideanMetric Z₁ Z₂ = (Z₁ᵀ * Z₂).trace`. -/
def spEuclideanMetric (Z₁ Z₂ : Matrix (l ⊕ l) (m ⊕ m) ℝ) : ℝ := (Z₁ᵀ * Z₂).trace

theorem spEuclideanMetric_def (Z₁ Z₂ : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanMetric Z₁ Z₂ = (Z₁ᵀ * Z₂).trace := by rfl

theorem spEuclideanMetric_symm (Z₁ Z₂ : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanMetric Z₁ Z₂ = spEuclideanMetric Z₂ Z₁ :=
  trace_transpose_mul_comm Z₁ Z₂

theorem spEuclideanMetric_eq_zero_iff (Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanMetric Z Z = 0 ↔ Z = 0 := trace_transpose_mul_self_eq_zero_iff Z

end EuclideanMetricBase

section EuclideanProjDefs

variable {l m : Type*} [DecidableEq l] [Fintype l] [Fintype m]

/-- The Euclidean normal subspace `{stdSymplecticJ l ℝ * X * Ω | Ωᵀ = -Ω}` at `X`. -/
def spEuclideanNormalSubspace (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Submodule ℝ (Matrix (l ⊕ l) (m ⊕ m) ℝ) where
  carrier := {N | ∃ Ω : Matrix (m ⊕ m) (m ⊕ m) ℝ, Ωᵀ = -Ω ∧ N = stdSymplecticJ l ℝ * X * Ω}
  add_mem' := by rintro _ _ ⟨Ω₁, hΩ₁, rfl⟩ ⟨Ω₂, hΩ₂, rfl⟩; exact
    ⟨Ω₁ + Ω₂, by rw [transpose_add, hΩ₁, hΩ₂, neg_add], by simp [Matrix.mul_add]⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' c := by rintro _ ⟨Ω, hΩ, rfl⟩; exact
    ⟨c • Ω, by rw [transpose_smul, hΩ, smul_neg], by simp [Matrix.mul_smul]⟩

theorem spEuclideanNormalSubspace_def (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    (spEuclideanNormalSubspace X : Set (Matrix (l ⊕ l) (m ⊕ m) ℝ)) =
      {N | ∃ Ω : Matrix (m ⊕ m) (m ⊕ m) ℝ, Ωᵀ = -Ω ∧ N = stdSymplecticJ l ℝ * X * Ω} := by rfl

@[grind =] theorem mem_spEuclideanNormalSubspace_iff {X N : Matrix (l ⊕ l) (m ⊕ m) ℝ} :
    N ∈ spEuclideanNormalSubspace X ↔
      ∃ Ω : Matrix (m ⊕ m) (m ⊕ m) ℝ, Ωᵀ = -Ω ∧ N = stdSymplecticJ l ℝ * X * Ω := by
  exact Iff.rfl

/-- Every tangent matrix at `X` is Euclidean-orthogonal to every normal matrix at `X`. -/
theorem spEuclideanMetric_eq_zero_of_mem_tangent_of_mem_normal {X Z N : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hZ : Z ∈ spTangentSubspace X) (hN : N ∈ spEuclideanNormalSubspace X) :
    spEuclideanMetric N Z = 0 := by
  rcases hN with ⟨Ω, hΩ, rfl⟩
  rw [spEuclideanMetric_def, transpose_mul, transpose_mul, transpose_stdSymplecticJ, hΩ]
  calc ((-Ω) * (Xᵀ * (-stdSymplecticJ l ℝ)) * Z).trace
      = (Ω * (Xᵀ * stdSymplecticJ l ℝ * Z)).trace := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = 0 := trace_skew_mul_symm_eq_zero hΩ (isSymm_transpose_mul_sympJ_mul_of_mem_spTangent hZ)

/-- Euclidean normal-space projection `spEuclideanProjPerp X Y` via `Matrix.lyapunovSolve`. -/
noncomputable def spEuclideanProjPerp (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) (m ⊕ m) ℝ :=
  stdSymplecticJ l ℝ * X *
    lyapunovSolve (Xᵀ * X) (-(Yᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Y))

/-- Euclidean tangent-space projection `spEuclideanProj X Y = Y - spEuclideanProjPerp X Y`. -/
noncomputable def spEuclideanProj (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) (m ⊕ m) ℝ := Y - spEuclideanProjPerp X Y

/-- The Euclidean Riemannian gradient `spEuclideanGrad X G = spEuclideanProj X G`. -/
noncomputable def spEuclideanGrad (X G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) (m ⊕ m) ℝ := spEuclideanProj X G

theorem spEuclideanProjPerp_def (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) : spEuclideanProjPerp X Y =
    stdSymplecticJ l ℝ * X *
      lyapunovSolve (Xᵀ * X) (-(Yᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Y)) := by
  rfl

theorem spEuclideanProj_def (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanProj X Y = Y - spEuclideanProjPerp X Y := by rfl

theorem spEuclideanGrad_def (X G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanGrad X G = spEuclideanProj X G := by rfl

@[simp] theorem spEuclideanProjPerp_zero_right (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanProjPerp X 0 = 0 := by simp [spEuclideanProjPerp_def]

@[simp] theorem spEuclideanProj_zero_right (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanProj X 0 = 0 := by simp [spEuclideanProj_def]

theorem spEuclideanProj_eq_self_of_mem {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hZ : Z ∈ spTangentSubspace X) : spEuclideanProj X Z = Z := by
  rw [spEuclideanProj_def, spEuclideanProjPerp_def, mem_spTangentSubspace_iff.mp hZ, neg_zero,
    lyapunovSolve_zero_right, Matrix.mul_zero, sub_zero]

variable [DecidableEq m]

theorem spEuclideanProjPerp_mem_spEuclideanNormalSubspace {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanProjPerp X Y ∈ spEuclideanNormalSubspace X := by
  let C := -(Yᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Y)
  have hC : Cᵀ = -C := by
    simpa [C, spTangentConstraintLin_def] using
      congrArg Neg.neg (mem_skewMatrixSubmodule_iff.mp (spTangentConstraintLin X Y).2)
  exact ⟨lyapunovSolve (Xᵀ * X) C, (posDef_transpose_mul_self_of_mem_symplecticStiefel
    hX).transpose_lyapunovSolve_eq_neg_of_skew hC, rfl⟩

theorem spEuclideanProj_mem_spTangentSubspace {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanProj X Y ∈ spTangentSubspace X := by
  let C := -(Yᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Y)
  let Ω := lyapunovSolve (Xᵀ * X) C
  have hPos := posDef_transpose_mul_self_of_mem_symplecticStiefel hX
  have hC : Cᵀ = -C := by
    simpa [C, spTangentConstraintLin_def] using
      congrArg Neg.neg (mem_skewMatrixSubmodule_iff.mp (spTangentConstraintLin X Y).2)
  have hΩ_skew : Ωᵀ = -Ω := hPos.transpose_lyapunovSolve_eq_neg_of_skew hC
  rw [mem_spTangentSubspace_iff, spEuclideanProj_def, spEuclideanProjPerp_def]
  change (Y - stdSymplecticJ l ℝ * X * Ω)ᵀ * stdSymplecticJ l ℝ * X +
    Xᵀ * stdSymplecticJ l ℝ * (Y - stdSymplecticJ l ℝ * X * Ω) = 0
  have h1 : Xᵀ * stdSymplecticJ l ℝ * (stdSymplecticJ l ℝ * X * Ω) = -(Xᵀ * X) * Ω := by
    calc Xᵀ * stdSymplecticJ l ℝ * (stdSymplecticJ l ℝ * X * Ω)
        = Xᵀ * (stdSymplecticJ l ℝ * stdSymplecticJ l ℝ) * X * Ω := by
          simp only [Matrix.mul_assoc]
      _ = -(Xᵀ * X) * Ω := by
          rw [stdSymplecticJ_mul_stdSymplecticJ, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
  have h2 : (stdSymplecticJ l ℝ * X * Ω)ᵀ * stdSymplecticJ l ℝ * X = -Ω * (Xᵀ * X) := by
    calc (stdSymplecticJ l ℝ * X * Ω)ᵀ * stdSymplecticJ l ℝ * X
        = (-Ω) * (Xᵀ * (-(stdSymplecticJ l ℝ * stdSymplecticJ l ℝ)) * X) := by
          rw [transpose_mul, transpose_mul, transpose_stdSymplecticJ, hΩ_skew]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -Ω * (Xᵀ * X) := by
          rw [stdSymplecticJ_mul_stdSymplecticJ, neg_neg, Matrix.mul_one, Matrix.neg_mul]
  rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, h1, h2]
  calc Yᵀ * stdSymplecticJ l ℝ * X - -Ω * (Xᵀ * X) +
          (Xᵀ * stdSymplecticJ l ℝ * Y - -(Xᵀ * X) * Ω)
      = (Yᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Y) +
          ((Xᵀ * X) * Ω + Ω * (Xᵀ * X)) := by
        simp only [Matrix.neg_mul, sub_neg_eq_add]; abel
    _ = 0 := by rw [hPos.mul_lyapunovSolve_add C]; simp [C]

theorem spEuclideanGrad_mem_spTangentSubspace {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (G : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanGrad X G ∈ spTangentSubspace X := spEuclideanProj_mem_spTangentSubspace hX G

theorem spEuclideanProj_idempotent {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanProj X (spEuclideanProj X Y) = spEuclideanProj X Y :=
  spEuclideanProj_eq_self_of_mem (spEuclideanProj_mem_spTangentSubspace hX Y)

theorem spEuclideanProj_eq_zero_iff_mem_spEuclideanNormalSubspace {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spEuclideanProj X Y = 0 ↔ Y ∈ spEuclideanNormalSubspace X := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hmem := spEuclideanProjPerp_mem_spEuclideanNormalSubspace hX Y
    rwa [show spEuclideanProjPerp X Y = Y from by
      rw [spEuclideanProj_def, sub_eq_zero] at h0; exact h0.symm] at hmem
  · rintro ⟨Ω, hΩ, rfl⟩
    have hlyap : (Xᵀ * X) * Ω + Ω * (Xᵀ * X) =
        -((stdSymplecticJ l ℝ * X * Ω)ᵀ * stdSymplecticJ l ℝ * X +
          Xᵀ * stdSymplecticJ l ℝ * (stdSymplecticJ l ℝ * X * Ω)) := by
      have h1 : (stdSymplecticJ l ℝ * X * Ω)ᵀ * stdSymplecticJ l ℝ * X = -Ω * (Xᵀ * X) := by
        rw [transpose_mul, transpose_mul, transpose_stdSymplecticJ, hΩ]
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (stdSymplecticJ l ℝ), stdSymplecticJ_mul_stdSymplecticJ,
          Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_neg]
      have h2 : Xᵀ * stdSymplecticJ l ℝ * (stdSymplecticJ l ℝ * X * Ω) = -(Xᵀ * X) * Ω := by
        calc Xᵀ * stdSymplecticJ l ℝ * (stdSymplecticJ l ℝ * X * Ω)
            = Xᵀ * (stdSymplecticJ l ℝ * stdSymplecticJ l ℝ) * X * Ω := by
              simp only [Matrix.mul_assoc]
          _ = -(Xᵀ * X) * Ω := by
              rw [stdSymplecticJ_mul_stdSymplecticJ, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
      rw [h1, h2]; simp only [Matrix.neg_mul, neg_add_rev, neg_neg]
    rw [spEuclideanProj_def, spEuclideanProjPerp_def,
      (posDef_transpose_mul_self_of_mem_symplecticStiefel hX).lyapunovSolve_eq_of_eq hlyap,
      sub_self]

/-- **Characteristic identity of `spEuclideanGrad`**: for `X ∈ symplecticStiefel m l ℝ` and
`Z ∈ spTangentSubspace X`, `spEuclideanMetric (spEuclideanGrad X G) Z = (Gᵀ * Z).trace`. -/
theorem spEuclideanMetric_spEuclideanGrad {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (G : Matrix (l ⊕ l) (m ⊕ m) ℝ)
    {Z : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hZ : Z ∈ spTangentSubspace X) :
    spEuclideanMetric (spEuclideanGrad X G) Z = (Gᵀ * Z).trace := by
  have hperp := spEuclideanMetric_eq_zero_of_mem_tangent_of_mem_normal hZ
    (spEuclideanProjPerp_mem_spEuclideanNormalSubspace hX G)
  rw [spEuclideanMetric_def] at hperp
  rw [spEuclideanGrad_def, spEuclideanProj_def, spEuclideanMetric_def, transpose_sub,
    Matrix.sub_mul, trace_sub, hperp, sub_zero]

/-- Characterization of `spEuclideanNormalSubspace` as the Euclidean orthogonal complement of
`spTangentSubspace`. -/
theorem mem_spEuclideanNormalSubspace_iff_forall_spEuclideanMetric_eq_zero
    {X : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hX : X ∈ symplecticStiefel m l ℝ)
    {N : Matrix (l ⊕ l) (m ⊕ m) ℝ} :
    N ∈ spEuclideanNormalSubspace X ↔ ∀ Z ∈ spTangentSubspace X, spEuclideanMetric N Z = 0 := by
  refine ⟨fun hN Z hZ ↦ spEuclideanMetric_eq_zero_of_mem_tangent_of_mem_normal hZ hN, fun h ↦ ?_⟩
  let Z := spEuclideanProj X N
  have hZ : Z ∈ spTangentSubspace X := spEuclideanProj_mem_spTangentSubspace hX N
  have hperp := spEuclideanMetric_eq_zero_of_mem_tangent_of_mem_normal hZ
    (spEuclideanProjPerp_mem_spEuclideanNormalSubspace hX N)
  have hZZ : spEuclideanMetric Z Z = 0 := by
    rw [spEuclideanMetric_def] at hperp ⊢
    calc (Zᵀ * Z).trace = (Nᵀ * Z - (spEuclideanProjPerp X N)ᵀ * Z).trace := by
          simp only [Z, spEuclideanProj_def, transpose_sub, Matrix.sub_mul]
      _ = 0 := by rw [trace_sub, show (Nᵀ * Z).trace = spEuclideanMetric N Z from rfl, h Z hZ,
          hperp, sub_zero]
  exact (spEuclideanProj_eq_zero_iff_mem_spEuclideanNormalSubspace hX N).mp
    ((spEuclideanMetric_eq_zero_iff Z).mp hZZ)

end EuclideanProjDefs

end EuclideanMetric

/-! ### 3. Explicit `[Nontrivial]` witnesses on `Fin 2 ⊕ Fin 2` × `Fin 1 ⊕ Fin 1` (`Sp(2, 4)`) -/

section Witnesses

/-- Explicit positive and negative witnesses on `Fin 2 ⊕ Fin 2` × `Fin 1 ⊕ Fin 1` (`Sp(2, 4)`). -/
private theorem spStiefel_witness_fin2_fin1 :
    let X : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun i j ↦
      match i, j with
      | Sum.inl 0, Sum.inl 0 => 1 | Sum.inl 1, Sum.inl 0 => 1
      | Sum.inr 0, Sum.inr 0 => 1 | _, _ => 0
    let Z₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun i j ↦
      match i, j with
      | Sum.inr 1, Sum.inl 0 => 1 | Sum.inl 0, Sum.inr 0 => 1
      | Sum.inl 1, Sum.inr 0 => 1 | _, _ => 0
    let G : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun i j ↦
      match i, j with | Sum.inl 0, Sum.inl 0 => 1 | _, _ => 0
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 1 ⊕ Fin 1) ∧
      X ∈ symplecticStiefel (Fin 1) (Fin 2) ℝ ∧ Xᵀ * X ≠ 1 ∧
      (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ) ∉ symplecticStiefel (Fin 1) (Fin 2) ℝ ∧
      Z₀ ≠ 0 ∧ Z₀ ∈ spTangentSubspace X ∧ X ∉ spTangentSubspace X ∧
      Z₀ ∉ spCanonicalNormalSubspace X ∧ Z₀ ∉ spEuclideanNormalSubspace X ∧
      spCanonicalGrad 1 X G ∈ spTangentSubspace X ∧
      spEuclideanGrad X G ∈ spTangentSubspace X ∧
      spEuclideanGrad X G ≠ spCanonicalGrad 1 X G := by
  intro X Z₀ G
  have hX : X ∈ symplecticStiefel (Fin 1) (Fin 2) ℝ := by
    rw [mem_symplecticStiefel_iff]; ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [X, stdSymplecticJ_def, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
  have hZ₀_tan : Z₀ ∈ spTangentSubspace X := by
    rw [mem_spTangentSubspace_iff]; ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [X, Z₀, stdSymplecticJ_def, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
  have hZ₀_ne : Z₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrFun h (Sum.inr 1)) (Sum.inl 0); simp [Z₀] at h1
  have hG_ne : spEuclideanGrad X G ≠ spCanonicalGrad 1 X G := by
    intro heq
    have hXtX_eq : Xᵀ * X = Matrix.of fun i j : Fin 1 ⊕ Fin 1 ↦
        match i, j with | Sum.inl 0, Sum.inl 0 => 2 | Sum.inr 0, Sum.inr 0 => 1 | _, _ => 0 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]; norm_num
    have hinv : (Xᵀ * X)⁻¹ = Matrix.of fun i j : Fin 1 ⊕ Fin 1 ↦
        match i, j with | Sum.inl 0, Sum.inl 0 => 1/2 | Sum.inr 0, Sum.inr 0 => 1 | _, _ => 0 := by
      refine inv_eq_right_inv ?_; rw [hXtX_eq]; ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type]
    have hΩ : lyapunovSolve (Xᵀ * X)
          (-(Gᵀ * stdSymplecticJ (Fin 2) ℝ * X + Xᵀ * stdSymplecticJ (Fin 2) ℝ * G)) =
        Matrix.of fun i j : Fin 1 ⊕ Fin 1 ↦ match i, j with
          | Sum.inl 0, Sum.inr 0 => -1/3 | Sum.inr 0, Sum.inl 0 => 1/3 | _, _ => 0 := by
      refine (posDef_transpose_mul_self_of_mem_symplecticStiefel hX).lyapunovSolve_eq_of_eq ?_
      rw [hXtX_eq]; ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;>
        fin_cases j <;>
        simp [X, G, stdSymplecticJ_def, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap] <;>
        norm_num
    have hval := congrFun (congrFun heq (Sum.inl 0)) (Sum.inl 0)
    rw [spEuclideanGrad_def, spEuclideanProj_def, spEuclideanProjPerp_def, hΩ,
      spCanonicalGrad_def, hinv] at hval
    simp [X, G, stdSymplecticJ_def, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap] at hval
    norm_num at hval
  exact ⟨inferInstance, inferInstance, hX,
    fun h ↦ by have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
               simp [X, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap] at h00,
    fun h ↦ by
      have h01 := congrFun (congrFun (mem_symplecticStiefel_iff.mp h) (Sum.inl 0)) (Sum.inr 0)
      simp [stdSymplecticJ_def] at h01,
    hZ₀_ne, hZ₀_tan,
    fun h ↦ by
      have h1 := mem_spTangentSubspace_iff.mp h; rw [mem_symplecticStiefel_iff.mp hX] at h1
      have h01 := congrFun (congrFun h1 (Sum.inl 0)) (Sum.inr 0)
      simp [stdSymplecticJ_def] at h01,
    fun hN ↦ hZ₀_ne ((spCanonicalMetric_eq_zero_iff zero_lt_one X Z₀).mp
      (spCanonicalMetric_eq_zero_of_mem_tangent_of_mem_normal 1 hX hZ₀_tan hN)),
    fun hN ↦ hZ₀_ne ((spEuclideanMetric_eq_zero_iff Z₀).mp
      (spEuclideanMetric_eq_zero_of_mem_tangent_of_mem_normal hZ₀_tan hN)),
    spCanonicalGrad_mem_spTangentSubspace 1 hX G,
    spEuclideanGrad_mem_spTangentSubspace hX G, hG_ne⟩

end Witnesses

end PaperLib.Matrix
