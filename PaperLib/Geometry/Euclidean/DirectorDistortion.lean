/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ConvectiveCurl
public import TauCeti.Analysis.InnerProductSpace.Trace.Free

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 3D Director Gradient Decomposition, Distortion Characteristics, and Frame Connectors

Intrinsic differential-geometric decomposition of the spatial gradient of a unit director field
`n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)` into splay, twist, bend, and
octupolar splay, together with the Selinger–Virga spectral representation, Oseen–Frank elastic
energy and Ericksen inequalities, orthonormal distortion-frame connectors with $C^2$ integrability
symmetry conditions, and domain-authentic 3D witnesses.

## Main declarations

* **Tensor primitives & frames**: `axialSkew`, `orthPlaneProj`, `IsPosOrientedOrthonormalFrame`,
  `exists_isPosOrientedOrthonormalFrame_aligned`, `exists_isPosOrientedOrthonormalFrame`.
* **Invariants & gradient decomposition**: `splayScalar`, `twistScalar`, `bendVec`,
  `octupolarSplay`, `octupolarSplayScalar`, `inner_self_fderiv_eq_zero`, `fderiv_sub_adjoint_apply`,
  `fderiv_apply_self_eq_neg_bendVec`, `adjoint_octupolarSplay_eq_self`, `trace_octupolarSplay`,
  `fderiv_eq_directorDistortion`.
* **Spectral representation, Selinger–Virga & Oseen–Frank**: `norm_rankOne_sub_rankOne`,
  `exists_frame_spectral_of_traceless_selfAdjoint`, `exists_distortionFrame_octupolarSplay`,
  `two_mul_octupolarSplayScalar_sq`, `oseenFrankDensity`, `oseenFrankDensity_eq_characteristics`,
  `oseenFrankDensity_nonneg_of_ericksen`, `exists_oseenFrankDensity_neg_of_lt_k24`.
* **Frame connectors & 3D witnesses**: `frameConnector₁`, `frameConnector₁_def`, `frameConnector₂`,
  `frameConnector₂_def`, `frameConnector₃`, `frameConnector₃_def`, `fderiv_eq_connectors`,
  `secondDeriv_inner_connectors`, `isSymmetric_connectors_secondDeriv`, `radialHedgehog`,
  `heliconicalField`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff InnerProductSpace

namespace EuclideanGeometry

private theorem euclidean3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private theorem crossVec3_crossVec3_right (a b c : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.crossVec3 a (TauCeti.PDE.crossVec3 b c) =
      ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  apply euclidean3_ext <;>
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial, TauCeti.PDE.crossVec3_apply_zero,
      TauCeti.PDE.crossVec3_apply_one, TauCeti.PDE.crossVec3_apply_two] <;> ring

private theorem crossVec3_crossVec3_left (a b c : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.crossVec3 (TauCeti.PDE.crossVec3 a b) c =
      ⟪a, c⟫_ℝ • b - ⟪b, c⟫_ℝ • a := by
  rw [TauCeti.PDE.crossVec3_comm, crossVec3_crossVec3_right, real_inner_comm c b,
    real_inner_comm c a, neg_sub]

private theorem inner_crossVec3_left_eq_neg (u x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪TauCeti.PDE.crossVec3 u x, y⟫_ℝ = -⟪x, TauCeti.PDE.crossVec3 u y⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    TauCeti.PDE.crossVec3_apply_zero, TauCeti.PDE.crossVec3_apply_one,
    TauCeti.PDE.crossVec3_apply_two]; ring

/-! ### Section 1: Tensor Primitives & Oriented Orthonormal Frames on ℝ³ -/

section TensorPrimitives

/-- The skew-symmetric linear operator `v ↦ u × v` with axial vector `u` on `ℝ³`. -/
def axialSkew (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := TauCeti.PDE.crossVec3 u
      map_add' := TauCeti.PDE.crossVec3_add_right u
      map_smul' := fun c v ↦ TauCeti.PDE.crossVec3_smul_right c u v }
    ‖u‖ fun v ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk] using TauCeti.PDE.norm_crossVec3_le u v

/-- Definitional unfolding of `axialSkew` as a function `v ↦ u × v`. -/
theorem axialSkew_def (u : EuclideanSpace ℝ (Fin 3)) :
    ⇑(axialSkew u) = TauCeti.PDE.crossVec3 u := rfl

@[simp, grind =]
theorem axialSkew_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    axialSkew u v = TauCeti.PDE.crossVec3 u v := rfl

@[simp] theorem axialSkew_zero : axialSkew (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by ext v; simp

@[simp] theorem axialSkew_neg (u : EuclideanSpace ℝ (Fin 3)) :
    axialSkew (-u) = -axialSkew u := by ext v; simp [TauCeti.PDE.crossVec3_neg_left]

theorem axialSkew_add (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    axialSkew (u₁ + u₂) = axialSkew u₁ + axialSkew u₂ := by
  ext v; simp [TauCeti.PDE.crossVec3_add_left]

theorem axialSkew_sub (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    axialSkew (u₁ - u₂) = axialSkew u₁ - axialSkew u₂ := by
  ext v; simp [TauCeti.PDE.crossVec3_sub_left]

theorem axialSkew_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    axialSkew (c • u) = c • axialSkew u := by
  ext v; simp [TauCeti.PDE.crossVec3_smul_left]

theorem axialSkew_apply_self (u : EuclideanSpace ℝ (Fin 3)) : axialSkew u u = 0 := by simp

@[simp] theorem adjoint_axialSkew (u : EuclideanSpace ℝ (Fin 3)) :
    (axialSkew u).adjoint = -axialSkew u := by
  apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left, axialSkew_apply,
    axialSkew_apply, inner_crossVec3_left_eq_neg, neg_neg]

/-- Every vector `v` is orthogonal to `axialSkew u v`. -/
theorem inner_axialSkew_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, axialSkew u v⟫_ℝ = 0 :=
  TauCeti.PDE.inner_right_crossVec3 u v

@[simp] theorem trace_axialSkew (u : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (axialSkew u).toLinearMap = 0 :=
  LinearMap.trace_eq_zero_of_inner_left_eq_neg fun x y ↦ inner_crossVec3_left_eq_neg u x y

/-- The orthogonal-plane projector tensor `I - u ⊗ u` on `ℝ³` (orthogonal projector onto `uᗮ` when
`‖u‖ = 1`). -/
def orthPlaneProj (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) - InnerProductSpace.rankOne ℝ u u

/-- Definitional unfolding of `orthPlaneProj`. -/
theorem orthPlaneProj_def (u : EuclideanSpace ℝ (Fin 3)) :
    orthPlaneProj u =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) - InnerProductSpace.rankOne ℝ u u := rfl

@[simp, grind =]
theorem orthPlaneProj_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    orthPlaneProj u v = v - ⟪u, v⟫_ℝ • u := rfl

@[simp] theorem adjoint_orthPlaneProj (u : EuclideanSpace ℝ (Fin 3)) :
    (orthPlaneProj u).adjoint = orthPlaneProj u := by
  rw [orthPlaneProj_def, map_sub, ContinuousLinearMap.adjoint_id, InnerProductSpace.adjoint_rankOne]

/-- A unit vector `u` lies in the kernel of `orthPlaneProj u`. -/
theorem orthPlaneProj_apply_self {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    orthPlaneProj u u = 0 := by
  rw [orthPlaneProj_apply, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, sub_self]

/-- Every vector orthogonal to `u` is fixed by `orthPlaneProj u`. -/
theorem orthPlaneProj_apply_of_inner_eq_zero {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : ⟪u, v⟫_ℝ = 0) : orthPlaneProj u v = v := by
  rw [orthPlaneProj_apply, huv, zero_smul, sub_zero]

/-- Trace of `orthPlaneProj u` equals `3 - ‖u‖ ^ 2`. -/
theorem trace_orthPlaneProj (u : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (orthPlaneProj u).toLinearMap =
      3 - ‖u‖ ^ 2 := by
  rw [orthPlaneProj_def, ContinuousLinearMap.toLinearMap_sub, map_sub,
    ContinuousLinearMap.coe_id, LinearMap.trace_id, InnerProductSpace.trace_rankOne,
    real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin]
  norm_num

/-- Trace of `orthPlaneProj u` for a unit vector `u` equals `2`. -/
theorem trace_orthPlaneProj_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (orthPlaneProj u).toLinearMap = 2 := by
  rw [trace_orthPlaneProj, hu]; norm_num

end TensorPrimitives

section OrientedOrthonormalFrame

/-- Predicate expressing that `(n₁, n₂, u)` is a positively oriented orthonormal frame in `ℝ³`,
i.e., `‖n₁‖ = 1`, `‖n₂‖ = 1`, `⟪n₁, n₂⟫_ℝ = 0`, and `n₁ × n₂ = u`. -/
def IsPosOrientedOrthonormalFrame (n₁ n₂ u : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ ⟪n₁, n₂⟫_ℝ = 0 ∧ TauCeti.PDE.crossVec3 n₁ n₂ = u

/-- Definitional equality for `IsPosOrientedOrthonormalFrame`. -/
theorem isPosOrientedOrthonormalFrame_def (n₁ n₂ u : EuclideanSpace ℝ (Fin 3)) :
    IsPosOrientedOrthonormalFrame n₁ n₂ u =
      (‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ ⟪n₁, n₂⟫_ℝ = 0 ∧ TauCeti.PDE.crossVec3 n₁ n₂ = u) := rfl

@[simp, grind =]
theorem isPosOrientedOrthonormalFrame_iff (n₁ n₂ u : EuclideanSpace ℝ (Fin 3)) :
    IsPosOrientedOrthonormalFrame n₁ n₂ u ↔
      ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ ⟪n₁, n₂⟫_ℝ = 0 ∧ TauCeti.PDE.crossVec3 n₁ n₂ = u := Iff.rfl

namespace IsPosOrientedOrthonormalFrame

variable {n₁ n₂ u : EuclideanSpace ℝ (Fin 3)}

theorem norm_fst (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) : ‖n₁‖ = 1 := h.1

theorem norm_snd (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) : ‖n₂‖ = 1 := h.2.1

theorem inner_fst_snd (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) : ⟪n₁, n₂⟫_ℝ = 0 := h.2.2.1

theorem crossVec3_fst_snd (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) :
    TauCeti.PDE.crossVec3 n₁ n₂ = u := h.2.2.2

theorem norm_trd (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) : ‖u‖ = 1 := by
  have hlag := TauCeti.PDE.norm_crossVec3_sq_add_inner_sq n₁ n₂
  rw [h.crossVec3_fst_snd, h.inner_fst_snd, h.norm_fst, h.norm_snd] at hlag
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).mp (by linarith)

theorem inner_fst_trd (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) : ⟪n₁, u⟫_ℝ = 0 := by
  rw [← h.crossVec3_fst_snd, TauCeti.PDE.inner_left_crossVec3]

theorem inner_snd_trd (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) : ⟪n₂, u⟫_ℝ = 0 := by
  rw [← h.crossVec3_fst_snd, TauCeti.PDE.inner_right_crossVec3]

theorem crossVec3_snd_trd (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) :
    TauCeti.PDE.crossVec3 n₂ u = n₁ := by
  rw [← h.crossVec3_fst_snd, crossVec3_crossVec3_right, real_inner_self_eq_norm_sq, h.norm_snd,
    real_inner_comm, h.inner_fst_snd]; simp

theorem crossVec3_trd_fst (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) :
    TauCeti.PDE.crossVec3 u n₁ = n₂ := by
  rw [← h.crossVec3_fst_snd, crossVec3_crossVec3_left, real_inner_self_eq_norm_sq, h.norm_fst,
    real_inner_comm, h.inner_fst_snd]; simp

theorem neg_snd_fst (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) :
    IsPosOrientedOrthonormalFrame (-n₂) n₁ u := by
  refine ⟨by simp [h.norm_snd], h.norm_fst, ?_, ?_⟩
  · rw [inner_neg_left, real_inner_comm, h.inner_fst_snd, neg_zero]
  · rw [TauCeti.PDE.crossVec3_neg_left, TauCeti.PDE.crossVec3_comm, neg_neg, h.crossVec3_fst_snd]

theorem neg_fst_neg_snd (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) :
    IsPosOrientedOrthonormalFrame (-n₁) (-n₂) u := by
  refine ⟨by simp [h.norm_fst], by simp [h.norm_snd], ?_, ?_⟩
  · rw [inner_neg_left, inner_neg_right, neg_neg, h.inner_fst_snd]
  · rw [TauCeti.PDE.crossVec3_neg_left, TauCeti.PDE.crossVec3_neg_right, neg_neg,
      h.crossVec3_fst_snd]

theorem swap_neg (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) :
    IsPosOrientedOrthonormalFrame n₂ n₁ (-u) := by
  refine ⟨h.norm_snd, h.norm_fst, ?_, ?_⟩
  · rw [real_inner_comm, h.inner_fst_snd]
  · rw [TauCeti.PDE.crossVec3_comm, h.crossVec3_fst_snd]

private def toOrthonormalBasis (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  let f : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ if i = 0 then n₁ else if i = 1 then n₂ else u
  have hon : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, h.norm_fst, h.norm_snd, h.norm_trd, h.inner_fst_snd, h.inner_fst_trd,
        h.inner_snd_trd, real_inner_comm]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
  OrthonormalBasis.mk hon hsp

private theorem toOrthonormalBasis_apply (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) :
    h.toOrthonormalBasis 0 = n₁ ∧ h.toOrthonormalBasis 1 = n₂ ∧ h.toOrthonormalBasis 2 = u := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [toOrthonormalBasis]

/-- Expansion of any vector `v : EuclideanSpace ℝ (Fin 3)` in the oriented orthonormal frame
`(n₁, n₂, u)`. -/
theorem basis_repr (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) (v : EuclideanSpace ℝ (Fin 3)) :
    v = ⟪n₁, v⟫_ℝ • n₁ + ⟪n₂, v⟫_ℝ • n₂ + ⟪u, v⟫_ℝ • u := by
  have hsum := h.toOrthonormalBasis.sum_repr' v
  rw [Fin.sum_univ_three, h.toOrthonormalBasis_apply.1, h.toOrthonormalBasis_apply.2.1,
    h.toOrthonormalBasis_apply.2.2] at hsum
  exact hsum.symm

/-- Trace of any linear endomorphism on `ℝ³` evaluated in the oriented orthonormal frame
`(n₁, n₂, u)`. -/
theorem trace_eq_sum (h : IsPosOrientedOrthonormalFrame n₁ n₂ u)
    (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) T =
      ⟪n₁, T n₁⟫_ℝ + ⟪n₂, T n₂⟫_ℝ + ⟪u, T u⟫_ℝ := by
  rw [LinearMap.trace_eq_sum_inner T h.toOrthonormalBasis, Fin.sum_univ_three,
    h.toOrthonormalBasis_apply.1, h.toOrthonormalBasis_apply.2.1, h.toOrthonormalBasis_apply.2.2,
    add_assoc]

/-- Expansion of `axialSkew u` in the oriented orthonormal frame `(n₁, n₂, u)`. -/
theorem axialSkew_eq (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) :
    axialSkew u =
      InnerProductSpace.rankOne ℝ n₂ n₁ - InnerProductSpace.rankOne ℝ n₁ n₂ := by
  apply ContinuousLinearMap.ext; intro v
  have hu₂ : TauCeti.PDE.crossVec3 u n₂ = -n₁ := by
    rw [TauCeti.PDE.crossVec3_comm, h.crossVec3_snd_trd]
  conv_lhs => rw [h.basis_repr v]
  simp only [map_add, map_smul, axialSkew_apply, TauCeti.PDE.crossVec3_self, smul_zero, add_zero,
    h.crossVec3_trd_fst, hu₂, smul_neg, sub_apply, InnerProductSpace.rankOne_apply]
  abel

/-- Expansion of `orthPlaneProj u` in the oriented orthonormal frame `(n₁, n₂, u)`. -/
theorem orthPlaneProj_eq (h : IsPosOrientedOrthonormalFrame n₁ n₂ u) :
    orthPlaneProj u =
      InnerProductSpace.rankOne ℝ n₁ n₁ + InnerProductSpace.rankOne ℝ n₂ n₂ := by
  apply ContinuousLinearMap.ext; intro v
  rw [orthPlaneProj_apply, add_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply]
  have hu1 : ⟪u, n₁⟫_ℝ = 0 := by rw [real_inner_comm, h.inner_fst_trd]
  have hu2 : ⟪u, n₂⟫_ℝ = 0 := by rw [real_inner_comm, h.inner_snd_trd]
  conv_lhs => rw [h.basis_repr v]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h.norm_trd,
    one_pow, mul_one, hu1, hu2, mul_zero, zero_add, add_sub_cancel_right]

end IsPosOrientedOrthonormalFrame

/-- Given unit orthogonal vectors `u` and `v`, `(v, u × v, u)` is an oriented orthonormal
frame. -/
theorem exists_isPosOrientedOrthonormalFrame_aligned {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    IsPosOrientedOrthonormalFrame v (TauCeti.PDE.crossVec3 u v) u := by
  have hnorm : ‖TauCeti.PDE.crossVec3 u v‖ = 1 := by
    have hlag := TauCeti.PDE.norm_crossVec3_sq_add_inner_sq u v
    rw [hu, hv, huv] at hlag
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by linarith)
  refine ⟨hv, hnorm, TauCeti.PDE.inner_right_crossVec3 u v, ?_⟩
  rw [crossVec3_crossVec3_right, real_inner_self_eq_norm_sq, hv, real_inner_comm, huv]; simp

/-- Every unit vector `u : EuclideanSpace ℝ (Fin 3)` extends to an oriented orthonormal frame
`(n₁, n₂, u)`. -/
theorem exists_isPosOrientedOrthonormalFrame {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ∃ n₁ n₂ : EuclideanSpace ℝ (Fin 3), IsPosOrientedOrthonormalFrame n₁ n₂ u := by
  let v₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ if i = 2 then u else 0
  have hon : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict v₀) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases Set.mem_singleton_iff.mp hi with rfl; rcases Set.mem_singleton_iff.mp hj with rfl
    simp [v₀, hu]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]) hon
  have hb2 : b 2 = u := by simpa [v₀] using hb 2 (Set.mem_singleton 2)
  exact ⟨b 0, TauCeti.PDE.crossVec3 u (b 0),
    exists_isPosOrientedOrthonormalFrame_aligned hu (b.orthonormal.1 0)
      (by rw [← hb2]; exact b.orthonormal.2 (by decide))⟩

end OrientedOrthonormalFrame

/-! ### Section 2: Director Invariants, Gradient Decomposition, and Spectral Formula -/

section DirectorInvariants

/-- Scalar **splay** distortion `S = div n` of a director field `n` at `x`. -/
def splayScalar (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := PaperLib.Analysis.PDE.spatialDiv n x

/-- Definitional unfolding of `splayScalar`. -/
theorem splayScalar_def (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    splayScalar n = PaperLib.Analysis.PDE.spatialDiv n := rfl

/-- Pointwise evaluation of `splayScalar`. -/
theorem splayScalar_apply (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    splayScalar n x = PaperLib.Analysis.PDE.spatialDiv n x := rfl

/-- Pseudoscalar **twist** distortion `T = ⟪n, curl n⟫` of a director field `n` at `x`. -/
def twistScalar (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := ⟪n x, TauCeti.PDE.spatialCurl n x⟫_ℝ

/-- Definitional unfolding of `twistScalar`. -/
theorem twistScalar_def (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    twistScalar n = fun x ↦ ⟪n x, TauCeti.PDE.spatialCurl n x⟫_ℝ := rfl

/-- Pointwise evaluation of `twistScalar`. -/
theorem twistScalar_apply (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : twistScalar n x = ⟪n x, TauCeti.PDE.spatialCurl n x⟫_ℝ := rfl

/-- **Bend** vector `b = n × curl n` of a director field `n` at `x`. -/
def bendVec (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  TauCeti.PDE.crossVec3 (n x) (TauCeti.PDE.spatialCurl n x)

/-- Definitional unfolding of `bendVec`. -/
theorem bendVec_def (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    bendVec n = fun x ↦ TauCeti.PDE.crossVec3 (n x) (TauCeti.PDE.spatialCurl n x) := rfl

/-- Pointwise evaluation of `bendVec`. -/
theorem bendVec_apply (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    bendVec n x = TauCeti.PDE.crossVec3 (n x) (TauCeti.PDE.spatialCurl n x) := rfl

/-- The **octupolar splay** (biaxial / tetrahedral) tensor
`D = ∇n + b ⊗ n - (T / 2) W(n) - (S / 2) P(n)`. -/
def octupolarSplay (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ n x + InnerProductSpace.rankOne ℝ (bendVec n x) (n x) -
    (twistScalar n x / 2) • axialSkew (n x) - (splayScalar n x / 2) • orthPlaneProj (n x)

/-- Definitional unfolding of `octupolarSplay`. -/
theorem octupolarSplay_def (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    octupolarSplay n x = fderiv ℝ n x + InnerProductSpace.rankOne ℝ (bendVec n x) (n x) -
      (twistScalar n x / 2) • axialSkew (n x) - (splayScalar n x / 2) • orthPlaneProj (n x) := rfl

@[simp, grind =]
theorem octupolarSplay_apply (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 3)) :
    octupolarSplay n x v = fderiv ℝ n x v + ⟪n x, v⟫_ℝ • bendVec n x -
      (twistScalar n x / 2) • axialSkew (n x) v - (splayScalar n x / 2) • orthPlaneProj (n x) v :=
  rfl

/-- Nonnegative scalar **octupolar splay** amplitude `q = ‖D‖`. -/
def octupolarSplayScalar (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖octupolarSplay n x‖

/-- Definitional unfolding of `octupolarSplayScalar`. -/
theorem octupolarSplayScalar_def (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    octupolarSplayScalar n = fun x ↦ ‖octupolarSplay n x‖ := rfl

/-- Pointwise evaluation of `octupolarSplayScalar`. -/
theorem octupolarSplayScalar_apply (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : octupolarSplayScalar n x = ‖octupolarSplay n x‖ := rfl

/-- Nonnegativity of `octupolarSplayScalar`. -/
theorem octupolarSplayScalar_nonneg (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ octupolarSplayScalar n x := norm_nonneg _

private theorem adjoint_fderiv_apply_eq_neg_of_inner_eq_zero
    {a b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (horth : ∀ᶠ y in 𝓝 x, ⟪a y, b y⟫_ℝ = 0)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    (fderiv ℝ b x).adjoint (a x) = -(fderiv ℝ a x).adjoint (b x) := by
  have heq : (fun y ↦ ⟪a y, b y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := horth
  have hzero : fderiv ℝ (fun y ↦ ⟪a y, b y⟫_ℝ) x = 0 := by rw [heq.fderiv_eq]; simp
  apply ext_inner_right ℝ; intro v
  have hv := DFunLike.congr_fun hzero v
  rw [fderiv_inner_apply ℝ ha hb v, zero_apply] at hv
  rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm (fderiv ℝ a x v) (b x)]
  linarith

/-- For a vector field `n` of unit length near `x` and differentiable at `x`, `n(x)` is orthogonal
to every directional derivative `fderiv ℝ n x v`. -/
theorem inner_self_fderiv_eq_zero {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1)
    (hn : DifferentiableAt ℝ n x) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪n x, fderiv ℝ n x v⟫_ℝ = 0 := by
  have heq : (fun y ↦ ⟪n y, n y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    hunit.mono fun y hy ↦ by simp only [real_inner_self_eq_norm_sq, hy, one_pow]
  have hzero : fderiv ℝ (fun y ↦ ⟪n y, n y⟫_ℝ) x = 0 := by rw [heq.fderiv_eq]; simp
  have hv := DFunLike.congr_fun hzero v
  rw [fderiv_inner_apply ℝ hn hn v, zero_apply, real_inner_comm (fderiv ℝ n x v) (n x)] at hv
  rw [real_inner_comm]; linarith

/-- For a unit-length differentiable vector field `n` near `x`,
`(fderiv ℝ n x).adjoint (n x) = 0`. -/
theorem adjoint_fderiv_apply_self_eq_zero
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hn : DifferentiableAt ℝ n x) :
    (fderiv ℝ n x).adjoint (n x) = 0 := by
  apply ext_inner_right ℝ; intro v
  rw [ContinuousLinearMap.adjoint_inner_left, inner_self_fderiv_eq_zero hunit hn v, inner_zero_left]

/-- Skew-symmetric part identity: `(fderiv ℝ n x - (fderiv ℝ n x).adjoint) v = curl n x × v`
for any vector field `n` differentiable at `x`. -/
theorem fderiv_sub_adjoint_apply {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hn : DifferentiableAt ℝ n x)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (fderiv ℝ n x - (fderiv ℝ n x).adjoint) v =
      TauCeti.PDE.crossVec3 (TauCeti.PDE.spatialCurl n x) v := by
  have hrep : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
    apply euclidean3_ext <;> simp [Fin.sum_univ_three]
  have hfd : ∀ i : Fin 3,
      (fderiv ℝ n x v) i =
        ∑ j : Fin 3, v j * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ n y i) x := by
    intro i; conv_lhs => rw [hrep]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, ← PaperLib.Analysis.PDE.partialDeriv_apply,
      ← PaperLib.Analysis.PDE.partialDeriv_proj j i hn]
  have hadj : ∀ i : Fin 3, ((fderiv ℝ n x).adjoint v) i =
      ∑ j : Fin 3, v j * PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ n y j) x := by
    intro i
    rw [show ((fderiv ℝ n x).adjoint v) i = ⟪EuclideanSpace.single i (1 : ℝ),
        (fderiv ℝ n x).adjoint v⟫_ℝ by simp [EuclideanSpace.inner_single_left],
      ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, ← PaperLib.Analysis.PDE.partialDeriv_apply,
      ← PaperLib.Analysis.PDE.partialDeriv_proj i j hn]
  apply euclidean3_ext
  · simp only [sub_apply, PiLp.sub_apply, hfd 0, hadj 0, Fin.sum_univ_three,
      TauCeti.PDE.crossVec3_apply_zero, TauCeti.PDE.spatialCurl_apply_one,
      TauCeti.PDE.spatialCurl_apply_two]; ring
  · simp only [sub_apply, PiLp.sub_apply, hfd 1, hadj 1, Fin.sum_univ_three,
      TauCeti.PDE.crossVec3_apply_one, TauCeti.PDE.spatialCurl_apply_two,
      TauCeti.PDE.spatialCurl_apply_zero]; ring
  · simp only [sub_apply, PiLp.sub_apply, hfd 2, hadj 2, Fin.sum_univ_three,
      TauCeti.PDE.crossVec3_apply_two, TauCeti.PDE.spatialCurl_apply_zero,
      TauCeti.PDE.spatialCurl_apply_one]; ring

/-- For a unit-length differentiable director field `n` near `x`,
`fderiv ℝ n x (n x) = -bendVec n x`. -/
theorem fderiv_apply_self_eq_neg_bendVec
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hn : DifferentiableAt ℝ n x) :
    fderiv ℝ n x (n x) = -bendVec n x := by
  have hskew := fderiv_sub_adjoint_apply hn (n x)
  rw [sub_apply, adjoint_fderiv_apply_self_eq_zero hunit hn, sub_zero,
    TauCeti.PDE.crossVec3_comm] at hskew
  exact hskew

/-- The octupolar splay tensor `octupolarSplay n x` is self-adjoint whenever `n` has unit norm near
`x` and is differentiable at `x`. -/
theorem adjoint_octupolarSplay_eq_self
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hn : DifferentiableAt ℝ n x) :
    (octupolarSplay n x).adjoint = octupolarSplay n x := by
  have hnx : ‖n x‖ = 1 := hunit.self_of_nhds
  symm; rw [← sub_eq_zero]; apply ContinuousLinearMap.ext; intro v
  rw [zero_apply, sub_apply, octupolarSplay_def]
  simp only [map_sub, map_add, map_smul, InnerProductSpace.adjoint_rankOne, adjoint_axialSkew,
    adjoint_orthPlaneProj, smul_neg, sub_neg_eq_add, sub_apply, add_apply, smul_apply,
    InnerProductSpace.rankOne_apply, axialSkew_apply, orthPlaneProj_apply]
  have hbc : TauCeti.PDE.crossVec3 (n x) (bendVec n x) =
      twistScalar n x • n x - TauCeti.PDE.spatialCurl n x := by
    rw [bendVec_apply, crossVec3_crossVec3_right, real_inner_self_eq_norm_sq, hnx, one_pow,
      one_smul, twistScalar_apply]
  have hcross_eq : TauCeti.PDE.crossVec3 (TauCeti.PDE.spatialCurl n x) v +
      (⟪n x, v⟫_ℝ • bendVec n x - ⟪bendVec n x, v⟫_ℝ • n x) -
      twistScalar n x • TauCeti.PDE.crossVec3 (n x) v = 0 := by
    rw [← crossVec3_crossVec3_left, ← TauCeti.PDE.crossVec3_smul_left,
      ← TauCeti.PDE.crossVec3_add_left, ← TauCeti.PDE.crossVec3_sub_left, hbc]; simp
  have hhalf : (twistScalar n x / 2) • TauCeti.PDE.crossVec3 (n x) v +
      (twistScalar n x / 2) • TauCeti.PDE.crossVec3 (n x) v =
      twistScalar n x • TauCeti.PDE.crossVec3 (n x) v := by rw [← add_smul, add_halves]
  have hsub := fderiv_sub_adjoint_apply hn v
  rw [sub_apply] at hsub
  calc fderiv ℝ n x v + ⟪n x, v⟫_ℝ • bendVec n x -
        (twistScalar n x / 2) • TauCeti.PDE.crossVec3 (n x) v -
        (splayScalar n x / 2) • (v - ⟪n x, v⟫_ℝ • n x) -
        ((fderiv ℝ n x).adjoint v + ⟪bendVec n x, v⟫_ℝ • n x +
          (twistScalar n x / 2) • TauCeti.PDE.crossVec3 (n x) v -
          (splayScalar n x / 2) • (v - ⟪n x, v⟫_ℝ • n x))
      = (fderiv ℝ n x v - (fderiv ℝ n x).adjoint v) +
          (⟪n x, v⟫_ℝ • bendVec n x - ⟪bendVec n x, v⟫_ℝ • n x) -
          ((twistScalar n x / 2) • TauCeti.PDE.crossVec3 (n x) v +
            (twistScalar n x / 2) • TauCeti.PDE.crossVec3 (n x) v) := by abel
    _ = 0 := by rw [hsub, hhalf, hcross_eq]

/-- The unit director `n x` lies in the kernel of `octupolarSplay n x`. -/
theorem octupolarSplay_apply_self
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hn : DifferentiableAt ℝ n x) :
    octupolarSplay n x (n x) = 0 := by
  have hnx : ‖n x‖ = 1 := hunit.self_of_nhds
  rw [octupolarSplay_apply, fderiv_apply_self_eq_neg_bendVec hunit hn, real_inner_self_eq_norm_sq,
    hnx, one_pow, one_smul, axialSkew_apply_self, smul_zero, sub_zero,
    orthPlaneProj_apply_self hnx, smul_zero, sub_zero, neg_add_cancel]

/-- The unit director `n x` lies in the kernel of `(octupolarSplay n x).adjoint`. -/
theorem adjoint_octupolarSplay_apply_self
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hn : DifferentiableAt ℝ n x) :
    (octupolarSplay n x).adjoint (n x) = 0 := by
  rw [adjoint_octupolarSplay_eq_self hunit hn, octupolarSplay_apply_self hunit hn]

/-- The octupolar splay tensor `octupolarSplay n x` is traceless whenever `n` has unit norm near
`x` and is differentiable at `x`. -/
theorem trace_octupolarSplay
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hn : DifferentiableAt ℝ n x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (octupolarSplay n x).toLinearMap = 0 := by
  have hnx : ‖n x‖ = 1 := hunit.self_of_nhds
  rw [octupolarSplay_def]
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_sub, map_add, map_smul, smul_eq_mul,
    InnerProductSpace.trace_rankOne, trace_axialSkew, mul_zero, sub_zero,
    trace_orthPlaneProj_of_norm_eq_one hnx]
  rw [splayScalar_apply, PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hn, bendVec_apply,
    TauCeti.PDE.inner_left_crossVec3]
  ring

/-- **Machon–Alexander / Selinger–Virga director gradient decomposition** (unconditional):
`∇n = -b ⊗ n + (T / 2) W(n) + (S / 2) P(n) + D`. -/
theorem fderiv_eq_directorDistortion
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ n x =
      -InnerProductSpace.rankOne ℝ (bendVec n x) (n x) +
        (twistScalar n x / 2) • axialSkew (n x) +
        (splayScalar n x / 2) • orthPlaneProj (n x) + octupolarSplay n x := by
  rw [octupolarSplay_def]; abel

private theorem norm_sq_linComb2 {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0) (c s : ℝ) :
    ‖c • e₁ + s • e₂‖ ^ 2 = c ^ 2 + s ^ 2 := by
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, h1, h2, h12, h21]
  ring

/-- Operator norm of `q • (n₁ ⊗ n₁ - n₂ ⊗ n₂)` for any oriented orthonormal frame `(n₁, n₂, u)`
and `0 ≤ q`. -/
theorem norm_rankOne_sub_rankOne {n₁ n₂ u : EuclideanSpace ℝ (Fin 3)}
    (hframe : IsPosOrientedOrthonormalFrame n₁ n₂ u) {q : ℝ} (hq : 0 ≤ q) :
    ‖q • (InnerProductSpace.rankOne ℝ n₁ n₁ - InnerProductSpace.rankOne ℝ n₂ n₂)‖ = q := by
  let T := q • (InnerProductSpace.rankOne ℝ n₁ n₁ - InnerProductSpace.rankOne ℝ n₂ n₂)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T hq fun v ↦ ?_
    have hnorm_v : ‖v‖ ^ 2 = ⟪n₁, v⟫_ℝ ^ 2 + ⟪n₂, v⟫_ℝ ^ 2 + ⟪u, v⟫_ℝ ^ 2 := by
      have h21 : ⟪n₂, n₁⟫_ℝ = 0 := by rw [real_inner_comm, hframe.inner_fst_snd]
      have hu1 : ⟪u, n₁⟫_ℝ = 0 := by rw [real_inner_comm, hframe.inner_fst_trd]
      have hu2 : ⟪u, n₂⟫_ℝ = 0 := by rw [real_inner_comm, hframe.inner_snd_trd]
      have h1 := congrArg (fun w ↦ ⟪w, w⟫_ℝ) (hframe.basis_repr v)
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right] at h1
      simp only [real_inner_self_eq_norm_sq, hframe.norm_fst, hframe.norm_snd, hframe.norm_trd,
        hframe.inner_fst_snd, hframe.inner_fst_trd, hframe.inner_snd_trd, h21, hu1, hu2] at h1
      rw [h1]; ring
    have hnorm_Tv : ‖T v‖ ^ 2 = (q * ⟪n₁, v⟫_ℝ) ^ 2 + (q * ⟪n₂, v⟫_ℝ) ^ 2 := by
      have hTv : T v = (q * ⟪n₁, v⟫_ℝ) • n₁ + (-(q * ⟪n₂, v⟫_ℝ)) • n₂ := by
        simp [T, smul_sub, smul_smul, sub_eq_add_neg]
      rw [hTv, norm_sq_linComb2 hframe.norm_fst hframe.norm_snd hframe.inner_fst_snd]; ring
    refine le_of_sq_le_sq ?_ (mul_nonneg hq (norm_nonneg v))
    rw [mul_pow, hnorm_Tv, hnorm_v]; nlinarith [sq_nonneg q, sq_nonneg ⟪u, v⟫_ℝ]
  · have hTn₁ : T n₁ = q • n₁ := by
      simp [T, hframe.norm_fst,
        (by rw [real_inner_comm, hframe.inner_fst_snd] : ⟪n₂, n₁⟫_ℝ = 0)]
    have hle := ContinuousLinearMap.le_opNorm T n₁
    rw [hTn₁, norm_smul, Real.norm_of_nonneg hq, hframe.norm_fst, mul_one, mul_one] at hle
    exact hle

/-- **2D traceless symmetric spectral theorem on `uᗮ`**: any self-adjoint traceless operator `D` on
`ℝ³` annihilating a unit vector `u` admits an oriented orthonormal frame `(n₁, n₂, u)` such that
`D = ‖D‖ • (n₁ ⊗ n₁ - n₂ ⊗ n₂)`. -/
theorem exists_frame_spectral_of_traceless_selfAdjoint
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hD_adj : D.adjoint = D)
    (hD_tr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) D.toLinearMap = 0) (hD_u : D u = 0) :
    ∃ n₁ n₂ : EuclideanSpace ℝ (Fin 3), IsPosOrientedOrthonormalFrame n₁ n₂ u ∧
      D = ‖D‖ • (InnerProductSpace.rankOne ℝ n₁ n₁ - InnerProductSpace.rankOne ℝ n₂ n₂) := by
  obtain ⟨e₁, e₂, he⟩ := exists_isPosOrientedOrthonormalFrame hu
  let a : ℝ := ⟪e₁, D e₁⟫_ℝ; let b : ℝ := ⟪e₁, D e₂⟫_ℝ
  have hDe₂₂ : ⟪e₂, D e₂⟫_ℝ = -a := by
    have htr := he.trace_eq_sum D.toLinearMap
    dsimp at htr; rw [hD_tr, hD_u, inner_zero_right, add_zero] at htr; linarith
  have hDe₂₁ : ⟪e₂, D e₁⟫_ℝ = b := by
    rw [← hD_adj, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hDu₁ : ⟪u, D e₁⟫_ℝ = 0 := by
    rw [← hD_adj, ContinuousLinearMap.adjoint_inner_right, hD_u, inner_zero_left]
  have hDu₂ : ⟪u, D e₂⟫_ℝ = 0 := by
    rw [← hD_adj, ContinuousLinearMap.adjoint_inner_right, hD_u, inner_zero_left]
  have hDe₁ : D e₁ = a • e₁ + b • e₂ := by
    rw [he.basis_repr (D e₁), hDu₁, zero_smul, add_zero, hDe₂₁]
  have hDe₂ : D e₂ = b • e₁ - a • e₂ := by
    rw [he.basis_repr (D e₂), hDu₂, zero_smul, add_zero, hDe₂₂, neg_smul, sub_eq_add_neg]
  let q : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq_sq : q ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hq_pos : q = 0
  · have hsum0 : a ^ 2 + b ^ 2 = 0 := by rw [← hq_sq, hq_pos, zero_pow two_ne_zero]
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hD0 : D = 0 := by
      apply ContinuousLinearMap.ext; intro v; conv_lhs => rw [he.basis_repr v]
      simp [map_add, map_smul, hDe₁, hDe₂, hD_u, ha0, hb0]
    exact ⟨e₁, e₂, he, by simp [hD0]⟩
  · have hq_gt : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_pos)
    have ha_le : |a| ≤ q := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
    let c : ℝ := Real.sqrt ((q + a) / (2 * q))
    let s : ℝ := (if 0 ≤ b then (1 : ℝ) else -1) * Real.sqrt ((q - a) / (2 * q))
    have hqa : 0 ≤ q + a := by linarith [neg_le_of_abs_le ha_le]
    have hqma : 0 ≤ q - a := by linarith [le_of_abs_le ha_le]
    have hc_sq : c ^ 2 = (q + a) / (2 * q) := Real.sq_sqrt (div_nonneg hqa (by positivity))
    have hs_sq : s ^ 2 = (q - a) / (2 * q) := by
      dsimp [s]; rw [mul_pow, Real.sq_sqrt (div_nonneg hqma (by positivity))]; split_ifs <;> ring
    have hcs_sum : c ^ 2 + s ^ 2 = 1 := by rw [hc_sq, hs_sq]; field_simp [hq_gt.ne']; ring
    have ha_eq : a = q * (c ^ 2 - s ^ 2) := by rw [hc_sq, hs_sq]; field_simp [hq_gt.ne']; ring
    have hb_eq : b = q * (2 * c * s) := by
      have hsq_eq : (2 * c * s) ^ 2 = (b / q) ^ 2 := by
        calc (2 * c * s) ^ 2 = 4 * ((q + a) / (2 * q)) * ((q - a) / (2 * q)) := by
              rw [mul_pow, mul_pow, hc_sq, hs_sq]; ring
          _ = (q ^ 2 - a ^ 2) / q ^ 2 := by field_simp [hq_gt.ne']; ring
          _ = (b / q) ^ 2 := by rw [show q ^ 2 - a ^ 2 = b ^ 2 by linarith [hq_sq], div_pow]
      have hc0 : 0 ≤ c := Real.sqrt_nonneg _
      have hcs_prod : 2 * c * s = b / q := by
        by_cases hb0 : 0 ≤ b
        · have hl : 0 ≤ 2 * c * s := by dsimp [s]; split_ifs; positivity
          exact (sq_eq_sq₀ hl (div_nonneg hb0 hq0)).mp hsq_eq
        · have hs_neg : s = -Real.sqrt ((q - a) / (2 * q)) := by
            dsimp [s]; split_ifs; ring
          have hl : 0 ≤ -(2 * c * s) := by rw [hs_neg, mul_neg, neg_neg]; positivity
          have hr : 0 ≤ -(b / q) := by rw [← neg_div]; exact div_nonneg (by linarith) hq0
          linarith [(sq_eq_sq₀ hl hr).mp (by linarith [hsq_eq])]
      rw [hcs_prod]; field_simp [hq_gt.ne']
    let n₁ : EuclideanSpace ℝ (Fin 3) := c • e₁ + s • e₂
    let n₂ : EuclideanSpace ℝ (Fin 3) := (-s) • e₁ + c • e₂
    have hn₁_norm : ‖n₁‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp <| by
      rw [norm_sq_linComb2 he.norm_fst he.norm_snd he.inner_fst_snd]; exact hcs_sum
    have hn₂_norm : ‖n₂‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp <| by
      rw [norm_sq_linComb2 he.norm_fst he.norm_snd he.inner_fst_snd, neg_sq, add_comm]
      exact hcs_sum
    have hn₁₂_inner : ⟪n₁, n₂⟫_ℝ = 0 := by
      have he21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he.inner_fst_snd]
      simp only [n₁, n₂, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      simp only [real_inner_self_eq_norm_sq, he.norm_fst, he.norm_snd, he.inner_fst_snd, he21]
      ring
    have hn₁₂_cross : TauCeti.PDE.crossVec3 n₁ n₂ = u := by
      simp only [n₁, n₂, TauCeti.PDE.crossVec3_add_left, TauCeti.PDE.crossVec3_add_right,
        TauCeti.PDE.crossVec3_smul_left, TauCeti.PDE.crossVec3_smul_right,
        TauCeti.PDE.crossVec3_self, smul_zero, add_zero, zero_add,
        TauCeti.PDE.crossVec3_comm e₂ e₁, he.crossVec3_fst_snd, smul_neg, smul_smul]
      rw [← neg_smul, ← add_smul, show -(-s * s) + c * c = 1 by linear_combination hcs_sum,
        one_smul]
    have hframe : IsPosOrientedOrthonormalFrame n₁ n₂ u :=
      ⟨hn₁_norm, hn₂_norm, hn₁₂_inner, hn₁₂_cross⟩
    have hc1 : a * c + b * s = q * c := by rw [ha_eq, hb_eq]; linear_combination (q * c) * hcs_sum
    have hs1 : b * c - a * s = q * s := by rw [ha_eq, hb_eq]; linear_combination (q * s) * hcs_sum
    have hc2 : -a * s + b * c = q * s := by rw [ha_eq, hb_eq]; linear_combination (q * s) * hcs_sum
    have hs2 : -b * s - a * c = -(q * c) := by
      rw [ha_eq, hb_eq]; linear_combination -(q * c) * hcs_sum
    have hDn₁ : D n₁ = q • n₁ := by
      dsimp [n₁]
      rw [map_add, map_smul, map_smul, hDe₁, hDe₂, smul_add, smul_sub, smul_smul, smul_smul,
        smul_smul, smul_smul, show (c * a) • e₁ + (c * b) • e₂ + ((s * b) • e₁ - (s * a) • e₂) =
          (a * c + b * s) • e₁ + (b * c - a * s) • e₂ by module, hc1, hs1, smul_add, smul_smul,
        smul_smul]
    have hDn₂ : D n₂ = (-q) • n₂ := by
      dsimp [n₂]
      rw [map_add, map_smul, map_smul, hDe₁, hDe₂, smul_add, smul_sub, smul_smul, smul_smul,
        smul_smul, smul_smul, show ((-s) * a) • e₁ + ((-s) * b) • e₂ +
          ((c * b) • e₁ - (c * a) • e₂) = (-a * s + b * c) • e₁ + (-b * s - a * c) • e₂ by
          module, hc2, hs2]
      module
    have hD_eq :
        D = q • (InnerProductSpace.rankOne ℝ n₁ n₁ - InnerProductSpace.rankOne ℝ n₂ n₂) := by
      apply ContinuousLinearMap.ext; intro v
      have hn21 : ⟪n₂, n₁⟫_ℝ = 0 := by rw [real_inner_comm, hframe.inner_fst_snd]
      have hv := hframe.basis_repr v
      nth_rw 1 [hv]; nth_rw 2 [hv]
      simp only [map_add, map_smul, hDn₁, hDn₂, hD_u, smul_zero, add_zero, smul_apply, sub_apply,
        InnerProductSpace.rankOne_apply, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hframe.norm_snd, hn21, hframe.inner_snd_trd]
      module
    exact ⟨n₁, n₂, hframe, by rw [hD_eq, norm_rankOne_sub_rankOne hframe hq0]⟩

/-- **Distortion frame theorem**: for a unit-length differentiable director field `n` near `x`,
there exists an oriented orthonormal distortion frame `(n₁, n₂, n x)` yielding the spectral formula
for `octupolarSplay n x`, the orthogonal expansion of `bendVec n x`, and the full frame expansion
of `fderiv ℝ n x`. -/
theorem exists_distortionFrame_octupolarSplay
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hn : DifferentiableAt ℝ n x) :
    ∃ n₁ n₂ : EuclideanSpace ℝ (Fin 3), IsPosOrientedOrthonormalFrame n₁ n₂ (n x) ∧
      octupolarSplay n x = octupolarSplayScalar n x •
        (InnerProductSpace.rankOne ℝ n₁ n₁ - InnerProductSpace.rankOne ℝ n₂ n₂) ∧
      bendVec n x = ⟪n₁, bendVec n x⟫_ℝ • n₁ + ⟪n₂, bendVec n x⟫_ℝ • n₂ ∧
      fderiv ℝ n x =
        (splayScalar n x / 2 + octupolarSplayScalar n x) • InnerProductSpace.rankOne ℝ n₁ n₁ -
        (twistScalar n x / 2) • InnerProductSpace.rankOne ℝ n₁ n₂ -
        ⟪n₁, bendVec n x⟫_ℝ • InnerProductSpace.rankOne ℝ n₁ (n x) +
        (twistScalar n x / 2) • InnerProductSpace.rankOne ℝ n₂ n₁ +
        (splayScalar n x / 2 - octupolarSplayScalar n x) • InnerProductSpace.rankOne ℝ n₂ n₂ -
        ⟪n₂, bendVec n x⟫_ℝ • InnerProductSpace.rankOne ℝ n₂ (n x) := by
  obtain ⟨n₁, n₂, hframe, hD⟩ := exists_frame_spectral_of_traceless_selfAdjoint
    hunit.self_of_nhds (adjoint_octupolarSplay_eq_self hunit hn)
    (trace_octupolarSplay hunit hn) (octupolarSplay_apply_self hunit hn)
  have hb : bendVec n x = ⟪n₁, bendVec n x⟫_ℝ • n₁ + ⟪n₂, bendVec n x⟫_ℝ • n₂ := by
    have hnb : ⟪n x, bendVec n x⟫_ℝ = 0 := by rw [bendVec_apply, TauCeti.PDE.inner_left_crossVec3]
    conv_lhs => rw [hframe.basis_repr (bendVec n x), hnb, zero_smul, add_zero]
  have hgrad : fderiv ℝ n x =
      (splayScalar n x / 2 + octupolarSplayScalar n x) • InnerProductSpace.rankOne ℝ n₁ n₁ -
      (twistScalar n x / 2) • InnerProductSpace.rankOne ℝ n₁ n₂ -
      ⟪n₁, bendVec n x⟫_ℝ • InnerProductSpace.rankOne ℝ n₁ (n x) +
      (twistScalar n x / 2) • InnerProductSpace.rankOne ℝ n₂ n₁ +
      (splayScalar n x / 2 - octupolarSplayScalar n x) • InnerProductSpace.rankOne ℝ n₂ n₂ -
      ⟪n₂, bendVec n x⟫_ℝ • InnerProductSpace.rankOne ℝ n₂ (n x) := by
    rw [fderiv_eq_directorDistortion, hframe.axialSkew_eq, hframe.orthPlaneProj_eq,
      show octupolarSplay n x = octupolarSplayScalar n x •
        (InnerProductSpace.rankOne ℝ n₁ n₁ - InnerProductSpace.rankOne ℝ n₂ n₂) from hD,
      show InnerProductSpace.rankOne ℝ (bendVec n x) (n x) =
        ⟪n₁, bendVec n x⟫_ℝ • InnerProductSpace.rankOne ℝ n₁ (n x) +
          ⟪n₂, bendVec n x⟫_ℝ • InnerProductSpace.rankOne ℝ n₂ (n x) by
        conv_lhs => rw [hb, map_add, map_smul, map_smul]; simp only [add_apply, smul_apply]]
    simp only [smul_add, smul_sub, neg_add, add_smul, sub_smul]; abel
  exact ⟨n₁, n₂, hframe, hD, hb, hgrad⟩

/-- **Selinger–Virga identity** relating the octupolar splay amplitude `q`, the trace of `(∇n)²`,
twist `T`, and splay `S`: `2 q² = tr((∇n)²) + T² / 2 - S² / 2`. -/
theorem two_mul_octupolarSplayScalar_sq
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hn : DifferentiableAt ℝ n x) :
    2 * octupolarSplayScalar n x ^ 2 =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        ((fderiv ℝ n x ∘L fderiv ℝ n x).toLinearMap) +
      (1 / 2) * twistScalar n x ^ 2 - (1 / 2) * splayScalar n x ^ 2 := by
  obtain ⟨n₁, n₂, hframe, _, _, hgrad⟩ := exists_distortionFrame_octupolarSplay hunit hn
  set S := splayScalar n x; set T := twistScalar n x; set q := octupolarSplayScalar n x
  set b₁ := ⟪n₁, bendVec n x⟫_ℝ; set b₂ := ⟪n₂, bendVec n x⟫_ℝ
  have h12 : ⟪n₂, n₁⟫_ℝ = 0 := by rw [real_inner_comm, hframe.inner_fst_snd]
  have h1u : ⟪n x, n₁⟫_ℝ = 0 := by rw [real_inner_comm, hframe.inner_fst_trd]
  have h2u : ⟪n x, n₂⟫_ℝ = 0 := by rw [real_inner_comm, hframe.inner_snd_trd]
  have hG₁ : fderiv ℝ n x n₁ = (S / 2 + q) • n₁ + (T / 2) • n₂ := by
    rw [hgrad]; simp [hframe.norm_fst, h12, h1u, add_smul]
  have hG₂ : fderiv ℝ n x n₂ = (-(T / 2)) • n₁ + (S / 2 - q) • n₂ := by
    rw [hgrad]; simp [hframe.norm_snd, hframe.inner_fst_snd, h2u, neg_smul, sub_smul]
  have hGu : fderiv ℝ n x (n x) = (-b₁) • n₁ + (-b₂) • n₂ := by
    rw [hgrad]; simp [hframe.norm_trd, hframe.inner_fst_trd, hframe.inner_snd_trd, neg_smul]; abel
  have htr := hframe.trace_eq_sum ((fderiv ℝ n x ∘L fderiv ℝ n x).toLinearMap)
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at htr
  have ht1 : ⟪n₁, fderiv ℝ n x (fderiv ℝ n x n₁)⟫_ℝ = (S / 2 + q) ^ 2 - (T / 2) ^ 2 := by
    rw [hG₁, map_add, map_smul, map_smul, hG₁, hG₂]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hframe.norm_fst, hframe.inner_fst_snd]; ring
  have ht2 : ⟪n₂, fderiv ℝ n x (fderiv ℝ n x n₂)⟫_ℝ = -(T / 2) ^ 2 + (S / 2 - q) ^ 2 := by
    rw [hG₂, map_add, map_smul, map_smul, hG₁, hG₂]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hframe.norm_snd, h12]; ring
  have htu : ⟪n x, fderiv ℝ n x (fderiv ℝ n x (n x))⟫_ℝ = 0 := by
    rw [hGu, map_add, map_smul, map_smul, hG₁, hG₂]
    simp only [inner_add_right, real_inner_smul_right, h1u, h2u]; ring
  rw [ht1, ht2, htu] at htr; linarith

end DirectorInvariants

/-! ### Section 3: Oseen–Frank Elastic Energy Density & Ericksen Inequalities -/

section OseenFrank

/-- Classical Oseen–Frank elastic free-energy density
`(1 / 2) K₁₁ S² + (1 / 2) K₂₂ T² + (1 / 2) K₃₃ ‖b‖² + K₂₄ (tr((∇n)²) - S²)`
with Frank elastic constants `K₁₁, K₂₂, K₃₃, K₂₄`. -/
def oseenFrankDensity (K₁₁ K₂₂ K₃₃ K₂₄ : ℝ)
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * K₁₁ * splayScalar n x ^ 2 + (1 / 2) * K₂₂ * twistScalar n x ^ 2 +
    (1 / 2) * K₃₃ * ‖bendVec n x‖ ^ 2 +
    K₂₄ * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      ((fderiv ℝ n x ∘L fderiv ℝ n x).toLinearMap) - splayScalar n x ^ 2)

/-- Definitional unfolding of `oseenFrankDensity`. -/
theorem oseenFrankDensity_def (K₁₁ K₂₂ K₃₃ K₂₄ : ℝ)
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    oseenFrankDensity K₁₁ K₂₂ K₃₃ K₂₄ n = fun x ↦
      (1 / 2) * K₁₁ * splayScalar n x ^ 2 + (1 / 2) * K₂₂ * twistScalar n x ^ 2 +
        (1 / 2) * K₃₃ * ‖bendVec n x‖ ^ 2 +
        K₂₄ * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          ((fderiv ℝ n x ∘L fderiv ℝ n x).toLinearMap) - splayScalar n x ^ 2) := rfl

/-- Pointwise evaluation of `oseenFrankDensity`. -/
theorem oseenFrankDensity_apply (K₁₁ K₂₂ K₃₃ K₂₄ : ℝ)
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    oseenFrankDensity K₁₁ K₂₂ K₃₃ K₂₄ n x =
      (1 / 2) * K₁₁ * splayScalar n x ^ 2 + (1 / 2) * K₂₂ * twistScalar n x ^ 2 +
        (1 / 2) * K₃₃ * ‖bendVec n x‖ ^ 2 +
        K₂₄ * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          ((fderiv ℝ n x ∘L fderiv ℝ n x).toLinearMap) - splayScalar n x ^ 2) := rfl

/-- **Selinger–Virga reformulation** of the Oseen–Frank elastic energy density in terms of the
distortion characteristics `(S, T, ‖b‖, q)`. -/
theorem oseenFrankDensity_eq_characteristics (K₁₁ K₂₂ K₃₃ K₂₄ : ℝ)
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hn : DifferentiableAt ℝ n x) :
    oseenFrankDensity K₁₁ K₂₂ K₃₃ K₂₄ n x =
      (1 / 2) * (K₁₁ - K₂₄) * splayScalar n x ^ 2 +
        (1 / 2) * (K₂₂ - K₂₄) * twistScalar n x ^ 2 +
        (1 / 2) * K₃₃ * ‖bendVec n x‖ ^ 2 + K₂₄ * (2 * octupolarSplayScalar n x ^ 2) := by
  have hq := two_mul_octupolarSplayScalar_sq hunit hn
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      ((fderiv ℝ n x ∘L fderiv ℝ n x).toLinearMap) =
      2 * octupolarSplayScalar n x ^ 2 - (1 / 2) * twistScalar n x ^ 2 +
        (1 / 2) * splayScalar n x ^ 2 := by linarith
  rw [oseenFrankDensity_apply, htr]; ring

/-- **Ericksen inequalities**: whenever `K₂₄ ≤ K₁₁`, `K₂₄ ≤ K₂₂`, `0 ≤ K₂₄`, and `0 ≤ K₃₃`, the
Oseen–Frank energy density is pointwise nonnegative for any unit-length differentiable director
field near `x`. -/
theorem oseenFrankDensity_nonneg_of_ericksen {K₁₁ K₂₂ K₃₃ K₂₄ : ℝ}
    (h₁ : K₂₄ ≤ K₁₁) (h₂ : K₂₄ ≤ K₂₂) (h₂₄ : 0 ≤ K₂₄) (h₃ : 0 ≤ K₃₃)
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hn : DifferentiableAt ℝ n x) :
    0 ≤ oseenFrankDensity K₁₁ K₂₂ K₃₃ K₂₄ n x := by
  rw [oseenFrankDensity_eq_characteristics K₁₁ K₂₂ K₃₃ K₂₄ hunit hn]
  have h1 : 0 ≤ K₁₁ - K₂₄ := sub_nonneg.mpr h₁
  have h2 : 0 ≤ K₂₂ - K₂₄ := sub_nonneg.mpr h₂
  positivity

end OseenFrank

/-! ### Section 4: Distortion Frame Connectors & C² Integrability Symmetry Conditions -/

section FrameConnectors

/-- First frame connector `c₁(x) = (∇n(x))ᵀ n₁(x)`. -/
def frameConnector₁ (n₁ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (fderiv ℝ n x).adjoint (n₁ x)

/-- Definitional unfolding of `frameConnector₁`. -/
theorem frameConnector₁_def (n₁ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    frameConnector₁ n₁ n = fun x ↦ (fderiv ℝ n x).adjoint (n₁ x) := rfl

/-- Pointwise evaluation of `frameConnector₁`. -/
@[simp, grind =]
theorem frameConnector₁_apply (n₁ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    frameConnector₁ n₁ n x = (fderiv ℝ n x).adjoint (n₁ x) := rfl

/-- Second frame connector `c₂(x) = (∇n(x))ᵀ n₂(x)`. -/
def frameConnector₂ (n₂ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (fderiv ℝ n x).adjoint (n₂ x)

/-- Definitional unfolding of `frameConnector₂`. -/
theorem frameConnector₂_def (n₂ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    frameConnector₂ n₂ n = fun x ↦ (fderiv ℝ n x).adjoint (n₂ x) := rfl

/-- Pointwise evaluation of `frameConnector₂`. -/
@[simp, grind =]
theorem frameConnector₂_apply (n₂ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    frameConnector₂ n₂ n x = (fderiv ℝ n x).adjoint (n₂ x) := rfl

/-- Third (spin-connection) frame connector `d(x) = (∇n₁(x))ᵀ n₂(x)`. -/
def frameConnector₃ (n₁ n₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (fderiv ℝ n₁ x).adjoint (n₂ x)

/-- Definitional unfolding of `frameConnector₃`. -/
theorem frameConnector₃_def (n₁ n₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    frameConnector₃ n₁ n₂ = fun x ↦ (fderiv ℝ n₁ x).adjoint (n₂ x) := rfl

/-- Pointwise evaluation of `frameConnector₃`. -/
@[simp, grind =]
theorem frameConnector₃_apply (n₁ n₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    frameConnector₃ n₁ n₂ x = (fderiv ℝ n₁ x).adjoint (n₂ x) := rfl

private theorem fderiv_eq_frame_rankOne {n₁ n₂ u : EuclideanSpace ℝ (Fin 3)}
    (h : IsPosOrientedOrthonormalFrame n₁ n₂ u)
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    T = InnerProductSpace.rankOne ℝ n₁ (T.adjoint n₁) +
      InnerProductSpace.rankOne ℝ n₂ (T.adjoint n₂) +
      InnerProductSpace.rankOne ℝ u (T.adjoint u) := by
  apply ContinuousLinearMap.ext; intro v; conv_lhs => rw [h.basis_repr (T v)]
  simp only [add_apply, InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]

/-- **Frame connector gradient identities**: for a differentiable local oriented orthonormal frame
`(n₁, n₂, n)` near `x`, `∇n`, `∇n₁`, and `∇n₂` are determined by the connectors
`(c₁, c₂, d)`. -/
theorem fderiv_eq_connectors
    {n₁ n₂ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hframe : ∀ᶠ y in 𝓝 x, IsPosOrientedOrthonormalFrame (n₁ y) (n₂ y) (n y))
    (hn₁ : DifferentiableAt ℝ n₁ x) (hn₂ : DifferentiableAt ℝ n₂ x)
    (hn : DifferentiableAt ℝ n x) :
    fderiv ℝ n x =
        InnerProductSpace.rankOne ℝ (n₁ x) (frameConnector₁ n₁ n x) +
          InnerProductSpace.rankOne ℝ (n₂ x) (frameConnector₂ n₂ n x) ∧
      fderiv ℝ n₁ x =
        -InnerProductSpace.rankOne ℝ (n x) (frameConnector₁ n₁ n x) +
          InnerProductSpace.rankOne ℝ (n₂ x) (frameConnector₃ n₁ n₂ x) ∧
      fderiv ℝ n₂ x =
        -InnerProductSpace.rankOne ℝ (n x) (frameConnector₂ n₂ n x) -
          InnerProductSpace.rankOne ℝ (n₁ x) (frameConnector₃ n₁ n₂ x) := by
  have hx := hframe.self_of_nhds
  have hadj_n : (fderiv ℝ n x).adjoint (n x) = 0 :=
    adjoint_fderiv_apply_self_eq_zero (hframe.mono fun _ hy ↦ hy.norm_trd) hn
  have hadj_n1 : (fderiv ℝ n₁ x).adjoint (n₁ x) = 0 :=
    adjoint_fderiv_apply_self_eq_zero (hframe.mono fun _ hy ↦ hy.norm_fst) hn₁
  have hadj_n2 : (fderiv ℝ n₂ x).adjoint (n₂ x) = 0 :=
    adjoint_fderiv_apply_self_eq_zero (hframe.mono fun _ hy ↦ hy.norm_snd) hn₂
  have hadj_n1_n : (fderiv ℝ n₁ x).adjoint (n x) = -frameConnector₁ n₁ n x :=
    adjoint_fderiv_apply_eq_neg_of_inner_eq_zero
      (hframe.mono fun _ hy ↦ by rw [real_inner_comm]; exact hy.inner_fst_trd) hn hn₁
  have hadj_n2_n : (fderiv ℝ n₂ x).adjoint (n x) = -frameConnector₂ n₂ n x :=
    adjoint_fderiv_apply_eq_neg_of_inner_eq_zero
      (hframe.mono fun _ hy ↦ by rw [real_inner_comm]; exact hy.inner_snd_trd) hn hn₂
  have hadj_n2_n1 : (fderiv ℝ n₂ x).adjoint (n₁ x) = -frameConnector₃ n₁ n₂ x :=
    adjoint_fderiv_apply_eq_neg_of_inner_eq_zero
      (hframe.mono fun _ hy ↦ hy.inner_fst_snd) hn₁ hn₂
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [fderiv_eq_frame_rankOne hx (fderiv ℝ n x)]
    rw [hadj_n, map_zero, add_zero, frameConnector₁_apply, frameConnector₂_apply]
  · conv_lhs => rw [fderiv_eq_frame_rankOne hx (fderiv ℝ n₁ x)]
    rw [hadj_n1, map_zero, zero_add, hadj_n1_n, map_neg, frameConnector₃_apply, add_comm]
  · conv_lhs => rw [fderiv_eq_frame_rankOne hx (fderiv ℝ n₂ x)]
    rw [hadj_n2, map_zero, add_zero, hadj_n2_n, map_neg, hadj_n2_n1, map_neg]; abel

private lemma differentiableAt_adjoint_apply
    {a b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (ha : DifferentiableAt ℝ a x) (hb : ContDiffAt ℝ 2 b x) :
    DifferentiableAt ℝ (fun y ↦ (fderiv ℝ b y).adjoint (a y)) x :=
  ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 3))).toContinuousLinearMap.differentiableAt.comp x
    ((hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))).clm_apply ha

private lemma secondDeriv_inner_eq_sub
    {a b k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hk_eq : ∀ᶠ y in 𝓝 x, (fderiv ℝ b y).adjoint (a y) = k y)
    (ha : DifferentiableAt ℝ a x) (hb : ContDiffAt ℝ 2 b x) (hk : DifferentiableAt ℝ k x)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪a x, fderiv ℝ (fderiv ℝ b) x u v⟫_ℝ =
      ⟪fderiv ℝ k x u, v⟫_ℝ - ⟪fderiv ℝ a x u, fderiv ℝ b x v⟫_ℝ := by
  have hfb : DifferentiableAt ℝ (fderiv ℝ b) x :=
    (hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : (fun y ↦ ⟪a y, fderiv ℝ b y v⟫_ℝ) =ᶠ[𝓝 x] fun y ↦ ⟪k y, v⟫_ℝ :=
    hk_eq.mono fun y hy ↦ by dsimp only; rw [← ContinuousLinearMap.adjoint_inner_left, hy]
  have hlhs := DFunLike.congr_fun (heq.fderiv_eq (𝕜 := ℝ)) u
  rw [fderiv_inner_apply ℝ ha (hfb.clm_apply (differentiableAt_const v)) u,
    fderiv_inner_apply ℝ hk (differentiableAt_const v) u] at hlhs
  have hclm : fderiv ℝ (fun y ↦ fderiv ℝ b y v) x u = fderiv ℝ (fderiv ℝ b) x u v := by
    rw [fderiv_clm_apply hfb (differentiableAt_const v)]; simp
  simp only [hclm, fderiv_const_apply, zero_apply, inner_zero_right, zero_add] at hlhs
  linarith

private lemma selfAdjoint_of_inner_eq_secondDeriv
    {a b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hb : ContDiffAt ℝ 2 b x) {T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hT : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ⟪a x, fderiv ℝ (fderiv ℝ b) x u v⟫_ℝ = ⟪T u, v⟫_ℝ) : T.adjoint = T := by
  apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  nth_rw 1 [real_inner_comm]
  rw [← hT v u, (hb.isSymmSndFDerivAt (by simp)).eq v u, hT u v, real_inner_comm]

/-- **Second-derivative contraction formulas** in the local distortion frame `(n₁, n₂, n)` at a
`C²` point `x`. -/
theorem secondDeriv_inner_connectors
    {n₁ n₂ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hframe : ∀ᶠ y in 𝓝 x, IsPosOrientedOrthonormalFrame (n₁ y) (n₂ y) (n y))
    (hn₁ : ContDiffAt ℝ 2 n₁ x) (hn₂ : ContDiffAt ℝ 2 n₂ x) (hn : ContDiffAt ℝ 2 n x)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    let c₁ := frameConnector₁ n₁ n
    let c₂ := frameConnector₂ n₂ n
    let d := frameConnector₃ n₁ n₂
    ⟪n₁ x, fderiv ℝ (fderiv ℝ n) x u v⟫_ℝ =
        ⟪(fderiv ℝ c₁ x - InnerProductSpace.rankOne ℝ (c₂ x) (d x)) u, v⟫_ℝ ∧
      ⟪n₂ x, fderiv ℝ (fderiv ℝ n) x u v⟫_ℝ =
        ⟪(InnerProductSpace.rankOne ℝ (c₁ x) (d x) + fderiv ℝ c₂ x) u, v⟫_ℝ ∧
      ⟪n x, fderiv ℝ (fderiv ℝ n) x u v⟫_ℝ =
        ⟪(-InnerProductSpace.rankOne ℝ (c₁ x) (c₁ x) -
          InnerProductSpace.rankOne ℝ (c₂ x) (c₂ x)) u, v⟫_ℝ ∧
      ⟪n₁ x, fderiv ℝ (fderiv ℝ n₁) x u v⟫_ℝ =
        ⟪(-InnerProductSpace.rankOne ℝ (c₁ x) (c₁ x) -
          InnerProductSpace.rankOne ℝ (d x) (d x)) u, v⟫_ℝ ∧
      ⟪n₂ x, fderiv ℝ (fderiv ℝ n₁) x u v⟫_ℝ =
        ⟪(-InnerProductSpace.rankOne ℝ (c₁ x) (c₂ x) + fderiv ℝ d x) u, v⟫_ℝ ∧
      ⟪n x, fderiv ℝ (fderiv ℝ n₁) x u v⟫_ℝ =
        ⟪(-fderiv ℝ c₁ x - InnerProductSpace.rankOne ℝ (d x) (c₂ x)) u, v⟫_ℝ := by
  have hd₁ : DifferentiableAt ℝ n₁ x := hn₁.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ n₂ x := hn₂.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ n x := hn.differentiableAt (by norm_num)
  have hc₁ : DifferentiableAt ℝ (frameConnector₁ n₁ n) x := differentiableAt_adjoint_apply hd₁ hn
  have hc₂ : DifferentiableAt ℝ (frameConnector₂ n₂ n) x := differentiableAt_adjoint_apply hd₂ hn
  have hd₃ : DifferentiableAt ℝ (frameConnector₃ n₁ n₂) x := differentiableAt_adjoint_apply hd₂ hn₁
  obtain ⟨hGn, hGn₁, hGn₂⟩ := fderiv_eq_connectors hframe hd₁ hd₂ hd
  have hx := hframe.self_of_nhds
  have hev_frame : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
      IsPosOrientedOrthonormalFrame (n₁ z) (n₂ z) (n z) := eventually_eventually_nhds.mpr hframe
  have hk_n : ∀ᶠ y in 𝓝 x, (fderiv ℝ n y).adjoint (n y) = 0 := by
    filter_upwards [hev_frame, hn.eventually (by norm_num)] with y hyf hyn
    exact adjoint_fderiv_apply_self_eq_zero (hyf.mono fun _ hz ↦ hz.norm_trd)
      (hyn.differentiableAt (by norm_num))
  have hk_n₁ : ∀ᶠ y in 𝓝 x, (fderiv ℝ n₁ y).adjoint (n₁ y) = 0 := by
    filter_upwards [hev_frame, hn₁.eventually (by norm_num)] with y hyf hyn1
    exact adjoint_fderiv_apply_self_eq_zero (hyf.mono fun _ hz ↦ hz.norm_fst)
      (hyn1.differentiableAt (by norm_num))
  have hk_n_n₁ : ∀ᶠ y in 𝓝 x, (fderiv ℝ n₁ y).adjoint (n y) = -frameConnector₁ n₁ n y := by
    filter_upwards [hev_frame, hn.eventually (by norm_num), hn₁.eventually (by norm_num)] with
      y hyf hyn hyn1
    exact adjoint_fderiv_apply_eq_neg_of_inner_eq_zero
      (hyf.mono fun _ hz ↦ by rw [real_inner_comm]; exact hz.inner_fst_trd)
      (hyn.differentiableAt (by norm_num)) (hyn1.differentiableAt (by norm_num))
  have e11 : ⟪n₁ x, n₁ x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx.norm_fst, one_pow]
  have e22 : ⟪n₂ x, n₂ x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx.norm_snd, one_pow]
  have euu : ⟪n x, n x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx.norm_trd, one_pow]
  have e21 : ⟪n₂ x, n₁ x⟫_ℝ = 0 := by rw [real_inner_comm, hx.inner_fst_snd]
  have eu1 : ⟪n x, n₁ x⟫_ℝ = 0 := by rw [real_inner_comm, hx.inner_fst_trd]
  have eu2 : ⟪n x, n₂ x⟫_ℝ = 0 := by rw [real_inner_comm, hx.inner_snd_trd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [secondDeriv_inner_eq_sub (Eventually.of_forall fun _ ↦ rfl) hd₁ hn hc₁ u v, hGn₁, hGn,
      ← frameConnector₁_def]
    simp only [add_apply, sub_apply, neg_apply, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_add_right, inner_neg_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      e22, e21, eu1, eu2]; ring
  · rw [secondDeriv_inner_eq_sub (Eventually.of_forall fun _ ↦ rfl) hd₂ hn hc₂ u v, hGn₂, hGn,
      ← frameConnector₂_def]
    simp only [add_apply, sub_apply, neg_apply, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_add_right, inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
      e11, hx.inner_fst_snd, eu1, eu2]; ring
  · rw [secondDeriv_inner_eq_sub hk_n hd hn (differentiableAt_const _) u v, hGn]
    simp only [fderiv_const_apply, zero_apply, inner_zero_left, zero_sub, add_apply,
      InnerProductSpace.rankOne_apply, inner_add_left, inner_add_right, inner_neg_left,
      inner_sub_left, sub_apply, neg_apply, real_inner_smul_left, real_inner_smul_right, e11, e22,
      hx.inner_fst_snd, e21]; ring
  · rw [secondDeriv_inner_eq_sub hk_n₁ hd₁ hn₁ (differentiableAt_const _) u v, hGn₁]
    simp only [fderiv_const_apply, zero_apply, inner_zero_left, zero_sub, add_apply, sub_apply,
      neg_apply, InnerProductSpace.rankOne_apply, inner_add_left, inner_add_right, inner_neg_left,
      inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, e22, euu,
      hx.inner_snd_trd, eu2]; ring
  · rw [secondDeriv_inner_eq_sub (Eventually.of_forall fun _ ↦ rfl) hd₂ hn₁ hd₃ u v, hGn₂, hGn₁,
      ← frameConnector₃_def]
    simp only [add_apply, sub_apply, neg_apply, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_add_right, inner_sub_left, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, euu, hx.inner_fst_snd, hx.inner_fst_trd, eu2]; ring
  · rw [secondDeriv_inner_eq_sub hk_n_n₁ hd hn₁ hc₁.neg u v, hGn, hGn₁,
      show (fun y ↦ -frameConnector₁ n₁ n y) = -frameConnector₁ n₁ n from rfl, fderiv_neg]
    simp only [add_apply, sub_apply, neg_apply, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_add_right, inner_neg_left, inner_neg_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, e22, hx.inner_fst_snd, hx.inner_fst_trd, hx.inner_snd_trd]; ring

/-- **Second-derivative compatibility symmetry conditions**: for a `C²` local oriented
orthonormal frame `(n₁, n₂, n)` near `x`, all six contracted second-gradient tensors are
self-adjoint. -/
theorem isSymmetric_connectors_secondDeriv
    {n₁ n₂ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hframe : ∀ᶠ y in 𝓝 x, IsPosOrientedOrthonormalFrame (n₁ y) (n₂ y) (n y))
    (hn₁ : ContDiffAt ℝ 2 n₁ x) (hn₂ : ContDiffAt ℝ 2 n₂ x) (hn : ContDiffAt ℝ 2 n x) :
    let c₁ := frameConnector₁ n₁ n
    let c₂ := frameConnector₂ n₂ n
    let d := frameConnector₃ n₁ n₂
    (fderiv ℝ c₁ x - InnerProductSpace.rankOne ℝ (c₂ x) (d x)).adjoint =
        fderiv ℝ c₁ x - InnerProductSpace.rankOne ℝ (c₂ x) (d x) ∧
      (InnerProductSpace.rankOne ℝ (c₁ x) (d x) + fderiv ℝ c₂ x).adjoint =
        InnerProductSpace.rankOne ℝ (c₁ x) (d x) + fderiv ℝ c₂ x ∧
      (-InnerProductSpace.rankOne ℝ (c₁ x) (c₁ x) -
          InnerProductSpace.rankOne ℝ (c₂ x) (c₂ x)).adjoint =
        -InnerProductSpace.rankOne ℝ (c₁ x) (c₁ x) -
          InnerProductSpace.rankOne ℝ (c₂ x) (c₂ x) ∧
      (-InnerProductSpace.rankOne ℝ (c₁ x) (c₁ x) -
          InnerProductSpace.rankOne ℝ (d x) (d x)).adjoint =
        -InnerProductSpace.rankOne ℝ (c₁ x) (c₁ x) -
          InnerProductSpace.rankOne ℝ (d x) (d x) ∧
      (-InnerProductSpace.rankOne ℝ (c₁ x) (c₂ x) + fderiv ℝ d x).adjoint =
        -InnerProductSpace.rankOne ℝ (c₁ x) (c₂ x) + fderiv ℝ d x ∧
      (-fderiv ℝ c₁ x - InnerProductSpace.rankOne ℝ (d x) (c₂ x)).adjoint =
        -fderiv ℝ c₁ x - InnerProductSpace.rankOne ℝ (d x) (c₂ x) := by
  have h := fun u v ↦ secondDeriv_inner_connectors hframe hn₁ hn₂ hn u v
  refine ⟨selfAdjoint_of_inner_eq_secondDeriv hn (fun u v ↦ (h u v).1),
    selfAdjoint_of_inner_eq_secondDeriv hn (fun u v ↦ (h u v).2.1),
    selfAdjoint_of_inner_eq_secondDeriv hn (fun u v ↦ (h u v).2.2.1),
    selfAdjoint_of_inner_eq_secondDeriv hn₁ (fun u v ↦ (h u v).2.2.2.1),
    selfAdjoint_of_inner_eq_secondDeriv hn₁ (fun u v ↦ (h u v).2.2.2.2.1),
    selfAdjoint_of_inner_eq_secondDeriv hn₁ (fun u v ↦ (h u v).2.2.2.2.2)⟩

end FrameConnectors

/-! ### Section 5: Domain-Authentic 3D Witnesses and Ericksen Sharpness -/

section Witnesses

@[simp] theorem splayScalar_const (u x : EuclideanSpace ℝ (Fin 3)) :
    splayScalar (fun _ ↦ u) x = 0 := by
  simp [splayScalar_apply, PaperLib.Analysis.PDE.spatialDiv_apply]

@[simp] theorem twistScalar_const (u x : EuclideanSpace ℝ (Fin 3)) :
    twistScalar (fun _ ↦ u) x = 0 := by simp [twistScalar_apply]

@[simp] theorem bendVec_const (u x : EuclideanSpace ℝ (Fin 3)) :
    bendVec (fun _ ↦ u) x = 0 := by simp [bendVec_apply]

@[simp] theorem octupolarSplay_const (u x : EuclideanSpace ℝ (Fin 3)) :
    octupolarSplay (fun _ ↦ u) x = 0 := by ext v; simp

@[simp] theorem octupolarSplayScalar_const (u x : EuclideanSpace ℝ (Fin 3)) :
    octupolarSplayScalar (fun _ ↦ u) x = 0 := by simp [octupolarSplayScalar_apply]

@[simp] theorem oseenFrankDensity_const (K₁₁ K₂₂ K₃₃ K₂₄ : ℝ) (u x : EuclideanSpace ℝ (Fin 3)) :
    oseenFrankDensity K₁₁ K₂₂ K₃₃ K₂₄ (fun _ ↦ u) x = 0 := by simp [oseenFrankDensity_apply]

/-- Unit radial **hedgehog** director field `y ↦ ‖y‖⁻¹ • y` on `ℝ³` (returning `0` at `0`). -/
def radialHedgehog (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := ‖y‖⁻¹ • y

/-- Definitional unfolding of `radialHedgehog`. -/
theorem radialHedgehog_def :
    radialHedgehog = fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹ • y := rfl

/-- Pointwise evaluation of `radialHedgehog`. -/
theorem radialHedgehog_apply (y : EuclideanSpace ℝ (Fin 3)) :
    radialHedgehog y = ‖y‖⁻¹ • y := rfl

theorem norm_radialHedgehog {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖radialHedgehog x‖ = 1 := by
  rw [radialHedgehog_apply, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem eventually_norm_radialHedgehog {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ‖radialHedgehog y‖ = 1 :=
  (isOpen_ne.eventually_mem hx).mono fun _ hy ↦ norm_radialHedgehog hy

/-- Fréchet derivative of `radialHedgehog` at any `x ≠ 0`:
`∇(y / ‖y‖)(x) = ‖x‖⁻¹ P(radialHedgehog x)`. -/
theorem hasFDerivAt_radialHedgehog {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasFDerivAt radialHedgehog (‖x‖⁻¹ • orthPlaneProj (radialHedgehog x)) x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsqrt := Real.hasDerivAt_sqrt (pow_ne_zero 2 hnx)
  have hinv_sqrt : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (-(2 * ‖x‖ ^ 3)⁻¹) (‖x‖ ^ 2) := by
    refine ((hasDerivAt_inv (by rw [Real.sqrt_sq (norm_nonneg x)]; exact hnx)).comp
      (‖x‖ ^ 2) hsqrt).congr_deriv ?_
    rw [Real.sqrt_sq (norm_nonneg x), one_div]; field_simp [hnx]
  have hnorm_inv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹)
      ((-(‖x‖ ^ 3)⁻¹) • innerSL ℝ x) x := by
    have hcomp := hinv_sqrt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hfun : (fun t : ℝ ↦ (Real.sqrt t)⁻¹) ∘ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) =
        fun y ↦ ‖y‖⁻¹ := by ext y; simp [Real.sqrt_sq (norm_nonneg y)]
    rw [hfun] at hcomp
    refine hcomp.congr_fderiv ?_
    ext v; simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply]
    field_simp [hnx]
  refine (hnorm_inv.smul (hasFDerivAt_id x)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [smul_apply, orthPlaneProj_apply, radialHedgehog_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_smul_left, id_eq]
  have hcoeff : -(‖x‖ ^ 3)⁻¹ * ⟪x, v⟫_ℝ = -(‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫_ℝ) * ‖x‖⁻¹) := by
    field_simp [hnx]
  rw [smul_sub, smul_smul, smul_smul, hcoeff, neg_smul, sub_eq_add_neg]

theorem fderiv_radialHedgehog {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    fderiv ℝ radialHedgehog x = ‖x‖⁻¹ • orthPlaneProj (radialHedgehog x) :=
  (hasFDerivAt_radialHedgehog hx).fderiv

/-- The radial hedgehog field is irrotational (`curl = 0`) away from the origin. -/
theorem spatialCurl_radialHedgehog {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    TauCeti.PDE.spatialCurl radialHedgehog x = 0 := by
  have hdiff : DifferentiableAt ℝ radialHedgehog x :=
    (hasFDerivAt_radialHedgehog hx).differentiableAt
  have hadj : (fderiv ℝ radialHedgehog x).adjoint = fderiv ℝ radialHedgehog x := by
    rw [fderiv_radialHedgehog hx, map_smul, adjoint_orthPlaneProj]
  have hcross : ∀ v : EuclideanSpace ℝ (Fin 3),
      TauCeti.PDE.crossVec3 (TauCeti.PDE.spatialCurl radialHedgehog x) v = 0 := fun v ↦ by
    rw [← fderiv_sub_adjoint_apply hdiff v, hadj, sub_self, zero_apply]
  have h0 := congrArg (fun w ↦ w 2) (hcross (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
  have h1 := congrArg (fun w ↦ w 0) (hcross (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have h2 := congrArg (fun w ↦ w 1) (hcross (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
  simp only [TauCeti.PDE.crossVec3_apply_zero, TauCeti.PDE.crossVec3_apply_one,
    TauCeti.PDE.crossVec3_apply_two, PiLp.single_apply, PiLp.zero_apply] at h0 h1 h2
  norm_num at h0 h1 h2; exact euclidean3_ext h0 h1 h2

/-- Splay of `radialHedgehog` at `x ≠ 0` equals `2 / ‖x‖`. -/
theorem splayScalar_radialHedgehog {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    splayScalar radialHedgehog x = 2 / ‖x‖ := by
  have hdiff := (hasFDerivAt_radialHedgehog hx).differentiableAt
  rw [splayScalar_apply, PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hdiff,
    fderiv_radialHedgehog hx, ContinuousLinearMap.toLinearMap_smul, map_smul,
    trace_orthPlaneProj_of_norm_eq_one (norm_radialHedgehog hx), smul_eq_mul, div_eq_inv_mul,
    mul_comm]

/-- Twist of `radialHedgehog` vanishes away from the origin. -/
theorem twistScalar_radialHedgehog {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    twistScalar radialHedgehog x = 0 := by
  rw [twistScalar_apply, spatialCurl_radialHedgehog hx, inner_zero_right]

/-- Bend of `radialHedgehog` vanishes away from the origin. -/
theorem bendVec_radialHedgehog {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    bendVec radialHedgehog x = 0 := by
  rw [bendVec_apply, spatialCurl_radialHedgehog hx, TauCeti.PDE.crossVec3_zero_right]

/-- Octupolar splay tensor of `radialHedgehog` vanishes away from the origin. -/
theorem octupolarSplay_radialHedgehog {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    octupolarSplay radialHedgehog x = 0 := by
  rw [octupolarSplay_def, fderiv_radialHedgehog hx, bendVec_radialHedgehog hx,
    twistScalar_radialHedgehog hx, splayScalar_radialHedgehog hx]
  ext v; simp [show (2 / ‖x‖) / 2 = ‖x‖⁻¹ by ring]

/-- Octupolar splay amplitude of `radialHedgehog` vanishes away from the origin. -/
theorem octupolarSplayScalar_radialHedgehog {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    octupolarSplayScalar radialHedgehog x = 0 := by
  rw [octupolarSplayScalar_apply, octupolarSplay_radialHedgehog hx, norm_zero]

/-- Oseen–Frank elastic energy density of `radialHedgehog` at `x ≠ 0` equals
`2 * (K₁₁ - K₂₄) / ‖x‖ ^ 2`. -/
theorem oseenFrankDensity_radialHedgehog (K₁₁ K₂₂ K₃₃ K₂₄ : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    oseenFrankDensity K₁₁ K₂₂ K₃₃ K₂₄ radialHedgehog x = 2 * (K₁₁ - K₂₄) / ‖x‖ ^ 2 := by
  have hdiff := (hasFDerivAt_radialHedgehog hx).differentiableAt
  rw [oseenFrankDensity_eq_characteristics K₁₁ K₂₂ K₃₃ K₂₄
      (eventually_norm_radialHedgehog hx) hdiff,
    splayScalar_radialHedgehog hx, twistScalar_radialHedgehog hx, bendVec_radialHedgehog hx,
    octupolarSplayScalar_radialHedgehog hx]
  simp; ring

/-- **Sharpness of Ericksen's inequality `K₂₄ ≤ K₁₁`**: whenever `K₁₁ < K₂₄`, the unit radial
hedgehog field at `e₀ = (1, 0, 0)` has strictly negative Oseen–Frank energy density. -/
theorem exists_oseenFrankDensity_neg_of_lt_k24 {K₁₁ K₂₂ K₃₃ K₂₄ : ℝ} (hlt : K₁₁ < K₂₄) :
    ∃ (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)),
      (∀ᶠ y in 𝓝 x, ‖n y‖ = 1) ∧ DifferentiableAt ℝ n x ∧
        oseenFrankDensity K₁₁ K₂₂ K₃₃ K₂₄ n x < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : e₀ ≠ 0 := by
    intro h0; have h := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0; simp [e₀] at h
  have hnorm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  refine ⟨radialHedgehog, e₀, eventually_norm_radialHedgehog he₀,
    (hasFDerivAt_radialHedgehog he₀).differentiableAt, ?_⟩
  rw [oseenFrankDensity_radialHedgehog K₁₁ K₂₂ K₃₃ K₂₄ he₀, hnorm, one_pow, div_one]; linarith

/-- Meyer's **heliconical twist-bend** director field
`y ↦ (sin α cos (k y₂), sin α sin (k y₂), cos α)` on `ℝ³`. -/
def heliconicalField (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin α * Real.cos (k * y 2), Real.sin α * Real.sin (k * y 2), Real.cos α]

/-- Definitional unfolding of `heliconicalField`. -/
theorem heliconicalField_def (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    heliconicalField α k y = WithLp.toLp 2
      ![Real.sin α * Real.cos (k * y 2), Real.sin α * Real.sin (k * y 2), Real.cos α] := rfl

@[simp, grind =] theorem heliconicalField_apply_zero (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    heliconicalField α k y 0 = Real.sin α * Real.cos (k * y 2) := rfl

@[simp, grind =] theorem heliconicalField_apply_one (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    heliconicalField α k y 1 = Real.sin α * Real.sin (k * y 2) := rfl

@[simp, grind =] theorem heliconicalField_apply_two (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    heliconicalField α k y 2 = Real.cos α := rfl

/-- The heliconical field is everywhere of unit norm. -/
@[simp] theorem norm_heliconicalField (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖heliconicalField α k y‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, heliconicalField_apply_zero, heliconicalField_apply_one,
    heliconicalField_apply_two]
  calc (Real.sin α * Real.cos (k * y 2)) ^ 2 + (Real.sin α * Real.sin (k * y 2)) ^ 2 +
        Real.cos α ^ 2
      = Real.sin α ^ 2 * (Real.cos (k * y 2) ^ 2 + Real.sin (k * y 2) ^ 2) + Real.cos α ^ 2 := by
        ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]

private noncomputable def heliconicalDerivVec (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-k * Real.sin α * Real.sin (k * y 2), k * Real.sin α * Real.cos (k * y 2), 0]

private theorem hasFDerivAt_heliconicalField (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (heliconicalField α k)
      (InnerProductSpace.rankOne ℝ (heliconicalDerivVec α k y)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) y := by
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hθ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ k * z 2) (k • p2) y :=
    p2.hasFDerivAt.const_smul k
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.sin α * Real.cos (k * z 2))
      ((-k * Real.sin α * Real.sin (k * y 2)) • p2) y := by
    refine (((Real.hasDerivAt_cos (k * y 2)).const_mul (Real.sin α)).comp_hasFDerivAt y
      hθ).congr_fderiv ?_
    rw [smul_smul]; congr 1; ring
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.sin α * Real.sin (k * z 2))
      ((k * Real.sin α * Real.cos (k * y 2)) • p2) y := by
    refine (((Real.hasDerivAt_sin (k * y 2)).const_mul (Real.sin α)).comp_hasFDerivAt y
      hθ).congr_fderiv ?_
    rw [smul_smul]; congr 1; ring
  have h2 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦ Real.cos α) (0 : _ →L[ℝ] ℝ) y :=
    hasFDerivAt_const _ _
  have hpi : HasFDerivAt (fun z ↦ WithLp.ofLp (heliconicalField α k z))
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        ![(-k * Real.sin α * Real.sin (k * y 2)) • p2,
          (k * Real.sin α * Real.cos (k * y 2)) • p2, (0 : _ →L[ℝ] ℝ)] i) y := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  refine ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp
    y hpi).congr_fderiv ?_
  ext w i; fin_cases i <;>
    simp [heliconicalDerivVec, p2, EuclideanSpace.inner_single_left, mul_comm, mul_assoc]

private theorem partialDeriv_heliconicalField (α k : ℝ) (i j : Fin 3)
    (y : EuclideanSpace ℝ (Fin 3)) :
    PaperLib.Analysis.PDE.partialDeriv j (fun z ↦ heliconicalField α k z i) y =
      if j = 2 then heliconicalDerivVec α k y i else 0 := by
  have hd := (hasFDerivAt_heliconicalField α k y).differentiableAt
  rw [PaperLib.Analysis.PDE.partialDeriv_proj j i hd, PaperLib.Analysis.PDE.partialDeriv_apply,
    (hasFDerivAt_heliconicalField α k y).fderiv, InnerProductSpace.rankOne_apply,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  fin_cases j <;> simp

/-- Splay of the heliconical field vanishes identically. -/
theorem splayScalar_heliconicalField (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    splayScalar (heliconicalField α k) y = 0 := by
  rw [splayScalar_apply, PaperLib.Analysis.PDE.spatialDiv_apply, Fin.sum_univ_three,
    partialDeriv_heliconicalField, partialDeriv_heliconicalField, partialDeriv_heliconicalField]
  simp [heliconicalDerivVec]

/-- Spatial curl of the heliconical field. -/
theorem spatialCurl_heliconicalField (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.spatialCurl (heliconicalField α k) y =
      WithLp.toLp 2
        ![-k * Real.sin α * Real.cos (k * y 2), -k * Real.sin α * Real.sin (k * y 2), 0] := by
  apply euclidean3_ext
  · rw [TauCeti.PDE.spatialCurl_apply_zero, partialDeriv_heliconicalField,
      partialDeriv_heliconicalField]; simp [heliconicalDerivVec]
  · rw [TauCeti.PDE.spatialCurl_apply_one, partialDeriv_heliconicalField,
      partialDeriv_heliconicalField]; simp [heliconicalDerivVec]
  · rw [TauCeti.PDE.spatialCurl_apply_two, partialDeriv_heliconicalField,
      partialDeriv_heliconicalField]; simp

/-- Twist of the heliconical field equals `-k * Real.sin α ^ 2`. -/
theorem twistScalar_heliconicalField (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    twistScalar (heliconicalField α k) y = -k * Real.sin α ^ 2 := by
  rw [twistScalar_apply, spatialCurl_heliconicalField, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, heliconicalField_apply_zero,
    heliconicalField_apply_one, heliconicalField_apply_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul,
    add_zero]
  calc -k * Real.sin α * Real.cos (k * y 2) * (Real.sin α * Real.cos (k * y 2)) +
        -k * Real.sin α * Real.sin (k * y 2) * (Real.sin α * Real.sin (k * y 2))
      = -k * Real.sin α ^ 2 * (Real.cos (k * y 2) ^ 2 + Real.sin (k * y 2) ^ 2) := by ring
    _ = -k * Real.sin α ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Bend vector of the heliconical field. -/
theorem bendVec_heliconicalField (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    bendVec (heliconicalField α k) y =
      WithLp.toLp 2
        ![k * Real.sin α * Real.cos α * Real.sin (k * y 2),
          -k * Real.sin α * Real.cos α * Real.cos (k * y 2), 0] := by
  rw [bendVec_apply, spatialCurl_heliconicalField]
  apply euclidean3_ext <;>
    simp only [TauCeti.PDE.crossVec3_apply_zero, TauCeti.PDE.crossVec3_apply_one,
      TauCeti.PDE.crossVec3_apply_two, heliconicalField_apply_zero, heliconicalField_apply_one,
      heliconicalField_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;> ring

/-- Squared bend norm of the heliconical field equals `(k * Real.sin α * Real.cos α) ^ 2`. -/
theorem norm_sq_bendVec_heliconicalField (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖bendVec (heliconicalField α k) y‖ ^ 2 = (k * Real.sin α * Real.cos α) ^ 2 := by
  rw [bendVec_heliconicalField, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  calc (k * Real.sin α * Real.cos α * Real.sin (k * y 2)) ^ 2 +
        (-k * Real.sin α * Real.cos α * Real.cos (k * y 2)) ^ 2 + 0 ^ 2
      = (k * Real.sin α * Real.cos α) ^ 2 *
          (Real.sin (k * y 2) ^ 2 + Real.cos (k * y 2) ^ 2) := by ring
    _ = (k * Real.sin α * Real.cos α) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Octupolar splay amplitude of the heliconical field equals `|k| * Real.sin α ^ 2 / 2`. -/
theorem octupolarSplayScalar_heliconicalField (α k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    octupolarSplayScalar (heliconicalField α k) y = |k| * Real.sin α ^ 2 / 2 := by
  have hcomp : fderiv ℝ (heliconicalField α k) y ∘L fderiv ℝ (heliconicalField α k) y = 0 := by
    rw [(hasFDerivAt_heliconicalField α k y).fderiv, InnerProductSpace.rankOne_comp_rankOne]
    have h0 : ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ), heliconicalDerivVec α k y⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]; rfl
    rw [h0, zero_smul]
  have hsv := two_mul_octupolarSplayScalar_sq (Eventually.of_forall (norm_heliconicalField α k))
    (hasFDerivAt_heliconicalField α k y).differentiableAt
  rw [hcomp, ContinuousLinearMap.toLinearMap_zero, map_zero, zero_add,
    splayScalar_heliconicalField, twistScalar_heliconicalField] at hsv
  have hsq : octupolarSplayScalar (heliconicalField α k) y ^ 2 =
      (|k| * Real.sin α ^ 2 / 2) ^ 2 := by
    have hsqk : (-k * Real.sin α ^ 2) ^ 2 = (|k| * Real.sin α ^ 2) ^ 2 := by
      calc (-k * Real.sin α ^ 2) ^ 2 = k ^ 2 * Real.sin α ^ 4 := by ring
        _ = |k| ^ 2 * Real.sin α ^ 4 := by rw [sq_abs]
        _ = (|k| * Real.sin α ^ 2) ^ 2 := by ring
    linarith [hsqk]
  exact (sq_eq_sq₀ (octupolarSplayScalar_nonneg _ _) (by positivity)).mp hsq

/-- **Twist-bend heliconical witness**: for `α ∈ (0, π / 2)` and `k ≠ 0`, `heliconicalField α k`
is everywhere a unit-norm twist-bend field with zero splay, nonzero twist, nonzero bend,
strictly positive octupolar splay `q = |k| sin² α / 2 > 0`, and `|T| = 2 q`. -/
theorem heliconicalField_witness {α k : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi / 2) (hk : k ≠ 0)
    (y : EuclideanSpace ℝ (Fin 3)) :
    ‖heliconicalField α k y‖ = 1 ∧ splayScalar (heliconicalField α k) y = 0 ∧
      twistScalar (heliconicalField α k) y ≠ 0 ∧ bendVec (heliconicalField α k) y ≠ 0 ∧
      0 < octupolarSplayScalar (heliconicalField α k) y ∧
      |twistScalar (heliconicalField α k) y| =
        2 * octupolarSplayScalar (heliconicalField α k) y := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαpi⟩
  refine ⟨norm_heliconicalField α k y, splayScalar_heliconicalField α k y, ?_, ?_, ?_, ?_⟩
  · rw [twistScalar_heliconicalField]
    exact mul_ne_zero (neg_ne_zero.mpr hk) (pow_ne_zero 2 hsin.ne')
  · intro hb0
    have hsq := norm_sq_bendVec_heliconicalField α k y
    rw [hb0, norm_zero, zero_pow two_ne_zero] at hsq
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hk hsin.ne') hcos.ne') hsq.symm
  · rw [octupolarSplayScalar_heliconicalField]; have habsk := abs_pos.mpr hk; positivity
  · rw [twistScalar_heliconicalField, octupolarSplayScalar_heliconicalField, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg (Real.sin α))]
    ring

end Witnesses

end EuclideanGeometry

