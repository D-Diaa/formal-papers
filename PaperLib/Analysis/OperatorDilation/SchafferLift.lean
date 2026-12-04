/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.OperatorDilation.CharacteristicFunction
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Isometric Lifts, Schäffer's Minimal Isometric Lift, and Parrott's Completion Theorem

This module develops the single-operator Sz.-Nagy–Foias isometric lift theory, Schäffer's canonical
minimal isometric lift, uniqueness of minimal isometric lifts up to unitary equivalence, and
Parrott's $2 \times 2$ contraction completion theorem on complex Hilbert spaces:

1. **Isometric lifts and minimal reducing subspaces**: `OperatorDilation.IsIsometricLift`,
   `OperatorDilation.IsMinimalIsometricLift`, `OperatorDilation.minimalSubspace`, and restriction
   to the minimal reducing subspace (`OperatorDilation.minimalLiftOp`,
   `OperatorDilation.minimalLiftEmbed`, `OperatorDilation.isMinimalIsometricLift_minimalLift`).
2. **Schäffer's minimal isometric lift and unitary uniqueness**:
   `OperatorDilation.schafferEmbed`, `OperatorDilation.schafferIsometricLift`,
   `OperatorDilation.isMinimalIsometricLift_schafferIsometricLift`, and
   `OperatorDilation.existsUnique_unitary_between_minimalIsometricLifts`.
3. **Parrott's $2 \times 2$ contraction completion theorem**:
   `OperatorDilation.parrott_twoByTwo_contraction_completion` via Douglas's domain factorization,
   alongside the concrete witness
   `OperatorDilation.parrott_completion_euclideanSpace_fin_two_witness`.

## Main declarations

* `OperatorDilation.IsIsometricLift`, `OperatorDilation.IsMinimalIsometricLift`,
  `OperatorDilation.minimalSubspace`, `OperatorDilation.minimalLiftOp`,
  `OperatorDilation.minimalLiftEmbed`, `OperatorDilation.isMinimalIsometricLift_minimalLift`.
* `OperatorDilation.schafferEmbed`, `OperatorDilation.schafferIsometricLift`,
  `OperatorDilation.isMinimalIsometricLift_schafferIsometricLift`,
  `OperatorDilation.existsUnique_unitary_between_minimalIsometricLifts`.
* `OperatorDilation.parrott_twoByTwo_contraction_completion`.
* `OperatorDilation.parrott_completion_euclideanSpace_fin_two_witness`.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct lp ENNReal

namespace OperatorDilation

section Helpers

private lemma isometry_pow' {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {V : K →L[ℂ] K} (hV : Isometry V) (n : ℕ) : Isometry (V ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isometry_id
  | succ k ih => rw [pow_succ]; exact ih.comp hV

private lemma clm_inner_map_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {T : E →L[ℂ] F} (hT : Isometry T) (x y : E) :
    ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (⟨T.toLinearMap, hT.norm_map_of_map_zero (map_zero T)⟩ : E →ₗᵢ[ℂ] F).inner_map_map x y

private lemma isometry_adjoint_comp_self {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F} (hT : Isometry T) : T.adjoint ∘L T = 1 := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left, clm_inner_map_map hT, one_apply_eq_self]

private lemma isometry_adjoint_apply_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F} (hT : Isometry T) (x : E) : T.adjoint (T x) = x :=
  DFunLike.congr_fun (isometry_adjoint_comp_self hT) x

private lemma one_sub_adjoint_comp_self_nonneg {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {R : E →L[ℂ] F} (hR : ‖R‖ ≤ 1) : 0 ≤ 1 - R.adjoint ∘L R := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isPositive_one.isSelfAdjoint.sub (isPositive_adjoint_comp_self R).isSelfAdjoint,
    fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply]
  simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
    adjoint_inner_left, ← @InnerProductSpace.norm_sq_eq_re_inner ℂ E,
    ← @InnerProductSpace.norm_sq_eq_re_inner ℂ F]
  have hx : ‖R x‖ ≤ ‖x‖ := (R.le_of_opNorm_le hR x).trans_eq (one_mul _)
  nlinarith [norm_nonneg (R x), norm_nonneg x]

private lemma norm_posSqrt_one_sub_adjoint_comp_self_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {R : E →L[ℂ] F} (hR : ‖R‖ ≤ 1) (x : E) :
    ‖(1 - R.adjoint ∘L R).posSqrt x‖ ^ 2 = ‖x‖ ^ 2 - ‖R x‖ ^ 2 := by
  rw [norm_posSqrt_apply_sq (one_sub_adjoint_comp_self_nonneg hR)]
  simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
    adjoint_inner_left, ← @InnerProductSpace.norm_sq_eq_re_inner ℂ E,
    ← @InnerProductSpace.norm_sq_eq_re_inner ℂ F]

private lemma isometry_decomp_id {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ι : E →L[ℂ] F) (hι : Isometry ι) :
    ι ∘L ι.adjoint +
      (LinearMap.range ι.toLinearMap)ᗮ.subtypeL ∘L
        (LinearMap.range ι.toLinearMap)ᗮ.subtypeL.adjoint = 1 := by
  let Q := (LinearMap.range ι.toLinearMap)ᗮ
  have : CompleteSpace Q := (Submodule.isClosed_orthogonal _).completeSpace_coe
  ext u
  have hmem : u - ι (ι.adjoint u) ∈ Q := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    rw [inner_sub_right, ContinuousLinearMap.coe_coe, clm_inner_map_map hι, adjoint_inner_right,
      sub_self]
  have hq : Q.subtypeL.adjoint u = ⟨u - ι (ι.adjoint u), hmem⟩ := by
    refine ext_inner_left ℂ fun v ↦ ?_
    rw [adjoint_inner_right, Submodule.subtypeL_apply]
    have hv : ⟪(v : F), ι (ι.adjoint u)⟫_ℂ = 0 := by
      rw [inner_eq_zero_symm]
      exact (Submodule.mem_orthogonal _ (v : F)).mp v.2 _ ⟨ι.adjoint u, rfl⟩
    symm
    change ⟪(v : F), u - ι (ι.adjoint u)⟫_ℂ = ⟪(v : F), u⟫_ℂ
    rw [inner_sub_right, hv, sub_zero]
  change ι (ι.adjoint u) + Q.subtypeL (Q.subtypeL.adjoint u) = u
  simp [hq]

private lemma isometry_orth_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ι : E →L[ℂ] F) (hι : Isometry ι) (u : F) :
    ‖u‖ ^ 2 =
      ‖ι.adjoint u‖ ^ 2 + ‖(LinearMap.range ι.toLinearMap)ᗮ.subtypeL.adjoint u‖ ^ 2 := by
  let Q := (LinearMap.range ι.toLinearMap)ᗮ
  have : CompleteSpace Q := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hsplit : u = ι (ι.adjoint u) + Q.subtypeL (Q.subtypeL.adjoint u) :=
    (DFunLike.congr_fun (isometry_decomp_id ι hι) u).symm
  have horth : ⟪ι (ι.adjoint u), Q.subtypeL (Q.subtypeL.adjoint u)⟫_ℂ = 0 := by
    rw [Submodule.subtypeL_apply]
    have hmem0 : ∀ w ∈ LinearMap.range ι.toLinearMap,
        ⟪w, (Q.subtypeL.adjoint u : F)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (Q.subtypeL.adjoint u).2
    exact hmem0 _ ⟨ι.adjoint u, rfl⟩
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (ι (ι.adjoint u)) (Q.subtypeL (Q.subtypeL.adjoint u)) horth
  rw [← hsplit, hι.norm_map_of_map_zero (map_zero ι), Submodule.subtypeL_apply,
    Submodule.norm_coe] at hpyth
  simpa only [sq] using hpyth

private lemma isometry_orth_add_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ι : E →L[ℂ] F) (hι : Isometry ι) (a : E)
    (b : (LinearMap.range ι.toLinearMap)ᗮ) :
    ‖ι a + (LinearMap.range ι.toLinearMap)ᗮ.subtypeL b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have horth : ⟪ι a, (LinearMap.range ι.toLinearMap)ᗮ.subtypeL b⟫_ℂ = 0 := by
    rw [Submodule.subtypeL_apply]
    have hmem0 : ∀ w ∈ LinearMap.range ι.toLinearMap, ⟪w, (b : F)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp b.2
    exact hmem0 _ ⟨a, rfl⟩
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (ι a) ((LinearMap.range ι.toLinearMap)ᗮ.subtypeL b) horth
  rw [Submodule.subtypeL_apply, hι.norm_map_of_map_zero (map_zero ι), Submodule.norm_coe] at hpyth
  change ‖ι a + (b : F)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2
  simpa only [sq] using hpyth

end Helpers

/-! ### Isometric Lifts and Minimal Reducing Subspaces -/

section IsometricLifts

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An **isometric lift** of `T : H →L[ℂ] H` is a pair `(V, i)` consisting of an isometry
`V : K →L[ℂ] K` and an isometric embedding `i : H →L[ℂ] K` intertwining the adjoints:
`V† ∘L i = i ∘L T†`. -/
def IsIsometricLift (T : H →L[ℂ] H) (V : K →L[ℂ] K) (i : H →L[ℂ] K) : Prop :=
  Isometry V ∧ Isometry i ∧ V.adjoint ∘L i = i ∘L T.adjoint

theorem isIsometricLift_def (T : H →L[ℂ] H) (V : K →L[ℂ] K) (i : H →L[ℂ] K) :
    IsIsometricLift T V i = (Isometry V ∧ Isometry i ∧ V.adjoint ∘L i = i ∘L T.adjoint) := rfl

@[simp, grind =]
theorem isIsometricLift_iff (T : H →L[ℂ] H) (V : K →L[ℂ] K) (i : H →L[ℂ] K) :
    IsIsometricLift T V i ↔ Isometry V ∧ Isometry i ∧ V.adjoint ∘L i = i ∘L T.adjoint := Iff.rfl

/-- An isometric lift `(V, i)` of `T` is **minimal** if `K` is the closed linear span of the
images of `(V ^ n) ∘L i` for `n ∈ ℕ`. -/
def IsMinimalIsometricLift (T : H →L[ℂ] H) (V : K →L[ℂ] K) (i : H →L[ℂ] K) : Prop :=
  IsIsometricLift T V i ∧
    (⨆ n : ℕ, LinearMap.range (((V ^ n) ∘L i).toLinearMap)).topologicalClosure = ⊤

theorem isMinimalIsometricLift_def (T : H →L[ℂ] H) (V : K →L[ℂ] K) (i : H →L[ℂ] K) :
    IsMinimalIsometricLift T V i =
      (IsIsometricLift T V i ∧
        (⨆ n : ℕ, LinearMap.range (((V ^ n) ∘L i).toLinearMap)).topologicalClosure = ⊤) := rfl

@[simp, grind =]
theorem isMinimalIsometricLift_iff (T : H →L[ℂ] H) (V : K →L[ℂ] K) (i : H →L[ℂ] K) :
    IsMinimalIsometricLift T V i ↔
      IsIsometricLift T V i ∧
        (⨆ n : ℕ, LinearMap.range (((V ^ n) ∘L i).toLinearMap)).topologicalClosure = ⊤ := Iff.rfl

/-- The closed linear span of `{(V ^ n) (i x) | n ∈ ℕ, x ∈ H}` inside `K`. -/
noncomputable def minimalSubspace (V : K →L[ℂ] K) (i : H →L[ℂ] K) : Submodule ℂ K :=
  (⨆ n : ℕ, LinearMap.range (((V ^ n) ∘L i).toLinearMap)).topologicalClosure

omit [CompleteSpace H] [CompleteSpace K] in
theorem minimalSubspace_def (V : K →L[ℂ] K) (i : H →L[ℂ] K) :
    minimalSubspace V i =
      (⨆ n : ℕ, LinearMap.range (((V ^ n) ∘L i).toLinearMap)).topologicalClosure := rfl

theorem IsIsometricLift.isometry_op {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) : Isometry V := h.1

theorem IsIsometricLift.isometry_embed {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) : Isometry i := h.2.1

theorem IsIsometricLift.adjoint_comp_embed {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) : V.adjoint ∘L i = i ∘L T.adjoint := h.2.2

theorem IsIsometricLift.adjoint_embed_apply {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) (x : H) : V.adjoint (i x) = i (T.adjoint x) :=
  DFunLike.congr_fun h.2.2 x

theorem IsIsometricLift.adjoint_pow_comp_embed {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) (n : ℕ) : (V.adjoint ^ n) ∘L i = i ∘L (T.adjoint ^ n) := by
  induction n with
  | zero => ext x; simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_assoc, ih, ← comp_assoc, h.2.2, comp_assoc,
      ← ContinuousLinearMap.mul_def, ← pow_succ']

theorem IsIsometricLift.embed_adjoint_comp_embed {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) : i.adjoint ∘L i = 1 :=
  isometry_adjoint_comp_self h.2.1

theorem IsIsometricLift.compression_pow_eq {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) (n : ℕ) : i.adjoint ∘L (V ^ n) ∘L i = T ^ n := by
  have hadj : (i.adjoint ∘L (V ^ n) ∘L i).adjoint = (T ^ n).adjoint := by
    have hv : (V ^ n).adjoint = V.adjoint ^ n := by
      rw [← star_eq_adjoint, ← star_eq_adjoint, star_pow]
    have ht : (T ^ n).adjoint = T.adjoint ^ n := by
      rw [← star_eq_adjoint, ← star_eq_adjoint, star_pow]
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, hv, ht, comp_assoc,
      h.adjoint_pow_comp_embed n, ← comp_assoc, h.embed_adjoint_comp_embed]
    ext x
    simp
  simpa only [adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint hadj

theorem IsIsometricLift.compression_eq {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) : i.adjoint ∘L V ∘L i = T := by
  simpa only [pow_one] using h.compression_pow_eq 1

/-- Inner products of lifted vectors `(V ^ n) (i x)` and `(V ^ m) (i y)` depend only on `T`. -/
theorem IsIsometricLift.inner_pow_embed {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) (n m : ℕ) (x y : H) :
    ⟪(V ^ n) (i x), (V ^ m) (i y)⟫_ℂ = ⟪(T ^ (n - m)) x, (T ^ (m - n)) y⟫_ℂ := by
  rcases le_total m n with hmn | hnm
  · have hnm0 : m - n = 0 := Nat.sub_eq_zero_of_le hmn
    have hn_eq : n = m + (n - m) := by omega
    rw [hnm0, pow_zero, one_apply_eq_self]
    conv_lhs => rw [hn_eq, pow_add, ContinuousLinearMap.mul_def, comp_apply]
    rw [clm_inner_map_map (isometry_pow' h.1 m)]
    calc ⟪(V ^ (n - m)) (i x), i y⟫_ℂ
        = ⟪(i.adjoint ∘L (V ^ (n - m)) ∘L i) x, y⟫_ℂ := by
            rw [comp_apply, comp_apply, adjoint_inner_left]
      _ = ⟪(T ^ (n - m)) x, y⟫_ℂ := by rw [h.compression_pow_eq (n - m)]
  · have hmn0 : n - m = 0 := Nat.sub_eq_zero_of_le hnm
    have hm_eq : m = n + (m - n) := by omega
    rw [hmn0, pow_zero, one_apply_eq_self]
    conv_lhs => rw [hm_eq, pow_add, ContinuousLinearMap.mul_def, comp_apply]
    rw [clm_inner_map_map (isometry_pow' h.1 n)]
    calc ⟪i x, (V ^ (m - n)) (i y)⟫_ℂ
        = ⟪x, (i.adjoint ∘L (V ^ (m - n)) ∘L i) y⟫_ℂ := by
            rw [comp_apply, comp_apply, adjoint_inner_right]
      _ = ⟪x, (T ^ (m - n)) y⟫_ℂ := by rw [h.compression_pow_eq (m - n)]

omit [CompleteSpace H] [CompleteSpace K] in
/-- `minimalSubspace V i` is invariant under `V`. -/
theorem mapsTo_minimalSubspace (V : K →L[ℂ] K) (i : H →L[ℂ] K) :
    ∀ z ∈ minimalSubspace V i, V z ∈ minimalSubspace V i := by
  let S : Submodule ℂ K := ⨆ n : ℕ, LinearMap.range (((V ^ n) ∘L i).toLinearMap)
  have hS : S ≤ S.topologicalClosure.comap V.toLinearMap := by
    refine iSup_le fun n ↦ ?_
    rintro _ ⟨x, rfl⟩
    change (V ∘L (V ^ n) ∘L i) x ∈ S.topologicalClosure
    rw [← comp_assoc, ← ContinuousLinearMap.mul_def, ← pow_succ']
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem (n + 1) ⟨x, rfl⟩)
  have hclosed : IsClosed ((S.topologicalClosure.comap V.toLinearMap : Submodule ℂ K) : Set K) := by
    change IsClosed (V ⁻¹' (S.topologicalClosure : Set K))
    exact (Submodule.isClosed_topologicalClosure S).preimage V.continuous
  exact fun z hz ↦ Submodule.topologicalClosure_minimal S hS hclosed hz

/-- For an isometric lift `(V, i)`, `minimalSubspace V i` is invariant under `V†`. -/
theorem IsIsometricLift.adjoint_mapsTo_minimalSubspace {T : H →L[ℂ] H} {V : K →L[ℂ] K}
    {i : H →L[ℂ] K} (h : IsIsometricLift T V i) :
    ∀ z ∈ minimalSubspace V i, V.adjoint z ∈ minimalSubspace V i := by
  let S : Submodule ℂ K := ⨆ n : ℕ, LinearMap.range (((V ^ n) ∘L i).toLinearMap)
  have hS : S ≤ S.topologicalClosure.comap V.adjoint.toLinearMap := by
    refine iSup_le fun n ↦ ?_
    rintro _ ⟨x, rfl⟩
    change V.adjoint ((V ^ n) (i x)) ∈ S.topologicalClosure
    cases n with
    | zero =>
      rw [pow_zero, one_apply_eq_self, h.adjoint_embed_apply]
      exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem 0 ⟨T.adjoint x, by simp⟩)
    | succ k =>
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply,
        isometry_adjoint_apply_apply h.1]
      exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem k ⟨x, rfl⟩)
  have hclosed :
      IsClosed ((S.topologicalClosure.comap V.adjoint.toLinearMap : Submodule ℂ K) : Set K) := by
    change IsClosed (V.adjoint ⁻¹' (S.topologicalClosure : Set K))
    exact (Submodule.isClosed_topologicalClosure S).preimage V.adjoint.continuous
  exact fun z hz ↦ Submodule.topologicalClosure_minimal S hS hclosed hz

omit [CompleteSpace H] [CompleteSpace K] in
/-- Every embedded vector `i x` belongs to `minimalSubspace V i`. -/
theorem embed_apply_mem_minimalSubspace (V : K →L[ℂ] K) (i : H →L[ℂ] K) (x : H) :
    i x ∈ minimalSubspace V i :=
  Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem 0 ⟨x, by simp⟩)

omit [CompleteSpace H] [CompleteSpace K] in
/-- Restriction of `V` to `minimalSubspace V i`. -/
noncomputable def minimalLiftOp (V : K →L[ℂ] K) (i : H →L[ℂ] K) :
    minimalSubspace V i →L[ℂ] minimalSubspace V i :=
  V.restrict (mapsTo_minimalSubspace V i)

omit [CompleteSpace H] [CompleteSpace K] in
/-- Corestriction of `i` to `minimalSubspace V i`. -/
noncomputable def minimalLiftEmbed (V : K →L[ℂ] K) (i : H →L[ℂ] K) :
    H →L[ℂ] minimalSubspace V i :=
  i.codRestrict (minimalSubspace V i) (embed_apply_mem_minimalSubspace V i)

omit [CompleteSpace H] [CompleteSpace K] in
@[simp]
theorem coe_minimalLiftOp_apply (V : K →L[ℂ] K) (i : H →L[ℂ] K) (z : minimalSubspace V i) :
    ((minimalLiftOp V i z : minimalSubspace V i) : K) = V (z : K) := rfl

omit [CompleteSpace H] [CompleteSpace K] in
@[simp]
theorem coe_minimalLiftEmbed_apply (V : K →L[ℂ] K) (i : H →L[ℂ] K) (x : H) :
    ((minimalLiftEmbed V i x : minimalSubspace V i) : K) = i x := rfl

omit [CompleteSpace H] [CompleteSpace K] in
theorem coe_minimalLiftOp_pow_embed (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) (x : H) :
    ((((minimalLiftOp V i) ^ n) (minimalLiftEmbed V i x) : minimalSubspace V i) : K) =
      (V ^ n) (i x) := by
  induction n with
  | zero => simp [coe_minimalLiftEmbed_apply]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, coe_minimalLiftOp_apply, ih,
      pow_succ', ContinuousLinearMap.mul_def, comp_apply]

/-- Restricting an isometric lift `(V, i)` to `minimalSubspace V i` produces a minimal isometric
lift of `T`. -/
theorem isMinimalIsometricLift_minimalLift {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) :
    have : CompleteSpace (minimalSubspace V i) := by
      rw [minimalSubspace_def]
      exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    IsMinimalIsometricLift T (minimalLiftOp V i) (minimalLiftEmbed V i) := by
  have : CompleteSpace (minimalSubspace V i) := by
    rw [minimalSubspace_def]
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine AddMonoidHomClass.isometry_of_norm (minimalLiftOp V i) fun z ↦ ?_
    exact h.1.norm_map_of_map_zero (map_zero V) (z : K)
  · refine AddMonoidHomClass.isometry_of_norm (minimalLiftEmbed V i) fun x ↦ ?_
    exact h.2.1.norm_map_of_map_zero (map_zero i) x
  · ext x
    suffices ∀ z : minimalSubspace V i,
        ⟪((minimalLiftOp V i).adjoint ∘L minimalLiftEmbed V i) x, z⟫_ℂ =
        ⟪(minimalLiftEmbed V i ∘L T.adjoint) x, z⟫_ℂ by
      have hdiff := this (((minimalLiftOp V i).adjoint ∘L minimalLiftEmbed V i) x -
        (minimalLiftEmbed V i ∘L T.adjoint) x)
      rw [← sub_eq_zero, ← inner_sub_left, inner_self_eq_zero, sub_eq_zero] at hdiff
      exact congrArg Subtype.val hdiff
    intro z
    rw [comp_apply, adjoint_inner_left, comp_apply]
    change ⟪(minimalLiftEmbed V i x : K), (minimalLiftOp V i z : K)⟫_ℂ =
      ⟪(minimalLiftEmbed V i (T.adjoint x) : K), (z : K)⟫_ℂ
    rw [coe_minimalLiftEmbed_apply, coe_minimalLiftOp_apply, ← adjoint_inner_left,
      h.adjoint_embed_apply, coe_minimalLiftEmbed_apply]
  · let S₀ : Submodule ℂ (minimalSubspace V i) :=
      ⨆ n : ℕ, LinearMap.range ((((minimalLiftOp V i) ^ n) ∘L minimalLiftEmbed V i).toLinearMap)
    have hcl_sub : IsClosed ((S₀.topologicalClosure.map (minimalSubspace V i).subtype :
        Submodule ℂ K) : Set K) := by
      have himg : ((S₀.topologicalClosure.map (minimalSubspace V i).subtype :
          Submodule ℂ K) : Set K) =
          (minimalSubspace V i).subtype '' (S₀.topologicalClosure : Set (minimalSubspace V i)) :=
        Submodule.map_coe _ _
      have hiso_sub : Isometry (minimalSubspace V i).subtype :=
        AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
      rw [himg]
      exact hiso_sub.isClosedEmbedding.isClosed_iff_image_isClosed.mp
        (Submodule.isClosed_topologicalClosure _)
    have hsup_le : (⨆ n : ℕ, LinearMap.range (((V ^ n) ∘L i).toLinearMap)) ≤
        S₀.topologicalClosure.map (minimalSubspace V i).subtype := by
      refine iSup_le fun n ↦ ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨((minimalLiftOp V i) ^ n) (minimalLiftEmbed V i x),
        Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem n ⟨x, rfl⟩), ?_⟩
      exact coe_minimalLiftOp_pow_embed V i n x
    have hmin_le : minimalSubspace V i ≤
        S₀.topologicalClosure.map (minimalSubspace V i).subtype :=
      Submodule.topologicalClosure_minimal _ hsup_le hcl_sub
    rw [eq_top_iff]
    intro z _
    rcases hmin_le z.2 with ⟨w, hw, hwz⟩
    rwa [← Subtype.ext hwz]

end IsometricLifts

/-! ### Schäffer's Canonical Minimal Isometric Lift and Uniqueness -/

section SchafferLift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The canonical isometric embedding of `H` into Schäffer's dilation space
`WithLp 2 (H × lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2)`. -/
noncomputable def schafferEmbed (T : H →L[ℂ] H) :
    H →L[ℂ] WithLp 2 (H × lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) :=
  WithLp.inlL 2 ℂ H (lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2)

theorem schafferEmbed_def (T : H →L[ℂ] H) :
    schafferEmbed T = WithLp.inlL 2 ℂ H (lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) := rfl

@[simp, grind =]
theorem schafferEmbed_apply (T : H →L[ℂ] H) (h : H) :
    schafferEmbed T h = WithLp.toLp 2 (h, 0) := rfl

/-- Prepend the defect vector `D_T h` to an `ℓ²(ℕ; D_T)` sequence. -/
noncomputable def defectShiftSeq (T : H →L[ℂ] H) (h : H)
    (f : lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) : ℕ → T.contractionDefectSpace
  | 0 => ⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩
  | k + 1 => (f : ℕ → T.contractionDefectSpace) k

/-- Membership of `defectShiftSeq T h f` in `ℓ²(ℕ; D_T)`. -/
lemma memℓp_defectShiftSeq (T : H →L[ℂ] H) (h : H)
    (f : lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) :
    Memℓp (defectShiftSeq T h f) 2 := by
  rw [memℓp_gen_iff (by simp : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have htail : Summable (fun k : ℕ ↦ ‖defectShiftSeq T h f (k + 1)‖ ^ 2) := by
    simpa only [defectShiftSeq, ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp f).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  exact (summable_nat_add_iff 1).mp htail

/-- Shift operator on `ℓ²(ℕ; D_T)` prepending `D_T h`. -/
noncomputable def defectShift (T : H →L[ℂ] H) (h : H)
    (f : lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) :
    lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2 :=
  ⟨defectShiftSeq T h f, memℓp_defectShiftSeq T h f⟩

@[simp]
private lemma defectShift_apply_zero (T : H →L[ℂ] H) (h : H)
    (f : lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) :
    defectShift T h f 0 = ⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩ := rfl

@[simp]
private lemma defectShift_apply_succ (T : H →L[ℂ] H) (h : H)
    (f : lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) (k : ℕ) :
    defectShift T h f (k + 1) = (f : ℕ → T.contractionDefectSpace) k := rfl

private lemma defectShift_norm_sq (T : H →L[ℂ] H) (h : H)
    (f : lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) :
    ‖defectShift T h f‖ ^ 2 = ‖T.contractionDefect h‖ ^ 2 + ‖f‖ ^ 2 := by
  have hsum1 : Summable (fun n : ℕ ↦ ‖defectShift T h f n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (defectShift T h f)).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  have hn1 : ‖defectShift T h f‖ ^ 2 = ∑' n : ℕ, ‖defectShift T h f n‖ ^ 2 := by
    have h0 := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) (defectShift T h f)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h0
  have hn2 : ‖f‖ ^ 2 = ∑' k : ℕ, ‖(f : ℕ → T.contractionDefectSpace) k‖ ^ 2 := by
    have h0 := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) f
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h0
  rw [hn1, hn2, hsum1.tsum_eq_zero_add]
  rfl

/-- Underlying `ℂ`-linear map of the Schäffer isometric lift on `H ⊕₂ ℓ²(ℕ; D_T)`. -/
noncomputable def schafferLinearMap (T : H →L[ℂ] H) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) →ₗ[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) where
  toFun z := WithLp.toLp 2 (T z.fst, defectShift T z.fst z.snd)
  map_add' z₁ z₂ := by
    refine WithLp.ofLp_injective 2 <| Prod.ext (map_add T z₁.fst z₂.fst) ?_
    refine Subtype.ext (funext fun n ↦ ?_)
    cases n with
    | zero =>
      apply Subtype.ext
      exact map_add T.contractionDefect z₁.fst z₂.fst
    | succ k =>
      rfl
  map_smul' c z := by
    refine WithLp.ofLp_injective 2 <| Prod.ext (map_smul T c z.fst) ?_
    refine Subtype.ext (funext fun n ↦ ?_)
    cases n <;> simp [defectShift, defectShiftSeq]

/-- **Schäffer's isometric lift** of a contraction `T : H →L[ℂ] H` (`‖T‖ ≤ 1`), acting on
`WithLp 2 (H × lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2)` by
`(h, (f₀, f₁, …)) ↦ (T h, (D_T h, f₀, f₁, …))`. -/
noncomputable def schafferIsometricLift (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) :=
  (schafferLinearMap T).mkContinuous 1 fun z ↦ by
    rw [one_mul]
    have hsq : ‖schafferLinearMap T z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [schafferLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst,
        WithLp.toLp_snd]
      rw [defectShift_norm_sq, T.norm_contractionDefect_apply_sq hT z.fst]
      ring
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

@[simp, grind =]
theorem schafferIsometricLift_apply (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (z : WithLp 2 (H × lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2)) :
    schafferIsometricLift T hT z = WithLp.toLp 2 (T z.fst, defectShift T z.fst z.snd) := rfl

private lemma defectShift_zero_eq_single (T : H →L[ℂ] H) (h : H) :
    defectShift T h 0 =
      lp.single 2 0 ⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩ := by
  ext n; cases n <;> simp [defectShift, defectShiftSeq]

private lemma defectShift_zero_single (T : H →L[ℂ] H) (k : ℕ) (d : T.contractionDefectSpace) :
    defectShift T 0 (lp.single 2 k d) = lp.single 2 (k + 1) d := by
  ext n; cases n with
  | zero => simp [defectShift, defectShiftSeq]
  | succ m =>
    simp only [defectShift_apply_succ, lp.single_apply]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hmk' : m + 1 ≠ k + 1 := by omega
      simp [Pi.single_eq_of_ne hmk, Pi.single_eq_of_ne hmk']

/-- Schäffer's lift `(schafferIsometricLift T hT, schafferEmbed T)` is a minimal isometric lift
of `T`. -/
theorem isMinimalIsometricLift_schafferIsometricLift (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) :
    IsMinimalIsometricLift T (schafferIsometricLift T hT) (schafferEmbed T) := by
  let V := schafferIsometricLift T hT
  let i := schafferEmbed T
  let K := WithLp 2 (H × lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2)
  have hV_iso : Isometry V := by
    refine AddMonoidHomClass.isometry_of_norm V fun z ↦ ?_
    have hsq : ‖V z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [V, schafferIsometricLift_apply, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [defectShift_norm_sq T z.fst z.snd, T.norm_contractionDefect_apply_sq hT z.fst]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hi_iso : Isometry i := (WithLp.inlLi 2 ℂ H _).isometry
  have hadj : V.adjoint ∘L i = i ∘L T.adjoint := by
    ext h
    refine ext_inner_right ℂ fun w ↦ ?_
    rw [comp_apply, adjoint_inner_left, comp_apply, WithLp.prod_inner_apply,
      WithLp.prod_inner_apply]
    simp [V, i, adjoint_inner_left]
  refine ⟨⟨hV_iso, hi_iso, hadj⟩, ?_⟩
  let M : Submodule ℂ K := ⨆ n : ℕ, LinearMap.range (((V ^ n) ∘L i).toLinearMap)
  have hinl : ∀ h : H, WithLp.toLp 2 (h, (0 : lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2)) ∈ M :=
    fun h ↦ Submodule.mem_iSup_of_mem 0 ⟨h, by simp [i]⟩
  have hV_M : ∀ w ∈ M, V w ∈ M := by
    have hle : M ≤ M.comap V.toLinearMap := by
      refine iSup_le fun n ↦ ?_
      rintro _ ⟨x, rfl⟩
      change (V ∘L (V ^ n) ∘L i) x ∈ M
      rw [← comp_assoc, ← ContinuousLinearMap.mul_def, ← pow_succ']
      exact Submodule.mem_iSup_of_mem (n + 1) ⟨x, rfl⟩
    exact fun w hw ↦ hle hw
  have hsingle_def : ∀ (k : ℕ) (h : H),
      WithLp.toLp 2 ((0 : H),
        lp.single 2 k ⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩) ∈ M := by
    intro k
    induction k with
    | zero =>
      intro h
      have hv1 : V (i h) ∈ M := Submodule.mem_iSup_of_mem 1 ⟨h, by simp [V, i]⟩
      have hsub : V (i h) - WithLp.toLp 2 (T h, 0) ∈ M := M.sub_mem hv1 (hinl (T h))
      have heq : V (i h) - WithLp.toLp 2 (T h, 0) =
          WithLp.toLp 2 ((0 : H),
            lp.single 2 0 ⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩) := by
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
        · simp [V, i]
        · simpa [V, i] using defectShift_zero_eq_single T h
      rwa [heq] at hsub
    | succ k ih =>
      intro h
      have heq : V (WithLp.toLp 2 ((0 : H),
          lp.single 2 k ⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩)) =
          WithLp.toLp 2 ((0 : H),
            lp.single 2 (k + 1) ⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩) := by
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
        · simp [V]
        · simpa [V] using defectShift_zero_single T k
            ⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩
      have hv := hV_M _ (ih h)
      rwa [heq] at hv
  have hsingle_all : ∀ (k : ℕ) (d : T.contractionDefectSpace),
      WithLp.toLp 2 ((0 : H), lp.single 2 k d) ∈ M.topologicalClosure := by
    intro k d
    let φ : T.contractionDefectSpace →L[ℂ] K :=
      WithLp.inrL 2 ℂ H (lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2) ∘L
        lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ T.contractionDefectSpace) 2 k
    have hdense : DenseRange (fun h : H ↦
        (⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩ : T.contractionDefectSpace)) := by
      rw [denseRange_iff_closure_range]
      ext ⟨y, hy⟩
      simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
      intro ε hε
      rw [← SetLike.mem_coe, T.contractionDefectSpace_def, Submodule.topologicalClosure_coe,
        Metric.mem_closure_iff] at hy
      rcases hy ε hε with ⟨_, ⟨h, rfl⟩, hdist⟩
      exact ⟨⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩, ⟨h, rfl⟩, hdist⟩
    have hmem : ∀ h : H, φ ⟨T.contractionDefect h, T.contractionDefect_apply_mem h⟩ ∈
        M.topologicalClosure := fun h ↦
      Submodule.le_topologicalClosure _ (hsingle_def k h)
    exact hdense.induction_on d ((Submodule.isClosed_topologicalClosure M).preimage φ.continuous)
      hmem
  have hinr_all : ∀ f : lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2,
      WithLp.toLp 2 ((0 : H), f) ∈ M.topologicalClosure := by
    intro f
    have hsum := (WithLp.inrL 2 ℂ H (lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2)).hasSum
      (lp.hasSum_single (by norm_num) f)
    refine (Submodule.isClosed_topologicalClosure M).mem_of_tendsto hsum
      (Eventually.of_forall fun s ↦ ?_)
    have hmem_s : (WithLp.inrL 2 ℂ H (lp (fun _ : ℕ ↦ T.contractionDefectSpace) 2))
        (∑ k ∈ s, lp.single 2 k ((f : ℕ → T.contractionDefectSpace) k)) ∈
        M.topologicalClosure := by
      rw [map_sum]
      exact Submodule.sum_mem _ fun k _ ↦ hsingle_all k ((f : ℕ → T.contractionDefectSpace) k)
    rw [map_sum] at hmem_s
    exact hmem_s
  rw [eq_top_iff]
  intro z _
  have hz : z = WithLp.toLp 2 (z.fst, 0) + WithLp.toLp 2 (0, z.snd) :=
    WithLp.ofLp_injective 2 <| Prod.ext (add_zero z.fst).symm (zero_add z.snd).symm
  rw [hz]
  exact M.topologicalClosure.add_mem (Submodule.le_topologicalClosure _ (hinl z.fst))
    (hinr_all z.snd)

/-- **Uniqueness of minimal isometric lifts.** Any two minimal isometric lifts `(V₁, i₁)` and
`(V₂, i₂)` of `T : H →L[ℂ] H` are intertwined by a unique unitary operator `U : K₁ →L[ℂ] K₂`. -/
theorem existsUnique_unitary_between_minimalIsometricLifts
    {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {T : H →L[ℂ] H} {V₁ : K₁ →L[ℂ] K₁} {i₁ : H →L[ℂ] K₁}
    {V₂ : K₂ →L[ℂ] K₂} {i₂ : H →L[ℂ] K₂}
    (h₁ : IsMinimalIsometricLift T V₁ i₁) (h₂ : IsMinimalIsometricLift T V₂ i₂) :
    ∃! U : K₁ →L[ℂ] K₂, U.IsUnitaryOp ∧ U ∘L i₁ = i₂ ∧ U ∘L V₁ = V₂ ∘L U := by
  let e₁ : (ℕ →₀ H) →ₗ[ℂ] K₁ := Finsupp.lsum ℂ fun n : ℕ ↦ ((V₁ ^ n) ∘L i₁).toLinearMap
  let e₂ : (ℕ →₀ H) →ₗ[ℂ] K₂ := Finsupp.lsum ℂ fun n : ℕ ↦ ((V₂ ^ n) ∘L i₂).toLinearMap
  have he₁_single : ∀ (m : ℕ) (x : H), e₁ (Finsupp.single m x) = (V₁ ^ m) (i₁ x) := by
    intro m x
    simp only [e₁, Finsupp.lsum_apply, Finsupp.sum_single_index, map_zero,
      ContinuousLinearMap.coe_coe, comp_apply]
  have he₂_single : ∀ (m : ℕ) (x : H), e₂ (Finsupp.single m x) = (V₂ ^ m) (i₂ x) := by
    intro m x
    simp only [e₂, Finsupp.lsum_apply, Finsupp.sum_single_index, map_zero,
      ContinuousLinearMap.coe_coe, comp_apply]
  have hrange₁ : LinearMap.range e₁ = ⨆ n : ℕ, LinearMap.range (((V₁ ^ n) ∘L i₁).toLinearMap) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨α, rfl⟩
      rw [Finsupp.lsum_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ⟨α n, rfl⟩
    · refine iSup_le fun n ↦ ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨Finsupp.single n x, he₁_single n x⟩
  have hrange₂ : LinearMap.range e₂ = ⨆ n : ℕ, LinearMap.range (((V₂ ^ n) ∘L i₂).toLinearMap) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨α, rfl⟩
      rw [Finsupp.lsum_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ⟨α n, rfl⟩
    · refine iSup_le fun n ↦ ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨Finsupp.single n x, he₂_single n x⟩
  have hdense₁ : DenseRange e₁ := by
    have hset₁ : Set.range e₁ = (LinearMap.range e₁ : Set K₁) := rfl
    rw [denseRange_iff_closure_range, hset₁, ← Submodule.topologicalClosure_coe,
      hrange₁, h₁.2, Submodule.top_coe]
  have hdense₂ : DenseRange e₂ := by
    have hset₂ : Set.range e₂ = (LinearMap.range e₂ : Set K₂) := rfl
    rw [denseRange_iff_closure_range, hset₂, ← Submodule.topologicalClosure_coe,
      hrange₂, h₂.2, Submodule.top_coe]
  have hnorm_eq : ∀ α : ℕ →₀ H, ‖e₂ α‖ = ‖e₁ α‖ := fun α ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ K₂, @InnerProductSpace.norm_sq_eq_re_inner ℂ K₁]
    congr 1
    simp only [e₁, e₂, Finsupp.lsum_apply, Finsupp.sum, sum_inner, inner_sum,
      ContinuousLinearMap.coe_coe, comp_apply]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [h₂.1.inner_pow_embed, h₁.1.inner_pow_embed]
  let U : K₁ →L[ℂ] K₂ := e₂.extendOfNorm e₁
  let W : K₂ →L[ℂ] K₁ := e₁.extendOfNorm e₂
  have hUe : ∀ α : ℕ →₀ H, U (e₁ α) = e₂ α :=
    e₂.extendOfNorm_eq hdense₁ ⟨1, fun α ↦ by rw [one_mul, hnorm_eq α]⟩
  have hWe : ∀ α : ℕ →₀ H, W (e₂ α) = e₁ α :=
    e₁.extendOfNorm_eq hdense₂ ⟨1, fun α ↦ by rw [one_mul, hnorm_eq α]⟩
  have hU_iso : Isometry U := by
    refine AddMonoidHomClass.isometry_of_norm U fun z ↦ ?_
    refine hdense₁.induction_on z (isClosed_eq U.continuous.norm continuous_norm) fun α ↦ ?_
    rw [hUe α, hnorm_eq α]
  have hWU : W ∘L U = 1 := by
    ext z
    refine hdense₁.induction_on z (isClosed_eq (W ∘L U).continuous continuous_id) fun α ↦ ?_
    simp [hUe α, hWe α]
  have hUW : U ∘L W = 1 := by
    ext z
    refine hdense₂.induction_on z (isClosed_eq (U ∘L W).continuous continuous_id) fun α ↦ ?_
    simp [hWe α, hUe α]
  have hU_unit : U.IsUnitaryOp := by
    rw [ContinuousLinearMap.isUnitaryOp_iff]
    refine ⟨isometry_adjoint_comp_self hU_iso, ?_⟩
    have hadj_eq : U.adjoint = W := by
      ext y
      calc U.adjoint y = U.adjoint ((U ∘L W) y) := by rw [hUW, one_apply_eq_self]
        _ = ((U.adjoint ∘L U) ∘L W) y := rfl
        _ = W y := by rw [isometry_adjoint_comp_self hU_iso, comp_apply, one_apply_eq_self]
    rwa [hadj_eq]
  have hUi : U ∘L i₁ = i₂ := by
    ext x
    have h0 := hUe (Finsupp.single 0 x)
    rw [he₁_single, he₂_single, pow_zero, one_apply_eq_self] at h0
    rw [comp_apply, h0, pow_zero, one_apply_eq_self]
  have hUV : U ∘L V₁ = V₂ ∘L U := by
    ext z
    refine hdense₁.induction_on z (isClosed_eq (U ∘L V₁).continuous (V₂ ∘L U).continuous)
      fun α ↦ ?_
    simp only [comp_apply, e₁, Finsupp.lsum_apply, Finsupp.sum, map_sum,
      ContinuousLinearMap.coe_coe]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hL : U (V₁ ((V₁ ^ n) (i₁ (α n)))) = (V₂ ^ (n + 1)) (i₂ (α n)) := by
      have h1 : V₁ ((V₁ ^ n) (i₁ (α n))) = e₁ (Finsupp.single (n + 1) (α n)) := by
        rw [he₁_single, pow_succ', ContinuousLinearMap.mul_def, comp_apply]
      rw [h1, hUe, he₂_single]
    have hR : V₂ (U ((V₁ ^ n) (i₁ (α n)))) = (V₂ ^ (n + 1)) (i₂ (α n)) := by
      have h1 : (V₁ ^ n) (i₁ (α n)) = e₁ (Finsupp.single n (α n)) := (he₁_single n (α n)).symm
      rw [h1, hUe, he₂_single, pow_succ', ContinuousLinearMap.mul_def, comp_apply]
    exact hL.trans hR.symm
  refine ⟨U, ⟨hU_unit, hUi, hUV⟩, fun U' ⟨_, hU'i, hU'V⟩ ↦ ?_⟩
  ext z
  refine hdense₁.induction_on z (isClosed_eq U'.continuous U.continuous) fun α ↦ ?_
  rw [hUe α]
  simp only [e₁, e₂, Finsupp.lsum_apply, Finsupp.sum, map_sum, ContinuousLinearMap.coe_coe,
    comp_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpow : ∀ (m : ℕ) (x : H), U' ((V₁ ^ m) (i₁ x)) = (V₂ ^ m) (i₂ x) := by
    intro m x
    induction m with
    | zero =>
      have h0 := DFunLike.congr_fun hU'i x
      simpa only [pow_zero, one_apply_eq_self, comp_apply] using h0
    | succ k ih =>
      have hstep := DFunLike.congr_fun hU'V ((V₁ ^ k) (i₁ x))
      simp only [comp_apply] at hstep
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, hstep, ih,
        pow_succ', ContinuousLinearMap.mul_def, comp_apply]
  exact hpow n (α n)

end SchafferLift

/-! ### Parrott's $2 \times 2$ Contraction Completion Theorem -/

section ParrottCompletion

/-- **Parrott's $2 \times 2$ contraction completion theorem.** Given bounded linear operators
`A : E₁ →L[ℂ] F₁`, `B : E₁ →L[ℂ] F₂`, and `C : E₂ →L[ℂ] F₂` on complete complex Hilbert spaces
such that the first column `[[A], [B]]` and second row `[B, C]` are both contractions, there
exists `D : E₂ →L[ℂ] F₁` such that `‖blockOp A D B C‖ ≤ 1`. -/
theorem parrott_twoByTwo_contraction_completion
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (A : E₁ →L[ℂ] F₁) (B : E₁ →L[ℂ] F₂) (C : E₂ →L[ℂ] F₂)
    (hcol : ‖WithLp.inlL 2 ℂ F₁ F₂ ∘L A + WithLp.inrL 2 ℂ F₁ F₂ ∘L B‖ ≤ 1)
    (hrow : ‖B ∘L WithLp.fstL 2 ℂ E₁ E₂ + C ∘L WithLp.sndL 2 ℂ E₁ E₂‖ ≤ 1) :
    ∃ D : E₂ →L[ℂ] F₁, ‖ContinuousLinearMap.blockOp A D B C‖ ≤ 1 := by
  let R : WithLp 2 (E₁ × E₂) →L[ℂ] F₂ :=
    B ∘L WithLp.fstL 2 ℂ E₁ E₂ + C ∘L WithLp.sndL 2 ℂ E₁ E₂
  let K₁ : E₁ →L[ℂ] WithLp 2 (F₁ × F₂) :=
    WithLp.inlL 2 ℂ F₁ F₂ ∘L A + WithLp.inrL 2 ℂ F₁ F₂ ∘L B
  let DR : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂) := (1 - R.adjoint ∘L R).posSqrt
  have hR_inl : ∀ x₁ : E₁, R (WithLp.inlL 2 ℂ E₁ E₂ x₁) = B x₁ := fun x₁ ↦ by
    simp [R]
  have hmaj : ∀ x₁ : E₁, ‖A x₁‖ ≤ 1 * ‖(DR ∘L WithLp.inlL 2 ℂ E₁ E₂) x₁‖ := by
    intro x₁
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hcol_x : ‖K₁ x₁‖ ^ 2 ≤ ‖x₁‖ ^ 2 := by
      have h1 : ‖K₁ x₁‖ ≤ 1 * ‖x₁‖ :=
        (K₁.le_opNorm x₁).trans (mul_le_mul_of_nonneg_right hcol (norm_nonneg x₁))
      rw [one_mul] at h1
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
    have hK₁_sq : ‖K₁ x₁‖ ^ 2 = ‖A x₁‖ ^ 2 + ‖B x₁‖ ^ 2 := by
      have hK₁_eq : K₁ x₁ = WithLp.toLp 2 (A x₁, B x₁) :=
        WithLp.ofLp_injective 2 <| Prod.ext (by simp [K₁]) (by simp [K₁])
      rw [hK₁_eq, WithLp.prod_norm_sq_eq_of_L2]
      simp
    have hinl_sq : ‖WithLp.inlL 2 ℂ E₁ E₂ x₁‖ ^ 2 = ‖x₁‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp
    rw [comp_apply, norm_posSqrt_one_sub_adjoint_comp_self_sq hrow (WithLp.inlL 2 ℂ E₁ E₂ x₁),
      hR_inl x₁, hinl_sq]
    linarith
  obtain ⟨Γ, hΓ_comp, hΓ_norm⟩ :=
    (ContinuousLinearMap.forall_norm_le_iff_exists_comp_eq A (DR ∘L WithLp.inlL 2 ℂ E₁ E₂)
      zero_le_one).mp hmaj
  refine ⟨Γ ∘L DR ∘L WithLp.inrL 2 ℂ E₁ E₂, ?_⟩
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hx_split : x = WithLp.inlL 2 ℂ E₁ E₂ x.fst + WithLp.inrL 2 ℂ E₁ E₂ x.snd :=
    WithLp.ofLp_injective 2 <| Prod.ext (add_zero x.fst).symm (zero_add x.snd).symm
  have hfst : (ContinuousLinearMap.blockOp A (Γ ∘L DR ∘L WithLp.inrL 2 ℂ E₁ E₂) B C x).fst =
      Γ (DR x) := by
    rw [fst_blockOp_apply]
    have hA_eq : A x.fst = Γ (DR (WithLp.inlL 2 ℂ E₁ E₂ x.fst)) :=
      (DFunLike.congr_fun hΓ_comp x.fst).symm
    rw [hA_eq, comp_apply, comp_apply, ← map_add, ← map_add, ← hx_split]
  have hsnd : (ContinuousLinearMap.blockOp A (Γ ∘L DR ∘L WithLp.inrL 2 ℂ E₁ E₂) B C x).snd =
      R x := rfl
  rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd]
  have hΓ_sq : ‖Γ (DR x)‖ ^ 2 ≤ ‖DR x‖ ^ 2 := by
    have h1 : ‖Γ (DR x)‖ ≤ 1 * ‖DR x‖ :=
      (Γ.le_opNorm (DR x)).trans (mul_le_mul_of_nonneg_right hΓ_norm (norm_nonneg _))
    rw [one_mul] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
  have hDR_sq := norm_posSqrt_one_sub_adjoint_comp_self_sq hrow x
  linarith

end ParrottCompletion

/-! ### Concrete Parrott Completion Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

/-- Concrete Parrott $2 \times 2$ contraction completion witness on `EuclideanSpace ℂ (Fin 2)`
with nonzero `A`, `B`, and `C`. -/
theorem parrott_completion_euclideanSpace_fin_two_witness :
    ∃ D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ‖ContinuousLinearMap.blockOp
        ((1 / 2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
        D
        ((1 / 2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
        ((1 / 2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))‖ ≤ 1 := by
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (1 / 2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  refine parrott_twoByTwo_contraction_completion A A A ?_ ?_
  · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : (WithLp.inlL 2 ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) ∘L A +
        WithLp.inrL 2 ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) ∘L A) x =
        WithLp.toLp 2 (A x, A x) :=
      WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
    rw [h1, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    have hAx : ‖A x‖ = (1 / 2 : ℝ) * ‖x‖ := by simp [A, norm_smul]
    rw [hAx]
    nlinarith [norm_nonneg x]
  · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h2 : (A ∘L WithLp.fstL 2 ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) +
        A ∘L WithLp.sndL 2 ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))) x =
        (1 / 2 : ℂ) • (x.fst + x.snd) := by simp [A, smul_add]
    rw [h2, norm_smul, Complex.norm_div, norm_one, Complex.norm_ofNat,
      WithLp.prod_norm_sq_eq_of_L2]
    have htri : ‖x.fst + x.snd‖ ≤ ‖x.fst‖ + ‖x.snd‖ := norm_add_le _ _
    have hsq : ‖x.fst + x.snd‖ ^ 2 ≤ (‖x.fst‖ + ‖x.snd‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖)]

end Witness

end OperatorDilation
