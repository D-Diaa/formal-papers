/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Finite-Rank Self-Adjoint Operators and Trace Pairing

This file develops the finite-rank self-adjoint operator space `FinRankSA K` equipped with the
trace norm `trNorm`, the canonical trace pairing `trOp B F = Tr(B F)`, Riesz representation for
trace-norm continuous real linear functionals, and the Powers–Størmer inequality
`Tr((Y - X)²) ≤ ‖Y² - X²‖₁` for positive finite-rank operators.
-/

open scoped ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

namespace TraceClassDetail

@[expose] public section

section NoComplete

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma finiteDimensional_range_zero :
    FiniteDimensional ℂ (LinearMap.range (0 : K →L[ℂ] K).toLinearMap) := by
  have h : LinearMap.range (0 : K →L[ℂ] K).toLinearMap = ⊥ := by
    ext x; simp
  rw [h]
  infer_instance

lemma finiteDimensional_range_add {S T : K →L[ℂ] K}
    (hS : FiniteDimensional ℂ (LinearMap.range S.toLinearMap))
    (hT : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    FiniteDimensional ℂ (LinearMap.range (S + T).toLinearMap) := by
  have hle : LinearMap.range (S + T).toLinearMap ≤
      LinearMap.range S.toLinearMap ⊔ LinearMap.range T.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

lemma finiteDimensional_range_neg {S : K →L[ℂ] K}
    (hS : FiniteDimensional ℂ (LinearMap.range S.toLinearMap)) :
    FiniteDimensional ℂ (LinearMap.range (-S).toLinearMap) := by
  have hle : LinearMap.range (-S).toLinearMap ≤ LinearMap.range S.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, by simp⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

lemma finiteDimensional_range_smul (c : ℂ) {S : K →L[ℂ] K}
    (hS : FiniteDimensional ℂ (LinearMap.range S.toLinearMap)) :
    FiniteDimensional ℂ (LinearMap.range (c • S).toLinearMap) := by
  have hle : LinearMap.range (c • S).toLinearMap ≤ LinearMap.range S.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨c • x, by simp⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

lemma finiteDimensional_range_comp_right (A : K →L[ℂ] K) {S : K →L[ℂ] K}
    (hS : FiniteDimensional ℂ (LinearMap.range S.toLinearMap)) :
    FiniteDimensional ℂ (LinearMap.range (A * S).toLinearMap) := by
  have h : LinearMap.range (A * S).toLinearMap =
      Submodule.map A.toLinearMap (LinearMap.range S.toLinearMap) := by
    ext x; simp
  rw [h]
  infer_instance

lemma finiteDimensional_range_comp_left {S : K →L[ℂ] K} (A : K →L[ℂ] K)
    (hS : FiniteDimensional ℂ (LinearMap.range S.toLinearMap)) :
    FiniteDimensional ℂ (LinearMap.range (S * A).toLinearMap) := by
  have hle : LinearMap.range (S * A).toLinearMap ≤ LinearMap.range S.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨A x, rfl⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

lemma finiteDimensional_range_rankOne (x y : K) :
    FiniteDimensional ℂ (LinearMap.range (InnerProductSpace.rankOne ℂ x y).toLinearMap) := by
  have hle : LinearMap.range (InnerProductSpace.rankOne ℂ x y).toLinearMap ≤ (ℂ ∙ x) := by
    rintro _ ⟨z, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Compression of an operator `T` to a subspace `V` having an orthogonal projection. -/
noncomputable def restrictOp (V : Submodule ℂ K) [V.HasOrthogonalProjection]
    (T : K →L[ℂ] K) : V →ₗ[ℂ] V :=
  V.orthogonalProjectionOnto.toLinearMap.comp (T.toLinearMap.comp V.subtype)

/-- Finite-dimensional trace of `T` compressed to `V`. -/
noncomputable def trOn (V : Submodule ℂ K) [FiniteDimensional ℂ V] (T : K →L[ℂ] K) : ℂ :=
  LinearMap.trace ℂ V (restrictOp V T)

lemma restrictOp_add (V : Submodule ℂ K) [V.HasOrthogonalProjection] (S T : K →L[ℂ] K) :
    restrictOp V (S + T) = restrictOp V S + restrictOp V T := by
  ext x; simp [restrictOp]

lemma restrictOp_smul (V : Submodule ℂ K) [V.HasOrthogonalProjection] (c : ℂ)
    (T : K →L[ℂ] K) :
    restrictOp V (c • T) = c • restrictOp V T := by
  ext x; simp [restrictOp]

lemma trOn_add (V : Submodule ℂ K) [FiniteDimensional ℂ V] (S T : K →L[ℂ] K) :
    trOn V (S + T) = trOn V S + trOn V T := by
  simp [trOn, restrictOp_add]

lemma trOn_smul (V : Submodule ℂ K) [FiniteDimensional ℂ V] (c : ℂ) (T : K →L[ℂ] K) :
    trOn V (c • T) = c * trOn V T := by
  simp [trOn, restrictOp_smul]

lemma trOn_eq_sum_inner {ι : Type*} [Fintype ι] (V : Submodule ℂ K)
    [FiniteDimensional ℂ V] (b : OrthonormalBasis ι ℂ V) (T : K →L[ℂ] K) :
    trOn V T = ∑ i : ι, ⟪(b i : K), T (b i : K)⟫_ℂ := by
  rw [trOn, LinearMap.trace_eq_sum_inner _ b]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  exact V.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (T (b i : K))

lemma trOn_rankOne_comp {W : Submodule ℂ K} [FiniteDimensional ℂ W]
    (B : K →L[ℂ] K) {x y : K} (hBx : B x ∈ W) (hy : y ∈ W) :
    trOn W (B * InnerProductSpace.rankOne ℂ x y) = ⟪y, B x⟫_ℂ := by
  rw [trOn]
  let f : W →ₗ[ℂ] ℂ := (innerSL ℂ (⟨y, hy⟩ : W)).toLinearMap
  have hrestrict : restrictOp W (B * InnerProductSpace.rankOne ℂ x y) =
      f.smulRight ⟨B x, hBx⟩ := by
    ext ⟨w, hw⟩
    change (W.orthogonalProjectionOnto (B (⟪y, w⟫_ℂ • x)) : K) = ⟪y, w⟫_ℂ • B x
    rw [map_smul]
    exact Submodule.starProjection_eq_self_iff.mpr (W.smul_mem _ hBx)
  rw [hrestrict, LinearMap.trace_smulRight]
  rfl

lemma norm_sum_sq_eq_sum_norm_sq {ι : Type*} (s : Finset ι) (f : ι → K)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ⟪∑ i ∈ s, f i, ∑ j ∈ s, f j⟫_ℂ = ∑ i ∈ s, ⟪f i, f i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j hj hji; exact horth i hi j hj hji.symm
    · intro hni; exact absurd hi hni
  have h2 := congrArg Complex.re h1
  rw [Complex.re_sum] at h2
  have h3 : ∀ x : K, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x ↦ by
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  simp_rw [h3] at h2
  exact h2

lemma proj_orth_norm_sq {n : ℕ} (e : Fin n → K)
    (he : ∀ r s : Fin n, ⟪e r, e s⟫_ℂ = if r = s then 1 else 0)
    (S : Finset (Fin n)) (v : K) :
    ‖v - ∑ r ∈ S, ⟪e r, v⟫_ℂ • e r‖ ^ 2 =
      ‖v‖ ^ 2 - ∑ r ∈ S, ‖⟪e r, v⟫_ℂ‖ ^ 2 := by
  have her : ∀ r : Fin n, ‖e r‖ = 1 := fun r ↦ by
    have hsq : ‖e r‖ ^ 2 = 1 := by
      have := congrArg Complex.re (he r r)
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at this
      simpa using this
    nlinarith [norm_nonneg (e r)]
  have hsum_sq :
      ‖∑ r ∈ S, ⟪e r, v⟫_ℂ • e r‖ ^ 2 = ∑ r ∈ S, ‖⟪e r, v⟫_ℂ‖ ^ 2 := by
    rw [norm_sum_sq_eq_sum_norm_sq]
    · exact Finset.sum_congr rfl fun r _ ↦ by
        rw [norm_smul, her r, mul_one]
    · intro r _ s _ hrs
      rw [inner_smul_left, inner_smul_right, he r s]
      simp [hrs]
  have hcross : ⟪v, ∑ r ∈ S, ⟪e r, v⟫_ℂ • e r⟫_ℂ =
      ((∑ r ∈ S, ‖⟪e r, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm (e r) v, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.norm_conj]
  rw [norm_sub_sq (𝕜 := ℂ), hsum_sq, hcross, RCLike.re_eq_complex_re, Complex.ofReal_re]
  ring

/-- Norm of a sum of orthonormal rank-one operators with `±1` signs is at most `1`. -/
lemma norm_sum_sign_rankOne_le_one {n : ℕ} (e : Fin n → K)
    (he : ∀ r s : Fin n, ⟪e r, e s⟫_ℂ = if r = s then 1 else 0)
    (sgn : Fin n → ℂ) (hsgn : ∀ r, ‖sgn r‖ ≤ 1) :
    ‖∑ r : Fin n, sgn r • InnerProductSpace.rankOne ℂ (e r) (e r)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have her : ∀ r : Fin n, ‖e r‖ = 1 := fun r ↦ by
    have hsq : ‖e r‖ ^ 2 = 1 := by
      have := congrArg Complex.re (he r r)
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at this
      simpa using this
    nlinarith [norm_nonneg (e r)]
  have hsum_norm :
      ‖(∑ r : Fin n, sgn r • InnerProductSpace.rankOne ℂ (e r) (e r)) x‖ ^ 2 =
      ∑ r : Fin n, ‖sgn r • ⟪e r, x⟫_ℂ • e r‖ ^ 2 := by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
    refine norm_sum_sq_eq_sum_norm_sq Finset.univ _ fun r _ s _ hrs ↦ ?_
    rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, he r s]
    simp [hrs]
  have hbessel : ∑ r : Fin n, ‖⟪e r, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hproj := proj_orth_norm_sq e he Finset.univ x
    linarith [sq_nonneg ‖x - ∑ r ∈ Finset.univ, ⟪e r, x⟫_ℂ • e r‖]
  have hle_sq :
      ‖(∑ r : Fin n, sgn r • InnerProductSpace.rankOne ℂ (e r) (e r)) x‖ ^ 2 ≤
        ‖x‖ ^ 2 := by
    rw [hsum_norm]
    refine (Finset.sum_le_sum fun r _ ↦ ?_).trans hbessel
    rw [norm_smul, norm_smul, her r, mul_one, mul_pow]
    have hs1 : ‖sgn r‖ ^ 2 ≤ 1 := by nlinarith [hsgn r, norm_nonneg (sgn r)]
    nlinarith [sq_nonneg ‖⟪e r, x⟫_ℂ‖]
  nlinarith [norm_nonneg
    ((∑ r : Fin n, sgn r • InnerProductSpace.rankOne ℂ (e r) (e r)) x), norm_nonneg x]

end NoComplete

/-- Self-adjoint bounded operators on `K` with finite-dimensional range. -/
structure FinRankSA (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] where
  /-- The underlying bounded linear operator on `K`. -/
  op : K →L[ℂ] K
  /-- Proof that `op` is self-adjoint. -/
  sa : IsSelfAdjoint op
  /-- Proof that the range of `op` is finite-dimensional over `ℂ`. -/
  finDim : FiniteDimensional ℂ (LinearMap.range op.toLinearMap)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

instance finDimRange (F : FinRankSA K) :
    FiniteDimensional ℂ (LinearMap.range F.op.toLinearMap) := F.finDim

@[ext]
theorem FinRankSA.ext {F G : FinRankSA K} (h : F.op = G.op) : F = G := by
  cases F; cases G; simp only [FinRankSA.mk.injEq]; exact h

instance : Zero (FinRankSA K) where
  zero := ⟨0, by rw [IsSelfAdjoint, star_zero], finiteDimensional_range_zero⟩

instance : Add (FinRankSA K) where
  add F G := ⟨F.op + G.op, F.sa.add G.sa, finiteDimensional_range_add F.finDim G.finDim⟩

instance : Neg (FinRankSA K) where
  neg F := ⟨-F.op, F.sa.neg, finiteDimensional_range_neg F.finDim⟩

instance : Sub (FinRankSA K) where
  sub F G := ⟨F.op - G.op, F.sa.sub G.sa, by
    rw [sub_eq_add_neg]
    exact finiteDimensional_range_add F.finDim (finiteDimensional_range_neg G.finDim)⟩

instance : SMul ℝ (FinRankSA K) where
  smul c F := ⟨(c : ℂ) • F.op, by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, F.sa.star_eq],
    finiteDimensional_range_smul (c : ℂ) F.finDim⟩

@[simp] lemma zero_op : (0 : FinRankSA K).op = 0 := rfl

@[simp] lemma add_op (F G : FinRankSA K) : (F + G).op = F.op + G.op := rfl

@[simp] lemma neg_op (F : FinRankSA K) : (-F).op = -F.op := rfl

@[simp] lemma sub_op (F G : FinRankSA K) : (F - G).op = F.op - G.op := rfl

@[simp] lemma smul_op (c : ℝ) (F : FinRankSA K) : (c • F).op = (c : ℂ) • F.op := rfl

instance : AddCommGroup (FinRankSA K) where
  add_assoc F G H := FinRankSA.ext (add_assoc F.op G.op H.op)
  zero_add F := FinRankSA.ext (zero_add F.op)
  add_zero F := FinRankSA.ext (add_zero F.op)
  add_comm F G := FinRankSA.ext (add_comm F.op G.op)
  neg_add_cancel F := FinRankSA.ext (neg_add_cancel F.op)
  sub_eq_add_neg F G := FinRankSA.ext (sub_eq_add_neg F.op G.op)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (FinRankSA K) where
  one_smul F := FinRankSA.ext (by simp)
  mul_smul a b F := FinRankSA.ext (by simp [mul_smul])
  smul_zero a := FinRankSA.ext (by simp)
  smul_add a F G := FinRankSA.ext (by simp)
  add_smul a b F := FinRankSA.ext (by simp [add_smul])
  zero_smul F := FinRankSA.ext (by simp)

@[simp]
lemma finset_sum_op {ι : Type*} (s : Finset ι) (f : ι → FinRankSA K) :
    (∑ i ∈ s, f i).op = ∑ i ∈ s, (f i).op := by
  have : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Conjugation of `F : FinRankSA K` by a unitary operator `U`. -/
noncomputable def conjU (U : K →L[ℂ] K) (F : FinRankSA K) : FinRankSA K where
  op := U * F.op * star U
  sa := by
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, F.sa.star_eq, mul_assoc]
  finDim := by
    rw [mul_assoc]
    exact finiteDimensional_range_comp_right U (finiteDimensional_range_comp_left (star U) F.finDim)

@[simp]
lemma conjU_op (U : K →L[ℂ] K) (F : FinRankSA K) : (conjU U F).op = U * F.op * star U := rfl

lemma conjU_add (U : K →L[ℂ] K) (F G : FinRankSA K) :
    conjU U (F + G) = conjU U F + conjU U G :=
  FinRankSA.ext (by simp [mul_add, add_mul])

lemma conjU_smul (U : K →L[ℂ] K) (c : ℝ) (F : FinRankSA K) :
    conjU U (c • F) = c • conjU U F :=
  FinRankSA.ext (by simp)

lemma sa_apply_eq_zero_of_mem_orthogonal {F : FinRankSA K} {x : K}
    (hx : x ∈ (LinearMap.range F.op.toLinearMap)ᗮ) : F.op x = 0 := by
  have hinner : ⟪F.op x, F.op x⟫_ℂ = 0 := by
    have hadj : ⟪F.op x, F.op x⟫_ℂ = ⟪F.op (F.op x), x⟫_ℂ := by
      have h1 : ⟪F.op x, F.op x⟫_ℂ = ⟪(star F.op) (F.op x), x⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      simpa [F.sa.star_eq] using h1
    rw [hadj]
    exact (Submodule.mem_orthogonal _ _).mp hx (F.op (F.op x)) ⟨F.op x, rfl⟩
  exact inner_self_eq_zero.mp hinner

lemma sa_apply_starProjection (F : FinRankSA K) {V : Submodule ℂ K} [V.HasOrthogonalProjection]
    (hle : LinearMap.range F.op.toLinearMap ≤ V) (y : K) :
    F.op (V.starProjection y) = F.op y := by
  have horth : y - V.starProjection y ∈ (LinearMap.range F.op.toLinearMap)ᗮ :=
    Submodule.orthogonal_le hle (V.sub_starProjection_mem_orthogonal y)
  have hzero : F.op (y - V.starProjection y) = 0 := sa_apply_eq_zero_of_mem_orthogonal horth
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

lemma trOn_mul_eq_of_le (B : K →L[ℂ] K) (F : FinRankSA K)
    {V W : Submodule ℂ K} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hFV : LinearMap.range F.op.toLinearMap ≤ V) (hVW : V ≤ W) :
    trOn W (B * F.op) = trOn V (B * F.op) := by
  let α : V →ₗ[ℂ] W :=
    W.orthogonalProjectionOnto.toLinearMap.comp ((B * F.op).toLinearMap.comp V.subtype)
  let β : W →ₗ[ℂ] V :=
    V.orthogonalProjectionOnto.toLinearMap.comp W.subtype
  have hβα : β.comp α = restrictOp V (B * F.op) := by
    ext v
    change (V.orthogonalProjectionOnto (W.starProjection (B (F.op (v : K)))) : K) =
      (V.orthogonalProjectionOnto (B (F.op (v : K))) : K)
    rw [Submodule.orthogonalProjectionOnto_starProjection_of_le hVW]
  have hαβ : α.comp β = restrictOp W (B * F.op) := by
    ext w
    change (W.orthogonalProjectionOnto (B (F.op (V.starProjection (w : K)))) : K) =
      (W.orthogonalProjectionOnto (B (F.op (w : K))) : K)
    rw [sa_apply_starProjection F hFV]
  rw [trOn, trOn, ← hαβ, ← hβα, LinearMap.trace_comp_comm']

/-- Canonical trace pairing `Tr(B F)` for `B ∈ B(K)` and `F ∈ FinRankSA K`. -/
noncomputable def trOp (B : K →L[ℂ] K) (F : FinRankSA K) : ℂ :=
  trOn (LinearMap.range F.op.toLinearMap) (B * F.op)

lemma trOp_eq_trOn (B : K →L[ℂ] K) (F : FinRankSA K)
    {V : Submodule ℂ K} [FiniteDimensional ℂ V]
    (hFV : LinearMap.range F.op.toLinearMap ≤ V) :
    trOp B F = trOn V (B * F.op) :=
  (trOn_mul_eq_of_le B F le_rfl hFV).symm

lemma trOp_add_left (B₁ B₂ : K →L[ℂ] K) (F : FinRankSA K) :
    trOp (B₁ + B₂) F = trOp B₁ F + trOp B₂ F := by
  simp [trOp, add_mul, trOn_add]

lemma trOp_smul_left (c : ℂ) (B : K →L[ℂ] K) (F : FinRankSA K) :
    trOp (c • B) F = c * trOp B F := by
  simp [trOp, trOn_smul]

lemma trOp_sub_left (B₁ B₂ : K →L[ℂ] K) (F : FinRankSA K) :
    trOp (B₁ - B₂) F = trOp B₁ F - trOp B₂ F := by
  rw [sub_eq_add_neg, trOp_add_left]
  have hneg : trOp (-B₂) F = -trOp B₂ F := by
    have : -B₂ = (-1 : ℂ) • B₂ := by simp
    rw [this, trOp_smul_left]; simp
  rw [hneg, sub_eq_add_neg]

lemma trOp_zero_left (F : FinRankSA K) : trOp 0 F = 0 := by
  have : (0 : K →L[ℂ] K) = (0 : ℂ) • (1 : K →L[ℂ] K) := by simp
  rw [this, trOp_smul_left, zero_mul]

lemma trOp_sum_left {ι : Type*} (s : Finset ι) (B : ι → K →L[ℂ] K) (F : FinRankSA K) :
    trOp (∑ i ∈ s, B i) F = ∑ i ∈ s, trOp (B i) F := by
  have : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp [trOp_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, trOp_add_left, ih]

lemma trOp_add_right (B : K →L[ℂ] K) (F G : FinRankSA K) :
    trOp B (F + G) = trOp B F + trOp B G := by
  let W := LinearMap.range F.op.toLinearMap ⊔ LinearMap.range G.op.toLinearMap
  have hFG : LinearMap.range (F + G).op.toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  rw [trOp_eq_trOn B (F + G) (V := W) hFG, trOp_eq_trOn B F (V := W) le_sup_left,
    trOp_eq_trOn B G (V := W) le_sup_right, add_op, mul_add, trOn_add]

lemma trOp_smul_right (B : K →L[ℂ] K) (c : ℝ) (F : FinRankSA K) :
    trOp B (c • F) = (c : ℂ) * trOp B F := by
  have hle : LinearMap.range (c • F).op.toLinearMap ≤ LinearMap.range F.op.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(c : ℂ) • x, by simp⟩
  rw [trOp_eq_trOn B (c • F) hle, trOp, smul_op, mul_smul_comm, trOn_smul]

lemma trOp_zero_right (B : K →L[ℂ] K) : trOp B 0 = 0 := by
  have : (0 : FinRankSA K) = (0 : ℝ) • (0 : FinRankSA K) := by simp
  rw [this, trOp_smul_right]; simp

lemma trOp_sub_right (B : K →L[ℂ] K) (F G : FinRankSA K) :
    trOp B (F - G) = trOp B F - trOp B G := by
  have hneg : trOp B (-G) = -trOp B G := by
    have : -G = (-1 : ℝ) • G := by simp
    rw [this, trOp_smul_right]; simp
  rw [sub_eq_add_neg, trOp_add_right, hneg, sub_eq_add_neg]

lemma trOp_sum_right {ι : Type*} (B : K →L[ℂ] K) (s : Finset ι) (f : ι → FinRankSA K) :
    trOp B (∑ i ∈ s, f i) = ∑ i ∈ s, trOp B (f i) := by
  have : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp [trOp_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, trOp_add_right, ih]

lemma trOp_conjU (B U : K →L[ℂ] K) (hU : star U * U = 1 ∧ U * star U = 1) (F : FinRankSA K) :
    trOp B (conjU U F) = trOp (star U * B * U) F := by
  let V := LinearMap.range F.op.toLinearMap
  let W := LinearMap.range (conjU U F).op.toLinearMap
  let α : V →ₗ[ℂ] W :=
    W.orthogonalProjectionOnto.toLinearMap.comp ((B * U * F.op).toLinearMap.comp V.subtype)
  let β : W →ₗ[ℂ] V :=
    V.orthogonalProjectionOnto.toLinearMap.comp ((star U).toLinearMap.comp W.subtype)
  have hαβ : α.comp β = restrictOp W (B * (conjU U F).op) := by
    ext w
    have h1 : F.op (V.starProjection (star U (w : K))) = F.op (star U (w : K)) :=
      sa_apply_starProjection F le_rfl (star U (w : K))
    change (W.orthogonalProjectionOnto (B (U (F.op (V.starProjection (star U (w : K)))))) : K) =
      (W.orthogonalProjectionOnto (B (U (F.op (star U (w : K))))) : K)
    rw [h1]
  have hU_mem : ∀ v : K, v ∈ V → U v ∈ W := by
    rintro _ ⟨x, rfl⟩
    refine ⟨U x, ?_⟩
    change U (F.op (star U (U x))) = U (F.op x)
    have hsu : star U (U x) = x := by
      have := congrArg (fun T : K →L[ℂ] K ↦ T x) hU.1
      simpa using this
    rw [hsu]
  have hU_orth : ∀ z : K, z ∈ Wᗮ → star U z ∈ Vᗮ := by
    intro z hz
    rw [Submodule.mem_orthogonal] at hz ⊢
    intro v hv
    have hadj : ⟪v, star U z⟫_ℂ = ⟪U v, z⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [hadj]
    exact hz (U v) (hU_mem v hv)
  have hβα : β.comp α = restrictOp V ((star U * B * U) * F.op) := by
    ext v
    change (V.orthogonalProjectionOnto (star U (W.starProjection (B (U (F.op (v : K)))))) : K) =
      (V.orthogonalProjectionOnto (star U (B (U (F.op (v : K))))) : K)
    set y := B (U (F.op (v : K)))
    have hdiff : star U (y - W.starProjection y) ∈ Vᗮ :=
      hU_orth _ (W.sub_starProjection_mem_orthogonal y)
    have hz : V.orthogonalProjectionOnto (star U (y - W.starProjection y)) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hdiff
    rw [map_sub, map_sub, sub_eq_zero] at hz
    exact congrArg Subtype.val hz.symm
  rw [trOp, trOp, trOn, trOn, ← hαβ, ← hβα, LinearMap.trace_comp_comm']

/-! ### Spectral decomposition and trace norm on `FinRankSA K` -/

lemma restrictOp_isSymmetric (F : FinRankSA K) :
    (restrictOp (LinearMap.range F.op.toLinearMap) F.op).IsSymmetric := by
  intro x y
  let V := LinearMap.range F.op.toLinearMap
  change ⟪V.orthogonalProjectionOnto (F.op (x : K)), y⟫_ℂ =
    ⟪x, V.orthogonalProjectionOnto (F.op (y : K))⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have h := ContinuousLinearMap.adjoint_inner_right F.op (x : K) (y : K)
  rw [← ContinuousLinearMap.star_eq_adjoint, F.sa.star_eq] at h
  exact h.symm

lemma apply_eigenvector_eq (F : FinRankSA K)
    (i : Fin (Module.finrank ℂ (LinearMap.range F.op.toLinearMap))) :
    F.op (((restrictOp_isSymmetric F).eigenvectorBasis rfl i :
        LinearMap.range F.op.toLinearMap) : K) =
      ((restrictOp_isSymmetric F).eigenvalues rfl i : ℂ) •
        (((restrictOp_isSymmetric F).eigenvectorBasis rfl i :
          LinearMap.range F.op.toLinearMap) : K) := by
  let V := LinearMap.range F.op.toLinearMap
  let h := restrictOp_isSymmetric F
  have happ := h.apply_eigenvectorBasis rfl i
  have hmem : F.op ((h.eigenvectorBasis rfl i : V) : K) ∈ V := ⟨_, rfl⟩
  have hproj : ((V.orthogonalProjectionOnto (F.op ((h.eigenvectorBasis rfl i : V) : K)) : V) : K) =
      F.op ((h.eigenvectorBasis rfl i : V) : K) :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  calc F.op ((h.eigenvectorBasis rfl i : V) : K)
      = ((restrictOp V F.op (h.eigenvectorBasis rfl i) : V) : K) := hproj.symm
    _ = (((h.eigenvalues rfl i : ℂ) • h.eigenvectorBasis rfl i : V) : K) :=
        congrArg Subtype.val happ
    _ = (h.eigenvalues rfl i : ℂ) • ((h.eigenvectorBasis rfl i : V) : K) := rfl

lemma trOp_eq_sum_eigenvalues (B : K →L[ℂ] K) (F : FinRankSA K) :
    trOp B F = ∑ i : Fin (Module.finrank ℂ (LinearMap.range F.op.toLinearMap)),
      ((restrictOp_isSymmetric F).eigenvalues rfl i : ℂ) *
        ⟪(((restrictOp_isSymmetric F).eigenvectorBasis rfl i :
            LinearMap.range F.op.toLinearMap) : K),
          B (((restrictOp_isSymmetric F).eigenvectorBasis rfl i :
            LinearMap.range F.op.toLinearMap) : K)⟫_ℂ := by
  let V := LinearMap.range F.op.toLinearMap
  let h := restrictOp_isSymmetric F
  rw [trOp, trOn_eq_sum_inner V (h.eigenvectorBasis rfl)]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  change ⟪((h.eigenvectorBasis rfl i : V) : K),
      B (F.op ((h.eigenvectorBasis rfl i : V) : K))⟫_ℂ = _
  rw [apply_eigenvector_eq F i, map_smul, inner_smul_right]

lemma op_eq_sum_rankOne_eigenvalues (F : FinRankSA K) :
    F.op = ∑ i : Fin (Module.finrank ℂ (LinearMap.range F.op.toLinearMap)),
      ((restrictOp_isSymmetric F).eigenvalues rfl i : ℂ) •
        InnerProductSpace.rankOne ℂ
          (((restrictOp_isSymmetric F).eigenvectorBasis rfl i :
            LinearMap.range F.op.toLinearMap) : K)
          (((restrictOp_isSymmetric F).eigenvectorBasis rfl i :
            LinearMap.range F.op.toLinearMap) : K) := by
  let V := LinearMap.range F.op.toLinearMap
  let h := restrictOp_isSymmetric F
  let b := h.eigenvectorBasis rfl
  ext x
  rw [← sa_apply_starProjection F (V := V) le_rfl x]
  have hrepr : V.orthogonalProjectionOnto x =
      ∑ i, ⟪b i, V.orthogonalProjectionOnto x⟫_ℂ • b i :=
    (b.sum_repr' (V.orthogonalProjectionOnto x)).symm
  have hcoe : V.starProjection x = ∑ i, ⟪(b i : K), x⟫_ℂ • (b i : K) := by
    calc V.starProjection x = (V.orthogonalProjectionOnto x : K) := rfl
      _ = ((∑ i, ⟪b i, V.orthogonalProjectionOnto x⟫_ℂ • b i : V) : K) :=
          congrArg Subtype.val hrepr
      _ = ∑ i, ⟪(b i : K), x⟫_ℂ • (b i : K) := by
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
        refine Fintype.sum_congr _ _ fun i ↦ ?_
        rw [V.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [hcoe, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [map_smul, apply_eigenvector_eq F i, smul_comm]

/-- Trace norm of a finite-rank self-adjoint operator, defined as the sum of absolute values
of its eigenvalues on its range. -/
noncomputable def trNorm (F : FinRankSA K) : ℝ :=
  ∑ i : Fin (Module.finrank ℂ (LinearMap.range F.op.toLinearMap)),
    |(restrictOp_isSymmetric F).eigenvalues rfl i|

lemma trNorm_nonneg (F : FinRankSA K) : 0 ≤ trNorm F :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma norm_trOp_le (B : K →L[ℂ] K) (F : FinRankSA K) :
    ‖trOp B F‖ ≤ ‖B‖ * trNorm F := by
  let V := LinearMap.range F.op.toLinearMap
  let h := restrictOp_isSymmetric F
  rw [trOp_eq_sum_eigenvalues B F, trNorm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖B‖]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hnorm1 : ‖((h.eigenvectorBasis rfl i : V) : K)‖ = 1 :=
    (h.eigenvectorBasis rfl).orthonormal.1 i
  calc ‖⟪((h.eigenvectorBasis rfl i : V) : K), B ((h.eigenvectorBasis rfl i : V) : K)⟫_ℂ‖
      ≤ ‖((h.eigenvectorBasis rfl i : V) : K)‖ *
          ‖B ((h.eigenvectorBasis rfl i : V) : K)‖ := norm_inner_le_norm _ _
    _ ≤ ‖((h.eigenvectorBasis rfl i : V) : K)‖ *
          (‖B‖ * ‖((h.eigenvectorBasis rfl i : V) : K)‖) := by
        gcongr; exact B.le_opNorm _
    _ = ‖B‖ := by rw [hnorm1]; ring

lemma exists_signOp (F : FinRankSA K) :
    ∃ S : K →L[ℂ] K, ‖S‖ ≤ 1 ∧ trOp S F = (trNorm F : ℂ) := by
  let V := LinearMap.range F.op.toLinearMap
  let h := restrictOp_isSymmetric F
  let n := Module.finrank ℂ V
  let e : Fin n → K := fun i ↦ (h.eigenvectorBasis rfl i : K)
  have he : ∀ r s : Fin n, ⟪e r, e s⟫_ℂ = if r = s then 1 else 0 := fun r s ↦ by
    change ⟪h.eigenvectorBasis rfl r, h.eigenvectorBasis rfl s⟫_ℂ = _
    exact orthonormal_iff_ite.mp (h.eigenvectorBasis rfl).orthonormal r s
  let sgn : Fin n → ℂ := fun i ↦ if 0 ≤ h.eigenvalues rfl i then 1 else -1
  let S : K →L[ℂ] K := ∑ i : Fin n, sgn i • InnerProductSpace.rankOne ℂ (e i) (e i)
  refine ⟨S, norm_sum_sign_rankOne_le_one e he sgn fun i ↦ ?_, ?_⟩
  · by_cases hi : 0 ≤ h.eigenvalues rfl i <;> simp [sgn, hi]
  · rw [trOp_eq_sum_eigenvalues S F, trNorm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hSi : S (e i) = sgn i • e i := by
      simp only [S, FunLike.coe_sum, Finset.sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
      rw [Finset.sum_eq_single i]
      · rw [he i i]; simp
      · intro j _ hji
        rw [he j i]
        simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hSi, inner_smul_right, he i i]
    by_cases hi : 0 ≤ h.eigenvalues rfl i
    · simp [sgn, hi, abs_of_nonneg hi]
    · simp [sgn, hi, abs_of_neg (lt_of_not_ge hi)]

lemma trNorm_add_le (F G : FinRankSA K) : trNorm (F + G) ≤ trNorm F + trNorm G := by
  obtain ⟨S, hS1, hStr⟩ := exists_signOp (F + G)
  have h1 : trNorm (F + G) = ‖trOp S (F + G)‖ := by
    rw [hStr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trNorm_nonneg _)]
  rw [h1, trOp_add_right]
  calc ‖trOp S F + trOp S G‖
      ≤ ‖trOp S F‖ + ‖trOp S G‖ := norm_add_le _ _
    _ ≤ ‖S‖ * trNorm F + ‖S‖ * trNorm G :=
        add_le_add (norm_trOp_le S F) (norm_trOp_le S G)
    _ ≤ 1 * trNorm F + 1 * trNorm G := by
        gcongr
        · exact trNorm_nonneg F
        · exact trNorm_nonneg G
    _ = trNorm F + trNorm G := by ring

lemma trNorm_smul (c : ℝ) (F : FinRankSA K) : trNorm (c • F) = |c| * trNorm F := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (0 : ℝ) • F = 0 := zero_smul ℝ F
    rw [h0, abs_zero, zero_mul]
    obtain ⟨S, _, hStr⟩ := exists_signOp (0 : FinRankSA K)
    rw [trOp_zero_right] at hStr
    exact Complex.ofReal_eq_zero.mp hStr.symm
  · have hle : ∀ (a : ℝ) (G : FinRankSA K), trNorm (a • G) ≤ |a| * trNorm G := by
      intro a G
      obtain ⟨S, hS1, hStr⟩ := exists_signOp (a • G)
      have h1 : trNorm (a • G) = ‖trOp S (a • G)‖ := by
        rw [hStr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trNorm_nonneg _)]
      rw [h1, trOp_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |a| * ‖trOp S G‖
          ≤ |a| * (‖S‖ * trNorm G) :=
            mul_le_mul_of_nonneg_left (norm_trOp_le S G) (abs_nonneg a)
        _ ≤ |a| * (1 * trNorm G) := by
            gcongr; exact trNorm_nonneg G
        _ = |a| * trNorm G := by ring
    refine le_antisymm (hle c F) ?_
    have hback := hle c⁻¹ (c • F)
    rw [inv_smul_smul₀ hc, abs_inv] at hback
    have hpos : 0 < |c| := abs_pos.mpr hc
    have := mul_le_mul_of_nonneg_left hback hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this

lemma trNorm_eq_zero_iff (F : FinRankSA K) : trNorm F = 0 ↔ F = 0 := by
  constructor
  · intro h0
    have hall : ∀ i : Fin (Module.finrank ℂ (LinearMap.range F.op.toLinearMap)),
        (restrictOp_isSymmetric F).eigenvalues rfl i = 0 := by
      intro i
      have hsum : ∑ j, |(restrictOp_isSymmetric F).eigenvalues rfl j| = 0 := h0
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).mp hsum i
        (Finset.mem_univ i)
      exact abs_eq_zero.mp hi
    ext x
    rw [op_eq_sum_rankOne_eigenvalues F]
    simp [hall]
  · rintro rfl
    have h := trNorm_smul (0 : ℝ) (0 : FinRankSA K)
    simpa using h

lemma trNorm_conjU (U : K →L[ℂ] K) (hU : star U * U = 1 ∧ U * star U = 1) (F : FinRankSA K) :
    trNorm (conjU U F) = trNorm F := by
  have hUnorm : ‖U‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        have := congrArg (fun T : K →L[ℂ] K ↦ T x) hU.1
        simpa using congrArg (fun y ↦ ⟪y, x⟫_ℂ) this
      have h2 := congrArg Complex.re h1
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
      exact h2
    nlinarith [norm_nonneg (U x), norm_nonneg x]
  have hSUnorm : ‖star U‖ ≤ 1 := by rwa [norm_star]
  have hle : ∀ (V : K →L[ℂ] K), star V * V = 1 ∧ V * star V = 1 →
      ‖V‖ ≤ 1 → ‖star V‖ ≤ 1 →
      ∀ G : FinRankSA K, trNorm (conjU V G) ≤ trNorm G := by
    intro V hV hV1 hSV1 G
    obtain ⟨S, hS1, hStr⟩ := exists_signOp (conjU V G)
    have h1 : trNorm (conjU V G) = ‖trOp S (conjU V G)‖ := by
      rw [hStr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trNorm_nonneg _)]
    rw [h1, trOp_conjU S V hV G]
    refine (norm_trOp_le _ G).trans ?_
    have hnorm : ‖star V * S * V‖ ≤ 1 := by
      calc ‖star V * S * V‖
          ≤ ‖star V * S‖ * ‖V‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖star V‖ * ‖S‖) * ‖V‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 * 1) * 1 := by gcongr
        _ = 1 := by ring
    calc ‖star V * S * V‖ * trNorm G ≤ 1 * trNorm G := by gcongr; exact trNorm_nonneg G
      _ = trNorm G := one_mul _
  refine le_antisymm (hle U hU hUnorm hSUnorm F) ?_
  have hback : conjU (star U) (conjU U F) = F := by
    refine FinRankSA.ext ?_
    simp only [conjU_op, star_star]
    calc star U * (U * F.op * star U) * U
        = (star U * U) * F.op * (star U * U) := by simp [mul_assoc]
      _ = F.op := by rw [hU.1, one_mul, mul_one]
  conv_lhs => rw [← hback]
  exact hle (star U) ⟨by rw [star_star]; exact hU.2, by rw [star_star]; exact hU.1⟩
    hSUnorm (by rwa [star_star]) (conjU U F)

noncomputable instance : Norm (FinRankSA K) where
  norm := trNorm

lemma normSpaceCore : NormedSpace.Core ℝ (FinRankSA K) where
  norm_nonneg := trNorm_nonneg
  norm_smul := trNorm_smul
  norm_triangle := trNorm_add_le
  norm_eq_zero_iff := trNorm_eq_zero_iff

noncomputable instance : NormedAddCommGroup (FinRankSA K) :=
  NormedAddCommGroup.ofCore normSpaceCore

noncomputable instance : NormedSpace ℝ (FinRankSA K) :=
  NormedSpace.ofCore normSpaceCore

/-! ### Rank-one operators and Riesz representation for trace-norm functionals -/

lemma trOp_rankOne_left (u v : K) (F : FinRankSA K) :
    trOp (InnerProductSpace.rankOne ℂ u v) F = ⟪v, F.op u⟫_ℂ := by
  let W : Submodule ℂ K := LinearMap.range F.op.toLinearMap ⊔ (ℂ ∙ u) ⊔ (ℂ ∙ v)
  have huW : u ∈ W := Submodule.mem_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
  have hFvW : F.op v ∈ W := Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v, rfl⟩)
  have hFW : LinearMap.range F.op.toLinearMap ≤ W := le_trans le_sup_left le_sup_left
  rw [trOp_eq_trOn _ F hFW, trOn]
  let f : W →ₗ[ℂ] ℂ := (innerSL ℂ (⟨F.op v, hFvW⟩ : W)).toLinearMap
  have hrestrict : restrictOp W (InnerProductSpace.rankOne ℂ u v * F.op) =
      f.smulRight ⟨u, huW⟩ := by
    ext ⟨w, hw⟩
    change (W.orthogonalProjectionOnto (⟪v, F.op w⟫_ℂ • u) : K) = ⟪F.op v, w⟫_ℂ • u
    have hmem : ⟪v, F.op w⟫_ℂ • u ∈ W := W.smul_mem _ huW
    have hproj : (W.orthogonalProjectionOnto (⟪v, F.op w⟫_ℂ • u) : K) =
        ⟪v, F.op w⟫_ℂ • u := Submodule.starProjection_eq_self_iff.mpr hmem
    rw [hproj]
    have hadj : ⟪v, F.op w⟫_ℂ = ⟪F.op v, w⟫_ℂ := by
      have h := ContinuousLinearMap.adjoint_inner_left F.op w v
      rw [← ContinuousLinearMap.star_eq_adjoint, F.sa.star_eq] at h
      exact h.symm
    rw [hadj]
  rw [hrestrict, LinearMap.trace_smulRight]
  change ⟪F.op v, u⟫_ℂ = ⟪v, F.op u⟫_ℂ
  have h := ContinuousLinearMap.adjoint_inner_right F.op v u
  rw [← ContinuousLinearMap.star_eq_adjoint, F.sa.star_eq] at h
  exact h.symm

lemma star_rankOne (x y : K) :
    star (InnerProductSpace.rankOne ℂ x y) = InnerProductSpace.rankOne ℂ y x := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  ext z
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_comm]

/-- Self-adjoint rank-one operator `|x⟩⟨x|`. -/
noncomputable def rankOneSelf (x : K) : FinRankSA K where
  op := InnerProductSpace.rankOne ℂ x x
  sa := star_rankOne x x
  finDim := finiteDimensional_range_rankOne x x

/-- Symmetric rank-two operator `(1/2)(|x⟩⟨y| + |y⟩⟨x|)`. -/
noncomputable def symRankOne (x y : K) : FinRankSA K where
  op := (1 / 2 : ℂ) • (InnerProductSpace.rankOne ℂ x y + InnerProductSpace.rankOne ℂ y x)
  sa := by
    rw [IsSelfAdjoint, star_smul, star_add, star_rankOne, star_rankOne, add_comm]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [hhalf]
  finDim := finiteDimensional_range_smul _ (finiteDimensional_range_add
    (finiteDimensional_range_rankOne x y) (finiteDimensional_range_rankOne y x))

/-- Skew-symmetric rank-two operator `(i/2)(|x⟩⟨y| - |y⟩⟨x|)`. -/
noncomputable def skewRankOne (x y : K) : FinRankSA K where
  op := (Complex.I / 2 : ℂ) •
    (InnerProductSpace.rankOne ℂ x y - InnerProductSpace.rankOne ℂ y x)
  sa := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_rankOne, star_rankOne]
    have hi : star (Complex.I / 2 : ℂ) = -(Complex.I / 2 : ℂ) := by
      simp [neg_div]
    rw [hi, neg_smul, ← smul_neg, neg_sub]
  finDim := finiteDimensional_range_smul _ (by
    rw [sub_eq_add_neg]
    exact finiteDimensional_range_add (finiteDimensional_range_rankOne x y)
      (finiteDimensional_range_neg (finiteDimensional_range_rankOne y x)))

lemma trOp_rankOneSelf (B : K →L[ℂ] K) (x : K) :
    trOp B (rankOneSelf x) = ⟪x, B x⟫_ℂ := by
  let W : Submodule ℂ K := (ℂ ∙ x) ⊔ (ℂ ∙ B x)
  have hle : LinearMap.range (rankOneSelf x).op.toLinearMap ≤ W := by
    rintro _ ⟨z, rfl⟩
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
  rw [trOp_eq_trOn B (rankOneSelf x) hle]
  exact trOn_rankOne_comp B (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))

lemma trOp_symRankOne (B : K →L[ℂ] K) (x y : K) :
    trOp B (symRankOne x y) = (1 / 2 : ℂ) * (⟪y, B x⟫_ℂ + ⟪x, B y⟫_ℂ) := by
  let W : Submodule ℂ K := ((ℂ ∙ x) ⊔ (ℂ ∙ y)) ⊔ ((ℂ ∙ B x) ⊔ (ℂ ∙ B y))
  have hx : x ∈ W := Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_span_singleton_self x))
  have hy : y ∈ W := Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self y))
  have hBx : B x ∈ W := Submodule.mem_sup_right (Submodule.mem_sup_left
    (Submodule.mem_span_singleton_self (B x)))
  have hBy : B y ∈ W := Submodule.mem_sup_right (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self (B y)))
  have hle : LinearMap.range (symRankOne x y).op.toLinearMap ≤ W := by
    rintro _ ⟨z, rfl⟩
    exact W.smul_mem _ (W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy))
  rw [trOp_eq_trOn B (symRankOne x y) hle]
  change trOn W (B * ((1 / 2 : ℂ) •
    (InnerProductSpace.rankOne ℂ x y + InnerProductSpace.rankOne ℂ y x))) = _
  rw [mul_smul_comm, mul_add, trOn_smul, trOn_add, trOn_rankOne_comp B hBx hy,
    trOn_rankOne_comp B hBy hx]

lemma trOp_skewRankOne (B : K →L[ℂ] K) (x y : K) :
    trOp B (skewRankOne x y) = (Complex.I / 2 : ℂ) * (⟪y, B x⟫_ℂ - ⟪x, B y⟫_ℂ) := by
  let W : Submodule ℂ K := ((ℂ ∙ x) ⊔ (ℂ ∙ y)) ⊔ ((ℂ ∙ B x) ⊔ (ℂ ∙ B y))
  have hx : x ∈ W := Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_span_singleton_self x))
  have hy : y ∈ W := Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self y))
  have hBx : B x ∈ W := Submodule.mem_sup_right (Submodule.mem_sup_left
    (Submodule.mem_span_singleton_self (B x)))
  have hBy : B y ∈ W := Submodule.mem_sup_right (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self (B y)))
  have hle : LinearMap.range (skewRankOne x y).op.toLinearMap ≤ W := by
    rintro _ ⟨z, rfl⟩
    exact W.smul_mem _ (W.sub_mem (W.smul_mem _ hx) (W.smul_mem _ hy))
  rw [trOp_eq_trOn B (skewRankOne x y) hle]
  change trOn W (B * ((Complex.I / 2 : ℂ) •
    (InnerProductSpace.rankOne ℂ x y - InnerProductSpace.rankOne ℂ y x))) = _
  have hneg : -(B * InnerProductSpace.rankOne ℂ y x) =
      (-1 : ℂ) • (B * InnerProductSpace.rankOne ℂ y x) := by simp
  rw [mul_smul_comm, mul_sub, sub_eq_add_neg, hneg,
    trOn_smul, trOn_add, trOn_smul, trOn_rankOne_comp B hBx hy, trOn_rankOne_comp B hBy hx]
  ring

lemma trNorm_symRankOne_le (x y : K) : trNorm (symRankOne x y) ≤ ‖x‖ * ‖y‖ := by
  obtain ⟨S, hS1, hStr⟩ := exists_signOp (symRankOne x y)
  have h1 : trNorm (symRankOne x y) = ‖trOp S (symRankOne x y)‖ := by
    rw [hStr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trNorm_nonneg _)]
  rw [h1, trOp_symRankOne, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hhalf]
  have h1' : ‖⟪y, S x⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
    calc ‖⟪y, S x⟫_ℂ‖ ≤ ‖y‖ * ‖S x‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖S‖ * ‖x‖) := by gcongr; exact S.le_opNorm x
      _ ≤ ‖y‖ * (1 * ‖x‖) := by gcongr
      _ = ‖x‖ * ‖y‖ := by ring
  have h2' : ‖⟪x, S y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
    calc ‖⟪x, S y⟫_ℂ‖ ≤ ‖x‖ * ‖S y‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖S‖ * ‖y‖) := by gcongr; exact S.le_opNorm y
      _ ≤ ‖x‖ * (1 * ‖y‖) := by gcongr
      _ = ‖x‖ * ‖y‖ := by ring
  have := norm_add_le ⟪y, S x⟫_ℂ ⟪x, S y⟫_ℂ
  linarith

lemma trNorm_skewRankOne_le (x y : K) : trNorm (skewRankOne x y) ≤ ‖x‖ * ‖y‖ := by
  obtain ⟨S, hS1, hStr⟩ := exists_signOp (skewRankOne x y)
  have h1 : trNorm (skewRankOne x y) = ‖trOp S (skewRankOne x y)‖ := by
    rw [hStr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trNorm_nonneg _)]
  rw [h1, trOp_skewRankOne, norm_mul]
  have hhalf : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hhalf]
  have h1' : ‖⟪y, S x⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
    calc ‖⟪y, S x⟫_ℂ‖ ≤ ‖y‖ * ‖S x‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖S‖ * ‖x‖) := by gcongr; exact S.le_opNorm x
      _ ≤ ‖y‖ * (1 * ‖x‖) := by gcongr
      _ = ‖x‖ * ‖y‖ := by ring
  have h2' : ‖⟪x, S y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
    calc ‖⟪x, S y⟫_ℂ‖ ≤ ‖x‖ * ‖S y‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖S‖ * ‖y‖) := by gcongr; exact S.le_opNorm y
      _ ≤ ‖x‖ * (1 * ‖y‖) := by gcongr
      _ = ‖x‖ * ‖y‖ := by ring
  have := norm_sub_le ⟪y, S x⟫_ℂ ⟪x, S y⟫_ℂ
  linarith

lemma symRankOne_self (x : K) : symRankOne x x = rankOneSelf x := by
  ext z
  simp [symRankOne, rankOneSelf, ← two_smul ℂ, smul_smul]

lemma skewRankOne_self (x : K) : skewRankOne x x = 0 := by
  ext z; simp [skewRankOne]

lemma symRankOne_comm (x y : K) : symRankOne y x = symRankOne x y := by
  ext z; simp [symRankOne, add_comm]

lemma skewRankOne_swap (x y : K) : skewRankOne y x = -skewRankOne x y := by
  ext z
  simp only [skewRankOne, neg_op, neg_apply, smul_apply, sub_apply]
  rw [← smul_neg, neg_sub]

lemma symRankOne_add_right (x y₁ y₂ : K) :
    symRankOne x (y₁ + y₂) = symRankOne x y₁ + symRankOne x y₂ := by
  ext z
  simp only [symRankOne, add_op, add_apply, smul_apply,
    InnerProductSpace.rankOne_apply, inner_add_left, add_smul, smul_add]
  abel

lemma skewRankOne_add_right (x y₁ y₂ : K) :
    skewRankOne x (y₁ + y₂) = skewRankOne x y₁ + skewRankOne x y₂ := by
  ext z
  simp only [skewRankOne, add_op, add_apply, smul_apply, sub_apply,
    InnerProductSpace.rankOne_apply, inner_add_left, add_smul, smul_sub, smul_add]
  abel

lemma symRankOne_real_smul_right (x y : K) (r : ℝ) :
    symRankOne x ((r : ℂ) • y) = r • symRankOne x y := by
  ext z
  simp only [symRankOne, smul_op, smul_apply, add_apply, InnerProductSpace.rankOne_apply,
    inner_smul_left, Complex.conj_ofReal, smul_add, smul_smul]
  ring_nf

lemma skewRankOne_real_smul_right (x y : K) (r : ℝ) :
    skewRankOne x ((r : ℂ) • y) = r • skewRankOne x y := by
  ext z
  simp only [skewRankOne, smul_op, smul_apply, sub_apply, InnerProductSpace.rankOne_apply,
    inner_smul_left, Complex.conj_ofReal, smul_sub, smul_smul]
  ring_nf

lemma symRankOne_I_smul_right (x y : K) :
    symRankOne x (Complex.I • y) = -skewRankOne x y := by
  ext z
  simp only [symRankOne, skewRankOne, neg_op, neg_apply, smul_apply, add_apply, sub_apply,
    InnerProductSpace.rankOne_apply, inner_smul_left, Complex.conj_I, neg_mul, smul_add,
    smul_sub, smul_smul]
  have h1 :
      (1 / 2 : ℂ) * -(Complex.I * ⟪y, z⟫_ℂ) = -(Complex.I / 2 * ⟪y, z⟫_ℂ) := by ring
  have h2 : (1 / 2 : ℂ) * (⟪x, z⟫_ℂ * Complex.I) = Complex.I / 2 * ⟪x, z⟫_ℂ := by ring
  rw [h1, h2, neg_smul, sub_eq_add_neg, neg_add, neg_neg, add_comm]

lemma skewRankOne_I_smul_right (x y : K) :
    skewRankOne x (Complex.I • y) = symRankOne x y := by
  ext z
  simp only [symRankOne, skewRankOne, smul_apply, add_apply, sub_apply,
    InnerProductSpace.rankOne_apply, inner_smul_left, Complex.conj_I, neg_mul, smul_add,
    smul_sub, smul_smul]
  have h1 : Complex.I / 2 * -(Complex.I * ⟪y, z⟫_ℂ) = 1 / 2 * ⟪y, z⟫_ℂ := by
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(1 / 2 : ℂ) * ⟪y, z⟫_ℂ * this
  have h2 : -(Complex.I / 2 * (⟪x, z⟫_ℂ * Complex.I)) = 1 / 2 * ⟪x, z⟫_ℂ := by
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(1 / 2 : ℂ) * ⟪x, z⟫_ℂ * this
  rw [h1, sub_eq_add_neg, ← neg_smul, h2]

/-- Every trace-norm continuous `ℝ`-linear functional on `FinRankSA K` is represented by a
bounded self-adjoint operator `T ∈ B(K)` via `ψ F = Re(Tr(T F))`. -/
lemma riesz_finRankSA (ψ : StrongDual ℝ (FinRankSA K)) :
    ∃ T : K →L[ℂ] K, IsSelfAdjoint T ∧ ∀ F : FinRankSA K, ψ F = (trOp T F).re := by
  let B : K → K → ℂ := fun x y ↦
    (ψ (symRankOne x y) : ℂ) + Complex.I * (ψ (skewRankOne x y) : ℂ)
  have hB_add : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂ := by
    intro x y₁ y₂
    simp only [B, symRankOne_add_right, skewRankOne_add_right, map_add, Complex.ofReal_add]
    ring
  have hB_rsmul : ∀ x y (r : ℝ), B x ((r : ℂ) • y) = (r : ℂ) * B x y := by
    intro x y r
    simp only [B, symRankOne_real_smul_right, skewRankOne_real_smul_right, map_smul,
      smul_eq_mul, Complex.ofReal_mul]
    ring
  have hB_Ismul : ∀ x y, B x (Complex.I • y) = Complex.I * B x y := by
    intro x y
    simp only [B, symRankOne_I_smul_right, skewRankOne_I_smul_right, map_neg, Complex.ofReal_neg]
    linear_combination -(ψ (skewRankOne x y) : ℂ) * Complex.I_sq
  have hB_smul : ∀ x y (c : ℂ), B x (c • y) = c * B x y := by
    intro x y c
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    conv_lhs => rw [hc, add_smul, mul_smul]
    rw [hB_add, hB_rsmul, hB_rsmul, hB_Ismul]
    conv_rhs => rw [hc]
    ring
  have hB_conj : ∀ x y, starRingEnd ℂ (B x y) = B y x := by
    intro x y
    dsimp only [B]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
      symRankOne_comm y x, skewRankOne_swap y x, map_neg, Complex.ofReal_neg]
    ring
  have hB_bound : ∀ x y, ‖B x y‖ ≤ (2 * ‖ψ‖) * ‖x‖ * ‖y‖ := by
    intro x y
    have h1 : |ψ (symRankOne x y)| ≤ ‖ψ‖ * (‖x‖ * ‖y‖) := by
      calc |ψ (symRankOne x y)| = ‖ψ (symRankOne x y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * trNorm (symRankOne x y) := ψ.le_opNorm _
        _ ≤ ‖ψ‖ * (‖x‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (trNorm_symRankOne_le x y) (norm_nonneg ψ)
    have h2 : |ψ (skewRankOne x y)| ≤ ‖ψ‖ * (‖x‖ * ‖y‖) := by
      calc |ψ (skewRankOne x y)| = ‖ψ (skewRankOne x y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * trNorm (skewRankOne x y) := ψ.le_opNorm _
        _ ≤ ‖ψ‖ * (‖x‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (trNorm_skewRankOne_le x y) (norm_nonneg ψ)
    calc ‖B x y‖
        ≤ ‖(ψ (symRankOne x y) : ℂ)‖ + ‖Complex.I * (ψ (skewRankOne x y) : ℂ)‖ :=
          norm_add_le _ _
      _ = |ψ (symRankOne x y)| + |ψ (skewRankOne x y)| := by simp [Complex.norm_real]
      _ ≤ (2 * ‖ψ‖) * ‖x‖ * ‖y‖ := by linarith
  let φ : K → StrongDual ℂ K := fun y ↦
    LinearMap.mkContinuous
      { toFun := fun x ↦ B y x
        map_add' := hB_add y
        map_smul' := fun c x ↦ by simpa using hB_smul y x c }
      (2 * ‖ψ‖ * ‖y‖)
      (fun x ↦ by
        change ‖B y x‖ ≤ 2 * ‖ψ‖ * ‖y‖ * ‖x‖
        exact hB_bound y x)
  let Tfun : K → K := fun y ↦ (InnerProductSpace.toDual ℂ K).symm (φ y)
  have hT_inner : ∀ x y, ⟪x, Tfun y⟫_ℂ = B x y := by
    intro x y
    have h1 : ⟪Tfun y, x⟫_ℂ = B y x :=
      InnerProductSpace.toDual_symm_apply (y := φ y) (x := x)
    calc ⟪x, Tfun y⟫_ℂ = starRingEnd ℂ ⟪Tfun y, x⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ (B y x) := by rw [h1]
      _ = B x y := hB_conj y x
  let T : K →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun := Tfun
        map_add' := fun y₁ y₂ ↦ by
          apply ext_inner_left ℂ
          intro x
          rw [inner_add_right, hT_inner, hT_inner, hT_inner, hB_add]
        map_smul' := fun c y ↦ by
          apply ext_inner_left ℂ
          intro x
          rw [RingHom.id_apply, inner_smul_right, hT_inner, hT_inner, hB_smul] }
      (2 * ‖ψ‖)
      (fun y ↦ by
        change ‖(InnerProductSpace.toDual ℂ K).symm (φ y)‖ ≤ 2 * ‖ψ‖ * ‖y‖
        rw [LinearIsometryEquiv.norm_map]
        exact LinearMap.mkContinuous_norm_le _
          (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg ψ)) (norm_nonneg y)) _)
  refine ⟨T, ?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪Tfun x, y⟫_ℂ = ⟪x, Tfun y⟫_ℂ
    rw [hT_inner x y, ← hB_conj y x, ← hT_inner y x, inner_conj_symm]
  · intro F
    let V := LinearMap.range F.op.toLinearMap
    let h := restrictOp_isSymmetric F
    have hF_sum : F = ∑ i : Fin (Module.finrank ℂ V),
        h.eigenvalues rfl i • rankOneSelf ((h.eigenvectorBasis rfl i : V) : K) := by
      refine FinRankSA.ext ?_
      rw [finset_sum_op]
      exact op_eq_sum_rankOne_eigenvalues F
    conv_lhs => rw [hF_sum]
    rw [map_sum, trOp_eq_sum_eigenvalues T F, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    have hself : (B ((h.eigenvectorBasis rfl i : V) : K)
        ((h.eigenvectorBasis rfl i : V) : K)).re =
        ψ (rankOneSelf ((h.eigenvectorBasis rfl i : V) : K)) := by
      simp [B, symRankOne_self, skewRankOne_self]
    rw [← hself, ← hT_inner]
    rfl

/-! ### Powers–Størmer inequality -/

/-- Powers–Størmer inequality for finite-rank positive operators:
`Tr((Y - X)²) ≤ ‖Y² - X²‖₁`. -/
lemma powers_stormer {X Y F G : FinRankSA K}
    (hX : 0 ≤ X.op) (hY : 0 ≤ Y.op)
    (hF : F.op = X.op * X.op) (hG : G.op = Y.op * Y.op) :
    (trOp (Y - X).op (Y - X)).re ≤ trNorm (G - F) := by
  let D := Y - X
  let V := LinearMap.range D.op.toLinearMap
  let h := restrictOp_isSymmetric D
  let n := Module.finrank ℂ V
  let v : Fin n → K := fun i ↦ (h.eigenvectorBasis rfl i : K)
  let μ : Fin n → ℝ := fun i ↦ h.eigenvalues rfl i
  have hv : ∀ r s : Fin n, ⟪v r, v s⟫_ℂ = if r = s then 1 else 0 := fun r s ↦ by
    change ⟪h.eigenvectorBasis rfl r, h.eigenvectorBasis rfl s⟫_ℂ = _
    exact orthonormal_iff_ite.mp (h.eigenvectorBasis rfl).orthonormal r s
  have hDv : ∀ i : Fin n, D.op (v i) = (μ i : ℂ) • v i := fun i ↦ apply_eigenvector_eq D i
  let sgn : Fin n → ℂ := fun i ↦ if 0 ≤ μ i then 1 else -1
  let S : K →L[ℂ] K := ∑ i : Fin n, sgn i • InnerProductSpace.rankOne ℂ (v i) (v i)
  have hS1 : ‖S‖ ≤ 1 := norm_sum_sign_rankOne_le_one v hv sgn fun i ↦ by
    by_cases hi : 0 ≤ μ i <;> simp [sgn, hi]
  have htr_D2 : (trOp D.op D).re = ∑ i : Fin n, |μ i| * |μ i| := by
    rw [trOp_eq_sum_eigenvalues D.op D, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((μ i : ℂ) * ⟪v i, D.op (v i)⟫_ℂ).re = |μ i| * |μ i|
    rw [hDv i, inner_smul_right, hv i i]
    simp only [↓reduceIte, mul_one, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [← sq, ← sq_abs, sq]
  have htr_S : (trOp S (G - F)).re =
      ∑ i : Fin n,
        |μ i| * ((⟪v i, Y.op (v i)⟫_ℂ).re + (⟪v i, X.op (v i)⟫_ℂ).re) := by
    rw [trOp_sum_left, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [trOp_smul_left, trOp_rankOne_left]
    have hGF_op : (G - F).op =
        (1 / 2 : ℂ) • ((Y.op + X.op) * D.op + D.op * (Y.op + X.op)) := by
      have h1 : (Y.op + X.op) * (Y.op - X.op) + (Y.op - X.op) * (Y.op + X.op) =
          (2 : ℂ) • (Y.op * Y.op - X.op * X.op) := by
        rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, two_smul]
        abel
      rw [sub_op, hG, hF]
      change Y.op * Y.op - X.op * X.op =
        (1 / 2 : ℂ) • ((Y.op + X.op) * (Y.op - X.op) + (Y.op - X.op) * (Y.op + X.op))
      rw [h1, smul_smul]
      norm_num
    have hinner :
        ⟪v i, (G - F).op (v i)⟫_ℂ = (μ i : ℂ) * ⟪v i, (Y.op + X.op) (v i)⟫_ℂ := by
      rw [hGF_op, smul_apply, add_apply, inner_smul_right, inner_add_right]
      have h1 : ⟪v i, ((Y.op + X.op) * D.op) (v i)⟫_ℂ =
          (μ i : ℂ) * ⟪v i, (Y.op + X.op) (v i)⟫_ℂ := by
        change ⟪v i, (Y.op + X.op) (D.op (v i))⟫_ℂ = _
        rw [hDv i, map_smul, inner_smul_right]
      have h2 : ⟪v i, (D.op * (Y.op + X.op)) (v i)⟫_ℂ =
          (μ i : ℂ) * ⟪v i, (Y.op + X.op) (v i)⟫_ℂ := by
        change ⟪v i, D.op ((Y.op + X.op) (v i))⟫_ℂ = _
        have hadj : ⟪v i, D.op ((Y.op + X.op) (v i))⟫_ℂ =
            ⟪D.op (v i), (Y.op + X.op) (v i)⟫_ℂ := by
          have h := ContinuousLinearMap.adjoint_inner_right D.op (v i) ((Y.op + X.op) (v i))
          rw [← ContinuousLinearMap.star_eq_adjoint, D.sa.star_eq] at h
          exact h
        rw [hadj, hDv i, inner_smul_left, Complex.conj_ofReal]
      rw [h1, h2]
      ring
    rw [hinner, ← mul_assoc]
    have hsμ : sgn i * (μ i : ℂ) = ((|μ i| : ℝ) : ℂ) := by
      by_cases hi : 0 ≤ μ i
      · simp [sgn, hi, abs_of_nonneg hi]
      · simp [sgn, hi, abs_of_neg (lt_of_not_ge hi)]
    rw [hsμ, Complex.re_ofReal_mul, add_apply, inner_add_right, Complex.add_re]
  have hle_sum : (trOp D.op D).re ≤ (trOp S (G - F)).re := by
    rw [htr_D2, htr_S]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have ha : 0 ≤ (⟪v i, X.op (v i)⟫_ℂ).re :=
      (Complex.nonneg_iff.mp
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp hX).inner_nonneg_right (v i))).1
    have hb : 0 ≤ (⟪v i, Y.op (v i)⟫_ℂ).re :=
      (Complex.nonneg_iff.mp
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp hY).inner_nonneg_right (v i))).1
    have hμ_eq : μ i = (⟪v i, Y.op (v i)⟫_ℂ).re - (⟪v i, X.op (v i)⟫_ℂ).re := by
      have h1 : ⟪v i, D.op (v i)⟫_ℂ = (μ i : ℂ) := by
        rw [hDv i, inner_smul_right, hv i i]; simp
      have h2 := congrArg Complex.re h1
      simp only [D, sub_op, sub_apply, inner_sub_right, Complex.sub_re,
        Complex.ofReal_re] at h2
      exact h2.symm
    rw [hμ_eq, abs_le]
    constructor <;> linarith
  calc (trOp D.op D).re
      ≤ (trOp S (G - F)).re := hle_sum
    _ ≤ ‖trOp S (G - F)‖ := Complex.re_le_norm _
    _ ≤ ‖S‖ * trNorm (G - F) := norm_trOp_le S (G - F)
    _ ≤ 1 * trNorm (G - F) := mul_le_mul_of_nonneg_right hS1 (trNorm_nonneg _)
    _ = trNorm (G - F) := one_mul _

end

end TraceClassDetail

end VonNeumannAlgebra
