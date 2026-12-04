/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Friedrichs Block Operators, Feshbach–Schur Self-Energy, and Rank-One Compressions

Theory of `2 × 2` unbounded Friedrichs block operators on `WithLp 2 (ℂ × 𝒦)`, the Feshbach–Schur
self-energy and its Herglotz dissipativity, the exact `2 × 2` block resolvent formula, unitary
intertwining of rank-one orthogonal compressions of general self-adjoint operators with Friedrichs
operators, automatic self-adjointness of rank-one orthogonal compressions, and ultraviolet cutoff
renormalization of dressed self-energies.

In `TauCeti`, `K.resolvent z` denotes `(z • I - K)⁻¹`, so `-(K.resolvent z) = (K - z • I)⁻¹` and
`friedrichsSelfEnergy h K z = ⟪h, K.resolvent z h⟫_ℂ = -⟪h, (K - z • I)⁻¹ h⟫_ℂ`.

## Main declarations

* `LinearPMap.friedrichsBlockOp`: `2 × 2` Friedrichs block partial linear map on
  `WithLp 2 (ℂ × 𝒦)`, with `friedrichsBlockOp_def`, `mem_friedrichsBlockOp_domain_iff`,
  `friedrichsBlockOp_apply_fst`, `friedrichsBlockOp_apply_snd`,
  `dense_friedrichsBlockOp_domain_iff`, `isFormalAdjoint_friedrichsBlockOp`,
  `adjoint_friedrichsBlockOp`, and `isSelfAdjoint_friedrichsBlockOp_iff`.
* `LinearPMap.friedrichsSelfEnergy`: self-energy `⟪h, K.resolvent z h⟫_ℂ`, with scaling identities,
  `im_inner_resolvent_self`, `inner_resolvent_self_ne_zero`, `im_friedrichsSelfEnergy`,
  `im_friedrichsSelfEnergy_nonpos_of_im_pos`, and `friedrichsDenom_ne_zero`.
* `LinearPMap.friedrichsBlockResolvent`, `LinearPMap.mem_resolventSet_friedrichsBlockOp`,
  `LinearPMap.resolvent_friedrichsBlockOp_apply_fst`,
  `LinearPMap.resolvent_friedrichsBlockOp_apply_snd`,
  `LinearPMap.inner_vacuum_neg_resolvent_friedrichsBlockOp`,
  `LinearPMap.inner_vacuum_resolvent_friedrichsBlockOp`,
  `LinearPMap.friedrichsSelfEnergy_eq_inv_inner_neg_resolvent_add`: exact `2 × 2` Feshbach–Schur
  block resolvent and reference-state resolvent inversion.
* `LinearPMap.orthogonalCompression`, `LinearPMap.unitaryEquivOrthogonalCompl`,
  `LinearPMap.unitaryConj_unitaryEquivOrthogonalCompl_eq_friedrichsBlockOp`,
  `LinearPMap.isSelfAdjoint_orthogonalCompression`,
  `LinearPMap.inner_neg_resolvent_eq_inv_orthogonalCompression`,
  `LinearPMap.tendsto_dressedSelfEnergy_of_tendsto_resolvent`: intrinsic rank-one compression of
  self-adjoint operators and ultraviolet cutoff renormalization.
* `LinearPMap.exists_isSelfAdjoint_friedrichsBlockOp_lp_nat`,
  `LinearPMap.exists_not_isSelfAdjoint_friedrichsBlockOp_lp_nat`,
  `LinearPMap.exists_mem_resolventSet_not_mem_resolventSet_friedrichsBlockOp`: infinite-dimensional
  and hypothesis-sharpness benchmarks.

## References

* K. O. Friedrichs, *On the perturbation of continuous spectra*, Comm. Pure Appl. Math. 1 (1948),
  361–406.
* H. Feshbach, *Unified theory of nuclear reactions*, Ann. Physics 5 (1958), 357–390.
* J. Dereziński and V. Jakšić, *Spectral theory of Pauli–Fierz operators*, J. Funct. Anal. 180
  (2001), 243–327.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

namespace LinearPMap

/-! ### 1. Two-by-Two Friedrichs Block Partial Linear Operator -/

section FriedrichsBlockOp

variable {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]

/-- The `2 × 2` Friedrichs block partial linear operator on `WithLp 2 (ℂ × 𝒦)` with bare scalar
energy `E₀ : ℝ`, coupling vector `h : 𝒦`, and reservoir partial linear operator `K : 𝒦 →ₗ.[ℂ] 𝒦`.
Its domain consists of pairs `x` with `x.snd ∈ K.domain`, mapped to
`(E₀ * x.fst + ⟪h, x.snd⟫_ℂ, x.fst • h + K x.snd)`. -/
def friedrichsBlockOp (E₀ : ℝ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦) :
    WithLp 2 (ℂ × 𝒦) →ₗ.[ℂ] WithLp 2 (ℂ × 𝒦) where
  domain := K.domain.comap
    ((LinearMap.snd ℂ ℂ 𝒦).comp (WithLp.linearEquiv 2 ℂ (ℂ × 𝒦)).toLinearMap)
  toFun :=
    { toFun := fun x ↦ WithLp.toLp 2
        ((E₀ : ℂ) * (x : WithLp 2 (ℂ × 𝒦)).fst + ⟪h, (x : WithLp 2 (ℂ × 𝒦)).snd⟫_ℂ,
         (x : WithLp 2 (ℂ × 𝒦)).fst • h + K ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩)
      map_add' := fun x y ↦ by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · simp only [WithLp.ofLp_fst, Submodule.coe_add, WithLp.add_fst, WithLp.add_snd,
            WithLp.toLp_fst, inner_add_right]; ring
        · simp only [WithLp.ofLp_snd, Submodule.coe_add, WithLp.add_fst, WithLp.add_snd,
            WithLp.toLp_snd, add_smul]
          rw [show K ⟨(x : WithLp 2 (ℂ × 𝒦)).snd + (y : WithLp 2 (ℂ × 𝒦)).snd, (x + y).2⟩ =
              K ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩ + K ⟨(y : WithLp 2 (ℂ × 𝒦)).snd, y.2⟩ from
            K.map_add ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩ ⟨(y : WithLp 2 (ℂ × 𝒦)).snd, y.2⟩]; abel
      map_smul' := fun c x ↦ by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · simp only [WithLp.ofLp_fst, RingHom.id_apply, Submodule.coe_smul, WithLp.smul_fst,
            WithLp.smul_snd, WithLp.toLp_fst, smul_eq_mul, inner_smul_right]; ring
        · simp only [WithLp.ofLp_snd, RingHom.id_apply, Submodule.coe_smul, WithLp.smul_fst,
            WithLp.smul_snd, WithLp.toLp_snd, smul_eq_mul, mul_smul, smul_add]
          exact congrArg _ (K.map_smul c ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩) }

@[simp, grind =] theorem mem_friedrichsBlockOp_domain_iff {E₀ : ℝ} {h : 𝒦} {K : 𝒦 →ₗ.[ℂ] 𝒦}
    {x : WithLp 2 (ℂ × 𝒦)} : x ∈ (friedrichsBlockOp E₀ h K).domain ↔ x.snd ∈ K.domain := Iff.rfl

/-- Explicit pair evaluation of `friedrichsBlockOp`. -/
theorem friedrichsBlockOp_def (E₀ : ℝ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦)
    (x : (friedrichsBlockOp E₀ h K).domain) :
    friedrichsBlockOp E₀ h K x = WithLp.toLp 2
      ((E₀ : ℂ) * (x : WithLp 2 (ℂ × 𝒦)).fst + ⟪h, (x : WithLp 2 (ℂ × 𝒦)).snd⟫_ℂ,
       (x : WithLp 2 (ℂ × 𝒦)).fst • h + K ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩) := rfl

@[simp, grind =] theorem friedrichsBlockOp_apply_fst (E₀ : ℝ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦)
    (x : (friedrichsBlockOp E₀ h K).domain) :
    (friedrichsBlockOp E₀ h K x).fst =
      (E₀ : ℂ) * (x : WithLp 2 (ℂ × 𝒦)).fst + ⟪h, (x : WithLp 2 (ℂ × 𝒦)).snd⟫_ℂ := rfl

@[simp, grind =] theorem friedrichsBlockOp_apply_snd (E₀ : ℝ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦)
    (x : (friedrichsBlockOp E₀ h K).domain) :
    (friedrichsBlockOp E₀ h K x).snd =
      (x : WithLp 2 (ℂ × 𝒦)).fst • h + K ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩ := rfl

/-- The domain of `friedrichsBlockOp E₀ h K` is dense in `WithLp 2 (ℂ × 𝒦)` if and only if
`K.domain` is dense in `𝒦`. -/
theorem dense_friedrichsBlockOp_domain_iff (E₀ : ℝ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦) :
    Dense ((friedrichsBlockOp E₀ h K).domain : Set (WithLp 2 (ℂ × 𝒦))) ↔
      Dense (K.domain : Set 𝒦) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ 𝒦).toHomeomorph
  have himg : e '' ((friedrichsBlockOp E₀ h K).domain : Set (WithLp 2 (ℂ × 𝒦))) =
      (Set.univ : Set ℂ) ×ˢ (K.domain : Set 𝒦) := by
    ext ⟨c, u⟩
    simp only [Set.mem_image, SetLike.mem_coe, mem_friedrichsBlockOp_domain_iff, Set.mem_prod,
      Set.mem_univ, true_and]
    refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun hu ↦ ⟨WithLp.toLp 2 (c, u), hu, rfl⟩⟩
    obtain ⟨_, rfl⟩ := Prod.mk.inj hxe; exact hx
  rw [← e.isDenseEmbedding.dense_image, himg]
  refine ⟨fun hd u ↦ ?_, fun hd ↦ dense_univ.prod hd⟩
  have hmem := hd (0, u); rw [closure_prod_eq] at hmem; exact hmem.2

/-- Two Friedrichs block operators with the same scalar energy `E₀` and coupling vector `h` are
formally adjoint if and only if their reservoir operators are formally adjoint. -/
@[simp, grind =] theorem isFormalAdjoint_friedrichsBlockOp_iff {E₀ : ℝ} {h : 𝒦}
    {K₁ K₂ : 𝒦 →ₗ.[ℂ] 𝒦} :
    (friedrichsBlockOp E₀ h K₁).IsFormalAdjoint (friedrichsBlockOp E₀ h K₂) ↔
      K₁.IsFormalAdjoint K₂ := by
  refine ⟨fun hF u v ↦ ?_, fun hK x y ↦ ?_⟩
  · simpa [WithLp.prod_inner_apply] using
      hF ⟨WithLp.toLp 2 (0, (u : 𝒦)), u.2⟩ ⟨WithLp.toLp 2 (0, (v : 𝒦)), v.2⟩
  · simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      friedrichsBlockOp_apply_fst, friedrichsBlockOp_apply_snd, RCLike.inner_apply, _root_.map_add,
      map_mul, Complex.conj_ofReal, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
    have hconj : starRingEnd ℂ ⟪h, (x : WithLp 2 (ℂ × 𝒦)).snd⟫_ℂ =
        ⟪(x : WithLp 2 (ℂ × 𝒦)).snd, h⟫_ℂ := inner_conj_symm _ _
    have hKxy : ⟪K₁ ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩, (y : WithLp 2 (ℂ × 𝒦)).snd⟫_ℂ =
        ⟪(x : WithLp 2 (ℂ × 𝒦)).snd, K₂ ⟨(y : WithLp 2 (ℂ × 𝒦)).snd, y.2⟩⟫_ℂ :=
      hK ⟨_, x.2⟩ ⟨_, y.2⟩
    rw [hconj]; linear_combination hKxy

/-- If `K₁` is formally adjoint to `K₂`, then `friedrichsBlockOp E₀ h K₁` is formally adjoint to
`friedrichsBlockOp E₀ h K₂`. -/
theorem isFormalAdjoint_friedrichsBlockOp {E₀ : ℝ} {h : 𝒦} {K₁ K₂ : 𝒦 →ₗ.[ℂ] 𝒦}
    (hK : K₁.IsFormalAdjoint K₂) :
    (friedrichsBlockOp E₀ h K₁).IsFormalAdjoint (friedrichsBlockOp E₀ h K₂) :=
  isFormalAdjoint_friedrichsBlockOp_iff.mpr hK

private def friedrichsCouplingCLM (E₀ : ℝ) (h : 𝒦) :
    WithLp 2 (ℂ × 𝒦) →L[ℂ] WithLp 2 (ℂ × 𝒦) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ 𝒦).symm.toContinuousLinearMap.comp
    ((((E₀ : ℂ) • ContinuousLinearMap.id ℂ ℂ).comp (WithLp.fstL 2 ℂ ℂ 𝒦) +
        (innerSL ℂ h).comp (WithLp.sndL 2 ℂ ℂ 𝒦)).prod
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) h).comp (WithLp.fstL 2 ℂ ℂ 𝒦)))

private theorem friedrichsCouplingCLM_apply (E₀ : ℝ) (h : 𝒦) (x : WithLp 2 (ℂ × 𝒦)) :
    friedrichsCouplingCLM E₀ h x =
      WithLp.toLp 2 ((E₀ : ℂ) * x.fst + ⟪h, x.snd⟫_ℂ, x.fst • h) := rfl

private theorem friedrichsBlockOp_eq_vadd (E₀ : ℝ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦) :
    friedrichsBlockOp E₀ h K =
      (friedrichsCouplingCLM E₀ h).toLinearMap +ᵥ friedrichsBlockOp 0 0 K := by
  refine LinearPMap.ext rfl fun x _ _ ↦ ?_
  rw [vadd_apply]; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp [WithLp.ofLp_fst, WithLp.ofLp_snd, friedrichsCouplingCLM_apply]

private theorem friedrichsBlockOp_zero_eq_neg_vadd (E₀ : ℝ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦) :
    friedrichsBlockOp 0 0 K =
      (-friedrichsCouplingCLM E₀ h).toLinearMap +ᵥ friedrichsBlockOp E₀ h K := by
  refine LinearPMap.ext rfl fun x _ _ ↦ ?_
  rw [vadd_apply]; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp [WithLp.ofLp_fst, WithLp.ofLp_snd, friedrichsCouplingCLM_apply]

section AdjointAndSelfAdjoint

variable [CompleteSpace 𝒦]

private theorem isSelfAdjoint_friedrichsCouplingCLM (E₀ : ℝ) (h : 𝒦) :
    IsSelfAdjoint (friedrichsCouplingCLM E₀ h) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, friedrichsCouplingCLM_apply,
    RCLike.inner_apply, _root_.map_add, map_mul, Complex.conj_ofReal, inner_smul_left,
    inner_smul_right]
  have hconj : starRingEnd ℂ ⟪h, x.snd⟫_ℂ = ⟪x.snd, h⟫_ℂ := inner_conj_symm _ _
  rw [hconj]; ring

/-- For the uncoupled Friedrichs operator `friedrichsBlockOp 0 0 K`, taking the Hilbert-space
adjoint acts directly on `K` with no domain-density hypothesis. -/
theorem adjoint_friedrichsBlockOp_zero (K : 𝒦 →ₗ.[ℂ] 𝒦) :
    (friedrichsBlockOp 0 0 K)† = friedrichsBlockOp 0 0 K† := by
  set F₀ := friedrichsBlockOp 0 0 K
  have hdom : F₀†.domain = (friedrichsBlockOp 0 0 K†).domain := by
    ext y
    rw [mem_adjoint_domain_iff, mem_friedrichsBlockOp_domain_iff, mem_adjoint_domain_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · let inrC : 𝒦 →L[ℂ] WithLp 2 (ℂ × 𝒦) :=
        (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ 𝒦).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℂ ℂ 𝒦)
      let ι : K.domain → F₀.domain := fun u ↦ ⟨inrC (u : 𝒦), u.2⟩
      have hι : Continuous ι := (inrC.continuous.comp continuous_subtype_val).subtype_mk _
      exact (hy.comp hι).congr fun u ↦ by simp [F₀, ι, inrC, WithLp.prod_inner_apply]
    · let π : F₀.domain → K.domain := fun x ↦ ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩
      have hπ : Continuous π :=
        ((WithLp.sndL 2 ℂ ℂ 𝒦).continuous.comp continuous_subtype_val).subtype_mk _
      exact (hy.comp hπ).congr fun x ↦ by simp [F₀, π, WithLp.prod_inner_apply]
  refine LinearPMap.ext hdom fun y hy hy' ↦ ?_
  by_cases hd : Dense (K.domain : Set 𝒦)
  · have hdF := (dense_friedrichsBlockOp_domain_iff 0 0 K).mpr hd
    refine adjoint_apply_eq hdF ⟨y, hy⟩ fun x ↦ ?_
    have hyK : y.snd ∈ K†.domain := hy'
    have h1 : (friedrichsBlockOp 0 0 K† ⟨y, hy'⟩).fst = 0 := by simp [friedrichsBlockOp_apply_fst]
    have h2 : (friedrichsBlockOp 0 0 K† ⟨y, hy'⟩).snd = K† ⟨y.snd, hyK⟩ := by
      simp [friedrichsBlockOp_apply_snd]
    have h3 : (F₀ x).fst = 0 := by simp [F₀, friedrichsBlockOp_apply_fst]
    have h4 : (F₀ x).snd = K ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩ := by
      simp [F₀, friedrichsBlockOp_apply_snd]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(friedrichsBlockOp 0 0 K† ⟨y, hy'⟩).fst, (x : WithLp 2 (ℂ × 𝒦)).fst⟫_ℂ +
        ⟪(friedrichsBlockOp 0 0 K† ⟨y, hy'⟩).snd, (x : WithLp 2 (ℂ × 𝒦)).snd⟫_ℂ =
      ⟪y.fst, (F₀ x).fst⟫_ℂ + ⟪y.snd, (F₀ x).snd⟫_ℂ
    rw [h1, h2, h3, h4, inner_zero_left, inner_zero_right, zero_add, zero_add]
    exact adjoint_isFormalAdjoint hd ⟨y.snd, hyK⟩ ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩
  · have hdF := mt (dense_friedrichsBlockOp_domain_iff 0 0 K).mp hd
    rw [adjoint_apply_of_not_dense hdF ⟨y, hy⟩]
    refine WithLp.ofLp_injective 2 (Prod.ext (by simp) ?_)
    simpa [WithLp.ofLp_snd] using (adjoint_apply_of_not_dense hd ⟨y.snd, hy'⟩).symm

/-- When `K.domain` is dense in `𝒦`, the Hilbert-space adjoint of `friedrichsBlockOp E₀ h K` is
`friedrichsBlockOp E₀ h K†`. -/
theorem adjoint_friedrichsBlockOp (E₀ : ℝ) (h : 𝒦) {K : 𝒦 →ₗ.[ℂ] 𝒦}
    (hd : Dense (K.domain : Set 𝒦)) :
    (friedrichsBlockOp E₀ h K)† = friedrichsBlockOp E₀ h K† := by
  set F := friedrichsBlockOp E₀ h K
  set V := friedrichsCouplingCLM E₀ h
  have hsplit (A : 𝒦 →ₗ.[ℂ] 𝒦) (w : WithLp 2 (ℂ × 𝒦)) (hw : w.snd ∈ A.domain) :
      friedrichsBlockOp E₀ h A ⟨w, hw⟩ = V w + friedrichsBlockOp 0 0 A ⟨w, hw⟩ := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
      simp [WithLp.ofLp_fst, WithLp.ofLp_snd, V, friedrichsCouplingCLM_apply]
  have hdF := (dense_friedrichsBlockOp_domain_iff E₀ h K).mpr hd
  have hVsym (u v : WithLp 2 (ℂ × 𝒦)) : ⟪V u, v⟫_ℂ = ⟪u, V v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_friedrichsCouplingCLM E₀ h)]
  have hdom : F†.domain = (friedrichsBlockOp E₀ h K†).domain := by
    ext y
    rw [mem_friedrichsBlockOp_domain_iff, ← mem_friedrichsBlockOp_domain_iff (E₀ := 0) (h := 0),
      ← adjoint_friedrichsBlockOp_zero K, mem_adjoint_domain_iff, mem_adjoint_domain_iff]
    have hVcont : Continuous fun x : F.domain ↦ ⟪y, V (x : WithLp 2 (ℂ × 𝒦))⟫_ℂ :=
      ((innerSL ℂ y).comp (V.comp F.domain.subtypeL)).continuous
    refine ⟨fun hy ↦ (hy.sub hVcont).congr fun x ↦ ?_,
      fun hy ↦ (hy.add hVcont).congr fun x ↦ ?_⟩
    · change ⟪y, friedrichsBlockOp E₀ h K ⟨(x : WithLp 2 (ℂ × 𝒦)), x.2⟩⟫_ℂ -
          ⟪y, V (x : WithLp 2 (ℂ × 𝒦))⟫_ℂ =
        ⟪y, friedrichsBlockOp 0 0 K ⟨(x : WithLp 2 (ℂ × 𝒦)), x.2⟩⟫_ℂ
      rw [hsplit K (x : WithLp 2 (ℂ × 𝒦)) x.2, inner_add_right, add_sub_cancel_left]
    · change ⟪y, friedrichsBlockOp 0 0 K ⟨(x : WithLp 2 (ℂ × 𝒦)), x.2⟩⟫_ℂ +
          ⟪y, V (x : WithLp 2 (ℂ × 𝒦))⟫_ℂ =
        ⟪y, friedrichsBlockOp E₀ h K ⟨(x : WithLp 2 (ℂ × 𝒦)), x.2⟩⟫_ℂ
      rw [hsplit K (x : WithLp 2 (ℂ × 𝒦)) x.2, inner_add_right, add_comm]
  refine LinearPMap.ext hdom fun y hy hy' ↦ adjoint_apply_eq hdF ⟨y, hy⟩ fun x ↦ ?_
  have hd0 := (dense_friedrichsBlockOp_domain_iff 0 0 K).mpr hd
  have hy0 : y ∈ (friedrichsBlockOp 0 0 K)†.domain := by
    rw [adjoint_friedrichsBlockOp_zero]; exact hy'
  have h0pair : ⟪friedrichsBlockOp 0 0 K† ⟨y, hy'⟩, (x : WithLp 2 (ℂ × 𝒦))⟫_ℂ =
      ⟪y, friedrichsBlockOp 0 0 K ⟨(x : WithLp 2 (ℂ × 𝒦)), x.2⟩⟫_ℂ := by
    rw [← LinearPMap.congr_fun (adjoint_friedrichsBlockOp_zero K) hy0 hy']
    exact adjoint_isFormalAdjoint hd0 ⟨y, hy0⟩ ⟨(x : WithLp 2 (ℂ × 𝒦)), x.2⟩
  change ⟪friedrichsBlockOp E₀ h K† ⟨y, hy'⟩, (x : WithLp 2 (ℂ × 𝒦))⟫_ℂ =
    ⟪y, friedrichsBlockOp E₀ h K ⟨(x : WithLp 2 (ℂ × 𝒦)), x.2⟩⟫_ℂ
  rw [hsplit K† y hy', hsplit K (x : WithLp 2 (ℂ × 𝒦)) x.2, inner_add_left, inner_add_right,
    hVsym y (x : WithLp 2 (ℂ × 𝒦)), h0pair]

/-- **Self-adjointness characterization for Friedrichs block operators.** On a complete complex
Hilbert space `𝒦`, `friedrichsBlockOp E₀ h K` is self-adjoint if and only if `K` is self-adjoint. -/
@[simp, grind =] theorem isSelfAdjoint_friedrichsBlockOp_iff {E₀ : ℝ} {h : 𝒦} {K : 𝒦 →ₗ.[ℂ] 𝒦} :
    IsSelfAdjoint (friedrichsBlockOp E₀ h K) ↔ IsSelfAdjoint K := by
  refine ⟨fun hF ↦ ?_, fun hK ↦ ?_⟩
  · have hF₀ : IsSelfAdjoint (friedrichsBlockOp 0 0 K) := by
      rw [friedrichsBlockOp_zero_eq_neg_vadd E₀ h K]
      exact isSelfAdjoint_perturb_bounded hF (isSelfAdjoint_friedrichsCouplingCLM E₀ h).neg
    have heq : friedrichsBlockOp 0 0 K† = friedrichsBlockOp 0 0 K :=
      (adjoint_friedrichsBlockOp_zero K).symm.trans (isSelfAdjoint_def.mp hF₀)
    have hdom : K†.domain = K.domain := by
      ext u
      exact Set.ext_iff.mp (congrArg (fun T ↦ (T.domain : Set (WithLp 2 (ℂ × 𝒦)))) heq)
        (WithLp.toLp 2 (0, u))
    rw [isSelfAdjoint_def]
    refine LinearPMap.ext hdom fun u hu hu' ↦ ?_
    have hval : friedrichsBlockOp 0 0 K† ⟨WithLp.toLp 2 (0, u), hu⟩ =
        friedrichsBlockOp 0 0 K ⟨WithLp.toLp 2 (0, u), hu'⟩ := LinearPMap.congr_fun heq hu hu'
    simpa using congrArg (fun p : WithLp 2 (ℂ × 𝒦) ↦ p.snd) hval
  · have hF₀ : IsSelfAdjoint (friedrichsBlockOp 0 0 K) := by
      rw [isSelfAdjoint_def, adjoint_friedrichsBlockOp_zero, isSelfAdjoint_def.mp hK]
    rw [friedrichsBlockOp_eq_vadd]
    exact isSelfAdjoint_perturb_bounded hF₀ (isSelfAdjoint_friedrichsCouplingCLM E₀ h)

end AdjointAndSelfAdjoint

end FriedrichsBlockOp

/-! ### 2. Self-Energy and Herglotz Dissipativity -/

section SelfEnergy

variable {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]

/-- The Friedrichs self-energy `Σ(z) = ⟪h, K.resolvent z h⟫_ℂ = -⟪h, (K - z)⁻¹ h⟫_ℂ`. -/
def friedrichsSelfEnergy (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦) (z : ℂ) : ℂ := ⟪h, K.resolvent z h⟫_ℂ

theorem friedrichsSelfEnergy_def (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦) (z : ℂ) :
    friedrichsSelfEnergy h K z = ⟪h, K.resolvent z h⟫_ℂ := rfl

@[simp, grind =] theorem friedrichsSelfEnergy_zero_left (K : 𝒦 →ₗ.[ℂ] 𝒦) (z : ℂ) :
    friedrichsSelfEnergy (0 : 𝒦) K z = 0 := by simp [friedrichsSelfEnergy]

/-- Scaling the coupling vector `h` by a complex scalar `c` scales the self-energy by `‖c‖ ^ 2`. -/
theorem friedrichsSelfEnergy_smul_left (c : ℂ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦) (z : ℂ) :
    friedrichsSelfEnergy (c • h) K z = ((‖c‖ ^ 2 : ℝ) : ℂ) * friedrichsSelfEnergy h K z := by
  rw [friedrichsSelfEnergy_def, ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, friedrichsSelfEnergy_def]

/-- Scaling the coupling vector `h` by a real coupling constant `lam : ℝ` scales the self-energy
quadratically by `lam ^ 2`. -/
theorem friedrichsSelfEnergy_real_smul_left (lam : ℝ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦) (z : ℂ) :
    friedrichsSelfEnergy ((lam : ℂ) • h) K z =
      ((lam ^ 2 : ℝ) : ℂ) * friedrichsSelfEnergy h K z := by
  rw [friedrichsSelfEnergy_smul_left, Complex.norm_real, Real.norm_eq_abs, sq_abs]

variable [CompleteSpace 𝒦]

/-- For a self-adjoint operator `H` and any nonreal `z : ℂ`, the imaginary part of the diagonal
resolvent matrix element `⟪ξ, H.resolvent z ξ⟫_ℂ` equals `-z.im * ‖H.resolvent z ξ‖ ^ 2`. -/
theorem im_inner_resolvent_self {H : 𝒦 →ₗ.[ℂ] 𝒦} (hH : IsSelfAdjoint H) (ξ : 𝒦) {z : ℂ}
    (hz : z.im ≠ 0) : (⟪ξ, H.resolvent z ξ⟫_ℂ).im = -z.im * ‖H.resolvent z ξ‖ ^ 2 := by
  have hres : z ∈ H.resolventSet := hH.mem_resolventSet_of_im_ne_zero hz
  set u : H.domain := ⟨H.resolvent z ξ, resolvent_mem_domain hres ξ⟩
  have hξ : z • (u : 𝒦) - H u = ξ := smul_sub_apply_resolvent hres ξ
  have himH : (⟪H u, (u : 𝒦)⟫_ℂ).im = 0 := by
    rw [hH.isFormalAdjoint u u]; exact hH.isFormalAdjoint.im_inner_self_apply u
  have huu : ⟪(u : 𝒦), (u : 𝒦)⟫_ℂ = ((‖(u : 𝒦)‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  calc (⟪ξ, H.resolvent z ξ⟫_ℂ).im = (⟪z • (u : 𝒦) - H u, (u : 𝒦)⟫_ℂ).im := by rw [hξ]
    _ = -z.im * ‖(u : 𝒦)‖ ^ 2 := by
      rw [inner_sub_left, inner_smul_left, huu]
      simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, himH]; ring

/-- For a self-adjoint operator `H`, any nonzero vector `ξ ≠ 0`, and any nonreal `z : ℂ`, the
diagonal resolvent matrix element `⟪ξ, H.resolvent z ξ⟫_ℂ` is nonzero. -/
theorem inner_resolvent_self_ne_zero {H : 𝒦 →ₗ.[ℂ] 𝒦} (hH : IsSelfAdjoint H) {ξ : 𝒦}
    (hξ : ξ ≠ 0) {z : ℂ} (hz : z.im ≠ 0) : ⟪ξ, H.resolvent z ξ⟫_ℂ ≠ 0 := by
  have hres : z ∈ H.resolventSet := hH.mem_resolventSet_of_im_ne_zero hz
  have hu_ne : H.resolvent z ξ ≠ 0 := fun hu0 ↦ hξ <| by
    have hinv := smul_sub_apply_resolvent hres ξ
    have hdom0 : (⟨H.resolvent z ξ, resolvent_mem_domain hres ξ⟩ : H.domain) = 0 := Subtype.ext hu0
    rw [hdom0, H.map_zero, hu0, smul_zero, sub_zero] at hinv; exact hinv.symm
  intro h0
  have him := im_inner_resolvent_self hH ξ hz
  rw [h0, Complex.zero_im] at him
  exact mul_ne_zero (neg_ne_zero.mpr hz) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)) him.symm

/-- **Dissipativity identity for the Friedrichs self-energy.** For self-adjoint `K` and `z.im ≠ 0`,
`(friedrichsSelfEnergy h K z).im = -z.im * ‖K.resolvent z h‖ ^ 2`. -/
theorem im_friedrichsSelfEnergy {K : 𝒦 →ₗ.[ℂ] 𝒦} (hK : IsSelfAdjoint K) (h : 𝒦) {z : ℂ}
    (hz : z.im ≠ 0) : (friedrichsSelfEnergy h K z).im = -z.im * ‖K.resolvent z h‖ ^ 2 :=
  im_inner_resolvent_self hK h hz

/-- In the open upper half-plane `0 < z.im`, the Friedrichs self-energy of a self-adjoint operator
has nonpositive imaginary part. -/
theorem im_friedrichsSelfEnergy_nonpos_of_im_pos {K : 𝒦 →ₗ.[ℂ] 𝒦} (hK : IsSelfAdjoint K) (h : 𝒦)
    {z : ℂ} (hz : 0 < z.im) : (friedrichsSelfEnergy h K z).im ≤ 0 := by
  rw [im_friedrichsSelfEnergy hK h hz.ne']
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (sq_nonneg _)

/-- Off the real axis, the Feshbach–Schur denominator `(E₀ : ℂ) + friedrichsSelfEnergy h K z - z`
of a self-adjoint reservoir operator `K` never vanishes. -/
theorem friedrichsDenom_ne_zero {K : 𝒦 →ₗ.[ℂ] 𝒦} (hK : IsSelfAdjoint K) (E₀ : ℝ) (h : 𝒦)
    {z : ℂ} (hz : z.im ≠ 0) : (E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, zero_add,
    im_friedrichsSelfEnergy hK h hz, Complex.zero_im] at him
  exact mul_ne_zero (neg_ne_zero.mpr hz) (by positivity)
    (show -z.im * (1 + ‖K.resolvent z h‖ ^ 2) = 0 by linear_combination him)

end SelfEnergy

/-! ### 3. Exact $2 \times 2$ Feshbach–Schur Block Resolvent -/

section FeshbachResolvent

variable {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]

/-- Explicit bounded `2 × 2` Feshbach–Schur block resolvent operator on `WithLp 2 (ℂ × 𝒦)`. -/
def friedrichsBlockResolvent (E₀ : ℝ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦) (z : ℂ) :
    WithLp 2 (ℂ × 𝒦) →L[ℂ] WithLp 2 (ℂ × 𝒦) :=
  let ell : WithLp 2 (ℂ × 𝒦) →L[ℂ] ℂ :=
    (z - (E₀ : ℂ) - friedrichsSelfEnergy h K z)⁻¹ •
      (WithLp.fstL 2 ℂ ℂ 𝒦 + (innerSL ℂ h).comp ((K.resolvent z).comp (WithLp.sndL 2 ℂ ℂ 𝒦)))
  (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ 𝒦).symm.toContinuousLinearMap.comp
    (ell.prod ((K.resolvent z).comp (WithLp.sndL 2 ℂ ℂ 𝒦) +
      ContinuousLinearMap.smulRight ell (K.resolvent z h)))

theorem friedrichsBlockResolvent_def (E₀ : ℝ) (h : 𝒦) (K : 𝒦 →ₗ.[ℂ] 𝒦) (z : ℂ)
    (w : WithLp 2 (ℂ × 𝒦)) :
    friedrichsBlockResolvent E₀ h K z w = WithLp.toLp 2
      ((z - (E₀ : ℂ) - friedrichsSelfEnergy h K z)⁻¹ * (w.fst + ⟪h, K.resolvent z w.snd⟫_ℂ),
       K.resolvent z w.snd +
         ((z - (E₀ : ℂ) - friedrichsSelfEnergy h K z)⁻¹ *
           (w.fst + ⟪h, K.resolvent z w.snd⟫_ℂ)) • K.resolvent z h) := by
  simp [friedrichsBlockResolvent, smul_eq_mul, mul_add]

/-- **Feshbach–Schur `IsResolventAt` witness.** Whenever `z ∈ K.resolventSet` and
`(E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0`, `friedrichsBlockResolvent E₀ h K z` is the
two-sided continuous inverse of `z • I - friedrichsBlockOp E₀ h K`. -/
theorem isResolventAt_friedrichsBlockOp {E₀ : ℝ} {h : 𝒦} {K : 𝒦 →ₗ.[ℂ] 𝒦} {z : ℂ}
    (hz : z ∈ K.resolventSet) (hden : (E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0) :
    IsResolventAt (friedrichsBlockOp E₀ h K) z (friedrichsBlockResolvent E₀ h K z) := by
  have hδ : z - (E₀ : ℂ) - friedrichsSelfEnergy h K z ≠ 0 := fun h0 ↦
    hden (by linear_combination -h0)
  have hmem (w : WithLp 2 (ℂ × 𝒦)) :
      friedrichsBlockResolvent E₀ h K z w ∈ (friedrichsBlockOp E₀ h K).domain := by
    rw [mem_friedrichsBlockOp_domain_iff, friedrichsBlockResolvent_def, WithLp.toLp_snd]
    exact Submodule.add_mem _ (resolvent_mem_domain hz w.snd)
      (Submodule.smul_mem _ _ (resolvent_mem_domain hz h))
  refine ⟨hmem, fun w ↦ ?_, fun x ↦ ?_⟩
  · set c : ℂ := (z - (E₀ : ℂ) - friedrichsSelfEnergy h K z)⁻¹ *
      (w.fst + ⟪h, K.resolvent z w.snd⟫_ℂ)
    have hsnd : (friedrichsBlockResolvent E₀ h K z w).snd =
        K.resolvent z w.snd + c • K.resolvent z h := by
      rw [friedrichsBlockResolvent_def, WithLp.toLp_snd]
    have hK_app : K ⟨(friedrichsBlockResolvent E₀ h K z w).snd, hmem w⟩ =
        K ⟨K.resolvent z w.snd, resolvent_mem_domain hz w.snd⟩ +
          c • K ⟨K.resolvent z h, resolvent_mem_domain hz h⟩ := by
      have hsub : (⟨(friedrichsBlockResolvent E₀ h K z w).snd, hmem w⟩ : K.domain) =
          ⟨K.resolvent z w.snd, resolvent_mem_domain hz w.snd⟩ +
            c • ⟨K.resolvent z h, resolvent_mem_domain hz h⟩ := Subtype.ext hsnd
      rw [hsub, K.map_add, K.map_smul]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp only [WithLp.ofLp_fst, WithLp.sub_fst, WithLp.smul_fst, smul_eq_mul,
        friedrichsBlockOp_apply_fst, friedrichsBlockResolvent_def, WithLp.toLp_fst,
        WithLp.toLp_snd, inner_add_right, inner_smul_right, ← friedrichsSelfEnergy_def]
      calc z * c - ((E₀ : ℂ) * c + (⟪h, K.resolvent z w.snd⟫_ℂ + c * friedrichsSelfEnergy h K z))
          = (z - (E₀ : ℂ) - friedrichsSelfEnergy h K z) * c - ⟪h, K.resolvent z w.snd⟫_ℂ := by ring
        _ = w.fst := by
              dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul, add_sub_cancel_right]
    · simp only [WithLp.ofLp_snd, WithLp.sub_snd, WithLp.smul_snd, friedrichsBlockOp_apply_snd]
      have hfst : (friedrichsBlockResolvent E₀ h K z w).fst = c := by
        rw [friedrichsBlockResolvent_def, WithLp.toLp_fst]
      rw [hK_app, hsnd, hfst]
      calc z • (K.resolvent z w.snd + c • K.resolvent z h) -
              (c • h + (K ⟨K.resolvent z w.snd, resolvent_mem_domain hz w.snd⟩ +
                c • K ⟨K.resolvent z h, resolvent_mem_domain hz h⟩))
          = (z • K.resolvent z w.snd - K ⟨K.resolvent z w.snd, resolvent_mem_domain hz w.snd⟩) +
              c • (z • K.resolvent z h - K ⟨K.resolvent z h, resolvent_mem_domain hz h⟩ - h) := by
                rw [smul_add, smul_comm z c, smul_sub, smul_sub]; abel
        _ = w.snd := by
              rw [smul_sub_apply_resolvent hz w.snd, smul_sub_apply_resolvent hz h, sub_self,
                smul_zero, add_zero]
  · set u : K.domain := ⟨(x : WithLp 2 (ℂ × 𝒦)).snd, x.2⟩
    have hRu : K.resolvent z ((z • (x : WithLp 2 (ℂ × 𝒦)) - friedrichsBlockOp E₀ h K x).snd) =
        (u : 𝒦) - (x : WithLp 2 (ℂ × 𝒦)).fst • K.resolvent z h := by
      have h2 : (z • (x : WithLp 2 (ℂ × 𝒦)) - friedrichsBlockOp E₀ h K x).snd =
          (z • (u : 𝒦) - K u) - (x : WithLp 2 (ℂ × 𝒦)).fst • h := by
        simp only [WithLp.sub_snd, WithLp.smul_snd, friedrichsBlockOp_apply_snd, u]; abel
      rw [h2, ContinuousLinearMap.map_sub, resolvent_smul_sub_apply hz u,
        ContinuousLinearMap.map_smul]
    have hc : (z - (E₀ : ℂ) - friedrichsSelfEnergy h K z)⁻¹ *
        ((z • (x : WithLp 2 (ℂ × 𝒦)) - friedrichsBlockOp E₀ h K x).fst +
          ⟪h, K.resolvent z ((z • (x : WithLp 2 (ℂ × 𝒦)) - friedrichsBlockOp E₀ h K x).snd)⟫_ℂ) =
        (x : WithLp 2 (ℂ × 𝒦)).fst := by
      rw [hRu]
      simp only [WithLp.sub_fst, WithLp.smul_fst, smul_eq_mul, friedrichsBlockOp_apply_fst,
        inner_sub_right, inner_smul_right, ← friedrichsSelfEnergy_def, u]
      have hnum : z * (x : WithLp 2 (ℂ × 𝒦)).fst -
          ((E₀ : ℂ) * (x : WithLp 2 (ℂ × 𝒦)).fst + ⟪h, (x : WithLp 2 (ℂ × 𝒦)).snd⟫_ℂ) +
          (⟪h, (x : WithLp 2 (ℂ × 𝒦)).snd⟫_ℂ -
            (x : WithLp 2 (ℂ × 𝒦)).fst * friedrichsSelfEnergy h K z) =
          (z - (E₀ : ℂ) - friedrichsSelfEnergy h K z) * (x : WithLp 2 (ℂ × 𝒦)).fst := by ring
      rw [hnum, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simpa only [WithLp.ofLp_fst, friedrichsBlockResolvent_def, WithLp.toLp_fst] using hc
    · simp only [WithLp.ofLp_snd, friedrichsBlockResolvent_def]; rw [hc, hRu, sub_add_cancel]

/-- **Feshbach–Schur resolvent membership.** If `z ∈ K.resolventSet` and
`(E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0`, then `z` lies in the resolvent set of
`friedrichsBlockOp E₀ h K`. -/
theorem mem_resolventSet_friedrichsBlockOp {E₀ : ℝ} {h : 𝒦} {K : 𝒦 →ₗ.[ℂ] 𝒦} {z : ℂ}
    (hz : z ∈ K.resolventSet) (hden : (E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0) :
    z ∈ (friedrichsBlockOp E₀ h K).resolventSet :=
  (isResolventAt_friedrichsBlockOp hz hden).mem_resolventSet

/-- Exact equality between `(friedrichsBlockOp E₀ h K).resolvent z` and
`friedrichsBlockResolvent E₀ h K z`. -/
theorem resolvent_friedrichsBlockOp_eq {E₀ : ℝ} {h : 𝒦} {K : 𝒦 →ₗ.[ℂ] 𝒦} {z : ℂ}
    (hz : z ∈ K.resolventSet) (hden : (E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0) :
    (friedrichsBlockOp E₀ h K).resolvent z = friedrichsBlockResolvent E₀ h K z :=
  resolvent_eq_of_isResolventAt (isResolventAt_friedrichsBlockOp hz hden)

/-- First coordinate of the Feshbach–Schur block resolvent applied to `WithLp.toLp 2 (d, χ)`. -/
theorem resolvent_friedrichsBlockOp_apply_fst {E₀ : ℝ} {h : 𝒦} {K : 𝒦 →ₗ.[ℂ] 𝒦} {z : ℂ}
    (hz : z ∈ K.resolventSet) (hden : (E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0)
    (d : ℂ) (χ : 𝒦) :
    ((friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 (d, χ))).fst =
      (z - (E₀ : ℂ) - friedrichsSelfEnergy h K z)⁻¹ * (d + ⟪h, K.resolvent z χ⟫_ℂ) := by
  rw [resolvent_friedrichsBlockOp_eq hz hden, friedrichsBlockResolvent_def]; simp

/-- Second coordinate of the Feshbach–Schur block resolvent applied to `WithLp.toLp 2 (d, χ)`. -/
theorem resolvent_friedrichsBlockOp_apply_snd {E₀ : ℝ} {h : 𝒦} {K : 𝒦 →ₗ.[ℂ] 𝒦} {z : ℂ}
    (hz : z ∈ K.resolventSet) (hden : (E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0)
    (d : ℂ) (χ : 𝒦) :
    ((friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 (d, χ))).snd =
      K.resolvent z χ +
        ((z - (E₀ : ℂ) - friedrichsSelfEnergy h K z)⁻¹ *
          (d + ⟪h, K.resolvent z χ⟫_ℂ)) • K.resolvent z h := by
  rw [resolvent_friedrichsBlockOp_eq hz hden, friedrichsBlockResolvent_def]; simp

/-- Vacuum/reference matrix element of the negated resolvent `-(H - z)⁻¹ = R_H(z)` negated:
`⟪Ψ₀, -(R_H(z) Ψ₀)⟫_ℂ = ((E₀ : ℂ) + friedrichsSelfEnergy h K z - z)⁻¹` for `Ψ₀ = (1, 0)`. -/
theorem inner_vacuum_neg_resolvent_friedrichsBlockOp {E₀ : ℝ} {h : 𝒦} {K : 𝒦 →ₗ.[ℂ] 𝒦} {z : ℂ}
    (hz : z ∈ K.resolventSet) (hden : (E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0) :
    ⟪WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦)),
      -((friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦))))⟫_ℂ =
      ((E₀ : ℂ) + friedrichsSelfEnergy h K z - z)⁻¹ := by
  rw [inner_neg_right, WithLp.prod_inner_apply]
  change -(⟪(1 : ℂ), ((friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 (1, 0))).fst⟫_ℂ +
      ⟪(0 : 𝒦), ((friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 (1, 0))).snd⟫_ℂ) = _
  rw [inner_zero_left, add_zero, RCLike.inner_apply, map_one, mul_one,
    resolvent_friedrichsBlockOp_apply_fst hz hden 1 0, _root_.map_zero, inner_zero_right, add_zero,
    mul_one, ← inv_neg]
  congr 1; ring

/-- Vacuum/reference matrix element `⟪Ψ₀, R_H(z) Ψ₀⟫_ℂ = (z - (E₀ : ℂ) - Σ(z))⁻¹`. -/
theorem inner_vacuum_resolvent_friedrichsBlockOp {E₀ : ℝ} {h : 𝒦} {K : 𝒦 →ₗ.[ℂ] 𝒦} {z : ℂ}
    (hz : z ∈ K.resolventSet) (hden : (E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0) :
    ⟪WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦)),
      (friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦)))⟫_ℂ =
      (z - (E₀ : ℂ) - friedrichsSelfEnergy h K z)⁻¹ := by
  rw [WithLp.prod_inner_apply]
  change ⟪(1 : ℂ), ((friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 (1, 0))).fst⟫_ℂ +
      ⟪(0 : 𝒦), ((friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 (1, 0))).snd⟫_ℂ = _
  rw [inner_zero_left, add_zero, RCLike.inner_apply, map_one, mul_one,
    resolvent_friedrichsBlockOp_apply_fst hz hden 1 0, _root_.map_zero, inner_zero_right, add_zero,
    mul_one]

/-- Algebraic Feshbach–Schur inversion recovering `friedrichsSelfEnergy h K z` from the vacuum
matrix element of the full resolvent. -/
theorem friedrichsSelfEnergy_eq_inv_inner_neg_resolvent_add {E₀ : ℝ} {h : 𝒦} {K : 𝒦 →ₗ.[ℂ] 𝒦}
    {z : ℂ} (hz : z ∈ K.resolventSet) (hden : (E₀ : ℂ) + friedrichsSelfEnergy h K z - z ≠ 0) :
    friedrichsSelfEnergy h K z =
      (⟪WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦)),
        -((friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦))))⟫_ℂ)⁻¹ +
        z - (E₀ : ℂ) := by
  rw [inner_vacuum_neg_resolvent_friedrichsBlockOp hz hden, inv_inv]; ring

section SelfAdjointFeshbach

variable [CompleteSpace 𝒦]

/-- Unconditional off-real Feshbach–Schur resolvent membership for self-adjoint `K`. -/
theorem mem_resolventSet_friedrichsBlockOp_of_im_ne_zero {K : 𝒦 →ₗ.[ℂ] 𝒦} (hK : IsSelfAdjoint K)
    (E₀ : ℝ) (h : 𝒦) {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ (friedrichsBlockOp E₀ h K).resolventSet :=
  mem_resolventSet_friedrichsBlockOp (hK.mem_resolventSet_of_im_ne_zero hz)
    (friedrichsDenom_ne_zero hK E₀ h hz)

/-- Unconditional off-real vacuum matrix element of `-(H.resolvent z)` for self-adjoint `K`. -/
theorem inner_vacuum_neg_resolvent_friedrichsBlockOp_of_im_ne_zero {K : 𝒦 →ₗ.[ℂ] 𝒦}
    (hK : IsSelfAdjoint K) (E₀ : ℝ) (h : 𝒦) {z : ℂ} (hz : z.im ≠ 0) :
    ⟪WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦)),
      -((friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦))))⟫_ℂ =
      ((E₀ : ℂ) + friedrichsSelfEnergy h K z - z)⁻¹ :=
  inner_vacuum_neg_resolvent_friedrichsBlockOp (hK.mem_resolventSet_of_im_ne_zero hz)
    (friedrichsDenom_ne_zero hK E₀ h hz)

/-- Unconditional off-real vacuum matrix element of `H.resolvent z` for self-adjoint `K`. -/
theorem inner_vacuum_resolvent_friedrichsBlockOp_of_im_ne_zero {K : 𝒦 →ₗ.[ℂ] 𝒦}
    (hK : IsSelfAdjoint K) (E₀ : ℝ) (h : 𝒦) {z : ℂ} (hz : z.im ≠ 0) :
    ⟪WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦)),
      (friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦)))⟫_ℂ =
      (z - (E₀ : ℂ) - friedrichsSelfEnergy h K z)⁻¹ :=
  inner_vacuum_resolvent_friedrichsBlockOp (hK.mem_resolventSet_of_im_ne_zero hz)
    (friedrichsDenom_ne_zero hK E₀ h hz)

/-- Unconditional off-real Feshbach–Schur self-energy inversion for self-adjoint `K`. -/
theorem friedrichsSelfEnergy_eq_inv_inner_neg_resolvent_add_of_im_ne_zero {K : 𝒦 →ₗ.[ℂ] 𝒦}
    (hK : IsSelfAdjoint K) (E₀ : ℝ) (h : 𝒦) {z : ℂ} (hz : z.im ≠ 0) :
    friedrichsSelfEnergy h K z =
      (⟪WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦)),
        -((friedrichsBlockOp E₀ h K).resolvent z (WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦))))⟫_ℂ)⁻¹ +
        z - (E₀ : ℂ) :=
  friedrichsSelfEnergy_eq_inv_inner_neg_resolvent_add (hK.mem_resolventSet_of_im_ne_zero hz)
    (friedrichsDenom_ne_zero hK E₀ h hz)

end SelfAdjointFeshbach

end FeshbachResolvent

/-! ### 4. Intrinsic Rank-One Orthogonal Compression and Cutoff Renormalization -/

section UnitaryConjResolvent

variable {𝕜 H H' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-- Unitary conjugation transports `IsResolventAt` witnesses. -/
theorem IsResolventAt.unitaryConj (U : H ≃ₗᵢ[𝕜] H') {A : H →ₗ.[𝕜] H} {z : 𝕜} {R : H →L[𝕜] H}
    (hR : IsResolventAt A z R) :
    IsResolventAt (LinearPMap.unitaryConj U A) z
      (U.toLinearIsometry.toContinuousLinearMap.comp
        (R.comp U.symm.toLinearIsometry.toContinuousLinearMap)) where
  mem_domain y := by rw [mem_unitaryConj_domain_iff]; simpa using hR.mem_domain (U.symm y)
  smul_sub_apply y := by
    set S : H' →L[𝕜] H' := U.toLinearIsometry.toContinuousLinearMap.comp
      (R.comp U.symm.toLinearIsometry.toContinuousLinearMap)
    have hSy : S y = U (R (U.symm y)) := rfl
    have hmem_y : U.symm (S y) ∈ A.domain := by
      rw [hSy, U.symm_apply_apply]; exact hR.mem_domain (U.symm y)
    have hsub : (⟨U.symm (S y), hmem_y⟩ : A.domain) = ⟨R (U.symm y), hR.mem_domain (U.symm y)⟩ :=
      Subtype.ext (show U.symm (S y) = R (U.symm y) by rw [hSy, U.symm_apply_apply])
    rw [unitaryConj_apply, hsub, hSy, ← U.map_smul, ← U.map_sub, hR.smul_sub_apply,
      U.apply_symm_apply]
  apply_smul_sub x := by
    set u : A.domain := ⟨U.symm (x : H'), (mem_unitaryConj_domain_iff (U := U) (A := A)).mp x.2⟩
    change U (R (U.symm (z • (x : H') - LinearPMap.unitaryConj U A x))) = (x : H')
    rw [unitaryConj_apply, U.symm.map_sub, U.symm.map_smul, U.symm_apply_apply]
    change U (R (z • (u : H) - A u)) = (x : H')
    rw [hR.apply_smul_sub u, U.apply_symm_apply]

@[simp, grind =] theorem mem_unitaryConj_resolventSet_iff (U : H ≃ₗᵢ[𝕜] H') (A : H →ₗ.[𝕜] H)
    (z : 𝕜) : z ∈ (LinearPMap.unitaryConj U A).resolventSet ↔ z ∈ A.resolventSet := by
  rw [mem_resolventSet_iff, mem_resolventSet_iff]
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨R, hR⟩ ↦ ⟨_, hR.unitaryConj U⟩⟩
  have hsymm := hR.unitaryConj U.symm
  rw [show LinearPMap.unitaryConj U.symm (LinearPMap.unitaryConj U A) = A by
    refine LinearPMap.ext (by ext x; simp) fun x _ _ ↦ by simp] at hsymm
  exact ⟨_, hsymm⟩

/-- Unitary conjugation intertwines resolvents at every resolvent point. -/
theorem resolvent_unitaryConj_apply (U : H ≃ₗᵢ[𝕜] H') {A : H →ₗ.[𝕜] H} {z : 𝕜}
    (hz : z ∈ A.resolventSet) (y : H') :
    (LinearPMap.unitaryConj U A).resolvent z y = U (A.resolvent z (U.symm y)) := by
  rw [resolvent_eq_of_isResolventAt ((isResolventAt_resolvent hz).unitaryConj U)]; rfl

end UnitaryConjResolvent

section OrthogonalCompressionDefs

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- The intrinsic rank-one orthogonal compression of `H : ℋ →ₗ.[ℂ] ℋ` to `(ℂ ∙ (Ψ : ℋ))ᗮ` along
a domain vector `Ψ : H.domain`, with domain `{φ : (ℂ ∙ (Ψ : ℋ))ᗮ | (φ : ℋ) ∈ H.domain}` and action
`φ ↦ P_⊥ (H φ)`. -/
def orthogonalCompression (H : ℋ →ₗ.[ℂ] ℋ) (Ψ : H.domain) :
    (ℂ ∙ (Ψ : ℋ))ᗮ →ₗ.[ℂ] (ℂ ∙ (Ψ : ℋ))ᗮ where
  domain := H.domain.comap (ℂ ∙ (Ψ : ℋ))ᗮ.subtype
  toFun := (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto.toLinearMap.comp
    (H.toFun.comp
      (((ℂ ∙ (Ψ : ℋ))ᗮ.subtype.comp (H.domain.comap (ℂ ∙ (Ψ : ℋ))ᗮ.subtype).subtype).codRestrict
        H.domain fun φ ↦ φ.2))

theorem orthogonalCompression_def (H : ℋ →ₗ.[ℂ] ℋ) (Ψ : H.domain)
    (φ : (H.orthogonalCompression Ψ).domain) :
    H.orthogonalCompression Ψ φ =
      (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (H ⟨((φ : (ℂ ∙ (Ψ : ℋ))ᗮ) : ℋ), φ.2⟩) := rfl

@[simp, grind =] theorem mem_orthogonalCompression_domain_iff (H : ℋ →ₗ.[ℂ] ℋ) (Ψ : H.domain)
    (φ : (ℂ ∙ (Ψ : ℋ))ᗮ) : φ ∈ (H.orthogonalCompression Ψ).domain ↔ (φ : ℋ) ∈ H.domain := Iff.rfl

@[simp, grind =] theorem orthogonalCompression_apply (H : ℋ →ₗ.[ℂ] ℋ) (Ψ : H.domain)
    (φ : (H.orthogonalCompression Ψ).domain) :
    H.orthogonalCompression Ψ φ =
      (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (H ⟨((φ : (ℂ ∙ (Ψ : ℋ))ᗮ) : ℋ), φ.2⟩) := rfl

@[simp, grind =] theorem coe_orthogonalCompression_apply (H : ℋ →ₗ.[ℂ] ℋ) (Ψ : H.domain)
    (φ : (H.orthogonalCompression Ψ).domain) :
    ((H.orthogonalCompression Ψ φ : (ℂ ∙ (Ψ : ℋ))ᗮ) : ℋ) =
      Submodule.starProjection (ℂ ∙ (Ψ : ℋ))ᗮ (H ⟨((φ : (ℂ ∙ (Ψ : ℋ))ᗮ) : ℋ), φ.2⟩) := rfl

/-- For a unit vector `Ψ : ℋ` (`‖Ψ‖ = 1`), the orthogonal projection onto `(ℂ ∙ Ψ)ᗮ` acts by
`x ↦ x - ⟪Ψ, x⟫_ℂ • Ψ`. -/
theorem starProjection_orthogonal_span_singleton_of_norm_eq_one {Ψ : ℋ} (hΨ : ‖Ψ‖ = 1) (x : ℋ) :
    Submodule.starProjection (ℂ ∙ Ψ)ᗮ x = x - ⟪Ψ, x⟫_ℂ • Ψ := by
  rw [Submodule.starProjection_orthogonal_val]; congr 1
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.mem_span_singleton.mpr ⟨⟪Ψ, x⟫_ℂ, rfl⟩) ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hΨ]; simp

/-- Canonical unitary splitting `ℋ ≃ₗᵢ[ℂ] WithLp 2 (ℂ × (ℂ ∙ Ψ)ᗮ)` associated with a unit vector
`Ψ : ℋ` (`‖Ψ‖ = 1`), mapping `x` to `(⟪Ψ, x⟫_ℂ, P_⊥ x)` with inverse `(c, φ) ↦ c • Ψ + φ`. -/
def unitaryEquivOrthogonalCompl (Ψ : ℋ) (hΨ : ‖Ψ‖ = 1) :
    ℋ ≃ₗᵢ[ℂ] WithLp 2 (ℂ × (ℂ ∙ Ψ)ᗮ) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (⟪Ψ, x⟫_ℂ, (ℂ ∙ Ψ)ᗮ.orthogonalProjectionOnto x)
      map_add' := fun x y ↦ by
        refine WithLp.ofLp_injective 2 (Prod.ext (inner_add_right Ψ x y) ?_)
        exact _root_.map_add (ℂ ∙ Ψ)ᗮ.orthogonalProjectionOnto x y
      map_smul' := fun c x ↦ by
        refine WithLp.ofLp_injective 2 (Prod.ext (inner_smul_right Ψ x c) ?_)
        exact _root_.map_smul (ℂ ∙ Ψ)ᗮ.orthogonalProjectionOnto c x
      invFun := fun p ↦ p.fst • Ψ + (p.snd : ℋ)
      left_inv := fun x ↦ by
        change ⟪Ψ, x⟫_ℂ • Ψ + Submodule.starProjection (ℂ ∙ Ψ)ᗮ x = x
        rw [starProjection_orthogonal_span_singleton_of_norm_eq_one hΨ, add_sub_cancel]
      right_inv := fun p ↦ by
        have hp0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.snd.2
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · simp [WithLp.ofLp_fst, inner_add_right, inner_smul_right,
            inner_self_eq_norm_sq_to_K, hΨ, hp0]
        · apply Subtype.ext
          change Submodule.starProjection (ℂ ∙ Ψ)ᗮ (p.fst • Ψ + (p.snd : ℋ)) = (p.snd : ℋ)
          rw [starProjection_orthogonal_span_singleton_of_norm_eq_one hΨ, inner_add_right,
            inner_smul_right, inner_self_eq_norm_sq_to_K, hΨ, hp0]; simp }
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖⟪Ψ, x⟫_ℂ‖ ^ 2 + ‖Submodule.starProjection (ℂ ∙ Ψ)ᗮ x‖ ^ 2 = ‖x‖ ^ 2
    have horth : ⟪⟪Ψ, x⟫_ℂ • Ψ, Submodule.starProjection (ℂ ∙ Ψ)ᗮ x⟫_ℂ = 0 := by
      rw [inner_smul_left]
      exact mul_eq_zero_of_right _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (Submodule.starProjection_apply_mem (ℂ ∙ Ψ)ᗮ x))
    have hx : x = ⟪Ψ, x⟫_ℂ • Ψ + Submodule.starProjection (ℂ ∙ Ψ)ᗮ x := by
      rw [starProjection_orthogonal_span_singleton_of_norm_eq_one hΨ, add_sub_cancel]
    conv_rhs =>
      rw [hx, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
        norm_smul, hΨ, mul_one]

theorem unitaryEquivOrthogonalCompl_def (Ψ : ℋ) (hΨ : ‖Ψ‖ = 1) (x : ℋ) :
    unitaryEquivOrthogonalCompl Ψ hΨ x =
      WithLp.toLp 2 (⟪Ψ, x⟫_ℂ, (ℂ ∙ Ψ)ᗮ.orthogonalProjectionOnto x) := rfl

@[simp, grind =] theorem unitaryEquivOrthogonalCompl_apply_fst (Ψ : ℋ) (hΨ : ‖Ψ‖ = 1) (x : ℋ) :
    (unitaryEquivOrthogonalCompl Ψ hΨ x).fst = ⟪Ψ, x⟫_ℂ := rfl

@[simp, grind =] theorem unitaryEquivOrthogonalCompl_apply_snd (Ψ : ℋ) (hΨ : ‖Ψ‖ = 1) (x : ℋ) :
    (unitaryEquivOrthogonalCompl Ψ hΨ x).snd = (ℂ ∙ Ψ)ᗮ.orthogonalProjectionOnto x := rfl

@[simp, grind =] theorem coe_unitaryEquivOrthogonalCompl_apply_snd (Ψ : ℋ) (hΨ : ‖Ψ‖ = 1)
    (x : ℋ) :
    (((unitaryEquivOrthogonalCompl Ψ hΨ x).snd : (ℂ ∙ Ψ)ᗮ) : ℋ) =
      Submodule.starProjection (ℂ ∙ Ψ)ᗮ x := rfl

@[simp, grind =] theorem unitaryEquivOrthogonalCompl_symm_apply (Ψ : ℋ) (hΨ : ‖Ψ‖ = 1)
    (p : WithLp 2 (ℂ × (ℂ ∙ Ψ)ᗮ)) :
    (unitaryEquivOrthogonalCompl Ψ hΨ).symm p = p.fst • Ψ + (p.snd : ℋ) := rfl

@[simp, grind =] theorem unitaryEquivOrthogonalCompl_self (Ψ : ℋ) (hΨ : ‖Ψ‖ = 1) :
    unitaryEquivOrthogonalCompl Ψ hΨ Ψ = WithLp.toLp 2 ((1 : ℂ), (0 : (ℂ ∙ Ψ)ᗮ)) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [WithLp.ofLp_fst, inner_self_eq_norm_sq_to_K, hΨ]
  · apply Subtype.ext
    change Submodule.starProjection (ℂ ∙ Ψ)ᗮ Ψ = 0
    rw [starProjection_orthogonal_span_singleton_of_norm_eq_one hΨ, inner_self_eq_norm_sq_to_K,
      hΨ]; simp

/-- **Unitary intertwining with a Friedrichs block operator.** Every formally self-adjoint operator
`H : ℋ →ₗ.[ℂ] ℋ` and normalized vector `Ψ : H.domain` (`‖(Ψ : ℋ)‖ = 1`) is unitarily intertwined
via `unitaryEquivOrthogonalCompl (Ψ : ℋ) hΨ` with the Friedrichs block operator of bare energy
`(⟪(Ψ : ℋ), H Ψ⟫_ℂ).re`, coupling `(ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (H Ψ)`, and reservoir
operator `H.orthogonalCompression Ψ`. -/
theorem unitaryConj_unitaryEquivOrthogonalCompl_eq_friedrichsBlockOp {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : H.IsFormalAdjoint H) (Ψ : H.domain) (hΨ : ‖(Ψ : ℋ)‖ = 1) :
    LinearPMap.unitaryConj (unitaryEquivOrthogonalCompl (Ψ : ℋ) hΨ) H =
      friedrichsBlockOp (⟪(Ψ : ℋ), H Ψ⟫_ℂ).re
        ((ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (H Ψ)) (H.orthogonalCompression Ψ) := by
  set U := unitaryEquivOrthogonalCompl (Ψ : ℋ) hΨ
  have hdom : (LinearPMap.unitaryConj U H).domain =
      (friedrichsBlockOp (⟪(Ψ : ℋ), H Ψ⟫_ℂ).re
        ((ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (H Ψ)) (H.orthogonalCompression Ψ)).domain := by
    ext p
    rw [mem_unitaryConj_domain_iff, unitaryEquivOrthogonalCompl_symm_apply,
      mem_friedrichsBlockOp_domain_iff, mem_orthogonalCompression_domain_iff]
    exact H.domain.add_mem_iff_right (H.domain.smul_mem p.fst Ψ.2)
  refine LinearPMap.ext hdom fun p hp hp' ↦ ?_
  have hpU : U.symm p ∈ H.domain := (mem_unitaryConj_domain_iff (U := U) (A := H)).mp hp
  have hpH : (p.snd : ℋ) ∈ H.domain := hp'
  have hHp : H ⟨U.symm p, hpU⟩ = p.fst • H Ψ + H ⟨(p.snd : ℋ), hpH⟩ := by
    have hsub : (⟨U.symm p, hpU⟩ : H.domain) = p.fst • Ψ + ⟨(p.snd : ℋ), hpH⟩ :=
      Subtype.ext (by simp [U])
    rw [hsub, H.map_add, H.map_smul]
  have him0 : (⟪(Ψ : ℋ), H Ψ⟫_ℂ).im = 0 := hH.im_inner_self_apply Ψ
  have hE₀ : ((⟪(Ψ : ℋ), H Ψ⟫_ℂ).re : ℂ) = ⟪(Ψ : ℋ), H Ψ⟫_ℂ :=
    Complex.ext (by simp) (by simpa using him0.symm)
  have hp0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.snd.2
  have hproj_inner :
      ⟪(ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (H Ψ), p.snd⟫_ℂ =
        ⟪(Ψ : ℋ), H ⟨(p.snd : ℋ), hpH⟩⟫_ℂ := by
    change ⟪Submodule.starProjection (ℂ ∙ (Ψ : ℋ))ᗮ (H Ψ), (p.snd : ℋ)⟫_ℂ = _
    rw [starProjection_orthogonal_span_singleton_of_norm_eq_one hΨ, inner_sub_left,
      inner_smul_left, hp0, mul_zero, sub_zero, hH Ψ ⟨(p.snd : ℋ), hpH⟩]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · rw [unitaryConj_apply, hHp]
    simp only [WithLp.ofLp_fst, U, unitaryEquivOrthogonalCompl_apply_fst, inner_add_right,
      inner_smul_right, friedrichsBlockOp_apply_fst, hE₀, hproj_inner]; ring
  · rw [unitaryConj_apply, hHp]
    simp only [WithLp.ofLp_snd, U, _root_.map_add, _root_.map_smul, WithLp.add_snd, WithLp.smul_snd,
      unitaryEquivOrthogonalCompl_apply_snd, friedrichsBlockOp_apply_snd,
      orthogonalCompression_apply]

end OrthogonalCompressionDefs

section OrthogonalCompressionSelfAdjoint

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- **Automatic self-adjointness of rank-one orthogonal compressions.** For any self-adjoint
operator `H : ℋ →ₗ.[ℂ] ℋ` and any unit vector `Ψ : H.domain` (`‖(Ψ : ℋ)‖ = 1`), the orthogonal
compression `H.orthogonalCompression Ψ` on `(ℂ ∙ (Ψ : ℋ))ᗮ` is self-adjoint. -/
theorem isSelfAdjoint_orthogonalCompression {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (Ψ : H.domain) (hΨ : ‖(Ψ : ℋ)‖ = 1) : IsSelfAdjoint (H.orthogonalCompression Ψ) := by
  have hconj := isSelfAdjoint_unitaryConj (U := unitaryEquivOrthogonalCompl (Ψ : ℋ) hΨ) hH
  rwa [unitaryConj_unitaryEquivOrthogonalCompl_eq_friedrichsBlockOp hH.isFormalAdjoint Ψ hΨ,
    isSelfAdjoint_friedrichsBlockOp_iff] at hconj

/-- **Intrinsic Feshbach–Schur resolvent formula along a unit domain vector.** For any self-adjoint
`H : ℋ →ₗ.[ℂ] ℋ`, unit `Ψ : H.domain` (`‖(Ψ : ℋ)‖ = 1`), and nonreal `z : ℂ`,
`⟪(Ψ : ℋ), -(H.resolvent z (Ψ : ℋ))⟫_ℂ` equals the reciprocal of
`⟪(Ψ : ℋ), H Ψ⟫_ℂ + friedrichsSelfEnergy (P_⊥ (H Ψ)) (H.orthogonalCompression Ψ) z - z`. -/
theorem inner_neg_resolvent_eq_inv_orthogonalCompression {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (Ψ : H.domain) (hΨ : ‖(Ψ : ℋ)‖ = 1) {z : ℂ} (hz : z.im ≠ 0) :
    ⟪(Ψ : ℋ), -(H.resolvent z (Ψ : ℋ))⟫_ℂ =
      (⟪(Ψ : ℋ), H Ψ⟫_ℂ +
        friedrichsSelfEnergy ((ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (H Ψ))
          (H.orthogonalCompression Ψ) z - z)⁻¹ := by
  set U := unitaryEquivOrthogonalCompl (Ψ : ℋ) hΨ
  have hres : z ∈ H.resolventSet := hH.mem_resolventSet_of_im_ne_zero hz
  have hUΨ : U (Ψ : ℋ) = WithLp.toLp 2 ((1 : ℂ), (0 : (ℂ ∙ (Ψ : ℋ))ᗮ)) :=
    unitaryEquivOrthogonalCompl_self (Ψ : ℋ) hΨ
  have hinner : ⟪(Ψ : ℋ), -(H.resolvent z (Ψ : ℋ))⟫_ℂ =
      ⟪WithLp.toLp 2 ((1 : ℂ), (0 : (ℂ ∙ (Ψ : ℋ))ᗮ)),
        -((LinearPMap.unitaryConj U H).resolvent z
          (WithLp.toLp 2 ((1 : ℂ), (0 : (ℂ ∙ (Ψ : ℋ))ᗮ))))⟫_ℂ := by
    rw [← U.inner_map_map (Ψ : ℋ) (-(H.resolvent z (Ψ : ℋ))), _root_.map_neg U, hUΨ,
      resolvent_unitaryConj_apply U hres, ← hUΨ, U.symm_apply_apply]
  have him0 : (⟪(Ψ : ℋ), H Ψ⟫_ℂ).im = 0 := hH.isFormalAdjoint.im_inner_self_apply Ψ
  have hE₀ : ((⟪(Ψ : ℋ), H Ψ⟫_ℂ).re : ℂ) = ⟪(Ψ : ℋ), H Ψ⟫_ℂ :=
    Complex.ext (by simp) (by simpa using him0.symm)
  rw [hinner, unitaryConj_unitaryEquivOrthogonalCompl_eq_friedrichsBlockOp hH.isFormalAdjoint Ψ hΨ,
    inner_vacuum_neg_resolvent_friedrichsBlockOp_of_im_ne_zero
      (isSelfAdjoint_orthogonalCompression hH Ψ hΨ) _ _ hz, hE₀]

/-- Non-negated resolvent matrix element along a unit domain vector `Ψ : H.domain`. -/
theorem inner_resolvent_eq_inv_orthogonalCompression {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (Ψ : H.domain) (hΨ : ‖(Ψ : ℋ)‖ = 1) {z : ℂ} (hz : z.im ≠ 0) :
    ⟪(Ψ : ℋ), H.resolvent z (Ψ : ℋ)⟫_ℂ =
      (z - ⟪(Ψ : ℋ), H Ψ⟫_ℂ -
        friedrichsSelfEnergy ((ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (H Ψ))
          (H.orthogonalCompression Ψ) z)⁻¹ := by
  have h := congrArg Neg.neg (inner_neg_resolvent_eq_inv_orthogonalCompression hH Ψ hΨ hz)
  rw [inner_neg_right, neg_neg, neg_inv] at h
  rw [h]; congr 1; ring

/-- **Ultraviolet cutoff renormalization of dressed self-energies.** Let `H_n` be a family of
self-adjoint operators on `ℋ`, `H` a limiting self-adjoint operator, and `ψ : ℋ` a unit vector
(`‖ψ‖ = 1`) belonging to `(H_n n).domain` via `Ψ_n n` (`(Ψ_n n : ℋ) = ψ`), without requiring
`ψ ∈ H.domain`. If `(H_n n).resolvent z ψ → H.resolvent z ψ` along `l` at a nonreal `z`, then the
dressed self-energies `⟪ψ, H_n n (Ψ_n n)⟫_ℂ + Σ_n(z)` converge to
`(⟪ψ, -(H.resolvent z ψ)⟫_ℂ)⁻¹ + z`. -/
theorem tendsto_dressedSelfEnergy_of_tendsto_resolvent {ι : Type*} {l : Filter ι}
    {H_n : ι → ℋ →ₗ.[ℂ] ℋ} (hH_n : ∀ n, IsSelfAdjoint (H_n n))
    {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {ψ : ℋ} (hψ : ‖ψ‖ = 1) (Ψ_n : ∀ n, (H_n n).domain) (hΨ_n : ∀ n, (Ψ_n n : ℋ) = ψ)
    {z : ℂ} (hz : z.im ≠ 0)
    (hconv : Tendsto (fun n ↦ (H_n n).resolvent z ψ) l (𝓝 (H.resolvent z ψ))) :
    Tendsto
      (fun n ↦ ⟪(Ψ_n n : ℋ), H_n n (Ψ_n n)⟫_ℂ +
        friedrichsSelfEnergy ((ℂ ∙ (Ψ_n n : ℋ))ᗮ.orthogonalProjectionOnto (H_n n (Ψ_n n)))
          ((H_n n).orthogonalCompression (Ψ_n n)) z)
      l (𝓝 ((⟪ψ, -(H.resolvent z ψ)⟫_ℂ)⁻¹ + z)) := by
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by simp [h0] at hψ
  have hlim_ne : ⟪ψ, -(H.resolvent z ψ)⟫_ℂ ≠ 0 := by
    rw [inner_neg_right]; exact neg_ne_zero.mpr (inner_resolvent_self_ne_zero hH hψ_ne hz)
  have hpoint (n : ι) :
      ⟪(Ψ_n n : ℋ), H_n n (Ψ_n n)⟫_ℂ +
        friedrichsSelfEnergy ((ℂ ∙ (Ψ_n n : ℋ))ᗮ.orthogonalProjectionOnto (H_n n (Ψ_n n)))
          ((H_n n).orthogonalCompression (Ψ_n n)) z =
      (⟪ψ, -((H_n n).resolvent z ψ)⟫_ℂ)⁻¹ + z := by
    have hn_norm : ‖(Ψ_n n : ℋ)‖ = 1 := by rw [hΨ_n n]; exact hψ
    have hinv := congrArg Inv.inv
      (inner_neg_resolvent_eq_inv_orthogonalCompression (hH_n n) (Ψ_n n) hn_norm hz)
    have hinner_eq :
        ⟪(Ψ_n n : ℋ), -((H_n n).resolvent z (Ψ_n n : ℋ))⟫_ℂ =
          ⟪ψ, -((H_n n).resolvent z ψ)⟫_ℂ := by rw [hΨ_n n]
    rw [inv_inv, hinner_eq] at hinv; linear_combination -hinv
  simp_rw [hpoint]
  exact (((continuous_const.inner (continuous_neg.comp continuous_id)).tendsto _).comp hconv
    |>.inv₀ hlim_ne).add tendsto_const_nhds

end OrthogonalCompressionSelfAdjoint

/-! ### 5. Concrete Infinite-Dimensional and Hypothesis-Sharpness Benchmarks -/

section Benchmarks

/-- **Infinite-dimensional positive benchmark.** On `WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2)`, the
Friedrichs block operator with `E₀ = 1`, unit coupling `h = lp.single 2 0 1`, and reservoir `0` is
self-adjoint, and its vacuum negated-resolvent matrix element at `z = i` equals `(1 - 2 i)⁻¹`. -/
theorem exists_isSelfAdjoint_friedrichsBlockOp_lp_nat :
    Nontrivial (WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ∃ (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (h : lp (fun _ : ℕ ↦ ℂ) 2),
        h ≠ 0 ∧ IsSelfAdjoint (friedrichsBlockOp 1 h K) ∧
        ⟪WithLp.toLp 2 ((1 : ℂ), (0 : lp (fun _ : ℕ ↦ ℂ) 2)),
          -((friedrichsBlockOp 1 h K).resolvent Complex.I
            (WithLp.toLp 2 ((1 : ℂ), (0 : lp (fun _ : ℕ ↦ ℂ) 2))))⟫_ℂ =
          ((1 : ℂ) - 2 * Complex.I)⁻¹ := by
  let K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).toLinearMap.toPMap ⊤
  let h : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have hK : IsSelfAdjoint K := isSelfAdjoint_toPMap_top (IsSelfAdjoint.zero _)
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h0; simp [h] at this
  have hRK : K.resolvent Complex.I h = (-Complex.I) • h := by
    have heig : K ⟨h, trivial⟩ = (0 : ℂ) • h := by simp [K]
    simpa using resolvent_apply_of_apply_eq_smul hK.I_mem_resolventSet ⟨h, trivial⟩ heig
  have hnorm : ⟪h, h⟫_ℂ = 1 := by rw [lp.inner_single_left]; simp [h]
  refine ⟨inferInstance, K, h, hh_ne, isSelfAdjoint_friedrichsBlockOp_iff.mpr hK, ?_⟩
  rw [inner_vacuum_neg_resolvent_friedrichsBlockOp_of_im_ne_zero hK 1 h (by simp),
    friedrichsSelfEnergy_def, hRK, inner_smul_right, hnorm]
  congr 1; push_cast; ring

/-- **Infinite-dimensional negative benchmark.** When the reservoir operator on `ℓ²(ℕ, ℂ)` is the
skew-adjoint operator `i • I`, `friedrichsBlockOp E₀ h K` is not self-adjoint. -/
theorem exists_not_isSelfAdjoint_friedrichsBlockOp_lp_nat (E₀ : ℝ)
    (h : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∃ K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      Dense (K.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        ¬ IsSelfAdjoint (friedrichsBlockOp E₀ h K) := by
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := Complex.I • ContinuousLinearMap.id ℂ _
  let K := T.toLinearMap.toPMap ⊤
  refine ⟨K, ?_, ?_⟩
  · change Dense ((⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) : Set (lp (fun _ : ℕ ↦ ℂ) 2))
    rw [Submodule.top_coe]; exact dense_univ
  · rw [isSelfAdjoint_friedrichsBlockOp_iff]; intro hK
    have him := hK.isFormalAdjoint.im_inner_self_apply ⟨lp.single 2 0 (1 : ℂ), trivial⟩
    have hinner : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ),
        K ⟨lp.single 2 0 (1 : ℂ), trivial⟩⟫_ℂ = Complex.I := by
      change ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ),
        Complex.I • lp.single 2 0 (1 : ℂ)⟫_ℂ = Complex.I
      rw [inner_smul_right, lp.inner_single_left]; simp
    rw [hinner] at him; simp at him

/-- **Sharpness of the nonvanishing Feshbach–Schur denominator.** Even for a self-adjoint reservoir
operator `K`, a real scalar `z ∈ K.resolventSet` at which
`(E₀ : ℂ) + friedrichsSelfEnergy h K z - z = 0` fails to lie in
`(friedrichsBlockOp E₀ h K).resolventSet`. -/
theorem exists_mem_resolventSet_not_mem_resolventSet_friedrichsBlockOp :
    ∃ (K : ℂ →ₗ.[ℂ] ℂ) (E₀ : ℝ) (h z : ℂ),
      IsSelfAdjoint K ∧ z ∈ K.resolventSet ∧
      (E₀ : ℂ) + friedrichsSelfEnergy h K z - z = 0 ∧
      z ∉ (friedrichsBlockOp E₀ h K).resolventSet := by
  let K : ℂ →ₗ.[ℂ] ℂ := (0 : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤
  have hK : IsSelfAdjoint K := isSelfAdjoint_toPMap_top (IsSelfAdjoint.zero _)
  have hzK : (1 : ℂ) ∈ K.resolventSet :=
    mem_resolventSet_iff.mpr ⟨ContinuousLinearMap.id ℂ ℂ,
      ⟨fun _ ↦ trivial, fun y ↦ by simp [K], fun x ↦ by
        change (1 : ℂ) • (x : ℂ) - 0 = (x : ℂ); simp⟩⟩
  have hR1 : K.resolvent 1 1 = 1 := by
    have heig : K ⟨(1 : ℂ), trivial⟩ = (0 : ℂ) • (1 : ℂ) := by simp [K]
    simpa using resolvent_apply_of_apply_eq_smul hzK ⟨1, trivial⟩ heig
  refine ⟨K, 0, 1, 1, hK, hzK, by simp [friedrichsSelfEnergy_def, hR1], fun hzF ↦ ?_⟩
  let v : (friedrichsBlockOp 0 (1 : ℂ) K).domain := ⟨WithLp.toLp 2 (1, 1), trivial⟩
  have hv : friedrichsBlockOp 0 (1 : ℂ) K v = (1 : ℂ) • (v : WithLp 2 (ℂ × ℂ)) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
      simp [WithLp.ofLp_fst, WithLp.ofLp_snd, v, K]
  exact one_ne_zero (congrArg (fun p : WithLp 2 (ℂ × ℂ) ↦ p.fst)
    (congrArg Subtype.val (eq_zero_of_apply_eq_smul hzF v hv)))

end Benchmarks

end LinearPMap
