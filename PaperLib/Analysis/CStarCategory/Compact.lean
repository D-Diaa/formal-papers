module

public import PaperLib.Analysis.CStarCategory.Adjointable
public import PaperLib.Analysis.CStarCategory.NonDegenerate
public import Mathlib.Analysis.Normed.Operator.Extend

import TauCeti.Analysis.Normed.Module.CohenFactorization.Basic

/-!
# Compact Operators and the Yoneda Embedding

This module develops compact operators between right Hilbert modules over a possibly non-unital
$C^*$-category `A : CStarCategory.{u, v}`, constructs the essential $C^*$-ideal
`CStarCategory.kHilbIdeal A` and compact subcategory `CStarCategory.kHilbCategory A`, proves the
Yoneda embedding `CStarCategory.yonedaFunctor A`, the unital equivalence
`A.additiveHull.idempotentCompletion ≃ᵤ A.fgProjCategory`, the isometric Yoneda isomorphism
`AdjointableOp.yonedaCompactEquiv`, and generation of `A.kHilbIdeal` by the image of the Yoneda
embedding.

## Main declarations

* Dense extensions (`\label{densextend}`): `CStarCategory.extendCLMOfDenseSubmodule`,
  `CStarCategory.extendLinearIsometryOfDenseSubmodule`,
  `CStarCategory.extendLinearIsometryEquivOfDenseSubmodule`
* Compact operators & essential ideal: `CStarCategory.AdjointableOp.rankOne`,
  `CStarCategory.AdjointableOp.finiteRankSubmodule`, `CStarCategory.AdjointableOp.compactSubmodule`,
  `CStarCategory.AdjointableOp.IsCompact`, `CStarCategory.kHilbIdeal`,
  `CStarCategory.kHilbIdeal_isEssential`, `CStarCategory.kHilbCategory`, `CStarCategory.kHilbIncl`,
  `CStarCategory.AdjointableOp.tendsto_app_of_approxUnit_compact`
* Yoneda embedding & projective modules: `CStarCategory.yonedaFunctor`,
  `CStarCategory.yonedaFunctor_isFaithful`, `CStarCategory.yonedaFunctor_norm_map`,
  `CStarCategory.range_yonedaFunctor_map`, `CStarCategory.yonedaCompactFunctor`,
  `CStarCategory.yonedaFunctor_isFull_of_hasIdentities`, `CStarCategory.fgProjCategory`,
  `CStarCategory.additiveHullIdempotentCompletionEquivFgProj`
* Yoneda lemma & ideal generation: `CStarCategory.AdjointableOp.yonedaOp`,
  `CStarCategory.AdjointableOp.yonedaCompactEquiv`,
  `CStarCategory.AdjointableOp.isRankOne_iff_factors_repModule`,
  `CStarCategory.kHilbIdeal_eq_generated_yoneda`
* Non-vacuity & sharpness witnesses: `CStarCategory.isCompact_id_repModule_complex`,
  `CStarCategory.not_isCompact_id_repModule_zeroAtInfty_nat`
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

open Filter Topology

namespace CStarCategory

/-! ### Dense linear extensions on Banach spaces -/

section DenseExtend
variable {𝕜 M N : Type*}

section NormedField
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [CompleteSpace N]

/-- Unique bounded linear extension of `φ : M' →L[𝕜] N` from a dense submodule `M' ≤ M`
(`\label{densextend}`). -/
noncomputable def extendCLMOfDenseSubmodule {M' : Submodule 𝕜 M}
    (_hM' : Dense (M' : Set M)) (φ : M' →L[𝕜] N) : M →L[𝕜] N :=
  φ.toLinearMap.extendOfNorm M'.subtype

@[simp, grind =] lemma extendCLMOfDenseSubmodule_apply {M' : Submodule 𝕜 M}
    (hM' : Dense (M' : Set M)) (φ : M' →L[𝕜] N) (x : M') :
    extendCLMOfDenseSubmodule hM' φ x = φ x :=
  LinearMap.extendOfNorm_eq (by simpa [DenseRange] using hM') ⟨‖φ‖, fun y ↦ φ.le_opNorm y⟩ x

/-- The continuous linear extension from a dense submodule preserves the operator norm exactly. -/
theorem opNorm_extendCLMOfDenseSubmodule {M' : Submodule 𝕜 M}
    (hM' : Dense (M' : Set M)) (φ : M' →L[𝕜] N) : ‖extendCLMOfDenseSubmodule hM' φ‖ = ‖φ‖ :=
  le_antisymm
    (LinearMap.opNorm_extendOfNorm_le (by simpa [DenseRange] using hM') (norm_nonneg φ)
      fun y ↦ φ.le_opNorm y)
    (φ.opNorm_le_bound (norm_nonneg _) fun y ↦ by
      rw [← extendCLMOfDenseSubmodule_apply hM' φ y]
      exact (extendCLMOfDenseSubmodule hM' φ).le_opNorm (y : M))

/-- Uniqueness of the continuous linear extension from a dense submodule. -/
theorem extendCLMOfDenseSubmodule_unique {M' : Submodule 𝕜 M} (hM' : Dense (M' : Set M))
    (φ : M' →L[𝕜] N) {ψ : M →L[𝕜] N} (hψ : ∀ x : M', ψ x = φ x) :
    ψ = extendCLMOfDenseSubmodule hM' φ :=
  (LinearMap.extendOfNorm_unique (by simpa [DenseRange] using hM') ‖φ‖ (fun y ↦ φ.le_opNorm y) ψ
    (LinearMap.ext hψ)).symm
end NormedField

section IsometryExtend
variable [NormedField 𝕜] [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [CompleteSpace N]

/-- Unique isometric extension of `φ : M' →ₗᵢ[𝕜] N` from a dense submodule `M' ≤ M`
(`\label{densextend}`). -/
noncomputable def extendLinearIsometryOfDenseSubmodule {M' : Submodule 𝕜 M}
    (hM' : Dense (M' : Set M)) (φ : M' →ₗᵢ[𝕜] N) : M →ₗᵢ[𝕜] N :=
  φ.toLinearMap.extendOfIsometry (e := M'.subtype) (by simpa [DenseRange] using hM')
    fun x ↦ φ.norm_map x

@[simp, grind =] lemma extendLinearIsometryOfDenseSubmodule_apply {M' : Submodule 𝕜 M}
    (hM' : Dense (M' : Set M)) (φ : M' →ₗᵢ[𝕜] N) (x : M') :
    extendLinearIsometryOfDenseSubmodule hM' φ x = φ x :=
  LinearMap.extendOfIsometry_eq (e := M'.subtype) _ _ _ x

/-- Uniqueness of the isometric extension from a dense submodule. -/
theorem extendLinearIsometryOfDenseSubmodule_unique {M' : Submodule 𝕜 M} (hM' : Dense (M' : Set M))
    (φ : M' →ₗᵢ[𝕜] N) {ψ : M →ₗᵢ[𝕜] N} (hψ : ∀ x : M', ψ x = φ x) :
    ψ = extendLinearIsometryOfDenseSubmodule hM' φ :=
  (LinearMap.extendOfIsometry_unique (e := M'.subtype) _ _ _ ψ (LinearMap.ext hψ)).symm

/-- Extension of a dense-range linear isometry `φ : M' →ₗᵢ[𝕜] N` on a dense submodule `M' ≤ M`
between Banach spaces to a `LinearIsometryEquiv` `M ≃ₗᵢ[𝕜] N` (`\label{densextend}`). -/
noncomputable def extendLinearIsometryEquivOfDenseSubmodule [CompleteSpace M]
    {M' : Submodule 𝕜 M} (hM' : Dense (M' : Set M)) (φ : M' →ₗᵢ[𝕜] N) (hφ : DenseRange φ) :
    M ≃ₗᵢ[𝕜] N :=
  LinearIsometryEquiv.ofSurjective (extendLinearIsometryOfDenseSubmodule hM' φ) fun y ↦ by
    let f := extendLinearIsometryOfDenseSubmodule hM' φ
    have hsub : Set.range φ ⊆ Set.range f := by
      rintro _ ⟨x, rfl⟩; exact ⟨(x : M), extendLinearIsometryOfDenseSubmodule_apply hM' φ x⟩
    have huniv : (Set.univ : Set N) ⊆ Set.range f := by
      rw [← hφ.closure_eq]
      exact closure_minimal hsub f.isometry.isUniformInducing.isComplete_range.isClosed
    exact huniv (Set.mem_univ y)

@[simp, grind =] lemma extendLinearIsometryEquivOfDenseSubmodule_apply [CompleteSpace M]
    {M' : Submodule 𝕜 M} (hM' : Dense (M' : Set M)) (φ : M' →ₗᵢ[𝕜] N) (hφ : DenseRange φ)
    (x : M') : extendLinearIsometryEquivOfDenseSubmodule hM' φ hφ x = φ x :=
  extendLinearIsometryOfDenseSubmodule_apply hM' φ x
end IsometryExtend
end DenseExtend

/-! ### Single-rank, finite-rank, and compact operators -/

namespace AdjointableOp

section RankOne
variable {A : CStarCategory.{u, v}} {D E F G : RightHilbertModule A}

/-- The single-rank adjointable operator $\theta_x^{f,e} : E \to F$ sending
`e' ↦ F.act f (E.inner e e')`, with adjoint $\theta_x^{e,f}$
(`\label{def:csc-compact-operators}`). -/
noncomputable def rankOne {x : A.Obj} (f : F.carrier x) (e : E.carrier x) : AdjointableOp E F :=
  ofAdjoint
    (fun y ↦ (F.actCLM (x := y) (y := x) f).comp (E.innerSL (x := y) (y := x) e))
    (fun y ↦ (E.actCLM (x := y) (y := x) e).comp (F.innerSL (x := y) (y := x) f))
    (fun {y z} e' f' ↦ by
      change F.inner (F.act f (E.inner e e')) f' = E.inner e' (E.act e (F.inner f f'))
      rw [F.inner_act_left, ← E.inner_symm, E.inner_act_right])
    ⟨‖f‖ * ‖e‖, fun y ↦
      ((F.actCLM (x := y) (y := x) f).opNorm_comp_le (E.innerSL (x := y) (y := x) e)).trans
        (mul_le_mul (F.norm_actCLM_le f) (E.norm_innerSL_le e) (norm_nonneg _) (norm_nonneg _))⟩

@[simp, grind =] lemma rankOne_app {x : A.Obj} (f : F.carrier x) (e : E.carrier x) (y : A.Obj)
    (e' : E.carrier y) : (rankOne f e).app y e' = F.act f (E.inner e e') := by simp [rankOne]

@[simp, grind =] lemma rankOne_adj {x : A.Obj} (f : F.carrier x) (e : E.carrier x) (y : A.Obj)
    (f' : F.carrier y) : (rankOne f e).adj y f' = E.act e (F.inner f f') := by simp [rankOne]

@[simp, grind =] lemma rankOne_zero_left {x : A.Obj} (e : E.carrier x) :
    rankOne (0 : F.carrier x) e = 0 := by ext y e'; simp

@[simp, grind =] lemma rankOne_zero_right {x : A.Obj} (f : F.carrier x) :
    rankOne f (0 : E.carrier x) = 0 := by ext y e'; simp

@[simp, grind =] lemma rankOne_add_left {x : A.Obj} (f₁ f₂ : F.carrier x) (e : E.carrier x) :
    rankOne (f₁ + f₂) e = rankOne f₁ e + rankOne f₂ e := by ext y e'; simp

@[simp, grind =] lemma rankOne_add_right {x : A.Obj} (f : F.carrier x) (e₁ e₂ : E.carrier x) :
    rankOne f (e₁ + e₂) = rankOne f e₁ + rankOne f e₂ := by ext y e'; simp

@[simp, grind =] lemma rankOne_neg_left {x : A.Obj} (f : F.carrier x) (e : E.carrier x) :
    rankOne (-f) e = -rankOne f e := by ext y e'; simp

@[simp, grind =] lemma rankOne_neg_right {x : A.Obj} (f : F.carrier x) (e : E.carrier x) :
    rankOne f (-e) = -rankOne f e := by ext y e'; simp

@[simp, grind =] lemma rankOne_smul_left {x : A.Obj} (c : ℂ) (f : F.carrier x) (e : E.carrier x) :
    rankOne (c • f) e = c • rankOne f e := by ext y e'; simp

@[simp, grind =] lemma rankOne_smul_right {x : A.Obj} (c : ℂ) (f : F.carrier x) (e : E.carrier x) :
    rankOne f (c • e) = star c • rankOne f e := by ext y e'; simp

/-- Balanced action identity: $\theta_y^{f, e \cdot a^*} = \theta_x^{f \cdot a, e}$. -/
theorem rankOne_act_star {x y : A.Obj} (f : F.carrier y) (e : E.carrier x) (a : A.Hom x y) :
    rankOne f (E.act e (A.starHom a)) = rankOne (F.act f a) e := by
  ext z e'; simp [E.inner_act_left, A.starHom_involutive, F.act_comp]

/-- Norm bound `‖rankOne f e‖ ≤ ‖f‖ * ‖e‖`. -/
theorem norm_rankOne_le {x : A.Obj} (f : F.carrier x) (e : E.carrier x) :
    ‖rankOne f e‖ ≤ ‖f‖ * ‖e‖ := by
  rw [← norm_toLarge]
  refine LargeAdjointableOp.norm_le_of_forall (mul_nonneg (norm_nonneg f) (norm_nonneg e)) fun y ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg f) (norm_nonneg e)) fun e' ↦ ?_
  change ‖(rankOne f e).app y e'‖ ≤ ‖f‖ * ‖e‖ * ‖e'‖; rw [rankOne_app, mul_assoc]
  exact (F.norm_act_le f _).trans (mul_le_mul_of_nonneg_left (E.norm_inner_le e e') (norm_nonneg f))

@[simp, grind =] lemma symm_rankOne {x : A.Obj} (f : F.carrier x) (e : E.carrier x) :
    (rankOne f e).symm = rankOne e f := by ext y f'; simp

@[simp, grind =] lemma comp_rankOne (T : AdjointableOp F G) {x : A.Obj} (f : F.carrier x)
    (e : E.carrier x) : T.comp (rankOne f e) = rankOne (T.app x f) e := by
  ext y e'; simp [T.map_act]

@[simp, grind =] lemma rankOne_comp {x : A.Obj} (f : F.carrier x) (e : E.carrier x)
    (T : AdjointableOp D E) : (rankOne f e).comp T = rankOne f (T.adj x e) := by
  ext y d'; rw [comp_app, rankOne_app, rankOne_app]; congr 1
  exact (T.toLarge.isAdjoint_right e d').symm
end RankOne

section CompactSubmodule
variable {A : CStarCategory.{u, v}} {D E F G : RightHilbertModule A}

/-- Complex linear subspace of finite-rank operators from `E` to `F`
(`\label{def:csc-compact-operators}`). -/
noncomputable def finiteRankSubmodule (E F : RightHilbertModule A) :
    Submodule ℂ (AdjointableOp E F) :=
  Submodule.span ℂ
    { T : AdjointableOp E F | ∃ (x : A.Obj) (f : F.carrier x) (e : E.carrier x), T = rankOne f e }

lemma finiteRankSubmodule_def (E F : RightHilbertModule A) :
    finiteRankSubmodule E F = Submodule.span ℂ
      { T : AdjointableOp E F |
        ∃ (x : A.Obj) (f : F.carrier x) (e : E.carrier x), T = rankOne f e } := rfl

lemma rankOne_mem_finiteRankSubmodule {x : A.Obj} (f : F.carrier x) (e : E.carrier x) :
    rankOne f e ∈ finiteRankSubmodule E F := Submodule.subset_span ⟨x, f, e, rfl⟩

/-- Finite-rank operators are precisely finite sums of single-rank operators. -/
theorem mem_finiteRankSubmodule_iff_exists_sum {T : AdjointableOp E F} :
    T ∈ finiteRankSubmodule E F ↔
      ∃ (n : ℕ) (x : Fin n → A.Obj) (f : ∀ i, F.carrier (x i)) (e : ∀ i, E.carrier (x i)),
        T = ∑ i : Fin n, rankOne (f i) (e i) := by
  refine ⟨fun hT ↦ Submodule.span_induction ?_ ?_ ?_ ?_ hT, fun ⟨_, _, _, _, h⟩ ↦
    h ▸ Submodule.sum_mem _ fun i _ ↦ rankOne_mem_finiteRankSubmodule _ _⟩
  · rintro _ ⟨x, f, e, rfl⟩; exact ⟨1, fun _ ↦ x, fun _ ↦ f, fun _ ↦ e, by simp⟩
  · exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
  · rintro _ _ _ _ ⟨m, x₁, f₁, e₁, rfl⟩ ⟨n, x₂, f₂, e₂, rfl⟩
    let eqv := finSumFinEquiv (m := m) (n := n)
    refine ⟨m + n, fun i ↦ Sum.elim x₁ x₂ (eqv.symm i),
      fun i ↦ Sum.rec (motive := fun s ↦ F.carrier (Sum.elim x₁ x₂ s)) f₁ f₂ (eqv.symm i),
      fun i ↦ Sum.rec (motive := fun s ↦ E.carrier (Sum.elim x₁ x₂ s)) e₁ e₂ (eqv.symm i), ?_⟩
    let g : Fin m ⊕ Fin n → AdjointableOp E F := fun s ↦
      rankOne (Sum.rec (motive := fun s ↦ F.carrier (Sum.elim x₁ x₂ s)) f₁ f₂ s)
        (Sum.rec (motive := fun s ↦ E.carrier (Sum.elim x₁ x₂ s)) e₁ e₂ s)
    change (∑ j : Fin m, g (Sum.inl j)) + (∑ j : Fin n, g (Sum.inr j)) =
      ∑ i : Fin (m + n), g (eqv.symm i)
    rw [← Fintype.sum_sum_type, ← eqv.sum_comp]; simp only [Equiv.symm_apply_apply]
  · rintro c _ _ ⟨n, x, f, e, rfl⟩; exact ⟨n, x, fun i ↦ c • f i, e, by simp [Finset.smul_sum]⟩

/-- Norm-closed subspace of compact operators from `E` to `F`
(`\label{def:csc-compact-operators}`). -/
noncomputable def compactSubmodule (E F : RightHilbertModule A) :
    Submodule ℂ (AdjointableOp E F) := (finiteRankSubmodule E F).topologicalClosure

lemma compactSubmodule_def (E F : RightHilbertModule A) :
    compactSubmodule E F = (finiteRankSubmodule E F).topologicalClosure := rfl

lemma isClosed_compactSubmodule (E F : RightHilbertModule A) :
    IsClosed (compactSubmodule E F : Set (AdjointableOp E F)) :=
  (finiteRankSubmodule E F).isClosed_topologicalClosure

lemma finiteRankSubmodule_le_compactSubmodule (E F : RightHilbertModule A) :
    finiteRankSubmodule E F ≤ compactSubmodule E F :=
  (finiteRankSubmodule E F).le_topologicalClosure

lemma rankOne_mem_compactSubmodule {x : A.Obj} (f : F.carrier x) (e : E.carrier x) :
    rankOne f e ∈ compactSubmodule E F :=
  finiteRankSubmodule_le_compactSubmodule E F (rankOne_mem_finiteRankSubmodule f e)

/-- The finite-rank operators form a dense subspace of `compactSubmodule E F`. -/
theorem dense_finiteRankSubmodule_in_compactSubmodule (E F : RightHilbertModule A) :
    DenseRange (Submodule.inclusion (finiteRankSubmodule_le_compactSubmodule E F)) := by
  rw [denseRange_iff_closure_range]; ext ⟨T, hT⟩
  simp only [Set.mem_univ, iff_true]; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨S, hS, hdist⟩ := Metric.mem_closure_iff.mp
    (hT : T ∈ closure (finiteRankSubmodule E F : Set (AdjointableOp E F))) ε hε
  exact ⟨⟨S, finiteRankSubmodule_le_compactSubmodule E F hS⟩, ⟨⟨S, hS⟩, rfl⟩, hdist⟩

/-- Predicate asserting that an adjointable operator `T : AdjointableOp E F` is compact. -/
def IsCompact (T : AdjointableOp E F) : Prop := T ∈ compactSubmodule E F

lemma isCompact_def (T : AdjointableOp E F) : T.IsCompact = (T ∈ compactSubmodule E F) := rfl

@[simp, grind =] lemma isCompact_iff (T : AdjointableOp E F) :
    T.IsCompact ↔ T ∈ compactSubmodule E F := Iff.rfl

lemma isCompact_zero : (0 : AdjointableOp E F).IsCompact := (compactSubmodule E F).zero_mem

lemma isCompact_rankOne {x : A.Obj} (f : F.carrier x) (e : E.carrier x) :
    (rankOne f e).IsCompact := rankOne_mem_compactSubmodule f e

lemma IsCompact.add {S T : AdjointableOp E F} (hS : S.IsCompact) (hT : T.IsCompact) :
    (S + T).IsCompact := (compactSubmodule E F).add_mem hS hT

lemma IsCompact.neg {T : AdjointableOp E F} (hT : T.IsCompact) : (-T).IsCompact :=
  (compactSubmodule E F).neg_mem hT

lemma IsCompact.sub {S T : AdjointableOp E F} (hS : S.IsCompact) (hT : T.IsCompact) :
    (S - T).IsCompact := (compactSubmodule E F).sub_mem hS hT

lemma IsCompact.smul (c : ℂ) {T : AdjointableOp E F} (hT : T.IsCompact) : (c • T).IsCompact :=
  (compactSubmodule E F).smul_mem c hT

/-- Left composition with any bounded adjointable operator preserves compactness. -/
theorem IsCompact.comp_left (S : AdjointableOp F G) {T : AdjointableOp E F} (hT : T.IsCompact) :
    (S.comp T).IsCompact := by
  let L : AdjointableOp E F →L[ℂ] AdjointableOp E G := A.hilbCategory.compCLM S
  have hle : finiteRankSubmodule E F ≤ (compactSubmodule E G).comap L.toLinearMap := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨x, f, e, rfl⟩
    change S.comp (rankOne f e) ∈ compactSubmodule E G
    rw [comp_rankOne]; exact rankOne_mem_compactSubmodule (S.app x f) e
  exact (finiteRankSubmodule E F).topologicalClosure_minimal hle
    ((isClosed_compactSubmodule E G).preimage L.continuous) hT

/-- Right composition with any bounded adjointable operator preserves compactness. -/
theorem IsCompact.comp_right {S : AdjointableOp F G} (hS : S.IsCompact) (T : AdjointableOp E F) :
    (S.comp T).IsCompact := by
  let R : AdjointableOp F G →L[ℂ] AdjointableOp E G :=
    (A.hilbCategory.compCLM (x := E) (y := F) (z := G)).flip T
  have hle : finiteRankSubmodule F G ≤ (compactSubmodule E G).comap R.toLinearMap := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨x, g, f, rfl⟩
    change (rankOne g f).comp T ∈ compactSubmodule E G
    rw [rankOne_comp]; exact rankOne_mem_compactSubmodule g (T.adj x f)
  exact (finiteRankSubmodule F G).topologicalClosure_minimal hle
    ((isClosed_compactSubmodule E G).preimage R.continuous) hS

/-- The adjoint of a compact operator is compact. -/
theorem IsCompact.symm {T : AdjointableOp E F} (hT : T.IsCompact) : T.symm.IsCompact := by
  have hcont : Continuous (fun S : AdjointableOp E F ↦ S.symm) :=
    (Isometry.of_dist_eq fun S₁ S₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖A.hilbCategory.starHom S₁ - A.hilbCategory.starHom S₂‖ = ‖S₁ - S₂‖
      rw [← A.hilbCategory.starHom_sub]; exact norm_symm (S₁ - S₂)).continuous
  let M : Submodule ℂ (AdjointableOp E F) :=
    { carrier := { S | S.symm ∈ compactSubmodule F E }
      add_mem' := fun {S₁ S₂} h₁ h₂ ↦ by
        change A.hilbCategory.starHom (S₁ + S₂) ∈ compactSubmodule F E
        rw [A.hilbCategory.starHom_add]; exact (compactSubmodule F E).add_mem h₁ h₂
      zero_mem' := by
        change A.hilbCategory.starHom (0 : AdjointableOp E F) ∈ compactSubmodule F E
        rw [A.hilbCategory.starHom_zero]; exact (compactSubmodule F E).zero_mem
      smul_mem' := fun c {S} hS ↦ by
        change A.hilbCategory.starHom (c • S) ∈ compactSubmodule F E
        rw [A.hilbCategory.starHom_smul]; exact (compactSubmodule F E).smul_mem (star c) hS }
  have hle : finiteRankSubmodule E F ≤ M := Submodule.span_le.mpr <| by
    rintro _ ⟨x, f, e, rfl⟩; change (rankOne f e).symm ∈ compactSubmodule F E
    rw [symm_rankOne]; exact rankOne_mem_compactSubmodule e f
  exact (finiteRankSubmodule E F).topologicalClosure_minimal hle
    ((isClosed_compactSubmodule F E).preimage hcont) hT

lemma isCompact_symm_iff {T : AdjointableOp E F} :
    T.symm.IsCompact ↔ T.IsCompact := ⟨fun h ↦ by simpa using h.symm, IsCompact.symm⟩

end CompactSubmodule
end AdjointableOp

/-! ### The essential ideal $\mathcal{K}\mathsf{Hilb}(\mathcal{A})$ and approximate units -/

section KHilb

variable (A : CStarCategory.{u, v})

/-- The two-sided $C^*$-ideal of compact operators in `A.hilbCategory`
(`\label{def:csc-compact-operators}`). -/
noncomputable def kHilbIdeal : CStarIdeal A.hilbCategory where
  hom E F := AdjointableOp.compactSubmodule E F
  isClosed_hom E F := AdjointableOp.isClosed_compactSubmodule E F
  comp_mem_left := fun {_ _ _} S {_} hT ↦ AdjointableOp.IsCompact.comp_left S hT
  comp_mem_right := fun {_ _ _ _} T hS ↦ AdjointableOp.IsCompact.comp_right hS T
  starHom_mem := fun {_ _ _} hT ↦ AdjointableOp.IsCompact.symm hT

@[simp, grind =] lemma kHilbIdeal_hom (E F : RightHilbertModule A) :
    A.kHilbIdeal.hom E F = AdjointableOp.compactSubmodule E F := rfl

/-- The compact ideal `A.kHilbIdeal` is an essential $C^*$-ideal in `A.hilbCategory`. -/
theorem kHilbIdeal_isEssential : A.kHilbIdeal.IsEssential := by
  rw [CStarIdeal.isEssential_iff]; intro E F T hT
  refine AdjointableOp.ext fun x e ↦ ?_; rw [AdjointableOp.zero_app, zero_apply]
  let K : Submodule ℂ (E.carrier x) := LinearMap.ker (T.app x).toLinearMap
  have hle : Submodule.span ℂ
      { z : E.carrier x | ∃ (e₁ e₂ e₃ : E.carrier x), z = E.act e₁ (E.inner e₂ e₃) } ≤ K :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨e₁, e₂, e₃, rfl⟩
      have hcomp : T.comp (AdjointableOp.rankOne e₁ e₂) = 0 :=
        hT E (AdjointableOp.rankOne e₁ e₂) (AdjointableOp.rankOne_mem_compactSubmodule _ _)
      change T.app x (E.act e₁ (E.inner e₂ e₃)) = 0
      rw [← AdjointableOp.rankOne_app e₁ e₂ x e₃, ← AdjointableOp.comp_app, hcomp,
        AdjointableOp.zero_app, zero_apply]
  have htop : K = ⊤ := eq_top_iff.mpr <| by
    rw [← E.toLargeRightHilbertModule.dense_span_act_inner x]
    exact Submodule.topologicalClosure_minimal _ hle
      (isClosed_singleton.preimage (T.app x).continuous)
  exact show e ∈ K by rw [htop]; trivial

/-- The $C^*$-category $\mathcal{K}\mathsf{Hilb}(\mathcal{A})$ of right Hilbert `A`-modules and
compact operators (`\label{def:csc-compact-operators}`). -/
@[instance_reducible]
noncomputable def kHilbCategory : CStarCategory.{max u (v + 1), v} where
  Obj := RightHilbertModule A; Hom E F := ↥(AdjointableOp.compactSubmodule E F)
  instNormedAddCommGroup _ _ := inferInstance; instNormedSpace _ _ := inferInstance
  instCompleteSpace E F := (AdjointableOp.isClosed_compactSubmodule E F).completeSpace_coe
  comp S T := ⟨S.1.comp T.1, AdjointableOp.IsCompact.comp_left S.1 T.2⟩
  comp_assoc S T U := Subtype.ext (A.hilbCategory.comp_assoc S.1 T.1 U.1)
  add_comp S₁ S₂ T := Subtype.ext (A.hilbCategory.add_comp S₁.1 S₂.1 T.1)
  comp_add S T₁ T₂ := Subtype.ext (A.hilbCategory.comp_add S.1 T₁.1 T₂.1)
  smul_comp c S T := Subtype.ext (A.hilbCategory.smul_comp c S.1 T.1)
  comp_smul c S T := Subtype.ext (A.hilbCategory.comp_smul c S.1 T.1)
  norm_comp_le S T := A.hilbCategory.norm_comp_le S.1 T.1
  starHom T := ⟨T.1.symm, AdjointableOp.IsCompact.symm T.2⟩
  starHom_involutive T := Subtype.ext (A.hilbCategory.starHom_involutive T.1)
  starHom_add S T := Subtype.ext (A.hilbCategory.starHom_add S.1 T.1)
  starHom_smul c T := Subtype.ext (A.hilbCategory.starHom_smul c T.1)
  starHom_comp S T := Subtype.ext (A.hilbCategory.starHom_comp S.1 T.1)
  norm_star_comp_self T := A.hilbCategory.norm_star_comp_self T.1
  exists_star_comp_self T := A.kHilbIdeal.toCStarCategory.exists_star_comp_self T

@[simp, grind =] lemma kHilbCategory_obj : A.kHilbCategory.Obj = RightHilbertModule A := rfl

lemma kHilbCategory_hom_def (E F : RightHilbertModule A) :
    A.kHilbCategory.Hom E F = ↥(AdjointableOp.compactSubmodule E F) := rfl

section CompactEndInstances
variable {A} {E : RightHilbertModule A}
noncomputable instance AdjointableOp.instNonUnitalNormedRingCompact :
    NonUnitalNormedRing ↥(AdjointableOp.compactSubmodule E E) :=
  A.kHilbCategory.instNonUnitalNormedRingEnd E

noncomputable instance AdjointableOp.instStarRingCompact :
    StarRing ↥(AdjointableOp.compactSubmodule E E) := A.kHilbCategory.instStarRingEnd E

noncomputable instance AdjointableOp.instIsScalarTowerCompact :
    IsScalarTower ℂ ↥(AdjointableOp.compactSubmodule E E) ↥(AdjointableOp.compactSubmodule E E) :=
  A.kHilbCategory.instIsScalarTowerEnd E

noncomputable instance AdjointableOp.instSMulCommClassCompact :
    SMulCommClass ℂ ↥(AdjointableOp.compactSubmodule E E) ↥(AdjointableOp.compactSubmodule E E) :=
  A.kHilbCategory.instSMulCommClassEnd E

noncomputable instance AdjointableOp.instStarModuleCompact :
    StarModule ℂ ↥(AdjointableOp.compactSubmodule E E) := A.kHilbCategory.instStarModuleEnd E

noncomputable instance AdjointableOp.instCStarRingCompact :
    CStarRing ↥(AdjointableOp.compactSubmodule E E) := A.kHilbCategory.instCStarRingEnd E

noncomputable instance AdjointableOp.instNonUnitalCStarAlgebraCompact :
    NonUnitalCStarAlgebra ↥(AdjointableOp.compactSubmodule E E) :=
  A.kHilbCategory.instNonUnitalCStarAlgebraEnd E

noncomputable instance AdjointableOp.instPartialOrderCompact :
    PartialOrder ↥(AdjointableOp.compactSubmodule E E) := A.kHilbCategory.instPartialOrderEnd E

noncomputable instance AdjointableOp.instStarOrderedRingCompact :
    StarOrderedRing ↥(AdjointableOp.compactSubmodule E E) :=
  A.kHilbCategory.instStarOrderedRingEnd E
end CompactEndInstances

/-- Canonical faithful isometric inclusion $C^*$-functor `A.kHilbCategory → A.hilbCategory`. -/
noncomputable def kHilbIncl : CStarFunctor A.kHilbCategory A.hilbCategory where
  obj E := E; map K := K.1
  map_add _ _ := rfl; map_smul _ _ := rfl; map_comp _ _ := rfl; map_starHom _ := rfl

@[simp, grind =] lemma kHilbIncl_obj (E : RightHilbertModule A) : A.kHilbIncl.obj E = E := rfl

@[simp, grind =] lemma kHilbIncl_map {E F : RightHilbertModule A} (K : A.kHilbCategory.Hom E F) :
    A.kHilbIncl.map K = K.1 := rfl

end KHilb

namespace AdjointableOp

section ApproxUnitCompact

variable {A : CStarCategory.{u, v}} {E : RightHilbertModule A}

/-- Cohen–Hewitt factorization for the left action of $\mathcal{K}(E)$ on each component Banach
space `E.carrier x`: every `e : E.carrier x` factors as `K.1.app x e'`. -/
theorem exists_compact_app_eq {x : A.Obj} (e : E.carrier x) :
    ∃ (K : A.kHilbCategory.Hom E E) (e' : E.carrier x), K.1.app x e' = e := by
  let L : A.kHilbCategory.Hom E E →L[ℂ] (E.carrier x →L[ℂ] E.carrier x) :=
    LinearMap.mkContinuous
      { toFun := fun K ↦ K.1.app x
        map_add' := fun K₁ K₂ ↦ by ext v; change (K₁.1 + K₂.1).app x v = _; simp
        map_smul' := fun c K ↦ by ext v; change (c • K.1).app x v = _; simp }
      1 fun K ↦ by change ‖K.1.app x‖ ≤ 1 * ‖K.1‖; simpa using K.1.norm_app_le x
  have hL : ∀ (K₁ K₂ : A.kHilbCategory.Hom E E) (v : E.carrier x),
      L (K₁ * K₂) v = L K₁ (L K₂ v) := fun K₁ K₂ v ↦ by
    change (K₁.1.comp K₂.1).app x v = K₁.1.app x (K₂.1.app x v); simp
  have hdense : (Submodule.span ℂ
      (Set.range fun p : A.kHilbCategory.Hom E E × E.carrier x ↦ L p.1 p.2)).topologicalClosure =
      ⊤ := by
    rw [eq_top_iff, ← E.toLargeRightHilbertModule.dense_span_act_inner x]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨e₁, e₂, e₃, rfl⟩
    exact Submodule.subset_span
      ⟨(⟨rankOne e₁ e₂, rankOne_mem_compactSubmodule e₁ e₂⟩, e₃), by simp [L]⟩
  have hl := CStarAlgebra.increasingApproximateUnit (A.kHilbCategory.Hom E E)
  have : (CStarAlgebra.approximateUnit (A.kHilbCategory.Hom E E)).NeBot :=
    hl.toIsApproximateUnit.neBot
  obtain ⟨K, e', -, -, -, hfac⟩ :=
    ContinuousLinearMap.exists_apply_eq_of_mem_topologicalClosure_span L hL hl.eventually_norm
      hl.toIsApproximateUnit.tendsto_mul_right (by rw [hdense]; trivial) one_pos
  exact ⟨K, e', hfac⟩

/-- Any approximate unit of the compact endomorphism $C^*$-algebra `A.kHilbCategory.Hom E E`
converges pointwise to the identity on every component `E.carrier x` (`\label{strongapprox}`). -/
theorem tendsto_app_of_approxUnit_compact {l : Filter (A.kHilbCategory.Hom E E)}
    (hl : l.IsApproximateUnit) (x : A.Obj) (e : E.carrier x) :
    Tendsto (fun U : A.kHilbCategory.Hom E E ↦ U.1.app x e) l (𝓝 e) := by
  obtain ⟨K, e', rfl⟩ := exists_compact_app_eq (E := E) e
  let ev : A.kHilbCategory.Hom E E →L[ℂ] E.carrier x :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ T.1.app x e'
        map_add' := fun T₁ T₂ ↦ by change (T₁.1 + T₂.1).app x e' = _; simp
        map_smul' := fun c T ↦ by change (c • T.1).app x e' = _; simp }
      ‖e'‖ fun T ↦ by change ‖T.1.app x e'‖ ≤ ‖e'‖ * ‖T.1‖; simpa [mul_comm] using T.1.le_opNorm e'
  exact ((ev.continuous.tendsto K).comp (hl.tendsto_mul_right K)).congr fun U ↦ by
    change (U.1.comp K.1).app x e' = U.1.app x (K.1.app x e'); simp

/-- Adjoint counterpart of `tendsto_app_of_approxUnit_compact`. -/
theorem tendsto_adj_of_approxUnit_compact {l : Filter (A.kHilbCategory.Hom E E)}
    (hl : l.IsApproximateUnit) (x : A.Obj) (e : E.carrier x) :
    Tendsto (fun U : A.kHilbCategory.Hom E E ↦ U.1.adj x e) l (𝓝 e) := by
  have hl_star : (l.map (star : A.kHilbCategory.Hom E E → _)).IsApproximateUnit :=
    { neBot := hl.neBot.map _
      tendsto_mul_left := fun K ↦ by
        rw [Filter.tendsto_map'_iff]
        simpa using ((continuous_star.tendsto (star K)).comp
          (hl.tendsto_mul_right (star K))).congr fun U ↦ by simp
      tendsto_mul_right := fun K ↦ by
        rw [Filter.tendsto_map'_iff]
        simpa using ((continuous_star.tendsto (star K)).comp
          (hl.tendsto_mul_left (star K))).congr fun U ↦ by simp }
  have h := tendsto_app_of_approxUnit_compact hl_star x e
  rw [Filter.tendsto_map'_iff] at h
  exact h.congr fun U ↦ by change U.1.symm.app x e = U.1.adj x e; simp

end ApproxUnitCompact
end AdjointableOp

/-! ### The Yoneda embedding and finitely generated projective modules -/

section YonedaEmbedding

variable (A : CStarCategory.{u, v})

/-- The Yoneda $C^*$-functor $\iota_{\mathcal{A}} : \mathcal{A} \to \mathsf{Hilb}(\mathcal{A})$
sending each object `x` to `A.repModule x` and each morphism `a` to postcomposition with `a`
(`\label{imageyoneda}`). -/
noncomputable def yonedaFunctor : CStarFunctor A A.hilbCategory where
  obj x := A.repModule x
  map {x y} a := AdjointableOp.ofAdjoint
    (fun z ↦ ContinuousLinearMap.mk
      { toFun := fun b : (A.repModule x).carrier z ↦ (A.comp a b : (A.repModule y).carrier z)
        map_add' := fun b₁ b₂ ↦ A.comp_add a b₁ b₂
        map_smul' := fun c b ↦ A.comp_smul c a b }
      (A.compCLM (x := z) a).continuous)
    (fun z ↦ ContinuousLinearMap.mk
      { toFun := fun c : (A.repModule y).carrier z ↦
          (A.comp (A.starHom a) c : (A.repModule x).carrier z)
        map_add' := fun c₁ c₂ ↦ A.comp_add (A.starHom a) c₁ c₂
        map_smul' := fun r c ↦ A.comp_smul r (A.starHom a) c }
      (A.compCLM (x := z) (A.starHom a)).continuous)
    (fun {w z} e f ↦ by
      let e' : A.Hom z x := e; let f' : A.Hom w y := f
      change A.comp (A.starHom (A.comp a e')) f' = A.comp (A.starHom e') (A.comp (A.starHom a) f')
      rw [A.starHom_comp, A.comp_assoc])
    ⟨‖a‖, fun z ↦
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ A.norm_comp_le a b⟩
  map_add f g := AdjointableOp.ext fun z b ↦ by
    rw [AdjointableOp.add_app, add_apply, AdjointableOp.ofAdjoint_app,
      AdjointableOp.ofAdjoint_app, AdjointableOp.ofAdjoint_app]
    exact A.add_comp f g b
  map_smul c f := AdjointableOp.ext fun z b ↦ by
    rw [AdjointableOp.smul_app, smul_apply, AdjointableOp.ofAdjoint_app,
      AdjointableOp.ofAdjoint_app]
    exact A.smul_comp c f b
  map_comp f g := AdjointableOp.ext fun z b ↦ by
    rw [hilbCategory_comp, AdjointableOp.comp_app, AdjointableOp.ofAdjoint_app,
      AdjointableOp.ofAdjoint_app, AdjointableOp.ofAdjoint_app]
    exact A.comp_assoc f g b
  map_starHom f := AdjointableOp.ext fun z b ↦ by
    rw [hilbCategory_starHom, AdjointableOp.symm_app, AdjointableOp.ofAdjoint_app,
      AdjointableOp.ofAdjoint_adj]

@[simp, grind =] lemma yonedaFunctor_obj (x : A.Obj) : A.yonedaFunctor.obj x = A.repModule x := rfl

lemma yonedaFunctor_map_app {x y : A.Obj} (a : A.Hom x y) (z : A.Obj)
    (b : (A.repModule x).carrier z) : (A.yonedaFunctor.map a).app z b = A.comp a b :=
  congrArg (fun g : (A.repModule x).carrier z →L[ℂ] (A.repModule y).carrier z ↦ g b)
    (AdjointableOp.ofAdjoint_app z)

lemma yonedaFunctor_map_adj {x y : A.Obj} (a : A.Hom x y) (z : A.Obj)
    (c : (A.repModule y).carrier z) :
    (A.yonedaFunctor.map a).adj z c = A.comp (A.starHom a) c :=
  congrArg (fun g : (A.repModule y).carrier z →L[ℂ] (A.repModule x).carrier z ↦ g c)
    (AdjointableOp.ofAdjoint_adj z)

/-- The Yoneda functor `A.yonedaFunctor` is faithful (`\label{imageyoneda}`). -/
theorem yonedaFunctor_isFaithful : A.yonedaFunctor.IsFaithful := fun {x y} a₁ a₂ h ↦ by
  have hsub : A.yonedaFunctor.map (a₁ - a₂) = 0 := by rw [A.yonedaFunctor.map_sub, h, sub_self]
  let s : (A.repModule x).carrier y := A.starHom (a₁ - a₂)
  have happ := congrArg (fun T : AdjointableOp (A.repModule x) (A.repModule y) ↦ T.app y s) hsub
  have h0 : A.comp (a₁ - a₂) (A.starHom (a₁ - a₂)) = 0 :=
    ((yonedaFunctor_map_app A (a₁ - a₂) y s).symm.trans happ).trans
      (congrArg (fun g : (A.repModule x).carrier y →L[ℂ] (A.repModule y).carrier y ↦ g s)
        (AdjointableOp.zero_app (E := A.repModule x) (F := A.repModule y) y))
  exact sub_eq_zero.mp (A.comp_star_self_eq_zero_iff.mp h0)

/-- The Yoneda functor `A.yonedaFunctor` preserves norms on morphisms (`\label{imageyoneda}`). -/
theorem yonedaFunctor_norm_map {x y : A.Obj} (a : A.Hom x y) :
    ‖A.yonedaFunctor.map a‖ = ‖a‖ :=
  A.yonedaFunctor.norm_map_eq_of_faithful A.yonedaFunctor_isFaithful a

/-- The Yoneda functor `A.yonedaFunctor` is an isometry on every morphism space. -/
theorem yonedaFunctor_isometry (x y : A.Obj) : Isometry (@A.yonedaFunctor.map x y) :=
  A.yonedaFunctor.isometry_map_of_faithful A.yonedaFunctor_isFaithful x y

/-- A single-rank operator between representable modules is the Yoneda image of `b ∘ a^*`. -/
lemma rankOne_repModule_eq_yonedaFunctor {x y z : A.Obj} (b : (A.repModule y).carrier z)
    (a : (A.repModule x).carrier z) :
    AdjointableOp.rankOne (E := A.repModule x) (F := A.repModule y) b a =
      A.yonedaFunctor.map (A.comp b (A.starHom a)) := by
  ext w c
  rw [AdjointableOp.rankOne_app]
  exact (A.comp_assoc b (A.starHom a) c).symm.trans (yonedaFunctor_map_app A _ w c).symm

/-- Exact image characterization of the Yoneda functor (`\label{imageyoneda}`). -/
theorem range_yonedaFunctor_map (x y : A.Obj) :
    Set.range (@A.yonedaFunctor.map x y) =
      (AdjointableOp.compactSubmodule (A.yonedaFunctor.obj x) (A.yonedaFunctor.obj y) :
        Set (AdjointableOp (A.yonedaFunctor.obj x) (A.yonedaFunctor.obj y))) := by
  ext T; constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨v, w, hw_nonneg, -, rfl, -⟩ := A.exists_comp_right_eq a
    have hw_sa : A.starHom w = w := (IsSelfAdjoint.of_nonneg hw_nonneg).star_eq
    let v' : (A.repModule y).carrier x := v; let w' : (A.repModule x).carrier x := w
    rw [show (A.yonedaFunctor.map (A.comp v w) :
          AdjointableOp (A.repModule x) (A.repModule y)) =
        AdjointableOp.rankOne (E := A.repModule x) (F := A.repModule y) v' w' by
      rw [rankOne_repModule_eq_yonedaFunctor, show A.starHom w' = w from hw_sa]]
    exact AdjointableOp.rankOne_mem_compactSubmodule (E := A.repModule x) (F := A.repModule y) v' w'
  · intro hT
    let img : Submodule ℂ (AdjointableOp (A.yonedaFunctor.obj x) (A.yonedaFunctor.obj y)) :=
      LinearMap.range (A.yonedaFunctor.mapCLM x y).toLinearMap
    have hle : AdjointableOp.finiteRankSubmodule (A.yonedaFunctor.obj x)
        (A.yonedaFunctor.obj y) ≤ img := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨z, b, a, rfl⟩
      exact ⟨A.comp b (A.starHom a), (rankOne_repModule_eq_yonedaFunctor A b a).symm⟩
    exact (AdjointableOp.finiteRankSubmodule _ _).topologicalClosure_minimal hle
      (A.yonedaFunctor_isometry x y).isUniformInducing.isComplete_range.isClosed hT

/-- Every morphism in the image of `A.yonedaFunctor` is compact. -/
theorem yonedaFunctor_map_isCompact {x y : A.Obj} (a : A.Hom x y) :
    (A.yonedaFunctor.map a : AdjointableOp (A.repModule x) (A.repModule y)).IsCompact := by
  change A.yonedaFunctor.map a ∈
    (AdjointableOp.compactSubmodule (A.yonedaFunctor.obj x) (A.yonedaFunctor.obj y) : Set _)
  rw [← A.range_yonedaFunctor_map x y]; exact ⟨a, rfl⟩

/-- Factorization of the Yoneda functor through `A.kHilbCategory` (`\label{imageyoneda}`). -/
noncomputable def yonedaCompactFunctor : CStarFunctor A A.kHilbCategory where
  obj x := A.repModule x
  map a := ⟨A.yonedaFunctor.map a, A.yonedaFunctor_map_isCompact a⟩
  map_add f g := Subtype.ext (A.yonedaFunctor.map_add f g)
  map_smul c f := Subtype.ext (A.yonedaFunctor.map_smul c f)
  map_comp f g := Subtype.ext (A.yonedaFunctor.map_comp f g)
  map_starHom f := Subtype.ext (A.yonedaFunctor.map_starHom f)

@[simp, grind =] lemma yonedaCompactFunctor_obj (x : A.Obj) :
    A.yonedaCompactFunctor.obj x = A.repModule x := rfl

@[simp, grind =] lemma yonedaCompactFunctor_map_coe {x y : A.Obj} (a : A.Hom x y) :
    (A.yonedaCompactFunctor.map a).1 = A.yonedaFunctor.map a := rfl

@[simp, grind =] lemma kHilbIncl_comp_yonedaCompactFunctor :
    A.kHilbIncl.comp A.yonedaCompactFunctor = A.yonedaFunctor := rfl

/-- The compact Yoneda functor `A.yonedaCompactFunctor` is faithful. -/
theorem yonedaCompactFunctor_isFaithful : A.yonedaCompactFunctor.IsFaithful :=
  fun _ _ _ _ h ↦ A.yonedaFunctor_isFaithful (congrArg Subtype.val h)

/-- The compact Yoneda functor `A.yonedaCompactFunctor` is full (`\label{imageyoneda}`). -/
theorem yonedaCompactFunctor_isFull : A.yonedaCompactFunctor.IsFull := fun x y K ↦ by
  have hmem : K.1 ∈ Set.range (@A.yonedaFunctor.map x y) := by
    rw [A.range_yonedaFunctor_map x y]; exact K.2
  obtain ⟨a, ha⟩ := hmem; exact ⟨a, Subtype.ext ha⟩

/-- When `A` is unital, `A.yonedaFunctor` is unital. -/
theorem yonedaFunctor_isUnitalFunctor [A.HasIdentities] : A.yonedaFunctor.IsUnitalFunctor := by
  intro x; refine AdjointableOp.ext fun z b ↦ ?_
  rw [hilbCategory_idObj, AdjointableOp.id_app]
  exact (yonedaFunctor_map_app A (A.idObj x) z b).trans (A.idObj_comp b)

/-- When `A` is unital, `A.yonedaFunctor` is full (`\label{unitalyoneda}`). -/
theorem yonedaFunctor_isFull_of_hasIdentities [A.HasIdentities] : A.yonedaFunctor.IsFull := by
  intro x y T
  let idX : (A.yonedaFunctor.obj x).carrier x := A.idObj x
  refine ⟨T.app x idX, AdjointableOp.ext fun z b ↦ ?_⟩
  refine (yonedaFunctor_map_app A (T.app x idX) z b).trans ?_
  exact (T.map_act idX b).symm.trans (congrArg (T.app z) (A.idObj_comp b))

/-! #### Finitely generated projective modules and equivalence with $\mathcal{A}_\oplus^\natural$ -/

section FGProj

open RightHilbertModule

/-- The full sub-$C^*$-category of `A.hilbCategory` spanned by finitely generated projective
right Hilbert `A`-modules (`RightHilbertModule.IsFinGenProjective`) (`\label{unitalyoneda}`). -/
@[instance_reducible]
noncomputable def fgProjCategory : CStarCategory.{max u (v + 1), v} :=
  (SubCStarCategory.full A.hilbCategory
    { E : RightHilbertModule A | E.IsFinGenProjective }).toCStarCategory

lemma fgProjCategory_obj_def :
    A.fgProjCategory.Obj = { E : RightHilbertModule A // E.IsFinGenProjective } := rfl

lemma fgProjCategory_hom_def (E F : A.fgProjCategory.Obj) :
    A.fgProjCategory.Hom E F = ↥(⊤ : Submodule ℂ (AdjointableOp E.1 F.1)) := rfl

/-- Canonical `HasIdentities` instance on `A.fgProjCategory`. -/
noncomputable instance instHasIdentitiesFgProjCategory : A.fgProjCategory.HasIdentities where
  idObj E := ⟨AdjointableOp.id E.1, trivial⟩
  idObj_comp f := Subtype.ext (A.hilbCategory.idObj_comp f.1)
  comp_idObj f := Subtype.ext (A.hilbCategory.comp_idObj f.1)

@[simp, grind =] lemma fgProjCategory_idObj_coe (E : A.fgProjCategory.Obj) :
    (A.fgProjCategory.idObj E).1 = AdjointableOp.id E.1 := rfl

/-- Canonical full, faithful, unital inclusion `A.fgProjCategory → A.hilbCategory`. -/
noncomputable def fgProjIncl : CStarFunctor A.fgProjCategory A.hilbCategory :=
  (SubCStarCategory.full A.hilbCategory { E : RightHilbertModule A | E.IsFinGenProjective }).incl

@[simp, grind =] lemma fgProjIncl_obj (E : A.fgProjCategory.Obj) : A.fgProjIncl.obj E = E.1 := rfl

@[simp, grind =] lemma fgProjIncl_map {E F : A.fgProjCategory.Obj} (f : A.fgProjCategory.Hom E F) :
    A.fgProjIncl.map f = f.1 := rfl

/-- Canonical lift of `A.yonedaFunctor` to `A.additiveHull → A.hilbCategory`. -/
noncomputable def yonedaAdditiveLift : CStarFunctor A.additiveHull A.hilbCategory :=
  A.yonedaFunctor.liftAdditiveHull
    (fun xs ↦ directSum fun i : Fin xs.length ↦ A.repModule (xs.get i))
    (fun xs i ↦ directSumIn (fun j : Fin xs.length ↦ A.repModule (xs.get j)) i)
    (fun _ i ↦ directSumIn_isIsometry _ i) (fun _ _ _ hne ↦ directSumIn_orthogonal _ hne)

@[simp, grind =] lemma yonedaAdditiveLift_obj (xs : List A.Obj) :
    A.yonedaAdditiveLift.obj xs = directSum (fun i : Fin xs.length ↦ A.repModule (xs.get i)) := rfl

private lemma yonedaAdditiveLift_extract {xs ys : List A.Obj}
    (f : AdditiveHullHom A xs ys) (j₀ : Fin ys.length) (i₀ : Fin xs.length) :
    A.hilbCategory.comp (A.hilbCategory.starHom (directSumIn
        (fun j : Fin ys.length ↦ A.repModule (ys.get j)) j₀))
      (A.hilbCategory.comp (A.yonedaAdditiveLift.map f)
        (directSumIn (fun i : Fin xs.length ↦ A.repModule (xs.get i)) i₀)) =
      A.yonedaFunctor.map (f.entry j₀ i₀) := by
  classical
  let H := A.hilbCategory
  let inY := fun j : Fin ys.length ↦ directSumIn (fun k ↦ A.repModule (ys.get k)) j
  let inX := fun i : Fin xs.length ↦ directSumIn (fun k ↦ A.repModule (xs.get k)) i
  let m : ∀ j i, H.Hom (A.repModule (xs.get i)) (A.repModule (ys.get j)) :=
    fun j i ↦ A.yonedaFunctor.map (f.entry j i)
  change H.comp (H.starHom (inY j₀)) (H.comp
    (∑ j, ∑ i, H.comp (inY j) (H.comp (m j i) (H.starHom (inX i)))) (inX i₀)) = m j₀ i₀
  rw [CStarCategory.sum_comp, CStarCategory.comp_sum]
  have houter : ∀ j, H.comp (H.starHom (inY j₀)) (H.comp
      (∑ i, H.comp (inY j) (H.comp (m j i) (H.starHom (inX i)))) (inX i₀)) =
      if j = j₀ then m j₀ i₀ else 0 := fun j ↦ by
    rw [CStarCategory.sum_comp, CStarCategory.comp_sum]; by_cases hjj : j = j₀
    · subst hjj; simp only [↓reduceIte]
      have hinner : ∀ i, H.comp (H.starHom (inY j)) (H.comp (H.comp (inY j)
          (H.comp (m j i) (H.starHom (inX i)))) (inX i₀)) = if i = i₀ then m j i₀ else 0 :=
        fun i ↦ by
          rw [← H.comp_assoc (H.starHom (inY j)), ← H.comp_assoc (H.starHom (inY j)),
            (H.isIsometry_iff _).mp (directSumIn_isIsometry _ j), H.idObj_comp, H.comp_assoc]
          by_cases hii : i = i₀
          · subst hii; simp only [↓reduceIte]
            rw [(H.isIsometry_iff _).mp (directSumIn_isIsometry _ i), H.comp_idObj]
          · simp only [hii, ↓reduceIte]
            rw [directSumIn_orthogonal _ (Ne.symm hii), H.comp_zero]
      simp_rw [hinner]; simp [Finset.sum_ite_eq']
    · simp only [hjj, ↓reduceIte]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [← H.comp_assoc (H.starHom (inY j₀)), ← H.comp_assoc (H.starHom (inY j₀)),
          directSumIn_orthogonal _ hjj, H.zero_comp, H.zero_comp]
  simp_rw [houter]; simp [Finset.sum_ite_eq']

private lemma yonedaAdditiveLift_isFaithful : A.yonedaAdditiveLift.IsFaithful :=
    fun {xs ys} f g hfg ↦ by
  let f' : AdditiveHullHom A xs ys := f; let g' : AdditiveHullHom A xs ys := g
  change f' = g'; ext j i; apply A.yonedaFunctor_isFaithful
  rw [← yonedaAdditiveLift_extract A f' j i, hfg, yonedaAdditiveLift_extract A g' j i]

private lemma yonedaAdditiveLift_isFull [A.HasIdentities] : A.yonedaAdditiveLift.IsFull :=
    fun {xs ys} T ↦ by
  let H := A.hilbCategory; let xs' : List A.Obj := xs; let ys' : List A.Obj := ys
  let T' : H.Hom (directSum fun k : Fin xs'.length ↦ A.repModule (xs'.get k))
      (directSum fun k : Fin ys'.length ↦ A.repModule (ys'.get k)) := T
  let inY := fun j : Fin ys'.length ↦ directSumIn (fun k ↦ A.repModule (ys'.get k)) j
  let inX := fun i : Fin xs'.length ↦ directSumIn (fun k ↦ A.repModule (xs'.get k)) i
  have hex : ∀ j i, ∃ a : A.Hom (xs'.get i) (ys'.get j),
      (A.yonedaFunctor.map a : H.Hom (A.repModule (xs'.get i)) (A.repModule (ys'.get j))) =
      H.comp (H.starHom (inY j)) (H.comp T' (inX i)) :=
    fun j i ↦ A.yonedaFunctor_isFull_of_hasIdentities _
  let f : AdditiveHullHom A xs' ys' := ⟨fun j i ↦ (hex j i).choose⟩
  refine ⟨f, ?_⟩
  let m : ∀ j i, H.Hom (A.repModule (xs'.get i)) (A.repModule (ys'.get j)) :=
    fun j i ↦ A.yonedaFunctor.map (f.entry j i)
  change ∑ j, ∑ i, H.comp (inY j) (H.comp (m j i) (H.starHom (inX i))) = T'
  have hterm : ∀ j i, H.comp (inY j) (H.comp (m j i) (H.starHom (inX i))) =
      H.comp (H.comp (inY j) (H.starHom (inY j)))
        (H.comp T' (H.comp (inX i) (H.starHom (inX i)))) := fun j i ↦ by
    rw [show m j i = _ from (hex j i).choose_spec]; simp only [H.comp_assoc]
  calc ∑ j, ∑ i, H.comp (inY j) (H.comp (m j i) (H.starHom (inX i)))
      = ∑ j, H.comp (H.comp (inY j) (H.starHom (inY j)))
          (H.comp T' (∑ i, H.comp (inX i) (H.starHom (inX i)))) :=
        Finset.sum_congr rfl fun j _ ↦ by simp_rw [hterm, ← CStarCategory.comp_sum]
    _ = T' := by
        rw [sum_directSumIn_comp_symm, H.comp_idObj, ← CStarCategory.sum_comp,
          sum_directSumIn_comp_symm, H.idObj_comp]

private lemma rangeIncl_star_comp_proj {E : RightHilbertModule A}
    {Q : A.hilbCategory.Hom E E} (hQ : A.hilbCategory.IsStarProjection Q) :
    A.hilbCategory.comp (A.hilbCategory.starHom (rangeIncl Q hQ))
      (A.hilbCategory.comp Q (rangeIncl Q hQ)) = A.hilbCategory.idObj (rangeModule Q hQ) := by
  let H := A.hilbCategory; let ι := rangeIncl Q hQ
  have hι : H.comp (H.starHom ι) ι = H.idObj _ :=
    (H.isIsometry_iff _).mp (rangeIncl_isIsometry Q hQ)
  calc H.comp (H.starHom ι) (H.comp Q ι)
      = H.comp (H.starHom ι) (H.comp (H.comp ι (H.starHom ι)) ι) := by
        rw [comp_starHom_rangeIncl Q hQ]
    _ = H.idObj _ := by rw [H.comp_assoc, ← H.comp_assoc (H.starHom ι) ι, hι, H.idObj_comp]

private noncomputable def rangeModuleConjIso {E₁ E₂ : RightHilbertModule A}
    (w : A.hilbCategory.UnitaryIso E₁ E₂) {Q₁ : A.hilbCategory.Hom E₁ E₁}
    {Q₂ : A.hilbCategory.Hom E₂ E₂} (hQ₁ : A.hilbCategory.IsStarProjection Q₁)
    (hQ₂ : A.hilbCategory.IsStarProjection Q₂)
    (hconj : Q₁ = A.hilbCategory.comp w.inv (A.hilbCategory.comp Q₂ w.hom)) :
    A.hilbCategory.UnitaryIso (rangeModule Q₁ hQ₁) (rangeModule Q₂ hQ₂) :=
  let ι₁ := rangeIncl Q₁ hQ₁; let ι₂ := rangeIncl Q₂ hQ₂
  { hom := A.hilbCategory.comp (A.hilbCategory.starHom ι₂) (A.hilbCategory.comp w.hom ι₁)
    starHom_comp_hom := by
      calc _ = A.hilbCategory.comp (A.hilbCategory.starHom ι₁)
              (A.hilbCategory.comp (A.hilbCategory.comp (A.hilbCategory.starHom w.hom)
                (A.hilbCategory.comp (A.hilbCategory.comp ι₂
                  (A.hilbCategory.starHom ι₂)) w.hom)) ι₁) := by
            simp only [A.hilbCategory.starHom_comp, A.hilbCategory.starHom_involutive,
              A.hilbCategory.comp_assoc]
        _ = A.hilbCategory.comp (A.hilbCategory.starHom ι₁) (A.hilbCategory.comp Q₁ ι₁) := by
            rw [comp_starHom_rangeIncl Q₂ hQ₂,
              show A.hilbCategory.comp (A.hilbCategory.starHom w.hom)
                (A.hilbCategory.comp Q₂ w.hom) = Q₁ from hconj.symm]
        _ = A.hilbCategory.idObj _ := rangeIncl_star_comp_proj A hQ₁
    hom_comp_starHom := by
      calc _ = A.hilbCategory.comp (A.hilbCategory.starHom ι₂)
              (A.hilbCategory.comp (A.hilbCategory.comp w.hom
                (A.hilbCategory.comp (A.hilbCategory.comp ι₁ (A.hilbCategory.starHom ι₁))
                  (A.hilbCategory.starHom w.hom))) ι₂) := by
            simp only [A.hilbCategory.starHom_comp, A.hilbCategory.starHom_involutive,
              A.hilbCategory.comp_assoc]
        _ = A.hilbCategory.comp (A.hilbCategory.starHom ι₂) (A.hilbCategory.comp Q₂ ι₂) := by
            rw [comp_starHom_rangeIncl Q₁ hQ₁, hconj]
            simp only [UnitaryIso.inv_def, A.hilbCategory.comp_assoc]
            rw [← A.hilbCategory.comp_assoc w.hom (A.hilbCategory.starHom w.hom),
              w.hom_comp_starHom, A.hilbCategory.idObj_comp,
              ← A.hilbCategory.comp_assoc w.hom (A.hilbCategory.starHom w.hom),
              w.hom_comp_starHom, A.hilbCategory.idObj_comp]
        _ = A.hilbCategory.idObj _ := rangeIncl_star_comp_proj A hQ₂ }

/-- Canonical $C^*$-functor `A.additiveHull.idempotentCompletion → A.fgProjCategory` sending
`(xs, p)` to the range module of `A.yonedaAdditiveLift.map p`. -/
noncomputable def yonedaAdditiveIdempFunctor :
    CStarFunctor A.additiveHull.idempotentCompletion A.fgProjCategory where
  obj P :=
    ⟨rangeModule _ (A.yonedaAdditiveLift.map_isStarProjection P.2.2),
      ⟨P.1.length, fun i ↦ P.1.get i, _, A.yonedaAdditiveLift.map_isStarProjection P.2.2,
        ⟨UnitaryIso.refl _ _⟩⟩⟩
  map {P₁ P₂} a :=
    ⟨A.hilbCategory.comp
      (A.hilbCategory.starHom (rangeIncl _ (A.yonedaAdditiveLift.map_isStarProjection P₂.2.2)))
      (A.hilbCategory.comp (A.yonedaAdditiveLift.map a.1)
        (rangeIncl _ (A.yonedaAdditiveLift.map_isStarProjection P₁.2.2))), trivial⟩
  map_add _ _ := Subtype.ext <| by
    simp only [IdempotentHom.add_coe, A.yonedaAdditiveLift.map_add, A.hilbCategory.add_comp,
      A.hilbCategory.comp_add]; rfl
  map_smul _ _ := Subtype.ext <| by
    simp only [IdempotentHom.smul_coe, A.yonedaAdditiveLift.map_smul, A.hilbCategory.smul_comp,
      A.hilbCategory.comp_smul]; rfl
  map_comp {P₁ P₂ P₃} b a := Subtype.ext <| by
    let H := A.hilbCategory; let F := A.yonedaAdditiveLift
    let Q₂ := F.map P₂.2.1; let hQ₂ := F.map_isStarProjection P₂.2.2
    let ι₁ := rangeIncl _ (F.map_isStarProjection P₁.2.2); let ι₂ := rangeIncl Q₂ hQ₂
    let ι₃ := rangeIncl _ (F.map_isStarProjection P₃.2.2)
    change H.comp (H.starHom ι₃) (H.comp (F.map (A.additiveHull.comp b.1 a.1)) ι₁) =
      H.comp (H.comp (H.starHom ι₃) (H.comp (F.map b.1) ι₂))
        (H.comp (H.starHom ι₂) (H.comp (F.map a.1) ι₁))
    calc _ = H.comp (H.starHom ι₃) (H.comp (H.comp (F.map b.1) (H.comp Q₂ (F.map a.1))) ι₁) := by
          conv_lhs => rw [← a.comp_left_proj]
          rw [F.map_comp, F.map_comp]
      _ = H.comp (H.starHom ι₃) (H.comp (H.comp (F.map b.1)
            (H.comp (H.comp ι₂ (H.starHom ι₂)) (F.map a.1))) ι₁) := by
          rw [comp_starHom_rangeIncl Q₂ hQ₂]
      _ = _ := by simp only [H.comp_assoc]
  map_starHom {P₁ P₂} a := Subtype.ext <| by
    let H := A.hilbCategory; let F := A.yonedaAdditiveLift
    let ι₁ := rangeIncl _ (F.map_isStarProjection P₁.2.2)
    let ι₂ := rangeIncl _ (F.map_isStarProjection P₂.2.2)
    change H.comp (H.starHom ι₁) (H.comp (F.map (A.additiveHull.starHom a.1)) ι₂) =
      H.starHom (H.comp (H.starHom ι₂) (H.comp (F.map a.1) ι₁))
    rw [F.map_starHom, H.starHom_comp, H.starHom_comp, H.starHom_involutive, H.comp_assoc]

private noncomputable def directSumCastIso {m n : ℕ} (h : m = n)
    (E₁ : Fin m → RightHilbertModule A) (E₂ : Fin n → RightHilbertModule A)
    (heq : ∀ i : Fin m, E₁ i = E₂ (i.cast h)) :
    A.hilbCategory.UnitaryIso (directSum E₁) (directSum E₂) := by
  subst h; have : E₁ = E₂ := funext heq; subst this; exact UnitaryIso.refl _ _

/-- `A.yonedaAdditiveIdempFunctor` is unital. -/
theorem yonedaAdditiveIdempFunctor_isUnitalFunctor :
    A.yonedaAdditiveIdempFunctor.IsUnitalFunctor := fun P ↦
  Subtype.ext (rangeIncl_star_comp_proj A (A.yonedaAdditiveLift.map_isStarProjection P.2.2))

/-- `A.yonedaAdditiveIdempFunctor` is faithful. -/
theorem yonedaAdditiveIdempFunctor_isFaithful :
    A.yonedaAdditiveIdempFunctor.IsFaithful := fun {P₁ P₂} a b hab ↦ by
  let H := A.hilbCategory; let F := A.yonedaAdditiveLift
  let hQ₁ := F.map_isStarProjection P₁.2.2; let hQ₂ := F.map_isStarProjection P₂.2.2
  let ι₁ := rangeIncl _ hQ₁; let ι₂ := rangeIncl _ hQ₂
  have hconj : ∀ c : A.additiveHull.idempotentCompletion.Hom P₁ P₂,
      H.comp ι₂ (H.comp (A.yonedaAdditiveIdempFunctor.map c).1 (H.starHom ι₁)) = F.map c.1 :=
    fun c ↦ by
      calc _ = H.comp (H.comp ι₂ (H.starHom ι₂))
              (H.comp (F.map c.1) (H.comp ι₁ (H.starHom ι₁))) := by
            change H.comp ι₂ (H.comp (H.comp (H.starHom ι₂) (H.comp (F.map c.1) ι₁))
              (H.starHom ι₁)) = _
            simp only [H.comp_assoc]
        _ = F.map c.1 := by
            rw [comp_starHom_rangeIncl _ hQ₂, comp_starHom_rangeIncl _ hQ₁,
              ← F.map_comp, ← F.map_comp, c.2]
  exact Subtype.ext <| yonedaAdditiveLift_isFaithful A <| by rw [← hconj a, hab, hconj b]

/-- When `A` is unital, `A.yonedaAdditiveIdempFunctor` is full. -/
theorem yonedaAdditiveIdempFunctor_isFull [A.HasIdentities] :
    A.yonedaAdditiveIdempFunctor.IsFull := fun {P₁ P₂} T ↦ by
  let H := A.hilbCategory; let F := A.yonedaAdditiveLift
  let hQ₁ := F.map_isStarProjection P₁.2.2; let hQ₂ := F.map_isStarProjection P₂.2.2
  let ι₁ := rangeIncl _ hQ₁; let ι₂ := rangeIncl _ hQ₂
  let T' : H.Hom (rangeModule _ hQ₁) (rangeModule _ hQ₂) := T.1
  let S := H.comp ι₂ (H.comp T' (H.starHom ι₁))
  obtain ⟨a₀, ha₀⟩ := yonedaAdditiveLift_isFull A S
  have hι₁ : H.comp (H.starHom ι₁) ι₁ = H.idObj _ :=
    (H.isIsometry_iff _).mp (rangeIncl_isIsometry _ hQ₁)
  have hι₂ : H.comp (H.starHom ι₂) ι₂ = H.idObj _ :=
    (H.isIsometry_iff _).mp (rangeIncl_isIsometry _ hQ₂)
  refine ⟨⟨a₀, yonedaAdditiveLift_isFaithful A <| by
    rw [F.map_comp, F.map_comp, ha₀]
    calc _ = H.comp (H.comp ι₂ (H.starHom ι₂)) (H.comp S (H.comp ι₁ (H.starHom ι₁))) := by
          rw [comp_starHom_rangeIncl _ hQ₂, comp_starHom_rangeIncl _ hQ₁]
      _ = S := by
          simp only [S, H.comp_assoc]; rw [← H.comp_assoc (H.starHom ι₂) ι₂, hι₂, H.idObj_comp,
            ← H.comp_assoc (H.starHom ι₁) ι₁, hι₁, H.idObj_comp]⟩, Subtype.ext ?_⟩
  change H.comp (H.starHom ι₂) (H.comp (F.map a₀) ι₁) = T'
  rw [ha₀]; simp only [S, H.comp_assoc]
  rw [← H.comp_assoc (H.starHom ι₂) ι₂, hι₂, H.idObj_comp, hι₁, H.comp_idObj]

/-- When `A` is unital, `A.yonedaAdditiveIdempFunctor` is unitarily essentially surjective. -/
theorem yonedaAdditiveIdempFunctor_isEssSurj [A.HasIdentities] :
    ∀ Y : A.fgProjCategory.Obj,
      ∃ P : A.additiveHull.idempotentCompletion.Obj,
        Nonempty (A.fgProjCategory.UnitaryIso (A.yonedaAdditiveIdempFunctor.obj P) Y) :=
  fun ⟨E, n, xs, Q, hQ, ⟨u⟩⟩ ↦ by
    let F := A.yonedaAdditiveLift
    let l : List A.Obj := List.ofFn xs; let l' : A.additiveHull.Obj := l
    let w₀ := directSumCastIso A List.length_ofFn
      (fun i : Fin l.length ↦ A.repModule (l.get i)) (fun i : Fin n ↦ A.repModule (xs i))
      (fun i ↦ by simp [l]; rfl)
    let Q' := A.hilbCategory.comp w₀.inv (A.hilbCategory.comp Q w₀.hom)
    have hQ' : A.hilbCategory.IsStarProjection Q' :=
      ⟨by simp only [Q', UnitaryIso.inv_def, A.hilbCategory.comp_assoc]
          rw [← A.hilbCategory.comp_assoc w₀.hom, w₀.hom_comp_starHom,
            A.hilbCategory.idObj_comp, ← A.hilbCategory.comp_assoc Q Q, hQ.1],
       by simp only [Q', UnitaryIso.inv_def, A.hilbCategory.starHom_comp,
            A.hilbCategory.starHom_involutive, hQ.2, A.hilbCategory.comp_assoc]⟩
    obtain ⟨p, hp_eq⟩ := yonedaAdditiveLift_isFull A (x := l') (y := l') Q'
    have hp : A.additiveHull.IsStarProjection p :=
      ⟨yonedaAdditiveLift_isFaithful A (by rw [F.map_comp, hp_eq]; exact hQ'.1),
       yonedaAdditiveLift_isFaithful A (by rw [F.map_starHom, hp_eq]; exact hQ'.2)⟩
    let P : A.additiveHull.idempotentCompletion.Obj := ⟨l', ⟨p, hp⟩⟩
    let uFull := (rangeModuleConjIso A w₀ (F.map_isStarProjection P.2.2) hQ hp_eq).trans u
    exact ⟨P, ⟨⟨⟨uFull.hom, trivial⟩, Subtype.ext uFull.starHom_comp_hom,
      Subtype.ext uFull.hom_comp_starHom⟩⟩⟩

/-- For any unital $C^*$-category `A`, the idempotent completion of its additive hull is
unitarily equivalent to the full subcategory of finitely generated projective right Hilbert
`A`-modules (`\label{unitalyoneda}`). -/
noncomputable def additiveHullIdempotentCompletionEquivFgProj [A.HasIdentities] :
    UnitaryEquivalence A.additiveHull.idempotentCompletion A.fgProjCategory :=
  A.yonedaAdditiveIdempFunctor.toUnitaryEquivalence
    A.yonedaAdditiveIdempFunctor_isUnitalFunctor A.yonedaAdditiveIdempFunctor_isFaithful
    A.yonedaAdditiveIdempFunctor_isFull A.yonedaAdditiveIdempFunctor_isEssSurj

end FGProj
end YonedaEmbedding

/-! ### Yoneda lemma for Hilbert modules and ideal generation -/

namespace AdjointableOp

section YonedaLemma

variable {A : CStarCategory.{u, v}} {E F G : RightHilbertModule A}

/-- The Yoneda operator $\epsilon_f : h_x \to F$ attached to `f : F.carrier x`, mapping
`a ↦ F.act f a` with adjoint `f' ↦ F.inner f f'` (`\label{contrayoneda}`). -/
noncomputable def yonedaOp {x : A.Obj} (f : F.carrier x) : AdjointableOp (A.repModule x) F :=
  ofAdjoint
    (fun y ↦ ContinuousLinearMap.mk
      { toFun := fun a : (A.repModule x).carrier y ↦ F.act f a
        map_add' := fun a₁ a₂ ↦ F.act_add_right f a₁ a₂
        map_smul' := fun c a ↦ F.act_smul_right c f a }
      (F.actCLM (x := y) (y := x) f).continuous)
    (fun y ↦ ContinuousLinearMap.mk
      { toFun := fun f' : F.carrier y ↦ (F.inner f f' : (A.repModule x).carrier y)
        map_add' := fun f₁ f₂ ↦ F.inner_add_right f f₁ f₂
        map_smul' := fun c f' ↦ F.inner_smul_right c f f' }
      (F.innerSL (x := y) (y := x) f).continuous)
    (fun {y z} a f' ↦ by
      let a' : A.Hom z x := a
      change F.inner (F.act f a') f' = A.comp (A.starHom a') (F.inner f f'); rw [F.inner_act_left])
    ⟨‖f‖, fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun a ↦ F.norm_act_le f a⟩

lemma yonedaOp_app {x : A.Obj} (f : F.carrier x) (y : A.Obj)
    (a : (A.repModule x).carrier y) : (yonedaOp f).app y a = F.act f a := by
  change ((ofAdjoint _ _ _ _).app y) a = _; rw [ofAdjoint_app]; rfl

lemma yonedaOp_adj {x : A.Obj} (f : F.carrier x) (y : A.Obj) (f' : F.carrier y) :
    (yonedaOp f).adj y f' = F.inner f f' := by
  change ((ofAdjoint _ _ _ _).adj y) f' = _; rw [ofAdjoint_adj]; rfl

@[simp, grind =] lemma yonedaOp_zero {x : A.Obj} : yonedaOp (0 : F.carrier x) = 0 := by
  ext y a; rw [yonedaOp_app, zero_app, zero_apply]; exact F.act_zero_left a

@[simp, grind =] lemma yonedaOp_add {x : A.Obj} (f₁ f₂ : F.carrier x) :
    yonedaOp (f₁ + f₂) = yonedaOp f₁ + yonedaOp f₂ := by
  ext y a; rw [add_app, add_apply, yonedaOp_app, yonedaOp_app, yonedaOp_app]
  exact F.act_add_left ..

@[simp, grind =] lemma yonedaOp_neg {x : A.Obj} (f : F.carrier x) :
    yonedaOp (-f) = -yonedaOp f := by
  ext y a; rw [neg_app, neg_apply, yonedaOp_app, yonedaOp_app]; exact F.act_neg_left f a

@[simp, grind =] lemma yonedaOp_sub {x : A.Obj} (f₁ f₂ : F.carrier x) :
    yonedaOp (f₁ - f₂) = yonedaOp f₁ - yonedaOp f₂ := by
  ext y a; rw [sub_app, sub_apply, yonedaOp_app, yonedaOp_app, yonedaOp_app]
  exact F.act_sub_left ..

@[simp, grind =] lemma yonedaOp_smul {x : A.Obj} (c : ℂ) (f : F.carrier x) :
    yonedaOp (c • f) = c • yonedaOp f := by
  ext y a; rw [smul_app, smul_apply, yonedaOp_app, yonedaOp_app]; exact F.act_smul_left c f a

/-- Naturality of `yonedaOp` in the Hilbert module argument (`\label{contrayoneda}`). -/
@[simp, grind =] theorem comp_yonedaOp (T : AdjointableOp F G) {x : A.Obj} (f : F.carrier x) :
    T.comp (yonedaOp f) = yonedaOp (T.app x f) := by
  ext y a; rw [comp_app, yonedaOp_app, yonedaOp_app]; exact T.map_act f a

/-- Naturality of `yonedaOp` in the object argument (`\label{contrayoneda}`). -/
@[simp, grind =] theorem yonedaOp_comp_yonedaFunctor {x' x : A.Obj} (f : F.carrier x)
    (b : A.Hom x' x) : (yonedaOp f).comp (A.yonedaFunctor.map b) = yonedaOp (F.act f b) := by
  ext y a; let mb : AdjointableOp (A.repModule x') (A.repModule x) := A.yonedaFunctor.map b
  let a' : (A.repModule x').carrier y := a
  change ((yonedaOp f).comp mb).app y a' = (yonedaOp (F.act f b)).app y a'
  rw [comp_app, yonedaOp_app, yonedaOp_app]
  exact (congrArg (F.act f) (yonedaFunctor_map_app A b y a')).trans (F.act_comp f b a').symm

/-- Every single-rank operator out of `A.repModule x` is a Yoneda operator. -/
lemma rankOne_repModule_eq_yonedaOp {x y : A.Obj} (f : F.carrier y)
    (a : (A.repModule x).carrier y) :
    rankOne (E := A.repModule x) f a = yonedaOp (F.act f (A.starHom a)) := by
  ext z b; rw [rankOne_app, yonedaOp_app]; exact (F.act_comp f (A.starHom a) b).symm

/-- Every Yoneda operator `yonedaOp f` is compact (in fact, single-rank). -/
theorem yonedaOp_isCompact {x : A.Obj} (f : F.carrier x) : (yonedaOp f).IsCompact := by
  obtain ⟨f', a, rfl⟩ := F.toLargeRightHilbertModule.exists_act_eq f
  let astar : (A.repModule x).carrier x := A.starHom a
  rw [show yonedaOp (F.act f' a) = rankOne (E := A.repModule x) f' astar by
    rw [rankOne_repModule_eq_yonedaOp, show A.starHom astar = a from A.starHom_involutive a]]
  exact isCompact_rankOne (E := A.repModule x) f' astar

/-- The Yoneda assignment `f ↦ yonedaOp f` is isometric (`\label{Yoneda}`). -/
@[simp, grind =] theorem norm_yonedaOp {x : A.Obj} (f : F.carrier x) : ‖yonedaOp f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [← norm_toLarge]
    exact LargeAdjointableOp.norm_le_of_forall (norm_nonneg f) fun y ↦
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun a ↦ by
        change ‖(yonedaOp f).app y a‖ ≤ ‖f‖ * ‖a‖; rw [yonedaOp_app]; exact F.norm_act_le f a
  · have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
    have : (CStarAlgebra.approximateUnit (A.Hom x x)).NeBot := hl.toIsApproximateUnit.neBot
    refine le_of_tendsto
      (F.toLargeRightHilbertModule.tendsto_act_approxUnit f hl.toIsApproximateUnit).norm
      (hl.eventually_norm.mono fun u hu ↦ ?_)
    let u' : (A.repModule x).carrier x := u
    calc ‖F.act f u‖ = ‖(yonedaOp f).app x u'‖ := by rw [yonedaOp_app]
      _ ≤ ‖yonedaOp f‖ * ‖u'‖ := (yonedaOp f).le_opNorm u'
      _ ≤ ‖yonedaOp f‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ = ‖yonedaOp f‖ := mul_one _

/-- The Yoneda linear isometry `F.carrier x →ₗᵢ[ℂ] A.kHilbCategory.Hom (A.repModule x) F`. -/
noncomputable def yonedaOpLinearIsometry (x : A.Obj) (F : RightHilbertModule A) :
    F.carrier x →ₗᵢ[ℂ] A.kHilbCategory.Hom (A.repModule x) F where
  toFun f := ⟨yonedaOp f, yonedaOp_isCompact f⟩
  map_add' f₁ f₂ := Subtype.ext (yonedaOp_add f₁ f₂)
  map_smul' c f := Subtype.ext (yonedaOp_smul c f)
  norm_map' f := norm_yonedaOp f

/-- **Yoneda Lemma for Hilbert Modules**: canonical $\mathbb{C}$-linear isometric isomorphism
$\eta : \mathcal{K}(h_x, F) \simeq_{\mathrm{li}} F(x)$ with inverse `f ↦ yonedaOp f`
(`\label{Yoneda}`, `\label{contrayoneda}`). -/
noncomputable def yonedaCompactEquiv (x : A.Obj) (F : RightHilbertModule A) :
    A.kHilbCategory.Hom (A.repModule x) F ≃ₗᵢ[ℂ] F.carrier x :=
  (LinearIsometryEquiv.ofSurjective (yonedaOpLinearIsometry x F) fun K ↦ by
    have hIso : Isometry (fun f : F.carrier x ↦ yonedaOp f) := Isometry.of_dist_eq fun f₁ f₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← yonedaOp_sub, norm_yonedaOp]
    obtain ⟨f, hf⟩ := (finiteRankSubmodule (A.repModule x) F).topologicalClosure_minimal
      (Submodule.span_le.mpr <| by
        rintro _ ⟨y, f, a, rfl⟩
        exact ⟨F.act f (A.starHom a), (rankOne_repModule_eq_yonedaOp f a).symm⟩ :
        finiteRankSubmodule (A.repModule x) F ≤ LinearMap.range
          ((compactSubmodule (A.repModule x) F).subtype.comp
            (yonedaOpLinearIsometry x F).toLinearMap))
      hIso.isUniformInducing.isComplete_range.isClosed K.2
    exact ⟨f, Subtype.ext hf⟩).symm

@[simp, grind =] lemma yonedaCompactEquiv_symm_coe (x : A.Obj) (F : RightHilbertModule A)
    (f : F.carrier x) : ((yonedaCompactEquiv x F).symm f).1 = yonedaOp f := rfl

@[simp, grind =] lemma yonedaCompactEquiv_yonedaOp {x : A.Obj} (f : F.carrier x) :
    yonedaCompactEquiv x F ⟨yonedaOp f, yonedaOp_isCompact f⟩ = f :=
  (yonedaCompactEquiv x F).apply_symm_apply f

@[simp, grind =] lemma yonedaOp_yonedaCompactEquiv (x : A.Obj)
    (K : A.kHilbCategory.Hom (A.repModule x) F) : yonedaOp (yonedaCompactEquiv x F K) = K.1 :=
  congrArg Subtype.val ((yonedaCompactEquiv x F).symm_apply_apply K)

/-- Formula for `yonedaCompactEquiv` on single-rank operators:
$\eta(\theta_y^{f,a}) = f \cdot a^*$ (`\label{Yoneda}`). -/
@[simp, grind =] theorem yonedaCompactEquiv_rankOne {x y : A.Obj} (f : F.carrier y)
    (a : A.Hom y x) :
    yonedaCompactEquiv x F
      ⟨rankOne (E := A.repModule x) f a, rankOne_mem_compactSubmodule (E := A.repModule x) f a⟩ =
      F.act f (A.starHom a) := by
  rw [show (⟨rankOne (E := A.repModule x) f a,
      rankOne_mem_compactSubmodule (E := A.repModule x) f a⟩ :
      A.kHilbCategory.Hom (A.repModule x) F) =
      (yonedaCompactEquiv x F).symm (F.act f (A.starHom a)) from
    Subtype.ext (rankOne_repModule_eq_yonedaOp f a), (yonedaCompactEquiv x F).apply_symm_apply]

/-- Naturality of `yonedaCompactEquiv` under postcomposition with `T : AdjointableOp F G`. -/
theorem yonedaCompactEquiv_comp_left {x : A.Obj} (T : AdjointableOp F G)
    (K : A.kHilbCategory.Hom (A.repModule x) F) :
    yonedaCompactEquiv x G ⟨T.comp K.1, IsCompact.comp_left T K.2⟩ =
      T.app x (yonedaCompactEquiv x F K) :=
  (yonedaCompactEquiv x G).symm.injective <| Subtype.ext <| by
    simp [yonedaCompactEquiv_symm_coe, ← comp_yonedaOp]

/-- Naturality of `yonedaCompactEquiv` under precomposition with `A.yonedaFunctor.map b`. -/
theorem yonedaCompactEquiv_comp_yonedaFunctor {x' x : A.Obj} (b : A.Hom x' x)
    (K : A.kHilbCategory.Hom (A.repModule x) F) :
    yonedaCompactEquiv x' F ⟨K.1.comp (A.yonedaFunctor.map b), IsCompact.comp_right K.2 _⟩ =
      F.act (yonedaCompactEquiv x F K) b :=
  (yonedaCompactEquiv x' F).symm.injective <| Subtype.ext <| by
    simp [yonedaCompactEquiv_symm_coe, ← yonedaOp_comp_yonedaFunctor]

/-- Factorization of a single-rank operator through a representable module:
$\theta_x^{f,e} = \epsilon_f \circ \epsilon_e^*$ (`\label{singlerank}`). -/
theorem rankOne_eq_yonedaOp_comp_symm {x : A.Obj} (f : F.carrier x) (e : E.carrier x) :
    rankOne f e = (yonedaOp f).comp (yonedaOp e).symm := by
  ext y e'; rw [rankOne_app, comp_app, symm_app, yonedaOp_adj]
  exact (yonedaOp_app f y (E.inner e e')).symm

/-- Single-rank operators $\theta_x^{f,e}$ are precisely composites $E \to h_x \to F$ of two
compact operators (`\label{singlerank}`). -/
theorem isRankOne_iff_factors_repModule {x : A.Obj} (T : AdjointableOp E F) :
    (∃ (f : F.carrier x) (e : E.carrier x), T = rankOne f e) ↔
      ∃ (S : AdjointableOp (A.repModule x) F) (R : AdjointableOp E (A.repModule x)),
        S.IsCompact ∧ R.IsCompact ∧ T = S.comp R :=
  ⟨fun ⟨f, e, h⟩ ↦ ⟨yonedaOp f, (yonedaOp e).symm, yonedaOp_isCompact f,
      (yonedaOp_isCompact e).symm, h ▸ rankOne_eq_yonedaOp_comp_symm f e⟩,
   fun ⟨S, R, hS, hR, h⟩ ↦ ⟨yonedaCompactEquiv x F ⟨S, hS⟩,
      yonedaCompactEquiv x E ⟨R.symm, hR.symm⟩,
      by rw [h, rankOne_eq_yonedaOp_comp_symm, yonedaOp_yonedaCompactEquiv,
        yonedaOp_yonedaCompactEquiv, symm_symm]⟩⟩

end YonedaLemma
end AdjointableOp

/-- The ideal `A.kHilbIdeal` is generated by the image of `A.yonedaFunctor`: `compactSubmodule E F`
is the norm closure of the linear span of composites `S ∘ ι(a) ∘ R` (`\label{yonedagenerate}`). -/
theorem kHilbIdeal_eq_generated_yoneda (A : CStarCategory.{u, v}) (E F : RightHilbertModule A) :
    AdjointableOp.compactSubmodule E F =
      (Submodule.span ℂ
        { T : AdjointableOp E F |
          ∃ (x y : A.Obj) (R : AdjointableOp E (A.repModule x)) (a : A.Hom x y)
            (S : AdjointableOp (A.repModule y) F),
            T = S.comp ((A.yonedaFunctor.map a).comp R) }).topologicalClosure :=
  le_antisymm
    ((AdjointableOp.finiteRankSubmodule E F).topologicalClosure_minimal
      (Submodule.span_le.mpr <| by
        rintro _ ⟨x, f, e, rfl⟩
        obtain ⟨f', a, rfl⟩ := F.toLargeRightHilbertModule.exists_act_eq f
        exact Submodule.le_topologicalClosure _ <| Submodule.subset_span
          ⟨x, x, (AdjointableOp.yonedaOp e).symm, a, AdjointableOp.yonedaOp f', by
            rw [AdjointableOp.rankOne_eq_yonedaOp_comp_symm,
              ← AdjointableOp.yonedaOp_comp_yonedaFunctor]
            exact A.hilbCategory.comp_assoc _ _ _⟩)
      (Submodule.isClosed_topologicalClosure _))
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
        rintro _ ⟨x, y, R, a, S, rfl⟩
        exact ((A.yonedaFunctor_map_isCompact a).comp_right R).comp_left S)
      (AdjointableOp.isClosed_compactSubmodule E F))

/-- Lattice formulation of `\label{yonedagenerate}`: any $C^*$-ideal of `A.hilbCategory` containing
the image of `A.yonedaFunctor` contains `A.kHilbIdeal`. -/
theorem kHilbIdeal_le_of_yonedaFunctor_mem (A : CStarCategory.{u, v})
    (I : CStarIdeal A.hilbCategory)
    (hI : ∀ ⦃x y : A.Obj⦄ (a : A.Hom x y),
      A.yonedaFunctor.map a ∈ I.hom (A.repModule x) (A.repModule y)) :
    A.kHilbIdeal ≤ I := fun E F ↦ by
  change AdjointableOp.compactSubmodule E F ≤ I.hom E F; rw [A.kHilbIdeal_eq_generated_yoneda E F]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (I.isClosed_hom E F)
  rintro _ ⟨x, y, R, a, S, rfl⟩; exact I.comp_mem_left S (I.comp_mem_right R (hI a))

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open scoped ZeroAtInfty

private noncomputable def natIndicatorC0 (n : ℕ) : C₀(ℕ, ℂ) where
  toFun k := if k ≤ n then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact tendsto_nhds_of_eventually_eq <|
      (Filter.eventually_gt_atTop n).mono fun k hk ↦ by simp [not_le.mpr hk]

private lemma no_left_identity_zeroAtInfty_nat (u : C₀(ℕ, ℂ)) (hmul : ∀ b : C₀(ℕ, ℂ), u * b = b) :
    False :=
  one_ne_zero <| tendsto_nhds_unique
    ((tendsto_const_nhds (x := (1 : ℂ))).congr fun n ↦ by
      simpa [natIndicatorC0] using
        (congrArg (fun f : C₀(ℕ, ℂ) ↦ f n) (hmul (natIndicatorC0 n))).symm)
    (by simpa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using
      ZeroAtInftyContinuousMapClass.zero_at_infty u)

/-- Positive `[Nontrivial]` non-vacuity witness: on `ofCStarAlgebra ℂ`, the identity operator on
the nontrivial representable module is compact (rank-one), and the Yoneda functor is full. -/
theorem isCompact_id_repModule_complex :
    let A := ofCStarAlgebra.{0, 0} ℂ
    let E := A.repModule PUnit.unit
    Nontrivial (E.carrier PUnit.unit) ∧
      (AdjointableOp.id E).IsCompact ∧ A.yonedaFunctor.IsFull := by
  intro A E; let x0 : A.Obj := PUnit.unit; let one : E.carrier x0 := (1 : ℂ)
  refine ⟨inferInstanceAs (Nontrivial ℂ), ?_, A.yonedaFunctor_isFull_of_hasIdentities⟩
  rw [show AdjointableOp.id E = AdjointableOp.rankOne (E := E) (F := E) one one by
    ext y c; have hy : y = x0 := by cases y; rfl
    subst hy; rw [AdjointableOp.id_app, AdjointableOp.rankOne_app]
    let c' : ℂ := c; change c' = (1 : ℂ) * (star (1 : ℂ) * c'); simp]
  exact AdjointableOp.isCompact_rankOne _ _

/-- Negative `[Nontrivial]` non-vacuity and sharpness witness: on the non-unital $C^*$-category
`ofCStarAlgebra C₀(ℕ, ℂ)`, the identity on the nontrivial representable module is not compact,
and the Yoneda functor fails to be full. -/
theorem not_isCompact_id_repModule_zeroAtInfty_nat :
    let A := ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)
    let E := A.repModule PUnit.unit
    Nontrivial (E.carrier PUnit.unit) ∧
      ¬ (AdjointableOp.id E).IsCompact ∧ ¬ A.yonedaFunctor.IsFull := by
  intro A E; let x0 : A.Obj := PUnit.unit
  have hnt : Nontrivial (E.carrier x0) :=
    ⟨⟨(natIndicatorC0 0 : C₀(ℕ, ℂ)), (0 : C₀(ℕ, ℂ)), fun h ↦ by
      have h0 := congrArg (fun f : C₀(ℕ, ℂ) ↦ f 0) h; simp [natIndicatorC0] at h0⟩⟩
  have hnotRange : AdjointableOp.id E ∉ Set.range (@A.yonedaFunctor.map x0 x0) := by
    rintro ⟨u, hu⟩; let u' : C₀(ℕ, ℂ) := u
    refine no_left_identity_zeroAtInfty_nat u' fun b ↦ ?_
    let b' : E.carrier x0 := b
    exact (yonedaFunctor_map_app A u x0 b').symm.trans
      ((congrArg (fun T : AdjointableOp E E ↦ T.app x0 b') hu).trans (AdjointableOp.id_app x0 b'))
  refine ⟨hnt, fun hcomp ↦ hnotRange ?_, fun hfull ↦ hnotRange (hfull (AdjointableOp.id E))⟩
  rw [A.range_yonedaFunctor_map x0 x0]; exact hcomp

end Witnesses

end CStarCategory
