/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import PaperLib.Geometry.Riemannian.NashCorollaries
public import TauCeti.Geometry.Manifold.Riemannian.Section

import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.VectorBundle.Bilinear

/-!
# Metric Splitting, Diagonal Pairing, and Equivariant Metric Perturbation

This module develops Riemannian infrastructure for orthogonal product pairing under metric
decompositions `g = g₁ + f₂^* g_{ℝ^{N₂}}` and small equivariant metric perturbations on manifolds
admitting smooth cocompact isometric group actions.

All results are proved unconditionally in PaperLib under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `RiemannianGeometry.pullbackEuclideanBilinearSection`: the pullback of the standard Euclidean
  inner product along a `C^∞` map `ψ : M → ℝ^k`, packaged as a `C^∞` symmetric bilinear section
  on `TM`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.isIsometricImmersion_prod_of_add_inner`: if `f₁ : M → ℝ^{N₁}`
  is a `C^∞` isometric immersion for `g₁` and
  `g₁.inner x v w + ⟪d(f₂)_x v, d(f₂)_x w⟫ = g.inner x v w`, then the paired map
  `x ↦ (f₁ x, f₂ x) ∈ ℝ^{N₁ + N₂}` is a `C^∞` isometric immersion for `g`.
* `Bundle.ContMDiffRiemannianMetric.isIsometricEmbedding_prod_of_add_inner_of_isEmbedding`: upgrades
  the paired map to a `C^∞` isometric embedding whenever `x ↦ (f₁ x, f₂ x)` is a topological
  embedding.
* `RiemannianGeometry.pullbackEuclideanBilinearSection_apply`,
  `RiemannianGeometry.pullbackEuclideanBilinearSection_mem_symmetric`,
  `RiemannianGeometry.pullbackEuclideanBilinearSection_inv`: evaluation, symmetry, and
  `Γ`-invariance of `RiemannianGeometry.pullbackEuclideanBilinearSection`.
* `Bundle.ContMDiffRiemannianMetric.exists_sub_pullback_euclidean_metric_of_compactQuotient`: when a
  group `Γ` acts smoothly and cocompactly by isometries on `(M, g)` and `ψ : M → ℝ^k` is `C^∞` and
  `Γ`-equivariant for an isometric action of `Γ` on `ℝ^k`, there exists `ε > 0` such that
  `g₁ = g - ε^2 · ψ^* g_{ℝ^k}` is a `Γ`-invariant `C^∞` Riemannian metric on `M`.

## References

* J. Nash, *The imbedding problem for Riemannian manifolds*, Ann. of Math. (2) **63** (1956),
  no. 1, 20–63, doi:10.2307/1969989.
* M. Günther, *Zum Einbettungssatz von J. Nash*, Math. Nachr. **144** (1989), 165–187,
  doi:10.1002/mana.19891440113.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, doi:10.1007/978-3-319-91755-9.

## Tags

Riemannian manifold, metric splitting, isometric immersion, isometric embedding,
equivariant perturbation, bilinear section
-/

public section

open Bundle Function Manifold Metric Set Topology TauCeti
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold TauCeti

noncomputable section

/-! ### Diagonal pairing under metric splitting -/

namespace Bundle.ContMDiffRiemannianMetric

section DiagonalPairing

private def prodInlLinearIsometry (N₁ N₂ : ℕ) :
    EuclideanSpace ℝ (Fin N₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N₁ + N₂)) :=
  (euclideanSpaceProdLinearIsometryEquiv N₁ N₂).toLinearIsometry.comp
    { toLinearMap :=
        ({ toFun := fun v ↦ WithLp.toLp 2 (v, (0 : EuclideanSpace ℝ (Fin N₂)))
           map_add' := fun _ _ ↦ (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))
           map_smul' := fun _ _ ↦ (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp)) } :
          EuclideanSpace ℝ (Fin N₁) →ₗ[ℝ]
            WithLp 2 (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)))
      norm_map' := fun v ↦ by
        change ‖WithLp.toLp 2 (v, (0 : EuclideanSpace ℝ (Fin N₂)))‖ = ‖v‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        simp }

private def prodInrLinearIsometry (N₁ N₂ : ℕ) :
    EuclideanSpace ℝ (Fin N₂) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N₁ + N₂)) :=
  (euclideanSpaceProdLinearIsometryEquiv N₁ N₂).toLinearIsometry.comp
    { toLinearMap :=
        ({ toFun := fun w ↦ WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin N₁)), w)
           map_add' := fun _ _ ↦ (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))
           map_smul' := fun _ _ ↦ (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp)) } :
          EuclideanSpace ℝ (Fin N₂) →ₗ[ℝ]
            WithLp 2 (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)))
      norm_map' := fun w ↦ by
        change ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin N₁)), w)‖ = ‖w‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        simp }

private lemma prodInlLinearIsometry_apply {N₁ N₂ : ℕ} (a : EuclideanSpace ℝ (Fin N₁)) :
    prodInlLinearIsometry N₁ N₂ a =
      euclideanSpaceProdLinearIsometryEquiv N₁ N₂ (WithLp.toLp 2 (a, 0)) :=
  rfl

private lemma prodInrLinearIsometry_apply {N₁ N₂ : ℕ} (b : EuclideanSpace ℝ (Fin N₂)) :
    prodInrLinearIsometry N₁ N₂ b =
      euclideanSpaceProdLinearIsometryEquiv N₁ N₂ (WithLp.toLp 2 (0, b)) :=
  rfl

private lemma inner_prodInlLinearIsometry_prodInrLinearIsometry {N₁ N₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin N₁)) (b : EuclideanSpace ℝ (Fin N₂)) :
    Inner.inner ℝ (prodInlLinearIsometry N₁ N₂ a) (prodInrLinearIsometry N₁ N₂ b) = 0 := by
  rw [prodInlLinearIsometry_apply, prodInrLinearIsometry_apply,
    (euclideanSpaceProdLinearIsometryEquiv N₁ N₂).inner_map_map, WithLp.prod_inner_apply]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- If `f₁ : M → ℝ^{N₁}` is a `C^∞` isometric immersion for `g₁` and `f₂ : M → ℝ^{N₂}` is `C^∞`
such that `g₁.inner x v w + ⟪mvfderiv I f₂ x v, mvfderiv I f₂ x w⟫ = g.inner x v w`, then the
paired map into `ℝ^{N₁ + N₂}` is a `C^∞` isometric immersion for `g`. -/
theorem isIsometricImmersion_prod_of_add_inner
    (g g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {N₁ N₂ : ℕ} {f₁ : M → EuclideanSpace ℝ (Fin N₁)} {f₂ : M → EuclideanSpace ℝ (Fin N₂)}
    (hf₁ : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N₁)) ∞ f₁)
    (hf₂ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N₂)) ∞ f₂)
    (hsplit : ∀ (x : M) (v w : TangentSpace I x),
      g₁.inner x v w + Inner.inner ℝ (mvfderiv I f₂ x v) (mvfderiv I f₂ x w) = g.inner x v w) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin (N₁ + N₂))) ∞
      (fun x : M ↦ euclideanSpaceProdLinearIsometryEquiv N₁ N₂ (WithLp.toLp 2 (f₁ x, f₂ x))) := by
  have hf₁_cmd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N₁)) ∞ f₁ := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    exact hf₁.contMDiff
  have hf₁_inner (x : M) (v w : TangentSpace I x) :
      Inner.inner ℝ (mvfderiv I f₁ x v) (mvfderiv I f₁ x w) = g₁.inner x v w := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
    rw [← inner_mfderiv_eq_inner_mvfderiv]
    exact hf₁.inner_mfderiv x v w
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let L₁ := prodInlLinearIsometry N₁ N₂
  let L₂ := prodInrLinearIsometry N₁ N₂
  let u : M → EuclideanSpace ℝ (Fin (N₁ + N₂)) :=
    fun x ↦ euclideanSpaceProdLinearIsometryEquiv N₁ N₂ (WithLp.toLp 2 (f₁ x, f₂ x))
  -- Step 1: Decompose `u = L₁ ∘ f₁ + L₂ ∘ f₂` into smooth orthogonal summands.
  have hu_eq : u = fun x ↦ L₁ (f₁ x) + L₂ (f₂ x) := by
    funext x
    simp only [u, L₁, L₂, prodInlLinearIsometry_apply, prodInrLinearIsometry_apply]
    rw [← map_add]
    congr 1
    apply (WithLp.ext_iff 2).mpr
    simp
  have hu_cmd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (N₁ + N₂))) ∞ u := by
    rw [hu_eq]
    exact (L₁.toContinuousLinearMap.contDiff.contMDiff.comp hf₁_cmd).add
      (L₂.toContinuousLinearMap.contDiff.contMDiff.comp hf₂)
  -- Step 2: Compute `du` and verify the inner-product preservation identity.
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨hu_cmd, fun x v w ↦ ?_⟩
  have hmv_u (t : TangentSpace I x) :
      mvfderiv I u x t = L₁ (mvfderiv I f₁ x t) + L₂ (mvfderiv I f₂ x t) := by
    have hd₁ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (N₁ + N₂)))
        (fun y ↦ L₁ (f₁ y)) x :=
      (L₁.toContinuousLinearMap.contDiff.contMDiff.comp hf₁_cmd).mdifferentiableAt (by simp)
    have hd₂ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (N₁ + N₂)))
        (fun y ↦ L₂ (f₂ y)) x :=
      (L₂.toContinuousLinearMap.contDiff.contMDiff.comp hf₂).mdifferentiableAt (by simp)
    have hadd := mvfderiv_fun_add hd₁ hd₂
    rw [hu_eq, DFunLike.congr_fun hadd t, FunLike.coe_add, Pi.add_apply]
    exact congrArg₂ (· + ·)
      (mvfderiv_comp_hasFDerivAt L₁.toContinuousLinearMap.hasFDerivAt
        (hf₁_cmd.mdifferentiableAt (by simp)) t)
      (mvfderiv_comp_hasFDerivAt L₂.toContinuousLinearMap.hasFDerivAt
        (hf₂.mdifferentiableAt (by simp)) t)
  have horth₁₂ := inner_prodInlLinearIsometry_prodInrLinearIsometry (N₁ := N₁) (N₂ := N₂)
  have horth₂₁ (b : EuclideanSpace ℝ (Fin N₂)) (a : EuclideanSpace ℝ (Fin N₁)) :
      Inner.inner ℝ (L₂ b) (L₁ a) = 0 := by
    rw [real_inner_comm, horth₁₂]
  rw [inner_mfderiv_eq_inner_mvfderiv, hmv_u v, hmv_u w, inner_add_left, inner_add_right,
    inner_add_right, L₁.inner_map_map, L₂.inner_map_map, horth₁₂, horth₂₁, add_zero, zero_add,
    hf₁_inner x v w, hsplit x v w]
  rfl

/-- Diagonal pairing upgrade to a `C^∞` isometric embedding when the paired map is a topological
embedding. -/
theorem isIsometricEmbedding_prod_of_add_inner_of_isEmbedding
    (g g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {N₁ N₂ : ℕ} {f₁ : M → EuclideanSpace ℝ (Fin N₁)} {f₂ : M → EuclideanSpace ℝ (Fin N₂)}
    (hf₁ : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N₁)) ∞ f₁)
    (hf₂ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N₂)) ∞ f₂)
    (hsplit : ∀ (x : M) (v w : TangentSpace I x),
      g₁.inner x v w + Inner.inner ℝ (mvfderiv I f₂ x v) (mvfderiv I f₂ x w) = g.inner x v w)
    (hemb : IsEmbedding fun x : M ↦ (f₁ x, f₂ x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (N₁ + N₂))) ∞
      (fun x : M ↦ euclideanSpaceProdLinearIsometryEquiv N₁ N₂ (WithLp.toLp 2 (f₁ x, f₂ x))) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding]
  refine ⟨g.isIsometricImmersion_prod_of_add_inner g₁ hf₁ hf₂ hsplit, ?_⟩
  let h : (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) →
      EuclideanSpace ℝ (Fin (N₁ + N₂)) :=
    fun p ↦ euclideanSpaceProdLinearIsometryEquiv N₁ N₂ (WithLp.toLp 2 p)
  have hh_emb : IsEmbedding h :=
    (euclideanSpaceProdLinearIsometryEquiv N₁ N₂).toHomeomorph.isEmbedding.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin N₁))
        (EuclideanSpace ℝ (Fin N₂))).symm.toHomeomorph.isEmbedding
  exact hh_emb.comp hemb

end DiagonalPairing

end Bundle.ContMDiffRiemannianMetric

/-! ### Pullback Euclidean bilinear sections and compact equivariant perturbations -/

namespace RiemannianGeometry

section PullbackBilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pullback of the standard Euclidean metric on `ℝ^k` along any `C^∞` map `ψ : M → ℝ^k`,
packaged as a `C^∞` symmetric bilinear section on `TM`. -/
@[expose] def pullbackEuclideanBilinearSection {k : ℕ} (ψ : M → EuclideanSpace ℝ (Fin k))
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ ψ) :
    Manifold.BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ where
  toFun x :=
    (ContinuousLinearMap.precomp ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ψ x)).comp
      (((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin k))).inner (ψ x)).comp
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ψ x))
  contMDiff_toFun x₀ :=
    Bundle.contMDiffAt_bilinearForm_pullback
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin k))).contMDiff (ψ x₀) |>.of_le le_top)
      (hψ x₀)

/-- Evaluation formula for `RiemannianGeometry.pullbackEuclideanBilinearSection`. -/
@[simp]
theorem pullbackEuclideanBilinearSection_apply {k : ℕ} (ψ : M → EuclideanSpace ℝ (Fin k))
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ ψ) (x : M)
    (v w : TangentSpace I x) :
    pullbackEuclideanBilinearSection ψ hψ x v w =
      inner ℝ (mvfderiv I ψ x v) (mvfderiv I ψ x w) := by
  change ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin k))).inner (ψ x))
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ψ x v)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ψ x w) = _
  rw [← inner_mfderiv_eq_inner_mvfderiv]
  rfl

/-- `RiemannianGeometry.pullbackEuclideanBilinearSection` is symmetric. -/
theorem pullbackEuclideanBilinearSection_mem_symmetric {k : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin k))
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ ψ) :
    pullbackEuclideanBilinearSection ψ hψ ∈
      (Manifold.symmetricBilinearSections (IB := I) (F := E)
        (V := fun x : M ↦ TangentSpace I x) (G := ℝ) (n := ∞)) := by
  rw [Manifold.mem_symmetricBilinearSections]
  intro x v w
  simp only [pullbackEuclideanBilinearSection_apply]
  exact real_inner_comm _ _

/-- For a `Γ`-equivariant map into `ℝ^k` (under an isometric action `ρ : Γ →* Isom(ℝ^k)`), the
pullback Euclidean bilinear section is `Γ`-invariant. -/
theorem pullbackEuclideanBilinearSection_inv
    {Γ : Type*} [Group Γ] [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M]
    {k : ℕ} (ρ : Γ →* (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)))
    {ψ : M → EuclideanSpace ℝ (Fin k)} (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ ψ)
    (hψ_eq : ∀ (γ : Γ) (x : M), ψ (γ • x) = ρ γ (ψ x))
    (γ : Γ) (x : M) (v w : TangentSpace I x) :
    pullbackEuclideanBilinearSection ψ hψ (γ • x) (mfderiv I I (γ • ·) x v)
        (mfderiv I I (γ • ·) x w) =
      pullbackEuclideanBilinearSection ψ hψ x v w := by
  simp only [pullbackEuclideanBilinearSection_apply]
  let A := (ρ γ).toRealAffineIsometryEquiv
  have hcomp : ψ ∘ (γ • · : M → M) = A ∘ ψ := funext fun y ↦ hψ_eq γ y
  have hL (u : TangentSpace I x) :
      mvfderiv I ψ (γ • x) (mfderiv I I (γ • ·) x u) =
        A.linearIsometryEquiv (mvfderiv I ψ x u) := by
    have h1 := mvfderiv_comp_apply (I' := I) (I := I) (F := EuclideanSpace ℝ (Fin k))
      x (hψ.mdifferentiableAt (by simp))
      ((contMDiff_const_smul γ : ContMDiff I I ∞ _).mdifferentiableAt (by simp)) u
    rw [← h1]
    have h2 : HasFDerivAt A (A.linearIsometryEquiv : EuclideanSpace ℝ (Fin k) →L[ℝ] _) (ψ x) := by
      have hA_eq : (A : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) =
          fun y ↦ A.linearIsometryEquiv y + A 0 := funext fun y ↦ by
        simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : EuclideanSpace ℝ (Fin k)) y
      rw [hA_eq]
      exact A.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.add_const (A 0)
    have h3 := mvfderiv_comp_hasFDerivAt h2 (hψ.mdifferentiableAt (by simp)) u
    rw [← hcomp] at h3
    exact h3
  rw [hL v, hL w, A.linearIsometryEquiv.inner_map_map]

end PullbackBilinear

end RiemannianGeometry

namespace Bundle.ContMDiffRiemannianMetric

section CompactEquivariantPerturbation

private lemma continuous_totalSpace_sub_smul
    {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {s₁ s₂ : ∀ x : B, V x}
    (hs₁ : Continuous fun x : B ↦ TotalSpace.mk' F x (s₁ x))
    (hs₂ : Continuous fun x : B ↦ TotalSpace.mk' F x (s₂ x)) :
    Continuous fun z : ℝ × B ↦ TotalSpace.mk' F z.2 (s₁ z.2 - z.1 • s₂ z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  let tr := trivializationAt F V x₀
  have hnhds : (fun z : ℝ × B ↦ z.2) ⁻¹' tr.baseSet ∈ 𝓝 (t₀, x₀) :=
    (tr.open_baseSet.preimage continuous_snd).mem_nhds (mem_baseSet_trivializationAt F V x₀)
  have hmem_src {f : ℝ × B → TotalSpace F V} (hf : ∀ z, (f z).1 = z.2) :
      f ⁻¹' tr.source ∈ 𝓝 (t₀, x₀) :=
    Filter.mem_of_superset hnhds fun z hz ↦ tr.mem_source.mpr (by rwa [hf z])
  rw [tr.continuousAt_iff_continuousAt_comp_left (hmem_src fun _ ↦ rfl)]
  have hs₁_tr : ContinuousAt (fun z : ℝ × B ↦ (tr ⟨z.2, s₁ z.2⟩).2) (t₀, x₀) :=
    continuousAt_snd.comp ((tr.continuousAt_iff_continuousAt_comp_left (hmem_src fun _ ↦ rfl)).mp
      (hs₁.continuousAt.comp continuousAt_snd))
  have hs₂_tr : ContinuousAt (fun z : ℝ × B ↦ (tr ⟨z.2, s₂ z.2⟩).2) (t₀, x₀) :=
    continuousAt_snd.comp ((tr.continuousAt_iff_continuousAt_comp_left (hmem_src fun _ ↦ rfl)).mp
      (hs₂.continuousAt.comp continuousAt_snd))
  have hlin : (fun z : ℝ × B ↦ (tr ⟨z.2, s₁ z.2 - z.1 • s₂ z.2⟩).2) =ᶠ[𝓝 (t₀, x₀)]
      fun z : ℝ × B ↦ (tr ⟨z.2, s₁ z.2⟩).2 - z.1 • (tr ⟨z.2, s₂ z.2⟩).2 := by
    filter_upwards [hnhds] with z hz
    rw [(tr.linear ℝ hz).map_sub, (tr.linear ℝ hz).map_smul]
  have hsnd : ContinuousAt (fun z : ℝ × B ↦ (tr ⟨z.2, s₁ z.2 - z.1 • s₂ z.2⟩).2) (t₀, x₀) :=
    (hs₁_tr.sub (continuousAt_fst.smul hs₂_tr)).congr hlin.symm
  refine (continuousAt_snd.prodMk hsnd).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with z hz
  exact Prod.ext (tr.coe_fst (tr.mem_source.mpr hz)) rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Given a `Γ`-invariant `C^∞` Riemannian metric `g` on a manifold `M` with compact quotient
`M / Γ` and a `C^∞` `Γ`-equivariant map `ψ : M → ℝ^k` (for an isometric action `ρ : Γ →*
Isom(ℝ^k)`), there exist `ε > 0` and a `Γ`-invariant `C^∞` Riemannian metric `g₁` on `M`
satisfying `g₁ + (ε • ψ)^* g_{ℝ^k} = g`. -/
theorem exists_sub_pullback_euclidean_metric_of_compactQuotient
    {Γ : Type*} [Group Γ] [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M]
    (hcompact : CompactSpace (MulAction.orbitRel.Quotient Γ M))
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg_inv : ∀ (γ : Γ) (x : M) (v w : TangentSpace I x),
      g.inner (γ • x) (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) = g.inner x v w)
    {k : ℕ} (ρ : Γ →* (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)))
    {ψ : M → EuclideanSpace ℝ (Fin k)} (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ ψ)
    (hψ_eq : ∀ (γ : Γ) (x : M), ψ (γ • x) = ρ γ (ψ x)) :
    ∃ (ε : ℝ) (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)),
      0 < ε ∧
      (∀ (γ : Γ) (x : M) (v w : TangentSpace I x),
        g₁.inner (γ • x) (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) =
          g₁.inner x v w) ∧
      (∀ (x : M) (v w : TangentSpace I x),
        g₁.inner x v w +
          Inner.inner ℝ (mvfderiv I (fun y ↦ ε • ψ y) x v) (mvfderiv I (fun y ↦ ε • ψ y) x w) =
          g.inner x v w) := by
  -- Step 1: Extract a compact subset `K ⊆ M` meeting every `Γ`-orbit.
  have : ContinuousConstSMul Γ M :=
    ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := Γ) (M := M) ∞
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hKG⟩ :=
    (MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact (G := Γ) (X := M)).mp hcompact
  -- Step 2: By openness of positivity over `K`, pick `t₀ > 0` with `g - t₀ • bψ > 0` on `K`.
  let bψ := RiemannianGeometry.pullbackEuclideanBilinearSection ψ hψ
  let fam : ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦ g.inner x - t • bψ x
  have hfam_cont : Continuous (fun z : ℝ × M ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) z.2 (fam z.1 z.2)) :=
    continuous_totalSpace_sub_smul g.contMDiff.continuous bψ.contMDiff.continuous
  have hopen := hK.isOpen_setOf_forall_mem_forall_bilinear_apply_self_pos fam hfam_cont
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 → 0 < fam t x v v} := by
    intro x _ v hv
    simpa [fam] using g.pos x v hv
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  let t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ_pos
  have ht₀_mem : t₀ ∈ {t : ℝ | ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 → 0 < fam t x v v} :=
    hδ_ball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht₀_pos.le]
      exact half_lt_self hδ_pos)
  -- Step 3: Propagate positive-definiteness from `K` to all of `M` by `Γ`-invariance.
  let g₁Sec : Manifold.BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ :=
    g.toBilinearSection - t₀ • bψ
  have hg₁_eq (y : M) : g₁Sec y = fam t₀ y := by
    ext u₁ u₂
    simp only [g₁Sec, fam, ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, Pi.sub_apply,
      Pi.smul_apply, FunLike.coe_sub, FunLike.coe_smul,
      Bundle.ContMDiffRiemannianMetric.toBilinearSection_apply, smul_eq_mul]
  have hg₁_symm : g₁Sec ∈ Manifold.symmetricBilinearSections :=
    (Manifold.symmetricBilinearSections (IB := I) (F := E)
      (V := fun x : M ↦ TangentSpace I x) (G := ℝ) (n := ∞)).sub_mem
      ((Manifold.mem_positiveDefiniteBilinearSections _).mp g.toBilinearSection_mem).1
      ((Manifold.symmetricBilinearSections).smul_mem t₀
        (RiemannianGeometry.pullbackEuclideanBilinearSection_mem_symmetric ψ hψ))
  have hg₁_pos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g₁Sec x v v := by
    intro x v hv
    obtain ⟨γ, hγ⟩ := hKG x
    let w : TangentSpace I (γ • x) := mfderiv I I (γ • ·) x v
    have hw_ne : w ≠ 0 := by
      have hinj : Function.Injective (mfderiv I I (γ • ·) x) := by
        rw [show (fun y : M ↦ γ • y) = ⇑(Diffeomorph.constSmul I ∞ γ) from
          (Diffeomorph.coe_constSmul (I := I) (n := ∞) γ).symm]
        exact ((Diffeomorph.constSmul I ∞ γ).isInvertible_mfderiv (by simp) (x := x)).injective
      exact fun hw0 ↦ hv (hinj (hw0.trans (map_zero _).symm))
    have hK_pos : 0 < fam t₀ (γ • x) w w := ht₀_mem (γ • x) hγ w hw_ne
    have heq_inner : g₁Sec x v v = fam t₀ (γ • x) w w := by
      rw [hg₁_eq x]
      simp only [fam, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hg_inv γ x v v,
        RiemannianGeometry.pullbackEuclideanBilinearSection_inv ρ hψ hψ_eq γ x v v]
    exact heq_inner ▸ hK_pos
  -- Step 4: Package `g₁ := g - t₀ • bψ` and `ε := √t₀` and verify the splitting identity.
  let g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection g₁Sec
      ((Manifold.mem_positiveDefiniteBilinearSections _).mpr ⟨hg₁_symm, hg₁_pos⟩)
  let ε : ℝ := Real.sqrt t₀
  refine ⟨ε, g₁, Real.sqrt_pos.mpr ht₀_pos, fun γ x v w ↦ ?_, fun x v w ↦ ?_⟩
  · simp only [g₁, Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner, hg₁_eq, fam,
      FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg_inv γ x v w,
      RiemannianGeometry.pullbackEuclideanBilinearSection_inv ρ hψ hψ_eq γ x v w]
  · have hε_sq : ε * ε = t₀ := Real.mul_self_sqrt ht₀_pos.le
    let S : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))
    have hS (u : TangentSpace I x) :
        mvfderiv I (fun y ↦ ε • ψ y) x u = ε • mvfderiv I ψ x u := by
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) ↦ ε • z) S (ψ x) :=
        S.hasFDerivAt
      exact mvfderiv_comp_hasFDerivAt hfd (hψ.mdifferentiableAt (by simp)) u
    rw [hS v, hS w, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hε_sq]
    simp only [g₁, Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner, hg₁_eq, fam,
      FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bψ,
      RiemannianGeometry.pullbackEuclideanBilinearSection_apply]
    ring

end CompactEquivariantPerturbation

end Bundle.ContMDiffRiemannianMetric

end
