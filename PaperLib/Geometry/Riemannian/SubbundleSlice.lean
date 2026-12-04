/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.FlatParallelSplitting
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear
import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Pullback and Product Slice Reduction for Parallel Tangent Subbundles

Under standard Lean axioms, infrastructure for pulling back flat parallel tangent subbundles along
local Riemannian
isometries, reassociating Euclidean Riemannian products, transporting boundaryless manifolds to
canonical Euclidean models `𝓡 n`, and slicing rank-`(m + 1)` flat parallel subbundles on
Riemannian products `ℝ × M₁` down to rank-`m` flat parallel subbundles on `M₁`:

1. **Pullback of parallel subbundles along local Riemannian isometries**:
   `TauCeti.Manifold.pullbackSubbundle`, `TauCeti.Manifold.IsParallelSubbundle.pullback`, and
   `TauCeti.Manifold.curvatureTensor_eq_zero_of_mem_pullbackSubbundle`.
2. **Euclidean product reassociation and model-space transport**:
   `TauCeti.Manifold.constRealField`, `TauCeti.Manifold.eucSuccProdRiemannianIsometry`,
   `TauCeti.Manifold.eucZeroProdRiemannianIsometry`, and
   `TauCeti.Manifold.exists_euclidean_model_isometry_zero`.
3. **Slice reduction of parallel subbundles across `ℝ × M₁`**:
   `TauCeti.Manifold.mgradient_comp_linear_affine` and
   `TauCeti.Manifold.slice_parallel_subbundle_of_prod_real`.

## Main declarations

- `TauCeti.Manifold.pullbackSubbundle`, `TauCeti.Manifold.pullbackSubbundle_def`,
  `TauCeti.Manifold.mem_pullbackSubbundle_iff`, `TauCeti.Manifold.IsParallelSubbundle.pullback`,
  `TauCeti.Manifold.curvatureTensor_eq_zero_of_mem_pullbackSubbundle`: pullback of flat parallel
  subbundles along local Riemannian isometries.
- `TauCeti.Manifold.constRealField`, `TauCeti.Manifold.eucSuccProdRiemannianIsometry`,
  `TauCeti.Manifold.eucZeroProdRiemannianIsometry`: constant `ℝ`-fields and Euclidean product
  reassociation Riemannian isometries.
- `TauCeti.Manifold.exists_euclidean_model_isometry_zero`: isometric transport of a boundaryless
  `n`-dimensional smooth Riemannian manifold to a manifold modeled on `𝓡 n` in the same universe.
- `TauCeti.Manifold.slice_parallel_subbundle_of_prod_real`: rank-`m` flat parallel slice reduction
  of a rank-`(m + 1)` flat parallel subbundle on `ℝ × M₁` containing `(∂_t, 0)`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold Metric Module Set
  VectorField
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

namespace TauCeti.Manifold

universe u

/-! ### 1. Pullback of parallel subbundles along local Riemannian isometries -/

section PullbackSubbundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **pullback tangent subbundle** `(f^* D)_{x'} = (df_{x'})⁻¹(D_{f(x')})` of a family of
tangent subspaces `D` along a map `f : M' → M`. -/
@[expose]
def pullbackSubbundle (J : ModelWithCorners ℝ E' H') (I : ModelWithCorners ℝ E H)
    (f : M' → M) (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x' : M') :
    Submodule ℝ (TangentSpace J x') :=
  (D (f x')).comap (mfderiv J I f x').toLinearMap

/-- Definitional unfolding of `TauCeti.Manifold.pullbackSubbundle`. -/
theorem pullbackSubbundle_def (f : M' → M) (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (x' : M') :
    pullbackSubbundle J I f D x' = (D (f x')).comap (mfderiv J I f x').toLinearMap := rfl

/-- Membership characterization for `TauCeti.Manifold.pullbackSubbundle`. -/
@[simp, grind =]
theorem mem_pullbackSubbundle_iff {f : M' → M} {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {x' : M'} {v : TangentSpace J x'} :
    v ∈ pullbackSubbundle J I f D x' ↔ mfderiv J I f x' v ∈ D (f x') := Iff.rfl

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ M']
  [RiemannianBundle (fun x' : M' ↦ TangentSpace J x')]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x' : M' ↦ TangentSpace J x')]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pulling back a rank-`m` smooth parallel subbundle along a local Riemannian isometry yields a
rank-`m` smooth parallel subbundle. -/
theorem IsParallelSubbundle.pullback {f : M' → M} (hf : IsLocalRiemannianIsometry J I f)
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m) :
    IsParallelSubbundle J (pullbackSubbundle J I f D) m := by
  let _ : IsManifold J 2 M' := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 E' (fun x' : M' ↦ TangentSpace J x') :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x'
  obtain ⟨U, V, hU_open, hxU, hV_sm, hU⟩ := hD (f x')
  refine ⟨f ⁻¹' U, fun i ↦ VectorField.mpullback J I f (V i),
    hU_open.preimage hf.contMDiff.continuous, hxU, fun i ↦ hf.contMDiff_mpullback (hV_sm i),
    fun y hy ↦ ?_⟩
  obtain ⟨horth, hspan, hcov⟩ := hU (f y) hy
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_, fun i w ↦ ?_⟩
  · have hsq :
        ⟪VectorField.mpullback J I f (V i) y, VectorField.mpullback J I f (V i) y⟫_ℝ = 1 := by
      rw [hf.inner_mpullback, real_inner_self_eq_norm_sq, horth.1 i, one_pow]
    rw [real_inner_self_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (VectorField.mpullback J I f (V i) y)]
  · dsimp only; rw [hf.inner_mpullback]; exact horth.2 hij
  · ext v
    rw [mem_pullbackSubbundle_iff, ← hspan, Submodule.mem_span_range_iff_exists_fun,
      Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
    · calc
        ∑ i, c i • V i (f y) =
            ∑ i, c i • mfderiv J I f y (VectorField.mpullback J I f (V i) y) := by
          simp only [hf.mfderiv_apply_mpullback]
        _ = mfderiv J I f y v := by rw [← hc, map_sum]; simp only [map_smul]
    · apply hf.mfderiv_injective y
      rw [map_sum, ← hc]; simp only [map_smul, hf.mfderiv_apply_mpullback]
  · rw [mem_pullbackSubbundle_iff,
      hf.mfderiv_leviCivitaConnection_mpullback ((hV_sm i (f y)).mdifferentiableAt (by simp)) w]
    exact hcov i (mfderiv J I f y w)

/-- Pulling back a flat subbundle along a local Riemannian isometry between Hausdorff smooth
Riemannian manifolds preserves flatness `R(u, w) v = 0` on the subbundle. -/
theorem curvatureTensor_eq_zero_of_mem_pullbackSubbundle [T2Space M'] [T2Space M]
    {f : M' → M} (hf : IsLocalRiemannianIsometry J I f)
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hflat : ∀ (x : M) (u w v : TangentSpace I x),
      v ∈ D x → (leviCivitaConnection I M).curvatureTensor x u w v = 0)
    (x' : M') (u w v : TangentSpace J x') (hv : v ∈ pullbackSubbundle J I f D x') :
    (leviCivitaConnection J M').curvatureTensor x' u w v = 0 := by
  apply hf.mfderiv_injective x'
  rw [hf.mfderiv_curvatureTensor, hflat (f x') _ _ _ (mem_pullbackSubbundle_iff.mp hv), map_zero]

end PullbackSubbundle

/-! ### 2. Euclidean product reassociation and model-space transport -/

section ProductIsometryHelpers

/-- Constant vector field `a ∂_r` on `ℝ`. -/
@[expose]
def constRealField (a r : ℝ) : TangentSpace 𝓘(ℝ, ℝ) r :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm a

/-- `TauCeti.Manifold.constRealField` is manifold-differentiable everywhere on `ℝ`. -/
theorem mdifferentiableAt_constRealField (a r : ℝ) :
    MDiffAt (T% (constRealField a)) r :=
  mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const a)

/-- `TauCeti.Manifold.constRealField` is Levi-Civita parallel on `ℝ`. -/
theorem leviCivitaConnection_constRealField (a r : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) r) :
    (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (constRealField a) r v = 0 := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).injective
  have hv := ((tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm_apply_apply v).symm
  have hV : (constRealField a : ∀ t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t) = fun _ ↦ a := rfl
  rw [hv, hV, leviCivitaConnection_eq_fderiv_model_space (V := fun _ : ℝ ↦ (a : ℝ))
    (differentiableAt_const a), fderiv_const_apply, zero_apply, map_zero]

/-- Pointwise unit inner product of `constRealField 1`. -/
theorem inner_constRealField_one_self (t : ℝ) :
    inner ℝ (constRealField 1 t) (constRealField 1 t) = 1 := by
  change inner ℝ (1 : ℝ) (1 : ℝ) = 1; simp

section WithFactor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The product lift `(constRealField a, 0)` on `ℝ × N` is Levi-Civita parallel. -/
theorem leviCivitaConnection_prod_constRealField_zero [FiniteDimensional ℝ F]
    [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (a : ℝ) (p : ℝ × N) (v : TangentSpace (𝓘(ℝ, ℝ).prod J) p) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N))
      (prodVectorField (constRealField a) (0 : (y : N) → TangentSpace J y)) p v = 0 := by
  have hZ : MDiffAt (T% (0 : (y : N) → TangentSpace J y)) p.2 :=
    (contMDiff_zeroSection ℝ (TangentSpace J) (n := 1)).mdifferentiable one_ne_zero p.2
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (mdifferentiableAt_constRealField a p.1) hZ v, leviCivitaConnection_constRealField, map_zero]
  have hzero := ((leviCivitaConnection J N).isCovariantDerivativeOn (s := univ)).zero (mem_univ p.2)
  change (0, (leviCivitaConnection J N) 0 p.2 (tangentSpaceProdEquiv p v).2) = (0, 0)
  rw [hzero, zero_apply]

/-- Zeroth coordinate continuous linear projection `ℝ^(m + 1) →L[ℝ] ℝ`. -/
@[expose]
def eucSuccProj0 (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

/-- Tail continuous linear projection `ℝ^(m + 1) →L[ℝ] ℝ^m`. -/
@[expose]
def eucSuccTail (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (Fin.tail z)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext i; simp [Fin.tail]
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext i; simp [Fin.tail] }

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Canonical smooth Riemannian isometry `ℝ^(m + 1) × N ≃ ℝ × (ℝ^m × N)`. -/
@[expose]
def eucSuccProdRiemannianIsometry (m : ℕ) :
    RiemannianIsometry ((𝓡 (m + 1)).prod J) (𝓘(ℝ, ℝ).prod ((𝓡 m).prod J))
      (EuclideanSpace ℝ (Fin (m + 1)) × N) (ℝ × (EuclideanSpace ℝ (Fin m) × N)) where
  toEquiv :=
    { toFun := fun p ↦ (eucSuccProj0 m p.1, (eucSuccTail m p.1, p.2))
      invFun := fun q ↦ (WithLp.toLp 2 (Fin.cons q.1 q.2.1.ofLp), q.2.2)
      left_inv := fun ⟨z, _⟩ ↦ Prod.ext
        (by
          apply WithLp.ofLp_injective; ext i
          refine Fin.cases ?_ ?_ i
          · simp [eucSuccProj0]
          · intro j; simp [Fin.tail, eucSuccTail]) rfl
      right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (by simp [eucSuccProj0])
        (Prod.ext (by apply WithLp.ofLp_injective; ext i; simp [eucSuccTail]) rfl) }
  contMDiff_toFun :=
    (((contMDiff_iff_contDiff.mpr (eucSuccProj0 m).contDiff).comp contMDiff_fst).prodMk
      (((contMDiff_iff_contDiff.mpr (eucSuccTail m).contDiff).comp contMDiff_fst).prodMk
        contMDiff_snd))
  contMDiff_invFun := by
    let g₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ WithLp.toLp 2 (Fin.cons r 0)
        map_add' := fun _ _ ↦ by
          apply WithLp.ofLp_injective; ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_smul' := fun _ _ ↦ by
          apply WithLp.ofLp_injective; ext i; refine Fin.cases ?_ ?_ i <;> simp }
    let g₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ WithLp.toLp 2 (Fin.cons 0 w.ofLp)
          map_add' := fun _ _ ↦ by
            apply WithLp.ofLp_injective; ext i; refine Fin.cases ?_ ?_ i <;> simp
          map_smul' := fun _ _ ↦ by
            apply WithLp.ofLp_injective; ext i; refine Fin.cases ?_ ?_ i <;> simp }
    let h_inv : ℝ × (EuclideanSpace ℝ (Fin m) × N) →
        EuclideanSpace ℝ (Fin (m + 1)) × N := fun q ↦ (g₁ q.1 + g₂ q.2.1, q.2.2)
    have h_inv_sm :
        ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 m).prod J)) ((𝓡 (m + 1)).prod J) ∞ h_inv :=
      (((contMDiff_iff_contDiff.mpr g₁.contDiff).comp contMDiff_fst).add
        ((contMDiff_iff_contDiff.mpr g₂.contDiff).comp (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd)
    refine h_inv_sm.congr fun ⟨r, w, y⟩ ↦ Prod.ext ?_ rfl
    apply WithLp.ofLp_injective; ext i; refine Fin.cases ?_ ?_ i <;> simp [h_inv, g₁, g₂]
  inner_mfderiv' p v w := by
    let f : EuclideanSpace ℝ (Fin (m + 1)) × N → ℝ × (EuclideanSpace ℝ (Fin m) × N) :=
      fun q ↦ (eucSuccProj0 m q.1, (eucSuccTail m q.1, q.2))
    have hf_sm : ContMDiff ((𝓡 (m + 1)).prod J) (𝓘(ℝ, ℝ).prod ((𝓡 m).prod J)) ∞ f :=
      (((contMDiff_iff_contDiff.mpr (eucSuccProj0 m).contDiff).comp contMDiff_fst).prodMk
        (((contMDiff_iff_contDiff.mpr (eucSuccTail m).contDiff).comp contMDiff_fst).prodMk
          contMDiff_snd))
    have hf_d : MDiffAt f p := hf_sm.mdifferentiable (by simp) p
    have hd1 : ∀ u, (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := (𝓡 m).prod J) (f p)
        (mfderiv ((𝓡 (m + 1)).prod J) (𝓘(ℝ, ℝ).prod ((𝓡 m).prod J)) f p u)).1 =
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) (f p).1).symm
          (eucSuccProj0 m ((tangentSpaceCastModel (𝓡 (m + 1)) p.1)
            (tangentSpaceProdEquiv (I := 𝓡 (m + 1)) (J := J) p u).1)) := fun u ↦ by
      have h := mfderiv_comp_apply p (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ))
        (I' := (𝓡 m).prod J)) hf_d u
      rw [mfderiv_fst] at h
      have h2 := mfderiv_comp_apply p ((eucSuccProj0 m).differentiableAt.mdifferentiableAt)
        (mdifferentiableAt_fst (I := 𝓡 (m + 1)) (I' := J)) u
      rw [mfderiv_fst, (eucSuccProj0 m).hasFDerivAt.hasMFDerivAt.mfderiv] at h2
      have h3 := h.symm.trans h2
      simp only [tangentSpaceProdEquiv_apply]
      exact h3
    have hd21 : ∀ u, (tangentSpaceProdEquiv (I := 𝓡 m) (J := J) (f p).2
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := (𝓡 m).prod J) (f p)
          (mfderiv ((𝓡 (m + 1)).prod J) (𝓘(ℝ, ℝ).prod ((𝓡 m).prod J)) f p u)).2).1 =
        (tangentSpaceCastModel (𝓡 m) (f p).2.1).symm
          (eucSuccTail m ((tangentSpaceCastModel (𝓡 (m + 1)) p.1)
            (tangentSpaceProdEquiv (I := 𝓡 (m + 1)) (J := J) p u).1)) := fun u ↦ by
      have h_snd := mfderiv_comp_apply p (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ))
        (I' := (𝓡 m).prod J)) hf_d u
      rw [mfderiv_snd] at h_snd
      have h_fst := mfderiv_comp_apply p (mdifferentiableAt_fst (I := 𝓡 m) (I' := J))
        ((mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 m).prod J)).comp p hf_d) u
      rw [mfderiv_fst, h_snd] at h_fst
      have h2 := mfderiv_comp_apply p ((eucSuccTail m).differentiableAt.mdifferentiableAt)
        (mdifferentiableAt_fst (I := 𝓡 (m + 1)) (I' := J)) u
      rw [mfderiv_fst, (eucSuccTail m).hasFDerivAt.hasMFDerivAt.mfderiv] at h2
      have h3 := h_fst.symm.trans h2
      simp only [tangentSpaceProdEquiv_apply]
      exact h3
    have hd22 : ∀ u, (tangentSpaceProdEquiv (I := 𝓡 m) (J := J) (f p).2
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := (𝓡 m).prod J) (f p)
          (mfderiv ((𝓡 (m + 1)).prod J) (𝓘(ℝ, ℝ).prod ((𝓡 m).prod J)) f p u)).2).2 =
        (tangentSpaceProdEquiv (I := 𝓡 (m + 1)) (J := J) p u).2 := fun u ↦ by
      have h_snd := mfderiv_comp_apply p (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ))
        (I' := (𝓡 m).prod J)) hf_d u
      rw [mfderiv_snd] at h_snd
      have h_snd2 := mfderiv_comp_apply p (mdifferentiableAt_snd (I := 𝓡 m) (I' := J))
        ((mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 m).prod J)).comp p hf_d) u
      rw [mfderiv_snd, h_snd] at h_snd2
      have h3 : (@Prod.snd (EuclideanSpace ℝ (Fin m)) N ∘
          (@Prod.snd ℝ (EuclideanSpace ℝ (Fin m) × N) ∘ f)) = Prod.snd := rfl
      rw [h3, mfderiv_snd] at h_snd2
      simp only [tangentSpaceProdEquiv_apply]
      exact h_snd2.symm
    change inner ℝ
        (mfderiv ((𝓡 (m + 1)).prod J) (𝓘(ℝ, ℝ).prod ((𝓡 m).prod J)) f p v)
        (mfderiv ((𝓡 (m + 1)).prod J) (𝓘(ℝ, ℝ).prod ((𝓡 m).prod J)) f p w) =
      inner ℝ v w
    rw [Manifold.inner_tangentSpace_prod, Manifold.inner_tangentSpace_prod,
      Manifold.inner_tangentSpace_prod p, hd1 v, hd1 w, hd21 v, hd21 w, hd22 v, hd22 w,
      ← add_assoc]
    refine congrArg₂ (· + ·) ?_ rfl
    let v₁ : EuclideanSpace ℝ (Fin (m + 1)) :=
      tangentSpaceCastModel (𝓡 (m + 1)) p.1 (tangentSpaceProdEquiv p v).1
    let w₁ : EuclideanSpace ℝ (Fin (m + 1)) :=
      tangentSpaceCastModel (𝓡 (m + 1)) p.1 (tangentSpaceProdEquiv p w).1
    change inner ℝ (eucSuccProj0 m v₁) (eucSuccProj0 m w₁) +
      inner ℝ (eucSuccTail m v₁) (eucSuccTail m w₁) = inner ℝ v₁ w₁
    simp only [eucSuccProj0, eucSuccTail, EuclideanSpace.coe_proj,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ, Fin.tail]

/-- Pointwise evaluation of `TauCeti.Manifold.eucSuccProdRiemannianIsometry`. -/
theorem eucSuccProdRiemannianIsometry_apply (m : ℕ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (y : N) :
    eucSuccProdRiemannianIsometry m (J := J) (z, y) = (z 0, (WithLp.toLp 2 (Fin.tail z), y)) := rfl

/-- The second-component derivative of `TauCeti.Manifold.eucSuccProdRiemannianIsometry` projects
onto the `N`-component of the tangent vector. -/
theorem mfderiv_eucSuccProdRiemannianIsometry_snd_snd (m : ℕ)
    (p : EuclideanSpace ℝ (Fin (m + 1)) × N)
    (v : TangentSpace ((𝓡 (m + 1)).prod J) p) :
    (tangentSpaceProdEquiv (I := 𝓡 m) (J := J) ((eucSuccProdRiemannianIsometry m (J := J) p).2)
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := (𝓡 m).prod J)
        (eucSuccProdRiemannianIsometry m (J := J) p)
        (mfderiv ((𝓡 (m + 1)).prod J) (𝓘(ℝ, ℝ).prod ((𝓡 m).prod J))
          (eucSuccProdRiemannianIsometry m (J := J)) p v)).2).2 =
      (tangentSpaceProdEquiv (I := 𝓡 (m + 1)) (J := J) p v).2 := by
  let Ψ := eucSuccProdRiemannianIsometry m (J := J) (N := N)
  have h_snd := mfderiv_comp_apply p (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ))
    (I' := (𝓡 m).prod J)) (Ψ.mdifferentiableAt p) v
  rw [mfderiv_snd] at h_snd
  have h_snd2 := mfderiv_comp_apply p (mdifferentiableAt_snd (I := 𝓡 m) (I' := J))
    ((mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 m).prod J)).comp p
      (Ψ.mdifferentiableAt p)) v
  rw [mfderiv_snd, h_snd] at h_snd2
  have h3 : (@Prod.snd (EuclideanSpace ℝ (Fin m)) N ∘
      (@Prod.snd ℝ (EuclideanSpace ℝ (Fin m) × N) ∘ ⇑Ψ)) = Prod.snd := rfl
  rw [h3, mfderiv_snd] at h_snd2
  simp only [tangentSpaceProdEquiv_apply]
  exact h_snd2.symm

/-- Canonical smooth Riemannian isometry `ℝ^0 × N ≃ N`. -/
@[expose]
def eucZeroProdRiemannianIsometry :
    RiemannianIsometry ((𝓡 0).prod J) J (EuclideanSpace ℝ (Fin 0) × N) N where
  toEquiv :=
    { toFun := Prod.snd
      invFun := fun y ↦ (0, y)
      left_inv := fun ⟨z, _⟩ ↦ Prod.ext (Subsingleton.elim _ z) rfl
      right_inv := fun _ ↦ rfl }
  contMDiff_toFun := contMDiff_snd
  contMDiff_invFun := contMDiff_const.prodMk contMDiff_id
  inner_mfderiv' p v w := by
    change inner ℝ (mfderiv ((𝓡 0).prod J) J Prod.snd p v)
      (mfderiv ((𝓡 0).prod J) J Prod.snd p w) = inner ℝ v w
    rw [mfderiv_snd, Manifold.inner_tangentSpace_prod]
    have hv0 : (tangentSpaceProdEquiv (I := 𝓡 0) (J := J) p v).1 = 0 :=
      (tangentSpaceCastModel (𝓡 0) p.1).injective (Subsingleton.elim _ _)
    rw [hv0, inner_zero_left, zero_add]
    simp only [tangentSpaceProdEquiv_apply]; rfl

/-- Pointwise evaluation of `(TauCeti.Manifold.eucZeroProdRiemannianIsometry).symm`. -/
theorem eucZeroProdRiemannianIsometry_symm_apply (y : N) :
    (eucZeroProdRiemannianIsometry (J := J) (N := N)).symm y = (0, y) := by
  apply EquivLike.injective (eucZeroProdRiemannianIsometry (J := J) (N := N))
  rw [RiemannianIsometry.apply_symm_apply]; rfl

end WithFactor

/-- Transport a boundaryless smooth Riemannian manifold `(M, g)` modeled on `E` (with
`finrank ℝ E = n`) to an isometric smooth Riemannian manifold `(N, g_N)` modeled on `𝓡 n` in
the same universe. -/
theorem exists_euclidean_model_isometry_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [SimplyConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : SimplyConnectedSpace N)
      (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y)),
      Nonempty (RiemannianIsometry (𝓡 n) I N M) := by
  let L0 : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, finrank_euclideanSpace_fin])).symm
  let Φ0 : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓡 n⟯ EuclideanSpace ℝ (Fin n) := L0.toDiffeomorph
  let M_b := TauCeti.BoundarylessModel I M
  have _ : T2Space M_b := inferInstanceAs (T2Space M)
  have _ : ConnectedSpace M_b := inferInstanceAs (ConnectedSpace M)
  have _ : SimplyConnectedSpace M_b := inferInstanceAs (SimplyConnectedSpace M)
  let N := M_b
  let _ : TopologicalSpace N := inferInstance
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) E :=
    Φ0.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) E M_b
  have hManN : IsManifold (𝓡 n) ∞ N := Φ0.isManifold_chartedSpaceComp M_b
  have hchart_lin : ∀ p : M_b, ∀ᶠ q in 𝓝 p,
      @chartAt (EuclideanSpace ℝ (Fin n)) _ N _ inferInstance (@id M_b p) (@id M_b q) =
        L0 (chartAt E p q) := fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  let d_transport : M_b ≃ₘ^∞⟮𝓘(ℝ, E), 𝓡 n⟯ N :=
    Homeomorph.toDiffeomorphOfChartAt (Homeomorph.refl M_b) L0 hchart_lin ∞
  let d_toM : N ≃ₘ^∞⟮𝓡 n, I⟯ M :=
    d_transport.symm.trans (TauCeti.BoundarylessModel.diffeomorph I (M := M) ∞).symm
  have hd_inj : ∀ y : N, Function.Injective (mfderiv (𝓡 n) I d_toM y) := fun y ↦
    (d_toM.isInvertible_mfderiv (x := y) (by simp)).injective
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let gN := gM.pullback d_toM (by simpa using d_toM.contMDiff) hd_inj
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y) := ⟨gN.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y) :=
    Bundle.instIsContMDiffRiemannianBundle gN
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hManN, inferInstance, inferInstance,
    ⟨{ toDiffeomorph := d_toM
       inner_mfderiv' := fun y v w ↦ by
         rw [ContMDiffRiemannianMetric.inner_riemannianBundle gN,
           ContMDiffRiemannianMetric.pullback_inner,
           ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl }⟩⟩

end ProductIsometryHelpers

/-! ### 3. Slice reduction of parallel subbundles across `ℝ × M₁` -/

section SliceSubbundle

/-- If `Φ : ℝ × N → M` is a Riemannian isometry with `φ (Φ (t, y)) = a * t + b`, then the
Riemannian gradient `∇φ` equals `a • dΦ (∂_t, 0)`. -/
theorem mgradient_comp_linear_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod J) I (ℝ × N) M)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {a b : ℝ}
    (haff : ∀ (t : ℝ) (y : N), φ (Φ (t, y)) = a * t + b) (t : ℝ) (y : N) :
    mgradient I φ (Φ (t, y)) =
      a • mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (t, y)
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, y)).symm
          (constRealField 1 t, 0)) := by
  have hcomp : φ ∘ Φ = fun q : ℝ × N ↦ a * q.1 + b := funext fun ⟨s, z⟩ ↦ haff s z
  rw [← Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp
    (hφ.mdifferentiable (by simp) (Φ (t, y))), ← map_smul, hcomp]
  congr 1; apply ext_inner_right ℝ; intro v
  rw [inner_mgradient, inner_smul_left, inner_tangentSpace_prod,
    ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, add_zero]
  have hd_lin : HasDerivAt (fun r : ℝ ↦ a * r + b) a t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul a).add_const b
  have hfst : mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) Prod.fst (t, y) v =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, y) v).1 := by
    rw [mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl
  change mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ)
    ((fun r : ℝ ↦ a * r + b) ∘ Prod.fst) (t, y) v = _
  rw [mfderiv_comp_apply (t, y) hd_lin.differentiableAt.mdifferentiableAt
    ((contMDiff_fst (n := ∞)).mdifferentiable (by simp) (t, y)), hfst]
  change mvfderiv 𝓘(ℝ, ℝ) (fun r : ℝ ↦ a * r + b) t
    (tangentSpaceProdEquiv (t, y) v).1 = _
  rw [mvfderiv_eq_fderiv, hd_lin.hasFDerivAt.fderiv]
  simp only [constRealField, inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hcast :
      NormedSpace.fromTangentSpace t ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm 1) = 1 := rfl
  rw [hcast, mul_one, mul_comm]; rfl

private theorem subbundle_residual_eq_zero_iff {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {D : Submodule ℝ W} {m : ℕ} {v : Fin m → W}
    (horth : Orthonormal ℝ v) (hspan : Submodule.span ℝ (Set.range v) = D) (z : W) :
    ⟪z, z⟫_ℝ - ∑ i : Fin m, ⟪v i, z⟫_ℝ ^ 2 = 0 ↔ z ∈ D := by
  set projZ : W := ∑ i : Fin m, ⟪v i, z⟫_ℝ • v i
  have hinner_proj : ⟪projZ, z⟫_ℝ = ∑ i : Fin m, ⟪v i, z⟫_ℝ ^ 2 := by
    simp [projZ, sum_inner, real_inner_smul_left, sq]
  have hite : ∀ i j : Fin m, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [horth.1 i]
    · simp [hij, horth.2 hij]
  have hproj_sq : ⟪projZ, projZ⟫_ℝ = ∑ i : Fin m, ⟪v i, z⟫_ℝ ^ 2 := by
    simp only [projZ, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; simp [inner_smul_right, hite i, sq]
  have hdiff_sq :
      ⟪z - projZ, z - projZ⟫_ℝ = ⟪z, z⟫_ℝ - ∑ i : Fin m, ⟪v i, z⟫_ℝ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm projZ z,
      hinner_proj, hproj_sq]; ring
  rw [← hdiff_sq, inner_self_eq_zero, sub_eq_zero]
  refine ⟨fun hz ↦ ?_, fun hzD ↦ ?_⟩
  · rw [hz, ← hspan]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hzD
    obtain ⟨c, hc⟩ := hzD
    have hci : ∀ i : Fin m, ⟪v i, z⟫_ℝ = c i := fun i ↦ by
      rw [← hc, inner_sum]; simp [inner_smul_right, hite i]
    simp_rw [projZ, hci, hc]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace G M₁] [IsManifold J ∞ M₁]
  [RiemannianBundle (fun w : M₁ ↦ TangentSpace J w)]
  [IsContMDiffRiemannianBundle J ∞ F (fun w : M₁ ↦ TangentSpace J w)]

private theorem hasDerivAt_subbundle_residual_zero
    {D : ∀ p : ℝ × M₁, Submodule ℝ (TangentSpace (𝓘(ℝ, ℝ).prod J) p)} {m : ℕ}
    {w : M₁} (v₁ : TangentSpace J w)
    {U : Set (ℝ × M₁)}
    {V : Fin (m + 1) → Π p : ℝ × M₁, TangentSpace (𝓘(ℝ, ℝ).prod J) p}
    (hU_open : IsOpen U) (hV_sm : ∀ i, CMDiff ∞ (T% (V i)))
    (hU : ∀ p ∈ U, Orthonormal ℝ (fun i ↦ V i p) ∧
      Submodule.span ℝ (Set.range (fun i ↦ V i p)) = D p ∧
      ∀ (i : Fin (m + 1)) (u : TangentSpace (𝓘(ℝ, ℝ).prod J) p),
        leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁) (V i) p u ∈ D p)
    {r : ℝ} (hrU : (r, w) ∈ U) :
    let Z : Π p : ℝ × M₁, TangentSpace (𝓘(ℝ, ℝ).prod J) p :=
      prodVectorField (0 : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t) (FiberBundle.extend F v₁)
    HasDerivAt (fun t ↦ ⟪Z (t, w), Z (t, w)⟫_ℝ -
      ∑ i : Fin (m + 1), ⟪V i (t, w), Z (t, w)⟫_ℝ ^ 2) 0 r := by
  intro Z
  let _ : IsManifold (𝓘(ℝ, ℝ).prod J) 2 (ℝ × M₁) :=
    IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod J) 1 (ℝ × F)
      (fun p : ℝ × M₁ ↦ TangentSpace (𝓘(ℝ, ℝ).prod J) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let γ : ℝ → ℝ × M₁ := fun t ↦ (t, w)
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ∞ γ :=
    contMDiff_id.prodMk contMDiff_const
  have hγ_diff : ∀ t : ℝ, MDiffAt γ t := fun t ↦ (hγ_sm.mdifferentiable (by simp)) t
  have h0_diff : ∀ t : ℝ, MDiffAt (T% (0 : (s : ℝ) → TangentSpace 𝓘(ℝ, ℝ) s)) t :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) (n := 1)).mdifferentiable one_ne_zero
  have hZ_diff : ∀ t : ℝ, MDiffAt (T% Z) (t, w) := fun t ↦
    mdifferentiableAt_prodVectorField (h0_diff t) (FiberBundle.mdifferentiableAt_extend J F v₁)
  have hZ_cov : ∀ t : ℝ,
      (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) Z (t, w)
        (curveVelocity _ γ t) = 0 := fun t ↦ by
    have hvel : (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, w)
        (curveVelocity (𝓘(ℝ, ℝ).prod J) γ t)).2 = 0 := by
      have hγt : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ t
          ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] TangentSpace J w)) :=
        (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const w t)
      rw [curveVelocity_apply, hγt.mfderiv, tangentSpaceProdEquiv_apply]; rfl
    apply (tangentSpaceProdEquiv (t, w)).injective
    rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (h0_diff t)
      (FiberBundle.mdifferentiableAt_extend J F v₁), hvel, map_zero, map_zero]
    have hzero :=
      ((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).isCovariantDerivativeOnUniv).zero (mem_univ t)
    change ((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) 0 t _, 0) = (0, 0)
    rw [hzero, zero_apply]
  have halZ : alongCurve (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) γ
      (fun t ↦ Z (t, w)) r = 0 :=
    (alongCurve_pullback _ γ Z (hasMFDerivAt_curveVelocity (hγ_diff r)) (hZ_diff r)).trans
      (hZ_cov r)
  have halV : ∀ k : Fin (m + 1),
      alongCurve (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) γ
        (fun t ↦ V k (t, w)) r =
      (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V k) (r, w)
        (curveVelocity _ γ r) :=
    fun k ↦ alongCurve_pullback _ γ (V k) (hasMFDerivAt_curveVelocity (hγ_diff r))
      (((hV_sm k) (r, w)).mdifferentiableAt (by simp))
  have hZ_coord := differentiableAt_sectionCoord γ (fun t ↦ Z (t, w))
    ((hZ_diff r).comp r (hγ_diff r)) (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hV_coord : ∀ k : Fin (m + 1),
      DifferentiableAt ℝ (sectionCoord ℝ (F := ℝ × F) γ (fun t ↦ V k (t, w)) (γ r)) r :=
    fun k ↦ differentiableAt_sectionCoord γ (fun t ↦ V k (t, w))
      ((((hV_sm k) (r, w)).mdifferentiableAt (by simp)).comp r (hγ_diff r))
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hmc :=
    isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, ℝ).prod J) (M := ℝ × M₁)
  have hZZ : HasDerivAt (fun t ↦ ⟪Z (t, w), Z (t, w)⟫_ℝ) 0 r := by
    simpa [halZ] using hmc.hasDerivAt_inner_alongCurve (hγ_diff r) hZ_coord hZ_coord
  have hViZ : ∀ i : Fin (m + 1),
      HasDerivAt (fun t ↦ ⟪V i (t, w), Z (t, w)⟫_ℝ)
        ⟪(leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V i) (r, w)
          (curveVelocity _ γ r), Z (r, w)⟫_ℝ r := fun i ↦ by
    simpa [halV i, halZ] using hmc.hasDerivAt_inner_alongCurve (hγ_diff r) (hV_coord i) hZ_coord
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin (m + 1), ⟪V i (t, w), Z (t, w)⟫_ℝ ^ 2)
      (∑ i : Fin (m + 1), 2 * ⟪V i (r, w), Z (r, w)⟫_ℝ *
        ⟪(leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V i) (r, w)
          (curveVelocity _ γ r), Z (r, w)⟫_ℝ) r := by
    have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (m + 1))))
      (A := fun (i : Fin (m + 1)) (t : ℝ) ↦ ⟪V i (t, w), Z (t, w)⟫_ℝ ^ 2)
      fun i _ ↦ (hViZ i).pow 2
    refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · exact (Finset.sum_apply t (Finset.univ : Finset (Fin (m + 1)))
        (fun i s ↦ ⟪V i (s, w), Z (s, w)⟫_ℝ ^ 2)).symm
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
  obtain ⟨horth, hspan, hcov⟩ := hU (r, w) hrU
  have hpart : ∀ i : Fin (m + 1),
      ⟪(leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V i) (r, w)
        (curveVelocity _ γ r), Z (r, w)⟫_ℝ =
        ∑ j : Fin (m + 1),
          ⟪(leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V i) (r, w)
            (curveVelocity _ γ r), V j (r, w)⟫_ℝ *
            ⟪V j (r, w), Z (r, w)⟫_ℝ := fun i ↦ by
    have hmem : (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V i) (r, w)
        (curveVelocity _ γ r) ∈ Submodule.span ℝ (Set.range (fun j ↦ V j (r, w))) :=
      hspan.symm ▸ hcov i _
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [← hc, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj : ⟪∑ k, c k • V k (r, w), V j (r, w)⟫_ℝ = c j := by
      rw [sum_inner]
      have hite : ∀ k : Fin (m + 1), ⟪V k (r, w), V j (r, w)⟫_ℝ = if k = j then 1 else 0 :=
        fun k ↦ by
          by_cases hkj : k = j
          · subst hkj; simp [horth.1 k]
          · simp [hkj, horth.2 hkj]
      simp [inner_smul_left, hite]
    rw [hcj, real_inner_smul_left]
  have hskew : ∀ i j : Fin (m + 1),
      ⟪(leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V i) (r, w)
        (curveVelocity _ γ r), V j (r, w)⟫_ℝ +
      ⟪V i (r, w), (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V j) (r, w)
        (curveVelocity _ γ r)⟫_ℝ = 0 := fun i j ↦ by
    have hij := hmc.hasDerivAt_inner_alongCurve (hγ_diff r) (hV_coord i) (hV_coord j)
    rw [halV i, halV j] at hij
    have hconst : HasDerivAt (fun t ↦ ⟪V i (t, w), V j (t, w)⟫_ℝ) 0 r := by
      refine (hasDerivAt_const r (⟪V i (r, w), V j (r, w)⟫_ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(hγ_sm.continuous.continuousAt).preimage_mem_nhds
        (hU_open.mem_nhds hrU)] with t htU
      have ht := (hU (t, w) htU).1
      by_cases hne : i = j
      · subst hne; simp [ht.1 i, horth.1 i]
      · simp [ht.2 hne, horth.2 hne]
    exact hij.unique hconst
  have hsum0 : (∑ i : Fin (m + 1), 2 * ⟪V i (r, w), Z (r, w)⟫_ℝ *
      ⟪(leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V i) (r, w)
        (curveVelocity _ γ r), Z (r, w)⟫_ℝ) = 0 := by
    let α : Fin (m + 1) → ℝ := fun i ↦ ⟪V i (r, w), Z (r, w)⟫_ℝ
    let B : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦
      ⟪(leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V i) (r, w)
        (curveVelocity _ γ r), V j (r, w)⟫_ℝ
    have hB : ∀ i j, B i j + B j i = 0 := fun i j ↦ by
      dsimp only [B]; rw [real_inner_comm (V i (r, w))]; exact hskew i j
    have hcalc : (∑ i : Fin (m + 1), 2 * α i * ∑ j : Fin (m + 1), B i j * α j) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * α j * (B i j + B j i) := by
      have h1 : (∑ i : Fin (m + 1), 2 * α i * ∑ j : Fin (m + 1), B i j * α j) =
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * α j * B i j) +
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * α j * B i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have h2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * α j * B i j) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * α j * B j i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [← h2]; exact h1
    change (∑ i : Fin (m + 1), 2 * α i *
      ⟪(leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)) (V i) (r, w)
        (curveVelocity _ γ r), Z (r, w)⟫_ℝ) = 0
    simp_rw [hpart]
    rw [show (∑ i, 2 * α i * ∑ j, B i j * α j) =
        ∑ i, ∑ j, α i * α j * (B i j + B j i) from hcalc]
    simp [hB]
  convert hZZ.sub hsum using 1
  rw [hsum0, sub_zero]

private theorem slice_parallel_subbundle_fiber_iff
    {D : ∀ p : ℝ × M₁, Submodule ℝ (TangentSpace (𝓘(ℝ, ℝ).prod J) p)} {m : ℕ}
    (hD : IsParallelSubbundle (𝓘(ℝ, ℝ).prod J) D (m + 1))
    (hEt_mem : ∀ p : ℝ × M₁,
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) p).symm
        (constRealField 1 p.1, 0) ∈ D p)
    (t : ℝ) (w : M₁) (v : TangentSpace (𝓘(ℝ, ℝ).prod J) (t, w)) :
    v ∈ D (t, w) ↔
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), w)).symm
        (0, (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, w) v).2) ∈
        D ((0 : ℝ), w) := by
  let E_t : ∀ p : ℝ × M₁, TangentSpace (𝓘(ℝ, ℝ).prod J) p :=
    prodVectorField (constRealField 1) (0 : (w : M₁) → TangentSpace J w)
  have hEt_at : ∀ p : ℝ × M₁,
      E_t p = (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) p).symm
        (constRealField 1 p.1, 0) := fun p ↦ by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]; rfl
  suffices hinv : ∀ (s : ℝ) (v₁ : TangentSpace J w),
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (s, w)).symm (0, v₁) ∈
        D (s, w) ↔
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), w)).symm (0, v₁) ∈
          D ((0 : ℝ), w) by
    set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, w)
    let c : ℝ := tangentSpaceCastModel 𝓘(ℝ, ℝ) t (e v).1
    have hc_eq : (e v).1 = c • constRealField 1 t := by
      apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).injective; simp [c, constRealField, map_smul]
    have hv_eq : v = c • E_t (t, w) + e.symm (0, (e v).2) := by
      apply e.injective
      rw [map_add, map_smul, e.apply_symm_apply, hEt_at, e.apply_symm_apply, Prod.smul_mk,
        smul_zero, Prod.mk_add_mk, zero_add, add_zero, ← hc_eq]
    have hmem_Et : c • E_t (t, w) ∈ D (t, w) :=
      (D (t, w)).smul_mem c (hEt_at (t, w) ▸ hEt_mem (t, w))
    rw [← hinv t (e v).2]
    refine ⟨fun hv ↦ ?_, fun h0 ↦ hv_eq ▸ (D (t, w)).add_mem hmem_Et h0⟩
    have hsub := (D (t, w)).sub_mem hv hmem_Et
    rwa [hv_eq, add_sub_cancel_left] at hsub
  intro s v₁
  let γ : ℝ → ℝ × M₁ := fun r ↦ (r, w)
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ∞ γ :=
    contMDiff_id.prodMk contMDiff_const
  let Z : Π p : ℝ × M₁, TangentSpace (𝓘(ℝ, ℝ).prod J) p :=
    prodVectorField (0 : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t) (FiberBundle.extend F v₁)
  have hZ_at : ∀ r : ℝ,
      Z (r, w) = (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).symm (0, v₁) :=
    fun r ↦ by
      apply (tangentSpaceProdEquiv (r, w)).injective
      rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]; simp
  have hconst_ball : ∀ r₀ : ℝ, ∃ ε > 0, ∀ r ∈ Metric.ball r₀ ε,
      Z (r, w) ∈ D (r, w) ↔ Z (r₀, w) ∈ D (r₀, w) := fun r₀ ↦ by
    obtain ⟨U, V, hU_open, hr₀U, hV_sm, hU⟩ := hD (r₀, w)
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (hU_open.preimage hγ_sm.continuous) r₀ hr₀U
    refine ⟨ε, hε, fun r hr ↦ ?_⟩
    let f : ℝ → ℝ := fun t ↦ ⟪Z (t, w), Z (t, w)⟫_ℝ -
      ∑ i : Fin (m + 1), ⟪V i (t, w), Z (t, w)⟫_ℝ ^ 2
    have hderiv0 : ∀ t ∈ Metric.ball r₀ ε, deriv f t = 0 := fun t ht ↦
      (hasDerivAt_subbundle_residual_zero v₁ hU_open hV_sm hU (hball ht)).deriv
    have hdiff : DifferentiableOn ℝ f (Metric.ball r₀ ε) := fun t ht ↦
      (hasDerivAt_subbundle_residual_zero v₁ hU_open hV_sm hU
        (hball ht)).differentiableAt.differentiableWithinAt
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball r₀ ε).isPreconnected hdiff hderiv0 hr (Metric.mem_ball_self hε)
    obtain ⟨horth_r, hspan_r, -⟩ := hU (r, w) (hball hr)
    obtain ⟨horth_0, hspan_0, -⟩ := hU (r₀, w) hr₀U
    rw [← subbundle_residual_eq_zero_iff horth_r hspan_r (Z (r, w)),
      ← subbundle_residual_eq_zero_iff horth_0 hspan_0 (Z (r₀, w))]
    change f r = 0 ↔ f r₀ = 0; rw [hconst]
  let S : Set ℝ := {r : ℝ | Z (r, w) ∈ D (r, w)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro r₀ hr₀
    obtain ⟨ε, hε, hiff⟩ := hconst_ball r₀
    filter_upwards [Metric.ball_mem_nhds r₀ hε] with r hr using (hiff r hr).mpr hr₀
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro r₀ hr₀
    obtain ⟨ε, hε, hiff⟩ := hconst_ball r₀
    filter_upwards [Metric.ball_mem_nhds r₀ hε] with r hr hrD using hr₀ ((hiff r hr).mp hrD)
  simp_rw [← hZ_at]
  change s ∈ S ↔ (0 : ℝ) ∈ S
  rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h | h <;> simp [h]

/-- On a Riemannian product `ℝ × M₁` equipped with a rank-`(m + 1)` flat parallel subbundle `D`
containing the constant unit `ℝ`-direction `E_t = (1, 0)` everywhere, the slice subbundle
`D₁ w := {v ∈ T_w M₁ | (0, v) ∈ D (0, w)}` is a rank-`m` flat parallel subbundle of `M₁`,
and `D (t, w) = ℝ • (1, 0) ⊕ ({0} × D₁ w)` for all `(t, w) : ℝ × M₁`. -/
theorem slice_parallel_subbundle_of_prod_real [T2Space M₁]
    {D : ∀ p : ℝ × M₁, Submodule ℝ (TangentSpace (𝓘(ℝ, ℝ).prod J) p)} {m : ℕ}
    (hD : IsParallelSubbundle (𝓘(ℝ, ℝ).prod J) D (m + 1))
    (hflat : ∀ (p : ℝ × M₁) (u w v : TangentSpace (𝓘(ℝ, ℝ).prod J) p),
      v ∈ D p →
        (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × M₁)).curvatureTensor p u w v = 0)
    (hEt_mem : ∀ p : ℝ × M₁,
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) p).symm
        (constRealField 1 p.1, 0) ∈ D p) :
    let D₁ : ∀ w : M₁, Submodule ℝ (TangentSpace J w) := fun w ↦
      (D ((0 : ℝ), w)).comap
        (((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J)
          ((0 : ℝ), w)).symm.toLinearMap).comp
          (LinearMap.inr ℝ (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) (TangentSpace J w)))
    IsParallelSubbundle J D₁ m ∧
    (∀ (w : M₁) (u₁ u₂ v₁ : TangentSpace J w), v₁ ∈ D₁ w →
      (leviCivitaConnection J M₁).curvatureTensor w u₁ u₂ v₁ = 0) ∧
    (∀ (t : ℝ) (w : M₁) (v : TangentSpace (𝓘(ℝ, ℝ).prod J) (t, w)),
      v ∈ D (t, w) ↔
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, w) v).2 ∈ D₁ w) := by
  intro D₁
  have hfib : ∀ (t : ℝ) (w : M₁) (v : TangentSpace (𝓘(ℝ, ℝ).prod J) (t, w)),
      v ∈ D (t, w) ↔
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, w) v).2 ∈ D₁ w :=
    fun t w v ↦ slice_parallel_subbundle_fiber_iff hD hEt_mem t w v
  have hD₁_par : IsParallelSubbundle J D₁ m := by
    intro w₀
    obtain ⟨U, V, hU_open, hp₀U, hV_sm, hU⟩ := hD ((0 : ℝ), w₀)
    let ι : M₁ → ℝ × M₁ := fun w ↦ ((0 : ℝ), w)
    have hι_sm : ContMDiff J (𝓘(ℝ, ℝ).prod J) ∞ ι := contMDiff_const.prodMk contMDiff_id
    let U₁ : Set M₁ := ι ⁻¹' U
    have hU₁_open : IsOpen U₁ := hU_open.preimage hι_sm.continuous
    have hw₀U₁ : w₀ ∈ U₁ := hp₀U
    let W : Fin (m + 1) → Π w : M₁, TangentSpace J w := fun i w ↦
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), w) (V i ((0 : ℝ), w))).2
    have hW_sm : ∀ i : Fin (m + 1), CMDiff ∞ (T% (W i)) := fun i ↦ by
      have hV_comp : CMDiff ∞ (fun y : M₁ ↦ (⟨((0 : ℝ), y), V i ((0 : ℝ), y)⟩ :
          TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × M₁))) := (hV_sm i).comp hι_sm
      have htm : ContMDiff (𝓘(ℝ, ℝ).prod J).tangent J.tangent ∞
          (tangentMap (𝓘(ℝ, ℝ).prod J) J (@Prod.snd ℝ M₁)) :=
        (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := J) (M := ℝ) (N := M₁)
          (n := ∞)).contMDiff_tangentMap le_rfl
      refine (htm.comp hV_comp).congr fun y ↦ ?_
      change TotalSpace.mk' F y (W i y) =
        TotalSpace.mk' F y (mfderiv (𝓘(ℝ, ℝ).prod J) J Prod.snd ((0 : ℝ), y)
          (V i ((0 : ℝ), y)))
      refine congrArg (TotalSpace.mk' F y) ?_
      rw [mfderiv_snd]
      change (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), y)
        (V i ((0 : ℝ), y))).2 = _
      rw [tangentSpaceProdEquiv_apply]; rfl
    have hW_mem : ∀ w ∈ U₁, ∀ i : Fin (m + 1), W i w ∈ D₁ w := fun w hw i ↦ by
      refine (hfib 0 w (V i ((0 : ℝ), w))).mp ?_
      rw [← (hU ((0 : ℝ), w) hw).2.1]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hW_span : ∀ w ∈ U₁,
        Submodule.span ℝ (Set.range (fun i : Fin (m + 1) ↦ W i w)) = D₁ w := fun w hw ↦ by
      refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
      · rintro _ ⟨i, rfl⟩; exact hW_mem w hw i
      · have hv0 : (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J)
            ((0 : ℝ), w)).symm (0, v) ∈ D ((0 : ℝ), w) := hv
        rw [← (hU ((0 : ℝ), w) hw).2.1, Submodule.mem_span_range_iff_exists_fun] at hv0
        obtain ⟨c, hc⟩ := hv0
        have hv_eq : v = ∑ i : Fin (m + 1), c i • W i w := by
          have h := congrArg (fun u ↦
            (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), w) u).2) hc
          rw [ContinuousLinearEquiv.apply_symm_apply, map_sum, Prod.snd_sum] at h
          simpa [W] using h.symm
        rw [hv_eq]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hD₁_rank : ∀ w : M₁, Module.finrank ℝ (D₁ w) = m := fun w ↦ by
      let e_line : D ((0 : ℝ), w) ≃ₗ[ℝ] ℝ × D₁ w :=
        { toFun := fun v ↦
            (tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)
              (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), w) v.1).1,
             ⟨(tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), w) v.1).2,
              (hfib 0 w v.1).mp v.2⟩)
          invFun := fun p ↦
            ⟨(tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), w)).symm
              ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).symm p.1, p.2.1),
             (hfib 0 w _).mpr (by simp)⟩
          left_inv := fun v ↦ Subtype.ext (by simp)
          right_inv := fun ⟨r, v⟩ ↦ Prod.ext (by simp) (Subtype.ext (by simp))
          map_add' := fun u v ↦ Prod.ext (by simp) (Subtype.ext (by simp))
          map_smul' := fun c v ↦ Prod.ext (by simp) (Subtype.ext (by simp)) }
      have hrank := e_line.finrank_eq
      rw [hD.finrank_eq ((0 : ℝ), w), Module.finrank_prod, Module.finrank_self] at hrank
      omega
    have hbasis_ex : ∃ (idx : Fin m → Fin (m + 1)),
        LinearIndependent ℝ (fun k : Fin m ↦ W (idx k) w₀) := by
      obtain ⟨κ, a, ha_inj, ha_sp, ha_li⟩ :=
        exists_linearIndependent' ℝ (fun i : Fin (m + 1) ↦ W i w₀)
      have : Finite κ := Finite.of_injective a ha_inj
      cases nonempty_fintype κ
      have hcard : Fintype.card κ = m := by
        have h1 : Module.finrank ℝ
            (Submodule.span ℝ (Set.range ((fun i ↦ W i w₀) ∘ a))) = m := by
          rw [ha_sp, hW_span w₀ hw₀U₁, hD₁_rank w₀]
        rwa [finrank_span_eq_card ha_li] at h1
      let e_κ : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
      exact ⟨a ∘ e_κ, ha_li.comp e_κ e_κ.injective⟩
    obtain ⟨idx, hli₀⟩ := hbasis_ex
    let _ : IsManifold J 1 M₁ := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle J 1 F (fun w : M₁ ↦ TangentSpace J w) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let gramDet : M₁ → ℝ := fun y ↦ (Matrix.gram ℝ (fun k : Fin m ↦ W (idx k) y)).det
    have hgramDet_cont : Continuous gramDet :=
      Continuous.matrix_det (continuous_matrix fun i j ↦
        continuous_iff_continuousAt.mpr fun y ↦
          (mdifferentiableAt_inner
            ((hW_sm (idx i) y).mdifferentiableAt (by simp))
            ((hW_sm (idx j) y).mdifferentiableAt (by simp))).continuousAt)
    let U₂ : Set M₁ := U₁ ∩ gramDet ⁻¹' {r : ℝ | r ≠ 0}
    have hU₂_open : IsOpen U₂ := hU₁_open.inter (isOpen_ne.preimage hgramDet_cont)
    have hw₀U₂ : w₀ ∈ U₂ := ⟨hw₀U₁, by
      simpa [gramDet] using Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli₀⟩
    have hU₂_li : ∀ y ∈ U₂,
        LinearIndependent ℝ (fun k : Fin m ↦ W (idx k) y) := fun y hy ↦
      Matrix.det_gram_ne_zero_iff_linearIndependent.mp hy.2
    let E₀ : Fin m → Π y : M₁, TangentSpace J y := fun k y ↦
      gramSchmidtNormed ℝ (fun j : Fin m ↦ W (idx j) y) k
    have hE₀_mem : ∀ z ∈ U₂, ∀ j : Fin m, E₀ j z ∈ D₁ z := fun z hz j ↦ by
      have hmem_span : E₀ j z ∈
          Submodule.span ℝ (Set.range (fun i : Fin m ↦ W (idx i) z)) := by
        rw [← span_gramSchmidt ℝ (fun i : Fin m ↦ W (idx i) z),
          ← span_gramSchmidtNormed_range]
        exact Submodule.subset_span ⟨j, rfl⟩
      have hsub : Submodule.span ℝ (Set.range (fun i : Fin m ↦ W (idx i) z)) ≤ D₁ z := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hW_mem z hz.1 (idx i)
      exact hsub hmem_span
    have hE₀_smOn : ∀ k : Fin m, CMDiff[U₂] ∞ (T% (E₀ k)) := fun k y hy ↦ by
      apply ContMDiffAt.contMDiffWithinAt
      apply ContMDiffAt.gramSchmidtNormed_bundle
        (I := J) (F := F) (v := fun j ↦ W (idx j)) (j := k)
      · exact fun j _ ↦ (hW_sm (idx j)).contMDiffAt
      · exact (hU₂_li y hy).linearIndepOn _
    obtain ⟨ρ, hρ_supp, -⟩ :=
      (SmoothBumpFunction.nhds_basis_support (I := J) (hU₂_open.mem_nhds hw₀U₂)).mem_iff.mp
        (hU₂_open.mem_nhds hw₀U₂)
    obtain ⟨U₃, hU₃_sub, hU₃_open, hw₀U₃⟩ := mem_nhds_iff.mp ρ.eventuallyEq_one
    let E₁ : Fin m → Π y : M₁, TangentSpace J y := fun k ↦ (ρ : M₁ → ℝ) • E₀ k
    have hE₁_sm : ∀ k : Fin m, CMDiff ∞ (T% (E₁ k)) := fun k y ↦ by
      by_cases hy : y ∈ U₂
      · exact (ρ.contMDiff.contMDiffAt.smul_section
          ((hE₀_smOn k y hy).contMDiffAt (hU₂_open.mem_nhds hy)))
      · have hnot : y ∉ tsupport (ρ : M₁ → ℝ) := fun h ↦ hy (hρ_supp h)
        refine ((contMDiff_zeroSection ℝ (TangentSpace J) (n := ∞)).contMDiffAt
          (x := y)).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport (ρ : M₁ → ℝ)).isOpen_compl.mem_nhds hnot]
          with z hz
        simp [E₁, image_eq_zero_of_notMem_tsupport hz, zeroSection]
    have hU₃_U₂ : U₃ ⊆ U₂ := fun z hz ↦
      hρ_supp (subset_tsupport (ρ : M₁ → ℝ) (by
        intro h0; have h1 : ρ z = 1 := hU₃_sub hz; rw [h1] at h0; exact one_ne_zero h0))
    have hE₁_eq_U₃ : ∀ z ∈ U₃, ∀ k : Fin m, E₁ k z = E₀ k z := fun z hz k ↦ by
      have hz1 : ρ z = 1 := hU₃_sub hz; simp [E₁, hz1]
    refine ⟨U₃, E₁, hU₃_open, hw₀U₃, hE₁_sm, fun y hyU₃ ↦ ?_⟩
    have hyU₂ : y ∈ U₂ := hU₃_U₂ hyU₃
    have horth : Orthonormal ℝ (fun k : Fin m ↦ E₁ k y) := by
      simp_rw [hE₁_eq_U₃ y hyU₃]; exact gramSchmidtNormed_orthonormal (hU₂_li y hyU₂)
    have hspan : Submodule.span ℝ (Set.range (fun k : Fin m ↦ E₁ k y)) = D₁ y := by
      simp_rw [hE₁_eq_U₃ y hyU₃]
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hE₀_mem y hyU₂ k
      · rw [finrank_span_eq_card
          (gramSchmidtNormed_orthonormal (hU₂_li y hyU₂)).linearIndependent,
          Fintype.card_fin, hD₁_rank y]
    refine ⟨horth, hspan, fun k u ↦ ?_⟩
    let Z_prod : Π p : ℝ × M₁, TangentSpace (𝓘(ℝ, ℝ).prod J) p :=
      prodVectorField (0 : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t) (E₁ k)
    have hZ_mem : ∀ᶠ p in 𝓝 ((0 : ℝ), y), Z_prod p ∈ D p := by
      filter_upwards [(continuous_snd.continuousAt).preimage_mem_nhds
        (hU₃_open.mem_nhds hyU₃)] with p hp
      rw [hfib p.1 p.2 (Z_prod p), tangentSpaceProdEquiv_prodVectorField, hE₁_eq_U₃ p.2 hp k]
      exact hE₀_mem p.2 (hU₃_U₂ hp) k
    have hZ_sm : CMDiff ∞ (T% Z_prod) :=
      contMDiff_prodVectorField (n := ∞)
        (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) (hE₁_sm k)
    have hcov_Z := hD.covariantDerivative_mem ((hZ_sm ((0 : ℝ), y)).mdifferentiableAt (by simp))
      hZ_mem ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), y)).symm (0, u))
    have h0_at : MDiffAt (T% (0 : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t)) (0 : ℝ) :=
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) (n := ∞)).mdifferentiableAt
        (by simp)
    rw [hfib 0 y _, tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField h0_at
      ((hE₁_sm k y).mdifferentiableAt (by simp)),
      ContinuousLinearEquiv.apply_symm_apply] at hcov_Z
    exact hcov_Z
  have hD₁_flat : ∀ (w : M₁) (u₁ u₂ v₁ : TangentSpace J w), v₁ ∈ D₁ w →
      (leviCivitaConnection J M₁).curvatureTensor w u₁ u₂ v₁ = 0 :=
    fun w u₁ u₂ v₁ hv₁ ↦ by
      let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), w)
      have hprod := tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod ((0 : ℝ), w)
        (e.symm (0, u₁)) (e.symm (0, u₂)) (e.symm (0, v₁))
      have hR0 :=
        hflat ((0 : ℝ), w) (e.symm (0, u₁)) (e.symm (0, u₂)) (e.symm (0, v₁)) hv₁
      rw [hR0, map_zero] at hprod
      have h2 := congrArg Prod.snd hprod
      simp only [e, ContinuousLinearEquiv.apply_symm_apply] at h2
      exact h2.symm
  exact ⟨hD₁_par, hD₁_flat, hfib⟩

end SliceSubbundle

end TauCeti.Manifold

end
