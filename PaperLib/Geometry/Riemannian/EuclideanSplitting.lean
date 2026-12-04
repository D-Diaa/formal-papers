/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.RicciSoliton
public import PaperLib.Geometry.Riemannian.SubbundleSlice
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow

import PaperLib.Geometry.Riemannian.HessianSplitting
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Inductive Euclidean and Gradient Ricci Soliton Splitting Along Flat Parallel Subbundles

Pure-formalization under standard Lean axioms of inductive de Rham-type Euclidean splitting along
flat parallel tangent
subbundles, transverse Ricci reduction, and quadratic separation of gradient Ricci soliton
potentials:

1. **Inductive Euclidean splitting and transverse Ricci reduction**:
   `exists_euclidean_prod_isometry_of_isParallelSubbundle_flat_of_geodesicallyComplete`,
   `TauCeti.Manifold.exists_euclidean_prod_isometry_of_isParallelSubbundle_flat`,
   `TauCeti.Manifold.ricciTensor_snd_eq_of_euclidean_prod_isometry`, and
   `TauCeti.Manifold.ricciTensor_snd_pos_of_euclidean_prod_isometry_of_ker`.
2. **Gradient Ricci soliton potential separation and inductive soliton splitting**:
   `TauCeti.Manifold.IsGradientRicciSoliton.comp_isLocalRiemannianIsometry`,
   `TauCeti.Manifold.exists_soliton_potential_splitting_of_euclidean_prod_isometry`, and
   `TauCeti.Manifold.exists_soliton_splitting_of_isParallelSubbundle_flat`.

Subbundle pullback and product slice reduction are re-exported via
`PaperLib.Geometry.Riemannian.SubbundleSlice`; universal Riemannian coverings and simply
connected positive space forms live in `PaperLib.Geometry.Riemannian.PositiveSpaceForm`.

## Main declarations

- `exists_euclidean_prod_isometry_of_isParallelSubbundle_flat_of_geodesicallyComplete`,
  `TauCeti.Manifold.exists_euclidean_prod_isometry_of_isParallelSubbundle_flat`: inductive
  Euclidean splitting along a flat parallel subbundle of rank `m`.
- `TauCeti.Manifold.ricciTensor_snd_eq_of_euclidean_prod_isometry`,
  `TauCeti.Manifold.ricciTensor_snd_pos_of_euclidean_prod_isometry_of_ker`: Ricci reduction onto
  the transverse factor `N`.
- `TauCeti.Manifold.IsGradientRicciSoliton.comp_isLocalRiemannianIsometry`: pullback of a gradient
  Ricci soliton along a local Riemannian isometry.
- `TauCeti.Manifold.exists_soliton_potential_splitting_of_euclidean_prod_isometry`: quadratic
  separation of a gradient Ricci soliton potential across `Φ : ℝ^m × N ≃ M`.
- `TauCeti.Manifold.exists_soliton_splitting_of_isParallelSubbundle_flat`: combined inductive
  Euclidean splitting, transverse Ricci positivity, and soliton potential separation.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold Metric Module Set
  VectorField
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

namespace TauCeti.Manifold

universe u

/-! ### 1. Inductive Euclidean splitting along a flat parallel subbundle -/

section InductiveEuclideanSplitting

private theorem inductive_step_mem_iff
    {n k : ℕ}
    {P : Type u} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin (n + (k + 1)))) P]
    [RiemannianBundle (fun x : P ↦ TangentSpace (𝓡 (n + (k + 1))) x)]
    {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin (n + k))) M₁]
    [RiemannianBundle (fun y : M₁ ↦ TangentSpace (𝓡 (n + k)) y)]
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y)]
    {D_P : ∀ x : P, Submodule ℝ (TangentSpace (𝓡 (n + (k + 1))) x)}
    {D_prod :
      ∀ p : ℝ × M₁, Submodule ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (n + k))) p)}
    {D₁ : ∀ w : M₁, Submodule ℝ (TangentSpace (𝓡 (n + k)) w)}
    (Φ₁ :
      RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 (n + k))) (𝓡 (n + (k + 1))) (ℝ × M₁) P)
    (Φ_tail : RiemannianIsometry ((𝓡 k).prod (𝓡 n)) (𝓡 (n + k))
      (EuclideanSpace ℝ (Fin k) × N) M₁)
    (hD_prod : ∀ p, D_prod p = pullbackSubbundle (𝓘(ℝ, ℝ).prod (𝓡 (n + k)))
      (𝓡 (n + (k + 1))) Φ₁ D_P p)
    (hfib : ∀ (t : ℝ) (w : M₁) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (n + k))) (t, w)),
      v ∈ D_prod (t, w) ↔
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 (n + k)) (t, w) v).2 ∈ D₁ w)
    (hmem_tail : ∀ (z : EuclideanSpace ℝ (Fin k)) (y : N)
        (v : TangentSpace ((𝓡 k).prod (𝓡 n)) (z, y)),
      mfderiv ((𝓡 k).prod (𝓡 n)) (𝓡 (n + k)) Φ_tail (z, y) v ∈ D₁ (Φ_tail (z, y)) ↔
        (tangentSpaceProdEquiv (I := 𝓡 k) (J := 𝓡 n) (z, y) v).2 = 0)
    (z : EuclideanSpace ℝ (Fin (k + 1))) (y : N)
    (v : TangentSpace ((𝓡 (k + 1)).prod (𝓡 n)) (z, y)) :
    let Φ_prod := (RiemannianIsometry.refl 𝓘(ℝ, ℝ) ℝ).prodCongr Φ_tail
    let Ψ := eucSuccProdRiemannianIsometry k (J := 𝓡 n) (N := N)
    let Φ := (Ψ.trans Φ_prod).trans Φ₁
    mfderiv ((𝓡 (k + 1)).prod (𝓡 n)) (𝓡 (n + (k + 1))) Φ (z, y) v ∈ D_P (Φ (z, y)) ↔
      (tangentSpaceProdEquiv (I := 𝓡 (k + 1)) (J := 𝓡 n) (z, y) v).2 = 0 := by
  intro Φ_prod Ψ Φ
  let Φ₁₂ := Ψ.trans Φ_prod
  have hΦ_coe : ⇑Φ = ⇑Φ₁ ∘ ⇑Φ₁₂ := funext fun p ↦ Φ₁₂.trans_apply Φ₁ p
  have hΦ₁₂_coe : ⇑Φ₁₂ = ⇑Φ_prod ∘ ⇑Ψ :=
    funext fun p ↦ Ψ.trans_apply Φ_prod p
  have hstep1 :
      mfderiv ((𝓡 (k + 1)).prod (𝓡 n)) (𝓡 (n + (k + 1))) Φ (z, y) v ∈
        D_P (Φ (z, y)) ↔
      mfderiv ((𝓡 (k + 1)).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 (n + k)))
          Φ₁₂ (z, y) v ∈
        D_prod (Φ₁₂ (z, y)) := by
    have h : ∀ (f : EuclideanSpace ℝ (Fin (k + 1)) × N → P)
        (_ : f = ⇑Φ₁ ∘ ⇑Φ₁₂),
        mfderiv ((𝓡 (k + 1)).prod (𝓡 n)) (𝓡 (n + (k + 1))) f (z, y) v ∈
          D_P (f (z, y)) ↔
        mfderiv ((𝓡 (k + 1)).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 (n + k)))
          Φ₁₂ (z, y) v ∈
          D_prod (Φ₁₂ (z, y)) := by
      rintro _ rfl
      rw [mfderiv_comp_apply (z, y) (Φ₁.mdifferentiableAt _) (Φ₁₂.mdifferentiableAt _) v,
        hD_prod]
      exact (mem_pullbackSubbundle_iff (f := Φ₁) (D := D_P)).symm
    exact h Φ hΦ_coe
  rw [hstep1]
  have hstep2 : ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) × N → ℝ × M₁)
      (_ : g = Prod.map (@id ℝ) ⇑Φ_tail ∘ ⇑Ψ),
      mfderiv ((𝓡 (k + 1)).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 (n + k))) g (z, y) v ∈
        D_prod (g (z, y)) ↔
        (tangentSpaceProdEquiv (I := 𝓡 (k + 1)) (J := 𝓡 n) (z, y) v).2 = 0 := by
    rintro _ rfl
    have hpm_diff : MDiffAt (Prod.map (@id ℝ) ⇑Φ_tail) (Ψ (z, y)) := by
      have hfn : Prod.map (@id ℝ) ⇑Φ_tail = ⇑Φ_prod := funext fun p ↦ by
        rw [RiemannianIsometry.prodCongr_apply, RiemannianIsometry.refl_apply]; rfl
      rw [hfn]; exact Φ_prod.mdifferentiableAt (Ψ (z, y))
    rw [mfderiv_comp_apply (z, y) hpm_diff (Ψ.mdifferentiableAt (z, y)) v,
      Function.comp_apply, Prod.map_apply, hfib _ (Φ_tail (Ψ (z, y)).2),
      ← (tangentSpaceProdEquiv (Ψ (z, y))).symm_apply_apply
        (mfderiv ((𝓡 (k + 1)).prod (𝓡 n))
          (𝓘(ℝ, ℝ).prod ((𝓡 k).prod (𝓡 n))) Ψ (z, y) v),
      mfderiv_prodMap_apply mdifferentiableAt_id (Φ_tail.mdifferentiableAt (Ψ (z, y)).2),
      ContinuousLinearEquiv.apply_symm_apply]
    have hmem_p := hmem_tail (Ψ (z, y)).2.1 (Ψ (z, y)).2.2
    rw [Prod.eta (Ψ (z, y)).2] at hmem_p
    rw [hmem_p]
    exact Eq.to_iff (congrArg (· = 0)
      (TauCeti.Manifold.mfderiv_eucSuccProdRiemannianIsometry_snd_snd k (z, y) v))
  refine hstep2 Φ₁₂ (hΦ₁₂_coe.trans ?_)
  funext p
  rw [Function.comp_apply, Function.comp_apply, RiemannianIsometry.prodCongr_apply,
    RiemannianIsometry.refl_apply]
  rfl

private theorem prod_orthogonal_iff_fst_eq_zero
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun z : M ↦ TangentSpace I z)]
    (Φ : RiemannianIsometry (I₁.prod I₂) I (M₁ × M₂) M)
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hmem : ∀ (x : M₁) (y : M₂) (v : TangentSpace (I₁.prod I₂) (x, y)),
      mfderiv (I₁.prod I₂) I Φ (x, y) v ∈ D (Φ (x, y)) ↔
        (tangentSpaceProdEquiv (I := I₁) (J := I₂) (x, y) v).2 = 0)
    (x : M₁) (y : M₂) (v : TangentSpace (I₁.prod I₂) (x, y)) :
    mfderiv (I₁.prod I₂) I Φ (x, y) v ∈ (D (Φ (x, y)))ᗮ ↔
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) (x, y) v).1 = 0 := by
  let e := tangentSpaceProdEquiv (I := I₁) (J := I₂) (x, y)
  constructor
  · intro hv_orth
    have h1 : mfderiv (I₁.prod I₂) I Φ (x, y) (e.symm ((e v).1, 0)) ∈ D (Φ (x, y)) :=
      (hmem x y (e.symm ((e v).1, 0))).mpr (by simp [e])
    have h0 := hv_orth _ h1
    rw [Φ.inner_mfderiv (x, y) (e.symm ((e v).1, 0)) v,
      inner_tangentSpace_prod (I := I₁) (J := I₂) (x, y) (e.symm ((e v).1, 0)) v] at h0
    simp only [e, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, add_zero,
      inner_self_eq_zero] at h0
    exact h0
  · intro hv1 u huD
    obtain ⟨w, rfl⟩ := Φ.isLocalRiemannianIsometry.mfderiv_surjective (x, y) u
    have hw2 : (e w).2 = 0 := (hmem x y w).mp huD
    rw [Φ.inner_mfderiv (x, y) w v,
      inner_tangentSpace_prod (I := I₁) (J := I₂) (x, y) w v]
    change inner ℝ (e w).1 (e v).1 + inner ℝ (e w).2 (e v).2 = 0
    rw [hv1, hw2, inner_zero_left, inner_zero_right, add_zero]

private theorem exists_euclidean_prod_isometry_aux (n : ℕ) :
    ∀ (k : ℕ)
      (P : Type u) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin (n + k))) P]
      [T2Space P] [ConnectedSpace P] [SimplyConnectedSpace P] [IsManifold (𝓡 (n + k)) ∞ P]
      [RiemannianBundle (fun x : P ↦ TangentSpace (𝓡 (n + k)) x)]
      [IsContMDiffRiemannianBundle (𝓡 (n + k)) ∞ (EuclideanSpace ℝ (Fin (n + k)))
        (fun x : P ↦ TangentSpace (𝓡 (n + k)) x)],
      (∀ x : P, IsGeodesicallyCompleteAt (𝓡 (n + k)) P x) →
      ∀ {D_P : ∀ x : P, Submodule ℝ (TangentSpace (𝓡 (n + k)) x)},
      IsParallelSubbundle (𝓡 (n + k)) D_P k →
      (∀ (x : P) (u w v : TangentSpace (𝓡 (n + k)) x),
        v ∈ D_P x →
          (leviCivitaConnection (𝓡 (n + k)) P).curvatureTensor x u w v = 0) →
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
        (_ : T2Space N) (_ : ConnectedSpace N) (_ : SimplyConnectedSpace N)
        (_ : IsManifold (𝓡 n) ∞ N)
        (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
        (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun y : N ↦ TangentSpace (𝓡 n) y))
        (Φ : RiemannianIsometry ((𝓡 k).prod (𝓡 n)) (𝓡 (n + k))
          (EuclideanSpace ℝ (Fin k) × N) P),
        (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
        (∀ (z : EuclideanSpace ℝ (Fin k)) (y : N)
            (v : TangentSpace ((𝓡 k).prod (𝓡 n)) (z, y)),
          mfderiv ((𝓡 k).prod (𝓡 n)) (𝓡 (n + k)) Φ (z, y) v ∈ D_P (Φ (z, y)) ↔
            (tangentSpaceProdEquiv (I := 𝓡 k) (J := 𝓡 n) (z, y) v).2 = 0) ∧
        (∀ (z : EuclideanSpace ℝ (Fin k)) (y : N)
            (v : TangentSpace ((𝓡 k).prod (𝓡 n)) (z, y)),
          mfderiv ((𝓡 k).prod (𝓡 n)) (𝓡 (n + k)) Φ (z, y) v ∈ (D_P (Φ (z, y)))ᗮ ↔
            (tangentSpaceProdEquiv (I := 𝓡 k) (J := 𝓡 n) (z, y) v).1 = 0)
  | 0, P, _, _, _, _, _, _, _, _, hcomp_P, D_P, hD_P, _ => by
    let Φ : RiemannianIsometry ((𝓡 0).prod (𝓡 n)) (𝓡 n)
        (EuclideanSpace ℝ (Fin 0) × P) P :=
      eucZeroProdRiemannianIsometry (J := 𝓡 n) (N := P)
    have hΦ_mem : ∀ (z : EuclideanSpace ℝ (Fin 0)) (y : P)
        (v : TangentSpace ((𝓡 0).prod (𝓡 n)) (z, y)),
        mfderiv ((𝓡 0).prod (𝓡 n)) (𝓡 n) Φ (z, y) v ∈ D_P (Φ (z, y)) ↔
          (tangentSpaceProdEquiv (I := 𝓡 0) (J := 𝓡 n) (z, y) v).2 = 0 := fun z y v ↦ by
      rw [Submodule.finrank_eq_zero.mp (hD_P.finrank_eq (Φ (z, y))), Submodule.mem_bot]
      refine ⟨fun hv ↦ ?_, fun hv2 ↦ ?_⟩
      · have hv0 : v = 0 := Φ.isLocalRiemannianIsometry.mfderiv_injective (z, y)
          (hv.trans (map_zero _).symm)
        subst hv0; simp
      · have hv0 : v = 0 := by
          apply (tangentSpaceProdEquiv (I := 𝓡 0) (J := 𝓡 n) (z, y)).injective
          rw [map_zero]
          exact Prod.ext
            ((tangentSpaceCastModel (𝓡 0) z).injective (Subsingleton.elim _ _)) hv2
        rw [hv0, map_zero]
    exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, Φ, hcomp_P,
      hΦ_mem, prod_orthogonal_iff_fst_eq_zero Φ hΦ_mem⟩
  | k + 1, P, _, _, _, _, _, _, _, _, hcomp_P, D_P, hD_P, hflat_P => by
    obtain ⟨φ, hφ_sm, hφ_mem, hφ_norm, hφ_hess⟩ :=
      exists_hessian_eq_zero_of_isParallelSubbundle_flat hD_P (Nat.succ_pos k) hflat_P
    have hφ_nc : ∃ x₁ x₂ : P, φ x₁ ≠ φ x₂ := by
      obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace P).toNonempty
      by_contra! hconst
      have h0 : mgradient (𝓡 (n + (k + 1))) φ x₀ = 0 := by
        rw [show φ = fun _ ↦ φ x₀ from funext fun x ↦ hconst x x₀, mgradient_const]; rfl
      have h1 := hφ_norm x₀; rw [h0, norm_zero] at h1; norm_num at h1
    obtain ⟨M₁, _, _, _, _, _, _, _, Φ₁, hcomp_M₁, a, b, ha_ne, haff⟩ :=
      isometric_splitting_of_hessian_eq_zero (I := 𝓡 (n + (k + 1))) (M := P) (n := n + k)
        (by rw [finrank_euclideanSpace_fin]; omega) hcomp_P hφ_sm hφ_nc hφ_hess
    have _ : SimplyConnectedSpace M₁ := by
      let _ : SimplyConnectedSpace (ℝ × M₁) :=
        Φ₁.toDiffeomorph.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
      let _ : Nonempty M₁ := (inferInstance : ConnectedSpace M₁).toNonempty
      let _ : PathConnectedSpace M₁ := (𝓡 (n + k)).pathConnectedSpace M₁
      rw [simply_connected_iff_loops_nullhomotopic]
      refine ⟨inferInstance, fun w₀ γ ↦ ?_⟩
      let γ_prod : Path ((0 : ℝ), w₀) ((0 : ℝ), w₀) :=
        { toFun := fun t ↦ ((0 : ℝ), γ t)
          continuous_toFun := continuous_const.prodMk γ.continuous
          source' := by simp
          target' := by simp }
      obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic γ_prod (Path.refl ((0 : ℝ), w₀))
      exact ⟨{ toFun := fun st ↦ (H st).2
               continuous_toFun := continuous_snd.comp H.continuous
               map_zero_left := fun t ↦ congrArg Prod.snd (H.map_zero_left t)
               map_one_left := fun t ↦ congrArg Prod.snd (H.map_one_left t)
               prop' := fun t s hs ↦ congrArg Prod.snd (H.prop' t s hs) }⟩
    let D_prod :=
      pullbackSubbundle (𝓘(ℝ, ℝ).prod (𝓡 (n + k))) (𝓡 (n + (k + 1))) Φ₁ D_P
    have hD_prod_par : IsParallelSubbundle (𝓘(ℝ, ℝ).prod (𝓡 (n + k))) D_prod (k + 1) :=
      hD_P.pullback Φ₁.isLocalRiemannianIsometry
    have hD_prod_flat :=
      curvatureTensor_eq_zero_of_mem_pullbackSubbundle Φ₁.isLocalRiemannianIsometry hflat_P
    have hEt_mem : ∀ p : ℝ × M₁,
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 (n + k)) p).symm
          (constRealField 1 p.1, 0) ∈ D_prod p := fun ⟨t, w⟩ ↦ by
      rw [mem_pullbackSubbundle_iff]
      have hmg := mgradient_comp_linear_affine Φ₁ hφ_sm haff t w
      have heq : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n + k))) (𝓡 (n + (k + 1))) Φ₁ (t, w)
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 (n + k)) (t, w)).symm
            (constRealField 1 t, 0)) =
          a⁻¹ • mgradient (𝓡 (n + (k + 1))) φ (Φ₁ (t, w)) := by
        rw [hmg, smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
      rw [heq]; exact (D_P _).smul_mem a⁻¹ (hφ_mem _)
    obtain ⟨hD₁_par, hD₁_flat, hfib⟩ :=
      slice_parallel_subbundle_of_prod_real hD_prod_par hD_prod_flat hEt_mem
    obtain ⟨N, _, _, _, _, _, _, _, _, Φ_tail, hcomp_N, hmem_tail, -⟩ :=
      exists_euclidean_prod_isometry_aux n k M₁ hcomp_M₁ hD₁_par hD₁_flat
    let Φ_prod := (RiemannianIsometry.refl 𝓘(ℝ, ℝ) ℝ).prodCongr Φ_tail
    let Ψ := eucSuccProdRiemannianIsometry k (J := 𝓡 n) (N := N)
    let Φ := (Ψ.trans Φ_prod).trans Φ₁
    have hΦ_mem : ∀ (z : EuclideanSpace ℝ (Fin (k + 1))) (y : N)
        (v : TangentSpace ((𝓡 (k + 1)).prod (𝓡 n)) (z, y)),
        mfderiv ((𝓡 (k + 1)).prod (𝓡 n)) (𝓡 (n + (k + 1))) Φ (z, y) v ∈
          D_P (Φ (z, y)) ↔
          (tangentSpaceProdEquiv (I := 𝓡 (k + 1)) (J := 𝓡 n) (z, y) v).2 = 0 :=
      inductive_step_mem_iff Φ₁ Φ_tail (fun _ ↦ rfl) hfib hmem_tail
    exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, Φ, hcomp_N, hΦ_mem,
      prod_orthogonal_iff_fst_eq_zero Φ hΦ_mem⟩

/-- **Inductive Euclidean splitting along a flat parallel subbundle (geodesic-completeness form)**:
every geodesically complete, connected, simply connected, boundaryless, Hausdorff smooth
`(n + m)`-dimensional Riemannian manifold `(M, g)` carrying a rank-`m` flat smooth parallel
subbundle `D ⊆ TM` splits globally and isometrically as `Φ : ℝ^m × N ≃ M`, where `(N, g_N)`
is a geodesically complete, connected, simply connected, boundaryless, Hausdorff smooth
`n`-dimensional Riemannian manifold modeled on `𝓡 n` (in the same universe as `M`), with `dΦ`
mapping `T ℝ^m × {0}` onto `D` and `{0} × TN` onto `D^⊥`. -/
theorem exists_euclidean_prod_isometry_of_isParallelSubbundle_flat_of_geodesicallyComplete
    {n m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [SimplyConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = n + m)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} (hD : IsParallelSubbundle I D m)
    (hflat : ∀ (x : M) (u w v : TangentSpace I x),
      v ∈ D x → (leviCivitaConnection I M).curvatureTensor x u w v = 0) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : SimplyConnectedSpace N)
      (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (Φ : RiemannianIsometry ((𝓡 m).prod (𝓡 n)) I (EuclideanSpace ℝ (Fin m) × N) M),
      (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
      (∀ (z : EuclideanSpace ℝ (Fin m)) (y : N)
          (v : TangentSpace ((𝓡 m).prod (𝓡 n)) (z, y)),
        mfderiv ((𝓡 m).prod (𝓡 n)) I Φ (z, y) v ∈ D (Φ (z, y)) ↔
          (tangentSpaceProdEquiv (I := 𝓡 m) (J := 𝓡 n) (z, y) v).2 = 0) ∧
      (∀ (z : EuclideanSpace ℝ (Fin m)) (y : N)
          (v : TangentSpace ((𝓡 m).prod (𝓡 n)) (z, y)),
        mfderiv ((𝓡 m).prod (𝓡 n)) I Φ (z, y) v ∈ (D (Φ (z, y)))ᗮ ↔
          (tangentSpaceProdEquiv (I := 𝓡 m) (J := 𝓡 n) (z, y) v).1 = 0) := by
  obtain ⟨M₀, _, _, _, _, _, _, _, _, ⟨Φ₀⟩⟩ :=
    exists_euclidean_model_isometry_zero (I := I) (M := M) (n := n + m) hdim
  obtain ⟨N, _, _, _, _, _, _, _, _, Φ_P, hcomp_N, hmem_P, -⟩ :=
    exists_euclidean_prod_isometry_aux n m M₀
      (fun x ↦ (Φ₀.isGeodesicallyCompleteAt_iff x).mpr (hcomp (Φ₀ x)))
      (hD.pullback Φ₀.isLocalRiemannianIsometry)
      (curvatureTensor_eq_zero_of_mem_pullbackSubbundle Φ₀.isLocalRiemannianIsometry hflat)
  let Φ := Φ_P.trans Φ₀
  have hΦ_coe : ⇑Φ = ⇑Φ₀ ∘ ⇑Φ_P := funext fun p ↦ Φ_P.trans_apply Φ₀ p
  have hmem_gen : ∀ (f : EuclideanSpace ℝ (Fin m) × N → M) (_ : f = ⇑Φ₀ ∘ ⇑Φ_P)
      (z : EuclideanSpace ℝ (Fin m)) (y : N)
      (v : TangentSpace ((𝓡 m).prod (𝓡 n)) (z, y)),
      mfderiv ((𝓡 m).prod (𝓡 n)) I f (z, y) v ∈ D (f (z, y)) ↔
        (tangentSpaceProdEquiv (I := 𝓡 m) (J := 𝓡 n) (z, y) v).2 = 0 := by
    rintro _ rfl z y v
    rw [mfderiv_comp_apply (z, y) (Φ₀.mdifferentiableAt _) (Φ_P.mdifferentiableAt _) v]
    exact (mem_pullbackSubbundle_iff (f := Φ₀) (D := D)).symm.trans (hmem_P z y v)
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Φ, hcomp_N,
    hmem_gen Φ hΦ_coe, prod_orthogonal_iff_fst_eq_zero Φ (hmem_gen Φ hΦ_coe)⟩

/-- **Complete-space inductive Euclidean splitting along a flat parallel subbundle**:
every complete, connected, simply connected, boundaryless smooth `(n + m)`-dimensional Riemannian
manifold `(M, g)` carrying a rank-`m` flat smooth parallel subbundle `D ⊆ TM` splits globally and
isometrically as `Φ : ℝ^m × N ≃ M`, where `(N, g_N)` is a complete, connected, simply
connected, boundaryless smooth `n`-dimensional Riemannian manifold modeled on `𝓡 n` (in the same
universe as `M`), with `dΦ` mapping `T ℝ^m × {0}` onto `D` and `{0} × TN` onto `D^⊥`. -/
theorem exists_euclidean_prod_isometry_of_isParallelSubbundle_flat
    {n m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [SimplyConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = n + m)
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} (hD : IsParallelSubbundle I D m)
    (hflat : ∀ (x : M) (u w v : TangentSpace I x),
      v ∈ D x → (leviCivitaConnection I M).curvatureTensor x u w v = 0) :
    ∃ (N : Type u) (_ : MetricSpace N) (_ : CompleteSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : ConnectedSpace N) (_ : SimplyConnectedSpace N)
      (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsRiemannianManifold (𝓡 n) N)
      (Φ : RiemannianIsometry ((𝓡 m).prod (𝓡 n)) I (EuclideanSpace ℝ (Fin m) × N) M),
      (∀ (z : EuclideanSpace ℝ (Fin m)) (y : N)
          (v : TangentSpace ((𝓡 m).prod (𝓡 n)) (z, y)),
        mfderiv ((𝓡 m).prod (𝓡 n)) I Φ (z, y) v ∈ D (Φ (z, y)) ↔
          (tangentSpaceProdEquiv (I := 𝓡 m) (J := 𝓡 n) (z, y) v).2 = 0) ∧
      (∀ (z : EuclideanSpace ℝ (Fin m)) (y : N)
          (v : TangentSpace ((𝓡 m).prod (𝓡 n)) (z, y)),
        mfderiv ((𝓡 m).prod (𝓡 n)) I Φ (z, y) v ∈ (D (Φ (z, y)))ᗮ ↔
          (tangentSpaceProdEquiv (I := 𝓡 m) (J := 𝓡 n) (z, y) v).1 = 0) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨N, _, _, _, _, _, _, _, _, Φ, hcomp_N, hmem, horth⟩ :=
    exists_euclidean_prod_isometry_of_isParallelSubbundle_flat_of_geodesicallyComplete
      (I := I) (M := M) hdim
      (fun x ↦ isGeodesicallyCompleteAt_of_completeSpace (I := I) x) hD hflat
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
    (F := EuclideanSpace ℝ (Fin n)) (V := fun y : N ↦ TangentSpace (𝓡 n) y)
  let _ : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  let _ : MetricSpace N := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) N
  obtain ⟨y₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
  have hComplete_N : CompleteSpace N :=
    (completeSpace_iff_isGeodesicallyCompleteAt (I := 𝓡 n) y₀).mpr (hcomp_N y₀)
  exact ⟨N, inferInstance, hComplete_N, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Φ, hmem, horth⟩

section RicciReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {m : ℕ}

/-- Under a Riemannian product isometry `Φ : ℝ^m × N ≃ M`, the Ricci tensor of `N` agrees with
the Ricci tensor of `M` pushed forward along `{0} × TN`. -/
theorem ricciTensor_snd_eq_of_euclidean_prod_isometry
    (Φ : RiemannianIsometry ((𝓡 m).prod J) I (EuclideanSpace ℝ (Fin m) × N) M)
    (z : EuclideanSpace ℝ (Fin m)) (y : N) (w₁ w₂ : TangentSpace J y) :
    (leviCivitaConnection J N).ricciTensor y w₁ w₂ =
      (leviCivitaConnection I M).ricciTensor (Φ (z, y))
        (mfderiv ((𝓡 m).prod J) I Φ (z, y)
          ((tangentSpaceProdEquiv (I := 𝓡 m) (J := J) (z, y)).symm (0, w₁)))
        (mfderiv ((𝓡 m).prod J) I Φ (z, y)
          ((tangentSpaceProdEquiv (I := 𝓡 m) (J := J) (z, y)).symm (0, w₂))) := by
  rw [Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv (z, y),
    ricciTensor_leviCivitaConnection_prod (z, y),
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    ricciTensor_leviCivitaConnection_model_space]
  simp

/-- If `Φ : ℝ^m × N ≃ M` maps `T ℝ^m × {0}` onto `D`, `Ric_M ≥ 0`, and
`Ric_M(v, v) = 0 ↔ v ∈ D`, then `Ric_N` is strictly positive definite on `N`. -/
theorem ricciTensor_snd_pos_of_euclidean_prod_isometry_of_ker
    (Φ : RiemannianIsometry ((𝓡 m).prod J) I (EuclideanSpace ℝ (Fin m) × N) M)
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hmem : ∀ (z : EuclideanSpace ℝ (Fin m)) (y : N)
        (v : TangentSpace ((𝓡 m).prod J) (z, y)),
      mfderiv ((𝓡 m).prod J) I Φ (z, y) v ∈ D (Φ (z, y)) ↔
        (tangentSpaceProdEquiv (I := 𝓡 m) (J := J) (z, y) v).2 = 0)
    (hRic_nonneg : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hRic_ker : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = 0 ↔ v ∈ D x)
    (y : N) {w : TangentSpace J y} (hw : w ≠ 0) :
    0 < (leviCivitaConnection J N).ricciTensor y w w := by
  let z : EuclideanSpace ℝ (Fin m) := 0
  let v : TangentSpace ((𝓡 m).prod J) (z, y) :=
    (tangentSpaceProdEquiv (I := 𝓡 m) (J := J) (z, y)).symm (0, w)
  rw [ricciTensor_snd_eq_of_euclidean_prod_isometry Φ z y w w]
  refine lt_of_le_of_ne (hRic_nonneg _ _) fun hzero ↦ hw ?_
  have hw0 := (hmem z y v).mp ((hRic_ker (Φ (z, y)) _).mp hzero.symm)
  dsimp only [v] at hw0; rwa [ContinuousLinearEquiv.apply_symm_apply] at hw0

end RicciReduction

end InductiveEuclideanSplitting

/-! ### 2. Gradient Ricci soliton potential separation and inductive soliton splitting -/

section SolitonPotentialSplitting

private theorem quadratic_of_second_deriv_eq_const {f₁ : ℝ → ℝ} {K : ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hd2 : ∀ r : ℝ, deriv (deriv f₁) r = K) :
    ∃ α β : ℝ, ∀ r : ℝ, f₁ r = (K / 2) * r ^ 2 + α * r + β := by
  set α := deriv f₁ 0
  have hf2 : ContDiff ℝ (1 + 1 : ℕ∞ω) f₁ := hf₁.of_le (by simp)
  have hd_diff : Differentiable ℝ (deriv f₁) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2.differentiable one_ne_zero
  have hd1 : ∀ r : ℝ, deriv f₁ r = K * r + α := fun r ↦ by
    have hc := is_const_of_deriv_eq_zero (hd_diff.sub (differentiable_id.const_mul K))
      (fun s ↦ by
        have h2 : HasDerivAt (fun t : ℝ ↦ K * t) K s := by
          simpa [mul_one] using (hasDerivAt_id s).const_mul K
        exact ((hd_diff s).hasDerivAt.sub h2).deriv.trans (by rw [hd2 s, sub_self])) r 0
    change deriv f₁ r - K * r = deriv f₁ 0 - K * 0 at hc; linarith
  refine ⟨α, f₁ 0, fun r ↦ ?_⟩
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ f₁ s - ((K / 2) * s ^ 2 + α * s)) :=
    (hf₁.differentiable (by simp)).sub
      (((differentiable_id.pow 2).const_mul (K / 2)).add (differentiable_id.const_mul α))
  have hder :
      ∀ s : ℝ, deriv (fun t : ℝ ↦ f₁ t - ((K / 2) * t ^ 2 + α * t)) s = 0 := fun s ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ (K / 2) * t ^ 2 + α * t) (K * s + α) s := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α s := by
        simpa [mul_one] using (hasDerivAt_id s).const_mul α
      convert (hsq.const_mul (K / 2)).add hlin using 1; ring
    exact ((hf₁.differentiable (by simp) s).hasDerivAt.sub h2).deriv.trans
      (by rw [hd1 s, sub_self])
  have hc := is_const_of_deriv_eq_zero hdiff hder r 0
  change f₁ r - ((K / 2) * r ^ 2 + α * r) = f₁ 0 - ((K / 2) * 0 ^ 2 + α * 0) at hc
  linarith [zero_pow two_ne_zero (M₀ := ℝ)]

section RealProdSolitonHelpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

private theorem mvfderiv_prod_constRealField_one
    {g : ℝ × N → ℝ} {r : ℝ} {w : N}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) g (r, w)) :
    mvfderiv (𝓘(ℝ, ℝ).prod J) g (r, w)
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) (r, w)) =
      deriv (fun t : ℝ ↦ g (t, w)) r := by
  let γ : ℝ → ℝ × N := fun t ↦ (t, w)
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ r
      ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] TangentSpace J w)) :=
    (hasMFDerivAt_id r).prodMk (hasMFDerivAt_const w r)
  have hvel : curveVelocity (𝓘(ℝ, ℝ).prod J) γ r =
      prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) (r, w) := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).injective
    rw [curveVelocity_apply, hγ.mfderiv, tangentSpaceProdEquiv_apply,
      tangentSpaceProdEquiv_prodVectorField]; rfl
  rw [← hvel]
  exact (hasDerivAt_comp_curve hg (hasMFDerivAt_curveVelocity hγ.mdifferentiableAt)).deriv.symm

private theorem mdifferentiableAt_deriv_fst [IsManifold J ∞ N]
    {g : ℝ × N → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g) (p : ℝ × N) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ)
      (fun q : ℝ × N ↦ deriv (fun t : ℝ ↦ g (t, q.2)) q.1) p := by
  let E_r := prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y)
  have hEr : CMDiff ∞ (T% E_r) :=
    contMDiff_prodVectorField (n := ∞)
      (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
      (contMDiff_zeroSection ℝ (TangentSpace J))
  rw [show (fun q : ℝ × N ↦ deriv (fun t : ℝ ↦ g (t, q.2)) q.1) =
    fun q ↦ mvfderiv (𝓘(ℝ, ℝ).prod J) g q (E_r q) from funext fun ⟨t, y⟩ ↦
      (mvfderiv_prod_constRealField_one (hg.mdifferentiable (by simp) (t, y))).symm]
  let _ : IsManifold (𝓘(ℝ, ℝ).prod J) (minSmoothness ℝ 2) (ℝ × N) :=
    IsManifold.of_le (n := ∞) (by simp)
  exact TauCeti.mdifferentiableAt_mvfderiv_apply (hg p) (by simp) (hEr.mdifferentiable (by simp) p)

variable [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private theorem hessian_prod_real_apply_constRealField_one
    {g : ℝ × N → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g) (p : ℝ × N)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod J) p) :
    hessian (𝓘(ℝ, ℝ).prod J) g p u
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) p) =
      mvfderiv (𝓘(ℝ, ℝ).prod J)
        (fun q : ℝ × N ↦ deriv (fun t : ℝ ↦ g (t, q.2)) q.1) p u := by
  let E_r := prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y)
  have hEr : CMDiff ∞ (T% E_r) :=
    contMDiff_prodVectorField (n := ∞)
      (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
      (contMDiff_zeroSection ℝ (TangentSpace J))
  have hsub := hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, ℝ).prod J) p
    (hg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞) p) (FiberBundle.extend (ℝ × F) u) E_r
    (hEr.mdifferentiable (by simp) p)
  simp only [FiberBundle.extend_apply_self] at hsub
  rw [leviCivitaConnection_prod_constRealField_zero, map_zero, sub_zero] at hsub
  rw [hsub, show (fun q : ℝ × N ↦ mvfderiv (𝓘(ℝ, ℝ).prod J) g q (E_r q)) =
    fun q : ℝ × N ↦ deriv (fun t : ℝ ↦ g (t, q.2)) q.1 from funext fun ⟨r, w⟩ ↦
      mvfderiv_prod_constRealField_one (hg.mdifferentiable (by simp) (r, w))]

private theorem hessian_prod_real_snd_snd_diag
    {g : ℝ × N → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g)
    (r : ℝ) (w : N) (v : TangentSpace J w) :
    hessian (𝓘(ℝ, ℝ).prod J) g (r, w)
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).symm (0, v))
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).symm (0, v)) =
      hessian J (fun y : N ↦ g (r, y)) w v v := by
  let W : (y : N) → TangentSpace J y := FiberBundle.extend F v
  have hW_diff : MDiffAt (T% W) w := FiberBundle.mdifferentiableAt_extend J F v
  have hZ_diff : MDiffAt (T% (0 : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t)) r :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) (n := 1)).mdifferentiable one_ne_zero r
  let W_prod := prodVectorField (0 : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t) W
  have hWp_diff : MDiffAt (T% W_prod) (r, w) := mdifferentiableAt_prodVectorField hZ_diff hW_diff
  have hWp_at : W_prod (r, w) = (tangentSpaceProdEquiv (r, w)).symm (0, v) := by
    apply (tangentSpaceProdEquiv (r, w)).injective
    rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]; simp [W]
  let ι : N → ℝ × N := fun y ↦ (r, y)
  have hι_at : ∀ y : N, HasMFDerivAt J (𝓘(ℝ, ℝ).prod J) ι y
      ((0 : TangentSpace J y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) r).prod
        (ContinuousLinearMap.id ℝ _)) :=
    fun y ↦ (hasMFDerivAt_const r y).prodMk (hasMFDerivAt_id y)
  have hι_vec : ∀ (y : N) (u : TangentSpace J y),
      mfderiv J (𝓘(ℝ, ℝ).prod J) ι y u = (tangentSpaceProdEquiv (r, y)).symm (0, u) :=
    fun y u ↦ by rw [(hι_at y).mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
  have hgr_sm : ContMDiff J 𝓘(ℝ) ∞ (g ∘ ι) :=
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hsub_prod := hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, ℝ).prod J) (r, w)
    (hg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞) (r, w)) W_prod W_prod hWp_diff
  have hsub_N := hessian_apply_eq_mvfderiv_sub (I := J) w
    (hgr_sm.of_le (by simp : (2 : ℕ∞ω) ≤ ∞) w) W W hW_diff
  rw [hWp_at] at hsub_prod; rw [show W w = v from FiberBundle.extend_apply_self F v] at hsub_N
  have hcov_eq :
      (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N)) W_prod (r, w) (W_prod (r, w)) =
      mfderiv J (𝓘(ℝ, ℝ).prod J) ι w ((leviCivitaConnection J N) W w (W w)) := by
    rw [hι_vec w]; apply (tangentSpaceProdEquiv (r, w)).injective
    rw [leviCivitaConnection_prodVectorField hZ_diff hW_diff,
      tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]
    have hzero :=
      ((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).isCovariantDerivativeOn (s := univ)).zero
        (mem_univ r)
    change ((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) 0 r 0, _) = (0, _); rw [hzero, zero_apply]
  have hterm2 : mvfderiv (𝓘(ℝ, ℝ).prod J) g (r, w)
      ((leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N)) W_prod (r, w) (W_prod (r, w))) =
      mvfderiv J (g ∘ ι) w ((leviCivitaConnection J N) W w v) := by
    rw [hcov_eq, show W w = v from FiberBundle.extend_apply_self F v]
    exact (mfderiv_comp_apply w (hg.mdifferentiable (by simp) (r, w))
      (hι_at w).mdifferentiableAt ((leviCivitaConnection J N) W w v)).symm
  have hdg_comp : (fun q ↦ mvfderiv (𝓘(ℝ, ℝ).prod J) g q (W_prod q)) ∘ ι =
      fun y ↦ mvfderiv J (g ∘ ι) y (W y) := funext fun y ↦ by
    have hWy : W_prod (r, y) = mfderiv J (𝓘(ℝ, ℝ).prod J) ι y (W y) := by
      rw [hι_vec y]; apply (tangentSpaceProdEquiv (r, y)).injective
      rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]; rfl
    change mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) g (r, y) (W_prod (r, y)) =
      mfderiv J 𝓘(ℝ) (g ∘ ι) y (W y)
    rw [hWy, mfderiv_comp_apply y (hg.mdifferentiable (by simp) (r, y))
      (hι_at y).mdifferentiableAt (W y)]
  have hterm1 :
      mvfderiv (𝓘(ℝ, ℝ).prod J) (fun q ↦ mvfderiv (𝓘(ℝ, ℝ).prod J) g q (W_prod q))
        (r, w) (W_prod (r, w)) =
      mvfderiv J (fun y ↦ mvfderiv J (g ∘ ι) y (W y)) w v := by
    rw [← hdg_comp, hWp_at, ← hι_vec w v]
    let _ : IsManifold (𝓘(ℝ, ℝ).prod J) (minSmoothness ℝ 2) (ℝ × N) :=
      IsManifold.of_le (n := ∞) (by simp)
    change mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) _ (r, w) _ = mfderiv J 𝓘(ℝ) _ w v
    exact (mfderiv_comp_apply w (TauCeti.mdifferentiableAt_mvfderiv_apply (hg (r, w)) (by simp)
      hWp_diff) (hι_at w).mdifferentiableAt v).symm
  rw [hWp_at] at hterm1 hterm2
  rw [hsub_prod, hterm1, hterm2]; exact hsub_N.symm

/-- One-dimensional gradient Ricci soliton potential separation on `ℝ × N`. -/
private theorem exists_soliton_potential_splitting_real_prod [T2Space N] [ConnectedSpace N]
    {F_pot : ℝ × N → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton (𝓘(ℝ, ℝ).prod J) F_pot lam) :
    ∃ (f_N : N → ℝ) (α C : ℝ),
      IsGradientRicciSoliton J f_N lam ∧
      ∀ (r : ℝ) (w : N), F_pot (r, w) = (lam / 2) * r ^ 2 + α * r + f_N w + C := by
  have hF_sm := hsol.contMDiff
  let E_r := prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y)
  have hRic_R : ∀ (t : ℝ) (s₁ s₂ : TangentSpace 𝓘(ℝ, ℝ) t),
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor t s₁ s₂ = 0 :=
    fun t _ _ ↦ by
      rw [(leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor_eq_zero_of_finrank_le_one t
        (by simp)]; rfl
  have hRic_Er : ∀ (p : ℝ × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod J) p),
      (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N)).ricciTensor p (E_r p) u = 0 :=
    fun p u ↦ by
      rw [ricciTensor_leviCivitaConnection_prod, tangentSpaceProdEquiv_prodVectorField, hRic_R,
        zero_add, Pi.zero_apply, map_zero, LinearMap.zero_apply]
  have hH_rr : ∀ (r : ℝ) (w : N),
      deriv (deriv (fun t : ℝ ↦ F_pot (t, w))) r = lam := fun r w ↦ by
    have h1 := hsol.bakryEmeryRicci_eq (r, w) (E_r (r, w)) (E_r (r, w))
    have hEr_norm : inner ℝ (E_r (r, w)) (E_r (r, w)) = 1 := by
      rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply,
        inner_zero_left, add_zero, inner_constRealField_one_self]
    rwa [bakryEmeryRicci_apply, hRic_Er, zero_add, hEr_norm, mul_one,
      hessian_prod_real_apply_constRealField_one hF_sm (r, w),
      mvfderiv_prod_constRealField_one (mdifferentiableAt_deriv_fst hF_sm (r, w))] at h1
  have hH_mix : ∀ (r : ℝ) (w : N) (v : TangentSpace J w),
      mvfderiv J (fun y : N ↦ deriv (fun t : ℝ ↦ F_pot (t, y)) r) w v = 0 := fun r w v ↦ by
    let u_v : TangentSpace (𝓘(ℝ, ℝ).prod J) (r, w) :=
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).symm (0, v)
    have h1 := hsol.bakryEmeryRicci_eq (r, w) (E_r (r, w)) u_v
    have horth : inner ℝ (E_r (r, w)) u_v = 0 := by
      dsimp only [u_v]
      rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField,
        ContinuousLinearEquiv.apply_symm_apply]; simp
    have hsym := hessian_symm (I := 𝓘(ℝ, ℝ).prod J) (r, w) (hF_sm.of_le (by simp) (r, w))
      (E_r (r, w)) u_v
    rw [bakryEmeryRicci_apply, hRic_Er, zero_add, horth, mul_zero, hsym,
      hessian_prod_real_apply_constRealField_one hF_sm (r, w)] at h1
    let ι : N → ℝ × N := fun y ↦ (r, y)
    have hι : HasMFDerivAt J (𝓘(ℝ, ℝ).prod J) ι w
        ((0 : TangentSpace J w →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) r).prod
          (ContinuousLinearMap.id ℝ _)) :=
      (hasMFDerivAt_const r w).prodMk (hasMFDerivAt_id w)
    have hvec : mfderiv J (𝓘(ℝ, ℝ).prod J) ι w v = u_v := by
      dsimp only [u_v]; rw [hι.mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
    change mfderiv J 𝓘(ℝ)
      ((fun q : ℝ × N ↦ deriv (fun t : ℝ ↦ F_pot (t, q.2)) q.1) ∘ ι) w v = 0
    rwa [mfderiv_comp_apply w (mdifferentiableAt_deriv_fst hF_sm (r, w)) hι.mdifferentiableAt v,
      hvec]
  obtain ⟨w₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
  have hderiv_const : ∀ (r : ℝ) (w : N),
      deriv (fun t : ℝ ↦ F_pot (t, w)) r = deriv (fun t : ℝ ↦ F_pot (t, w₀)) r :=
    fun r w ↦ by
      let _ : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
      have hslice : ContMDiff J (𝓘(ℝ, ℝ).prod J) ∞ (fun y : N ↦ (r, y)) :=
        contMDiff_const.prodMk contMDiff_id
      have hg_diff :
          MDifferentiable J 𝓘(ℝ) (fun y : N ↦ deriv (fun t : ℝ ↦ F_pot (t, y)) r) :=
        fun y ↦ (mdifferentiableAt_deriv_fst hF_sm (r, y)).comp y
          (hslice.mdifferentiable (by simp) y)
      exact hg_diff.apply_eq_of_mfderiv_eq_zero
        (fun y ↦ ContinuousLinearMap.ext (hH_mix r y)) w w₀
  let f₁ : ℝ → ℝ := fun r ↦ F_pot (r, w₀) - F_pot (0, w₀)
  have hf₁_sm : ContDiff ℝ ∞ f₁ :=
    contMDiff_iff_contDiff.mp ((hF_sm.comp (contMDiff_id.prodMk contMDiff_const)).sub
      contMDiff_const)
  have hf₁_d2 : ∀ r : ℝ, deriv (deriv f₁) r = lam := fun r ↦ by
    rw [show deriv f₁ = fun s ↦ deriv (fun t : ℝ ↦ F_pot (t, w₀)) s from
      funext fun _ ↦ deriv_sub_const (F_pot (0, w₀)), hH_rr r w₀]
  obtain ⟨α, β, hquad⟩ := quadratic_of_second_deriv_eq_const hf₁_sm hf₁_d2
  have hβ : β = 0 := by
    have h0 := hquad 0; have hf10 : f₁ 0 = 0 := sub_self _
    linarith [zero_pow two_ne_zero (M₀ := ℝ)]
  let f_N : N → ℝ := fun w ↦ F_pot (0, w)
  have hfN_sm : ContMDiff J 𝓘(ℝ) ∞ f_N := hF_sm.comp (contMDiff_const.prodMk contMDiff_id)
  have hsep : ∀ (r : ℝ) (w : N),
      F_pot (r, w) = (lam / 2) * r ^ 2 + α * r + f_N w := fun r w ↦ by
    have h1 : Differentiable ℝ (fun s : ℝ ↦ F_pot (s, w)) :=
      (contMDiff_iff_contDiff.mp (hF_sm.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
        (by simp)
    have h2 : Differentiable ℝ f₁ := hf₁_sm.differentiable (by simp)
    have hdiff_zero : ∀ s : ℝ, deriv (fun t : ℝ ↦ F_pot (t, w) - f₁ t) s = 0 := fun s ↦
      ((h1 s).hasDerivAt.sub (h2 s).hasDerivAt).deriv.trans
        (by rw [show deriv f₁ s = deriv (fun t : ℝ ↦ F_pot (t, w₀)) s from
          deriv_sub_const (F_pot (0, w₀)), hderiv_const s w, sub_self])
    have hc := is_const_of_deriv_eq_zero (h1.sub h2) hdiff_zero r 0
    have hf10 : f₁ 0 = 0 := sub_self _
    have hr := hquad r; rw [hβ, add_zero] at hr
    change F_pot (r, w) - f₁ r = F_pot (0, w) - f₁ 0 at hc
    dsimp only [f_N]; linarith
  refine ⟨f_N, α, 0, ⟨hfN_sm, fun w u v ↦ ?_⟩, fun r w ↦ by rw [hsep r w, add_zero]⟩
  have hdiag : ∀ z : TangentSpace J w,
      bakryEmeryRicci J f_N w z z = lam * inner ℝ z z := fun z ↦ by
    let u_z : TangentSpace (𝓘(ℝ, ℝ).prod J) ((0 : ℝ), w) :=
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) ((0 : ℝ), w)).symm (0, z)
    have h1 := hsol.bakryEmeryRicci_eq ((0 : ℝ), w) u_z u_z
    have hric :
        (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N)).ricciTensor
          ((0 : ℝ), w) u_z u_z =
        (leviCivitaConnection J N).ricciTensor w z z := by
      dsimp only [u_z]
      rw [ricciTensor_leviCivitaConnection_prod, ContinuousLinearEquiv.apply_symm_apply]; simp
    have hinn : inner ℝ u_z u_z = inner ℝ z z := by
      dsimp only [u_z]
      rw [inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply]; simp
    rw [bakryEmeryRicci_apply, hric] at h1; dsimp only [u_z] at h1
    rwa [hessian_prod_real_snd_snd_diag hF_sm 0 w z, ← bakryEmeryRicci_apply, hinn] at h1
  have hpol := hdiag (u + v); have hu := hdiag u; have hv := hdiag v
  let _ : IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hbe_sym := bakryEmeryRicci_comm (I := J) (hfN_sm.of_le (by simp) w) v u
  simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right] at hpol
  rw [real_inner_comm u v, hbe_sym] at hpol; linarith

end RealProdSolitonHelpers

/-- Pulling back a gradient Ricci soliton along a local Riemannian isometry yields a gradient
Ricci soliton with the same soliton constant `lam`. -/
theorem IsGradientRicciSoliton.comp_isLocalRiemannianIsometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold J ∞ M']
    [RiemannianBundle (fun x' : M' ↦ TangentSpace J x')]
    [IsContMDiffRiemannianBundle J ∞ E' (fun x' : M' ↦ TangentSpace J x')]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f_map : M' → M} (hf_map : IsLocalRiemannianIsometry J I f_map)
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam) :
    IsGradientRicciSoliton J (f ∘ f_map) lam := by
  refine ⟨hsol.contMDiff.comp hf_map.contMDiff, fun x' u v ↦ ?_⟩
  rw [bakryEmeryRicci_apply, ← hf_map.ricciTensor_mfderiv x' u v,
    hf_map.hessian_comp (hsol.contMDiff.of_le (by simp) (f_map x')) u v,
    ← bakryEmeryRicci_apply, hsol.bakryEmeryRicci_eq, hf_map.inner_mfderiv]

/-- **Gradient Ricci soliton potential splitting across a Euclidean product isometry**:
if `(M, g, f, λ)` is a gradient Ricci soliton and `Φ : ℝ^m × N → M` is a smooth Riemannian
isometry onto `M` with `N` connected and Hausdorff, then there exist a smooth potential
`f_N : N → ℝ`, `a : EuclideanSpace ℝ (Fin m)`, and `C : ℝ` such that `(N, g_N, f_N, λ)` is
a gradient Ricci soliton and `f (Φ (z, y)) = (λ / 2) ‖z‖² + ⟪a, z⟫ + f_N y + C`. -/
theorem exists_soliton_potential_splitting_of_euclidean_prod_isometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [ConnectedSpace N]
    [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {m : ℕ} (Φ : RiemannianIsometry ((𝓡 m).prod J) I (EuclideanSpace ℝ (Fin m) × N) M)
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam) :
    ∃ (f_N : N → ℝ) (a : EuclideanSpace ℝ (Fin m)) (C : ℝ),
      IsGradientRicciSoliton J f_N lam ∧
      ∀ (z : EuclideanSpace ℝ (Fin m)) (y : N),
        f (Φ (z, y)) = (lam / 2) * ‖z‖ ^ 2 + ⟪a, z⟫_ℝ + f_N y + C := by
  suffices hind : ∀ (k : ℕ) {F_pot : EuclideanSpace ℝ (Fin k) × N → ℝ},
      IsGradientRicciSoliton ((𝓡 k).prod J) F_pot lam →
      ∃ (f_N : N → ℝ) (a : EuclideanSpace ℝ (Fin k)) (C : ℝ),
        IsGradientRicciSoliton J f_N lam ∧
        ∀ (z : EuclideanSpace ℝ (Fin k)) (y : N),
          F_pot (z, y) = (lam / 2) * ‖z‖ ^ 2 + ⟪a, z⟫_ℝ + f_N y + C from
    hind m (hsol.comp_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry)
  intro k
  induction k with
  | zero =>
    intro F_pot hF
    let Ψ := (eucZeroProdRiemannianIsometry (J := J) (N := N)).symm
    refine ⟨F_pot ∘ Ψ, 0, 0, hF.comp_isLocalRiemannianIsometry Ψ.isLocalRiemannianIsometry,
      fun z y ↦ ?_⟩
    obtain rfl : z = 0 := Subsingleton.elim z 0
    simp [Ψ, eucZeroProdRiemannianIsometry_symm_apply]
  | succ k ih =>
    intro F_pot hF
    let Ψ := eucSuccProdRiemannianIsometry k (J := J) (N := N)
    have hF' : IsGradientRicciSoliton
        (𝓘(ℝ, ℝ).prod ((𝓡 k).prod J)) (F_pot ∘ Ψ.symm) lam :=
      hF.comp_isLocalRiemannianIsometry Ψ.symm.isLocalRiemannianIsometry
    obtain ⟨f_mid, α, C₁, hsol_mid, hsep₁⟩ :=
      exists_soliton_potential_splitting_real_prod hF'
    obtain ⟨f_N, a_tail, C₂, hsol_N, hsep₂⟩ := ih hsol_mid
    let a : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (Fin.cons α a_tail.ofLp)
    refine ⟨f_N, a, C₁ + C₂, hsol_N, fun z y ↦ ?_⟩
    let z_tail : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Fin.tail z)
    have hΨ : Ψ.symm (z 0, (z_tail, y)) = (z, y) := by
      rw [← eucSuccProdRiemannianIsometry_apply k (J := J) z y]; exact Ψ.symm_apply_apply (z, y)
    have h1 := hsep₁ (z 0) (z_tail, y)
    rw [Function.comp_apply, hΨ] at h1
    have hnorm : ‖z‖ ^ 2 = (z 0) ^ 2 + ‖z_tail‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      simp [z_tail, Fin.tail]
    have hinner : ⟪a, z⟫_ℝ = α * z 0 + ⟪a_tail, z_tail⟫_ℝ := by
      simp only [a, z_tail, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, Fin.tail, mul_comm (z 0) α]
    rw [h1, hsep₂ z_tail y, hnorm, hinner]; ring

/-- **Inductive gradient Ricci soliton splitting along a flat parallel subbundle**:
every complete, connected, simply connected, boundaryless smooth `(n + m)`-dimensional gradient
Ricci soliton `(M, g, f, λ)` carrying a rank-`m` flat parallel subbundle `D ⊆ TM` with
`Ric ≥ 0` and `Ric(v, v) = 0 ↔ v ∈ D` splits globally and isometrically as
`Φ : ℝ^m × N ≃ M`, where `(N, g_N)` is a complete, connected, simply connected, boundaryless
smooth `n`-dimensional gradient Ricci soliton `(N, g_N, f_N, λ)` with strictly positive Ricci
curvature `Ric_N > 0`, and `f (Φ (z, y)) = (λ / 2) ‖z‖² + ⟪a, z⟫ + f_N y + C`. -/
theorem exists_soliton_splitting_of_isParallelSubbundle_flat
    {n m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [SimplyConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = n + m)
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} (hD : IsParallelSubbundle I D m)
    (hflat : ∀ (x : M) (u w v : TangentSpace I x),
      v ∈ D x → (leviCivitaConnection I M).curvatureTensor x u w v = 0)
    (hRic_nonneg : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hRic_ker : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = 0 ↔ v ∈ D x)
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam) :
    ∃ (N : Type u) (_ : MetricSpace N) (_ : CompleteSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : ConnectedSpace N) (_ : SimplyConnectedSpace N)
      (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsRiemannianManifold (𝓡 n) N)
      (Φ : RiemannianIsometry ((𝓡 m).prod (𝓡 n)) I (EuclideanSpace ℝ (Fin m) × N) M)
      (f_N : N → ℝ) (a : EuclideanSpace ℝ (Fin m)) (C : ℝ),
      (∀ (z : EuclideanSpace ℝ (Fin m)) (y : N)
          (v : TangentSpace ((𝓡 m).prod (𝓡 n)) (z, y)),
        mfderiv ((𝓡 m).prod (𝓡 n)) I Φ (z, y) v ∈ D (Φ (z, y)) ↔
          (tangentSpaceProdEquiv (I := 𝓡 m) (J := 𝓡 n) (z, y) v).2 = 0) ∧
      (∀ (z : EuclideanSpace ℝ (Fin m)) (y : N)
          (v : TangentSpace ((𝓡 m).prod (𝓡 n)) (z, y)),
        mfderiv ((𝓡 m).prod (𝓡 n)) I Φ (z, y) v ∈ (D (Φ (z, y)))ᗮ ↔
          (tangentSpaceProdEquiv (I := 𝓡 m) (J := 𝓡 n) (z, y) v).1 = 0) ∧
      (∀ (y : N) {w : TangentSpace (𝓡 n) y}, w ≠ 0 →
        0 < (leviCivitaConnection (𝓡 n) N).ricciTensor y w w) ∧
      IsGradientRicciSoliton (𝓡 n) f_N lam ∧
      ∀ (z : EuclideanSpace ℝ (Fin m)) (y : N),
        f (Φ (z, y)) = (lam / 2) * ‖z‖ ^ 2 + ⟪a, z⟫_ℝ + f_N y + C := by
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, hmem, horth⟩ :=
    exists_euclidean_prod_isometry_of_isParallelSubbundle_flat (I := I) (M := M) hdim hD hflat
  have hRic_pos : ∀ (y : N) {w : TangentSpace (𝓡 n) y}, w ≠ 0 →
      0 < (leviCivitaConnection (𝓡 n) N).ricciTensor y w w := fun y w hw ↦
    ricciTensor_snd_pos_of_euclidean_prod_isometry_of_ker Φ hmem hRic_nonneg hRic_ker y hw
  obtain ⟨f_N, a, C, hsol_N, hsep⟩ :=
    exists_soliton_potential_splitting_of_euclidean_prod_isometry Φ hsol
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Φ, f_N, a, C, hmem, horth,
    hRic_pos, hsol_N, hsep⟩

end SolitonPotentialSplitting

end TauCeti.Manifold

end
