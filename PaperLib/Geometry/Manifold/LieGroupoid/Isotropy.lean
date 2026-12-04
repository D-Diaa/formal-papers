/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Diffeomorph
public import PaperLib.Geometry.LieGroupoidCourant.LieGroupoids
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.ConstantRank
public import PaperLib.Geometry.Manifold.SubmersionDescent
public import TauCeti.Geometry.Manifold.ConstantRank

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Smooth Lie Group Structure on Vertex Isotropy Groups of Lie Groupoids

This module proves that for every Lie groupoid `G ⇉ M` over boundaryless finite-dimensional `C^∞`
real manifolds and every base point `x : M`, the vertex isotropy group
`LG.isotropyGroup x = {g : G // LG.src g = x ∧ LG.tgt g = x}` carries a canonical `C^∞` embedded
submanifold structure modeled on `Fin (isotropyDim LG x) → ℝ` and is a `C^∞` Lie group under
standard Lean axioms.

## Main definitions

* `PaperLib.LieGroupoid.isotropyDim`: dimension
  `(finrank ℝ EG - finrank ℝ EM) - rank(d(tgt|_{S_x})_{1_x})` of the vertex isotropy group.
* `PaperLib.LieGroupoid.isotropyModel`: canonical Euclidean model
  `𝓘(ℝ, Fin (isotropyDim LG x) → ℝ)`.
* `PaperLib.LieGroupoid.isotropyTopologicalSpace`,
  `PaperLib.LieGroupoid.isotropyChartedSpace`,
  `PaperLib.LieGroupoid.isotropy_isManifold`,
  `PaperLib.LieGroupoid.isotropy_lieGroup`: canonical `C^∞` manifold and Lie group structures on
  `LG.isotropyGroup x`.

## Main results

* `PaperLib.LieGroupoid.exists_local_bisection`: existence of a local smooth bisection `(σ, τ)`
  through any arrow `k : G`.
* `PaperLib.LieGroupoid.constRank_tgt_on_srcFiber`: the source fiber `LG.src ⁻¹' {x}` carries an
  induced embedded submanifold structure on which `LG.tgt` has globally constant rank.
* `PaperLib.LieGroupoid.isotropy_isSmoothEmbedding`: `Subtype.val : LG.isotropyGroup x → G` is a
  `C^∞` smooth embedding.
* `PaperLib.LieGroupoid.isotropyDim_eq_of_isSmoothEmbedding`: uniqueness of the model dimension
  among `C^∞` smooth-embedding manifold structures on `LG.isotropyGroup x`.
* `PaperLib.LieGroupoid.isotropyDim_eq_zero_of_subsingleton`,
  `PaperLib.LieGroupoid.isotropyDim_discrete`, `PaperLib.LieGroupoid.isotropyDim_pair`,
  `PaperLib.LieGroupoid.isotropyDim_ofLieGroup`, `PaperLib.LieGroupoid.isotropyDim_ofLieAddGroup`:
  isotropy dimensions of canonical Lie groupoids.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge Univ. Press, 2005, Theorem 1.4.14.
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge Univ. Press, 2003, Section 5.1.

## Tags

Lie groupoid, isotropy group, local bisection, constant rank, Lie group
-/

public section

noncomputable section

open Function Manifold Module Set Topology
open scoped ContDiff Manifold

namespace PaperLib.LieGroupoid

universe u v w z

section IsotropyTheory

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {G : Type z} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]

private theorem isInteriorPoint_of_boundaryless
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [TopologicalSpace X] [ChartedSpace H X]
    (x : X) : I.IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff, (isOpen_extChartAt_target x).interior_eq]
  exact mem_extChartAt_target x

/-! ### Common complements and local smooth bisections -/

private theorem exists_common_complement_step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K₁ K₂ : Submodule ℝ V)
    (hK₁ : K₁ ≠ ⊤) (hK₂ : K₂ ≠ ⊤) : ∃ v : V, v ∉ K₁ ∧ v ∉ K₂ := by
  have ha : ∃ a : V, a ∉ K₁ := by
    by_contra h
    push Not at h
    exact hK₁ (eq_top_iff.mpr fun x _ ↦ h x)
  have hb : ∃ b : V, b ∉ K₂ := by
    by_contra h
    push Not at h
    exact hK₂ (eq_top_iff.mpr fun x _ ↦ h x)
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  by_cases ha2 : a ∉ K₂
  · exact ⟨a, ha, ha2⟩
  · by_cases hb1 : b ∉ K₁
    · exact ⟨b, hb1, hb⟩
    · rw [not_not] at ha2 hb1
      refine ⟨a + b, fun h ↦ ha ?_, fun h ↦ hb ?_⟩
      · have := K₁.sub_mem h hb1
        simpa only [add_sub_cancel_right] using this
      · have := K₂.sub_mem h ha2
        simpa only [add_sub_cancel_left] using this

private theorem exists_subspace_disjoint_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (K₁ K₂ : Submodule ℝ V) {d : ℕ}
    (hd₁ : Module.finrank ℝ K₁ + d = Module.finrank ℝ V)
    (hd₂ : Module.finrank ℝ K₂ + d = Module.finrank ℝ V) :
    ∀ j ≤ d, ∃ W : Submodule ℝ V, Module.finrank ℝ W = j ∧ Disjoint K₁ W ∧ Disjoint K₂ W := by
  intro j hj
  induction j with
  | zero =>
    exact ⟨⊥, finrank_bot ℝ V, disjoint_bot_right, disjoint_bot_right⟩
  | succ j ih =>
    obtain ⟨W, hW_dim, hW₁, hW₂⟩ := ih (Nat.le_of_succ_le hj)
    have hKW₁_dim : Module.finrank ℝ ↥(K₁ ⊔ W) = Module.finrank ℝ K₁ + j := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq K₁ W
      rw [hW₁.eq_bot, finrank_bot, add_zero, hW_dim] at h
      exact h
    have hKW₂_dim : Module.finrank ℝ ↥(K₂ ⊔ W) = Module.finrank ℝ K₂ + j := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq K₂ W
      rw [hW₂.eq_bot, finrank_bot, add_zero, hW_dim] at h
      exact h
    have hne₁ : K₁ ⊔ W ≠ ⊤ := fun htop ↦ by
      have h := congrArg (fun S : Submodule ℝ V ↦ Module.finrank ℝ S) htop
      rw [hKW₁_dim, finrank_top] at h
      omega
    have hne₂ : K₂ ⊔ W ≠ ⊤ := fun htop ↦ by
      have h := congrArg (fun S : Submodule ℝ V ↦ Module.finrank ℝ S) htop
      rw [hKW₂_dim, finrank_top] at h
      omega
    obtain ⟨v, hv₁, hv₂⟩ := exists_common_complement_step (K₁ ⊔ W) (K₂ ⊔ W) hne₁ hne₂
    have hvW : v ∉ W := fun h ↦ hv₁ (Submodule.mem_sup_right h)
    let W' : Submodule ℝ V := W ⊔ Submodule.span ℝ {v}
    have hdisj_v : Disjoint W (Submodule.span ℝ {v}) := by
      rw [Submodule.disjoint_def]
      intro x hxW hxspan
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxspan
      by_cases hc : c = 0
      · simp [hc]
      · exact False.elim (hvW (by
          have := W.smul_mem c⁻¹ hxW
          simpa [hc] using this))
    have hspan_dim : Module.finrank ℝ ↥(Submodule.span ℝ ({v} : Set V)) = 1 :=
      finrank_span_singleton (fun h ↦ hvW (h ▸ W.zero_mem))
    have hW'_dim : Module.finrank ℝ W' = j + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {v})
      rw [hdisj_v.eq_bot, finrank_bot, add_zero, hW_dim, hspan_dim] at h
      exact h
    have hdisj₁ : Disjoint K₁ W' := by
      rw [Submodule.disjoint_def]
      intro x hxK hxW'
      obtain ⟨w, hwW, y, hySpan, hxy⟩ := Submodule.mem_sup.mp hxW'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hySpan
      by_cases hc : c = 0
      · rw [hc, zero_smul, add_zero] at hxy
        subst hxy
        exact Submodule.disjoint_def.mp hW₁ w hxK hwW
      · exfalso
        apply hv₁
        have hmem : c • v ∈ K₁ ⊔ W := by
          have : c • v = x - w := eq_sub_of_add_eq' hxy
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hxK) (Submodule.mem_sup_right hwW)
        simpa [hc] using (K₁ ⊔ W).smul_mem c⁻¹ hmem
    have hdisj₂ : Disjoint K₂ W' := by
      rw [Submodule.disjoint_def]
      intro x hxK hxW'
      obtain ⟨w, hwW, y, hySpan, hxy⟩ := Submodule.mem_sup.mp hxW'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hySpan
      by_cases hc : c = 0
      · rw [hc, zero_smul, add_zero] at hxy
        subst hxy
        exact Submodule.disjoint_def.mp hW₂ w hxK hwW
      · exfalso
        apply hv₂
        have hmem : c • v ∈ K₂ ⊔ W := by
          have : c • v = x - w := eq_sub_of_add_eq' hxy
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hxK) (Submodule.mem_sup_right hwW)
        simpa [hc] using (K₂ ⊔ W).smul_mem c⁻¹ hmem
    exact ⟨W', hW'_dim, hdisj₁, hdisj₂⟩

/-- **Existence of Local Smooth Bisections**: through every arrow `k : G` of a Lie groupoid
`G ⇉ M` over boundaryless finite-dimensional `C^∞` real manifolds, there exist open neighborhoods
`U ∋ LG.src k` and `V ∋ LG.tgt k` and maps `σ : M → G`, `τ : M → M` smooth on `U` and `V` such
that `σ (LG.src k) = k`, `τ (LG.tgt k) = LG.src k`, `LG.src (σ z) = z` on `U`, and
`LG.tgt ∘ σ` and `τ` restrict to mutually inverse diffeomorphisms between `U` and `V`. -/
theorem exists_local_bisection
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (k : G) :
    ∃ (U V : Set M) (σ : M → G) (τ : M → M),
      IsOpen U ∧ IsOpen V ∧ LG.src k ∈ U ∧ LG.tgt k ∈ V ∧
      σ (LG.src k) = k ∧ τ (LG.tgt k) = LG.src k ∧
      ContMDiffOn IM IG ∞ σ U ∧ ContMDiffOn IM IM ∞ τ V ∧
      (∀ z ∈ U, LG.src (σ z) = z) ∧
      (∀ z ∈ U, LG.tgt (σ z) ∈ V ∧ τ (LG.tgt (σ z)) = z) ∧
      (∀ w ∈ V, τ w ∈ U ∧ LG.tgt (σ (τ w)) = w) := by
  let y₀ : M := LG.src k
  let y₁ : M := LG.tgt k
  let dα : TangentSpace IG k →L[ℝ] TangentSpace IM y₀ := mfderiv IG IM LG.src k
  let dβ : TangentSpace IG k →L[ℝ] TangentSpace IM y₁ := mfderiv IG IM LG.tgt k
  have hsurjα : Surjective dα := (LG.isSubmersion_src.isSubmersionAt k).surjective_mfderiv (by simp)
  have hsurjβ : Surjective dβ := (LG.isSubmersion_tgt.isSubmersionAt k).surjective_mfderiv (by simp)
  let K₁ : Submodule ℝ (TangentSpace IG k) := LinearMap.ker dα.toLinearMap
  let K₂ : Submodule ℝ (TangentSpace IG k) := LinearMap.ker dβ.toLinearMap
  have hd₁ : Module.finrank ℝ K₁ + Module.finrank ℝ EM = Module.finrank ℝ EG := by
    have hrk := LinearMap.finrank_range_add_finrank_ker dα.toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurjα, finrank_top] at hrk
    change Module.finrank ℝ (TangentSpace IM y₀) + Module.finrank ℝ K₁ =
      Module.finrank ℝ (TangentSpace IG k) at hrk
    have h1 : Module.finrank ℝ (TangentSpace IM y₀) = Module.finrank ℝ EM := rfl
    have h2 : Module.finrank ℝ (TangentSpace IG k) = Module.finrank ℝ EG := rfl
    omega
  have hd₂ : Module.finrank ℝ K₂ + Module.finrank ℝ EM = Module.finrank ℝ EG := by
    have hrk := LinearMap.finrank_range_add_finrank_ker dβ.toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurjβ, finrank_top] at hrk
    change Module.finrank ℝ (TangentSpace IM y₁) + Module.finrank ℝ K₂ =
      Module.finrank ℝ (TangentSpace IG k) at hrk
    have h1 : Module.finrank ℝ (TangentSpace IM y₁) = Module.finrank ℝ EM := rfl
    have h2 : Module.finrank ℝ (TangentSpace IG k) = Module.finrank ℝ EG := rfl
    omega
  obtain ⟨W, hW_dim, hdisj₁, hdisj₂⟩ :=
    exists_subspace_disjoint_pair K₁ K₂ hd₁ hd₂ (Module.finrank ℝ EM) le_rfl
  let dαW : W →ₗ[ℝ] TangentSpace IM y₀ := dα.toLinearMap.comp W.subtype
  have hdαW_inj : Injective dαW := LinearMap.ker_eq_bot.mp <| by
    rw [eq_bot_iff]
    rintro ⟨w, hwW⟩ hw
    apply Subtype.ext
    change w = 0
    have hwK₁ : w ∈ K₁ := LinearMap.mem_ker.mpr hw
    exact Submodule.disjoint_def.mp hdisj₁ w hwK₁ hwW
  have hdαW_bij : Bijective dαW :=
    ⟨hdαW_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [hW_dim])).mp hdαW_inj⟩
  let eW : W ≃ₗ[ℝ] TangentSpace IM y₀ := LinearEquiv.ofBijective dαW hdαW_bij
  let L : TangentSpace IM y₀ →L[ℝ] TangentSpace IG k :=
    (W.subtype.comp eW.symm.toLinearMap).toContinuousLinearMap
  have hαL : ∀ u : TangentSpace IM y₀, dα (L u) = u := fun u ↦ by
    change dαW (eW.symm u) = u
    exact eW.apply_symm_apply u
  have hβL_inj : Injective (dβ.comp L) := by
    intro u₁ u₂ h
    have hsub : dβ (L (u₁ - u₂)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact h
    have hK₂ : L (u₁ - u₂) ∈ K₂ := LinearMap.mem_ker.mpr hsub
    have hW : L (u₁ - u₂) ∈ W := (eW.symm (u₁ - u₂)).2
    have hzero : L (u₁ - u₂) = 0 := Submodule.disjoint_def.mp hdisj₂ _ hK₂ hW
    have hu : u₁ - u₂ = 0 := by simpa [hαL] using congrArg dα hzero
    exact sub_eq_zero.mp hu
  let L' : EM →L[ℝ] EG := L
  let φ := extChartAt IM y₀
  let ψ := extChartAt IG k
  let aff : EM → EG := fun w ↦ ψ k + L' (w - φ y₀)
  let σ₀ : M → G := fun z ↦ ψ.symm (aff (φ z))
  let U₀ : Set M := φ.source ∩ (aff ∘ φ) ⁻¹' ψ.target
  have hU₀_open : IsOpen U₀ := by
    have hφ_cont : ContinuousOn φ φ.source := by
      have h := (contMDiffOn_extChartAt (I := IM) (n := ∞) (x := y₀)).continuousOn
      rwa [← extChartAt_source IM y₀] at h
    have haff_cont : Continuous aff :=
      continuous_const.add (L'.continuous.comp (continuous_id.sub continuous_const))
    exact (haff_cont.comp_continuousOn hφ_cont).isOpen_inter_preimage
      (isOpen_extChartAt_source y₀) (isOpen_extChartAt_target k)
  have hy₀U₀ : y₀ ∈ U₀ := by
    refine ⟨mem_extChartAt_source y₀, ?_⟩
    simp only [mem_preimage, Function.comp_apply, aff, sub_self, map_zero, add_zero]
    exact mem_extChartAt_target k
  have hσ₀_y₀ : σ₀ y₀ = k := by
    dsimp only [σ₀, aff]
    rw [sub_self, map_zero, add_zero, ψ.left_inv (mem_extChartAt_source k)]
  have hσ₀_cd : ContMDiffOn IM IG ∞ σ₀ U₀ := by
    have hφ_cd : ContMDiffOn IM 𝓘(ℝ, EM) ∞ φ φ.source := by
      have h := contMDiffOn_extChartAt (I := IM) (n := ∞) (x := y₀)
      rwa [← extChartAt_source IM y₀] at h
    have haff_cd : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EG) ∞ aff :=
      contMDiff_const.add (L'.contDiff.contMDiff.comp (contMDiff_id.sub contMDiff_const))
    have hψ_cd : ContMDiffOn 𝓘(ℝ, EG) IG ∞ ψ.symm ψ.target :=
      contMDiffOn_extChartAt_symm (I := IG) k
    exact hψ_cd.comp (haff_cd.comp_contMDiffOn (hφ_cd.mono inter_subset_left))
      fun _ hz ↦ hz.2
  have hσ₀_deriv : mfderiv IM IG σ₀ y₀ = L := by
    have hcomp_eq : ψ ∘ σ₀ =ᶠ[𝓝 y₀] aff ∘ φ := by
      filter_upwards [hU₀_open.mem_nhds hy₀U₀] with z hz
      exact ψ.right_inv hz.2
    have hψ_at : MDifferentiableAt IG 𝓘(ℝ, EG) ψ (σ₀ y₀) := by
      rw [hσ₀_y₀]
      exact (contMDiffAt_extChartAt (I := IG) (n := ∞) (x := k)).mdifferentiableAt (by simp)
    have hσ₀_at : MDifferentiableAt IM IG σ₀ y₀ :=
      (hσ₀_cd.contMDiffAt (hU₀_open.mem_nhds hy₀U₀)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp y₀ hψ_at hσ₀_at
    have hψ_id : mfderiv IG 𝓘(ℝ, EG) ψ (σ₀ y₀) = ContinuousLinearMap.id ℝ EG := by
      rw [hσ₀_y₀]
      exact mfderiv_extChartAt_self
    have haff_at : HasFDerivAt aff L' (φ y₀) := by
      have hsub : HasFDerivAt (fun w : EM ↦ w - φ y₀) (ContinuousLinearMap.id ℝ EM) (φ y₀) :=
        (hasFDerivAt_id (φ y₀)).sub_const (φ y₀)
      have hc := (L'.hasFDerivAt.comp (φ y₀) hsub).const_add (ψ k)
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc
    have hφ_at : MDifferentiableAt IM 𝓘(ℝ, EM) φ y₀ :=
      (contMDiffAt_extChartAt (I := IM) (n := ∞) (x := y₀)).mdifferentiableAt (by simp)
    have h2 : mfderiv IM 𝓘(ℝ, EG) (aff ∘ φ) y₀ = L := by
      have hc := (haff_at.hasMFDerivAt.comp y₀ hφ_at.hasMFDerivAt).mfderiv
      rw [mfderiv_extChartAt_self] at hc
      ext u
      exact DFunLike.congr_fun hc u
    ext u
    have hu1 : mfderiv IM 𝓘(ℝ, EG) (ψ ∘ σ₀) y₀ u = mfderiv IM IG σ₀ y₀ u := by
      have h1u := DFunLike.congr_fun h1 u
      change tangentSpaceCast 𝓘(ℝ, EG) (ψ (σ₀ y₀)) ((ψ ∘ σ₀) y₀)
          (mfderiv IM 𝓘(ℝ, EG) (ψ ∘ σ₀) y₀ u) =
        mfderiv IG 𝓘(ℝ, EG) ψ (σ₀ y₀) (mfderiv IM IG σ₀ y₀ u) at h1u
      rw [hψ_id] at h1u
      exact h1u
    have hu2 := DFunLike.congr_fun
      (Filter.EventuallyEq.mfderiv_eq (I := IM) (I' := 𝓘(ℝ, EG)) hcomp_eq) u
    have hu3 := DFunLike.congr_fun h2 u
    exact hu1.symm.trans (hu2.trans hu3)
  have hsrc_cd : ContMDiffOn IM IM ∞ (LG.src ∘ σ₀) U₀ :=
    LG.contMDiff_src.comp_contMDiffOn hσ₀_cd
  have hsrc_inj : Injective (mfderiv IM IM (LG.src ∘ σ₀) y₀) := by
    have hmd_σ₀ : MDifferentiableAt IM IG σ₀ y₀ :=
      (hσ₀_cd.contMDiffAt (hU₀_open.mem_nhds hy₀U₀)).mdifferentiableAt (by simp)
    have hmd_src : MDifferentiableAt IG IM LG.src (σ₀ y₀) :=
      (LG.contMDiff_src (σ₀ y₀)).mdifferentiableAt (by simp)
    rw [mfderiv_comp y₀ hmd_src hmd_σ₀, hσ₀_y₀, hσ₀_deriv]
    intro u₁ u₂ hu
    change dα (L u₁) = dα (L u₂) at hu
    rwa [hαL, hαL] at hu
  have hsrc_loc : IsLocalDiffeomorphAt IM IM ∞ (LG.src ∘ σ₀) y₀ :=
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hsrc_cd hU₀_open hy₀U₀
      (isInteriorPoint_of_boundaryless IM y₀) (by simp) hsrc_inj rfl
  let η := hsrc_loc.localInverse
  have hy₀_src_η : y₀ ∈ η.source := by
    simpa [y₀, hσ₀_y₀] using hsrc_loc.localInverse_mem_source
  have hη_y₀ : η y₀ = y₀ := by
    have h := hsrc_loc.localInverse_left_inv hsrc_loc.localInverse_mem_target
    simpa only [Function.comp_apply, hσ₀_y₀, y₀] using h
  let U_src : Set M := η.source ∩ η ⁻¹' U₀
  have hU_src_open : IsOpen U_src :=
    η.contMDiffOn.continuousOn.isOpen_inter_preimage η.open_source hU₀_open
  have hy₀_U_src : y₀ ∈ U_src := ⟨hy₀_src_η, by rwa [mem_preimage, hη_y₀]⟩
  let σ : M → G := σ₀ ∘ η
  have hσ_y₀ : σ y₀ = k := by dsimp only [σ, Function.comp_apply]; rw [hη_y₀, hσ₀_y₀]
  have hσ_cd : ContMDiffOn IM IG ∞ σ U_src :=
    hσ₀_cd.comp (η.contMDiffOn.mono inter_subset_left) fun _ hz ↦ hz.2
  have hσ_sec : ∀ z ∈ U_src, LG.src (σ z) = z := fun z hz ↦
    hsrc_loc.localInverse_right_inv hz.1
  have htgt_cd : ContMDiffOn IM IM ∞ (LG.tgt ∘ σ) U_src :=
    LG.contMDiff_tgt.comp_contMDiffOn hσ_cd
  have htgt_inj : Injective (mfderiv IM IM (LG.tgt ∘ σ) y₀) := by
    have hmd_η : MDifferentiableAt IM IM η y₀ :=
      (η.contMDiffOn.contMDiffAt (η.open_source.mem_nhds hy₀_src_η)).mdifferentiableAt (by simp)
    have hmd_σ₀ : MDifferentiableAt IM IG σ₀ (η y₀) := by
      rw [hη_y₀]
      exact (hσ₀_cd.contMDiffAt (hU₀_open.mem_nhds hy₀U₀)).mdifferentiableAt (by simp)
    have hmd_tgt : MDifferentiableAt IG IM LG.tgt (σ₀ (η y₀)) :=
      (LG.contMDiff_tgt _).mdifferentiableAt (by simp)
    have hη_inv : (mfderiv IM IM η y₀).IsInvertible :=
      (η.isLocalDiffeomorphAt IM IM ∞ hy₀_src_η).isInvertible_mfderiv (by simp)
    change Injective (mfderiv IM IM ((LG.tgt ∘ σ₀) ∘ η) y₀)
    rw [mfderiv_comp y₀ (hmd_tgt.comp (η y₀) hmd_σ₀) hmd_η,
      mfderiv_comp (η y₀) hmd_tgt hmd_σ₀, hη_y₀, hσ₀_y₀, hσ₀_deriv]
    exact hβL_inj.comp hη_inv.bijective.injective
  have htgt_loc : IsLocalDiffeomorphAt IM IM ∞ (LG.tgt ∘ σ) y₀ :=
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv htgt_cd hU_src_open hy₀_U_src
      (isInteriorPoint_of_boundaryless IM y₀) (by simp) htgt_inj rfl
  let τ := htgt_loc.localInverse
  let U₁ : Set M := U_src ∩ τ.target
  have hU₁_open : IsOpen U₁ := hU_src_open.inter τ.open_target
  have hy₀_U₁ : y₀ ∈ U₁ := ⟨hy₀_U_src, htgt_loc.localInverse_mem_target⟩
  let V : Set M := τ.source ∩ τ ⁻¹' U₁
  have hV_open : IsOpen V :=
    τ.contMDiffOn.continuousOn.isOpen_inter_preimage τ.open_source hU₁_open
  have hy₁_V : y₁ ∈ V := by
    refine ⟨by simpa only [Function.comp_apply, hσ_y₀] using htgt_loc.localInverse_mem_source, ?_⟩
    have hτ_y₁ : τ y₁ = y₀ := by
      simpa only [Function.comp_apply, hσ_y₀, y₁] using
        htgt_loc.localInverse_left_inv htgt_loc.localInverse_mem_target
    rwa [mem_preimage, hτ_y₁]
  let U : Set M := U₁ ∩ (LG.tgt ∘ σ) ⁻¹' V
  have hU_open : IsOpen U :=
    (htgt_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage hU₁_open hV_open
  have hy₀_U : y₀ ∈ U :=
    ⟨hy₀_U₁, by simpa only [mem_preimage, Function.comp_apply, hσ_y₀] using hy₁_V⟩
  refine ⟨U, V, σ, τ, hU_open, hV_open, hy₀_U, hy₁_V, hσ_y₀, ?_,
    hσ_cd.mono (inter_subset_left.trans inter_subset_left),
    τ.contMDiffOn.mono inter_subset_left,
    fun z hz ↦ hσ_sec z hz.1.1,
    fun z hz ↦ ⟨hz.2, htgt_loc.localInverse_left_inv hz.1.2⟩,
    fun w hw ↦ ⟨⟨hw.2, ?_⟩, htgt_loc.localInverse_right_inv hw.1⟩⟩
  · simpa only [Function.comp_apply, hσ_y₀, y₁] using
      htgt_loc.localInverse_left_inv htgt_loc.localInverse_mem_target
  · have hr : (LG.tgt ∘ σ) (τ w) = w := htgt_loc.localInverse_right_inv hw.1
    change (LG.tgt ∘ σ) (τ w) ∈ V
    rw [hr]
    exact hw

/-! ### Source fiber embedded submanifold and constant rank -/

private theorem finrank_base_le_arrow
    [FiniteDimensional ℝ EG]
    (LG : LieGroupoid IM IG M G) (x : M) :
    Module.finrank ℝ EM ≤ Module.finrank ℝ EG := by
  have hsurj : Surjective (mfderiv IG IM LG.src (LG.unit x)) :=
    (LG.isSubmersion_src.isSubmersionAt (LG.unit x)).surjective_mfderiv (by simp)
  have hrk := LinearMap.finrank_range_add_finrank_ker (mfderiv IG IM LG.src (LG.unit x)).toLinearMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
  have h1 : Module.finrank ℝ (TangentSpace IM (LG.src (LG.unit x))) = Module.finrank ℝ EM := rfl
  have h2 : Module.finrank ℝ (TangentSpace IG (LG.unit x)) = Module.finrank ℝ EG := rfl
  omega

/-- Every source fiber `LG.src ⁻¹' {x}` of a Lie groupoid over boundaryless finite-dimensional
`C^∞` real manifolds is a `C^∞` embedded submanifold of dimension `finrank ℝ EG - finrank ℝ EM`. -/
theorem isEmbeddedSubmanifold_srcFiber
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    Manifold.IsEmbeddedSubmanifold IG ∞ (Module.finrank ℝ EG - Module.finrank ℝ EM)
      (LG.src ⁻¹' {x}) := by
  refine Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp) LG.contMDiff_src
    (isInteriorPoint_of_boundaryless IM x) ?_ (finrank_base_le_arrow LG x)
  rw [TauCeti.isRegularValue_iff]
  intro g _
  rw [TauCeti.isRegularPoint_iff]
  exact (LG.isSubmersion_src.isSubmersionAt g).surjective_mfderiv (by simp)

@[instance_reducible] private def srcFiberChartedSpace
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    ChartedSpace (Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) (LG.src ⁻¹' {x}) :=
  (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose

private theorem srcFiber_isManifold
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    let _ := srcFiberChartedSpace LG x
    IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) ∞ (LG.src ⁻¹' {x}) :=
  (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.1

private theorem srcFiber_isSmoothEmbedding
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    let _ := srcFiberChartedSpace LG x
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IG ∞
      (Subtype.val : (LG.src ⁻¹' {x}) → G) :=
  (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.2

private theorem constRank_tgt_on_srcFiber_aux
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    let _ := srcFiberChartedSpace LG x
    ∀ h₀ h₁ : (LG.src ⁻¹' {x}),
      TauCeti.mfderivRank 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IM
        (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) h₀ =
      TauCeti.mfderivRank 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IM
        (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) h₁ := by
  intro C h₀ h₁
  classical
  let _ := C
  have _ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) ∞
      (LG.src ⁻¹' {x}) := srcFiber_isManifold LG x
  have hι : Manifold.IsSmoothEmbedding
      𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IG ∞
      (Subtype.val : (LG.src ⁻¹' {x}) → G) := srcFiber_isSmoothEmbedding LG x
  let dS : ℕ := Module.finrank ℝ EG - Module.finrank ℝ EM
  let IS := 𝓘(ℝ, Fin dS → ℝ)
  have hcomp_src : LG.src (h₁.1) = LG.tgt (LG.inv h₀.1) := by
    rw [LG.tgt_inv]
    exact h₁.2.trans h₀.2.symm
  let k : G := LG.mul h₁.1 (LG.inv h₀.1)
  have hk_src : LG.src k = LG.tgt h₀.1 := by
    dsimp only [k]; rw [LG.src_mul hcomp_src, LG.src_inv]
  have hk_tgt : LG.tgt k = LG.tgt h₁.1 := by
    dsimp only [k]; rw [LG.tgt_mul hcomp_src]
  obtain ⟨U, V, σ, τ, hU_open, hV_open, hkU, hkV, hσ_k, hτ_k, hσ_cd, hτ_cd, hσ_sec, hUV, hVU⟩ :=
    exists_local_bisection LG k
  rw [hk_src] at hkU hσ_k hτ_k
  rw [hk_tgt] at hkV hτ_k
  let W₀ : TopologicalSpace.Opens (LG.src ⁻¹' {x}) :=
    ⟨Subtype.val ⁻¹' (LG.tgt ⁻¹' U),
      hU_open.preimage (LG.contMDiff_tgt.continuous.comp continuous_subtype_val)⟩
  let W₁ : TopologicalSpace.Opens (LG.src ⁻¹' {x}) :=
    ⟨Subtype.val ⁻¹' (LG.tgt ⁻¹' V),
      hV_open.preimage (LG.contMDiff_tgt.continuous.comp continuous_subtype_val)⟩
  have hh₀W₀ : h₀ ∈ W₀ := hkU
  have hh₁W₁ : h₁ ∈ W₁ := hkV
  let Lσ : (LG.src ⁻¹' {x}) → (LG.src ⁻¹' {x}) := fun h ↦
    if hh : h ∈ W₀ then
      ⟨LG.mul (σ (LG.tgt h.1)) h.1, by
        rw [mem_preimage, mem_singleton_iff, LG.src_mul (hσ_sec (LG.tgt h.1) hh)]
        exact h.2⟩
    else h₀
  let Rτ : (LG.src ⁻¹' {x}) → (LG.src ⁻¹' {x}) := fun h' ↦
    if hh' : h' ∈ W₁ then
      ⟨LG.mul (LG.inv (σ (τ (LG.tgt h'.1)))) h'.1, by
        have hcomp : LG.src (LG.inv (σ (τ (LG.tgt h'.1)))) = LG.tgt h'.1 := by
          rw [LG.src_inv]
          exact (hVU _ hh').2
        rw [mem_preimage, mem_singleton_iff, LG.src_mul hcomp]
        exact h'.2⟩
    else h₁
  have hLσ_apply {h : LG.src ⁻¹' {x}} (hh : h ∈ W₀) :
      Lσ h = ⟨LG.mul (σ (LG.tgt h.1)) h.1, by
        rw [mem_preimage, mem_singleton_iff, LG.src_mul (hσ_sec (LG.tgt h.1) hh)]
        exact h.2⟩ := dite_eq_left hh
  have hRτ_apply {h' : LG.src ⁻¹' {x}} (hh' : h' ∈ W₁) :
      Rτ h' = ⟨LG.mul (LG.inv (σ (τ (LG.tgt h'.1)))) h'.1, by
        have hcomp : LG.src (LG.inv (σ (τ (LG.tgt h'.1)))) = LG.tgt h'.1 := by
          rw [LG.src_inv]; exact (hVU _ hh').2
        rw [mem_preimage, mem_singleton_iff, LG.src_mul hcomp]
        exact h'.2⟩ := dite_eq_left hh'
  have hLσ_h₀ : Lσ h₀ = h₁ := by
    rw [hLσ_apply hh₀W₀]
    apply Subtype.ext
    change LG.mul (σ (LG.tgt h₀.1)) h₀.1 = h₁.1
    rw [hσ_k]
    dsimp only [k]
    rw [LG.mul_assoc hcomp_src (LG.src_inv h₀.1), LG.mul_inv_left h₀.1]
    have hunit : LG.unit (LG.src h₀.1) = LG.unit (LG.src h₁.1) :=
      congrArg LG.unit (h₀.2.trans h₁.2.symm)
    rw [hunit]
    exact LG.mul_unit_right h₁.1
  have hRτ_Lσ : ∀ h ∈ W₀, Rτ (Lσ h) = h := fun h hh ↦ by
    have hL_W₁ : Lσ h ∈ W₁ := by
      rw [hLσ_apply hh]
      change LG.tgt (LG.mul (σ (LG.tgt h.1)) h.1) ∈ V
      rw [LG.tgt_mul (hσ_sec _ hh)]
      exact (hUV _ hh).1
    apply Subtype.ext
    rw [hRτ_apply hL_W₁]
    dsimp only
    rw [hLσ_apply hh]
    dsimp only
    rw [LG.tgt_mul (hσ_sec _ hh), (hUV _ hh).2]
    have hc1 : LG.src (LG.inv (σ (LG.tgt h.1))) = LG.tgt (σ (LG.tgt h.1)) := by
      rw [LG.src_inv]
    rw [← LG.mul_assoc hc1 (hσ_sec _ hh), LG.mul_inv_left, hσ_sec _ hh]
    exact LG.mul_unit_left h.1
  have hLσ_Rτ : ∀ h' ∈ W₁, Lσ (Rτ h') = h' := fun h' hh' ↦ by
    have hR_W₀ : Rτ h' ∈ W₀ := by
      rw [hRτ_apply hh']
      change LG.tgt (LG.mul (LG.inv (σ (τ (LG.tgt h'.1)))) h'.1) ∈ U
      have hcomp : LG.src (LG.inv (σ (τ (LG.tgt h'.1)))) = LG.tgt h'.1 := by
        rw [LG.src_inv]; exact (hVU _ hh').2
      rw [LG.tgt_mul hcomp, LG.tgt_inv, hσ_sec _ (hVU _ hh').1]
      exact (hVU _ hh').1
    apply Subtype.ext
    rw [hLσ_apply hR_W₀]
    dsimp only
    rw [hRτ_apply hh']
    dsimp only
    have hcomp : LG.src (LG.inv (σ (τ (LG.tgt h'.1)))) = LG.tgt h'.1 := by
      rw [LG.src_inv]; exact (hVU _ hh').2
    rw [LG.tgt_mul hcomp, LG.tgt_inv, hσ_sec _ (hVU _ hh').1]
    have hc1 : LG.src (σ (τ (LG.tgt h'.1))) = LG.tgt (LG.inv (σ (τ (LG.tgt h'.1)))) := by
      rw [LG.tgt_inv]
    rw [← LG.mul_assoc hc1 hcomp, LG.mul_inv_right, (hVU _ hh').2]
    exact LG.mul_unit_left h'.1
  have hLσ_cd : ContMDiffAt IS IS ∞ Lσ h₀ := by
    let ι₀ := TauCeti.isLocalDiffeomorph_subtype_val (I := IS) (n := ∞) (U := W₀) ⟨h₀, hh₀W₀⟩
    have hW₀_sub : ContMDiff IS IS ∞ (fun w : W₀ ↦ Lσ w.1) := by
      rw [hι.contMDiff_iff_comp]
      have hsub_eq : Subtype.val ∘ (fun w : W₀ ↦ Lσ w.1) =
          fun w : W₀ ↦ LG.mul (σ (LG.tgt w.1.1)) w.1.1 := by
        ext w; change (Lσ w.1).1 = _; rw [hLσ_apply w.2]
      rw [hsub_eq]
      have hw1 : ContMDiff IS IG ∞ (fun w : W₀ ↦ σ (LG.tgt w.1.1)) :=
        hσ_cd.comp_contMDiff (LG.contMDiff_tgt.comp (hι.contMDiff.comp contMDiff_subtype_val))
          fun w ↦ w.2
      have hw2 : ContMDiff IS IG ∞ (fun w : W₀ ↦ w.1.1) :=
        hι.contMDiff.comp contMDiff_subtype_val
      exact LG.contMDiffOn_mul.comp_contMDiff (hw1.prodMk hw2) fun w ↦ hσ_sec _ w.2
    have hcont : ContMDiffAt IS IS ∞ ((fun w : W₀ ↦ Lσ w.1) ∘ ι₀.localInverse) h₀ :=
      (hW₀_sub _).comp h₀ (by simpa using ι₀.contMDiffAt_localInverse)
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [ι₀.localInverse.open_source.mem_nhds
      (by simpa using ι₀.localInverse_mem_source)] with h hh
    exact congrArg Lσ (ι₀.localInverse_right_inv hh).symm
  have hRτ_cd : ContMDiffAt IS IS ∞ Rτ h₁ := by
    let ι₁ := TauCeti.isLocalDiffeomorph_subtype_val (I := IS) (n := ∞) (U := W₁) ⟨h₁, hh₁W₁⟩
    have hW₁_sub : ContMDiff IS IS ∞ (fun w : W₁ ↦ Rτ w.1) := by
      rw [hι.contMDiff_iff_comp]
      have hsub_eq : Subtype.val ∘ (fun w : W₁ ↦ Rτ w.1) =
          fun w : W₁ ↦ LG.mul (LG.inv (σ (τ (LG.tgt w.1.1)))) w.1.1 := by
        ext w; change (Rτ w.1).1 = _; rw [hRτ_apply w.2]
      rw [hsub_eq]
      have hτw : ContMDiff IS IM ∞ (fun w : W₁ ↦ τ (LG.tgt w.1.1)) :=
        hτ_cd.comp_contMDiff (LG.contMDiff_tgt.comp (hι.contMDiff.comp contMDiff_subtype_val))
          fun w ↦ w.2
      have hσω : ContMDiff IS IG ∞ (fun w : W₁ ↦ σ (τ (LG.tgt w.1.1))) :=
        hσ_cd.comp_contMDiff hτw fun w ↦ (hVU _ w.2).1
      have hw1 : ContMDiff IS IG ∞ (fun w : W₁ ↦ LG.inv (σ (τ (LG.tgt w.1.1)))) :=
        LG.contMDiff_inv.comp hσω
      have hw2 : ContMDiff IS IG ∞ (fun w : W₁ ↦ w.1.1) :=
        hι.contMDiff.comp contMDiff_subtype_val
      exact LG.contMDiffOn_mul.comp_contMDiff (hw1.prodMk hw2) fun w ↦ by
        dsimp only [Set.mem_ofPred_eq]
        rw [LG.src_inv]
        exact (hVU _ w.2).2
    have hcont : ContMDiffAt IS IS ∞ ((fun w : W₁ ↦ Rτ w.1) ∘ ι₁.localInverse) h₁ :=
      (hW₁_sub _).comp h₁ (by simpa using ι₁.contMDiffAt_localInverse)
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [ι₁.localInverse.open_source.mem_nhds
      (by simpa using ι₁.localInverse_mem_source)] with h hh
    exact congrArg Rτ (ι₁.localInverse_right_inv hh).symm
  let A := mfderiv IS IS Lσ h₀
  let B := mfderiv IS IS Rτ h₁
  have hRL_nhds : Rτ ∘ Lσ =ᶠ[𝓝 h₀] id := by
    filter_upwards [W₀.isOpen.mem_nhds hh₀W₀] with h hh
    exact hRτ_Lσ h hh
  have hLR_nhds : Lσ ∘ Rτ =ᶠ[𝓝 h₁] id := by
    filter_upwards [W₁.isOpen.mem_nhds hh₁W₁] with h' hh'
    exact hLσ_Rτ h' hh'
  let B' : TangentSpace IS (Lσ h₀) →L[ℝ] TangentSpace IS h₀ :=
    (mfderiv IS IS Rτ (Lσ h₀)).comp (ContinuousLinearMap.id ℝ (TangentSpace IS (Lσ h₀)))
  have hRL_nhds : Rτ ∘ Lσ =ᶠ[𝓝 h₀] id := by
    filter_upwards [W₀.isOpen.mem_nhds hh₀W₀] with h hh
    exact hRτ_Lσ h hh
  have hLR_nhds : Lσ ∘ Rτ =ᶠ[𝓝 (Lσ h₀)] id := by
    rw [hLσ_h₀]
    filter_upwards [W₁.isOpen.mem_nhds hh₁W₁] with h' hh'
    exact hLσ_Rτ h' hh'
  have hBA : B'.comp A = ContinuousLinearMap.id ℝ (TangentSpace IS h₀) := by
    have hcomp := mfderiv_comp h₀ (hLσ_h₀ ▸ hRτ_cd.mdifferentiableAt (by simp))
      (hLσ_cd.mdifferentiableAt (by simp))
    rw [hRL_nhds.mfderiv_eq, mfderiv_id] at hcomp
    exact hcomp.symm
  have hAB : A.comp B' = ContinuousLinearMap.id ℝ (TangentSpace IS (Lσ h₀)) := by
    have hRτ_L : Rτ (Lσ h₀) = h₀ := hRτ_Lσ h₀ hh₀W₀
    have hcomp := mfderiv_comp (Lσ h₀) (hRτ_L ▸ hLσ_cd.mdifferentiableAt (by simp))
      (hLσ_h₀ ▸ hRτ_cd.mdifferentiableAt (by simp))
    rw [hLR_nhds.mfderiv_eq, mfderiv_id] at hcomp
    ext v
    have h1 := DFunLike.congr_fun hcomp.symm v
    have key : ∀ {a : (LG.src ⁻¹' {x})} (ha : a = h₀) (w : Fin dS → ℝ),
        (mfderiv IS IS Lσ a) w =
          (tangentSpaceCast IS (Lσ h₀) (Lσ a) :
            TangentSpace IS (Lσ h₀) →L[ℝ] TangentSpace IS (Lσ a)) v →
          A w = v := by
      intro a ha w hw; subst ha; simpa using hw
    exact key hRτ_L (B' v) h1
  have hA_surj : Surjective A := fun v ↦ ⟨B' v, DFunLike.congr_fun hAB v⟩
  have hA_range : A.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hA_surj
  let C := mfderiv IM IM (LG.tgt ∘ σ) (LG.tgt h₀.1)
  let D := mfderiv IM IM τ ((LG.tgt ∘ σ) (LG.tgt h₀.1))
  have hDC_nhds : τ ∘ (LG.tgt ∘ σ) =ᶠ[𝓝 (LG.tgt h₀.1)] id := by
    filter_upwards [hU_open.mem_nhds hh₀W₀] with z hz
    exact (hUV z hz).2
  have hσtgt_h₀ : (LG.tgt ∘ σ) (LG.tgt h₀.1) = LG.tgt h₁.1 := by
    change LG.tgt (σ (LG.tgt h₀.1)) = LG.tgt h₁.1
    rw [hσ_k]
    exact hk_tgt
  have hCD_nhds : (LG.tgt ∘ σ) ∘ τ =ᶠ[𝓝 ((LG.tgt ∘ σ) (LG.tgt h₀.1))] id := by
    rw [hσtgt_h₀]
    filter_upwards [hV_open.mem_nhds hh₁W₁] with w hw
    exact (hVU w hw).2
  have hDC : D.comp C = ContinuousLinearMap.id ℝ (TangentSpace IM (LG.tgt h₀.1)) := by
    have hc1 := (hσ_cd.contMDiffAt (hU_open.mem_nhds hh₀W₀)).mdifferentiableAt (by simp)
    have hc2 := (LG.contMDiff_tgt (σ (LG.tgt h₀.1))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (LG.tgt h₀.1)
      (hσtgt_h₀ ▸ (hτ_cd.contMDiffAt (hV_open.mem_nhds hh₁W₁)).mdifferentiableAt (by simp))
      (hc2.comp _ hc1)
    rw [hDC_nhds.mfderiv_eq, mfderiv_id] at hcomp
    exact hcomp.symm
  have hCD :
      C.comp D = ContinuousLinearMap.id ℝ (TangentSpace IM ((LG.tgt ∘ σ) (LG.tgt h₀.1))) := by
    have hτ_pt : τ ((LG.tgt ∘ σ) (LG.tgt h₀.1)) = LG.tgt h₀.1 := by
      rw [hσtgt_h₀]; exact hτ_k
    have hcomp := mfderiv_comp ((LG.tgt ∘ σ) (LG.tgt h₀.1))
      (hτ_pt ▸ ((LG.contMDiff_tgt _).mdifferentiableAt (by simp)).comp _
        ((hσ_cd.contMDiffAt (hU_open.mem_nhds hh₀W₀)).mdifferentiableAt (by simp)))
      (hσtgt_h₀ ▸ (hτ_cd.contMDiffAt (hV_open.mem_nhds hh₁W₁)).mdifferentiableAt (by simp))
    rw [hCD_nhds.mfderiv_eq, mfderiv_id] at hcomp
    ext v
    have h1 := DFunLike.congr_fun hcomp.symm v
    have key : ∀ {a : M} (ha : a = LG.tgt h₀.1) (w : EM),
        (mfderiv IM IM (LG.tgt ∘ σ) a) w =
          (tangentSpaceCast IM ((LG.tgt ∘ σ) (LG.tgt h₀.1)) ((LG.tgt ∘ σ) a) :
            TangentSpace IM ((LG.tgt ∘ σ) (LG.tgt h₀.1)) →L[ℝ]
              TangentSpace IM ((LG.tgt ∘ σ) a)) v →
          C w = v := by
      intro a ha w hw; subst ha; simpa using hw
    exact key hτ_pt (D v) h1
  let e_tgt : TangentSpace IM (LG.tgt h₀.1) ≃ₗ[ℝ]
      TangentSpace IM ((LG.tgt ∘ σ) (LG.tgt h₀.1)) :=
    LinearEquiv.ofLinearMap C.toLinearMap D.toLinearMap
      (by ext v; exact DFunLike.congr_fun hCD v)
      (by ext v; exact DFunLike.congr_fun hDC v)
  have hconj : (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) ∘ Lσ =ᶠ[𝓝 h₀]
      (LG.tgt ∘ σ) ∘ (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) := by
    filter_upwards [W₀.isOpen.mem_nhds hh₀W₀] with h hh
    change LG.tgt (Lσ h).1 = LG.tgt (σ (LG.tgt h.1))
    rw [hLσ_apply hh, LG.tgt_mul (hσ_sec _ hh)]
  have hconj_pt : LG.tgt (Lσ h₀).1 = (LG.tgt ∘ σ) (LG.tgt h₀.1) := by
    change LG.tgt (Lσ h₀).1 = LG.tgt (σ (LG.tgt h₀.1))
    rw [hLσ_apply hh₀W₀, LG.tgt_mul (hσ_sec _ hh₀W₀)]
  have hmd_f₀ : MDifferentiableAt IS IM (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) h₀ :=
    ((LG.contMDiff_tgt.comp hι.contMDiff) h₀).mdifferentiableAt (by simp)
  have hmd_fL : MDifferentiableAt IS IM (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) (Lσ h₀) :=
    ((LG.contMDiff_tgt.comp hι.contMDiff) (Lσ h₀)).mdifferentiableAt (by simp)
  have hmd_tgtσ : MDifferentiableAt IM IM (LG.tgt ∘ σ) (LG.tgt h₀.1) :=
    ((LG.contMDiff_tgt _).mdifferentiableAt (by simp)).comp _
      ((hσ_cd.contMDiffAt (hU_open.mem_nhds hh₀W₀)).mdifferentiableAt (by simp))
  have hlhs := mfderiv_comp h₀ hmd_fL (hLσ_cd.mdifferentiableAt (by simp))
  have hrhs := mfderiv_comp h₀ hmd_tgtσ hmd_f₀
  rw [hconj.mfderiv_eq] at hlhs
  let cast_tgt : TangentSpace IM ((LG.tgt ∘ σ) (LG.tgt h₀.1)) ≃ₗ[ℝ]
      TangentSpace IM (LG.tgt (Lσ h₀).1) :=
    (tangentSpaceCast IM ((LG.tgt ∘ σ) (LG.tgt h₀.1)) (LG.tgt (Lσ h₀).1)).toLinearEquiv
  have hderiv_eq : (mfderiv IS IM (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) (Lσ h₀)).comp A =
      (cast_tgt.toLinearMap.toContinuousLinearMap ∘SL
        C).comp (mfderiv IS IM (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) h₀) := by
    ext v
    have h1 := DFunLike.congr_fun hlhs v
    have h2 := DFunLike.congr_fun hrhs v
    exact h1.symm.trans (congrArg (tangentSpaceCast IM _ _) h2)
  have hrange_eq :
      (mfderiv IS IM (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) (Lσ h₀)).toLinearMap.range =
      ((mfderiv IS IM (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) h₀).toLinearMap.range).map
        (e_tgt.trans cast_tgt).toLinearMap := by
    have h1 := congrArg (fun f : TangentSpace IS h₀ →L[ℝ] TangentSpace IM (LG.tgt (Lσ h₀).1) ↦
      f.toLinearMap.range) hderiv_eq
    change ((mfderiv IS IM (LG.tgt ∘ Subtype.val) (Lσ h₀)).toLinearMap ∘ₗ A.toLinearMap).range =
      ((cast_tgt.toLinearMap ∘ₗ C.toLinearMap) ∘ₗ
        (mfderiv IS IM (LG.tgt ∘ Subtype.val) h₀).toLinearMap).range at h1
    rw [LinearMap.range_comp_of_range_eq_top _ hA_range, LinearMap.range_comp] at h1
    exact h1
  have hfin_eq : TauCeti.mfderivRank IS IM (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) (Lσ h₀) =
      TauCeti.mfderivRank IS IM (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) h₀ := by
    rw [TauCeti.mfderivRank_def, TauCeti.mfderivRank_def, hrange_eq]
    exact LinearEquiv.finrank_map_eq (e_tgt.trans cast_tgt) _
  rw [hLσ_h₀] at hfin_eq
  exact hfin_eq.symm

/-- **Constant Rank on Source Fibers**: for any Lie groupoid `G ⇉ M` over boundaryless
finite-dimensional `C^∞` real manifolds and any `x : M`, the source fiber `LG.src ⁻¹' {x}` carries
an induced `C^∞` embedded submanifold structure modeled on `ℝ^{dim EG - dim EM}` on which the
restricted target map `LG.tgt ∘ Subtype.val` has globally constant rank. -/
theorem constRank_tgt_on_srcFiber
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    ∃ (C : ChartedSpace (Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) (LG.src ⁻¹' {x})),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) ∞ (LG.src ⁻¹' {x}) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IG ∞
        (Subtype.val : (LG.src ⁻¹' {x}) → G) ∧
      ∀ h₀ h₁ : (LG.src ⁻¹' {x}),
        TauCeti.mfderivRank 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IM
          (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) h₀ =
        TauCeti.mfderivRank 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IM
          (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) h₁ :=
  ⟨srcFiberChartedSpace LG x, srcFiber_isManifold LG x, srcFiber_isSmoothEmbedding LG x,
    constRank_tgt_on_srcFiber_aux LG x⟩

/-! ### Smooth manifold and Lie group structures on vertex isotropy groups -/

/-- The intrinsic dimension `(finrank ℝ EG - finrank ℝ EM) - rank(d(tgt|_{S_x})_{1_x})` of the
vertex isotropy group `LG.isotropyGroup x`. -/
@[expose] def isotropyDim
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) : ℕ :=
  let _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  (Module.finrank ℝ EG - Module.finrank ℝ EM) -
    TauCeti.mfderivRank 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IM
      (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) ⟨LG.unit x, LG.src_unit x⟩

/-- Canonical Euclidean model space `𝓘(ℝ, Fin (isotropyDim LG x) → ℝ)` for `LG.isotropyGroup x`. -/
abbrev isotropyModel
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :=
  𝓘(ℝ, Fin (isotropyDim LG x) → ℝ)

/-- Inside the source fiber `LG.src ⁻¹' {x}`, the vertex isotropy locus
`{h | LG.tgt h.1 = x}` is a `C^∞` embedded submanifold of dimension `isotropyDim LG x`. -/
theorem isEmbeddedSubmanifold_isotropySubFiber
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    let _ := (isEmbeddedSubmanifold_srcFiber LG x
      ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) ∞ (isotropyDim LG x)
      ((fun h : (LG.src ⁻¹' {x}) ↦ LG.tgt h.1) ⁻¹' {x}) := by
  let _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  have _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.1
  have hι := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.2
  have hcd : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IM ∞
      (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) :=
    LG.contMDiff_tgt.comp hι.contMDiff
  have hrank : ∀ h : (LG.src ⁻¹' {x}),
      TauCeti.mfderivRank 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IM
        (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) h =
      TauCeti.mfderivRank 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) IM
        (LG.tgt ∘ (Subtype.val : (LG.src ⁻¹' {x}) → G)) ⟨LG.unit x, LG.src_unit x⟩ := fun h ↦
    constRank_tgt_on_srcFiber_aux LG x h ⟨LG.unit x, LG.src_unit x⟩
  have hsub := PaperLib.Manifold.isEmbeddedSubmanifold_preimage_constantRank
    (I := 𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ)) (J := IM)
    (r := ∞) (by simp) (c := x) hcd hrank
  rw [isotropyDim]
  dsimp only
  rw [Module.finrank_fin_fun] at hsub
  exact hsub

private theorem finrank_eq_of_isSmoothEmbedding_equiv
    {E₁ E₂ X₁ X₂ Y : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace X₁] [ChartedSpace E₁ X₁]
    [TopologicalSpace X₂] [ChartedSpace E₂ X₂]
    [TopologicalSpace Y] [ChartedSpace HG Y]
    (e : X₁ ≃ X₂) (x₀ : X₁) (f₁ : X₁ → Y) (f₂ : X₂ → Y)
    (heq : f₂ ∘ e = f₁) (heq_inv : f₁ ∘ e.symm = f₂)
    (hf₁ : Manifold.IsSmoothEmbedding 𝓘(ℝ, E₁) IG ∞ f₁)
    (hf₂ : Manifold.IsSmoothEmbedding 𝓘(ℝ, E₂) IG ∞ f₂) :
    Module.finrank ℝ E₁ = Module.finrank ℝ E₂ := by
  have he₁₂ : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ e := by
    rw [hf₂.contMDiff_iff_comp, heq]
    exact hf₁.contMDiff
  have he₂₁ : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) ∞ e.symm := by
    rw [hf₁.contMDiff_iff_comp, heq_inv]
    exact hf₂.contMDiff
  let d₁₂ := mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) e x₀
  let d₂₁ := mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) e.symm (e x₀)
  have h12 : d₂₁.comp d₁₂ = ContinuousLinearMap.id ℝ E₁ := by
    have hcomp := mfderiv_comp x₀ ((he₂₁ (e x₀)).mdifferentiableAt (by simp))
      ((he₁₂ x₀).mdifferentiableAt (by simp))
    have hid : e.symm ∘ e = id := funext e.left_inv
    rw [hid, mfderiv_id] at hcomp
    exact hcomp.symm
  have h21 : d₁₂.comp d₂₁ = ContinuousLinearMap.id ℝ E₂ := by
    have hcomp := mfderiv_comp (e x₀)
      (by rw [e.symm_apply_apply]; exact (he₁₂ x₀).mdifferentiableAt (by simp))
      ((he₂₁ (e x₀)).mdifferentiableAt (by simp))
    have hid : e ∘ e.symm = id := funext e.right_inv
    rw [hid, mfderiv_id] at hcomp
    ext v
    have h := DFunLike.congr_fun hcomp.symm v
    have key : ∀ {a : X₁} (ha : a = x₀) (w : E₁),
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) e a) w = v → d₁₂ w = v := by
      intro a ha w hw; subst ha; exact hw
    exact key (e.symm_apply_apply x₀) (d₂₁ v) h
  let eqv : E₁ ≃ₗ[ℝ] E₂ := LinearEquiv.ofLinearMap d₁₂.toLinearMap d₂₁.toLinearMap
    (by ext v; exact DFunLike.congr_fun h21 v)
    (by ext v; exact DFunLike.congr_fun h12 v)
  exact eqv.finrank_eq

/-- Uniqueness of the isotropy dimension: any `C^∞` manifold structure on `LG.isotropyGroup x`
modeled on `Fin d → ℝ` for which `fun g : LG.isotropyGroup x ↦ g.1` is a `C^∞` smooth
embedding satisfies `d = isotropyDim LG x`. -/
theorem isotropyDim_eq_of_isSmoothEmbedding
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) (d : ℕ)
    [TopologicalSpace (LG.isotropyGroup x)]
    [ChartedSpace (Fin d → ℝ) (LG.isotropyGroup x)]
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) IG ∞
      (fun g : LG.isotropyGroup x ↦ g.1)) :
    d = isotropyDim LG x := by
  let _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  have _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.1
  have hS := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.2
  let _ := (isEmbeddedSubmanifold_isotropySubFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  have _ := (isEmbeddedSubmanifold_isotropySubFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.1
  have hI := (isEmbeddedSubmanifold_isotropySubFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.2
  let dS := Module.finrank ℝ EG - Module.finrank ℝ EM
  let Z := ((fun h : (LG.src ⁻¹' {x}) ↦ LG.tgt h.1) ⁻¹' {x})
  let fZ : Z → G := (Subtype.val : (LG.src ⁻¹' {x}) → G) ∘ (Subtype.val : Z → (LG.src ⁻¹' {x}))
  have hcd : ContMDiff (isotropyModel LG x) IG ∞ fZ := hS.contMDiff.comp hI.contMDiff
  have hfZ : Manifold.IsSmoothEmbedding (isotropyModel LG x) IG ∞ fZ := by
    refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun z ↦ ?_,
      hS.isEmbedding.comp hI.isEmbedding⟩
    refine (hcd.contMDiffOn.isImmersionAt_iff_injective_mfderiv
      isOpen_univ (mem_univ z) (by simp)).2 ?_
    have hmd₁ := (hI.contMDiff z).mdifferentiableAt (by simp)
    have hmd₂ := (hS.contMDiff z.1).mdifferentiableAt (by simp)
    rw [mfderiv_comp z hmd₂ hmd₁]
    have hinj₁ : Injective
        (mfderiv (isotropyModel LG x) 𝓘(ℝ, Fin dS → ℝ) (Subtype.val : Z → (LG.src ⁻¹' {x})) z) :=
      ((TauCeti.isImmersion_iff_forall_isImmersionAt.1 hI.isImmersion) z).mfderiv_injective
        (by simp)
    have hinj₂ : Injective
        (mfderiv 𝓘(ℝ, Fin dS → ℝ) IG (Subtype.val : (LG.src ⁻¹' {x}) → G) z.1) :=
      ((TauCeti.isImmersion_iff_forall_isImmersionAt.1 hS.isImmersion) z.1).mfderiv_injective
        (by simp)
    exact hinj₂.comp hinj₁
  let e : LG.isotropyGroup x ≃ Z :=
    { toFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, g.2.2⟩
      invFun := fun h ↦ ⟨h.1.1, h.1.2, h.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin := finrank_eq_of_isSmoothEmbedding_equiv (IG := IG) e (1 : LG.isotropyGroup x)
    (fun g : LG.isotropyGroup x ↦ g.1) fZ rfl rfl hι hfZ
  simpa only [Module.finrank_fin_fun] using hfin

/-- Canonical subspace topology on `LG.isotropyGroup x`. -/
scoped instance isotropyTopologicalSpace (LG : LieGroupoid IM IG M G) (x : M) :
    TopologicalSpace (LG.isotropyGroup x) :=
  TopologicalSpace.induced Subtype.val inferInstance

/-- Canonical `C^∞` `ChartedSpace` structure on the vertex isotropy group `LG.isotropyGroup x`
modeled on `Fin (isotropyDim LG x) → ℝ`. -/
scoped instance isotropyChartedSpace
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    ChartedSpace (Fin (isotropyDim LG x) → ℝ) (LG.isotropyGroup x) :=
  let _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  have _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.1
  let _ := (isEmbeddedSubmanifold_isotropySubFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  let Z := ((fun h : (LG.src ⁻¹' {x}) ↦ LG.tgt h.1) ⁻¹' {x})
  let e : LG.isotropyGroup x ≃ₜ Z :=
    { toFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, g.2.2⟩
      invFun := fun h ↦ ⟨h.1.1, h.1.2, h.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_induced_dom)
      continuous_invFun := continuous_induced_rng.mpr
        (show Continuous (fun h : Z ↦ h.1.1) from
          continuous_subtype_val.comp continuous_subtype_val) }
  e.pullbackChartedSpace

/-- Canonical `C^∞` manifold structure on the vertex isotropy group `LG.isotropyGroup x`. -/
scoped instance isotropy_isManifold
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    IsManifold (isotropyModel LG x) ∞ (LG.isotropyGroup x) := by
  let _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  have _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.1
  let _ := (isEmbeddedSubmanifold_isotropySubFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  have _ := (isEmbeddedSubmanifold_isotropySubFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.1
  let Z := ((fun h : (LG.src ⁻¹' {x}) ↦ LG.tgt h.1) ⁻¹' {x})
  let e : LG.isotropyGroup x ≃ₜ Z :=
    { toFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, g.2.2⟩
      invFun := fun h ↦ ⟨h.1.1, h.1.2, h.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_induced_dom)
      continuous_invFun := continuous_induced_rng.mpr
        (show Continuous (fun h : Z ↦ h.1.1) from
          continuous_subtype_val.comp continuous_subtype_val) }
  exact e.pullback_isManifold (isotropyModel LG x) ∞

/-- The inclusion `fun g : LG.isotropyGroup x ↦ g.1` is a `C^∞` smooth embedding. -/
theorem isotropy_isSmoothEmbedding
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    Manifold.IsSmoothEmbedding (isotropyModel LG x) IG ∞
      (fun g : LG.isotropyGroup x ↦ g.1) := by
  let dS := Module.finrank ℝ EG - Module.finrank ℝ EM
  let _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  have _ := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.1
  have hS := (isEmbeddedSubmanifold_srcFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.2
  let _ := (isEmbeddedSubmanifold_isotropySubFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  have _ := (isEmbeddedSubmanifold_isotropySubFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.1
  have hI := (isEmbeddedSubmanifold_isotropySubFiber LG x
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose_spec.2
  let Z := ((fun h : (LG.src ⁻¹' {x}) ↦ LG.tgt h.1) ⁻¹' {x})
  let e : LG.isotropyGroup x ≃ₜ Z :=
    { toFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, g.2.2⟩
      invFun := fun h ↦ ⟨h.1.1, h.1.2, h.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_induced_dom)
      continuous_invFun := continuous_induced_rng.mpr
        (show Continuous (fun h : Z ↦ h.1.1) from
          continuous_subtype_val.comp continuous_subtype_val) }
  let Φ : LG.isotropyGroup x ≃ₘ^∞⟮isotropyModel LG x, isotropyModel LG x⟯ Z :=
    e.pullbackDiffeomorph (isotropyModel LG x) ∞
  have hcomp_cd : ContMDiff (isotropyModel LG x) IG ∞
      ((Subtype.val : (LG.src ⁻¹' {x}) → G) ∘ (Subtype.val : Z → (LG.src ⁻¹' {x}))) :=
    hS.contMDiff.comp hI.contMDiff
  have hSI : Manifold.IsSmoothEmbedding (isotropyModel LG x) IG ∞
      ((Subtype.val : (LG.src ⁻¹' {x}) → G) ∘ (Subtype.val : Z → (LG.src ⁻¹' {x}))) := by
    refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun z ↦ ?_,
      hS.isEmbedding.comp hI.isEmbedding⟩
    refine (hcomp_cd.contMDiffOn.isImmersionAt_iff_injective_mfderiv
      isOpen_univ (mem_univ z) (by simp)).2 ?_
    have hmd₁ := (hI.contMDiff z).mdifferentiableAt (by simp)
    have hmd₂ := (hS.contMDiff z.1).mdifferentiableAt (by simp)
    rw [mfderiv_comp z hmd₂ hmd₁]
    have hinj₁ : Injective
        (mfderiv (isotropyModel LG x) 𝓘(ℝ, Fin dS → ℝ) (Subtype.val : Z → (LG.src ⁻¹' {x})) z) :=
      ((TauCeti.isImmersion_iff_forall_isImmersionAt.1 hI.isImmersion) z).mfderiv_injective
        (by simp)
    have hinj₂ : Injective
        (mfderiv 𝓘(ℝ, Fin dS → ℝ) IG (Subtype.val : (LG.src ⁻¹' {x}) → G) z.1) :=
      ((TauCeti.isImmersion_iff_forall_isImmersionAt.1 hS.isImmersion) z.1).mfderiv_injective
        (by simp)
    exact hinj₂.comp hinj₁
  have hcomp := TauCeti.isSmoothEmbedding_comp_diffeomorph Φ hSI
  rwa [show (((Subtype.val : (LG.src ⁻¹' {x}) → G) ∘ (Subtype.val : Z → (LG.src ⁻¹' {x}))) ∘ ⇑Φ) =
      (fun g : LG.isotropyGroup x ↦ g.1) from funext fun g ↦ by
    dsimp only [Function.comp_apply, Φ]
    rw [Homeomorph.coe_pullbackDiffeomorph]
    rfl] at hcomp

/-- Every vertex isotropy group `LG.isotropyGroup x` of a Lie groupoid over boundaryless
finite-dimensional `C^∞` real manifolds is a `C^∞` Lie group. -/
scoped instance isotropy_lieGroup
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M) :
    LieGroup (isotropyModel LG x) ∞ (LG.isotropyGroup x) := by
  have hι := isotropy_isSmoothEmbedding LG x
  have hmul : ContMDiff ((isotropyModel LG x).prod (isotropyModel LG x)) (isotropyModel LG x) ∞
      (fun p : LG.isotropyGroup x × LG.isotropyGroup x ↦ p.1 * p.2) := by
    rw [hι.contMDiff_iff_comp]
    have hpair : ContMDiff ((isotropyModel LG x).prod (isotropyModel LG x)) (IG.prod IG) ∞
        (fun p : LG.isotropyGroup x × LG.isotropyGroup x ↦ (p.1.1, p.2.1)) :=
      (hι.contMDiff.comp contMDiff_fst).prodMk (hι.contMDiff.comp contMDiff_snd)
    exact LG.contMDiffOn_mul.comp_contMDiff hpair fun p ↦ p.1.2.1.trans p.2.2.2.symm
  have _ : ContMDiffMul (isotropyModel LG x) ∞ (LG.isotropyGroup x) := ⟨hmul⟩
  refine { toContMDiffMul := ‹_›, contMDiff_inv := ?_ }
  rw [hι.contMDiff_iff_comp]
  exact LG.contMDiff_inv.comp hι.contMDiff

/-! ### Isotropy dimensions of canonical Lie groupoids -/

/-- If `LG.isotropyGroup x` is a subsingleton, then `isotropyDim LG x = 0`. -/
theorem isotropyDim_eq_zero_of_subsingleton
    [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (LG : LieGroupoid IM IG M G) (x : M)
    [Subsingleton (LG.isotropyGroup x)] :
    isotropyDim LG x = 0 := by
  let _ := isotropyTopologicalSpace LG x
  let _ := isotropyChartedSpace LG x
  let e := chartAt (Fin (isotropyDim LG x) → ℝ) (1 : LG.isotropyGroup x)
  have hmem : e (1 : LG.isotropyGroup x) ∈ e.target := mem_chart_target _ _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target _ hmem
  by_contra hne
  have hpos : 0 < isotropyDim LG x := Nat.pos_of_ne_zero hne
  let i₀ : Fin (isotropyDim LG x) := ⟨0, hpos⟩
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  let u : Fin (isotropyDim LG x) → ℝ := fun i ↦ if i = i₀ then δ else 0
  have hdist : dist (e (1 : LG.isotropyGroup x) + u) (e (1 : LG.isotropyGroup x)) < r := by
    rw [dist_self_add_left, pi_norm_lt_iff hr]
    intro i
    dsimp only [u]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos hδ]; dsimp only [δ]; linarith
    · simpa [Real.norm_eq_abs] using hr
  have hmem_u : e (1 : LG.isotropyGroup x) + u ∈ e.target := hball hdist
  have hpt : e.symm (e (1 : LG.isotropyGroup x) + u) = e.symm (e (1 : LG.isotropyGroup x)) :=
    Subsingleton.elim _ _
  have heq : e (1 : LG.isotropyGroup x) + u = e (1 : LG.isotropyGroup x) := by
    have := congrArg e hpt
    rwa [e.right_inv hmem_u, e.right_inv hmem] at this
  have hu0 : u i₀ = 0 := congrFun (add_eq_left.mp heq) i₀
  simp only [u, ↓reduceIte] at hu0
  exact hδ.ne' hu0

/-- Every vertex isotropy group of the discrete Lie groupoid `M ⇉ M` has dimension `0`. -/
@[simp] theorem isotropyDim_discrete
    [FiniteDimensional ℝ EM] [IM.Boundaryless] (x : M) :
    isotropyDim (LieGroupoid.discrete IM M) x = 0 := by
  have : Subsingleton ((LieGroupoid.discrete IM M).isotropyGroup x) :=
    ⟨fun a b ↦ Subtype.ext (by
      have ha : a.1 = x := by simpa using a.2.1
      have hb : b.1 = x := by simpa using b.2.1
      exact ha.trans hb.symm)⟩
  exact isotropyDim_eq_zero_of_subsingleton (LieGroupoid.discrete IM M) x

/-- Every vertex isotropy group of the pair Lie groupoid `M × M ⇉ M` has dimension `0`. -/
@[simp] theorem isotropyDim_pair
    [FiniteDimensional ℝ EM] [IM.Boundaryless] (x : M) :
    isotropyDim (LieGroupoid.pair IM M) x = 0 := by
  have : Subsingleton ((LieGroupoid.pair IM M).isotropyGroup x) :=
    ⟨fun a b ↦ Subtype.ext (Prod.ext (a.2.1.trans b.2.1.symm) (a.2.2.trans b.2.2.symm))⟩
  exact isotropyDim_eq_zero_of_subsingleton (LieGroupoid.pair IM M) x

/-- The delooping Lie groupoid `𝔊 ⇉ Fin 0 → ℝ` of a finite-dimensional boundaryless `C^∞` Lie
group `𝔊` has isotropy dimension `finrank ℝ EG`. -/
@[simp] theorem isotropyDim_ofLieGroup
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (𝔊 : Type z) [TopologicalSpace 𝔊] [ChartedSpace HG 𝔊] [Group 𝔊] [LieGroup IG ∞ 𝔊]
    (x : Fin 0 → ℝ) :
    isotropyDim (LieGroupoid.ofLieGroup IG 𝔊) x = Module.finrank ℝ EG := by
  obtain rfl : x = 0 := Subsingleton.elim x 0
  let _ := (isEmbeddedSubmanifold_srcFiber (LieGroupoid.ofLieGroup IG 𝔊) (0 : Fin 0 → ℝ)
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  have hconst : ((LieGroupoid.ofLieGroup IG 𝔊).tgt ∘
      (Subtype.val : ((LieGroupoid.ofLieGroup IG 𝔊).src ⁻¹' {(0 : Fin 0 → ℝ)}) → 𝔊)) =
      fun _ ↦ (0 : Fin 0 → ℝ) := rfl
  have hrk : TauCeti.mfderivRank
      𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ (Fin 0 → ℝ)) → ℝ) 𝓘(ℝ, Fin 0 → ℝ)
      ((LieGroupoid.ofLieGroup IG 𝔊).tgt ∘
        (Subtype.val : ((LieGroupoid.ofLieGroup IG 𝔊).src ⁻¹' {(0 : Fin 0 → ℝ)}) → 𝔊))
      ⟨(LieGroupoid.ofLieGroup IG 𝔊).unit 0, (LieGroupoid.ofLieGroup IG 𝔊).src_unit 0⟩ = 0 := by
    rw [TauCeti.mfderivRank_def, hconst, mfderiv_const]
    simp
  change (Module.finrank ℝ EG - Module.finrank ℝ (Fin 0 → ℝ)) -
    TauCeti.mfderivRank
      𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ (Fin 0 → ℝ)) → ℝ) 𝓘(ℝ, Fin 0 → ℝ)
      ((LieGroupoid.ofLieGroup IG 𝔊).tgt ∘
        (Subtype.val : ((LieGroupoid.ofLieGroup IG 𝔊).src ⁻¹' {(0 : Fin 0 → ℝ)}) → 𝔊))
      ⟨(LieGroupoid.ofLieGroup IG 𝔊).unit 0, (LieGroupoid.ofLieGroup IG 𝔊).src_unit 0⟩ =
    Module.finrank ℝ EG
  rw [hrk]
  simp

/-- The additive delooping Lie groupoid `G ⇉ Fin 0 → ℝ` of a finite-dimensional boundaryless
`C^∞` additive Lie group `G` has isotropy dimension `finrank ℝ EG`. -/
@[simp] theorem isotropyDim_ofLieAddGroup
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (G₀ : Type z) [TopologicalSpace G₀] [ChartedSpace HG G₀] [AddGroup G₀] [LieAddGroup IG ∞ G₀]
    (x : Fin 0 → ℝ) :
    isotropyDim (LieGroupoid.ofLieAddGroup IG G₀) x = Module.finrank ℝ EG := by
  obtain rfl : x = 0 := Subsingleton.elim x 0
  let _ := (isEmbeddedSubmanifold_srcFiber (LieGroupoid.ofLieAddGroup IG G₀) (0 : Fin 0 → ℝ)
    ).exists_inducedManifold_isSmoothEmbedding_of_boundaryless.choose
  have hconst : ((LieGroupoid.ofLieAddGroup IG G₀).tgt ∘
      (Subtype.val : ((LieGroupoid.ofLieAddGroup IG G₀).src ⁻¹' {(0 : Fin 0 → ℝ)}) → G₀)) =
      fun _ ↦ (0 : Fin 0 → ℝ) := rfl
  have hrk : TauCeti.mfderivRank
      𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ (Fin 0 → ℝ)) → ℝ) 𝓘(ℝ, Fin 0 → ℝ)
      ((LieGroupoid.ofLieAddGroup IG G₀).tgt ∘
        (Subtype.val : ((LieGroupoid.ofLieAddGroup IG G₀).src ⁻¹' {(0 : Fin 0 → ℝ)}) → G₀))
      ⟨(LieGroupoid.ofLieAddGroup IG G₀).unit 0, (LieGroupoid.ofLieAddGroup IG G₀).src_unit 0⟩ =
      0 := by
    rw [TauCeti.mfderivRank_def, hconst, mfderiv_const]
    simp
  change (Module.finrank ℝ EG - Module.finrank ℝ (Fin 0 → ℝ)) -
    TauCeti.mfderivRank
      𝓘(ℝ, Fin (Module.finrank ℝ EG - Module.finrank ℝ (Fin 0 → ℝ)) → ℝ) 𝓘(ℝ, Fin 0 → ℝ)
      ((LieGroupoid.ofLieAddGroup IG G₀).tgt ∘
        (Subtype.val : ((LieGroupoid.ofLieAddGroup IG G₀).src ⁻¹' {(0 : Fin 0 → ℝ)}) → G₀))
      ⟨(LieGroupoid.ofLieAddGroup IG G₀).unit 0, (LieGroupoid.ofLieAddGroup IG G₀).src_unit 0⟩ =
    Module.finrank ℝ EG
  rw [hrk]
  simp

end IsotropyTheory

end PaperLib.LieGroupoid

end
