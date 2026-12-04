module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HodgeHeatEstimates
public import PaperLib.Analysis.PDE.HestenesExtension
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannGradOp

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Hodge–Neumann Intertwining (Clause 5b) and Uniform `L^∞` Gradient Stability

This module proves the exact intertwining between the tangential Hodge gradient propagator
`hodgeGradPropOp` and the Neumann gradient-heat operator `neumannGradHeatOp` on `C¹(closure Ω)`
initial data (with no boundary condition required), and deduces `p`-independent uniform `L^∞`
gradient stability for the Neumann heat semigroup:

* `hodgeGradPropOp_gradient_eq_neumannGradHeatOp`: Winkler–Cao Clause 5b intertwining
  `hodgeGradPropOp H p p t (∇u₀) = neumannGradHeatOp S p p t u₀` (`1 ≤ p ≤ ∞`, `t > 0`).
* `exists_gradient_semigroup_Linf_stability`: uniform `L^∞` gradient stability
  `sup_{x ∈ closure Ω} ‖∇(e^{tΔ_N} u₀)(x)‖ ≤ C₀ · sup_{y ∈ closure Ω} ‖∇u₀(y)‖` (`0 < t ≤ 1`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open PaperLib.Analysis.NonlinearParabolicRegularity PaperLib.PDE
open scoped ENNReal ContDiff InnerProductSpace BigOperators

namespace TauCeti.PDE

section IntertwiningAndLinfStability

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Spectral action of `hodgeHeatOp H 2 2 t` on the Hodge Hilbert basis. -/
private lemma inner_hodgeHeatOp_L2 (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    {t : ℝ} (ht : 0 < t) (j : H.idx)
    (V : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ⟪H.basis j, hodgeHeatOp H 2 2 t V⟫_ℝ =
      Real.exp (-(H.eigval j) * t) * ⟪H.basis j, V⟫_ℝ := by
  let L₁ : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ] ℝ :=
    (innerSL ℝ (H.basis j)).comp (hodgeHeatOp H 2 2 t)
  let L₂ : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ] ℝ :=
    Real.exp (-(H.eigval j) * t) • innerSL ℝ (H.basis j)
  have hbasis : ∀ k : H.idx, L₁ (H.basis k) = L₂ (H.basis k) := fun k ↦ by
    have hk_ae : (hodgeHeatOp H 2 2 t (H.basis k) : _ → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ Real.exp (-(H.eigval k) * t) • H.eigfun k x := by
      have h1 := hodgeHeatOp_finiteSum_ae H 2 2 ht ({k} : Finset H.idx) (fun _ ↦ 1)
        (V₀ := H.basis k) (by simpa using H.eigfun_ae k)
      simpa using h1
    have hk_eq : hodgeHeatOp H 2 2 t (H.basis k) = Real.exp (-(H.eigval k) * t) • H.basis k := by
      rw [Lp.ext_iff]
      refine hk_ae.trans ?_
      filter_upwards [Lp.coeFn_smul (Real.exp (-(H.eigval k) * t)) (H.basis k),
        H.eigfun_ae k] with x hsm hae
      rw [hsm, Pi.smul_apply, hae]
    change ⟪H.basis j, hodgeHeatOp H 2 2 t (H.basis k)⟫_ℝ =
      Real.exp (-(H.eigval j) * t) * ⟪H.basis j, H.basis k⟫_ℝ
    rw [hk_eq, real_inner_smul_right]
    by_cases hjk : j = k
    · subst hjk; rfl
    · rw [H.basis.orthonormal.2 hjk, mul_zero, mul_zero]
  have h1 : HasSum (fun k ↦ H.basis.repr V k • L₁ (H.basis k)) (L₁ V) := by
    simpa [map_smul] using (H.basis.hasSum_repr V).mapL L₁
  have h2 : HasSum (fun k ↦ H.basis.repr V k • L₂ (H.basis k)) (L₂ V) := by
    simpa [map_smul] using (H.basis.hasSum_repr V).mapL L₂
  have hfun : (fun k ↦ H.basis.repr V k • L₁ (H.basis k)) =
      fun k ↦ H.basis.repr V k • L₂ (H.basis k) :=
    funext fun k ↦ by rw [hbasis k]
  rw [hfun] at h1
  exact h1.unique h2

/-- Spectral action of `hodgeHarmonicProjOp H 2 2` on the Hodge Hilbert basis. -/
private lemma inner_hodgeHarmonicProjOp_L2 (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (j : H.idx)
    (V : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (j ∈ H.kerSet → ⟪H.basis j, hodgeHarmonicProjOp H 2 2 V⟫_ℝ = ⟪H.basis j, V⟫_ℝ) ∧
    (j ∉ H.kerSet → ⟪H.basis j, hodgeHarmonicProjOp H 2 2 V⟫_ℝ = 0) := by
  classical
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  let c_j : ℝ := if j ∈ H.kerSet then 1 else 0
  let L₁ : Lp (EuclideanSpace ℝ (Fin n)) 2 μ →L[ℝ] ℝ :=
    (innerSL ℝ (H.basis j)).comp (hodgeHarmonicProjOp H 2 2)
  let L₂ : Lp (EuclideanSpace ℝ (Fin n)) 2 μ →L[ℝ] ℝ := c_j • innerSL ℝ (H.basis j)
  have hbasis : ∀ k : H.idx, L₁ (H.basis k) = L₂ (H.basis k) := fun k ↦ by
    have hk_ae : (hodgeHarmonicProjOp H 2 2 (H.basis k) : _ → EuclideanSpace ℝ (Fin n))
        =ᵐ[μ] fun x ↦ if k ∈ H.kerSet then H.eigfun k x else 0 := by
      rw [hodgeHarmonicProjOp_def]
      refine (continuousKernelOpLp_ae_eq hΩ.isBounded 2 2 _ _ (H.basis k)).trans ?_
      filter_upwards with x
      rw [continuousKernelEval_def]
      have hcongr : ∫ y in SΩ, (hodgeHarmonicProjKernel H x y) ((H.basis k) y) =
          ∫ y in SΩ, (hodgeHarmonicProjKernel H x y) (H.eigfun k y) :=
        integral_congr_ae <| (H.eigfun_ae k).mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]
      rw [hcongr]
      have hsum_fn : ∀ y, (hodgeHarmonicProjKernel H x y) (H.eigfun k y) =
          ∑ i ∈ H.kerSet, ⟪H.eigfun i y, H.eigfun k y⟫_ℝ • H.eigfun i x := fun y ↦ by
        rw [hodgeHarmonicProjKernel_def, sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ vecOuterOp_apply _ _ _
      simp_rw [hsum_fn]
      have hint_term : ∀ i ∈ H.kerSet,
          IntegrableOn (fun y ↦ ⟪H.eigfun i y, H.eigfun k y⟫_ℝ • H.eigfun i x) SΩ := by
        intro i _
        have hc : Continuous (fun y ↦ ⟪H.eigfun i y, H.eigfun k y⟫_ℝ • H.eigfun i x) :=
          continuous_smul.comp
            (((H.eigfun_contDiff i).continuous.inner (H.eigfun_contDiff k).continuous).prodMk
              continuous_const)
        exact (hc.continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
      rw [integral_finsetSum H.kerSet hint_term]
      have hterm : ∀ i ∈ H.kerSet,
          ∫ y in SΩ, ⟪H.eigfun i y, H.eigfun k y⟫_ℝ • H.eigfun i x =
            if i = k then H.eigfun k x else 0 := fun i _ ↦ by
        rw [integral_smul_const]
        by_cases hik : i = k
        · subst hik; dsimp only [SΩ]; rw [H.eigfun_inner_self, one_smul]; simp
        · dsimp only [SΩ]; rw [H.eigfun_inner_ne hik, zero_smul]; simp [hik]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hk_eq : hodgeHarmonicProjOp H 2 2 (H.basis k) =
        if k ∈ H.kerSet then H.basis k else 0 := by
      rw [Lp.ext_iff]
      by_cases hk : k ∈ H.kerSet
      · simp only [hk, ↓reduceIte] at hk_ae ⊢
        exact hk_ae.trans (H.eigfun_ae k).symm
      · simp only [hk, ↓reduceIte] at hk_ae ⊢
        exact hk_ae.trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 μ).symm
    change ⟪H.basis j, hodgeHarmonicProjOp H 2 2 (H.basis k)⟫_ℝ = c_j * ⟪H.basis j, H.basis k⟫_ℝ
    rw [hk_eq]
    by_cases hjk : j = k
    · subst hjk; dsimp only [c_j]; by_cases hj : j ∈ H.kerSet <;> simp [hj]
    · by_cases hk : k ∈ H.kerSet <;> simp [hk, H.basis.orthonormal.2 hjk]
  have h1 : HasSum (fun k ↦ H.basis.repr V k • L₁ (H.basis k)) (L₁ V) := by
    simpa [map_smul] using (H.basis.hasSum_repr V).mapL L₁
  have h2 : HasSum (fun k ↦ H.basis.repr V k • L₂ (H.basis k)) (L₂ V) := by
    simpa [map_smul] using (H.basis.hasSum_repr V).mapL L₂
  have hfun : (fun k ↦ H.basis.repr V k • L₁ (H.basis k)) =
      fun k ↦ H.basis.repr V k • L₂ (H.basis k) :=
    funext fun k ↦ by rw [hbasis k]
  rw [hfun] at h1
  have heq : ⟪H.basis j, hodgeHarmonicProjOp H 2 2 V⟫_ℝ = c_j * ⟪H.basis j, V⟫_ℝ := h1.unique h2
  exact ⟨fun hj ↦ by rw [heq]; simp [c_j, hj], fun hj ↦ by rw [heq]; simp [c_j, hj]⟩

/-- **Key Hodge–Neumann integration-by-parts identity**: for any smooth scalar function
`u ∈ C^∞(ℝⁿ)` satisfying the homogeneous Neumann BC `⟨∇u, ∇ρ⟩ = 0` on `frontier Ω` and any
tangential Hodge eigenfunction `Ψ_j`, `∫_Ω (Δu) · div(Ψ_j) = μ_j ∫_Ω ⟨Ψ_j, ∇u⟩`. -/
private lemma integral_laplacian_mul_divVec_hodgeEigfun
    (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (j : H.idx) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiff ℝ ∞ u)
    (hu_bc : ∀ x ∈ frontier (Ω : Set _), ⟪gradient u x, gradient ρ x⟫_ℝ = 0) :
    ∫ x in (Ω : Set _), Laplacian.laplacian u x * divVec (H.eigfun j) x =
      H.eigval j * ∫ x in (Ω : Set _), ⟪H.eigfun j x, gradient u x⟫_ℝ := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := H.eigfun j
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient u
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ EuclideanSpace.basisFun (Fin n) ℝ k
  have hΨ_cd : ContDiff ℝ 2 Ψ := (H.eigfun_contDiff j).of_le (by simp)
  have hV_cd : ContDiff ℝ 2 V :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu_cd.fderiv_right (m := ∞) (by simp))).of_le (by simp)
  have hΨ_tan : ∀ x ∈ frontier SΩ, ⟪Ψ x, gradient ρ x⟫_ℝ = 0 := H.eigfun_tan j
  have hV_tan : ∀ x ∈ frontier SΩ, ⟪V x, gradient ρ x⟫_ℝ = 0 := hu_bc
  have hfin_s : IsFiniteMeasure (surfaceMeasure SΩ) :=
    isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain
  have hfr_cpt : IsCompact (frontier SΩ) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hint_surf_cont : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous f →
      Integrable f (surfaceMeasure SΩ) := fun {f} hf ↦ by
    obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hf.norm.continuousOn
    exact (integrable_const (max 0 C)).mono' hf.aestronglyMeasurable
      ((ae_surfaceMeasure_frontier SΩ).mono fun x hx ↦
        (by simpa using hC x hx : ‖f x‖ ≤ C).trans (le_max_right _ _))
  -- Step 1: Green's first identity componentwise + Hodge BC expresses `μ_j ∫ ⟨Ψ, V⟩` as `E(Ψ, V)`.
  have hgreen_sum :
      H.eigval j * ∫ x in SΩ, ⟪Ψ x, V x⟫_ℝ =
        (∑ i : Fin n, ∫ x in SΩ, ⟪gradient (fun y ↦ Ψ y i) x, gradient (fun y ↦ V y i) x⟫_ℝ) -
          ∑ i : Fin n, ∑ k : Fin n,
            ∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i ∂(surfaceMeasure SΩ) := by
    have hcomp : ∀ i : Fin n,
        H.eigval j * ∫ x in SΩ, Ψ x i * V x i =
          (∫ x in SΩ, ⟪gradient (fun y ↦ Ψ y i) x, gradient (fun y ↦ V y i) x⟫_ℝ) +
            ∫ x, V x i * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ ∂(surfaceMeasure SΩ) := by
      intro i
      have hΨi_cd : ContDiff ℝ 2 (fun y ↦ Ψ y i) :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hΨ_cd
      have hVi_cd : ContDiff ℝ 1 (fun y ↦ V y i) :=
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hV_cd).of_le
          (by norm_num)
      have hg := greenFirstIdentity hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero hρ_norm
        hΨi_cd hVi_cd
      have hlhs : ∫ x in SΩ, Laplacian.laplacian (fun y ↦ Ψ y i) x * V x i =
          -(H.eigval j * ∫ x in SΩ, Ψ x i * V x i) := by
        rw [← integral_const_mul, ← integral_neg]
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
        rw [H.eigfun_laplacian j i x (subset_closure hx)]; ring
      linarith
    have hvol_inner : ∫ x in SΩ, ⟪Ψ x, V x⟫_ℝ = ∑ i : Fin n, ∫ x in SΩ, Ψ x i * V x i := by
      have hpt : ∀ x, ⟪Ψ x, V x⟫_ℝ = ∑ i : Fin n, Ψ x i * V x i := fun x ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      simp_rw [hpt]
      exact integral_finsetSum Finset.univ fun i _ ↦
        ((((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
          hΨ_cd.continuous).mul
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
            hV_cd.continuous)).continuousOn.integrableOn_compact
              hΩ.isBounded.isCompact_closure).mono_set subset_closure
    have hsurf_id :
        (∑ i : Fin n, ∫ x, V x i * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ
            ∂(surfaceMeasure SΩ)) =
          -(∑ i : Fin n, ∑ k : Fin n,
            ∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i ∂(surfaceMeasure SΩ)) := by
      have hgradρ_cont : Continuous (gradient ρ) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp))
      have hfdρ_cont : Continuous (fderiv ℝ (gradient ρ)) :=
        ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
          (hρ_cd.fderiv_right (m := ∞) (by simp))).continuous_fderiv (by simp)
      have hint_lhs : ∀ i : Fin n,
          Integrable (fun x ↦ V x i * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ)
            (surfaceMeasure SΩ) := fun i ↦ by
        have hΨi_cd : ContDiff ℝ 1 (fun y ↦ Ψ y i) :=
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hΨ_cd).of_le
            (by norm_num)
        exact hint_surf_cont
          (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
            hV_cd.continuous).mul
            (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
              (hΨi_cd.continuous_fderiv (by norm_num))).inner hgradρ_cont))
      have hint_rhs : ∀ i k : Fin n,
          Integrable (fun x ↦ ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i)
            (surfaceMeasure SΩ) := fun i k ↦
        hint_surf_cont ((((hfdρ_cont.clm_apply continuous_const).inner continuous_const).mul
          ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
            hΨ_cd.continuous)).mul
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
            hV_cd.continuous))
      have hsum_rhs :
          ∑ i : Fin n, ∑ k : Fin n,
            ∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i ∂(surfaceMeasure SΩ) =
          ∫ x, ∑ i : Fin n, ∑ k : Fin n,
            ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i ∂(surfaceMeasure SΩ) := by
        have hinner : ∀ i : Fin n,
            ∑ k : Fin n,
              ∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i ∂(surfaceMeasure SΩ) =
            ∫ x, ∑ k : Fin n,
              ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i ∂(surfaceMeasure SΩ) :=
          fun i ↦ (integral_finsetSum Finset.univ fun k _ ↦ hint_rhs i k).symm
        simp_rw [hinner]
        exact (integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ hint_rhs i k).symm
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_lhs i, hsum_rhs, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_surfaceMeasure_frontier SΩ] with x hx
      have h1 : ∑ i : Fin n, V x i * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ =
          ⟪fderiv ℝ Ψ x (gradient ρ x), V x⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfd_i : ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ =
            (fderiv ℝ Ψ x (gradient ρ x)) i := by
          have hgr : ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ =
              fderiv ℝ (fun y ↦ Ψ y i) x (gradient ρ x) := by simp [gradient]
          rw [hgr]
          have hcomp_fd := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
            |>.comp x (hΨ_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv
          change fderiv ℝ ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘ Ψ) x
            (gradient ρ x) = _
          rw [hcomp_fd]; rfl
        rw [hfd_i]; simp
      have h2 : ∑ i : Fin n, ∑ k : Fin n,
            ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i =
          ⟪fderiv ℝ (gradient ρ) x (Ψ x), V x⟫_ℝ := by
        have hdecomp : Ψ x = ∑ k : Fin n, Ψ x k • e k := by
          ext r; simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
        have hmap : fderiv ℝ (gradient ρ) x (Ψ x) =
            ∑ k : Fin n, Ψ x k • fderiv ℝ (gradient ρ) x (e k) := by
          conv_lhs => rw [hdecomp]
          rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
        rw [hmap, sum_inner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinner_ei : ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ =
            (fderiv ℝ (gradient ρ) x (e k)) i := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp [e, EuclideanSpace.basisFun_apply]
        rw [hinner_ei]; simp; ring
      have hbc := H.eigfun_hodge_bc j x hx (V x) (hV_tan x hx)
      rw [inner_add_left] at hbc
      change ∑ i : Fin n, V x i * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ =
        -(∑ i : Fin n, ∑ k : Fin n, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i)
      rw [h1, h2]
      linarith
    rw [hvol_inner, Finset.mul_sum]
    simp_rw [hcomp]
    rw [Finset.sum_add_distrib, hsurf_id, sub_eq_add_neg]
  -- Step 2: Polarize `gaffney_identity_smooth_tangential` on `Ψ + V` and `Ψ - V`.
  have hg_add := gaffney_identity_smooth_tangential hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos
    hρ_zero hρ_neg hρ_norm (V := fun y ↦ Ψ y + V y) (hΨ_cd.add hV_cd)
    (fun x hx ↦ by rw [inner_add_left, hΨ_tan x hx, hV_tan x hx, add_zero])
  have hg_sub := gaffney_identity_smooth_tangential hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos
    hρ_zero hρ_neg hρ_norm (V := fun y ↦ Ψ y - V y) (hΨ_cd.sub hV_cd)
    (fun x hx ↦ by rw [inner_sub_left, hΨ_tan x hx, hV_tan x hx, sub_zero])
  have hgrad_diff_add : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      ‖gradient (fun y ↦ (Ψ y + V y) i) x‖ ^ 2 - ‖gradient (fun y ↦ (Ψ y - V y) i) x‖ ^ 2 =
        4 * ⟪gradient (fun y ↦ Ψ y i) x, gradient (fun y ↦ V y i) x⟫_ℝ := fun i x ↦ by
    have hΨi : DifferentiableAt ℝ (fun y ↦ Ψ y i) x :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        hΨ_cd).differentiable (by norm_num) x
    have hVi : DifferentiableAt ℝ (fun y ↦ V y i) x :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        hV_cd).differentiable (by norm_num) x
    have hga : gradient (fun y ↦ (Ψ y + V y) i) x =
        gradient (fun y ↦ Ψ y i) x + gradient (fun y ↦ V y i) x := by
      have hfd := (hΨi.hasFDerivAt.add hVi.hasFDerivAt).fderiv
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ((fun y ↦ Ψ y i) + fun y ↦ V y i) x) = _
      rw [hfd, map_add]; rfl
    have hgs : gradient (fun y ↦ (Ψ y - V y) i) x =
        gradient (fun y ↦ Ψ y i) x - gradient (fun y ↦ V y i) x := by
      have hfd := (hΨi.hasFDerivAt.sub hVi.hasFDerivAt).fderiv
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ((fun y ↦ Ψ y i) - fun y ↦ V y i) x) = _
      rw [hfd, map_sub]; rfl
    rw [hga, hgs, norm_add_sq_real, norm_sub_sq_real]; ring
  have hcurl_V : ∀ (i k : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fun y ↦ V y i) x (e k) - fderiv ℝ (fun y ↦ V y k) x (e i) = 0 := fun i k x ↦ by
    have hVi_eq : (fun y ↦ V y i) = fun y ↦ fderiv ℝ u y (e i) := funext fun y ↦ by
      have h1 : ⟪gradient u y, e i⟫_ℝ = fderiv ℝ u y (e i) := by simp [gradient]
      have h2 : ⟪gradient u y, e i⟫_ℝ = gradient u y i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [e, EuclideanSpace.basisFun_apply]
      rw [← h2, h1]
    have hVk_eq : (fun y ↦ V y k) = fun y ↦ fderiv ℝ u y (e k) := funext fun y ↦ by
      have h1 : ⟪gradient u y, e k⟫_ℝ = fderiv ℝ u y (e k) := by simp [gradient]
      have h2 : ⟪gradient u y, e k⟫_ℝ = gradient u y k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [e, EuclideanSpace.basisFun_apply]
      rw [← h2, h1]
    have hfd_eval : ∀ r s : Fin n,
        fderiv ℝ (fun y ↦ fderiv ℝ u y (e r)) x (e s) = fderiv ℝ (fderiv ℝ u) x (e s) (e r) := by
      intro r s
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ (e r)).hasFDerivAt.comp x
        ((hu_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (e r)) ∘ fderiv ℝ u) x (e s) = _
      rw [h1]; rfl
    have hsym : fderiv ℝ (fderiv ℝ u) x (e k) (e i) = fderiv ℝ (fderiv ℝ u) x (e i) (e k) :=
      (hu_cd.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (e k) (e i)
    rw [hVi_eq, hVk_eq, hfd_eval i k, hfd_eval k i, hsym, sub_self]
  have hcurl_eq : ∀ (i k : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      (fderiv ℝ (fun y ↦ (Ψ y + V y) i) x (e k) - fderiv ℝ (fun y ↦ (Ψ y + V y) k) x (e i)) ^ 2 =
        (fderiv ℝ (fun y ↦ (Ψ y - V y) i) x (e k) -
          fderiv ℝ (fun y ↦ (Ψ y - V y) k) x (e i)) ^ 2 := by
    intro i k x
    have hfd_add : ∀ r s : Fin n, fderiv ℝ (fun y ↦ (Ψ y + V y) r) x (e s) =
        fderiv ℝ (fun y ↦ Ψ y r) x (e s) + fderiv ℝ (fun y ↦ V y r) x (e s) := fun r s ↦ by
      have hΨr : DifferentiableAt ℝ (fun y ↦ Ψ y r) x :=
        ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
          hΨ_cd).differentiable (by norm_num) x
      have hVr : DifferentiableAt ℝ (fun y ↦ V y r) x :=
        ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
          hV_cd).differentiable (by norm_num) x
      have h1 := (hΨr.hasFDerivAt.add hVr.hasFDerivAt).fderiv
      change fderiv ℝ ((fun y ↦ Ψ y r) + fun y ↦ V y r) x (e s) = _
      rw [h1, add_apply]
    have hfd_sub : ∀ r s : Fin n, fderiv ℝ (fun y ↦ (Ψ y - V y) r) x (e s) =
        fderiv ℝ (fun y ↦ Ψ y r) x (e s) - fderiv ℝ (fun y ↦ V y r) x (e s) := fun r s ↦ by
      have hΨr : DifferentiableAt ℝ (fun y ↦ Ψ y r) x :=
        ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
          hΨ_cd).differentiable (by norm_num) x
      have hVr : DifferentiableAt ℝ (fun y ↦ V y r) x :=
        ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
          hV_cd).differentiable (by norm_num) x
      have h1 := (hΨr.hasFDerivAt.sub hVr.hasFDerivAt).fderiv
      change fderiv ℝ ((fun y ↦ Ψ y r) - fun y ↦ V y r) x (e s) = _
      rw [h1, sub_apply]
    rw [hfd_add i k, hfd_add k i, hfd_sub i k, hfd_sub k i]
    have hc := hcurl_V i k x
    have hlin : (fderiv ℝ (fun y ↦ Ψ y i) x (e k) + fderiv ℝ (fun y ↦ V y i) x (e k)) -
          (fderiv ℝ (fun y ↦ Ψ y k) x (e i) + fderiv ℝ (fun y ↦ V y k) x (e i)) =
        (fderiv ℝ (fun y ↦ Ψ y i) x (e k) - fderiv ℝ (fun y ↦ V y i) x (e k)) -
          (fderiv ℝ (fun y ↦ Ψ y k) x (e i) - fderiv ℝ (fun y ↦ V y k) x (e i)) := by linarith
    rw [hlin]
  have hdiv_diff : ∀ x,
      (divVec (fun y ↦ Ψ y + V y) x) ^ 2 - (divVec (fun y ↦ Ψ y - V y) x) ^ 2 =
        4 * (Laplacian.laplacian u x * divVec Ψ x) := fun x ↦ by
    have hda : divVec (fun y ↦ Ψ y + V y) x = divVec Ψ x + divVec V x :=
      divVec_add (hΨ_cd.differentiable (by norm_num) x) (hV_cd.differentiable (by norm_num) x)
    have hds : divVec (fun y ↦ Ψ y - V y) x = divVec Ψ x - divVec V x := by
      have hneg : divVec (fun y ↦ -V y) x = -divVec V x := by
        have h1 : (fun y ↦ -V y) = fun y ↦ (-1 : ℝ) • V y := funext fun y ↦ by simp
        rw [h1, divVec_smul_fun (differentiableAt_const _) (hV_cd.differentiable (by norm_num) x)]
        simp
      have hneg_diff : DifferentiableAt ℝ (fun y ↦ -V y) x :=
        (hV_cd.differentiable (by norm_num) x).neg
      have hsub : (fun y ↦ Ψ y - V y) = fun y ↦ Ψ y + (-V y) := funext fun y ↦ sub_eq_add_neg _ _
      rw [hsub, divVec_add (hΨ_cd.differentiable (by norm_num) x) hneg_diff, hneg, sub_eq_add_neg]
    have hdv : divVec V x = Laplacian.laplacian u x :=
      divVec_gradient_eq_laplacian ((hu_cd.of_le (by simp)).contDiffAt)
    rw [hda, hds, hdv]; ring
  have hvol_grad_sub :
      (∑ i : Fin n, ∫ x in SΩ, ‖gradient (fun y ↦ (Ψ y + V y) i) x‖ ^ 2) -
        (∑ i : Fin n, ∫ x in SΩ, ‖gradient (fun y ↦ (Ψ y - V y) i) x‖ ^ 2) =
      4 * ∑ i : Fin n, ∫ x in SΩ, ⟪gradient (fun y ↦ Ψ y i) x, gradient (fun y ↦ V y i) x⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint1 : IntegrableOn (fun x ↦ ‖gradient (fun y ↦ (Ψ y + V y) i) x‖ ^ 2) SΩ := by
      have hcd : ContDiff ℝ 1 (fun y ↦ (Ψ y + V y) i) :=
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
          (hΨ_cd.add hV_cd)).of_le (by norm_num)
      exact ((((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hcd.continuous_fderiv (by norm_num))).norm.pow 2).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
    have hint2 : IntegrableOn (fun x ↦ ‖gradient (fun y ↦ (Ψ y - V y) i) x‖ ^ 2) SΩ := by
      have hcd : ContDiff ℝ 1 (fun y ↦ (Ψ y - V y) i) :=
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
          (hΨ_cd.sub hV_cd)).of_le (by norm_num)
      exact ((((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hcd.continuous_fderiv (by norm_num))).norm.pow 2).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
    rw [← integral_sub hint1 hint2, ← integral_const_mul]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ hgrad_diff_add i x
  have hsurf_sub :
      (∑ i : Fin n, ∑ k : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * (Ψ x + V x) k * (Ψ x + V x) i
          ∂(surfaceMeasure SΩ)) -
      (∑ i : Fin n, ∑ k : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * (Ψ x - V x) k * (Ψ x - V x) i
          ∂(surfaceMeasure SΩ)) =
      4 * ∑ i : Fin n, ∑ k : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i ∂(surfaceMeasure SΩ) := by
    have hfdρ_cont : Continuous (fderiv ℝ (gradient ρ)) :=
      ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
        (hρ_cd.fderiv_right (m := ∞) (by simp))).continuous_fderiv (by simp)
    have hint_f : ∀ (A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        Continuous A → Continuous B → ∀ i k : Fin n,
        Integrable (fun x ↦ ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * A x k * B x i)
          (surfaceMeasure SΩ) := fun A B hA hB i k ↦
      hint_surf_cont ((((hfdρ_cont.clm_apply continuous_const).inner continuous_const).mul
        ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp hA)).mul
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp hB))
    have hsym_sum :
        (∑ i : Fin n, ∑ k : Fin n,
          ∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * V x k * Ψ x i ∂(surfaceMeasure SΩ)) =
        ∑ i : Fin n, ∑ k : Fin n,
          ∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i ∂(surfaceMeasure SΩ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [hessian_gradient_symm hρ_cd x]; ring
    have hexpand : ∀ i k : Fin n,
        (∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * (Ψ x + V x) k * (Ψ x + V x) i
            ∂(surfaceMeasure SΩ)) -
        (∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * (Ψ x - V x) k * (Ψ x - V x) i
            ∂(surfaceMeasure SΩ)) =
        2 * (∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * Ψ x k * V x i ∂(surfaceMeasure SΩ)) +
        2 * (∫ x, ⟪fderiv ℝ (gradient ρ) x (e k), e i⟫_ℝ * V x k * Ψ x i ∂(surfaceMeasure SΩ)) := by
      intro i k
      rw [← integral_sub
            (hint_f _ _ (hΨ_cd.add hV_cd).continuous (hΨ_cd.add hV_cd).continuous i k)
            (hint_f _ _ (hΨ_cd.sub hV_cd).continuous (hΨ_cd.sub hV_cd).continuous i k),
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint_f _ _ hΨ_cd.continuous hV_cd.continuous i k).const_mul 2)
          ((hint_f _ _ hV_cd.continuous hΨ_cd.continuous i k).const_mul 2)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [PiLp.add_apply, PiLp.sub_apply]; ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsym_sum]; ring
  have hdiv_sub :
      (∫ x in SΩ, (divVec (fun y ↦ Ψ y + V y) x) ^ 2) -
        (∫ x in SΩ, (divVec (fun y ↦ Ψ y - V y) x) ^ 2) =
      4 * ∫ x in SΩ, Laplacian.laplacian u x * divVec Ψ x := by
    have h1 : IntegrableOn (fun x ↦ (divVec (fun y ↦ Ψ y + V y) x) ^ 2) SΩ :=
      (((continuous_divVec ((hΨ_cd.add hV_cd).of_le (by norm_num))).pow 2).continuousOn
        |>.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
    have h2 : IntegrableOn (fun x ↦ (divVec (fun y ↦ Ψ y - V y) x) ^ 2) SΩ :=
      (((continuous_divVec ((hΨ_cd.sub hV_cd).of_le (by norm_num))).pow 2).continuousOn
        |>.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
    rw [← integral_sub h1 h2, ← integral_const_mul]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ hdiv_diff x
  have hcurl_int_eq :
      (∑ i : Fin n, ∑ k : Fin n,
        ∫ x in SΩ, (fderiv ℝ (fun y ↦ (Ψ y + V y) i) x (e k) -
          fderiv ℝ (fun y ↦ (Ψ y + V y) k) x (e i)) ^ 2) =
      ∑ i : Fin n, ∑ k : Fin n,
        ∫ x in SΩ, (fderiv ℝ (fun y ↦ (Ψ y - V y) i) x (e k) -
          fderiv ℝ (fun y ↦ (Ψ y - V y) k) x (e i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ hcurl_eq i k x
  linarith

private lemma hasDerivAt_integral_semigroup_mul_divVec
    (S : NeumannEigenbasis hn Ω hΩ ρ) (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (u₀_L2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (j : H.idx) {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun r ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        neumannHeatSemigroup S u₀_L2 r x * divVec (H.eigfun j) x)
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Laplacian.laplacian (neumannHeatSemigroup S u₀_L2 s) x * divVec (H.eigfun j) x) s := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hdiv_cont : Continuous (divVec (H.eigfun j)) :=
    continuous_divVec ((H.eigfun_contDiff j).of_le (by simp))
  obtain ⟨M_d, hMd⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hdiv_cont.continuousOn
  let B_d : ℝ := max 0 M_d
  let u_bd : S.idx → ℝ := fun i ↦
    (‖u₀_L2‖ * S.polyBoundC 0) *
      ((1 + S.eigval i) ^ (1 + S.polyBoundDeg 0) * Real.exp (-(S.eigval i) * (s / 2)))
  have hu_sum : Summable u_bd :=
    (S.summable_poly_exp (1 + S.polyBoundDeg 0) (half_pos hs)).mul_left _
  let C_bound : ℝ := (∑' i : S.idx, u_bd i) * B_d
  let Fint : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun r x ↦ neumannHeatSemigroup S u₀_L2 r x * divVec (H.eigfun j) x
  let Fint' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun r x ↦
      (∑' i : S.idx, (-(S.eigval i) * Real.exp (-(S.eigval i) * r)) *
        S.basis.repr u₀_L2 i * S.eigfun i x) * divVec (H.eigfun j) x
  have h_int_deriv : HasDerivAt (fun r ↦ ∫ x, Fint r x ∂μ) (∫ x, Fint' s x ∂μ) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Fint) (F' := Fint')
      (Metric.ball_mem_nhds s (half_pos hs))
      (bound := fun _ ↦ C_bound) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds s (half_pos hs)] with r hr
      have hr_pos : 0 < r := by
        have := Metric.mem_ball.mp hr
        rw [Real.dist_eq] at this; linarith [abs_lt.mp this]
      exact (((contDiff_neumannHeatSemigroup_space S u₀_L2 hr_pos).continuous.mul
        hdiv_cont).continuousOn.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
    · exact (((contDiff_neumannHeatSemigroup_space S u₀_L2 hs).continuous.mul
        hdiv_cont).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
    · have hcd2 : ContDiff ℝ 2 (neumannHeatSemigroup S u₀_L2 s) :=
        (contDiff_neumannHeatSemigroup_space S u₀_L2 hs).of_le (by simp)
      have hlap_cont : Continuous
          (fun x ↦ Laplacian.laplacian (neumannHeatSemigroup S u₀_L2 s) x *
            divVec (H.eigfun j) x) := hcd2.continuous_laplacian.mul hdiv_cont
      refine hlap_cont.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hd := (hasDerivAt_neumannHeatSemigroup S u₀_L2 hs x).deriv
      rw [deriv_neumannHeatSemigroup_eq_laplacian S u₀_L2 hs (subset_closure hx)] at hd
      exact congrArg (· * divVec (H.eigfun j) x) hd
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx r hr
      have hr_ge : s / 2 < r := by
        have := Metric.mem_ball.mp hr
        rw [Real.dist_eq] at this; linarith [abs_lt.mp this]
      have hterm_le : ∀ i : S.idx,
          ‖(-(S.eigval i) * Real.exp (-(S.eigval i) * r)) * S.basis.repr u₀_L2 i *
            S.eigfun i x‖ ≤ u_bd i := fun i ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (S.eigval_nonneg i), abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(S.eigval i) * r) ≤ Real.exp (-(S.eigval i) * (s / 2)) :=
          Real.exp_le_exp.mpr (by nlinarith [S.eigval_nonneg i])
        have h1 : |S.basis.repr u₀_L2 i| ≤ ‖u₀_L2‖ := by
          rw [S.basis.repr_apply_apply]
          calc |⟪S.basis i, u₀_L2⟫_ℝ| ≤ ‖S.basis i‖ * ‖u₀_L2‖ := abs_real_inner_le_norm _ _
            _ = ‖u₀_L2‖ := by rw [S.basis.orthonormal.1 i, one_mul]
        have h2 : |S.eigfun i x| ≤ S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0 := by
          have := S.eigfun_iteratedFDeriv_le 0 i x
          rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
        have hlam_nn : 0 ≤ S.eigval i := S.eigval_nonneg i
        have hle1 : S.eigval i ≤ 1 + S.eigval i := by linarith
        have ha : S.eigval i * Real.exp (-(S.eigval i) * r) ≤
            (1 + S.eigval i) * Real.exp (-(S.eigval i) * (s / 2)) :=
          mul_le_mul hle1 hexp (Real.exp_pos _).le (by linarith)
        have hb : S.eigval i * Real.exp (-(S.eigval i) * r) * |S.basis.repr u₀_L2 i| ≤
            (1 + S.eigval i) * Real.exp (-(S.eigval i) * (s / 2)) * ‖u₀_L2‖ :=
          mul_le_mul ha h1 (abs_nonneg _)
            (mul_nonneg (by linarith) (Real.exp_pos _).le)
        calc S.eigval i * Real.exp (-(S.eigval i) * r) * |S.basis.repr u₀_L2 i| * |S.eigfun i x|
            ≤ (1 + S.eigval i) * Real.exp (-(S.eigval i) * (s / 2)) * ‖u₀_L2‖ *
                (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) :=
              mul_le_mul hb h2 (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (norm_nonneg _))
          _ = u_bd i := by dsimp only [u_bd]; rw [pow_add, pow_one]; ring
      have hnorm_sum : Summable (fun i : S.idx ↦
          ‖(-(S.eigval i) * Real.exp (-(S.eigval i) * r)) * S.basis.repr u₀_L2 i *
            S.eigfun i x‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hu_sum
      have htsum_le : ‖∑' i : S.idx, (-(S.eigval i) * Real.exp (-(S.eigval i) * r)) *
          S.basis.repr u₀_L2 i * S.eigfun i x‖ ≤ ∑' i : S.idx, u_bd i :=
        (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_le hu_sum)
      dsimp only [Fint', C_bound]
      rw [norm_mul]
      exact mul_le_mul htsum_le
        ((hMd x (subset_closure hx)).trans (le_max_right _ _)) (norm_nonneg _)
        (tsum_nonneg fun i ↦
          mul_nonneg (mul_nonneg (norm_nonneg _) (S.polyBoundC_nonneg 0))
            (mul_nonneg (pow_nonneg (by linarith [S.eigval_nonneg i]) _) (Real.exp_pos _).le))
    · exact integrable_const C_bound
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x _ r hr
      have hr_pos : 0 < r := by
        have := Metric.mem_ball.mp hr
        rw [Real.dist_eq] at this; linarith [abs_lt.mp this]
      exact (hasDerivAt_neumannHeatSemigroup S u₀_L2 hr_pos x).mul_const (divVec (H.eigfun j) x)
  have h1 : ∫ x in SΩ, Fint' s x =
      ∫ x in SΩ, Laplacian.laplacian (neumannHeatSemigroup S u₀_L2 s) x *
        divVec (H.eigfun j) x :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
      have hd := (hasDerivAt_neumannHeatSemigroup S u₀_L2 hs x).deriv
      rw [deriv_neumannHeatSemigroup_eq_laplacian S u₀_L2 hs (subset_closure hx)] at hd
      exact congrArg (· * divVec (H.eigfun j) x) hd.symm
  rw [← h1]
  exact h_int_deriv

/-- **Winkler–Cao Clause 5b intertwining**: for `1 ≤ p ≤ ∞`, `t > 0`, and `u₀ ∈ C¹(closure Ω)`
(with NO boundary condition assumed on `u₀`),
`hodgeGradPropOp H p p t (∇u₀) = neumannGradHeatOp S p p t u₀`. -/
theorem hodgeGradPropOp_gradient_eq_neumannGradHeatOp
    (S : NeumannEigenbasis hn Ω hΩ ρ) (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ} (ht : 0 < t)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hu₀_diff : DifferentiableOn ℝ u₀ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hu₀_grad : ContinuousOn (gradient u₀) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u₀_Lp : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {g₀_Lp : Lp (EuclideanSpace ℝ (Fin n)) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu₀_ae : (u₀_Lp : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u₀)
    (hg₀_ae : (g₀_Lp : _ → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] gradient u₀) :
    hodgeGradPropOp H p p t g₀_Lp = neumannGradHeatOp S p p t u₀_Lp := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hu₀_mem2 : MemLp u₀ 2 μ := by
    obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hu₀_cont
    exact MemLp.of_bound
      ((hu₀_cont.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
      B ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
  have hg₀_mem2 : MemLp (gradient u₀) 2 μ := by
    obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hu₀_grad
    exact MemLp.of_bound
      ((hu₀_grad.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
      B ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
  let u₀_L2 : Lp ℝ 2 μ := hu₀_mem2.toLp u₀
  let g₀_L2 : Lp (EuclideanSpace ℝ (Fin n)) 2 μ := hg₀_mem2.toLp (gradient u₀)
  suffices hL2 : hodgeGradPropOp H 2 2 t g₀_L2 = neumannGradHeatOp S 2 2 t u₀_L2 by
    rw [Lp.ext_iff]
    have hL : (hodgeGradPropOp H p p t g₀_Lp : _ → EuclideanSpace ℝ (Fin n))
        =ᵐ[μ] (hodgeGradPropOp H 2 2 t g₀_L2 : _ → EuclideanSpace ℝ (Fin n)) := by
      rw [hodgeGradPropOp_def, hodgeGradPropOp_def, dite_eq_left ht, dite_eq_left ht]
      have hmid :
          continuousKernelEval (Ω : Set _) (hodgeProjHeatKernel H t) g₀_Lp =
            continuousKernelEval (Ω : Set _) (hodgeProjHeatKernel H t) g₀_L2 := by
        funext x
        rw [continuousKernelEval_def, continuousKernelEval_def]
        refine integral_congr_ae ?_
        filter_upwards [hg₀_ae, hg₀_mem2.coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2]
      exact (continuousKernelOpLp_ae_eq hΩ.isBounded p p _ _ g₀_Lp).trans
        (hmid ▸ (continuousKernelOpLp_ae_eq hΩ.isBounded 2 2 _ _ g₀_L2).symm)
    have hR : (neumannGradHeatOp S p p t u₀_Lp : _ → EuclideanSpace ℝ (Fin n))
        =ᵐ[μ] (neumannGradHeatOp S 2 2 t u₀_L2 : _ → EuclideanSpace ℝ (Fin n)) :=
      (neumannGradHeatOp_ae_eq_gradient_semigroup S p p ht
        (hu₀_ae.trans hu₀_mem2.coeFn_toLp.symm)).trans
        (neumannGradHeatOp_ae_eq_gradient_semigroup S 2 2 ht EventuallyEq.rfl).symm
    exact (hL.trans (Lp.ext_iff.mp hL2)).trans hR.symm
  -- Extend `u₀` via Hestenes to a global `C¹` function `v` matching `u₀` and `∇u₀` on `closure Ω`.
  obtain ⟨A⟩ := exists_smoothBoundaryAtlas hn hΩ.isSmoothBoundedDomain
  let v : EuclideanSpace ℝ (Fin n) → ℝ := hestenesExtend hn A u₀
  have hv_cd : ContDiff ℝ 1 v := contDiff_hestenesExtend hn A hu₀_cont hu₀_diff hu₀_grad
  apply H.basis.repr.injective
  ext j
  rw [H.basis.repr_apply_apply, H.basis.repr_apply_apply]
  have hinit_ibp : ⟪H.basis j, g₀_L2⟫_ℝ = -(∫ x in SΩ, u₀ x * divVec (H.eigfun j) x) := by
    have hF_cd : ContDiff ℝ 1 (fun x ↦ v x • H.eigfun j x) :=
      hv_cd.smul ((H.eigfun_contDiff j).of_le (by simp))
    have hgg := gaussGreen_smoothDomain hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
      hρ_norm hF_cd
    have hsurf0 : ∫ x, ⟪v x • H.eigfun j x, gradient ρ x⟫_ℝ ∂(surfaceMeasure SΩ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_surfaceMeasure_frontier SΩ] with x hx
      change ⟪v x • H.eigfun j x, gradient ρ x⟫_ℝ = 0
      rw [real_inner_smul_left, H.eigfun_tan j x hx, mul_zero]
    rw [hsurf0, neg_zero] at hgg
    have hdivF : ∀ x, divVec (fun y ↦ v y • H.eigfun j y) x =
        ⟪H.eigfun j x, gradient v x⟫_ℝ + v x * divVec (H.eigfun j) x := fun x ↦ by
      rw [divVec_smul_fun (hv_cd.differentiable (by norm_num) x)
        ((H.eigfun_contDiff j).differentiable (by simp) x), real_inner_comm]
    simp_rw [hdivF] at hgg
    have h1_int : IntegrableOn (fun x ↦ ⟪H.eigfun j x, gradient v x⟫_ℝ) SΩ :=
      (((H.eigfun_contDiff j).continuous.inner
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hv_cd.continuous_fderiv one_ne_zero))).continuousOn.integrableOn_compact
            hΩ.isBounded.isCompact_closure).mono_set subset_closure
    have h2_int : IntegrableOn (fun x ↦ v x * divVec (H.eigfun j) x) SΩ :=
      ((hv_cd.continuous.mul
        (continuous_divVec ((H.eigfun_contDiff j).of_le (by simp)))).continuousOn
          |>.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
    rw [integral_add h1_int h2_int] at hgg
    have h1_eq : ∫ x in SΩ, ⟪H.eigfun j x, gradient v x⟫_ℝ = ⟪H.basis j, g₀_L2⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, H.eigfun_ae j,
        hg₀_mem2.coeFn_toLp] with x hxΩ h1 h2
      rw [h1, h2, gradient_hestenesExtend_eq_on_closure hn A hu₀_cont hu₀_diff hu₀_grad
        (subset_closure hxΩ)]
    have h2_eq : ∫ x in SΩ, v x * divVec (H.eigfun j) x =
        ∫ x in SΩ, u₀ x * divVec (H.eigfun j) x :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
        dsimp only [v]
        rw [hestenesExtend_eq_on_closure hn A u₀ (subset_closure hx)]
    linarith
  have hLHS : ⟪H.basis j, hodgeGradPropOp H 2 2 t g₀_L2⟫_ℝ =
      Real.exp (-(H.eigval j) * t) * ⟪H.basis j, g₀_L2⟫_ℝ := by
    have hsub : hodgeGradPropOp H 2 2 t g₀_L2 =
        hodgeHeatOp H 2 2 t g₀_L2 - hodgeHarmonicProjOp H 2 2 g₀_L2 :=
      hodgeGradPropOp_eq_sub_harmonic H 2 2 ht g₀_L2
    rw [hsub, inner_sub_right, inner_hodgeHeatOp_L2 (hΩ := hΩ) H ht j g₀_L2]
    have hproj := inner_hodgeHarmonicProjOp_L2 (hΩ := hΩ) H j g₀_L2
    by_cases hj : j ∈ H.kerSet
    · have hμ0 : H.eigval j = 0 := (H.mem_kerSet_iff j).mp hj
      have hg0 : ⟪H.basis j, g₀_L2⟫_ℝ = 0 := by
        rw [hinit_ibp]
        have h0 : ∫ x in SΩ, u₀ x * divVec (H.eigfun j) x = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
          rw [H.eigfun_divVec_zero j hμ0 x (subset_closure hx), mul_zero]
        rw [h0, neg_zero]
      rw [hproj.1 hj, hg0, mul_zero, sub_zero]
    · rw [hproj.2 hj, sub_zero]
  let φ : ℝ → ℝ :=
    fun s ↦ -(∫ x in SΩ, neumannHeatSemigroup S u₀_L2 s x * divVec (H.eigfun j) x)
  have hφ_eq_inner : ∀ {s : ℝ}, 0 < s →
      φ s = ∫ x in SΩ, ⟪H.eigfun j x, gradient (neumannHeatSemigroup S u₀_L2 s) x⟫_ℝ := by
    intro s hs
    have hw_cd : ContDiff ℝ 1 (neumannHeatSemigroup S u₀_L2 s) :=
      (contDiff_neumannHeatSemigroup_space S u₀_L2 hs).of_le (by simp)
    have hF_cd : ContDiff ℝ 1 (fun x ↦ neumannHeatSemigroup S u₀_L2 s x • H.eigfun j x) :=
      hw_cd.smul ((H.eigfun_contDiff j).of_le (by simp))
    have hgg := gaussGreen_smoothDomain hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
      hρ_norm hF_cd
    have hsurf0 : ∫ x, ⟪neumannHeatSemigroup S u₀_L2 s x • H.eigfun j x, gradient ρ x⟫_ℝ
        ∂(surfaceMeasure SΩ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_surfaceMeasure_frontier SΩ] with x hx
      change ⟪neumannHeatSemigroup S u₀_L2 s x • H.eigfun j x, gradient ρ x⟫_ℝ = 0
      rw [real_inner_smul_left, H.eigfun_tan j x hx, mul_zero]
    rw [hsurf0, neg_zero] at hgg
    have hdivF : ∀ x, divVec (fun y ↦ neumannHeatSemigroup S u₀_L2 s y • H.eigfun j y) x =
        ⟪H.eigfun j x, gradient (neumannHeatSemigroup S u₀_L2 s) x⟫_ℝ +
          neumannHeatSemigroup S u₀_L2 s x * divVec (H.eigfun j) x := fun x ↦ by
      rw [divVec_smul_fun (hw_cd.differentiable (by norm_num) x)
        ((H.eigfun_contDiff j).differentiable (by simp) x), real_inner_comm]
    simp_rw [hdivF] at hgg
    have h1_int : IntegrableOn
        (fun x ↦ ⟪H.eigfun j x, gradient (neumannHeatSemigroup S u₀_L2 s) x⟫_ℝ) SΩ :=
      (((H.eigfun_contDiff j).continuous.inner
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hw_cd.continuous_fderiv one_ne_zero))).continuousOn.integrableOn_compact
            hΩ.isBounded.isCompact_closure).mono_set subset_closure
    have h2_int : IntegrableOn
        (fun x ↦ neumannHeatSemigroup S u₀_L2 s x * divVec (H.eigfun j) x) SΩ :=
      ((hw_cd.continuous.mul
        (continuous_divVec ((H.eigfun_contDiff j).of_le (by simp)))).continuousOn
          |>.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
    rw [integral_add h1_int h2_int] at hgg
    dsimp only [φ]; linarith
  have hφ_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt φ (-(H.eigval j) * φ s) s := by
    intro s hs
    have hd := (hasDerivAt_integral_semigroup_mul_divVec S H u₀_L2 j hs).neg
    have hval_eq :
        -(∫ x in SΩ, Laplacian.laplacian (neumannHeatSemigroup S u₀_L2 s) x *
          divVec (H.eigfun j) x) = -(H.eigval j) * φ s := by
      rw [integral_laplacian_mul_divVec_hodgeEigfun (hΩ := hΩ) H hρ_cd hρ_pos hρ_zero hρ_neg
        hρ_norm j (contDiff_neumannHeatSemigroup_space S u₀_L2 hs)
        (fun x hx ↦ neumann_neumannHeatSemigroup S u₀_L2 hs hx),
        ← hφ_eq_inner hs, neg_mul]
    rw [← hval_eq]
    exact hd
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (H.eigval j * s) * φ s
  have hψ_deriv : ∀ s ∈ Ioi (0 : ℝ), deriv ψ s = 0 := fun s hs ↦ by
    have hd1 : HasDerivAt (fun r ↦ Real.exp (H.eigval j * r))
        (H.eigval j * Real.exp (H.eigval j * s)) s := by
      have h := (Real.hasDerivAt_exp (H.eigval j * s)).comp s
        ((hasDerivAt_id s).const_mul (H.eigval j))
      refine h.congr_deriv ?_; simp [mul_comm]
    have hd := hd1.mul (hφ_deriv hs)
    have h0 : (H.eigval j * Real.exp (H.eigval j * s)) * φ s +
        Real.exp (H.eigval j * s) * (-(H.eigval j) * φ s) = 0 := by ring
    change deriv ((fun r ↦ Real.exp (H.eigval j * r)) * φ) s = 0
    rw [hd.deriv, h0]
  have hψ_const : ∀ s ∈ Ioi (0 : ℝ), ψ s = ψ t := fun s hs ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun r hr ↦ (((Real.differentiable_exp.comp
        (differentiable_id.const_mul _)).differentiableAt).mul
        (hφ_deriv hr).differentiableAt).differentiableWithinAt)
      hψ_deriv hs ht
  have hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 ⟪H.basis j, g₀_L2⟫_ℝ) := by
    have hdiv_cont : Continuous (divVec (H.eigfun j)) :=
      continuous_divVec ((H.eigfun_contDiff j).of_le (by simp))
    have hdiv_mem2 : MemLp (divVec (H.eigfun j)) 2 μ := by
      obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
        hdiv_cont.continuousOn
      exact MemLp.of_bound
        ((hdiv_cont.continuousOn.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
        B ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
    let d_L2 : Lp ℝ 2 μ := hdiv_mem2.toLp (divVec (H.eigfun j))
    have hφ_L2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ s = -⟪neumannHeatOpL2 S s u₀_L2, d_L2⟫_ℝ := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      dsimp only [φ]
      congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [neumannHeatOpL2_ae_eq_semigroup S u₀_L2 hs, hdiv_mem2.coeFn_toLp] with
        x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hlim : Tendsto (fun s ↦ -⟪neumannHeatOpL2 S s u₀_L2, d_L2⟫_ℝ) (𝓝[>] 0)
        (𝓝 (-⟪u₀_L2, d_L2⟫_ℝ)) :=
      ((tendsto_neumannHeatOpL2_zero S u₀_L2).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).inner tendsto_const_nhds |>.neg
    have htarget : -⟪u₀_L2, d_L2⟫_ℝ = ⟪H.basis j, g₀_L2⟫_ℝ := by
      rw [hinit_ibp]
      congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu₀_mem2.coeFn_toLp, hdiv_mem2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← htarget]
    exact hlim.congr' (hφ_L2.mono fun _ h ↦ h.symm)
  have hψ_tend : Tendsto ψ (𝓝[>] 0) (𝓝 ⟪H.basis j, g₀_L2⟫_ℝ) := by
    have hexp0 : Tendsto (fun s ↦ Real.exp (H.eigval j * s)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ ↦ Real.exp (H.eigval j * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [ψ, one_mul] using hexp0.mul hφ_tend
  have hψ_t : ψ t = ⟪H.basis j, g₀_L2⟫_ℝ := by
    have hconst_tend : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ t)) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hψ_const s hs).symm)
    exact tendsto_nhds_unique hconst_tend hψ_tend
  have hφ_t : φ t = Real.exp (-(H.eigval j) * t) * ⟪H.basis j, g₀_L2⟫_ℝ := by
    have h1 := congrArg (Real.exp (-(H.eigval j) * t) * ·) hψ_t
    dsimp only [ψ] at h1
    rw [← mul_assoc, ← Real.exp_add] at h1
    have hzero : -(H.eigval j) * t + H.eigval j * t = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul] at h1
    exact h1
  have hRHS : ⟪H.basis j, neumannGradHeatOp S 2 2 t u₀_L2⟫_ℝ = φ t := by
    rw [hφ_eq_inner ht, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [H.eigfun_ae j,
      neumannGradHeatOp_ae_eq_gradient_semigroup S 2 2 ht EventuallyEq.rfl] with x h1 h2
    rw [h1, h2]
  rw [hLHS, hRHS, hφ_t]

/-- **Uniform `L^∞` gradient stability of the Neumann heat semigroup** (`0 < t ≤ 1`):
there exists `C₀ > 0` (independent of `u₀` and `t`) such that for EVERY `u₀ ∈ C¹(closure Ω)`
(no boundary condition required!),
`sup_{x ∈ closure Ω} ‖∇(e^{tΔ_N} u₀)(x)‖ ≤ C₀ · sup_{y ∈ closure Ω} ‖∇u₀(y)‖`. -/
theorem exists_gradient_semigroup_Linf_stability
    (S : NeumannEigenbasis hn Ω hΩ ρ) (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C_0 : ℝ, 0 < C_0 ∧
      ∀ {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
        {u₀_L2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
        {M : ℝ}, 0 ≤ M →
        ContinuousOn u₀ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        DifferentiableOn ℝ u₀ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ContinuousOn (gradient u₀) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient u₀ y‖ ≤ M) →
        ((u₀_L2 : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u₀) →
        ∀ {t : ℝ}, 0 < t → t ≤ 1 →
          ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖gradient (neumannHeatSemigroup S u₀_L2 t) x‖ ≤ C_0 * M := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨k₃, hk₃_ge1, -, hself⟩ :=
    exists_norm_hodgeGradPropOp_bounds S H hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  refine ⟨k₃, by linarith, fun {u₀} {u₀_L2} {M} hM hu₀_cont hu₀_diff hu₀_grad hgrad_M hu₀_ae
    {t} ht _ x hx ↦ ?_⟩
  have hgrad_cont : Continuous (gradient (neumannHeatSemigroup S u₀_L2 t)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      ((contDiff_neumannHeatSemigroup_space S u₀_L2 ht).continuous_fderiv (by simp))
  suffices hint : SΩ ⊆ {y : EuclideanSpace ℝ (Fin n) |
      ‖gradient (neumannHeatSemigroup S u₀_L2 t) y‖ ≤ k₃ * M} by
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) |
        ‖gradient (neumannHeatSemigroup S u₀_L2 t) y‖ ≤ k₃ * M} :=
      isClosed_le hgrad_cont.norm continuous_const
    exact closure_minimal hint hclosed hx
  intro x₀ hx₀
  by_contra hlt
  change ¬ ‖gradient (neumannHeatSemigroup S u₀_L2 t) x₀‖ ≤ k₃ * M at hlt
  push Not at hlt
  let c : ℝ := (k₃ * M + ‖gradient (neumannHeatSemigroup S u₀_L2 t) x₀‖) / 2
  have hc_gt : k₃ * M < c := by dsimp only [c]; linarith
  have hc_lt : c < ‖gradient (neumannHeatSemigroup S u₀_L2 t) x₀‖ := by dsimp only [c]; linarith
  have hkM_nn : 0 ≤ k₃ * M := by nlinarith
  have hc_pos : 0 < c := by linarith
  have hopen_set : IsOpen (SΩ ∩ {y | c < ‖gradient (neumannHeatSemigroup S u₀_L2 t) y‖}) :=
    Ω.isOpen.inter (isOpen_lt continuous_const hgrad_cont.norm)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_set x₀ ⟨hx₀, hc_lt⟩
  have hball_sub_Ω : Metric.ball x₀ r ⊆ SΩ := fun y hy ↦ (hr_sub hy).1
  have hball_pos : 0 < volume.real (Metric.ball x₀ r) := by
    have h1 : 0 < volume (Metric.ball x₀ r) := Metric.measure_ball_pos volume x₀ hr_pos
    have h2 : volume (Metric.ball x₀ r) ≠ ⊤ := measure_ball_lt_top.ne
    exact ENNReal.toReal_pos h1.ne' h2
  have hΩ_pos : 0 < volume.real SΩ :=
    lt_of_lt_of_le hball_pos (ENNReal.toReal_mono hΩ.isBounded.measure_lt_top.ne
      (measure_mono hball_sub_Ω))
  have hstep : ∀ k : ℕ, 2 ≤ k →
      c * (volume.real (Metric.ball x₀ r)) ^ ((k : ℝ)⁻¹) ≤
        k₃ * M * (volume.real SΩ) ^ ((k : ℝ)⁻¹) := by
    intro k hk
    let p : ℝ≥0∞ := (k : ℝ≥0∞)
    have hp1 : 1 ≤ p := by dsimp only [p]; exact_mod_cast (by omega : 1 ≤ k)
    have hp2 : 2 ≤ p := by dsimp only [p]; exact_mod_cast hk
    have hpt : p < ⊤ := ENNReal.natCast_lt_top k
    have hp_real : p.toReal = (k : ℝ) := ENNReal.toReal_natCast k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hu₀_memp : MemLp u₀ p μ := by
      obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hu₀_cont
      exact MemLp.of_bound
        ((hu₀_cont.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) B
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ hB y (subset_closure hy))
    have hg₀_meas : AEStronglyMeasurable (gradient u₀) μ :=
      (hu₀_grad.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
    have hg₀_memp : MemLp (gradient u₀) p μ :=
      MemLp.of_bound hg₀_meas M
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ hgrad_M y (subset_closure hy))
    let u₀_Lp : Lp ℝ p μ := hu₀_memp.toLp u₀
    let g₀_Lp : Lp (EuclideanSpace ℝ (Fin n)) p μ := hg₀_memp.toLp (gradient u₀)
    have hinter := @hodgeGradPropOp_gradient_eq_neumannGradHeatOp n hn Ω hΩ ρ S H
      hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm p ⟨hp1⟩ t ht u₀ hu₀_cont hu₀_diff hu₀_grad
      u₀_Lp g₀_Lp hu₀_memp.coeFn_toLp hg₀_memp.coeFn_toLp
    have hbd_self := @hself p ⟨hp1⟩ hp2 hpt t ht.le g₀_Lp
    have hexp_le1 : Real.exp (-H.gap * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [H.gap_pos])
    have hup : ‖@neumannGradHeatOp n hn Ω hΩ ρ S p p ⟨hp1⟩ ⟨hp1⟩ t u₀_Lp‖ ≤
        k₃ * M * (volume.real SΩ) ^ ((k : ℝ)⁻¹) := by
      rw [← hinter]
      have hg₀_norm : ‖g₀_Lp‖ ≤ M * (volume.real SΩ) ^ ((k : ℝ)⁻¹) := by
        rw [Lp.norm_def, eLpNorm_congr_ae hg₀_memp.coeFn_toLp]
        have h1 := eLpNorm_le_of_ae_bound (p := p) (μ := μ) hg₀_meas
          ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ hgrad_M y (subset_closure hy))
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ))
            ENNReal.ofReal_ne_top)
          h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ← ENNReal.toReal_rpow, hp_real,
          mul_comm] at htr
        simpa [μ, Measure.real] using htr
      have hk_nn : 0 ≤ k₃ := by linarith
      have hg_nn : 0 ≤ ‖g₀_Lp‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
      calc ‖@hodgeGradPropOp n hn Ω hΩ.isSmoothBoundedDomain ρ H p p ⟨hp1⟩ ⟨hp1⟩ t g₀_Lp‖
          ≤ k₃ * Real.exp (-H.gap * t) * ‖g₀_Lp‖ := hbd_self
        _ ≤ k₃ * 1 * ‖g₀_Lp‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 hk_nn) hg_nn
        _ = k₃ * ‖g₀_Lp‖ := by rw [mul_one]
        _ ≤ k₃ * (M * (volume.real SΩ) ^ ((k : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hg₀_norm hk_nn
        _ = k₃ * M * (volume.real SΩ) ^ ((k : ℝ)⁻¹) := by ring
    have hlow : c * (volume.real (Metric.ball x₀ r)) ^ ((k : ℝ)⁻¹) ≤
        ‖@neumannGradHeatOp n hn Ω hΩ ρ S p p ⟨hp1⟩ ⟨hp1⟩ t u₀_Lp‖ := by
      have hae_grad := @neumannGradHeatOp_ae_eq_gradient_semigroup n hn Ω hΩ ρ S p p ⟨hp1⟩ ⟨hp1⟩
        t ht u₀_Lp u₀_L2 (hu₀_memp.coeFn_toLp.trans hu₀_ae.symm)
      rw [Lp.norm_def, eLpNorm_congr_ae hae_grad]
      have hp_ne0 : p ≠ 0 := by dsimp only [p]; exact_mod_cast (by omega : k ≠ 0)
      rw [eLpNorm_eq_eLpNorm' hp_ne0 hpt.ne hgrad_cont.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, hp_real]
      have hlint : ENNReal.ofReal c ^ (k : ℝ) * volume (Metric.ball x₀ r) ≤
          ∫⁻ y, ‖gradient (neumannHeatSemigroup S u₀_L2 t) y‖ₑ ^ (k : ℝ) ∂μ := by
        calc ENNReal.ofReal c ^ (k : ℝ) * volume (Metric.ball x₀ r)
            = ∫⁻ _ in Metric.ball x₀ r, ENNReal.ofReal c ^ (k : ℝ) := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ y in Metric.ball x₀ r,
                ‖gradient (neumannHeatSemigroup S u₀_L2 t) y‖ₑ ^ (k : ℝ) := by
              refine setLIntegral_mono_ae
                ((ENNReal.continuous_rpow_const.comp hgrad_cont.eNorm).measurable.aemeasurable) ?_
              filter_upwards with y hy
              have hcy : c ≤ ‖gradient (neumannHeatSemigroup S u₀_L2 t) y‖ := (hr_sub hy).2.le
              have he : ENNReal.ofReal c ≤ ‖gradient (neumannHeatSemigroup S u₀_L2 t) y‖ₑ := by
                rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hcy
              exact ENNReal.rpow_le_rpow he hk_pos.le
          _ ≤ ∫⁻ y in SΩ, ‖gradient (neumannHeatSemigroup S u₀_L2 t) y‖ₑ ^ (k : ℝ) :=
              lintegral_mono_set hball_sub_Ω
      have hrpow := ENNReal.rpow_le_rpow hlint (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hk_pos.ne', ENNReal.rpow_one] at hrpow
      have hne_top :
          (∫⁻ y, ‖gradient (neumannHeatSemigroup S u₀_L2 t) y‖ₑ ^ (k : ℝ) ∂μ) ^ (1 / (k : ℝ)) ≠
            ⊤ := by
        have hne := Lp.eLpNorm_ne_top (@neumannGradHeatOp n hn Ω hΩ ρ S p p ⟨hp1⟩ ⟨hp1⟩ t u₀_Lp)
        rwa [eLpNorm_congr_ae hae_grad, eLpNorm_eq_eLpNorm' hp_ne0 hpt.ne
          hgrad_cont.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, hp_real] at hne
      have htr := ENNReal.toReal_mono hne_top hrpow
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le, ← ENNReal.toReal_rpow] at htr
      rw [← one_div (k : ℝ)]
      exact htr
    exact hlow.trans hup
  have htend_pow : ∀ {a : ℝ}, 0 < a → Tendsto (fun k : ℕ ↦ a ^ ((k : ℝ)⁻¹)) atTop (𝓝 1) := by
    intro a ha
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hc_at : ContinuousAt (fun s : ℝ ↦ a ^ s) 0 := Real.continuousAt_const_rpow ha.ne'
    simpa only [Function.comp_def, Real.rpow_zero] using hc_at.tendsto.comp h0
  have hlim_L : Tendsto (fun k : ℕ ↦ c * (volume.real (Metric.ball x₀ r)) ^ ((k : ℝ)⁻¹))
      atTop (𝓝 c) := by
    simpa [mul_one] using tendsto_const_nhds.mul (htend_pow hball_pos)
  have hlim_R : Tendsto (fun k : ℕ ↦ k₃ * M * (volume.real SΩ) ^ ((k : ℝ)⁻¹))
      atTop (𝓝 (k₃ * M)) := by
    simpa [mul_one] using tendsto_const_nhds.mul (htend_pow hΩ_pos)
  have hle : c ≤ k₃ * M :=
    le_of_tendsto_of_tendsto hlim_L hlim_R (eventually_atTop.mpr ⟨2, hstep⟩)
  linarith

end IntertwiningAndLinfStability

end TauCeti.PDE
