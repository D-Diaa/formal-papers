module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HodgeResolvent

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative

/-!
# Tangential Hodge Eigenbasis, Gaffney Identity, and Trace Summability

This module constructs the complete smooth spectral resolution of the tangential Hodge Laplacian
`-Δ₁` on a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) with global smooth defining function `ρ`:

1. **Tangential differentiation and Smooth Gaffney Identity**
   (`tangential_deriv_inner_grad_eq_zero`, `gaffney_identity_smooth_tangential`): for any `C²`
   vector field `V` tangent to `frontier Ω`, the Hodge bilinear form equals
   `∫_Ω (div V)² + (1/2) ∑_{i,k} ∫_Ω (∂_k V_i - ∂_i V_k)² ≥ 0`.
2. **Weak-to-classical conversion** (`classical_hodge_eigenfun_of_weak`): smooth compactly
   supported variational eigenfunctions satisfy `-Δ Ψ_i = μ Ψ_i` on `closure Ω`, tangentiality
   `⟨Ψ, ∇ρ⟩ = 0` on `frontier Ω`, the classical linear Hodge boundary condition
   `⟨(D Ψ)(∇ρ) + (D(∇ρ))(Ψ), w⟩ = 0` for all tangent `w`, `0 ≤ μ`, and `μ = 0 → div Ψ = 0`.
3. **Complete tangential Hodge eigenbasis** (`HodgeEigenbasis`, `exists_hodgeEigenbasis`):
   orthonormal Hilbert basis `{Ψ_j}` of `L²(Ω; ℝⁿ)` with finite harmonic kernel `kerSet`,
   strict spectral gap `gap > 0`, global polynomial `C^r(ℝⁿ; ℝⁿ)` bounds, and trace-class
   summability `∑_j (1 + μ_j)^{-N} < ∞` (`HodgeEigenbasis.summable_poly_exp`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped BigOperators ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  ZeroAtInfty

namespace TauCeti.PDE

private theorem ae_of_ae_restrict_top_hodge {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {p : E → Prop}
    (h : ∀ᵐ x ∂(μ.restrict ((⊤ : Opens E) : Set E)), p x) : ∀ᵐ x ∂μ, p x := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private theorem mem_domain_of_defining_pos_hodge {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure Ω)ᶜ, ρ x < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < ρ x) : x ∈ Ω := by
  by_contra hxΩ
  by_cases hxcl : x ∈ closure Ω
  · have hxfr : x ∈ frontier Ω := ⟨hxcl, by rwa [hΩ_open.interior_eq]⟩
    linarith [hρ_zero x hxfr]
  · linarith [hρ_neg x hxcl]

private theorem integrable_surfaceMeasure_of_continuous {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    Integrable f (surfaceMeasure Ω) := by
  have hfin : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hf.norm.continuousOn
  exact (integrable_const (max 0 C)).mono' hf.aestronglyMeasurable
    ((ae_surfaceMeasure_frontier Ω).mono fun x hx ↦
      (by simpa using hC x hx : ‖f x‖ ≤ C).trans (le_max_right _ _))

/-! ### Section 1: Tangential Differentiation, Smooth Gaffney Identity, and Classical Hodge BC -/

/-- **General tangential differentiation of a boundary-tangential vector field**: if `V` is
differentiable at `x₀ ∈ frontier Ω` and `⟨V, ∇ρ⟩ = 0` on `frontier Ω`, then for EVERY tangent
vector `w` with `⟨w, ∇ρ x₀⟩ = 0`,
`⟨(D V x₀) w, ∇ρ x₀⟩ + ⟨V x₀, (D(∇ρ) x₀) w⟩ = 0`. -/
theorem tangential_deriv_inner_grad_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure Ω)ᶜ, ρ x < 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ w : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    (hw : ⟪w, gradient ρ x₀⟫_ℝ = 0)
    (hV_diff : DifferentiableAt ℝ V x₀)
    (hV_tan : ∀ x ∈ frontier Ω, ⟪V x, gradient ρ x⟫_ℝ = 0) :
    ⟪fderiv ℝ V x₀ w, gradient ρ x₀⟫_ℝ + ⟪V x₀, fderiv ℝ (gradient ρ) x₀ w⟫_ℝ = 0 := by
  have hgrad_neg : gradient (fun x ↦ -ρ x) x₀ = -gradient ρ x₀ := by
    have h1 := (hasGradientAt_iff_hasFDerivAt.mp
      (hρ_cd.differentiable (by simp) x₀).hasGradientAt).neg
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    refine h1.congr_fderiv ?_
    ext v; simp
  have hgrad_ne : gradient (fun x ↦ -ρ x) x₀ ≠ 0 := by
    rw [hgrad_neg, neg_ne_zero]
    intro h0; have := hρ_norm x₀ hx₀; rw [h0, norm_zero] at this; norm_num at this
  have hchart : Set.univ ∩ Ω = Set.univ ∩ {x | -ρ x < 0} := by
    ext x
    simp only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, neg_lt_zero]
    exact ⟨fun hx ↦ hρ_pos x hx,
      fun hx ↦ mem_domain_of_defining_pos_hodge hΩ.isOpen hρ_zero hρ_neg hx⟩
  obtain ⟨e, g, a, b, hex₀, he_normal, ha, hb, hg_cd, -, hg0, hdg0, -, -, -, hmem_fr, -⟩ :=
    exists_smoothGraphChart_of_definingFunction hn hΩ.isOpen isOpen_univ (mem_univ x₀)
      hρ_cd.neg (by rw [hρ_zero x₀ hx₀, neg_zero]) hgrad_ne hchart
  have he_grad : e.linear (gradient ρ x₀) = WithLp.toLp 2 ((1 : ℝ), 0) := by
    have h1 : -(‖gradient (fun x ↦ -ρ x) x₀‖⁻¹ • gradient (fun x ↦ -ρ x) x₀) = gradient ρ x₀ := by
      rw [hgrad_neg, norm_neg, hρ_norm x₀ hx₀, inv_one, one_smul, neg_neg]
    rwa [h1] at he_normal
  set w_emb := e.linear w
  set w' : EuclideanSpace ℝ (Fin (n - 1)) := (WithLp.ofLp w_emb).2
  have hw_fst : (WithLp.ofLp w_emb).1 = 0 := by
    have hin : ⟪WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))), w_emb⟫_ℝ = 0 := by
      rw [← he_grad]
      change ⟪e.linearIsometryEquiv (gradient ρ x₀), e.linearIsometryEquiv w⟫_ℝ = 0
      rw [e.linearIsometryEquiv.inner_map_map, real_inner_comm]
      exact hw
    simpa [WithLp.prod_inner_apply] using hin
  have hw_emb_eq : w_emb = WithLp.toLp 2 ((0 : ℝ), w') :=
    WithLp.ofLp_injective 2 (Prod.ext hw_fst rfl)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ e.symm (WithLp.toLp 2 (g (s • w'), s • w'))
  have hγ0 : γ 0 = x₀ := by
    have : WithLp.toLp 2 (g ((0 : ℝ) • w'), (0 : ℝ) • w') = 0 :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [hg0]) (by simp))
    simp only [γ, this, ← hex₀, e.symm_apply_apply]
  have hγ_deriv : HasDerivAt γ w 0 := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s • w') w' 0 := by
      simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const w'
    have hd2 : HasDerivAt (fun s : ℝ ↦ g (s • w')) 0 0 := by
      have hg_at : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) ((0 : ℝ) • w') := by
        simpa [hdg0] using (hg_cd.differentiable (by simp) 0).hasFDerivAt
      exact (hg_at.comp_hasDerivAt 0 hd1).congr_deriv (by simp)
    have hd_prod : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (g (s • w'), s • w')) w_emb 0 := by
      rw [hw_emb_eq]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin (n - 1)))).symm.hasFDerivAt.comp_hasDerivAt 0
        (HasDerivAt.prodMk hd2 hd1)
    have he_symm_fd : HasFDerivAt e.symm e.symm.linearIsometryEquiv.toContinuousLinearMap
        (WithLp.toLp 2 (g ((0 : ℝ) • w'), (0 : ℝ) • w')) := by
      have haff : (e.symm : _ → _) = fun z ↦ e.symm.linearIsometryEquiv z + e.symm 0 :=
        funext fun z ↦ by
          have hm := e.symm.map_vadd 0 z
          rw [vadd_eq_add, add_zero, vadd_eq_add] at hm; exact hm
      rw [haff]
      exact e.symm.linearIsometryEquiv.hasFDerivAt.add_const (e.symm 0)
    have hcomp := he_symm_fd.comp_hasDerivAt 0 hd_prod
    have hval : e.symm.linearIsometryEquiv.toContinuousLinearMap w_emb = w := by
      change e.linear.symm (e.linear w) = w; exact e.linear.symm_apply_apply w
    simpa only [Function.comp_def, γ, hval] using hcomp
  have hγ_fr : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ frontier Ω := by
    have hcont_z : Continuous (fun s : ℝ ↦ WithLp.toLp 2 (g (s • w'), s • w')) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous.comp
        ((hg_cd.continuous.comp (continuous_id.smul continuous_const)).prodMk
          (continuous_id.smul continuous_const))
    have h0_mem : WithLp.toLp 2 (g ((0 : ℝ) • w'), (0 : ℝ) • w') ∈ normalCylinder a b := by
      rw [mem_normalCylinder]; simp [hg0, ha, hb]
    filter_upwards [hcont_z.continuousAt.preimage_mem_nhds
      ((isOpen_normalCylinder a b).mem_nhds h0_mem)] with s hs
    exact (hmem_fr _ hs).mpr rfl
  have hgradρ_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hd_inner : HasDerivAt (fun s : ℝ ↦ ⟪V (γ s), gradient ρ (γ s)⟫_ℝ)
      (⟪fderiv ℝ V x₀ w, gradient ρ x₀⟫_ℝ + ⟪V x₀, fderiv ℝ (gradient ρ) x₀ w⟫_ℝ) 0 := by
    have hdV0 : HasFDerivAt V (fderiv ℝ V x₀) (γ 0) := hγ0 ▸ hV_diff.hasFDerivAt
    have hdG0 : HasFDerivAt (gradient ρ) (fderiv ℝ (gradient ρ) x₀) (γ 0) :=
      hγ0 ▸ (hgradρ_cd.differentiable (by simp) x₀).hasFDerivAt
    have hprod := (hdV0.comp_hasDerivAt 0 hγ_deriv).inner ℝ (hdG0.comp_hasDerivAt 0 hγ_deriv)
    simpa only [Function.comp_def, hγ0, add_comm] using hprod
  have hev0 : (fun s : ℝ ↦ ⟪V (γ s), gradient ρ (γ s)⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
    hγ_fr.mono fun s hs ↦ hV_tan (γ s) hs
  exact hd_inner.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)

/-- **Smooth Gaffney Identity** on any smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`): for every
`C²` vector field `V : ℝⁿ → ℝⁿ` tangent to `frontier Ω`,
`∑_i ∫_Ω ‖∇V_i‖² - ∑_{i,j} ∫_{∂Ω} ⟨D(∇ρ) e_j, e_i⟩ V_j V_i dσ`
`= ∫_Ω (div V)² + (1/2) ∑_{i,k} ∫_Ω (∂_k V_i - ∂_i V_k)²`. -/
theorem gaffney_identity_smooth_tangential {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure Ω)ᶜ, ρ x < 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV_cd : ContDiff ℝ 2 V) (hV_tan : ∀ x ∈ frontier Ω, ⟪V x, gradient ρ x⟫_ℝ = 0) :
    (∑ i : Fin n, ∫ x in Ω, ‖gradient (fun y ↦ V y i) x‖ ^ 2) -
      (∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
            EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ * V x j * V x i ∂(surfaceMeasure Ω)) =
    (∫ x in Ω, (divVec V x) ^ 2) +
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ k : Fin n,
        ∫ x in Ω, (fderiv ℝ (fun y ↦ V y i) x (EuclideanSpace.basisFun (Fin n) ℝ k) -
          fderiv ℝ (fun y ↦ V y k) x (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2 := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ EuclideanSpace.basisFun (Fin n) ℝ k
  let Vi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ V x i
  have hVi_cd : ∀ i, ContDiff ℝ 2 (Vi i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hV_cd
  have hfdV_cd : ContDiff ℝ 1 (fderiv ℝ V) := hV_cd.fderiv_right (m := 1) (by norm_num)
  have hdiv_eq : divVec V = fun x ↦ ∑ i : Fin n, fderiv ℝ (Vi i) x (e i) := funext fun x ↦ by
    rw [divVec_eq_sum_single (hV_cd.differentiable (by norm_num) x)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Vi, e, EuclideanSpace.basisFun_apply]
  have hdiv_cd : ContDiff ℝ 1 (divVec V) := by
    rw [hdiv_eq]
    exact ContDiff.sum fun i _ ↦
      (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp
        ((hVi_cd i).fderiv_right (m := 1) (by norm_num))
  have hG_eq : (fun x ↦ fderiv ℝ V x (V x)) =
      fun x ↦ ∑ k : Fin n, Vi k x • fderiv ℝ V x (e k) :=
    funext fun x ↦ by
      have hdecomp : V x = ∑ k : Fin n, Vi k x • e k := by
        ext i; simp [Vi, e, EuclideanSpace.basisFun_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  have hG_cd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ V x (V x)) := by
    rw [hG_eq]
    exact ContDiff.sum fun k _ ↦ ((hVi_cd k).of_le (by norm_num)).smul
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (e k)).contDiff.comp hfdV_cd)
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ divVec V x • V x - fderiv ℝ V x (V x)
  have hF_cd : ContDiff ℝ 1 F := (hdiv_cd.smul (hV_cd.of_le (by norm_num))).sub hG_cd
  have hdivF : ∀ x, divVec F x = (divVec V x) ^ 2 -
      ∑ k : Fin n, ∑ i : Fin n, fderiv ℝ (Vi i) x (e k) * fderiv ℝ (Vi k) x (e i) := fun x ↦ by
    have hV_diff : DifferentiableAt ℝ V x := hV_cd.differentiable (by norm_num) x
    have h1_diff : DifferentiableAt ℝ (fun y ↦ divVec V y • V y) x :=
      (hdiv_cd.differentiable (by norm_num) x).smul hV_diff
    have h2_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ V y (V y)) x :=
      hG_cd.differentiable (by norm_num) x
    have hsub : divVec F x =
        divVec (fun y ↦ divVec V y • V y) x - divVec (fun y ↦ fderiv ℝ V y (V y)) x := by
      have hneg_eq : (fun y ↦ -fderiv ℝ V y (V y)) =
          fun y ↦ (-1 : ℝ) • fderiv ℝ V y (V y) := funext fun y ↦ by simp
      have hneg : divVec (fun y ↦ -fderiv ℝ V y (V y)) x =
          -divVec (fun y ↦ fderiv ℝ V y (V y)) x := by
        rw [hneg_eq, divVec_smul_fun (differentiableAt_const _) h2_diff]
        simp
      have hF_eq : F = fun y ↦ divVec V y • V y + (-fderiv ℝ V y (V y)) :=
        funext fun y ↦ sub_eq_add_neg _ _
      have h2_neg : DifferentiableAt ℝ (fun y ↦ -fderiv ℝ V y (V y)) x := h2_diff.neg
      rw [hF_eq, divVec_add h1_diff h2_neg, hneg, sub_eq_add_neg]
    have hterm1 : divVec (fun y ↦ divVec V y • V y) x =
        (∑ k : Fin n, ∑ i : Fin n, Vi k x * fderiv ℝ (fderiv ℝ (Vi i)) x (e k) (e i)) +
        (divVec V x) ^ 2 := by
      rw [divVec_smul_fun (hdiv_cd.differentiable (by norm_num) x) hV_diff, sq]
      congr 1
      have hgrad_div : ⟪gradient (divVec V) x, V x⟫_ℝ = fderiv ℝ (divVec V) x (V x) := by
        simp [gradient]
      rw [hgrad_div]
      have hdecomp : V x = ∑ k : Fin n, Vi k x • e k := by
        ext i; simp [Vi, e, EuclideanSpace.basisFun_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, hdiv_eq]
      have hfd_sum : HasFDerivAt (fun y ↦ ∑ i : Fin n, fderiv ℝ (Vi i) y (e i))
          (∑ i : Fin n, (ContinuousLinearMap.apply ℝ ℝ (e i)).comp
            (fderiv ℝ (fderiv ℝ (Vi i)) x)) x :=
        HasFDerivAt.fun_sum fun i _ ↦
          (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x
            (((hVi_cd i).fderiv_right (m := 1) (by norm_num)).differentiable
              (by norm_num) x).hasFDerivAt
      rw [hfd_sum.fderiv, sum_apply, Finset.mul_sum]
      rfl
    have hterm2 : divVec (fun y ↦ fderiv ℝ V y (V y)) x =
        (∑ k : Fin n, ∑ i : Fin n, fderiv ℝ (Vi i) x (e k) * fderiv ℝ (Vi k) x (e i)) +
        (∑ k : Fin n, ∑ i : Fin n, Vi k x * fderiv ℝ (fderiv ℝ (Vi i)) x (e k) (e i)) := by
      have hfk_diff : ∀ k : Fin n, DifferentiableAt ℝ (fun y ↦ fderiv ℝ V y (e k)) x := fun k ↦
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (e k)).hasFDerivAt.comp x
          (hfdV_cd.differentiable (by norm_num) x).hasFDerivAt).differentiableAt
      rw [hG_eq, divVec_sum Finset.univ (F := fun k y ↦ Vi k y • fderiv ℝ V y (e k)) fun k _ ↦
        ((hVi_cd k).differentiable (by norm_num) x).smul (hfk_diff k), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [divVec_smul_fun ((hVi_cd k).differentiable (by norm_num) x) (hfk_diff k)]
      congr 1
      · have hgrad_k : ⟪gradient (Vi k) x, fderiv ℝ V x (e k)⟫_ℝ =
            fderiv ℝ (Vi k) x (fderiv ℝ V x (e k)) := by
          simp [gradient]
        rw [hgrad_k]
        have hdecomp : fderiv ℝ V x (e k) = ∑ i : Fin n, (fderiv ℝ (Vi i) x (e k)) • e i := by
          ext i
          have hproj : HasFDerivAt (Vi i)
              ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ V x)) x :=
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x
              hV_diff.hasFDerivAt
          simp [hproj.fderiv, e, EuclideanSpace.basisFun_apply, Pi.single_apply]
        rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      · rw [divVec_eq_sum_single (hfk_diff k), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        have hproj_eq : (fun y ↦ fderiv ℝ V y (e k) i) = fun y ↦ fderiv ℝ (Vi i) y (e k) :=
          funext fun y ↦ by
            have hp : HasFDerivAt (Vi i)
                ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ V y))
                y :=
              (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp y
                (hV_cd.differentiable (by norm_num) y).hasFDerivAt
            simp [hp.fderiv]
        rw [hproj_eq]
        have hfd_i : DifferentiableAt ℝ (fderiv ℝ (Vi i)) x :=
          ((hVi_cd i).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
        have hc : fderiv ℝ (fun y ↦ fderiv ℝ (Vi i) y (e k)) x =
            (ContinuousLinearMap.apply ℝ ℝ (e k)).comp (fderiv ℝ (fderiv ℝ (Vi i)) x) :=
          ((ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp x hfd_i.hasFDerivAt).fderiv
        rw [hc]
        change fderiv ℝ (fderiv ℝ (Vi i)) x (EuclideanSpace.single i 1) (e k) =
          fderiv ℝ (fderiv ℝ (Vi i)) x (e k) (e i)
        have hsym := ((hVi_cd i).contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) |>.eq
          (e i) (e k)
        simpa [e, EuclideanSpace.basisFun_apply] using hsym
    rw [hsub, hterm1, hterm2]; ring
  have hbdF : ∀ x ∈ frontier Ω, ⟪F x, gradient ρ x⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin n,
        ⟪fderiv ℝ (gradient ρ) x (e j), e i⟫_ℝ * V x j * V x i := fun x hx ↦ by
    have htan_d := tangential_deriv_inner_grad_eq_zero hn hΩ hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
      hx (hV_tan x hx) (hV_cd.differentiable (by norm_num) x) hV_tan
    rw [real_inner_comm (fderiv ℝ (gradient ρ) x (V x)) (V x)] at htan_d
    have h1 : ⟪F x, gradient ρ x⟫_ℝ = ⟪fderiv ℝ (gradient ρ) x (V x), V x⟫_ℝ := by
      dsimp only [F]
      rw [inner_sub_left, real_inner_smul_left, hV_tan x hx, mul_zero, zero_sub]
      linarith
    rw [h1]
    have hdecomp : V x = ∑ k : Fin n, V x k • e k := by
      ext i; simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum, sum_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  have hgg := gaussGreen_smoothDomain hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_cd
  have hgrad_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hint_surf : ∀ i j : Fin n, Integrable (fun x ↦
      ⟪fderiv ℝ (gradient ρ) x (e j), e i⟫_ℝ * V x j * V x i) (surfaceMeasure Ω) := fun i j ↦
    integrable_surfaceMeasure_of_continuous hn hΩ <|
      ((((ContinuousLinearMap.apply ℝ _ (e j)).continuous.comp
        (hgrad_cd.continuous_fderiv (by simp))).inner continuous_const).mul
        (hVi_cd j).continuous).mul (hVi_cd i).continuous
  have hsurf_eq : ∫ x, ⟪F x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω) =
      ∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (e j), e i⟫_ℝ * V x j * V x i ∂(surfaceMeasure Ω) := by
    simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_surf _ j]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_surf i j]
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    exact hbdF x hx
  have hpart_cont : ∀ i k : Fin n, Continuous (fun x ↦ fderiv ℝ (Vi i) x (e k)) := fun i k ↦
    (ContinuousLinearMap.apply ℝ ℝ (e k)).continuous.comp
      ((hVi_cd i).continuous_fderiv (by norm_num))
  have hint_div2 : IntegrableOn (fun x ↦ (divVec V x) ^ 2) Ω :=
    ((hdiv_cd.continuous.pow 2).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
      subset_closure
  have hint_prod : ∀ k i : Fin n,
      IntegrableOn (fun x ↦ fderiv ℝ (Vi i) x (e k) * fderiv ℝ (Vi k) x (e i)) Ω := fun k i ↦
    (((hpart_cont i k).mul (hpart_cont k i)).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hint_sq : ∀ i k : Fin n,
      IntegrableOn (fun x ↦ (fderiv ℝ (Vi i) x (e k)) ^ 2) Ω := fun i k ↦
    (((hpart_cont i k).pow 2).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
      subset_closure
  have hvol_F : ∫ x in Ω, divVec F x =
      (∫ x in Ω, (divVec V x) ^ 2) -
        ∑ k : Fin n, ∑ i : Fin n,
          ∫ x in Ω, fderiv ℝ (Vi i) x (e k) * fderiv ℝ (Vi k) x (e i) := by
    simp_rw [hdivF]
    rw [integral_sub hint_div2 (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hint_prod k i)]
    congr 1
    rw [integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hint_prod k i]
    exact Finset.sum_congr rfl fun k _ ↦ integral_finsetSum Finset.univ fun i _ ↦ hint_prod k i
  have hgrad_sum : ∑ i : Fin n, ∫ x in Ω, ‖gradient (Vi i) x‖ ^ 2 =
      ∑ i : Fin n, ∑ k : Fin n, ∫ x in Ω, (fderiv ℝ (Vi i) x (e k)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_sq i k]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : ⟪gradient (Vi i) x, e k⟫_ℝ = fderiv ℝ (Vi i) x (e k) := by
      simp [gradient]
    have h2 : gradient (Vi i) x k = ⟪gradient (Vi i) x, e k⟫_ℝ := by
      dsimp only [e]
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul]
      simp
    rw [Real.norm_eq_abs, sq_abs, h2, h1]
  have hcurl_sum : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ k : Fin n,
      ∫ x in Ω, (fderiv ℝ (Vi i) x (e k) - fderiv ℝ (Vi k) x (e i)) ^ 2 =
      (∑ i : Fin n, ∑ k : Fin n, ∫ x in Ω, (fderiv ℝ (Vi i) x (e k)) ^ 2) -
        ∑ k : Fin n, ∑ i : Fin n,
          ∫ x in Ω, fderiv ℝ (Vi i) x (e k) * fderiv ℝ (Vi k) x (e i) := by
    have hterm : ∀ i k : Fin n,
        ∫ x in Ω, (fderiv ℝ (Vi i) x (e k) - fderiv ℝ (Vi k) x (e i)) ^ 2 =
          (∫ x in Ω, (fderiv ℝ (Vi i) x (e k)) ^ 2) -
          2 * (∫ x in Ω, fderiv ℝ (Vi i) x (e k) * fderiv ℝ (Vi k) x (e i)) +
          (∫ x in Ω, (fderiv ℝ (Vi k) x (e i)) ^ 2) := fun i k ↦ by
      have hexp : (fun x ↦ (fderiv ℝ (Vi i) x (e k) - fderiv ℝ (Vi k) x (e i)) ^ 2) =
          fun x ↦ ((fderiv ℝ (Vi i) x (e k)) ^ 2 -
            2 * (fderiv ℝ (Vi i) x (e k) * fderiv ℝ (Vi k) x (e i))) +
            (fderiv ℝ (Vi k) x (e i)) ^ 2 := funext fun x ↦ by ring
      have h12 : IntegrableOn (fun x ↦ (fderiv ℝ (Vi i) x (e k)) ^ 2 -
            2 * (fderiv ℝ (Vi i) x (e k) * fderiv ℝ (Vi k) x (e i))) Ω :=
        (hint_sq i k).sub ((hint_prod k i).const_mul 2)
      rw [hexp, integral_add h12 (hint_sq k i),
        integral_sub (hint_sq i k) ((hint_prod k i).const_mul 2), integral_const_mul]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsw1 : ∑ i : Fin n, ∑ k : Fin n, ∫ x in Ω, (fderiv ℝ (Vi k) x (e i)) ^ 2 =
        ∑ i : Fin n, ∑ k : Fin n, ∫ x in Ω, (fderiv ℝ (Vi i) x (e k)) ^ 2 := Finset.sum_comm
    have hsw2 : ∑ i : Fin n, ∑ k : Fin n,
        ∫ x in Ω, fderiv ℝ (Vi i) x (e k) * fderiv ℝ (Vi k) x (e i) =
        ∑ k : Fin n, ∑ i : Fin n,
          ∫ x in Ω, fderiv ℝ (Vi i) x (e k) * fderiv ℝ (Vi k) x (e i) := Finset.sum_comm
    rw [hsw1, hsw2]; ring
  rw [hvol_F, hsurf_eq] at hgg
  rw [hgrad_sum, hcurl_sum]
  linarith

private theorem continuous_eq_zero_frontier_of_ae_surfaceMeasure {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    (hae : g =ᵐ[surfaceMeasure Ω] 0) :
    ∀ x ∈ frontier Ω, g x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < |g x₀| := abs_pos.mpr hne
  have hopen : IsOpen {x | |g x₀| / 2 < |g x|} := isOpen_lt continuous_const hg.abs
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀
    (by change |g x₀| / 2 < |g x₀|; linarith)
  have hzero_ball : surfaceMeasure Ω (Metric.ball x₀ r) = 0 := by
    have hsub : Metric.ball x₀ r ⊆ {x | g x ≠ 0} := fun x hx h0 ↦ by
      have := hr_sub hx; simp [h0] at this; linarith
    exact measure_mono_null hsub (ae_iff.mp hae)
  exact (surfaceMeasure_ball_pos hn hΩ hx₀ hr).ne' hzero_ball

/-- Helper: weak-to-classical conversion for a smooth compactly supported tangential Hodge
eigenfunction `Ψ`: tangentiality on `∂Ω`, componentwise Laplacian PDE `-ΔΨ_i = μ Ψ_i` on
`closure Ω`, classical linear Hodge BC `⟨(D Ψ)(∇ρ) + (D(∇ρ))(Ψ), w⟩ = 0` for tangent `w`,
nonnegativity `0 ≤ μ`, and `μ = 0 → divVec Ψ = 0` on `closure Ω`. -/
private theorem classical_hodge_eigenfun_of_weak {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x) (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {U : HodgeTanVec hn hΩ hρ_cd}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨ_cs : HasCompactSupport Ψ)
    (hUΨ : (hodgeTanValueL hn hΩ hρ_cd U : _ → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set _)] Ψ)
    (hUnorm : ‖hodgeTanValueL hn hΩ hρ_cd U‖ = 1)
    {μ : ℝ}
    (hweak : ∀ W : HodgeTanVec hn hΩ hρ_cd,
      hodgeForm hn hΩ ρ U.val.ofLp W.val.ofLp =
        μ * ⟪hodgeTanValueL hn hΩ hρ_cd U, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ) :
    (∀ x ∈ frontier (Ω : Set _), ⟪Ψ x, gradient ρ x⟫_ℝ = 0) ∧
    (∀ i : Fin n, ∀ x ∈ closure (Ω : Set _),
      Laplacian.laplacian (fun y ↦ Ψ y i) x = -μ * Ψ x i) ∧
    (∀ x ∈ frontier (Ω : Set _), ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪w, gradient ρ x⟫_ℝ = 0 →
        ⟪fderiv ℝ Ψ x (gradient ρ x) + fderiv ℝ (gradient ρ) x (Ψ x), w⟫_ℝ = 0) ∧
    (0 ≤ μ) ∧
    (μ = 0 → ∀ x ∈ closure (Ω : Set _), divVec Ψ x = 0) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ i
  have hΨi_cd : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ Ψ x i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hΨ_cd
  have hΨi_cs : ∀ i : Fin n, HasCompactSupport (fun x ↦ Ψ x i) := fun i ↦
    hΨ_cs.comp_left (map_zero (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  have hUi_val : ∀ i : Fin n, (W1p.value (U.val.ofLp i) : _ → ℝ) =ᵐ[volume.restrict SΩ]
      fun x ↦ Ψ x i := fun i ↦ by
    rw [← vecLpCoordL_hodgeTanValueL hn hΩ hρ_cd i U]
    filter_upwards [vecLpCoordL_ae Ω i (hodgeTanValueL hn hΩ hρ_cd U), hUΨ] with x h1 h2
    rw [h1, h2]
  have hUi_grad : ∀ i : Fin n, (W1p.gradient (U.val.ofLp i) : _ → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict SΩ] gradient (fun y ↦ Ψ y i) := fun i ↦ by
    let φi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
      TestFunction.mk (fun x ↦ Ψ x i) (hΨi_cd i) (hΨi_cs i) (subset_univ _)
    have heq : U.val.ofLp i =
        W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φi) :=
      W1p.ext_value (Lp.ext ((hUi_val i).trans
        (W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) φi).symm))
    rw [heq]
    refine (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    exact ae_restrict_of_ae (ae_of_ae_restrict_top_hodge (gradientTestFunctionLp_apply_ae 2 φi))
  have hUi_tr : ∀ i : Fin n, (smoothDomainTrace hn hΩ (U.val.ofLp i) : _ → ℝ)
      =ᵐ[surfaceMeasure SΩ] fun x ↦ Ψ x i := fun i ↦
    smoothDomainTrace_ae_eq_of_continuousOn hn hΩ (hΨi_cd i).continuous.continuousOn (hUi_val i)
  have hgrad_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hΨ_tan : ∀ x ∈ frontier SΩ, ⟪Ψ x, gradient ρ x⟫_ℝ = 0 := by
    refine continuous_eq_zero_frontier_of_ae_surfaceMeasure hn hΩ
      (hΨ_cd.continuous.inner hgrad_cd.continuous) ?_
    have htan := (isTanVec_iff hn hΩ ρ U.val.ofLp).mp U.isTan
    filter_upwards [htan, ae_all_iff.mpr hUi_tr] with x h1 htr
    change ⟪Ψ x, gradient ρ x⟫_ℝ = 0
    have hsum : ⟪Ψ x, gradient ρ x⟫_ℝ =
        ∑ i : Fin n, ⟪gradient ρ x, e i⟫_ℝ * Ψ x i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [e]
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul]
      simp [RCLike.inner_apply, mul_comm]
    rw [hsum]
    have hrew : ∑ i : Fin n, ⟪gradient ρ x, e i⟫_ℝ * Ψ x i =
        ∑ i : Fin n, ⟪gradient ρ x, e i⟫_ℝ * smoothDomainTrace hn hΩ (U.val.ofLp i) x :=
      Finset.sum_congr rfl fun i _ ↦ by rw [htr i]
    rw [hrew, h1]
  have hlift_W : ∀ (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ W → HasCompactSupport W →
      (∀ x ∈ frontier SΩ, ⟪W x, gradient ρ x⟫_ℝ = 0) →
      (∑ i : Fin n, ∫ x in SΩ, ⟪gradient (fun y ↦ Ψ y i) x, gradient (fun y ↦ W y i) x⟫_ℝ) -
        (∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ⟪fderiv ℝ (gradient ρ) x (e j), e i⟫_ℝ * Ψ x j * W x i ∂(surfaceMeasure SΩ)) =
      μ * ∑ i : Fin n, ∫ x in SΩ, Ψ x i * W x i := by
    intro W hW_cd hW_cs hW_tan
    let φW : Fin n → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := fun i ↦
      TestFunction.mk (fun x ↦ W x i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hW_cd)
        (hW_cs.comp_left (map_zero (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)))
        (subset_univ _)
    let wW : Fin n → W1p volume Ω 2 := fun i ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φW i))
    have hwW_val : ∀ i, (W1p.value (wW i) : _ → ℝ) =ᵐ[volume.restrict SΩ] fun x ↦ W x i := fun i ↦
      W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) (φW i)
    have hwW_grad : ∀ i, (W1p.gradient (wW i) : _ → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict SΩ] gradient (fun y ↦ W y i) := fun i ↦ by
      refine (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans ?_
      rw [W1p.gradient_ofTestFunctionₗ]
      exact ae_restrict_of_ae
        (ae_of_ae_restrict_top_hodge (gradientTestFunctionLp_apply_ae 2 (φW i)))
    have hwW_tr : ∀ i, (smoothDomainTrace hn hΩ (wW i) : _ → ℝ) =ᵐ[surfaceMeasure SΩ]
        fun x ↦ W x i := fun i ↦
      smoothDomainTrace_ae_eq_of_continuousOn hn hΩ
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
          hW_cd.continuous).continuousOn (hwW_val i)
    have hwW_tan : IsTanVec hn hΩ ρ (WithLp.toLp 2 wW).ofLp := by
      rw [isTanVec_iff]
      filter_upwards [ae_surfaceMeasure_frontier SΩ, ae_all_iff.mpr hwW_tr] with x hx htr
      have hsum : ∑ i : Fin n, ⟪gradient ρ x, e i⟫_ℝ * smoothDomainTrace hn hΩ (wW i) x =
          ⟪W x, gradient ρ x⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [htr i]
        dsimp only [e]
        rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul]
        simp [RCLike.inner_apply, mul_comm]
      rw [hsum, hW_tan x hx]
    have hw := hweak ⟨WithLp.toLp 2 wW, hwW_tan⟩
    rw [hodgeForm_def, vecLp_inner_eq_sum_coord] at hw
    simp only [vecLpCoordL_hodgeTanValueL] at hw
    have hL1 : ∑ i : Fin n, ∫ x in SΩ, ⟪W1p.gradient (U.val.ofLp i) x, W1p.gradient (wW i) x⟫_ℝ =
        ∑ i : Fin n, ∫ x in SΩ, ⟪gradient (fun y ↦ Ψ y i) x, gradient (fun y ↦ W y i) x⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ integral_congr_ae <|
        (hUi_grad i).mp ((hwW_grad i).mono fun x h2 h1 ↦ by dsimp only; rw [h1, h2])
    have hL2 : ∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (e j), e i⟫_ℝ *
          smoothDomainTrace hn hΩ (U.val.ofLp j) x * smoothDomainTrace hn hΩ (wW i) x
          ∂(surfaceMeasure SΩ) =
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ⟪fderiv ℝ (gradient ρ) x (e j), e i⟫_ℝ * Ψ x j * W x i ∂(surfaceMeasure SΩ) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ integral_congr_ae <|
        (hUi_tr j).mp ((hwW_tr i).mono fun x h2 h1 ↦ by dsimp only; rw [h1, h2])
    have hR : ∑ i : Fin n, ∫ x in SΩ, W1p.value (U.val.ofLp i) x * W1p.value (wW i) x =
        ∑ i : Fin n, ∫ x in SΩ, Ψ x i * W x i :=
      Finset.sum_congr rfl fun i _ ↦ integral_congr_ae <|
        (hUi_val i).mp ((hwW_val i).mono fun x h2 h1 ↦ by dsimp only; rw [h1, h2])
    change (∑ i : Fin n, ∫ x in SΩ, ⟪W1p.gradient (U.val.ofLp i) x, W1p.gradient (wW i) x⟫_ℝ) -
        (∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ⟪fderiv ℝ (gradient ρ) x (e j), e i⟫_ℝ *
            smoothDomainTrace hn hΩ (U.val.ofLp j) x * smoothDomainTrace hn hΩ (wW i) x
            ∂(surfaceMeasure SΩ)) =
      μ * ∑ i : Fin n, ∫ x in SΩ, W1p.value (U.val.ofLp i) x * W1p.value (wW i) x at hw
    rw [hL1, hL2, hR] at hw
    exact hw
  have hlap : ∀ i : Fin n, ∀ x ∈ closure SΩ,
      Laplacian.laplacian (fun y ↦ Ψ y i) x = -μ * Ψ x i := by
    intro i
    have hlap_cont : Continuous (Laplacian.laplacian (fun y ↦ Ψ y i)) :=
      ((hΨi_cd i).of_le (by simp)).continuous_laplacian
    have hzero_ae : (fun x ↦ Laplacian.laplacian (fun y ↦ Ψ y i) x + μ * Ψ x i)
        =ᵐ[volume.restrict SΩ] 0 := by
      have hloc : LocallyIntegrableOn
          (fun x ↦ Laplacian.laplacian (fun y ↦ Ψ y i) x + μ * Ψ x i) SΩ :=
        (hlap_cont.add
          (continuous_const.mul (hΨi_cd i).continuous)).continuousOn.locallyIntegrableOn
          Ω.isOpen.measurableSet
      have hvan := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
        fun ψ hψ_cd hψ_cs hψ_sub ↦ by
          let W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ψ x • e i
          have hW_cd : ContDiff ℝ ∞ W := hψ_cd.smul contDiff_const
          have hW_cs : HasCompactSupport W := hψ_cs.smul_right
          have hW_fr0 : ∀ x ∈ frontier SΩ, ψ x = 0 := fun x hx ↦
            image_eq_zero_of_notMem_tsupport fun hm ↦ hx.2 (Ω.isOpen.interior_eq.symm ▸ hψ_sub hm)
          have hW_tan : ∀ x ∈ frontier SΩ, ⟪W x, gradient ρ x⟫_ℝ = 0 := fun x hx ↦ by
            simp [W, hW_fr0 x hx]
          have hw := hlift_W W hW_cd hW_cs hW_tan
          have hW_coord : ∀ k x, W x k = if k = i then ψ x else 0 := fun k x ↦ by
            simp [W, e, EuclideanSpace.basisFun_apply]
          have hL1_eq : ∑ k : Fin n, ∫ x in SΩ,
              ⟪gradient (fun y ↦ Ψ y k) x, gradient (fun y ↦ W y k) x⟫_ℝ =
              ∫ x in SΩ, ⟪gradient (fun y ↦ Ψ y i) x, gradient ψ x⟫_ℝ := by
            rw [Finset.sum_eq_single i]
            · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              have : (fun y ↦ W y i) = ψ := funext fun y ↦ by simp [hW_coord]
              rw [this]
            · intro k _ hki
              have : (fun y ↦ W y k) = fun _ ↦ (0 : ℝ) :=
                funext fun y ↦ by simp [hW_coord, hki]
              rw [this]; simp
            · intro h; exact absurd (Finset.mem_univ i) h
          have hL2_eq : ∑ k : Fin n, ∑ j : Fin n,
              ∫ x, ⟪fderiv ℝ (gradient ρ) x (e j), e k⟫_ℝ * Ψ x j * W x k
                ∂(surfaceMeasure SΩ) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦
              integral_eq_zero_of_ae <| (ae_surfaceMeasure_frontier SΩ).mono fun x hx ↦ by
                have hWx : W x k = 0 := by rw [hW_coord]; split_ifs <;> simp [hW_fr0 x hx]
                simp [hWx]
          have hR_eq : ∑ k : Fin n, ∫ x in SΩ, Ψ x k * W x k = ∫ x in SΩ, Ψ x i * ψ x := by
            rw [Finset.sum_eq_single i]
            · refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp [hW_coord])
            · intro k _ hki; simp [hW_coord, hki]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hL1_eq, hL2_eq, sub_zero, hR_eq] at hw
          have hgreen := greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
            ((hΨi_cd i).of_le (by simp)) (hψ_cd.of_le (by simp))
          have hbd0 : ∫ x, ψ x * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ
              ∂(surfaceMeasure SΩ) = 0 :=
            integral_eq_zero_of_ae <| (ae_surfaceMeasure_frontier SΩ).mono fun x hx ↦ by
              simp [hW_fr0 x hx]
          rw [hbd0, sub_zero] at hgreen
          have hint_tot : ∫ x, ψ x • (Laplacian.laplacian (fun y ↦ Ψ y i) x + μ * Ψ x i) =
              ∫ x in SΩ, ψ x * (Laplacian.laplacian (fun y ↦ Ψ y i) x + μ * Ψ x i) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
              have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_sub hm)
              simp [h0]).symm
          have ha : IntegrableOn (fun x ↦ Laplacian.laplacian (fun y ↦ Ψ y i) x * ψ x) SΩ :=
            ((hlap_cont.mul hψ_cd.continuous).continuousOn.integrableOn_compact
              hΩ.isCompact_closure).mono_set subset_closure
          have hb : IntegrableOn (fun x ↦ μ * (Ψ x i * ψ x)) SΩ :=
            ((continuous_const.mul
              ((hΨi_cd i).continuous.mul hψ_cd.continuous)).continuousOn.integrableOn_compact
              hΩ.isCompact_closure).mono_set subset_closure
          rw [hint_tot]
          have hsplit : (∫ x in SΩ, ψ x * (Laplacian.laplacian (fun y ↦ Ψ y i) x + μ * Ψ x i)) =
              (∫ x in SΩ, Laplacian.laplacian (fun y ↦ Ψ y i) x * ψ x) +
              μ * (∫ x in SΩ, Ψ x i * ψ x) := by
            rw [← integral_const_mul, ← integral_add ha hb]
            exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
          rw [hsplit, hgreen, hw, neg_add_cancel]
      rwa [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    have hΩ_eq : EqOn (Laplacian.laplacian (fun y ↦ Ψ y i)) (fun x ↦ -μ * Ψ x i) SΩ :=
      Measure.eqOn_open_of_ae_eq
        (hzero_ae.mono fun x hx ↦ by
          have hx' : Laplacian.laplacian (fun y ↦ Ψ y i) x + μ * Ψ x i = 0 := hx
          linarith)
        Ω.isOpen hlap_cont.continuousOn (continuous_const.mul (hΨi_cd i).continuous).continuousOn
    exact closure_minimal hΩ_eq
      (isClosed_eq hlap_cont (continuous_const.mul (hΨi_cd i).continuous))
  have hbc : ∀ x ∈ frontier SΩ, ∀ w : EuclideanSpace ℝ (Fin n), ⟪w, gradient ρ x⟫_ℝ = 0 →
      ⟪fderiv ℝ Ψ x (gradient ρ x) + fderiv ℝ (gradient ρ) x (Ψ x), w⟫_ℝ = 0 := by
    intro x₀ hx₀ w hw
    let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ fderiv ℝ Ψ x (gradient ρ x) + fderiv ℝ (gradient ρ) x (Ψ x)
    let wt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ w - ⟪w, gradient ρ x⟫_ℝ • gradient ρ x
    have hwt_cd : ContDiff ℝ ∞ wt :=
      contDiff_const.sub ((contDiff_const.inner ℝ hgrad_cd).smul hgrad_cd)
    have hB_cont : Continuous B :=
      ((hΨ_cd.continuous_fderiv (by simp)).clm_apply hgrad_cd.continuous).add
        ((hgrad_cd.continuous_fderiv (by simp)).clm_apply hΨ_cd.continuous)
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪B x, wt x⟫_ℝ
    have hg_cont : Continuous g := hB_cont.inner hwt_cd.continuous
    have hg_x0 : g x₀ = ⟪B x₀, w⟫_ℝ := by
      dsimp only [g, wt]; rw [hw, zero_smul, sub_zero]
    rw [← hg_x0]
    by_contra hne
    set sgn : ℝ := if 0 < g x₀ then 1 else -1
    have hsgn_pos : 0 < sgn * g x₀ := by
      by_cases h : 0 < g x₀
      · simp [sgn, h]
      · have hlt : g x₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hne
        simp [sgn, h, hlt]
    set c : ℝ := (sgn * g x₀) / 2
    have hc_pos : 0 < c := half_pos hsgn_pos
    have hopen : IsOpen {x | c < sgn * g x} :=
      isOpen_lt continuous_const (continuous_const.mul hg_cont)
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀
      (by change c < sgn * g x₀; simp only [c]; linarith)
    let bump : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    let W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ bump x • wt x
    have hW_cd : ContDiff ℝ ∞ W := bump.contDiff.smul hwt_cd
    have hW_cs : HasCompactSupport W := bump.hasCompactSupport.smul_right
    have hW_tan : ∀ x ∈ frontier SΩ, ⟪W x, gradient ρ x⟫_ℝ = 0 := fun x hx ↦ by
      dsimp only [W, wt]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hρ_norm x hx, one_pow, mul_one, sub_self, mul_zero]
    have hwW := hlift_W W hW_cd hW_cs hW_tan
    have hgreen_sum : ∑ i : Fin n, ∫ x in SΩ,
        ⟪gradient (fun y ↦ Ψ y i) x, gradient (fun y ↦ W y i) x⟫_ℝ =
        μ * (∑ i : Fin n, ∫ x in SΩ, Ψ x i * W x i) -
          ∑ i : Fin n, ∫ x, W x i * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ
            ∂(surfaceMeasure SΩ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgi := greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
        ((hΨi_cd i).of_le (by simp))
        (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hW_cd).of_le
          (by simp))
      change ∫ x in SΩ, Laplacian.laplacian (fun y ↦ Ψ y i) x * W x i =
        (-∫ x in SΩ, ⟪gradient (fun y ↦ Ψ y i) x, gradient (fun y ↦ W y i) x⟫_ℝ) -
          ∫ x, W x i * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ ∂(surfaceMeasure SΩ) at hgi
      have hlap_int : ∫ x in SΩ, Laplacian.laplacian (fun y ↦ Ψ y i) x * W x i =
          -(μ * ∫ x in SΩ, Ψ x i * W x i) := by
        rw [← neg_mul, ← integral_const_mul]
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
        rw [hlap i x (subset_closure hx)]; ring
      linarith
    have hsurf_zero : ∫ x, bump x * g x ∂(surfaceMeasure SΩ) = 0 := by
      have hint1 : ∀ i : Fin n, Integrable (fun x ↦
          W x i * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ) (surfaceMeasure SΩ) := fun i ↦
        integrable_surfaceMeasure_of_continuous hn hΩ <|
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
            hW_cd.continuous).mul <|
            ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
              ((hΨi_cd i).continuous_fderiv (by simp))).inner hgrad_cd.continuous
      have hint2 : ∀ i j : Fin n, Integrable (fun x ↦
          ⟪fderiv ℝ (gradient ρ) x (e j), e i⟫_ℝ * Ψ x j * W x i) (surfaceMeasure SΩ) := fun i j ↦
        integrable_surfaceMeasure_of_continuous hn hΩ <|
          ((((ContinuousLinearMap.apply ℝ _ (e j)).continuous.comp
            (hgrad_cd.continuous_fderiv (by simp))).inner continuous_const).mul
            (hΨi_cd j).continuous).mul
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
              hW_cd.continuous)
      have hsum_zero : (∑ i : Fin n, ∫ x, W x i * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ
            ∂(surfaceMeasure SΩ)) +
          (∑ i : Fin n, ∑ j : Fin n,
            ∫ x, ⟪fderiv ℝ (gradient ρ) x (e j), e i⟫_ℝ * Ψ x j * W x i
              ∂(surfaceMeasure SΩ)) = 0 := by linarith
      rw [← hsum_zero]
      simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint2 _ j]
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hint1 i,
        ← integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint2 i j]
      rw [← integral_add (integrable_finsetSum Finset.univ fun i _ ↦ hint1 i)
        (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint2 i j)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hpart1 : ⟪fderiv ℝ Ψ x (gradient ρ x), W x⟫_ℝ =
          ∑ i : Fin n, W x i * ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hproj : HasFDerivAt (fun y ↦ Ψ y i)
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ Ψ x)) x :=
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x
            (hΨ_cd.differentiable (by simp) x).hasFDerivAt
        have hgr : ⟪gradient (fun y ↦ Ψ y i) x, gradient ρ x⟫_ℝ =
            fderiv ℝ (fun y ↦ Ψ y i) x (gradient ρ x) := by simp [gradient]
        rw [hgr, hproj.fderiv]
        simp [RCLike.inner_apply]
      have hpart2 : ⟪fderiv ℝ (gradient ρ) x (Ψ x), W x⟫_ℝ =
          ∑ i : Fin n, ∑ j : Fin n, ⟪fderiv ℝ (gradient ρ) x (e j), e i⟫_ℝ * Ψ x j * W x i := by
        have hdecomp : Ψ x = ∑ j : Fin n, Ψ x j • e j := by
          ext k; simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
        have hWdec : W x = ∑ i : Fin n, W x i • e i := by
          ext k; simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
        conv_lhs => rw [hdecomp, hWdec]
        rw [map_sum, sum_inner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      change bump x * ⟪B x, wt x⟫_ℝ = _
      have hBW : bump x * ⟪B x, wt x⟫_ℝ = ⟪B x, W x⟫_ℝ := by
        dsimp only [W]; rw [real_inner_smul_right]
      rw [hBW, show B x = fderiv ℝ Ψ x (gradient ρ x) + fderiv ℝ (gradient ρ) x (Ψ x) from rfl,
        inner_add_left, hpart1, hpart2]
    have hsurf_s_zero : ∫ x, bump x * (sgn * g x) ∂(surfaceMeasure SΩ) = 0 := by
      have : (fun x ↦ bump x * (sgn * g x)) = fun x ↦ sgn * (bump x * g x) :=
        funext fun x ↦ by ring
      rw [this, integral_const_mul, hsurf_zero, mul_zero]
    have hfin_surf : IsFiniteMeasure (surfaceMeasure SΩ) := isFiniteMeasure_surfaceMeasure hn hΩ
    have hint_pos : Integrable (fun x ↦ bump x * (sgn * g x)) (surfaceMeasure SΩ) :=
      integrable_surfaceMeasure_of_continuous hn hΩ
        (bump.continuous.mul (continuous_const.mul hg_cont))
    have hnonneg : ∀ x, 0 ≤ bump x * (sgn * g x) := fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ r
      · exact mul_nonneg bump.nonneg (hc_pos.trans (hr_sub hx)).le
      · have h0 : bump x = 0 := bump.zero_of_le_dist (by rwa [Metric.mem_ball, not_lt] at hx)
        simp [h0]
    have hlower : ∫ x in Metric.ball x₀ (r / 2), c ∂(surfaceMeasure SΩ) ≤
        ∫ x, bump x * (sgn * g x) ∂(surfaceMeasure SΩ) :=
      (setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne) hint_pos.integrableOn
        Metric.isOpen_ball.measurableSet fun x hx ↦ by
          rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
          exact (hr_sub (Metric.ball_subset_ball (half_le_self hr.le) hx)).le).trans
        (setIntegral_le_integral hint_pos (Eventually.of_forall hnonneg))
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hsurf_s_zero] at hlower
    have hpos_m : 0 < (surfaceMeasure SΩ (Metric.ball x₀ (r / 2))).toReal :=
      ENNReal.toReal_pos (surfaceMeasure_ball_pos hn hΩ hx₀ (half_pos hr)).ne'
        (measure_lt_top _ _).ne
    linarith [mul_pos hpos_m hc_pos]
  have hμ_gaff : μ = (∫ x in SΩ, (divVec Ψ x) ^ 2) +
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ k : Fin n,
        ∫ x in SΩ, (fderiv ℝ (fun y ↦ Ψ y i) x (e k) - fderiv ℝ (fun y ↦ Ψ y k) x (e i)) ^ 2 := by
    have h1 := hlift_W Ψ hΨ_cd hΨ_cs hΨ_tan
    have hnorm_sum : ∑ i : Fin n, ∫ x in SΩ, Ψ x i * Ψ x i = 1 := by
      have hsq : ⟪hodgeTanValueL hn hΩ hρ_cd U, hodgeTanValueL hn hΩ hρ_cd U⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hUnorm, one_pow]
      rw [← hsq, vecLp_inner_eq_sum_coord]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [vecLpCoordL_hodgeTanValueL]
      exact integral_congr_ae <| (hUi_val i).mono fun x hx ↦ by dsimp only; rw [hx]
    have hgrad_self : ∀ i : Fin n,
        ∫ x in SΩ, ⟪gradient (fun y ↦ Ψ y i) x, gradient (fun y ↦ Ψ y i) x⟫_ℝ =
          ∫ x in SΩ, ‖gradient (fun y ↦ Ψ y i) x‖ ^ 2 := fun i ↦
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq])
    simp_rw [hgrad_self] at h1
    rw [hnorm_sum, mul_one] at h1
    rw [← h1]
    exact gaffney_identity_smooth_tangential hn hΩ hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
      (hΨ_cd.of_le (by simp)) hΨ_tan
  have hdiv_nn : 0 ≤ ∫ x in SΩ, (divVec Ψ x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hcurl_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ k : Fin n,
      ∫ x in SΩ, (fderiv ℝ (fun y ↦ Ψ y i) x (e k) - fderiv ℝ (fun y ↦ Ψ y k) x (e i)) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  refine ⟨hΨ_tan, hlap, hbc, by linarith, fun hμ0 ↦ ?_⟩
  have hint0 : ∫ x in SΩ, (divVec Ψ x) ^ 2 = 0 := by linarith
  have hdiv_cont : Continuous (divVec Ψ) := continuous_divVec (hΨ_cd.of_le (by simp))
  have hint_on : IntegrableOn (fun x ↦ (divVec Ψ x) ^ 2) SΩ :=
    ((hdiv_cont.pow 2).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
      subset_closure
  have hae0 : (fun x ↦ (divVec Ψ x) ^ 2) =ᵐ[volume.restrict SΩ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_on).mp hint0
  have hΩ0 : EqOn (divVec Ψ) (fun _ ↦ (0 : ℝ)) SΩ :=
    Measure.eqOn_open_of_ae_eq (hae0.mono fun x hx ↦ sq_eq_zero_iff.mp hx)
      Ω.isOpen hdiv_cont.continuousOn continuousOn_const
  exact closure_minimal hΩ0 (isClosed_eq hdiv_cont continuous_const)

/-! ### Section 2: Complete Tangential Hodge Eigenbasis and Trace Summability -/

/-- Complete spectral eigenbasis of the tangential Hodge Laplacian `-Δ₁` on a smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`) with global smooth defining function `ρ`. -/
structure HodgeEigenbasis {n : ℕ} (hn : 2 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) where
  /-- Index set of orthonormal vector eigenfunctions in `L²(Ω; ℝⁿ)`. -/
  idx : Set (Lp (EuclideanSpace ℝ (Fin n)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  /-- Orthonormal Hilbert basis of `L²(Ω; ℝⁿ)` consisting of tangential Hodge eigenfunctions. -/
  basis : HilbertBasis idx ℝ (Lp (EuclideanSpace ℝ (Fin n)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  /-- Nonnegative Hodge eigenvalues `μ_j ≥ 0`. -/
  eigval : idx → ℝ
  /-- Smooth compactly supported global `C^∞(ℝⁿ; ℝⁿ)` representatives `Ψ_j`. -/
  eigfun : idx → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Finite harmonic kernel `{j | μ_j = 0}`. -/
  kerSet : Finset idx
  /-- Strict positive spectral gap `μ₁ > 0` on the orthogonal complement of `kerSet`. -/
  gap : ℝ
  gap_pos : 0 < gap
  eigval_nonneg : ∀ j, 0 ≤ eigval j
  mem_kerSet_iff : ∀ j, j ∈ kerSet ↔ eigval j = 0
  gap_le : ∀ j, j ∉ kerSet → gap ≤ eigval j
  eigfun_contDiff : ∀ j, ContDiff ℝ ∞ (eigfun j)
  eigfun_compactSupport : ∀ j, HasCompactSupport (eigfun j)
  eigfun_ae : ∀ j, (basis j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] eigfun j
  eigfun_tan : ∀ j, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
    ⟪eigfun j x, gradient ρ x⟫_ℝ = 0
  eigfun_laplacian : ∀ j (i : Fin n), ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
    Laplacian.laplacian (fun y ↦ eigfun j y i) x = -(eigval j) * eigfun j x i
  eigfun_hodge_bc : ∀ j, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
    ∀ w : EuclideanSpace ℝ (Fin n), ⟪w, gradient ρ x⟫_ℝ = 0 →
      ⟪fderiv ℝ (eigfun j) x (gradient ρ x) + fderiv ℝ (gradient ρ) x (eigfun j x), w⟫_ℝ = 0
  eigfun_divVec_zero : ∀ j, eigval j = 0 →
    ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), divVec (eigfun j) x = 0
  /-- Constant `C_r ≥ 0` in the polynomial `C^r(ℝⁿ; ℝⁿ)` eigenfunction bound. -/
  polyBoundC : ℕ → ℝ
  /-- Polynomial exponent `d_r` in the `C^r(ℝⁿ; ℝⁿ)` eigenfunction bound. -/
  polyBoundDeg : ℕ → ℕ
  polyBoundC_nonneg : ∀ r, 0 ≤ polyBoundC r
  eigfun_iteratedFDeriv_le : ∀ (r : ℕ) (j : idx) (x : EuclideanSpace ℝ (Fin n)),
    ‖iteratedFDeriv ℝ r (eigfun j) x‖ ≤ polyBoundC r * (1 + eigval j) ^ (polyBoundDeg r)
  /-- Trace-class summability exponent `N` with `∑_j (1 + μ_j)^{-N} < ∞`. -/
  traceOrder : ℕ
  summable_inv_pow : Summable (fun j : idx ↦ (1 + eigval j)⁻¹ ^ traceOrder)

private theorem summable_inv_pow_hodge_spectral {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x) (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {M : ℝ} (hM_ge : 1 ≤ M) (hM : IsCoercive (hodgeShiftedForm hn hΩ hρ_cd M))
    {s : Set (Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    (b : HilbertBasis s ℝ (Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (μ : s → ℝ) (hμ_nn : ∀ j, 0 ≤ μ j)
    (Ψ : s → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΨ_cont : ∀ j, Continuous (Ψ j))
    (hΨ_ae : ∀ j, (b j : _ → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] Ψ j)
    (hres_eig : ∀ j, hodgeResolventOp hn hΩ hρ_cd hM (b j) = (M + μ j)⁻¹ • b j) :
    Summable (fun j : s ↦ (1 + μ j)⁻¹ ^ (2 * (n / 4 + 1))) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let K : ℕ := n / 4 + 1
  have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < 2 * (2 * K) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨Rm, hRm⟩ := exists_hodgeIterResolvent hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hM K
  obtain ⟨E, hres, _⟩ := exists_smoothDomainSeeleyExtension hn hΩ
  let Sr : Fin n → Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict SΩ) →L[ℝ]
      C₀(EuclideanSpace ℝ (Fin n), ℝ) := fun r ↦
    (Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk).comp
      ((E (2 * K)).comp ((PiLp.proj 2 (fun _ : Fin n ↦ Wkp volume Ω 2 (2 * K)) r).comp Rm))
  have hpow : ∀ j : s, ((hodgeResolventOp hn hΩ hρ_cd hM) ^ K) (b j) =
      (M + μ j)⁻¹ ^ K • b j := fun j ↦ by
    clear hRm Rm Sr
    induction K with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ih, map_smul, hres_eig j, smul_smul, ← pow_succ]
  have hSr_eig : ∀ (r : Fin n) (j : s), ∀ x ∈ SΩ,
      Sr r (b j) x = (M + μ j)⁻¹ ^ K * Ψ j x r := fun r j ↦ by
    have hae : (Sr r (b j) : _ → ℝ) =ᵐ[volume.restrict SΩ]
        fun x ↦ (M + μ j)⁻¹ ^ K * Ψ j x r := by
      have h1 := ae_restrict_of_ae (μ := volume) (s := SΩ)
        (Wkp.value_ae_eq_toZeroAtInfty hk (E (2 * K) ((Rm (b j)).ofLp r)))
      have h2 := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) (2 * K) (E (2 * K) ((Rm (b j)).ofLp r))
      rw [hres (2 * K) ((Rm (b j)).ofLp r), hRm r (b j), hpow j, map_smul] at h2
      filter_upwards [h1, h2, Lp.coeFn_smul ((M + μ j)⁻¹ ^ K) (vecLpCoordL Ω r (b j)),
        vecLpCoordL_ae Ω r (b j), hΨ_ae j] with x hx1 hx2 hsm hco hψ
      dsimp only [Sr]
      simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply]
      rw [← hx1, ← hx2, hsm, Pi.smul_apply, smul_eq_mul, hco, hψ]
    exact Measure.eqOn_open_of_ae_eq hae Ω.isOpen (Sr r (b j)).continuous.continuousOn
      (continuous_const.mul
        ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
          (hΨ_cont j))).continuousOn
  have hpt_bessel : ∀ (F : Finset s), ∀ x ∈ SΩ,
      ∑ j ∈ F, ((M + μ j)⁻¹ ^ K) ^ 2 * ‖Ψ j x‖ ^ 2 ≤ ∑ r : Fin n, ‖Sr r‖ ^ 2 := by
    intro F x hxΩ
    have hcoord : ∀ r : Fin n,
        ∑ j ∈ F, ((M + μ j)⁻¹ ^ K * Ψ j x r) ^ 2 ≤ ‖Sr r‖ ^ 2 := fun r ↦ by
      let evPt : C₀(EuclideanSpace ℝ (Fin n), ℝ) →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun f ↦ f x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          1 fun f ↦ by
            rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact f.toBCF.norm_coe_le_norm x
      let Kx : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict SΩ) :=
        (InnerProductSpace.toDual ℝ _).symm (evPt.comp (Sr r))
      have hKx_norm : ‖Kx‖ ≤ ‖Sr r‖ := by
        rw [LinearIsometryEquiv.norm_map]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ ?_
        change |Sr r h x| ≤ ‖Sr r‖ * ‖h‖
        rw [← Real.norm_eq_abs]
        calc ‖Sr r h x‖ ≤ ‖Sr r h‖ := by
              rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
              exact (Sr r h).toBCF.norm_coe_le_norm x
          _ ≤ ‖Sr r‖ * ‖h‖ := (Sr r).le_opNorm h
      have hKx_in : ∀ j : s, ⟪Kx, b j⟫_ℝ = (M + μ j)⁻¹ ^ K * Ψ j x r := fun j ↦ by
        have h1 : ⟪Kx, b j⟫_ℝ = (evPt.comp (Sr r)) (b j) := InnerProductSpace.toDual_symm_apply
        rw [h1]; exact hSr_eig r j x hxΩ
      have hle : ∑ j ∈ F, ⟪Kx, b j⟫_ℝ * ⟪b j, Kx⟫_ℝ ≤ ⟪Kx, Kx⟫_ℝ :=
        sum_le_hasSum F (fun j _ ↦ by rw [real_inner_comm Kx (b j)]; exact mul_self_nonneg _)
          (b.hasSum_inner_mul_inner Kx Kx)
      have hlhs : ∑ j ∈ F, ((M + μ j)⁻¹ ^ K * Ψ j x r) ^ 2 =
          ∑ j ∈ F, ⟪Kx, b j⟫_ℝ * ⟪b j, Kx⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm Kx (b j), hKx_in j, sq]
      rw [hlhs]
      refine hle.trans ?_
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hKx_norm 2
    calc ∑ j ∈ F, ((M + μ j)⁻¹ ^ K) ^ 2 * ‖Ψ j x‖ ^ 2
        = ∑ r : Fin n, ∑ j ∈ F, ((M + μ j)⁻¹ ^ K * Ψ j x r) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, mul_pow]
      _ ≤ ∑ r : Fin n, ‖Sr r‖ ^ 2 := Finset.sum_le_sum fun r _ ↦ hcoord r
  have hs_M : Summable (fun j : s ↦ (M + μ j)⁻¹ ^ (2 * K)) := by
    refine summable_of_sum_le (fun j ↦ by have := hμ_nn j; positivity)
      (c := volume.real SΩ * ∑ r : Fin n, ‖Sr r‖ ^ 2) fun F ↦ ?_
    have hψ_int : ∀ j : s, ∫ x in SΩ, ‖Ψ j x‖ ^ 2 = 1 := fun j ↦ by
      have h1 : ⟪b j, b j⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
      rw [← h1, L2.inner_def]
      exact integral_congr_ae <| (hΨ_ae j).mono fun x hx ↦ by
        dsimp only; rw [hx, real_inner_self_eq_norm_sq]
    have hint_t : ∀ j : s, IntegrableOn (fun x ↦ ((M + μ j)⁻¹ ^ K) ^ 2 * ‖Ψ j x‖ ^ 2) SΩ :=
      fun j ↦ ((continuous_const.mul ((hΨ_cont j).norm.pow 2)).continuousOn.integrableOn_compact
        hΩ.isCompact_closure).mono_set subset_closure
    have hlhs : ∑ j ∈ F, (M + μ j)⁻¹ ^ (2 * K) =
        ∫ x in SΩ, ∑ j ∈ F, ((M + μ j)⁻¹ ^ K) ^ 2 * ‖Ψ j x‖ ^ 2 := by
      rw [integral_finsetSum F fun j _ ↦ hint_t j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hψ_int j, mul_one, ← pow_mul, mul_comm K 2]
    rw [hlhs]
    calc ∫ x in SΩ, ∑ j ∈ F, ((M + μ j)⁻¹ ^ K) ^ 2 * ‖Ψ j x‖ ^ 2
        ≤ ∫ _ in SΩ, ∑ r : Fin n, ‖Sr r‖ ^ 2 :=
          setIntegral_mono_on (integrable_finsetSum F fun j _ ↦ hint_t j)
            (integrableOn_const hΩ.isBounded.measure_lt_top.ne) Ω.isOpen.measurableSet
            fun x hx ↦ hpt_bessel F x hx
      _ = volume.real SΩ * ∑ r : Fin n, ‖Sr r‖ ^ 2 := by rw [setIntegral_const, smul_eq_mul]
  refine Summable.of_nonneg_of_le (fun j ↦ by have := hμ_nn j; positivity) (fun j ↦ ?_)
    (hs_M.mul_left (M ^ (2 * K)))
  have h1 : M + μ j ≤ M * (1 + μ j) := by nlinarith [hμ_nn j]
  have h2 : (M * (1 + μ j))⁻¹ ≤ (M + μ j)⁻¹ := inv_anti₀ (by linarith [hμ_nn j]) h1
  have h3 : (1 + μ j)⁻¹ ≤ M * (M + μ j)⁻¹ := by
    rw [mul_inv] at h2
    have hMpos : 0 < M := by linarith
    have := mul_le_mul_of_nonneg_left h2 hMpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at this
  calc (1 + μ j)⁻¹ ^ (2 * K)
      ≤ (M * (M + μ j)⁻¹) ^ (2 * K) := pow_le_pow_left₀ (by have := hμ_nn j; positivity) h3 _
    _ = M ^ (2 * K) * (M + μ j)⁻¹ ^ (2 * K) := mul_pow _ _ _

/-- **Existence of a complete tangential Hodge eigenbasis** on any smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`) with global smooth defining function `ρ`. -/
theorem exists_hodgeEigenbasis {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x) (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    Nonempty (HodgeEigenbasis hn Ω hΩ ρ) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  obtain ⟨M, hM_ge, hM⟩ := exists_hodgeCoerciveShift hn hΩ hρ_cd
  obtain ⟨s, b, kappa, u, hb_coe, hkappa_pos, -, hJu, hBu, -⟩ :=
    hM.exists_hilbertBasis_forall_apply_eq_smul_inner
      (isCompactOperator_hodgeTanValueL hn hΩ hρ_cd)
      (denseRange_hodgeTanValueL hn hΩ hρ_cd)
      (hodgeShiftedForm_symm hn hΩ hρ_cd M)
  have hval_u : ∀ j : s, hodgeTanValueL hn hΩ hρ_cd (u j) = b j := fun j ↦ by
    rw [hb_coe]; exact hJu j
  let μ : s → ℝ := fun j ↦ kappa j - M
  have hMμ : ∀ j : s, M + μ j = kappa j := fun j ↦ by dsimp only [μ]; ring
  have hweak_eig : ∀ (j : s) (W : HodgeTanVec hn hΩ hρ_cd),
      hodgeForm hn hΩ ρ (u j).val.ofLp W.val.ofLp =
        μ j * ⟪hodgeTanValueL hn hΩ hρ_cd (u j), hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ := fun j W ↦ by
    have h1 := hBu j W
    rw [hodgeShiftedForm_apply] at h1
    dsimp only [μ]; linarith
  have hres_eig : ∀ j : s, hodgeResolventOp hn hΩ hρ_cd hM (b j) = (M + μ j)⁻¹ • b j := fun j ↦ by
    have hu_res : (kappa j)⁻¹ • u j = hodgeResolventMap hn hΩ hρ_cd hM (b j) := by
      refine eq_hodgeResolventMap_of_weak hn hΩ hρ_cd hM fun W ↦ ?_
      rw [map_smul, smul_apply, hBu j W, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (hkappa_pos j).ne', one_mul, hval_u j]
    rw [hodgeResolventOp_apply, ← hu_res, map_smul, hval_u j, hMμ j]
  choose Rm hRm using exists_hodgeIterResolvent hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hM
  let rmBound : ℕ → ℝ := fun q ↦
    ∑ i : Fin n, ‖(PiLp.proj 2 (fun _ : Fin n ↦ Wkp volume Ω 2 (2 * q)) i).comp (Rm q)‖
  have hrmBound_nn : ∀ q : ℕ, 0 ≤ rmBound q := fun q ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨Csob, hCsob_nn, hglob⟩ := exists_globalCompactSmooth_sobolev_bounds hn hΩ
  have hlift_coord : ∀ (j : s) (i : Fin n) (m : ℕ),
      ∃ wm : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m,
        (Wkp.value m wm : _ → ℝ) =ᵐ[volume.restrict SΩ] vecLpCoordL Ω i (b j) ∧
        ‖wm‖ ≤ rmBound ((m + 1) / 2) * (kappa j) ^ ((m + 1) / 2) := by
    intro j i m
    let q : ℕ := (m + 1) / 2
    have hpow : ((hodgeResolventOp hn hΩ hρ_cd hM) ^ q) (b j) = (kappa j)⁻¹ ^ q • b j := by
      clear hRm Rm rmBound hrmBound_nn
      induction q with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ih, map_smul, hres_eig j, hMμ j, smul_smul, ← pow_succ]
    let w2q : Wkp volume Ω 2 (2 * q) := (kappa j) ^ q • (Rm q (b j)).ofLp i
    have hval_w2q : Wkp.value (2 * q) w2q = vecLpCoordL Ω i (b j) := by
      dsimp only [w2q]
      rw [Wkp.value_smul, hRm q i (b j), hpow, map_smul, smul_smul, ← mul_pow,
        mul_inv_cancel₀ (hkappa_pos j).ne', one_pow, one_smul]
    have hnorm_w2q : ‖w2q‖ ≤ rmBound q * (kappa j) ^ q := by
      dsimp only [w2q]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hkappa_pos j).le _)]
      let Ri := (PiLp.proj 2 (fun _ : Fin n ↦ Wkp volume Ω 2 (2 * q)) i).comp (Rm q)
      have hRi_le : ‖Ri‖ ≤ rmBound q :=
        Finset.single_le_sum
          (f := fun k : Fin n ↦
            ‖(PiLp.proj 2 (fun _ : Fin n ↦ Wkp volume Ω 2 (2 * q)) k).comp (Rm q)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hcoord_le : ‖(Rm q (b j)).ofLp i‖ ≤ rmBound q * ‖b j‖ :=
        (Ri.le_opNorm (b j)).trans (mul_le_mul_of_nonneg_right hRi_le (norm_nonneg _))
      calc (kappa j) ^ q * ‖(Rm q (b j)).ofLp i‖
          ≤ (kappa j) ^ q * (rmBound q * ‖b j‖) :=
            mul_le_mul_of_nonneg_left hcoord_le (pow_nonneg (hkappa_pos j).le _)
        _ = rmBound q * (kappa j) ^ q := by rw [b.orthonormal.1 j, mul_one]; ring
    have hlower : ∀ (k : ℕ) (_ : m ≤ k) (z : Wkp volume Ω 2 k),
        ∃ wm : Wkp volume Ω 2 m, Wkp.value m wm = Wkp.value k z ∧ ‖wm‖ ≤ ‖z‖ := by
      intro k
      induction k with
      | zero => intro hk z; obtain rfl : m = 0 := Nat.le_zero.mp hk; exact ⟨z, rfl, le_rfl⟩
      | succ k ih =>
        intro hk z
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact ⟨z, rfl, le_rfl⟩
        · obtain ⟨wm, hv, hn'⟩ := ih (Nat.le_of_lt_succ hlt) (Wkp.lowerOrder k z)
          exact ⟨wm, hv.trans (Wkp.value_succ k z).symm, hn'.trans (Wkp.norm_lowerOrder_le k z)⟩
    obtain ⟨wm, hwm_val, hwm_norm⟩ := hlower (2 * q) (by omega) w2q
    exact ⟨wm, by rw [hwm_val, hval_w2q], hwm_norm.trans hnorm_w2q⟩
  choose wm hwm_ae hwm_norm using hlift_coord
  choose ψ hψ_cd hψ_cs hψ_ae hψ_bd using fun (j : s) (i : Fin n) ↦
    hglob (vecLpCoordL Ω i (b j)) (wm j i) (hwm_ae j i)
  let Ψ : s → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun j x ↦ WithLp.toLp 2 (fun i ↦ ψ j i x)
  have hΨ_cd : ∀ j : s, ContDiff ℝ ∞ (Ψ j) := fun j ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ hψ_cd j i)
  have hΨ_cs : ∀ j : s, HasCompactSupport (Ψ j) := fun j ↦ by
    have hK : IsCompact (⋃ i : Fin n, tsupport (ψ j i)) :=
      isCompact_iUnion fun i ↦ hψ_cs j i
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
    by_contra hnot
    rw [mem_iUnion] at hnot; push Not at hnot
    apply hx
    apply WithLp.ofLp_injective 2; funext i
    change ψ j i x = 0
    exact image_eq_zero_of_notMem_tsupport (hnot i)
  have hΨ_ae : ∀ j : s, (b j : _ → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict SΩ] Ψ j :=
    fun j ↦ by
      filter_upwards [ae_all_iff.mpr (fun i ↦ vecLpCoordL_ae Ω i (b j)),
        ae_all_iff.mpr (fun i ↦ hψ_ae j i)] with x hc hψx
      apply WithLp.ofLp_injective 2; funext i
      exact (hc i).symm.trans (hψx i)
  have hclass : ∀ j : s,
      (∀ x ∈ frontier SΩ, ⟪Ψ j x, gradient ρ x⟫_ℝ = 0) ∧
      (∀ i : Fin n, ∀ x ∈ closure SΩ, Laplacian.laplacian (fun y ↦ Ψ j y i) x = -μ j * Ψ j x i) ∧
      (∀ x ∈ frontier SΩ, ∀ w : EuclideanSpace ℝ (Fin n), ⟪w, gradient ρ x⟫_ℝ = 0 →
        ⟪fderiv ℝ (Ψ j) x (gradient ρ x) + fderiv ℝ (gradient ρ) x (Ψ j x), w⟫_ℝ = 0) ∧
      (0 ≤ μ j) ∧
      (μ j = 0 → ∀ x ∈ closure SΩ, divVec (Ψ j) x = 0) := fun j ↦
    classical_hodge_eigenfun_of_weak hn hΩ hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
      (hΨ_cd j) (hΨ_cs j) (by rw [hval_u j]; exact hΨ_ae j)
      (by rw [hval_u j]; exact b.orthonormal.1 j) (hweak_eig j)
  have hμ_nn : ∀ j : s, 0 ≤ μ j := fun j ↦ (hclass j).2.2.2.1
  have htrace : Summable (fun j : s ↦ (1 + μ j)⁻¹ ^ (2 * (n / 4 + 1))) :=
    summable_inv_pow_hodge_spectral hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hM_ge hM b μ hμ_nn
      Ψ (fun j ↦ (hΨ_cd j).continuous) hΨ_ae hres_eig
  have hfin_lt1 : Set.Finite {j : s | μ j < 1} := by
    have hlim : Tendsto (fun j : s ↦ (1 + μ j)⁻¹ ^ (2 * (n / 4 + 1))) cofinite (𝓝 0) :=
      htrace.tendsto_cofinite_zero
    have hev := hlim.eventually
      (gt_mem_nhds (show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * (n / 4 + 1)) by positivity))
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset fun j hj ↦ ?_
    have hlt : μ j < 1 := hj
    simp only [mem_ofPred_eq, not_lt]
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by linarith [hμ_nn j]) (by linarith : 1 + μ j ≤ 2)) _
  have hfin_zero : Set.Finite {j : s | μ j = 0} :=
    hfin_lt1.subset fun j hj ↦ by rw [mem_ofPred_eq] at hj ⊢; linarith
  let kerSet : Finset s := hfin_zero.toFinset
  have hmem_ker : ∀ j : s, j ∈ kerSet ↔ μ j = 0 := fun j ↦ by simp [kerSet]
  have hfin_pos : Set.Finite {j : s | 0 < μ j ∧ μ j < 1} :=
    hfin_lt1.subset fun j hj ↦ hj.2
  let posSmall : Finset s := hfin_pos.toFinset
  let gap : ℝ := if hne : posSmall.Nonempty then posSmall.inf' hne μ else 1
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro j hj; exact (hfin_pos.mem_toFinset.mp hj).1
    · norm_num
  have hgap_le : ∀ j : s, j ∉ kerSet → gap ≤ μ j := by
    intro j hj
    have hpos : 0 < μ j := lt_of_le_of_ne (hμ_nn j) (Ne.symm (mt (hmem_ker j).mpr hj))
    dsimp only [gap]
    split_ifs with hne
    · by_cases hlt1 : μ j < 1
      · exact Finset.inf'_le μ (hfin_pos.mem_toFinset.mpr ⟨hpos, hlt1⟩)
      · obtain ⟨j₀, hj₀⟩ := hne
        have hj0_lt : μ j₀ < 1 := (hfin_pos.mem_toFinset.mp hj₀).2
        exact (Finset.inf'_le μ hj₀).trans (hj0_lt.le.trans (not_lt.mp hlt1))
    · by_contra hlt
      push Not at hlt
      exact hne ⟨j, hfin_pos.mem_toFinset.mpr ⟨hpos, hlt⟩⟩
  let deg : ℕ → ℕ := fun r ↦ ((n / 2 + 1 + r) + 1) / 2
  let polyC : ℕ → ℝ := fun r ↦ (n : ℝ) * Csob r * rmBound (deg r) * M ^ (deg r)
  have hΨ_bd : ∀ (r : ℕ) (j : s) (x : EuclideanSpace ℝ (Fin n)),
      ‖iteratedFDeriv ℝ r (Ψ j) x‖ ≤ polyC r * (1 + μ j) ^ (deg r) := by
    intro r j x
    have hΨ_sum : Ψ j = fun y ↦ ∑ i : Fin n, ψ j i y • EuclideanSpace.basisFun (Fin n) ℝ i :=
      funext fun y ↦ by
        ext k; simp [Ψ, EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hterm_cd : ∀ i : Fin n,
        ContDiff ℝ r (fun y ↦ ψ j i y • EuclideanSpace.basisFun (Fin n) ℝ i) := fun i ↦
      ((hψ_cd j i).of_le (by simp)).smul contDiff_const
    have hifd_sum : iteratedFDeriv ℝ r (Ψ j) x =
        ∑ i : Fin n, iteratedFDeriv ℝ r
          (fun y ↦ ψ j i y • EuclideanSpace.basisFun (Fin n) ℝ i) x := by
      rw [hΨ_sum]
      simpa [Finset.sum_apply] using
        congrFun (iteratedFDeriv_sum (u := Finset.univ) (fun i _ ↦ hterm_cd i)) x
    rw [hifd_sum]
    have hterm_le : ∀ i : Fin n,
        ‖iteratedFDeriv ℝ r (fun y ↦ ψ j i y • EuclideanSpace.basisFun (Fin n) ℝ i) x‖ ≤
          ‖iteratedFDeriv ℝ r (ψ j i) x‖ := fun i ↦ by
      let Li : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i)
      have hcomp : (fun y ↦ ψ j i y • EuclideanSpace.basisFun (Fin n) ℝ i) = Li ∘ (ψ j i) :=
        funext fun y ↦ by simp [Li]
      rw [hcomp, Li.iteratedFDeriv_comp_left ((hψ_cd j i).of_le (by simp)).contDiffAt le_rfl]
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      have hLi_norm : ‖Li‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
        simp only [Li, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          norm_smul, one_mul, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i, mul_one, le_rfl]
      simpa [one_mul] using mul_le_mul_of_nonneg_right hLi_norm (norm_nonneg _)
    have hκ_le : kappa j ≤ M * (1 + μ j) := by rw [← hMμ j]; nlinarith [hμ_nn j]
    calc ‖∑ i : Fin n, iteratedFDeriv ℝ r
            (fun y ↦ ψ j i y • EuclideanSpace.basisFun (Fin n) ℝ i) x‖
        ≤ ∑ i : Fin n, ‖iteratedFDeriv ℝ r
            (fun y ↦ ψ j i y • EuclideanSpace.basisFun (Fin n) ℝ i) x‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ‖iteratedFDeriv ℝ r (ψ j i) x‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ ≤ ∑ _ : Fin n, (Csob r * (rmBound (deg r) * (M * (1 + μ j)) ^ (deg r))) :=
          Finset.sum_le_sum fun i _ ↦ (hψ_bd j i r x).trans <|
            mul_le_mul_of_nonneg_left
              ((hwm_norm j i ((n / 2 + 1) + r)).trans
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (hkappa_pos j).le hκ_le _) (hrmBound_nn _)))
              (hCsob_nn r)
      _ = polyC r * (1 + μ j) ^ (deg r) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_pow, polyC]
          ring
  exact ⟨{
    idx := s, basis := b, eigval := μ, eigfun := Ψ, kerSet := kerSet,
    gap := gap, gap_pos := hgap_pos, eigval_nonneg := hμ_nn, mem_kerSet_iff := hmem_ker,
    gap_le := hgap_le, eigfun_contDiff := hΨ_cd, eigfun_compactSupport := hΨ_cs,
    eigfun_ae := hΨ_ae, eigfun_tan := fun j ↦ (hclass j).1,
    eigfun_laplacian := fun j ↦ (hclass j).2.1,
    eigfun_hodge_bc := fun j ↦ (hclass j).2.2.1,
    eigfun_divVec_zero := fun j ↦ (hclass j).2.2.2.2,
    polyBoundC := polyC, polyBoundDeg := deg,
    polyBoundC_nonneg := fun r ↦ by
      have := hCsob_nn r; have := hrmBound_nn (deg r); positivity,
    eigfun_iteratedFDeriv_le := hΨ_bd,
    traceOrder := 2 * (n / 4 + 1), summable_inv_pow := htrace
  }⟩

namespace HodgeEigenbasis

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (H : HodgeEigenbasis hn Ω hΩ ρ)

@[simp]
theorem eigval_eq_zero_iff (j : H.idx) : H.eigval j = 0 ↔ j ∈ H.kerSet :=
  (H.mem_kerSet_iff j).symm

theorem eigfun_inner_self (j : H.idx) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪H.eigfun j x, H.eigfun j x⟫_ℝ = 1 := by
  have h1 : ∫ x in (Ω : Set _), ⟪H.eigfun j x, H.eigfun j x⟫_ℝ = ⟪H.basis j, H.basis j⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [H.eigfun_ae j] with x hx; rw [hx]
  rw [h1, real_inner_self_eq_norm_sq, H.basis.orthonormal.1 j, one_pow]

theorem eigfun_inner_ne {i j : H.idx} (hij : i ≠ j) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪H.eigfun i x, H.eigfun j x⟫_ℝ = 0 := by
  have h1 : ∫ x in (Ω : Set _), ⟪H.eigfun i x, H.eigfun j x⟫_ℝ = ⟪H.basis i, H.basis j⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [H.eigfun_ae i, H.eigfun_ae j] with x h1 h2; rw [h1, h2]
  rw [h1]; exact H.basis.orthonormal.2 hij

/-- For every polynomial degree `d : ℕ` and every `t > 0`, the weighted Hodge spectral series
`∑_j (1 + μ_j)^d exp(-μ_j t)` is summable. -/
theorem summable_poly_exp (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun j : H.idx ↦ (1 + H.eigval j) ^ d * Real.exp (-(H.eigval j) * t)) := by
  let M : ℕ := d + H.traceOrder
  let K : ℝ := ((Nat.factorial M : ℝ) / t ^ M) * Real.exp t
  refine Summable.of_nonneg_of_le (fun j ↦ by have := H.eigval_nonneg j; positivity) (fun j ↦ ?_)
    (H.summable_inv_pow.mul_left K)
  have h1 : 0 < 1 + H.eigval j := by linarith [H.eigval_nonneg j]
  have heq : (1 + H.eigval j) ^ d * Real.exp (-(H.eigval j) * t) =
      ((1 + H.eigval j) ^ M * Real.exp (-(H.eigval j) * t)) *
        (1 + H.eigval j)⁻¹ ^ H.traceOrder := by
    dsimp only [M]; rw [pow_add, inv_pow]; field_simp [h1.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (NeumannEigenbasis.pow_mul_exp_neg_le M ht (H.eigval_nonneg j)) (by positivity)

end HodgeEigenbasis

end TauCeti.PDE
