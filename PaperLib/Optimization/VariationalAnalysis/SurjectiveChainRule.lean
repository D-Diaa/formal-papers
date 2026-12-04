/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Surjective Nonsmooth Chain Rules and Lipschitz-Jacobian Taylor Bounds

Reusable variational calculus for compositions with strictly differentiable or $C^1$ surjective
maps on real Hilbert and finite-dimensional inner product spaces, together with quantitative
quadratic Taylor error estimates over arbitrary `RCLike` scalar fields:

1. **Lipschitz-Jacobian quadratic Taylor error bounds (`RCLike 𝕜`)**:
   `VariationalAnalysis.norm_sub_add_fderiv_le_half_mul_sq_on` and
   `VariationalAnalysis.norm_sub_add_fderiv_le_half_mul_sq`.
2. **Product-projection lifting and limiting-to-Clarke inclusion**:
   `VariationalAnalysis.innerLimitingSubdiff_subset_clarkeGradSubdiff` and
   `VariationalAnalysis.mem_innerLimitingSubdiff_fst_prodLp`.
3. **Surjective strict-Fréchet and $C^1$ nonsmooth chain rules**:
   `VariationalAnalysis.clarkeGradSubdiff_comp_subset_of_hasStrictFDerivAt`,
   `VariationalAnalysis.innerLimitingSubdiff_comp_eq_of_hasStrictFDerivAt_surjective`,
   `VariationalAnalysis.clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt_surjective`,
   `VariationalAnalysis.innerLimitingSubdiff_comp_eq_of_contDiffAt_surjective`, and
   `VariationalAnalysis.clarkeGradSubdiff_comp_eq_of_contDiffAt_surjective`.
4. **Non-vacuity and sharpness witnesses**:
   `VariationalAnalysis.exists_surjective_strictFDeriv_chain_witness`,
   `VariationalAnalysis.exists_nonSurjective_strictFDeriv_chain_strict_of_orthonormal`,
   `VariationalAnalysis.exists_nonSurjective_strictFDeriv_chain_strict_innerProduct`, and
   `VariationalAnalysis.exists_nonSurjective_strictFDeriv_chain_strict`.

## Main declarations

- `VariationalAnalysis.norm_sub_add_fderiv_le_half_mul_sq_on`,
  `VariationalAnalysis.norm_sub_add_fderiv_le_half_mul_sq`.
- `VariationalAnalysis.innerLimitingSubdiff_subset_clarkeGradSubdiff`,
  `VariationalAnalysis.mem_innerLimitingSubdiff_fst_prodLp`.
- `VariationalAnalysis.clarkeGradSubdiff_comp_subset_of_hasStrictFDerivAt`,
  `VariationalAnalysis.innerLimitingSubdiff_comp_eq_of_hasStrictFDerivAt_surjective`,
  `VariationalAnalysis.clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt_surjective`,
  `VariationalAnalysis.innerLimitingSubdiff_comp_eq_of_contDiffAt_surjective`,
  `VariationalAnalysis.clarkeGradSubdiff_comp_eq_of_contDiffAt_surjective`.
- `VariationalAnalysis.exists_surjective_strictFDeriv_chain_witness`,
  `VariationalAnalysis.exists_nonSurjective_strictFDeriv_chain_strict_of_orthonormal`,
  `VariationalAnalysis.exists_nonSurjective_strictFDeriv_chain_strict_innerProduct`,
  `VariationalAnalysis.exists_nonSurjective_strictFDeriv_chain_strict`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Lipschitz-Jacobian Quadratic Taylor Error Bound -/

section QuadraticTaylor

private theorem norm_sub_add_fderiv_le_half_mul_sq_segment {𝕜 : Type*} [RCLike 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {Φ : E → F} {Φ' : E → E →L[𝕜] F} {LΦ : ℝ}
    (hL : 0 ≤ LΦ) {x y : E}
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt Φ (Φ' (x + (t : 𝕜) • (y - x))) (x + (t : 𝕜) • (y - x)))
    (hLip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Φ' (x + (t : 𝕜) • (y - x)) - Φ' x‖ ≤ LΦ * ‖(t : 𝕜) • (y - x)‖) :
    ‖Φ y - (Φ x + Φ' x (y - x))‖ ≤ (LΦ / 2) * ‖y - x‖ ^ 2 := by
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have _ : IsScalarTower ℝ 𝕜 E := ⟨fun r c z ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ : Module ℝ F := Module.compHom F (algebraMap ℝ 𝕜)
  have _ : IsScalarTower ℝ 𝕜 F := ⟨fun r c z ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  let v : E := y - x
  let γ : ℝ → E := fun t ↦ x + (t : 𝕜) • v
  have hofReal : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s : 𝕜)) (1 : 𝕜) t := fun t ↦ by
    simpa using (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.hasDerivAt (x := t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hofReal t).smul_const v).const_add x
  let φ : ℝ → F := fun t ↦ Φ (γ t) - (Φ x + (t : 𝕜) • Φ' x v)
  let φ' : ℝ → F := fun t ↦ (Φ' (γ t) - Φ' x) v
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have h1 := ((hΦ t ht).restrictScalars ℝ).comp_hasDerivAt t (hγ_deriv t)
    have h2 : HasDerivAt (fun s : ℝ ↦ Φ x + (s : 𝕜) • Φ' x v) (Φ' x v) t := by
      simpa using ((hofReal t).smul_const (Φ' x v)).const_add (Φ x)
    refine (h1.sub h2).congr_deriv ?_
    change Φ' (x + (t : 𝕜) • (y - x)) v - Φ' x v = (Φ' (γ t) - Φ' x) v
    simp only [sub_apply, γ, v]
  let B : ℝ → ℝ := fun t ↦ (LΦ / 2) * ‖v‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ LΦ * ‖v‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert ht2.const_mul ((LΦ / 2) * ‖v‖ ^ 2) using 1
    dsimp only [B']; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := fun t ht ↦ by
    have hlip_t : ‖Φ' (γ t) - Φ' x‖ ≤ LΦ * (t * ‖v‖) := by
      have h1 := hLip t (Set.Ico_subset_Icc_self ht)
      rwa [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht.1] at h1
    calc ‖φ' t‖ = ‖(Φ' (γ t) - Φ' x) v‖ := rfl
      _ ≤ ‖Φ' (γ t) - Φ' x‖ * ‖v‖ := (Φ' (γ t) - Φ' x).le_opNorm v
      _ ≤ (LΦ * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg v)
      _ = B' t := by dsimp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, γ, B]) hB hbound (Set.right_mem_Icc.2 zero_le_one)
  have _ := hL
  simpa [φ, γ, v, B] using hres

/-- **Lipschitz-Jacobian quadratic Taylor error bound on a convex set**: if `Φ : E → F` has
Fréchet derivative `Φ' z` at every `z ∈ Ω` (`Ω` convex) and `Φ'` is `LΦ`-Lipschitz on `Ω` with
`0 ≤ LΦ`, then `‖Φ y - (Φ x + Φ' x (y - x))‖ ≤ (LΦ / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ Ω`. -/
theorem norm_sub_add_fderiv_le_half_mul_sq_on {𝕜 : Type*} [RCLike 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {Ω : Set E} (hΩ : Convex ℝ Ω)
    {Φ : E → F} {Φ' : E → E →L[𝕜] F} {LΦ : ℝ}
    (hΦ : ∀ z ∈ Ω, HasFDerivAt Φ (Φ' z) z) (hL : 0 ≤ LΦ)
    (hLip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖Φ' y - Φ' z‖ ≤ LΦ * ‖y - z‖)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖Φ y - (Φ x + Φ' x (y - x))‖ ≤ (LΦ / 2) * ‖y - x‖ ^ 2 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + (t : 𝕜) • (y - x) ∈ Ω := fun t ht ↦ by
    rw [show (t : 𝕜) • (y - x) = t • (y - x) from algebraMap_smul 𝕜 t (y - x),
      show x + t • (y - x) = (1 - t) • x + t • y by simp only [smul_sub, sub_smul, one_smul]; abel]
    exact hΩ hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
  refine norm_sub_add_fderiv_le_half_mul_sq_segment hL
    (fun t ht ↦ hΦ _ (hseg t ht))
    (fun t ht ↦ ?_)
  simpa only [add_sub_cancel_left] using hLip _ (hseg t ht) x hx

/-- **Global Lipschitz-Jacobian quadratic Taylor error bound**: if `Φ : E → F` has Fréchet
derivative `Φ' z` everywhere on `E` and `Φ'` is globally `LΦ`-Lipschitz with `0 ≤ LΦ`, then
`‖Φ y - (Φ x + Φ' x (y - x))‖ ≤ (LΦ / 2) * ‖y - x‖ ^ 2` for all `x, y : E`. -/
theorem norm_sub_add_fderiv_le_half_mul_sq {𝕜 : Type*} [RCLike 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {Φ : E → F} {Φ' : E → E →L[𝕜] F} {LΦ : ℝ}
    (hΦ : ∀ z : E, HasFDerivAt Φ (Φ' z) z) (hL : 0 ≤ LΦ)
    (hLip : ∀ y z : E, ‖Φ' y - Φ' z‖ ≤ LΦ * ‖y - z‖) (x y : E) :
    ‖Φ y - (Φ x + Φ' x (y - x))‖ ≤ (LΦ / 2) * ‖y - x‖ ^ 2 :=
  norm_sub_add_fderiv_le_half_mul_sq_segment hL
    (fun t _ ↦ hΦ _)
    (fun t _ ↦ by
      have h := hLip (x + (t : 𝕜) • (y - x)) x
      rwa [add_sub_cancel_left] at h)

end QuadraticTaylor

/-! ### Product Projection and Limiting-to-Clarke Inclusion -/

section InnerSubdiffProduct

/-- For any locally Lipschitz `f : H → ℝ` on a real inner product space, every primal limiting
subgradient lies in the Hilbert-space Clarke generalized gradient. -/
theorem innerLimitingSubdiff_subset_clarkeGradSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) :
    innerLimitingSubdiff (fun z ↦ (f z : EReal)) x ⊆ clarkeGradSubdiff f x := by
  intro g hg
  rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hg
  rcases hg with ⟨_, _, u, η, hmem, hu, _, hη⟩
  exact mem_clarkeGradSubdiff_iff.2 <|
    mem_clarkeSubdiff_of_tendsto hf hu
      (fun n ↦ frechetSubdiff_coe_subset_clarkeSubdiff f _ (hmem n)) hη

/-- Lifting primal limiting subgradients to the first factor of an `L²` product space
`WithLp 2 (H₂ × K)`: if `v ∈ innerLimitingSubdiff (fun z ↦ (c z : EReal)) y`, then
`WithLp.toLp 2 (v, (0 : K))` belongs to `innerLimitingSubdiff` of `p ↦ (c p.ofLp.1 : EReal)`
at `WithLp.toLp 2 (y, k₀)`. -/
theorem mem_innerLimitingSubdiff_fst_prodLp {H₂ K : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {c : H₂ → ℝ} {y v : H₂} {k₀ : K}
    (hv : v ∈ innerLimitingSubdiff (fun z ↦ (c z : EReal)) y) :
    WithLp.toLp 2 (v, (0 : K)) ∈
      innerLimitingSubdiff (fun p : WithLp 2 (H₂ × K) ↦ (c p.ofLp.1 : EReal))
        (WithLp.toLp 2 (y, k₀)) := by
  have hzero : (0 : K →L[ℝ] ℝ) ∈ limitingSubdiff (fun _ : K ↦ (0 : EReal)) k₀ :=
    frechetSubdiff_subset_limitingSubdiff _ k₀
      (zero_mem_frechetSubdiff_of_isLocalMin (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
        isLocalMin_const)
  have hprod : (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ H₂ K) +
        (0 : K →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ H₂ K) ∈
      limitingSubdiff (fun p : H₂ × K ↦ (c p.1 : EReal) + (0 : EReal)) (y, k₀) :=
    mem_limitingSubdiff_add_prod (mem_innerLimitingSubdiff_iff.1 hv) hzero
  simp only [ContinuousLinearMap.zero_comp, add_zero] at hprod
  let e : WithLp 2 (H₂ × K) ≃L[ℝ] H₂ × K := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ K
  have hcomp := (mem_limitingSubdiff_comp_continuousLinearEquiv
    (φ := fun p : H₂ × K ↦ (c p.1 : EReal)) e (x := WithLp.toLp 2 (y, k₀))).2 hprod
  have hlin : ((innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ H₂ K)).comp
      (e : WithLp 2 (H₂ × K) →L[ℝ] H₂ × K) = innerSL ℝ (WithLp.toLp 2 (v, (0 : K))) := by
    ext w
    simp [e, WithLp.prod_inner_apply]
  rw [hlin] at hcomp
  rw [mem_innerLimitingSubdiff_iff]
  simpa [e, Function.comp_def] using hcomp

end InnerSubdiffProduct

/-! ### Surjective Strict-Fréchet and $C^1$ Nonsmooth Chain Rules -/

section SurjectiveChainRule

private lemma limsup_add_coe_le {α : Type*} (ℱ : Filter α) (u : α → EReal) (r : ℝ) :
    Filter.limsup (fun a ↦ u a + (r : EReal)) ℱ ≤ Filter.limsup u ℱ + (r : EReal) := by
  by_cases htop : Filter.limsup u ℱ = ⊤
  · rw [htop, EReal.top_add_coe]
    exact le_top
  · refine EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_
    have hlt : Filter.limsup u ℱ < ((c - r : ℝ) : EReal) := by
      cases hlu : Filter.limsup u ℱ using EReal.rec with
      | bot => exact EReal.bot_lt_coe _
      | top => exact (htop hlu).elim
      | coe b =>
        rw [hlu, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hc
        rw [EReal.coe_lt_coe_iff]
        linarith
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with a ha
    have h1 : u a + (r : EReal) ≤ ((c - r : ℝ) : EReal) + (r : EReal) :=
      add_le_add_left ha.le (r : EReal)
    rwa [← EReal.coe_add, sub_add_cancel] at h1

private lemma limsup_comp_le_of_tendsto {α β : Type*} {ℱ : Filter α} {𝒢 : Filter β}
    {f : α → β} (hf : Tendsto f ℱ 𝒢) (u : β → EReal) :
    Filter.limsup (fun a ↦ u (f a)) ℱ ≤ Filter.limsup u 𝒢 := by
  by_cases htop : Filter.limsup u 𝒢 = ⊤
  · rw [htop]
    exact le_top
  · refine EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_
    have hlt : Filter.limsup u 𝒢 < (c : EReal) := by
      cases hlu : Filter.limsup u 𝒢 using EReal.rec with
      | bot => exact EReal.bot_lt_coe _
      | top => exact (htop hlu).elim
      | coe b =>
        rw [hlu, EReal.coe_lt_coe_iff] at hc
        rwa [EReal.coe_lt_coe_iff]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hf.eventually (Filter.eventually_lt_of_limsup_lt hlt)] with a ha
    exact ha.le

private lemma clarkeDirDeriv_comp_le_of_hasStrictFDerivAt
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {c : E₂ → ℝ} {F : E₁ → E₂} {L : E₁ →L[ℝ] E₂} {x : E₁}
    (hc : IsLocallyLipschitzAt c (F x)) (hF : HasStrictFDerivAt F L x) (v : E₁) :
    clarkeDirDeriv (c ∘ F) x v ≤ clarkeDirDeriv c (F x) (L v) := by
  rcases hc with ⟨K, hK0, U, hU, hLipU⟩
  have hLipAt : IsLocallyLipschitzWithAt K c (F x) := ⟨hK0, U, hU, hLipU⟩
  let ℱ : Filter (E₁ × ℝ) := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)
  have hbase : Tendsto (fun p : E₁ × ℝ ↦ p.1) ℱ (𝓝 x) := tendsto_fst
  have ht_pos : ∀ᶠ p : E₁ × ℝ in ℱ, 0 < p.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  have ht_zero : Tendsto (fun p : E₁ × ℝ ↦ p.2) ℱ (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hshift : Tendsto (fun p : E₁ × ℝ ↦ p.1 + p.2 • v) ℱ (𝓝 x) := by
    simpa using hbase.add (ht_zero.smul_const v)
  have hF_base : Tendsto (fun p : E₁ × ℝ ↦ F p.1) ℱ (𝓝 (F x)) :=
    hF.continuousAt.tendsto.comp hbase
  have hF_shift : Tendsto (fun p : E₁ × ℝ ↦ F (p.1 + p.2 • v)) ℱ (𝓝 (F x)) :=
    hF.continuousAt.tendsto.comp hshift
  have hF_lin : Tendsto (fun p : E₁ × ℝ ↦ F p.1 + p.2 • L v) ℱ (𝓝 (F x)) := by
    simpa using hF_base.add (ht_zero.smul_const (L v))
  have hmap : Tendsto (fun p : E₁ × ℝ ↦ (F p.1, p.2)) ℱ (𝓝 (F x) ×ˢ 𝓝[>] (0 : ℝ)) :=
    hF_base.prodMk tendsto_snd
  have hstep : ∀ ε : ℝ, 0 < ε →
      clarkeDirDeriv (c ∘ F) x v ≤
        clarkeDirDeriv c (F x) (L v) + ((K * ε * ‖v‖ : ℝ) : EReal) := by
    intro ε hε
    have ho : ∀ᶠ p : E₁ × ℝ in ℱ,
        ‖F (p.1 + p.2 • v) - F p.1 - p.2 • L v‖ ≤ ε * (p.2 * ‖v‖) := by
      have hpair : Tendsto (fun p : E₁ × ℝ ↦ (p.1 + p.2 • v, p.1)) ℱ (𝓝 (x, x)) := by
        rw [nhds_prod_eq]
        exact hshift.prodMk hbase
      filter_upwards [hpair.eventually (hF.isLittleO.bound hε), ht_pos] with p hp htp
      have hsub : (p.1 + p.2 • v) - p.1 = p.2 • v := add_sub_cancel_left _ _
      rw [hsub, map_smul, norm_smul, Real.norm_of_nonneg htp.le] at hp
      exact hp
    have hev : ∀ᶠ p : E₁ × ℝ in ℱ,
        ((((c ∘ F) (p.1 + p.2 • v) - (c ∘ F) p.1) / p.2 : ℝ) : EReal) ≤
          (((c (F p.1 + p.2 • L v) - c (F p.1)) / p.2 : ℝ) : EReal) +
            ((K * ε * ‖v‖ : ℝ) : EReal) := by
      filter_upwards [hF_shift.eventually hU, hF_lin.eventually hU, ho, ht_pos]
        with p hp1 hp2 hpo htp
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hlip_p : |c (F (p.1 + p.2 • v)) - c (F p.1 + p.2 • L v)| ≤
          K * ‖F (p.1 + p.2 • v) - F p.1 - p.2 • L v‖ := by
        have h1 := hLipU _ hp1 _ hp2
        rwa [sub_add_eq_sub_sub] at h1
      have herr : (c (F (p.1 + p.2 • v)) - c (F p.1 + p.2 • L v)) / p.2 ≤
          K * ε * ‖v‖ := by
        rw [div_le_iff₀ htp]
        calc c (F (p.1 + p.2 • v)) - c (F p.1 + p.2 • L v)
            ≤ |c (F (p.1 + p.2 • v)) - c (F p.1 + p.2 • L v)| := le_abs_self _
          _ ≤ K * ‖F (p.1 + p.2 • v) - F p.1 - p.2 • L v‖ := hlip_p
          _ ≤ K * (ε * (p.2 * ‖v‖)) := mul_le_mul_of_nonneg_left hpo hK0
          _ = K * ε * ‖v‖ * p.2 := by ring
      have hsplit : ((c ∘ F) (p.1 + p.2 • v) - (c ∘ F) p.1) / p.2 =
          (c (F p.1 + p.2 • L v) - c (F p.1)) / p.2 +
            (c (F (p.1 + p.2 • v)) - c (F p.1 + p.2 • L v)) / p.2 := by
        simp only [Function.comp_apply]; ring
      linarith
    rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
    calc Filter.limsup (fun p : E₁ × ℝ ↦
            ((((c ∘ F) (p.1 + p.2 • v) - (c ∘ F) p.1) / p.2 : ℝ) : EReal)) ℱ
        ≤ Filter.limsup (fun p : E₁ × ℝ ↦
            (((c (F p.1 + p.2 • L v) - c (F p.1)) / p.2 : ℝ) : EReal) +
              ((K * ε * ‖v‖ : ℝ) : EReal)) ℱ :=
          Filter.limsup_le_limsup hev
      _ ≤ Filter.limsup (fun p : E₁ × ℝ ↦
            (((c (F p.1 + p.2 • L v) - c (F p.1)) / p.2 : ℝ) : EReal)) ℱ +
              ((K * ε * ‖v‖ : ℝ) : EReal) :=
          limsup_add_coe_le ℱ _ _
      _ ≤ Filter.limsup (fun q : E₂ × ℝ ↦
            (((c (q.1 + q.2 • L v) - c q.1) / q.2 : ℝ) : EReal)) (𝓝 (F x) ×ˢ 𝓝[>] (0 : ℝ)) +
              ((K * ε * ‖v‖ : ℝ) : EReal) :=
          add_le_add (limsup_comp_le_of_tendsto hmap
            (fun q : E₂ × ℝ ↦ (((c (q.1 + q.2 • L v) - c q.1) / q.2 : ℝ) : EReal))) le_rfl
  by_cases hv : ‖v‖ = 0
  · have hv0 : v = 0 := norm_eq_zero.1 hv
    subst hv0
    have h1 := hstep 1 zero_lt_one
    rw [norm_zero, mul_zero, EReal.coe_zero, add_zero] at h1
    exact h1
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    by_cases hK : K = 0
    · have h1 := hstep 1 zero_lt_one
      simp only [hK, zero_mul, EReal.coe_zero, add_zero] at h1
      exact h1
    · have hK_pos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hK)
      set r : ℝ := (clarkeDirDeriv c (F x) (L v)).toReal
      have hr : clarkeDirDeriv c (F x) (L v) = (r : EReal) :=
        (hLipAt.coe_toReal_clarkeDirDeriv (L v)).symm
      rw [hr] at hstep ⊢
      refine EReal.le_of_forall_lt_iff_le.1 fun a ha ↦ ?_
      rw [EReal.coe_lt_coe_iff] at ha
      have hε : 0 < (a - r) / (K * ‖v‖) := by positivity
      have hs := hstep ((a - r) / (K * ‖v‖)) hε
      have hmul : K * ((a - r) / (K * ‖v‖)) * ‖v‖ = a - r := by
        field_simp [hK, hv]
      rw [hmul, ← EReal.coe_add] at hs
      have hra : r + (a - r) = a := by ring
      rw [hra] at hs
      exact hs

private lemma clarkeDirDeriv_congr_nhds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hfg : f =ᶠ[𝓝 x] g) (v : E) :
    clarkeDirDeriv f x v = clarkeDirDeriv g x v := by
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  refine Filter.limsup_congr ?_
  let ℱ : Filter (E × ℝ) := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)
  have hbase : Tendsto (fun p : E × ℝ ↦ p.1) ℱ (𝓝 x) := tendsto_fst
  have ht_zero : Tendsto (fun p : E × ℝ ↦ p.2) ℱ (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hshift : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) ℱ (𝓝 x) := by
    simpa using hbase.add (ht_zero.smul_const v)
  filter_upwards [hbase.eventually hfg, hshift.eventually hfg] with p hp1 hp2
  rw [hp1, hp2]

/-- **Strict-Fréchet Clarke generalized gradient chain inclusion**: if `c : H₂ → ℝ` is locally
Lipschitz at `F x` and `F : H₁ → H₂` has strict Fréchet derivative `L` at `x` (on real Hilbert
spaces `H₁, H₂`), then
`clarkeGradSubdiff (c ∘ F) x ⊆ ContinuousLinearMap.adjoint L '' clarkeGradSubdiff c (F x)`. -/
theorem clarkeGradSubdiff_comp_subset_of_hasStrictFDerivAt
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {c : H₂ → ℝ} {F : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {x : H₁}
    (hc : IsLocallyLipschitzAt c (F x)) (hF : HasStrictFDerivAt F L x) :
    clarkeGradSubdiff (c ∘ F) x ⊆ ContinuousLinearMap.adjoint L '' clarkeGradSubdiff c (F x) := by
  intro g hg
  rcases hc with ⟨K, hK0, U, hU, hLipU⟩
  have hLipK : IsLocallyLipschitzWithAt K c (F x) := ⟨hK0, U, hU, hLipU⟩
  have hc_loc : IsLocallyLipschitzAt c (F x) := ⟨K, hK0, U, hU, hLipU⟩
  let p : H₂ → ℝ := fun y ↦ (clarkeDirDeriv c (F x) y).toReal
  have hp_coe : ∀ y : H₂, (p y : EReal) = clarkeDirDeriv c (F x) y := fun y ↦
    hLipK.coe_toReal_clarkeDirDeriv y
  have hp_zero : p 0 = 0 := by simp [p, clarkeDirDeriv_zero_right]
  have hp_add : ∀ y₁ y₂ : H₂, p (y₁ + y₂) ≤ p y₁ + p y₂ :=
    fun y₁ y₂ ↦ hLipK.toReal_clarkeDirDeriv_add_le y₁ y₂
  have hp_hom : ∀ (r : ℝ), 0 < r → ∀ y : H₂, p (r • y) = r * p y := fun r hr y ↦ by
    have hsmul : clarkeDirDeriv c (F x) (r • y) = (r : EReal) * clarkeDirDeriv c (F x) y :=
      clarkeDirDeriv_smul_right_of_pos c (F x) y hr
    dsimp only [p]
    rw [hsmul, EReal.toReal_mul, EReal.toReal_coe]
  have hp_bound : ∀ y : H₂, |p y| ≤ K * ‖y‖ := fun y ↦ hLipK.abs_toReal_clarkeDirDeriv_le y
  have hg_le : ∀ v : H₁, ⟪g, v⟫_ℝ ≤ p (L v) := fun v ↦ by
    have h1 := (mem_clarkeGradSubdiff_iff_forall_inner_le.1 hg v).trans
      (clarkeDirDeriv_comp_le_of_hasStrictFDerivAt hc_loc hF v)
    rw [← hp_coe (L v), EReal.coe_le_coe_iff] at h1
    exact h1
  have hwell : ∀ v₁ v₂ : H₁, L v₁ = L v₂ → ⟪g, v₁⟫_ℝ = ⟪g, v₂⟫_ℝ := by
    have hle : ∀ u₁ u₂ : H₁, L u₁ = L u₂ → ⟪g, u₁⟫_ℝ ≤ ⟪g, u₂⟫_ℝ := fun u₁ u₂ heq ↦ by
      have hsub : ⟪g, u₁ - u₂⟫_ℝ ≤ 0 := by
        calc ⟪g, u₁ - u₂⟫_ℝ ≤ p (L (u₁ - u₂)) := hg_le (u₁ - u₂)
          _ = p 0 := by rw [map_sub, heq, sub_self]
          _ = 0 := hp_zero
      rw [inner_sub_right] at hsub
      linarith
    exact fun v₁ v₂ heq ↦ le_antisymm (hle v₁ v₂ heq) (hle v₂ v₁ heq.symm)
  let R : Submodule ℝ H₂ := LinearMap.range (L : H₁ →ₗ[ℝ] H₂)
  let f₀ : H₂ →ₗ.[ℝ] ℝ :=
    { domain := R
      toFun :=
        { toFun := fun z ↦ ⟪g, z.2.choose⟫_ℝ
          map_add' := fun z₁ z₂ ↦ by
            obtain ⟨v₁, hv₁⟩ := z₁.2
            obtain ⟨v₂, hv₂⟩ := z₂.2
            have hv₁_spec : L z₁.2.choose = (z₁ : H₂) := z₁.2.choose_spec
            have hv₂_spec : L z₂.2.choose = (z₂ : H₂) := z₂.2.choose_spec
            have h1 : ⟪g, z₁.2.choose⟫_ℝ = ⟪g, v₁⟫_ℝ := hwell _ _ (hv₁_spec.trans hv₁.symm)
            have h2 : ⟪g, z₂.2.choose⟫_ℝ = ⟪g, v₂⟫_ℝ := hwell _ _ (hv₂_spec.trans hv₂.symm)
            have h12 : ⟪g, (z₁ + z₂).2.choose⟫_ℝ = ⟪g, v₁ + v₂⟫_ℝ :=
              hwell _ _ (by
                have hspec : L (z₁ + z₂).2.choose = (z₁ : H₂) + (z₂ : H₂) :=
                  (z₁ + z₂).2.choose_spec
                have hv₁' : L v₁ = (z₁ : H₂) := hv₁
                have hv₂' : L v₂ = (z₂ : H₂) := hv₂
                rw [hspec, ← hv₁', ← hv₂', map_add])
            rw [h1, h2, h12, inner_add_right]
          map_smul' := fun r z ↦ by
            obtain ⟨v, hv⟩ := z.2
            have hv_spec : L z.2.choose = (z : H₂) := z.2.choose_spec
            have h1 : ⟪g, z.2.choose⟫_ℝ = ⟪g, v⟫_ℝ := hwell _ _ (hv_spec.trans hv.symm)
            have hr : ⟪g, (r • z).2.choose⟫_ℝ = ⟪g, r • v⟫_ℝ :=
              hwell _ _ (by
                have hspec : L (r • z).2.choose = r • (z : H₂) := (r • z).2.choose_spec
                have hv' : L v = (z : H₂) := hv
                rw [hspec, ← hv', map_smul])
            rw [h1, hr, RingHom.id_apply, smul_eq_mul, inner_smul_right] } }
  have hf₀_apply : ∀ v : H₁, f₀ ⟨L v, ⟨v, rfl⟩⟩ = ⟪g, v⟫_ℝ := fun v ↦
    hwell _ _ (⟨v, rfl⟩ : L v ∈ R).choose_spec
  obtain ⟨φ, hφ_ext, hφ_le⟩ := exists_extension_of_le_sublinear f₀
    p hp_hom hp_add fun z ↦ by
    obtain ⟨v, hv⟩ := z.2
    have hz : z = ⟨L v, ⟨v, rfl⟩⟩ := Subtype.ext hv.symm
    have hfz : f₀ z = f₀ ⟨L v, ⟨v, rfl⟩⟩ := by rw [hz]
    rw [hfz, hf₀_apply]
    exact hv ▸ hg_le v
  let φCLM : H₂ →L[ℝ] ℝ := φ.mkContinuous K fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hφ_le y).trans ((le_abs_self _).trans (hp_bound y))⟩
    have hneg : -φ y ≤ K * ‖y‖ := by
      calc -φ y = φ (-y) := by rw [← map_neg]
        _ ≤ p (-y) := hφ_le (-y)
        _ ≤ |p (-y)| := le_abs_self _
        _ ≤ K * ‖-y‖ := hp_bound (-y)
        _ = K * ‖y‖ := by rw [norm_neg]
    linarith
  let w : H₂ := (InnerProductSpace.toDual ℝ H₂).symm φCLM
  have hw_inner : ∀ y : H₂, ⟪w, y⟫_ℝ = φ y := fun y ↦
    DFunLike.congr_fun ((InnerProductSpace.toDual ℝ H₂).apply_symm_apply φCLM) y
  have hw_mem : w ∈ clarkeGradSubdiff c (F x) :=
    mem_clarkeGradSubdiff_iff_forall_inner_le.2 fun y ↦ by
      rw [hw_inner y, ← hp_coe y, EReal.coe_le_coe_iff]
      exact hφ_le y
  have hadj : ContinuousLinearMap.adjoint L w = g := ext_inner_right ℝ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, hw_inner (L v)]
    exact (hφ_ext ⟨L v, ⟨v, rfl⟩⟩).trans (hf₀_apply v)
  exact ⟨w, hw_mem, hadj⟩

private noncomputable abbrev kerProjLiftCLM
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (L : H₁ →L[ℝ] H₂) :
    H₁ →L[ℝ] WithLp 2 (H₂ × ↥(LinearMap.ker (L : H₁ →ₗ[ℝ] H₂))) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₂
    ↥(LinearMap.ker (L : H₁ →ₗ[ℝ] H₂))).symm.toContinuousLinearMap.comp
      (L.prod (LinearMap.ker (L : H₁ →ₗ[ℝ] H₂)).orthogonalProjectionOnto)

private lemma bijective_prod_orthogonalProjectionOnto_ker
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {L : H₁ →L[ℝ] H₂} (hsurj : Function.Surjective L) :
    Function.Bijective (kerProjLiftCLM L) := by
  let K : Submodule ℝ H₁ := LinearMap.ker (L : H₁ →ₗ[ℝ] H₂)
  let P : H₁ →L[ℝ] ↥K := K.orthogonalProjectionOnto
  let e : WithLp 2 (H₂ × ↥K) ≃L[ℝ] H₂ × ↥K := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ ↥K
  refine ⟨?_, ?_⟩
  · exact (injective_iff_map_eq_zero (kerProjLiftCLM L).toLinearMap).2 fun u hu ↦ by
      have hLu : L u = 0 := congrArg (fun p : WithLp 2 (H₂ × ↥K) ↦ p.ofLp.1) hu
      have hPu : P u = 0 := congrArg (fun p : WithLp 2 (H₂ × ↥K) ↦ p.ofLp.2) hu
      have huK : u ∈ K := hLu
      have hproj_u : K.starProjection u = u := Submodule.starProjection_eq_self_iff.2 huK
      have hproj_0 : K.starProjection u = 0 := by
        simpa [P] using congrArg Subtype.val hPu
      exact hproj_u.symm.trans hproj_0
  · intro w
    obtain ⟨u₀, hu₀⟩ := hsurj w.ofLp.1
    let u : H₁ := u₀ + ((w.ofLp.2 : H₁) - K.starProjection u₀)
    have hdiff_mem : (w.ofLp.2 : H₁) - K.starProjection u₀ ∈ K :=
      K.sub_mem w.ofLp.2.2 (K.starProjection_apply_mem u₀)
    have hLu : L u = w.ofLp.1 := by
      have hLdiff : L ((w.ofLp.2 : H₁) - K.starProjection u₀) = 0 := hdiff_mem
      change L (u₀ + ((w.ofLp.2 : H₁) - K.starProjection u₀)) = w.ofLp.1
      rw [map_add, hu₀, hLdiff, add_zero]
    have hPu : P u = w.ofLp.2 := by
      apply Subtype.ext
      change K.starProjection (u₀ + ((w.ofLp.2 : H₁) - K.starProjection u₀)) = (w.ofLp.2 : H₁)
      rw [map_add, Submodule.starProjection_eq_self_iff.2 hdiff_mem]
      abel
    refine ⟨u, WithLp.ofLp_injective 2 ?_⟩
    ext
    · exact hLu
    · exact Subtype.ext_iff.1 hPu

private noncomputable def kerProjLiftEquiv
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {L : H₁ →L[ℝ] H₂} (hsurj : Function.Surjective L) :
    H₁ ≃L[ℝ] WithLp 2 (H₂ × ↥(LinearMap.ker (L : H₁ →ₗ[ℝ] H₂))) :=
  ContinuousLinearEquiv.ofBijective (kerProjLiftCLM L)
    (LinearMap.ker_eq_bot.2 (bijective_prod_orthogonalProjectionOnto_ker hsurj).1)
    (LinearMap.range_eq_top.2 (bijective_prod_orthogonalProjectionOnto_ker hsurj).2)

private lemma hasStrictFDerivAt_lift_orthogonalProjectionOnto_ker
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {F : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {x : H₁}
    (hF : HasStrictFDerivAt F L x) :
    HasStrictFDerivAt
      (fun z ↦ WithLp.toLp 2 (F z, (LinearMap.ker (L : H₁ →ₗ[ℝ] H₂)).orthogonalProjectionOnto
        (z - x)))
      (kerProjLiftCLM L) x := by
  let K : Submodule ℝ H₁ := LinearMap.ker (L : H₁ →ₗ[ℝ] H₂)
  let P : H₁ →L[ℝ] ↥K := K.orthogonalProjectionOnto
  let e : WithLp 2 (H₂ × ↥K) ≃L[ℝ] H₂ × ↥K := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ ↥K
  have hP_strict : HasStrictFDerivAt (fun z ↦ P (z - x)) P x := by
    have h1 : HasStrictFDerivAt (fun z ↦ P (z - x)) (P.comp (ContinuousLinearMap.id ℝ H₁)) x :=
      P.hasStrictFDerivAt.comp x ((hasStrictFDerivAt_id x).sub_const x)
    simpa only [ContinuousLinearMap.comp_id] using h1
  exact e.symm.toContinuousLinearMap.hasStrictFDerivAt.comp x (hF.prodMk hP_strict)

private lemma adjoint_prod_orthogonalProjectionOnto_ker
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (L : H₁ →L[ℝ] H₂) (v : H₂) :
    ContinuousLinearMap.adjoint (kerProjLiftCLM L) (WithLp.toLp 2 (v, (0 : ↥(LinearMap.ker
      (L : H₁ →ₗ[ℝ] H₂))))) = ContinuousLinearMap.adjoint L v :=
  ext_inner_right ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    change ⟪WithLp.toLp 2 (v, (0 : ↥(LinearMap.ker (L : H₁ →ₗ[ℝ] H₂)))),
      WithLp.toLp 2 (L u, (LinearMap.ker (L : H₁ →ₗ[ℝ] H₂)).orthogonalProjectionOnto u)⟫_ℝ =
      ⟪v, L u⟫_ℝ
    simp [WithLp.prod_inner_apply]

/-- **Surjective strict-Fréchet limiting subdifferential chain rule**: if `c : H₂ → ℝ` is locally
Lipschitz at `F x` and `F : H₁ → H₂` has surjective strict Fréchet derivative `L` at `x`, then
`innerLimitingSubdiff (fun z ↦ (c (F z) : EReal)) x =
  ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F x)`. -/
theorem innerLimitingSubdiff_comp_eq_of_hasStrictFDerivAt_surjective
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {c : H₂ → ℝ} {F : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {x : H₁}
    (hc : IsLocallyLipschitzAt c (F x)) (hF : HasStrictFDerivAt F L x)
    (hsurj : Function.Surjective L) :
    innerLimitingSubdiff (fun z ↦ (c (F z) : EReal)) x =
      ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F x) := by
  refine Subset.antisymm (innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt hc hF) ?_
  rintro _ ⟨v, hv, rfl⟩
  let K : Submodule ℝ H₁ := LinearMap.ker (L : H₁ →ₗ[ℝ] H₂)
  let P : H₁ →L[ℝ] ↥K := K.orthogonalProjectionOnto
  let Φ : H₁ → WithLp 2 (H₂ × ↥K) := fun z ↦ WithLp.toLp 2 (F z, P (z - x))
  have hΦ_strict : HasStrictFDerivAt Φ (kerProjLiftCLM L) x :=
    hasStrictFDerivAt_lift_orthogonalProjectionOnto_ker hF
  have hM_bij : Function.Bijective (kerProjLiftCLM L) :=
    bijective_prod_orthogonalProjectionOnto_ker hsurj
  let cProd : WithLp 2 (H₂ × ↥K) → ℝ := fun p ↦ c p.ofLp.1
  have hcProd_lip : IsLocallyLipschitzAt cProd (Φ x) := by
    rw [← locallyLipschitzAt_iff_isLocallyLipschitzAt] at hc ⊢
    have hc' : LocallyLipschitzAt c ((WithLp.fstL 2 ℝ H₂ ↥K) (Φ x)) := hc
    exact hc'.comp ((WithLp.fstL 2 ℝ H₂ ↥K).lipschitzWith.locallyLipschitzAt (Φ x))
  have hcomp_eq := innerLimitingSubdiff_comp_eq_of_diffeo hcProd_lip hΦ_strict hM_bij
  have hlift : WithLp.toLp 2 (v, (0 : ↥K)) ∈
      innerLimitingSubdiff (fun p : WithLp 2 (H₂ × ↥K) ↦ (cProd p : EReal)) (Φ x) := by
    simpa [cProd, Φ] using mem_innerLimitingSubdiff_fst_prodLp (k₀ := P (x - x)) hv
  have hadj : ContinuousLinearMap.adjoint (kerProjLiftCLM L) (WithLp.toLp 2 (v, (0 : ↥K))) =
      ContinuousLinearMap.adjoint L v := adjoint_prod_orthogonalProjectionOnto_ker L v
  have hmem : ContinuousLinearMap.adjoint (kerProjLiftCLM L) (WithLp.toLp 2 (v, (0 : ↥K))) ∈
      innerLimitingSubdiff (fun z ↦ (cProd (Φ z) : EReal)) x := by
    rw [hcomp_eq]; exact ⟨WithLp.toLp 2 (v, (0 : ↥K)), hlift, rfl⟩
  simpa [cProd, Φ, hadj] using hmem

/-- **Surjective strict-Fréchet Clarke generalized gradient chain rule**: if `c : H₂ → ℝ` is
locally Lipschitz at `F x` and `F : H₁ → H₂` has surjective strict Fréchet derivative `L` at `x`
(on real Hilbert spaces `H₁, H₂`), then
`clarkeGradSubdiff (c ∘ F) x = ContinuousLinearMap.adjoint L '' clarkeGradSubdiff c (F x)`. -/
theorem clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt_surjective
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {c : H₂ → ℝ} {F : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {x : H₁}
    (hc : IsLocallyLipschitzAt c (F x)) (hF : HasStrictFDerivAt F L x)
    (hsurj : Function.Surjective L) :
    clarkeGradSubdiff (c ∘ F) x = ContinuousLinearMap.adjoint L '' clarkeGradSubdiff c (F x) := by
  refine Subset.antisymm (clarkeGradSubdiff_comp_subset_of_hasStrictFDerivAt hc hF) ?_
  rintro _ ⟨v, hv, rfl⟩
  let K : Submodule ℝ H₁ := LinearMap.ker (L : H₁ →ₗ[ℝ] H₂)
  let P : H₁ →L[ℝ] ↥K := K.orthogonalProjectionOnto
  let e : WithLp 2 (H₂ × ↥K) ≃L[ℝ] H₂ × ↥K := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ ↥K
  let Φ : H₁ → WithLp 2 (H₂ × ↥K) := fun z ↦ WithLp.toLp 2 (F z, P (z - x))
  let M_equiv : H₁ ≃L[ℝ] WithLp 2 (H₂ × ↥K) := kerProjLiftEquiv hsurj
  have hΦ_eq : HasStrictFDerivAt Φ (M_equiv : H₁ →L[ℝ] WithLp 2 (H₂ × ↥K)) x :=
    hasStrictFDerivAt_lift_orthogonalProjectionOnto_ker hF
  let Ψ : WithLp 2 (H₂ × ↥K) → H₁ := hΦ_eq.localInverse Φ M_equiv x
  have hΨ_strict : HasStrictFDerivAt Ψ (M_equiv.symm : WithLp 2 (H₂ × ↥K) →L[ℝ] H₁) (Φ x) :=
    hΦ_eq.to_localInverse
  have hΨ_apply : Ψ (Φ x) = x := hΦ_eq.localInverse_apply_image
  have hcF : IsLocallyLipschitzAt (c ∘ F) (Ψ (Φ x)) := by
    rw [hΨ_apply]
    exact locallyLipschitzAt_iff_isLocallyLipschitzAt.1
      ((locallyLipschitzAt_iff_isLocallyLipschitzAt.2 hc).comp hF.locallyLipschitzAt)
  let cProd : WithLp 2 (H₂ × ↥K) → ℝ := fun q ↦ c q.ofLp.1
  have hcomp_nhds : (c ∘ F) ∘ Ψ =ᶠ[𝓝 (Φ x)] cProd := by
    filter_upwards [hΦ_eq.eventually_right_inverse] with q hq
    have hFq : F (Ψ q) = q.ofLp.1 := congrArg (fun p : WithLp 2 (H₂ × ↥K) ↦ p.ofLp.1) hq
    simp [cProd, hFq]
  refine mem_clarkeGradSubdiff_iff_forall_inner_le.2 fun u ↦ ?_
  have hdir_prod : clarkeDirDeriv c (F x) (L u) =
      clarkeDirDeriv cProd (Φ x) (M_equiv u) := by
    rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
    let ℱ₁ : Filter (H₂ × ℝ) := 𝓝 (F x) ×ˢ 𝓝[>] (0 : ℝ)
    let ℱ₂ : Filter (WithLp 2 (H₂ × ↥K) × ℝ) := 𝓝 (Φ x) ×ˢ 𝓝[>] (0 : ℝ)
    have hM_u : (M_equiv u).ofLp.1 = L u := by simp [M_equiv, kerProjLiftEquiv, kerProjLiftCLM]
    have hmap₁ : Tendsto (fun p : WithLp 2 (H₂ × ↥K) × ℝ ↦ (p.1.ofLp.1, p.2)) ℱ₂ ℱ₁ := by
      change Tendsto (fun p : WithLp 2 (H₂ × ↥K) × ℝ ↦ ((e p.1).1, p.2))
        (𝓝 (Φ x) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ((e (Φ x)).1) ×ˢ 𝓝[>] (0 : ℝ))
      exact ((continuous_fst.comp e.continuous).tendsto (Φ x)).prodMap tendsto_id
    have hmap₂ : Tendsto (fun q : H₂ × ℝ ↦ (WithLp.toLp 2 (q.1, P (x - x)), q.2)) ℱ₁ ℱ₂ := by
      have hcont : Continuous (fun y : H₂ ↦ WithLp.toLp 2 (y, P (x - x))) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ ↥K).symm.continuous.comp
          (continuous_id.prodMk continuous_const)
      change Tendsto (fun q : H₂ × ℝ ↦ (WithLp.toLp 2 (q.1, P (x - x)), q.2))
        (𝓝 (F x) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (WithLp.toLp 2 (F x, P (x - x))) ×ˢ 𝓝[>] (0 : ℝ))
      exact (hcont.tendsto (F x)).prodMap tendsto_id
    refine le_antisymm ?_ ?_
    · exact limsup_comp_le_of_tendsto hmap₂
        (fun p : WithLp 2 (H₂ × ↥K) × ℝ ↦
          (((cProd (p.1 + p.2 • M_equiv u) - cProd p.1) / p.2 : ℝ) : EReal))
    · exact limsup_comp_le_of_tendsto hmap₁
        (fun q : H₂ × ℝ ↦ (((c (q.1 + q.2 • L u) - c q.1) / q.2 : ℝ) : EReal))
  have hle : clarkeDirDeriv c (F x) (L u) ≤ clarkeDirDeriv (c ∘ F) x u := by
    calc clarkeDirDeriv c (F x) (L u)
        = clarkeDirDeriv cProd (Φ x) (M_equiv u) := hdir_prod
      _ = clarkeDirDeriv ((c ∘ F) ∘ Ψ) (Φ x) (M_equiv u) :=
          (clarkeDirDeriv_congr_nhds hcomp_nhds (M_equiv u)).symm
      _ ≤ clarkeDirDeriv (c ∘ F) (Ψ (Φ x)) (M_equiv.symm (M_equiv u)) :=
          clarkeDirDeriv_comp_le_of_hasStrictFDerivAt hcF hΨ_strict (M_equiv u)
      _ = clarkeDirDeriv (c ∘ F) x u := by rw [hΨ_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hinner : (⟪ContinuousLinearMap.adjoint L v, u⟫_ℝ : EReal) ≤
    clarkeDirDeriv c (F x) (L u) := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact mem_clarkeGradSubdiff_iff_forall_inner_le.1 hv (L u)
  exact hinner.trans hle

private lemma adjoint_mem_innerFrechetSubdiff_comp_of_hasFDerivAt
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {φ : E₂ → ℝ} {g : E₁ → E₂} {A : E₁ →L[ℝ] E₂} {y : E₁} {w : E₂}
    (hg : HasFDerivAt g A y)
    (hw : w ∈ innerFrechetSubdiff (fun z ↦ (φ z : EReal)) (g y)) :
    ContinuousLinearMap.adjoint A w ∈ innerFrechetSubdiff (fun z ↦ (φ (g z) : EReal)) y := by
  rw [mem_innerFrechetSubdiff_iff_exists_pos] at hw ⊢
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  let C : ℝ := ‖A‖ + 1
  have hC : 0 < C := by positivity
  let ε₁ : ℝ := ε / (2 * C)
  have hε₁ : 0 < ε₁ := by positivity
  let ε₂ : ℝ := ε / (2 * (‖w‖ + 1))
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨_, _, hfre⟩ := hw
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hfre ε₁ hε₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hg.isLittleO.bound (lt_min hε₂ zero_lt_one))
  refine ⟨min δ₂ (δ₁ / C), lt_min hδ₂ (div_pos hδ₁ hC), fun z hz ↦ ?_⟩
  have hz₂ : ‖z - y‖ < δ₂ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz₁ : ‖z - y‖ < δ₁ / C := lt_of_lt_of_le hz (min_le_right _ _)
  have hrem : ‖g z - g y - A (z - y)‖ ≤ min ε₂ 1 * ‖z - y‖ := by
    simpa [dist_eq_norm] using hball₂ (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
  have hgz : ‖g z - g y‖ ≤ C * ‖z - y‖ := by
    calc ‖g z - g y‖ = ‖A (z - y) + (g z - g y - A (z - y))‖ := by abel_nf
      _ ≤ ‖A (z - y)‖ + ‖g z - g y - A (z - y)‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖z - y‖ + 1 * ‖z - y‖ :=
          add_le_add (A.le_opNorm _)
            (hrem.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
      _ = C * ‖z - y‖ := by dsimp only [C]; ring
  have hgz_lt : ‖g z - g y‖ < δ₁ := by
    calc ‖g z - g y‖ ≤ C * ‖z - y‖ := hgz
      _ < C * (δ₁ / C) := mul_lt_mul_of_pos_left hz₁ hC
      _ = δ₁ := mul_div_cancel₀ _ hC.ne'
  have hsub := hball₁ (g z) hgz_lt
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hsub ⊢
  have hadj : ⟪ContinuousLinearMap.adjoint A w, z - y⟫_ℝ =
      ⟪w, g z - g y⟫_ℝ - ⟪w, g z - g y - A (z - y)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_sub_right]
    congr 1; abel
  have hcs : -⟪w, g z - g y - A (z - y)⟫_ℝ ≤ ‖w‖ * (ε₂ * ‖z - y‖) := by
    calc -⟪w, g z - g y - A (z - y)⟫_ℝ
        ≤ |⟪w, g z - g y - A (z - y)⟫_ℝ| := neg_le_abs _
      _ ≤ ‖w‖ * ‖g z - g y - A (z - y)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (ε₂ * ‖z - y‖) :=
          mul_le_mul_of_nonneg_left
            (hrem.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
            (norm_nonneg w)
  have hbound₁ : ε₁ * ‖g z - g y‖ ≤ (ε / 2) * ‖z - y‖ := by
    calc ε₁ * ‖g z - g y‖ ≤ ε₁ * (C * ‖z - y‖) := mul_le_mul_of_nonneg_left hgz hε₁.le
      _ = (ε / 2) * ‖z - y‖ := by
          dsimp only [ε₁]
          field_simp [hC.ne']
  have hbound₂ : ‖w‖ * (ε₂ * ‖z - y‖) ≤ (ε / 2) * ‖z - y‖ := by
    have hw_le : ‖w‖ / (‖w‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc ‖w‖ * (ε₂ * ‖z - y‖)
        = (‖w‖ / (‖w‖ + 1)) * ((ε / 2) * ‖z - y‖) := by
          dsimp only [ε₂]
          field_simp
      _ ≤ 1 * ((ε / 2) * ‖z - y‖) :=
          mul_le_mul_of_nonneg_right hw_le (by positivity)
      _ = (ε / 2) * ‖z - y‖ := one_mul _
  have hsub' : φ (g y) + ⟪w, g z - g y⟫_ℝ - ε₁ * ‖g z - g y‖ ≤ φ (g z) := hsub
  change φ (g y) + ⟪ContinuousLinearMap.adjoint A w, z - y⟫_ℝ - ε * ‖z - y‖ ≤ φ (g z)
  rw [hadj]
  linarith [hsub', hcs, hbound₁, hbound₂]

private lemma innerLimitingSubdiff_comp_subset_of_contDiffAt_equiv
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {φ : E₂ → ℝ} {g : E₁ → E₂} {M : E₁ ≃L[ℝ] E₂} {y : E₁}
    (hφ : ContinuousAt φ (g y)) (hg : ContDiffAt ℝ 1 g y)
    (hg' : HasFDerivAt g (M : E₁ →L[ℝ] E₂) y) :
    innerLimitingSubdiff (fun z ↦ (φ (g z) : EReal)) y ⊆
      ContinuousLinearMap.adjoint (M : E₁ →L[ℝ] E₂) ''
        innerLimitingSubdiff (fun u ↦ (φ u : EReal)) (g y) := by
  intro w₀ hw₀
  obtain ⟨_, _, z_seq, d_seq, hd_fre, hz_lim, _, hd_lim⟩ :=
    mem_innerLimitingSubdiff_iff_exists_seq.1 hw₀
  let Ψ : E₂ → E₁ := hg.localInverse hg' one_ne_zero
  have hΨ_c1 : ContDiffAt ℝ 1 Ψ (g y) := hg.to_localInverse hg' one_ne_zero
  let eOpen : OpenPartialHomeomorph E₁ E₂ := hg.toOpenPartialHomeomorph g hg' one_ne_zero
  have hΨ_right : ∀ᶠ u in 𝓝 (g y), g (Ψ u) = u :=
    Filter.mem_of_superset
      (eOpen.open_target.mem_nhds (hg.image_mem_toOpenPartialHomeomorph_target hg' one_ne_zero))
      fun _ hu ↦ eOpen.right_inv hu
  have hΨ_left : ∀ᶠ z in 𝓝 y, Ψ (g z) = z :=
    Filter.mem_of_superset
      (eOpen.open_source.mem_nhds (hg.mem_toOpenPartialHomeomorph_source hg' one_ne_zero))
      fun z hz ↦ eOpen.left_inv hz
  have hΨ_fd_gy : HasFDerivAt Ψ (M.symm : E₂ →L[ℝ] E₁) (g y) :=
    ((hg.hasStrictFDerivAt hg' one_ne_zero).to_localInverse).hasFDerivAt
  have hΨ_fderiv_gy : fderiv ℝ Ψ (g y) = (M.symm : E₂ →L[ℝ] E₁) := hΨ_fd_gy.fderiv
  have hΨ_fd_ev : ∀ᶠ u in 𝓝 (g y), HasFDerivAt Ψ (fderiv ℝ Ψ u) u :=
    (hΨ_c1.eventually (by decide)).mono fun _ hu ↦ (hu.differentiableAt one_ne_zero).hasFDerivAt
  have hcomp_ev : ∀ᶠ u in 𝓝 (g y),
      (fun w ↦ (φ (g (Ψ w)) : EReal)) =ᶠ[𝓝 u] (fun w ↦ (φ w : EReal)) := by
    filter_upwards [eventually_eventually_nhds.2 hΨ_right] with u hu
    filter_upwards [hu] with w hw
    simp [hw]
  let u_seq : ℕ → E₂ := fun k ↦ g (z_seq k)
  have hu_lim : Tendsto u_seq atTop (𝓝 (g y)) :=
    hg.continuousAt.tendsto.comp hz_lim
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hz_lim.eventually hΨ_left).and
      ((hu_lim.eventually hΨ_fd_ev).and (hu_lim.eventually hcomp_ev)))
  let u' : ℕ → E₂ := fun k ↦ u_seq (k + N)
  let g' : ℕ → E₂ := fun k ↦ (fderiv ℝ Ψ (u' k)).adjoint (d_seq (k + N))
  have hu'_lim : Tendsto u' atTop (𝓝 (g y)) := hu_lim.comp (tendsto_add_atTop_nat N)
  have hg'_fre : ∀ k : ℕ, g' k ∈ innerFrechetSubdiff (fun u ↦ (φ u : EReal)) (u' k) := by
    intro k
    obtain ⟨hleft_k, hfd_k, hcongr_k⟩ := hN (k + N) (Nat.le_add_left N k)
    have hd_k : d_seq (k + N) ∈ innerFrechetSubdiff (fun z ↦ (φ (g z) : EReal)) (Ψ (u' k)) := by
      have hpsi_eq : Ψ (u' k) = z_seq (k + N) := hleft_k
      rw [hpsi_eq]
      exact hd_fre (k + N)
    have hpull := adjoint_mem_innerFrechetSubdiff_comp_of_hasFDerivAt hfd_k hd_k
    rw [mem_innerFrechetSubdiff_iff] at hpull ⊢
    rcases hpull with ⟨hbot, htop, hε_pull⟩
    have heq_k : (φ (g (Ψ (u' k))) : EReal) = (φ (u' k) : EReal) := hcongr_k.eq_of_nhds
    change (φ (g (Ψ (u' k))) : EReal) ≠ ⊥ at hbot
    change (φ (g (Ψ (u' k))) : EReal) ≠ ⊤ at htop
    rw [heq_k] at hbot htop
    refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
    filter_upwards [hε_pull ε hε, hcongr_k] with w hw hweq
    change (((φ (g (Ψ (u' k))) : EReal).toReal +
        (innerSL ℝ (g' k)) (w - u' k) - ε * ‖w - u' k‖ : ℝ) : EReal) ≤
      (φ (g (Ψ w)) : EReal) at hw
    change (φ (g (Ψ w)) : EReal) = (φ w : EReal) at hweq
    rwa [heq_k, hweq] at hw
  have hval_lim : Tendsto (fun k : ℕ ↦ ((φ (u' k) : EReal)).toReal) atTop
      (𝓝 ((φ (g y) : EReal).toReal)) := by
    change Tendsto (fun k : ℕ ↦ φ (u' k)) atTop (𝓝 (φ (g y)))
    exact hφ.tendsto.comp hu'_lim
  have hfderiv_lim : Tendsto (fun k : ℕ ↦ (fderiv ℝ Ψ (u' k)).adjoint) atTop
      (𝓝 ((M.symm : E₂ →L[ℝ] E₁).adjoint)) := by
    rw [← hΨ_fderiv_gy]
    exact ContinuousLinearMap.adjoint.continuous.tendsto _ |>.comp
      ((hΨ_c1.continuousAt_fderiv one_ne_zero).tendsto.comp hu'_lim)
  have hg'_lim : Tendsto g' atTop (𝓝 ((M.symm : E₂ →L[ℝ] E₁).adjoint w₀)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E₁) (F := E₂)).continuous.tendsto
      ((M.symm : E₂ →L[ℝ] E₁).adjoint, w₀)).comp
        (hfderiv_lim.prodMk_nhds (hd_lim.comp (tendsto_add_atTop_nat N)))
  refine ⟨(M.symm : E₂ →L[ℝ] E₁).adjoint w₀,
    mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u', g', hg'_fre, hu'_lim, hval_lim, hg'_lim⟩, ?_⟩
  exact ext_inner_right ℝ fun z ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    change ⟪w₀, M.symm (M z)⟫_ℝ = ⟪w₀, z⟫_ℝ
    rw [M.symm_apply_apply]

private lemma mem_innerLimitingSubdiff_fst_prodLp_inv
    {H₂ K : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {c : H₂ → ℝ} {y : H₂} {k₀ : K} {q₀ : WithLp 2 (H₂ × K)}
    (hq₀ : q₀ ∈ innerLimitingSubdiff (fun p : WithLp 2 (H₂ × K) ↦ (c p.ofLp.1 : EReal))
      (WithLp.toLp 2 (y, k₀))) :
    q₀.ofLp.2 = 0 ∧ q₀.ofLp.1 ∈ innerLimitingSubdiff (fun z ↦ (c z : EReal)) y := by
  obtain ⟨_, _, p_seq, d_seq, hd_fre, hp_lim, hc_lim, hd_lim⟩ :=
    mem_innerLimitingSubdiff_iff_exists_seq.1 hq₀
  have h2pos : (0 : ℝ) < ENNReal.toReal 2 := by norm_num
  have hd_snd : ∀ n : ℕ, (d_seq n).ofLp.2 = 0 := fun n ↦ by
    refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, _, hfre⟩ := mem_innerFrechetSubdiff_iff_exists_pos.1 (hd_fre n)
    obtain ⟨δ, hδ, hball⟩ := hfre ε hε
    by_cases hw0 : ‖(d_seq n).ofLp.2‖ = 0
    · linarith [norm_nonneg ((d_seq n).ofLp.2)]
    · have hw_pos : 0 < ‖(d_seq n).ofLp.2‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      let t : ℝ := (δ / 2) / ‖(d_seq n).ofLp.2‖
      have ht : 0 < t := by positivity
      let w : K := t • (d_seq n).ofLp.2
      have hw_norm : ‖w‖ = δ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        dsimp only [w, t]
        exact div_mul_cancel₀ _ hw0
      let q : WithLp 2 (H₂ × K) :=
        WithLp.toLp 2 ((p_seq n).ofLp.1, (p_seq n).ofLp.2 + w)
      have hq_sub : q - p_seq n = WithLp.toLp 2 ((0 : H₂), w) :=
        WithLp.ofLp_injective 2 <| by ext <;> simp [q]
      have hq_norm : ‖q - p_seq n‖ = ‖w‖ := by
        rw [hq_sub, WithLp.prod_norm_eq_add h2pos]
        change (‖(0 : H₂)‖ ^ ENNReal.toReal 2 + ‖w‖ ^ ENNReal.toReal 2) ^
          (1 / ENNReal.toReal 2) = ‖w‖
        simp only [ENNReal.toReal_ofNat]
        rw [norm_zero, Real.zero_rpow (by norm_num), zero_add,
          ← Real.rpow_mul (norm_nonneg w), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      have hq_lt : ‖q - p_seq n‖ < δ := by linarith
      have hsub := hball q hq_lt
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hsub
      have hc_eq : c q.ofLp.1 = c (p_seq n).ofLp.1 := rfl
      have hinner : ⟪d_seq n, q - p_seq n⟫_ℝ = t * ‖(d_seq n).ofLp.2‖ ^ 2 := by
        rw [hq_sub, WithLp.prod_inner_apply]
        simp [w, inner_smul_right]
      rw [hc_eq, hinner] at hsub
      have hnorm_eq : ‖q - p_seq n‖ = t * ‖(d_seq n).ofLp.2‖ := by
        rw [hq_norm, norm_smul, Real.norm_of_nonneg ht.le]
      rw [hnorm_eq] at hsub
      have hdiv : ‖(d_seq n).ofLp.2‖ ≤ ε := by
        have h1 : t * ‖(d_seq n).ofLp.2‖ ^ 2 ≤ t * (ε * ‖(d_seq n).ofLp.2‖) := by linarith
        have h2 : ‖(d_seq n).ofLp.2‖ ^ 2 ≤ ε * ‖(d_seq n).ofLp.2‖ :=
          le_of_mul_le_mul_left h1 ht
        nlinarith
      linarith
  have hd_fst : ∀ n : ℕ, (d_seq n).ofLp.1 ∈ innerFrechetSubdiff (fun z ↦ (c z : EReal))
      (p_seq n).ofLp.1 := fun n ↦ by
    rw [mem_innerFrechetSubdiff_iff_exists_pos]
    obtain ⟨_, _, hfre⟩ := mem_innerFrechetSubdiff_iff_exists_pos.1 (hd_fre n)
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := hfre ε hε
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    let q : WithLp 2 (H₂ × K) := WithLp.toLp 2 (z, (p_seq n).ofLp.2)
    have hq_sub : q - p_seq n = WithLp.toLp 2 (z - (p_seq n).ofLp.1, (0 : K)) :=
      WithLp.ofLp_injective 2 <| by ext <;> simp [q]
    have hq_norm : ‖q - p_seq n‖ = ‖z - (p_seq n).ofLp.1‖ := by
      rw [hq_sub, WithLp.prod_norm_eq_add h2pos]
      change (‖z - (p_seq n).ofLp.1‖ ^ ENNReal.toReal 2 + ‖(0 : K)‖ ^ ENNReal.toReal 2) ^
        (1 / ENNReal.toReal 2) = ‖z - (p_seq n).ofLp.1‖
      simp only [ENNReal.toReal_ofNat]
      rw [norm_zero, Real.zero_rpow (by norm_num), add_zero,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have hsub := hball q (hq_norm ▸ hz)
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hsub ⊢
    have hinner : ⟪d_seq n, q - p_seq n⟫_ℝ = ⟪(d_seq n).ofLp.1, z - (p_seq n).ofLp.1⟫_ℝ := by
      rw [hq_sub, WithLp.prod_inner_apply]
      simp
    rwa [hq_norm, hinner] at hsub
  let e : WithLp 2 (H₂ × K) ≃L[ℝ] H₂ × K := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ K
  have hq₀_snd : q₀.ofLp.2 = 0 := by
    have hlim2 : Tendsto (fun n : ℕ ↦ (d_seq n).ofLp.2) atTop (𝓝 q₀.ofLp.2) :=
      (continuous_snd.comp e.continuous).tendsto q₀ |>.comp hd_lim
    have hzero : Tendsto (fun _ : ℕ ↦ (0 : K)) atTop (𝓝 q₀.ofLp.2) := by
      simpa only [hd_snd] using hlim2
    exact tendsto_nhds_unique hzero tendsto_const_nhds
  have hp1_lim : Tendsto (fun n ↦ (p_seq n).ofLp.1) atTop (𝓝 y) := by
    change Tendsto (fun n ↦ (e (p_seq n)).1) atTop (𝓝 ((e (WithLp.toLp 2 (y, k₀))).1))
    exact (continuous_fst.comp e.continuous).tendsto (WithLp.toLp 2 (y, k₀)) |>.comp hp_lim
  have hd1_lim : Tendsto (fun n ↦ (d_seq n).ofLp.1) atTop (𝓝 q₀.ofLp.1) := by
    change Tendsto (fun n ↦ (e (d_seq n)).1) atTop (𝓝 ((e q₀).1))
    exact (continuous_fst.comp e.continuous).tendsto q₀ |>.comp hd_lim
  exact ⟨hq₀_snd, mem_innerLimitingSubdiff_iff_exists_seq.2
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun n ↦ (p_seq n).ofLp.1, fun n ↦ (d_seq n).ofLp.1,
      hd_fst, hp1_lim, hc_lim, hd1_lim⟩⟩

/-- **Surjective `C¹` limiting subdifferential chain rule**: if `c : H₂ → ℝ` is locally Lipschitz
at `F x`, `F : H₁ → H₂` is `C¹` at `x` (on real Hilbert spaces `H₁, H₂`), and `fderiv ℝ F x` is
surjective, then
`innerLimitingSubdiff (fun z ↦ (c (F z) : EReal)) x =
  ContinuousLinearMap.adjoint (fderiv ℝ F x) ''
    innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F x)`. -/
theorem innerLimitingSubdiff_comp_eq_of_contDiffAt_surjective
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {c : H₂ → ℝ} {F : H₁ → H₂} {x : H₁}
    (hc : IsLocallyLipschitzAt c (F x)) (hF : ContDiffAt ℝ 1 F x)
    (hsurj : Function.Surjective (fderiv ℝ F x)) :
    innerLimitingSubdiff (fun z ↦ (c (F z) : EReal)) x =
      ContinuousLinearMap.adjoint (fderiv ℝ F x) ''
        innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F x) := by
  let L : H₁ →L[ℝ] H₂ := fderiv ℝ F x
  let K : Submodule ℝ H₁ := LinearMap.ker (L : H₁ →ₗ[ℝ] H₂)
  let P : H₁ →L[ℝ] ↥K := K.orthogonalProjectionOnto
  let e : WithLp 2 (H₂ × ↥K) ≃L[ℝ] H₂ × ↥K := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ ↥K
  let Φ : H₁ → WithLp 2 (H₂ × ↥K) := fun z ↦ WithLp.toLp 2 (F z, P (z - x))
  have hP_c1 : ContDiffAt ℝ 1 (fun z ↦ P (z - x)) x :=
    P.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  have hΦ_c1 : ContDiffAt ℝ 1 Φ x :=
    e.symm.toContinuousLinearMap.contDiff.contDiffAt.comp x (hF.prodMk hP_c1)
  let M_equiv : H₁ ≃L[ℝ] WithLp 2 (H₂ × ↥K) := kerProjLiftEquiv hsurj
  have hΦ_fd_equiv : HasFDerivAt Φ (M_equiv : H₁ →L[ℝ] WithLp 2 (H₂ × ↥K)) x :=
    (hasStrictFDerivAt_lift_orthogonalProjectionOnto_ker
      (hF.hasStrictFDerivAt_fderiv one_ne_zero)).hasFDerivAt
  let cProd : WithLp 2 (H₂ × ↥K) → ℝ := fun p ↦ c p.ofLp.1
  have hcProd_cont : ContinuousAt cProd (Φ x) := by
    have hcont : Continuous (fun p : WithLp 2 (H₂ × ↥K) ↦ p.ofLp.1) :=
      continuous_fst.comp e.continuous
    have h1 : Tendsto c (𝓝 ((WithLp.toLp 2 (F x, P (x - x))).ofLp.1)) (𝓝 (c (F x))) :=
      hc.continuousAt.tendsto
    exact h1.comp (hcont.tendsto (Φ x))
  have hadj : ∀ v : H₂, ContinuousLinearMap.adjoint (M_equiv : H₁ →L[ℝ] WithLp 2 (H₂ × ↥K))
      (WithLp.toLp 2 (v, (0 : ↥K))) = ContinuousLinearMap.adjoint L v :=
    adjoint_prod_orthogonalProjectionOnto_ker L
  refine Subset.antisymm ?_ ?_
  · intro g hg
    have hg' : g ∈ innerLimitingSubdiff (fun z ↦ (cProd (Φ z) : EReal)) x := hg
    obtain ⟨q₀, hq₀, hqg⟩ :=
      innerLimitingSubdiff_comp_subset_of_contDiffAt_equiv hcProd_cont hΦ_c1 hΦ_fd_equiv hg'
    obtain ⟨hq₀_snd, hq₀_fst⟩ := mem_innerLimitingSubdiff_fst_prodLp_inv hq₀
    have hq₀_eq : q₀ = WithLp.toLp 2 (q₀.ofLp.1, (0 : ↥K)) := by
      apply WithLp.ofLp_injective 2
      ext
      · rfl
      · exact Subtype.ext_iff.1 hq₀_snd
    refine ⟨q₀.ofLp.1, hq₀_fst, ?_⟩
    rw [← hadj q₀.ofLp.1, ← hq₀_eq]
    exact hqg
  · rintro _ ⟨v, hv, rfl⟩
    let Ψ : WithLp 2 (H₂ × ↥K) → H₁ := hΦ_c1.localInverse hΦ_fd_equiv one_ne_zero
    have hΨ_c1 : ContDiffAt ℝ 1 Ψ (Φ x) := hΦ_c1.to_localInverse hΦ_fd_equiv one_ne_zero
    have hΨ_fd : HasFDerivAt Ψ (M_equiv.symm : WithLp 2 (H₂ × ↥K) →L[ℝ] H₁) (Φ x) :=
      ((hΦ_c1.hasStrictFDerivAt hΦ_fd_equiv one_ne_zero).to_localInverse).hasFDerivAt
    have hΨ_apply : Ψ (Φ x) = x := hΦ_c1.localInverse_apply_image hΦ_fd_equiv one_ne_zero
    let eOpen : OpenPartialHomeomorph H₁ (WithLp 2 (H₂ × ↥K)) :=
      hΦ_c1.toOpenPartialHomeomorph Φ hΦ_fd_equiv one_ne_zero
    have hcomp_nhds : (fun q ↦ ((c ∘ F) (Ψ q) : EReal)) =ᶠ[𝓝 (Φ x)]
        (fun q ↦ (cProd q : EReal)) := by
      filter_upwards
        [eOpen.open_target.mem_nhds
          (hΦ_c1.image_mem_toOpenPartialHomeomorph_target hΦ_fd_equiv one_ne_zero)]
        with q hq
      have hΦq : Φ (Ψ q) = q := eOpen.right_inv hq
      have hFq : F (Ψ q) = q.ofLp.1 := by
        simpa [Φ] using congrArg (fun p : WithLp 2 (H₂ × ↥K) ↦ p.ofLp.1) hΦq
      simp [cProd, hFq]
    have hcF_cont : ContinuousAt (c ∘ F) (Ψ (Φ x)) := by
      rw [hΨ_apply]
      exact hc.continuousAt.comp hF.continuousAt
    have hlift : WithLp.toLp 2 (v, (0 : ↥K)) ∈
        innerLimitingSubdiff (fun q ↦ ((c ∘ F) (Ψ q) : EReal)) (Φ x) := by
      rw [innerLimitingSubdiff_congr_nhds hcomp_nhds]
      simpa [cProd, Φ] using mem_innerLimitingSubdiff_fst_prodLp (k₀ := P (x - x)) hv
    obtain ⟨g, hg, hgv⟩ :=
      innerLimitingSubdiff_comp_subset_of_contDiffAt_equiv hcF_cont hΨ_c1 hΨ_fd hlift
    rw [hΨ_apply] at hg
    have hgv' : ContinuousLinearMap.adjoint (M_equiv : H₁ →L[ℝ] WithLp 2 (H₂ × ↥K))
        (WithLp.toLp 2 (v, (0 : ↥K))) = g := by
      rw [← hgv]
      exact ext_inner_right ℝ fun u ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
        change ⟪g, M_equiv.symm (M_equiv u)⟫_ℝ = ⟪g, u⟫_ℝ
        rw [M_equiv.symm_apply_apply]
    rw [← hadj v, hgv']
    exact hg

/-- **Surjective `C¹` Clarke generalized gradient chain rule**: if `c : H₂ → ℝ` is locally
Lipschitz at `F x`, `F : H₁ → H₂` is `C¹` at `x` (on real Hilbert spaces `H₁, H₂`), and
`fderiv ℝ F x` is surjective, then
`clarkeGradSubdiff (c ∘ F) x =
  ContinuousLinearMap.adjoint (fderiv ℝ F x) '' clarkeGradSubdiff c (F x)`. -/
theorem clarkeGradSubdiff_comp_eq_of_contDiffAt_surjective
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {c : H₂ → ℝ} {F : H₁ → H₂} {x : H₁}
    (hc : IsLocallyLipschitzAt c (F x)) (hF : ContDiffAt ℝ 1 F x)
    (hsurj : Function.Surjective (fderiv ℝ F x)) :
    clarkeGradSubdiff (c ∘ F) x =
      ContinuousLinearMap.adjoint (fderiv ℝ F x) '' clarkeGradSubdiff c (F x) :=
  clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt_surjective hc
    (hF.hasStrictFDerivAt_fderiv one_ne_zero) hsurj

end SurjectiveChainRule

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isLocallyLipschitzAt_abs (x : ℝ) : IsLocallyLipschitzAt (abs : ℝ → ℝ) x :=
  ⟨1, zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [one_mul, Real.norm_eq_abs] using abs_abs_sub_abs_le y z⟩

private lemma clarkeGradSubdiff_abs_zero :
    clarkeGradSubdiff (abs : ℝ → ℝ) 0 = Set.Icc (-1 : ℝ) 1 := by
  have h1 : clarkeSubdiff (abs : ℝ → ℝ) 0 =
      (fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc (-1) 1 := by
    rw [← clarkeJacobian_eq_clarkeSubdiff (isLocallyLipschitzAt_abs 0), clarkeJacobian_abs_zero]
  ext g
  rw [mem_clarkeGradSubdiff_iff, h1]
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨r, hr, hrg⟩
    have hval := DFunLike.congr_fun hrg (1 : ℝ)
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
      innerSL_apply_apply] at hval
    have hg_eq : r = g := by simpa using hval
    exact hg_eq ▸ hr
  · intro hg
    refine ⟨g, hg, ContinuousLinearMap.ext fun v ↦ ?_⟩
    simp [mul_comm]

private lemma innerLimitingSubdiff_abs_zero :
    innerLimitingSubdiff (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) 0 = Set.Icc (-1 : ℝ) 1 := by
  refine Subset.antisymm ?_ fun r hr ↦ ?_
  · exact (innerLimitingSubdiff_subset_clarkeGradSubdiff (isLocallyLipschitzAt_abs 0)).trans_eq
      clarkeGradSubdiff_abs_zero
  · refine innerFrechetSubdiff_subset_innerLimitingSubdiff _ 0 ?_
    rw [mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
    rw [EReal.toReal_coe, abs_zero, sub_zero, zero_add, EReal.coe_le_coe_iff]
    have hry : r * y ≤ |y| := (le_abs_self (r * y)).trans <| by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg y) (abs_le.2 hr)
    have hinner : ⟪r, y⟫_ℝ = r * y := by simp [mul_comm]
    linarith [mul_nonneg hε.le (norm_nonneg y), hinner]

/-- **Positive non-vacuity witness**: for the coordinate projection `WithLp.toLp 2 (u₀, u₁) ↦ u₀`
composed with `abs` at `0`, both the limiting subdifferential and the Clarke generalized gradient
equal the adjoint image `[-1, 1] × {0}`. -/
theorem exists_surjective_strictFDeriv_chain_witness :
    ∃ (F : WithLp 2 (ℝ × ℝ) → ℝ) (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (c : ℝ → ℝ),
      ContDiff ℝ 1 F ∧ HasStrictFDerivAt F L 0 ∧ Function.Surjective L ∧
      IsLocallyLipschitzAt c (F 0) ∧
      innerLimitingSubdiff (fun p ↦ (c (F p) : EReal)) 0 =
        ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun t ↦ (c t : EReal)) (F 0) ∧
      clarkeGradSubdiff (c ∘ F) 0 =
        ContinuousLinearMap.adjoint L '' clarkeGradSubdiff c (F 0) ∧
      innerLimitingSubdiff (fun p ↦ (c (F p) : EReal)) 0 =
        (fun r : ℝ ↦ WithLp.toLp 2 (r, (0 : ℝ))) '' Set.Icc (-1) 1 ∧
      clarkeGradSubdiff (c ∘ F) 0 =
        (fun r : ℝ ↦ WithLp.toLp 2 (r, (0 : ℝ))) '' Set.Icc (-1) 1 := by
  let L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  let F : WithLp 2 (ℝ × ℝ) → ℝ := fun p ↦ p.ofLp.1
  have hFL : F = L := rfl
  have hF_c1 : ContDiff ℝ 1 F := hFL ▸ L.contDiff
  have hF_strict : HasStrictFDerivAt F L 0 := hFL ▸ L.hasStrictFDerivAt
  have hsurj : Function.Surjective L := fun r ↦ ⟨WithLp.toLp 2 (r, (0 : ℝ)), rfl⟩
  have hlim_eq := innerLimitingSubdiff_comp_eq_of_hasStrictFDerivAt_surjective
    (isLocallyLipschitzAt_abs (F 0)) hF_strict hsurj
  have hcl_eq := clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt_surjective
    (isLocallyLipschitzAt_abs (F 0)) hF_strict hsurj
  have hadj : ∀ r : ℝ, ContinuousLinearMap.adjoint L r = WithLp.toLp 2 (r, (0 : ℝ)) := fun r ↦
    ext_inner_right ℝ fun p ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [L, WithLp.prod_inner_apply, mul_comm]
  have hF0 : F 0 = 0 := rfl
  refine ⟨F, L, abs, hF_c1, hF_strict, hsurj, isLocallyLipschitzAt_abs (F 0),
    hlim_eq, hcl_eq, ?_, ?_⟩
  · rw [hlim_eq, hF0, innerLimitingSubdiff_abs_zero]
    ext p; simp [hadj]
  · rw [hcl_eq, hF0, clarkeGradSubdiff_abs_zero]
    ext p; simp [hadj]

/-- **General orthonormal negative sharpness witness**: for any two orthonormal vectors `e₀, e₁`
in any real inner product space `H₂`, taking `F t = t • e₀` (`ContDiff ℝ 1`, non-surjective
derivative `L`) and `c u = |⟪e₀, u⟫_ℝ - ⟪e₁, u⟫_ℝ| - |⟪e₀, u⟫_ℝ|` (globally `3`-Lipschitz)
yields `innerLimitingSubdiff (c ∘ F) 0 = {0}` and `clarkeGradSubdiff (c ∘ F) 0 = {0}`, whereas
`-2 ∈ L.adjoint '' innerLimitingSubdiff c (F 0)` (approached along
`((k + 1)⁻¹) • e₀ + (2 * (k + 1)⁻¹) • e₁`), giving strict inclusions for both the limiting
subdifferential and the Clarke generalized gradient. -/
theorem exists_nonSurjective_strictFDeriv_chain_strict_of_orthonormal {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (e₀ e₁ : H₂) (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫_ℝ = 0) :
    ∃ (F : ℝ → H₂) (L : ℝ →L[ℝ] H₂) (c : H₂ → ℝ),
      ContDiff ℝ 1 F ∧ HasStrictFDerivAt F L 0 ∧ ¬ Function.Surjective L ∧
      LipschitzWith 3 c ∧
      innerLimitingSubdiff (fun t ↦ ((c ∘ F) t : EReal)) 0 = {0} ∧
      clarkeGradSubdiff (c ∘ F) 0 = {0} ∧
      (-2 : ℝ) ∈ ContinuousLinearMap.adjoint L ''
        innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F 0) ∧
      innerLimitingSubdiff (fun t ↦ ((c ∘ F) t : EReal)) 0 ⊂
        ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F 0) ∧
      clarkeGradSubdiff (c ∘ F) 0 ⊂
        ContinuousLinearMap.adjoint L '' clarkeGradSubdiff c (F 0) := by
  let L : ℝ →L[ℝ] H₂ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
  let F : ℝ → H₂ := fun t ↦ t • e₀
  have hFL : F = L := funext fun t ↦ by simp [F, L]
  have hF_c1 : ContDiff ℝ 1 F := hFL ▸ L.contDiff
  have hF_strict : HasStrictFDerivAt F L 0 := hFL ▸ L.hasStrictFDerivAt
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have horth' : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hnot_surj : ¬ Function.Surjective L := fun h ↦ by
    obtain ⟨t, ht⟩ := h e₁
    have hinner : ⟪e₀, L t⟫_ℝ = ⟪e₀, e₁⟫_ℝ := congrArg (fun u ↦ ⟪e₀, u⟫_ℝ) ht
    have hL_inner : ⟪e₀, L t⟫_ℝ = t := by
      change ⟪e₀, t • e₀⟫_ℝ = t
      rw [inner_smul_right, he₀_sq, mul_one]
    rw [hL_inner, horth] at hinner
    have he₁_zero : e₁ = 0 := by
      calc e₁ = L t := ht.symm
        _ = (0 : ℝ) • e₀ := by simp [L, hinner]
        _ = 0 := zero_smul ℝ e₀
    have hnorm0 : ‖e₁‖ = 0 := by rw [he₁_zero, norm_zero]
    linarith
  let c : H₂ → ℝ := fun u ↦ |⟪e₀, u⟫_ℝ - ⟪e₁, u⟫_ℝ| - |⟪e₀, u⟫_ℝ|
  have hc_lip : LipschitzWith 3 c := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    have h0 : |⟪e₀, u⟫_ℝ - ⟪e₀, v⟫_ℝ| ≤ ‖u - v‖ := by
      rw [← inner_sub_right]
      simpa [he₀] using abs_real_inner_le_norm e₀ (u - v)
    have h1 : |⟪e₁, u⟫_ℝ - ⟪e₁, v⟫_ℝ| ≤ ‖u - v‖ := by
      rw [← inner_sub_right]
      simpa [he₁] using abs_real_inner_le_norm e₁ (u - v)
    have hdiff1 : |(|⟪e₀, u⟫_ℝ - ⟪e₁, u⟫_ℝ| - |⟪e₀, v⟫_ℝ - ⟪e₁, v⟫_ℝ|)| ≤
        |⟪e₀, u⟫_ℝ - ⟪e₀, v⟫_ℝ| + |⟪e₁, u⟫_ℝ - ⟪e₁, v⟫_ℝ| := by
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [show (⟪e₀, u⟫_ℝ - ⟪e₁, u⟫_ℝ) - (⟪e₀, v⟫_ℝ - ⟪e₁, v⟫_ℝ) =
        (⟪e₀, u⟫_ℝ - ⟪e₀, v⟫_ℝ) - (⟪e₁, u⟫_ℝ - ⟪e₁, v⟫_ℝ) by ring]
      exact abs_sub _ _
    have hdiff2 : |(|⟪e₀, u⟫_ℝ| - |⟪e₀, v⟫_ℝ|)| ≤ |⟪e₀, u⟫_ℝ - ⟪e₀, v⟫_ℝ| :=
      abs_abs_sub_abs_le _ _
    have htri : |c u - c v| ≤
        |(|⟪e₀, u⟫_ℝ - ⟪e₁, u⟫_ℝ| - |⟪e₀, v⟫_ℝ - ⟪e₁, v⟫_ℝ|)| +
          |(|⟪e₀, u⟫_ℝ| - |⟪e₀, v⟫_ℝ|)| := by
      dsimp only [c]
      rw [show (|⟪e₀, u⟫_ℝ - ⟪e₁, u⟫_ℝ| - |⟪e₀, u⟫_ℝ|) -
          (|⟪e₀, v⟫_ℝ - ⟪e₁, v⟫_ℝ| - |⟪e₀, v⟫_ℝ|) =
        (|⟪e₀, u⟫_ℝ - ⟪e₁, u⟫_ℝ| - |⟪e₀, v⟫_ℝ - ⟪e₁, v⟫_ℝ|) -
          (|⟪e₀, u⟫_ℝ| - |⟪e₀, v⟫_ℝ|) by ring]
      exact abs_sub _ _
    norm_num
    linarith
  have hcF_zero : c ∘ F = (0 : ℝ → ℝ) := funext fun t ↦ by
    have h0 : ⟪e₀, F t⟫_ℝ = t := by
      change ⟪e₀, t • e₀⟫_ℝ = t
      rw [inner_smul_right, he₀_sq, mul_one]
    have h1 : ⟪e₁, F t⟫_ℝ = 0 := by
      change ⟪e₁, t • e₀⟫_ℝ = 0
      rw [inner_smul_right, horth', mul_zero]
    simp [c, h0, h1]
  have hcl_zero : clarkeGradSubdiff (c ∘ F) 0 = {0} := by
    rw [hcF_zero, clarkeGradSubdiff_zero]
  have hlim_zero : innerLimitingSubdiff (fun t ↦ ((c ∘ F) t : EReal)) 0 = {0} := by
    refine Subset.antisymm ?_
      (singleton_subset_iff.2 (innerFrechetSubdiff_subset_innerLimitingSubdiff _ 0 ?_))
    · have hlip0 : IsLocallyLipschitzAt (c ∘ F) 0 := by
        rw [hcF_zero]
        exact ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
      exact (innerLimitingSubdiff_subset_clarkeGradSubdiff hlip0).trans_eq hcl_zero
    · rw [mem_innerFrechetSubdiff_iff_exists_pos]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, zero_lt_one, fun t _ ↦ ?_⟩⟩
      rw [show (c ∘ F) 0 = 0 from congr_fun hcF_zero 0, EReal.toReal_coe,
        show (c ∘ F) t = 0 from congr_fun hcF_zero t, EReal.coe_le_coe_iff]
      simp only [inner_zero_left, sub_zero, zero_add, zero_sub]
      exact neg_nonpos.2 (mul_nonneg hε.le (norm_nonneg t))
  have hc_val : ∀ (seq : ℕ → H₂), Tendsto seq atTop (𝓝 (F 0)) →
      Tendsto (fun k ↦ ((c (seq k) : EReal)).toReal) atTop (𝓝 ((c (F 0) : EReal).toReal)) :=
    fun seq hseq ↦ by
      simpa only [EReal.toReal_coe, Function.comp_def] using
        (hc_lip.continuous.tendsto (F 0)).comp hseq
  have hfre_of_ev : ∀ (g : H₂) (y : H₂), c =ᶠ[𝓝 y] (innerSL ℝ g) →
      g ∈ innerFrechetSubdiff (fun z ↦ (c z : EReal)) y := fun g y hev ↦ by
    have hfd : HasFDerivAt c (innerSL ℝ g) y :=
      (innerSL ℝ g).hasFDerivAt.congr_of_eventuallyEq hev
    rw [mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hfd.isLittleO.bound hε)
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have h1 := hball (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
    change ‖c z - c y - innerSL ℝ g (z - y)‖ ≤ ε * ‖z - y‖ at h1
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
    rw [Real.norm_eq_abs, innerSL_apply_apply] at h1
    linarith [(abs_le.1 h1).1]
  have h0_seq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let g₀ : H₂ := (-2 : ℝ) • e₀ + e₁
  let u : ℕ → H₂ := fun k ↦ ((k : ℝ) + 1)⁻¹ • e₀ + (2 * ((k : ℝ) + 1)⁻¹) • e₁
  have hu_lim : Tendsto u atTop (𝓝 (F 0)) := by
    have hF0 : F 0 = (0 : ℝ) • e₀ + ((2 : ℝ) * 0) • e₁ := by simp [F]
    rw [hF0]
    exact (h0_seq.smul_const e₀).add ((h0_seq.const_mul (2 : ℝ)).smul_const e₁)
  let U : Set H₂ := {y | 0 < ⟪e₀, y⟫_ℝ ∧ ⟪e₀, y⟫_ℝ - ⟪e₁, y⟫_ℝ < 0}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (innerSL ℝ e₀).continuous).inter
      (isOpen_lt ((innerSL ℝ e₀).continuous.sub (innerSL ℝ e₁).continuous) continuous_const)
  have hu_mem : ∀ k : ℕ, u k ∈ U := fun k ↦ by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have h0 : ⟪e₀, u k⟫_ℝ = ((k : ℝ) + 1)⁻¹ := by
      dsimp only [u]
      rw [inner_add_right, inner_smul_right, inner_smul_right, he₀_sq, horth]
      ring
    have h1 : ⟪e₁, u k⟫_ℝ = 2 * ((k : ℝ) + 1)⁻¹ := by
      dsimp only [u]
      rw [inner_add_right, inner_smul_right, inner_smul_right, horth', he₁_sq]
      ring
    refine ⟨h0 ▸ hpos, ?_⟩
    rw [h0, h1]
    linarith
  have hc_ev : ∀ k : ℕ, c =ᶠ[𝓝 (u k)] (innerSL ℝ g₀) := fun k ↦
    Filter.mem_of_superset (hU_open.mem_nhds (hu_mem k)) fun y hy ↦ by
      change c y = innerSL ℝ g₀ y
      have hinner : innerSL ℝ g₀ y = -2 * ⟪e₀, y⟫_ℝ + ⟪e₁, y⟫_ℝ := by
        simp [innerSL_apply_apply, g₀]
      rw [hinner]
      dsimp only [c]
      rw [abs_of_neg hy.2, abs_of_pos hy.1]
      ring
  have hg₀_lim : g₀ ∈ innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F 0) :=
    mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun _ ↦ g₀,
        fun k ↦ hfre_of_ev g₀ (u k) (hc_ev k), hu_lim, hc_val u hu_lim, tendsto_const_nhds⟩
  have hadj_g₀ : ContinuousLinearMap.adjoint L g₀ = -2 := by
    have h1 := ContinuousLinearMap.adjoint_inner_left L (1 : ℝ) g₀
    have hL1 : L 1 = e₀ := by simp [L]
    have hR : ⟪g₀, L 1⟫_ℝ = -2 := by
      rw [hL1]
      dsimp only [g₀]
      rw [inner_add_left, inner_smul_left]
      simp only [RCLike.conj_to_real, he₀_sq, horth']
      ring
    rw [hR] at h1
    simpa [mul_comm] using h1
  let w : ℕ → H₂ := fun k ↦ ((k : ℝ) + 1)⁻¹ • e₀
  have hw_lim : Tendsto w atTop (𝓝 (F 0)) := by
    have hF0 : F 0 = (0 : ℝ) • e₀ := by simp [F]
    rw [hF0]
    exact h0_seq.smul_const e₀
  let V : Set H₂ := {y | 0 < ⟪e₀, y⟫_ℝ ∧ 0 < ⟪e₀, y⟫_ℝ - ⟪e₁, y⟫_ℝ}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const (innerSL ℝ e₀).continuous).inter
      (isOpen_lt continuous_const ((innerSL ℝ e₀).continuous.sub (innerSL ℝ e₁).continuous))
  have hw_mem : ∀ k : ℕ, w k ∈ V := fun k ↦ by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have h0 : ⟪e₀, w k⟫_ℝ = ((k : ℝ) + 1)⁻¹ := by
      dsimp only [w]
      rw [inner_smul_right, he₀_sq, mul_one]
    have h1 : ⟪e₁, w k⟫_ℝ = 0 := by
      dsimp only [w]
      rw [inner_smul_right, horth', mul_zero]
    refine ⟨h0 ▸ hpos, ?_⟩
    rw [h0, h1]
    linarith
  have hc_ev_neg : ∀ k : ℕ, c =ᶠ[𝓝 (w k)] (innerSL ℝ (-e₁)) := fun k ↦
    Filter.mem_of_superset (hV_open.mem_nhds (hw_mem k)) fun y hy ↦ by
      change c y = innerSL ℝ (-e₁) y
      have hinner : innerSL ℝ (-e₁) y = -⟪e₁, y⟫_ℝ := by
        simp [innerSL_apply_apply]
      rw [hinner]
      dsimp only [c]
      rw [abs_of_pos hy.2, abs_of_pos hy.1]
      ring
  have hneg_e₁_lim : -e₁ ∈ innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F 0) :=
    mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, w, fun _ ↦ -e₁,
        fun k ↦ hfre_of_ev (-e₁) (w k) (hc_ev_neg k), hw_lim, hc_val w hw_lim, tendsto_const_nhds⟩
  have hadj_neg_e₁ : ContinuousLinearMap.adjoint L (-e₁) = 0 := by
    have h1 := ContinuousLinearMap.adjoint_inner_left L (1 : ℝ) (-e₁)
    have hL1 : L 1 = e₀ := by simp [L]
    have hR : ⟪-e₁, L 1⟫_ℝ = 0 := by
      rw [hL1, inner_neg_left, horth', neg_zero]
    rw [hR] at h1
    simpa [mul_comm] using h1
  have hneg2_mem_lim : (-2 : ℝ) ∈ ContinuousLinearMap.adjoint L ''
      innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F 0) :=
    ⟨g₀, hg₀_lim, hadj_g₀⟩
  have hc_locLip : IsLocallyLipschitzAt c (F 0) :=
    locallyLipschitzAt_iff_isLocallyLipschitzAt.1 (hc_lip.locallyLipschitzAt (F 0))
  have hneg2_mem_cl : (-2 : ℝ) ∈ ContinuousLinearMap.adjoint L '' clarkeGradSubdiff c (F 0) :=
    ⟨g₀, innerLimitingSubdiff_subset_clarkeGradSubdiff hc_locLip hg₀_lim, hadj_g₀⟩
  have hsub_lim : innerLimitingSubdiff (fun t ↦ ((c ∘ F) t : EReal)) 0 ⊂
      ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F 0) := by
    refine ssubset_iff_subset_ne.2 ⟨?_, fun heq ↦ ?_⟩
    · rw [hlim_zero]
      exact singleton_subset_iff.2 ⟨-e₁, hneg_e₁_lim, hadj_neg_e₁⟩
    · have hmem : (-2 : ℝ) ∈ ({0} : Set ℝ) := by
        rw [← hlim_zero, heq]
        exact hneg2_mem_lim
      norm_num at hmem
  have hsub_cl : clarkeGradSubdiff (c ∘ F) 0 ⊂
      ContinuousLinearMap.adjoint L '' clarkeGradSubdiff c (F 0) := by
    refine ssubset_iff_subset_ne.2 ⟨?_, fun heq ↦ ?_⟩
    · rw [hcl_zero]
      exact singleton_subset_iff.2
        ⟨-e₁, innerLimitingSubdiff_subset_clarkeGradSubdiff hc_locLip hneg_e₁_lim, hadj_neg_e₁⟩
    · have hmem : (-2 : ℝ) ∈ ({0} : Set ℝ) := by
        rw [← hcl_zero, heq]
        exact hneg2_mem_cl
      norm_num at hmem
  exact ⟨F, L, c, hF_c1, hF_strict, hnot_surj, hc_lip, hlim_zero, hcl_zero,
    hneg2_mem_lim, hsub_lim, hsub_cl⟩

/-- **Finite-dimensional inner-product negative sharpness witness**: in any finite-dimensional
real inner product space `H₂` with `1 < Module.finrank ℝ H₂`, extracting two orthonormal basis
vectors gives `F : ℝ → H₂` (`ContDiff ℝ 1`, non-surjective derivative `L`) and a globally
`3`-Lipschitz `c : H₂ → ℝ` for which both the limiting subdifferential and the Clarke
generalized gradient chain rule inclusions are strict. -/
theorem exists_nonSurjective_strictFDeriv_chain_strict_innerProduct {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (hdim : 1 < Module.finrank ℝ H₂) :
    ∃ (F : ℝ → H₂) (L : ℝ →L[ℝ] H₂) (c : H₂ → ℝ),
      ContDiff ℝ 1 F ∧ HasStrictFDerivAt F L 0 ∧ ¬ Function.Surjective L ∧
      LipschitzWith 3 c ∧
      innerLimitingSubdiff (fun t ↦ ((c ∘ F) t : EReal)) 0 = {0} ∧
      clarkeGradSubdiff (c ∘ F) 0 = {0} ∧
      (-2 : ℝ) ∈ ContinuousLinearMap.adjoint L ''
        innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F 0) ∧
      innerLimitingSubdiff (fun t ↦ ((c ∘ F) t : EReal)) 0 ⊂
        ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F 0) ∧
      clarkeGradSubdiff (c ∘ F) 0 ⊂
        ContinuousLinearMap.adjoint L '' clarkeGradSubdiff c (F 0) := by
  let b := stdOrthonormalBasis ℝ H₂
  have hne : (⟨0, by omega⟩ : Fin (Module.finrank ℝ H₂)) ≠ ⟨1, by omega⟩ := by simp
  exact exists_nonSurjective_strictFDeriv_chain_strict_of_orthonormal
    (b ⟨0, by omega⟩) (b ⟨1, by omega⟩)
    (b.orthonormal.1 _) (b.orthonormal.1 _) (b.orthonormal.2 hne)

/-- **Euclidean `ℝ²` negative sharpness witness**: specialization of
`exists_nonSurjective_strictFDeriv_chain_strict_of_orthonormal` to the standard basis vectors of
`EuclideanSpace ℝ (Fin 2)`. -/
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
theorem exists_nonSurjective_strictFDeriv_chain_strict :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiff ℝ 1 F ∧ HasStrictFDerivAt F L 0 ∧ ¬ Function.Surjective L ∧
      LipschitzWith 3 c ∧
      innerLimitingSubdiff (fun t ↦ ((c ∘ F) t : EReal)) 0 = {0} ∧
      clarkeGradSubdiff (c ∘ F) 0 = {0} ∧
      (-2 : ℝ) ∈ ContinuousLinearMap.adjoint L ''
        innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F 0) ∧
      innerLimitingSubdiff (fun t ↦ ((c ∘ F) t : EReal)) 0 ⊂
        ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (c y : EReal)) (F 0) ∧
      clarkeGradSubdiff (c ∘ F) 0 ⊂
        ContinuousLinearMap.adjoint L '' clarkeGradSubdiff c (F 0) := by
  have hdim : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  exact exists_nonSurjective_strictFDeriv_chain_strict_innerProduct hdim

end Witnesses

end VariationalAnalysis
