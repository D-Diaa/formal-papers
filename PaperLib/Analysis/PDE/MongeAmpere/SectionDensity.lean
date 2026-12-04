/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import PaperLib.Analysis.PDE.MongeAmpere.SectionGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section Cutoffs, Logarithmic Trace Identity, and ABP Critical Density

Under standard Lean axioms, analytical building blocks on Monge–Ampère convex sections
`S_u(x₀, p₀, t)`:

* Sublevel containment, boundary-value characterization, and closure compactness
  (`convexSection_sublevel_props`).
* Global `C¹` compactly supported section cutoffs built from
  `(max (u x₀ + p₀ (x - x₀) + t₁ - u x) 0) ^ k` (`section_cutoff_props`).
* Pointwise gradient and cofactor-Hessian trace identity for `log (v + ε)`
  (`mongeAmpere_log_trace_identity`), plus the trace identity `tr(cof(D²u) D²u) = n det D²u`
  and weighted PSD quadratic-form absorption (`two_dotProduct_mulVec_le_of_posSemidef`).
* **ABP critical density theorem** (`exists_abp_critical_density_convexSection`): a nonnegative
  classical solution `v ∈ C²(S₁)` of `L_{u, b} v = f` on a normalized section `S₁` that drops
  below `s > 0` on at most `μ₀ |S_{1/2}|` with `‖f‖_{Lⁿ(S₁)} ≤ δ₀ s` satisfies `v > s / 4` on
  `S_{1/4}`.

## Main declarations

* `PaperLib.PDE.convexSection_sublevel_props`
* `PaperLib.PDE.section_cutoff_props`
* `PaperLib.PDE.mongeAmpere_log_trace_identity`
* `PaperLib.PDE.trace_mongeAmpereCofactor_mul_hessian`
* `PaperLib.PDE.two_dotProduct_mulVec_le_of_posSemidef`
* `PaperLib.PDE.exists_abp_critical_density_convexSection`
-/

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti (convexSection convexSection_subset convex_convexSection isOpen_convexSection
  mem_convexSection_iff)
open TauCeti.PDE
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Sublevel geometry, section cutoffs, and logarithmic chain rule -/

/-- Containment, compactness, and boundary-value properties of sublevel Monge–Ampère sections
`S_u(x₀, p₀, t) = {z ∈ Ω | u z < u x₀ + p₀ (z - x₀) + t}`. -/
public theorem convexSection_sublevel_props {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu_cont : ContinuousOn u Ω)
    (x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hSb₂ : Bornology.IsBounded (convexSection Ω u x₀ p₀ t₂))
    (hScl₂ : closure (convexSection Ω u x₀ p₀ t₂) ⊆ Ω) :
    convexSection Ω u x₀ p₀ t₁ ⊆ convexSection Ω u x₀ p₀ t₂ ∧
      closure (convexSection Ω u x₀ p₀ t₁) ⊆ convexSection Ω u x₀ p₀ t₂ ∧
      (∀ z ∈ frontier (convexSection Ω u x₀ p₀ t₁), u z = u x₀ + p₀ (z - x₀) + t₁) ∧
      IsCompact (closure (convexSection Ω u x₀ p₀ t₁)) := by
  set S₁ := convexSection Ω u x₀ p₀ t₁
  set S₂ := convexSection Ω u x₀ p₀ t₂
  have hsub : S₁ ⊆ S₂ := fun z hz ↦ by
    rw [mem_convexSection_iff] at hz ⊢
    exact ⟨hz.1, by linarith⟩
  have hcl_Ω : closure S₁ ⊆ Ω := (closure_mono hsub).trans hScl₂
  have hp₀_cont : Continuous p₀ := p₀.continuous_of_finiteDimensional
  have hu_le : ∀ z ∈ closure S₁, u z ≤ u x₀ + p₀ (z - x₀) + t₁ := fun z hz ↦ by
    have hcont : ContinuousAt u z := hu_cont.continuousAt (hΩ.mem_nhds (hcl_Ω hz))
    have haff : ContinuousAt (fun y ↦ u x₀ + p₀ (y - x₀) + t₁) z :=
      ((continuous_const.add (hp₀_cont.comp (continuous_id.sub continuous_const))).add
        continuous_const).continuousAt
    rw [mem_closure_iff_seq_limit] at hz
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := hz
    exact le_of_tendsto_of_tendsto (hcont.tendsto.comp hseq_lim) (haff.tendsto.comp hseq_lim)
      (Eventually.of_forall fun m ↦ (mem_convexSection_iff.mp (hseq_mem m)).2.le)
  have hcl_sub : closure S₁ ⊆ S₂ := fun z hz ↦ by
    rw [mem_convexSection_iff]
    exact ⟨hcl_Ω hz, (hu_le z hz).trans_lt (by linarith)⟩
  have hfr : ∀ z ∈ frontier S₁, u z = u x₀ + p₀ (z - x₀) + t₁ := fun z hz ↦ by
    have hS₁o : IsOpen S₁ := isOpen_convexSection hΩ hu_cont hp₀_cont
    have hcl_z : z ∈ closure S₁ := hz.1
    have hnot : z ∉ S₁ := by simpa [hS₁o.interior_eq] using hz.2
    have hge : u x₀ + p₀ (z - x₀) + t₁ ≤ u z := by
      by_contra hlt; push Not at hlt
      exact hnot (mem_convexSection_iff.mpr ⟨hcl_Ω hcl_z, hlt⟩)
    exact le_antisymm (hu_le z hcl_z) hge
  have hcomp : IsCompact (closure S₁) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, (hSb₂.subset hsub).closure⟩
  exact ⟨hsub, hcl_sub, hfr, hcomp⟩

/-- The positive-part power `t ↦ (max t 0) ^ k` (`k ≥ 2`) has derivative `k (max t 0) ^ (k - 1)`. -/
private lemma hasDerivAt_max_zero_pow {k : ℕ} (hk : 2 ≤ k) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ k) ((k : ℝ) * (max s 0) ^ (k - 1)) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : (fun t : ℝ ↦ (max t 0) ^ k) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun t ht ↦ by
        simp [max_eq_right (le_of_lt ht), zero_pow (by omega : k ≠ 0)]
    have hval : (k : ℝ) * (max s 0) ^ (k - 1) = 0 := by
      simp [max_eq_right hlt.le, zero_pow (by omega : k - 1 ≠ 0)]
    rw [hval]
    exact (hasDerivAt_const s 0).congr_of_eventuallyEq hev
  · rw [max_self, zero_pow (by omega : k - 1 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ (k - 1)) (fun t ↦ ?_) ?_
    · simp only [zero_add, max_self, zero_pow (by omega : k ≠ 0), sub_zero, smul_eq_mul]
      by_cases ht : t = 0
      · subst ht; simp [zero_pow (by omega : k ≠ 0), zero_pow (by omega : k - 1 ≠ 0)]
      · rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
        have hmax_le : |max t 0| ≤ |t| := by
          rcases le_total t 0 with hle | hge
          · simp [max_eq_right hle]
          · simp [max_eq_left hge]
        calc |t|⁻¹ * |max t 0| ^ k ≤ |t|⁻¹ * |t| ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hmax_le k) (by positivity)
          _ = |t| ^ (k - 1) := by
              have hpow : |t| ^ k = |t| * |t| ^ (k - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
              rw [hpow, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    · have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (k - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 (|0| ^ (k - 1))) :=
        ((continuous_abs.pow (k - 1)).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [zero_pow (by omega : k - 1 ≠ 0)] using h0
  · have hev : (fun t : ℝ ↦ (max t 0) ^ k) =ᶠ[𝓝 s] fun t ↦ t ^ k :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun t ht ↦ by
        simp [max_eq_left (le_of_lt ht)]
    simpa [max_eq_left hgt.le] using (hasDerivAt_pow k s).congr_of_eventuallyEq hev

/-- Global `C¹` cutoff `(max (u x₀ + p₀ (x - x₀) + t₁ - u x) 0) ^ k` (`k ≥ 2`) extended by `0`
outside `G₀ = S_u(x₀, p₀, t₂)` for any levels `t₁ < t₂`. -/
public theorem section_cutoff_props {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu_cd : ContDiffOn ℝ 1 u Ω)
    (x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hSb₂ : Bornology.IsBounded (convexSection Ω u x₀ p₀ t₂))
    (hScl₂ : closure (convexSection Ω u x₀ p₀ t₂) ⊆ Ω)
    {k : ℕ} (hk : 2 ≤ k) :
    let G₀ := convexSection Ω u x₀ p₀ t₂
    let η : EuclideanSpace ℝ (Fin n) → ℝ :=
      G₀.indicator fun x ↦ (max (u x₀ + p₀ (x - x₀) + t₁ - u x) 0) ^ k
    ContDiff ℝ 1 η ∧ HasCompactSupport η ∧ tsupport η ⊆ G₀ ∧
      ∀ x ∈ G₀,
        ∇ η x = ((k : ℝ) * (max (u x₀ + p₀ (x - x₀) + t₁ - u x) 0) ^ (k - 1)) •
          (∇ (p₀ : EuclideanSpace ℝ (Fin n) → ℝ) 0 - ∇ u x) := by
  intro G₀ η
  set S₁ := convexSection Ω u x₀ p₀ t₁
  have hp₀_cont : Continuous p₀ := p₀.continuous_of_finiteDimensional
  let p₀L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := p₀.toContinuousLinearMap
  have hG₀o : IsOpen G₀ := isOpen_convexSection hΩ hu_cd.continuousOn hp₀_cont
  obtain ⟨_, hcl₁_G₀, _, hcomp₁⟩ :=
    convexSection_sublevel_props hΩ hu_cd.continuousOn x₀ p₀ ht₁₂ hSb₂ hScl₂
  have hsupp_sub : Function.support η ⊆ S₁ := fun x hx ↦ by
    by_cases hxG : x ∈ G₀
    · have hne : (max (u x₀ + p₀ (x - x₀) + t₁ - u x) 0) ^ k ≠ 0 := by
        simp only [Function.mem_support, η, Set.indicator_of_mem hxG] at hx
        exact hx
      have hpos : 0 < u x₀ + p₀ (x - x₀) + t₁ - u x := by
        by_contra hle; push Not at hle
        rw [max_eq_right hle, zero_pow (by omega : k ≠ 0)] at hne
        exact hne rfl
      have hxΩ : x ∈ Ω := (mem_convexSection_iff.mp hxG).1
      exact mem_convexSection_iff.mpr ⟨hxΩ, by linarith⟩
    · exact absurd (by simp [η, Set.indicator_of_notMem hxG]) hx
  have htsupp_G₀ : tsupport η ⊆ G₀ := (closure_mono hsupp_sub).trans hcl₁_G₀
  have hcs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hcomp₁ (hsupp_sub.trans subset_closure)
  have hφ1 : ContDiff ℝ 1 (fun t : ℝ ↦ (max t 0) ^ k) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_max_zero_pow hk s).differentiableAt, ?_⟩
    have hdeq : deriv (fun t : ℝ ↦ (max t 0) ^ k) = fun s ↦ (k : ℝ) * (max s 0) ^ (k - 1) :=
      funext fun s ↦ (hasDerivAt_max_zero_pow hk s).deriv
    rw [hdeq]; fun_prop
  have haff_eq : (fun y ↦ u x₀ + p₀ (y - x₀) + t₁) =
      fun y ↦ (u x₀ - p₀ x₀ + t₁) + p₀L y := by
    ext y; simp [p₀L, map_sub]; ring
  have hcd : ContDiff ℝ 1 η := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxG : x ∈ G₀
    · have hu_at : ContDiffAt ℝ 1 u x := hu_cd.contDiffAt (hΩ.mem_nhds (convexSection_subset hxG))
      have haff_at : ContDiffAt ℝ 1 (fun y ↦ u x₀ + p₀ (y - x₀) + t₁) x := by
        rw [haff_eq]
        exact contDiffAt_const.add p₀L.contDiff.contDiffAt
      have hcomp : ContDiffAt ℝ 1 (fun y ↦ (max (u x₀ + p₀ (y - x₀) + t₁ - u y) 0) ^ k) x :=
        hφ1.contDiffAt.comp x (haff_at.sub hu_at)
      exact hcomp.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hG₀o.mem_nhds hxG) fun y hy ↦ Set.indicator_of_mem hy _)
    · have hx_not : x ∉ closure S₁ := fun h ↦ hxG (hcl₁_G₀ h)
      have hev : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx_not) fun y hy ↦ by
          by_contra hne
          exact hy (subset_closure (hsupp_sub hne))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨hcd, hcs, htsupp_G₀, fun x hxG ↦ ?_⟩
  have hu_at : DifferentiableAt ℝ u x :=
    (hu_cd.contDiffAt (hΩ.mem_nhds (convexSection_subset hxG))).differentiableAt one_ne_zero
  have haff_fd : HasFDerivAt (fun y ↦ u x₀ + p₀ (y - x₀) + t₁) p₀L x := by
    rw [haff_eq]
    exact p₀L.hasFDerivAt.const_add (u x₀ - p₀ x₀ + t₁)
  have hsub_fd : HasFDerivAt (fun y ↦ u x₀ + p₀ (y - x₀) + t₁ - u y) (p₀L - fderiv ℝ u x) x :=
    haff_fd.sub hu_at.hasFDerivAt
  have hcomp_fd :=
    (hasDerivAt_max_zero_pow hk (u x₀ + p₀ (x - x₀) + t₁ - u x)).comp_hasFDerivAt x hsub_fd
  have hη_fd : HasFDerivAt η
      (((k : ℝ) * (max (u x₀ + p₀ (x - x₀) + t₁ - u x) 0) ^ (k - 1)) • (p₀L - fderiv ℝ u x)) x :=
    hcomp_fd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hG₀o.mem_nhds hxG) fun y hy ↦ Set.indicator_of_mem hy _)
  have hp₀_fd : fderiv ℝ (p₀ : EuclideanSpace ℝ (Fin n) → ℝ) 0 = p₀L :=
    p₀L.hasFDerivAt.fderiv
  refine ext_inner_right ℝ fun ξ ↦ ?_
  rw [inner_gradient_left (𝕜 := ℝ), hη_fd.fderiv, smul_apply, sub_apply,
    smul_eq_mul, inner_smul_left, RCLike.conj_to_real, inner_sub_left,
    inner_gradient_left (𝕜 := ℝ), inner_gradient_left (𝕜 := ℝ), hp₀_fd]

/-- Pointwise gradient and cofactor-Hessian trace identity for `w = log (v + ε)`. -/
public theorem mongeAmpere_log_trace_identity {n : ℕ}
    {G₀ : Set (EuclideanSpace ℝ (Fin n))} (hG₀ : IsOpen G₀)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ 2 v G₀)
    (hv_nn : ∀ x ∈ G₀, 0 ≤ v x) {ε : ℝ} (hε : 0 < ε) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log (v x + ε)
    ContDiffOn ℝ 2 w G₀ ∧
      (∀ x ∈ G₀, ∇ w x = (v x + ε)⁻¹ • ∇ v x) ∧
      ∀ x ∈ G₀,
        (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace =
          (v x + ε)⁻¹ * (mongeAmpereCofactor u x * mongeAmpereHessian v x).trace -
            WithLp.ofLp (∇ w x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x)) := by
  intro w
  have hw_cd : ContDiffOn ℝ 2 w G₀ := fun x hx ↦
    (((hv.contDiffAt (hG₀.mem_nhds hx)).add contDiffAt_const).log
      (add_pos_of_nonneg_of_pos (hv_nn x hx) hε).ne').contDiffWithinAt
  have hfd_w : ∀ x ∈ G₀, fderiv ℝ w x = (v x + ε)⁻¹ • fderiv ℝ v x := fun x hx ↦ by
    have hv_at : DifferentiableAt ℝ v x :=
      (hv.contDiffAt (hG₀.mem_nhds hx)).differentiableAt two_ne_zero
    have hpos : 0 < v x + ε := add_pos_of_nonneg_of_pos (hv_nn x hx) hε
    have h1 : HasFDerivAt (fun y ↦ v y + ε) (fderiv ℝ v x) x := hv_at.hasFDerivAt.add_const ε
    exact ((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt x h1).fderiv
  have hgrad_w : ∀ x ∈ G₀, ∇ w x = (v x + ε)⁻¹ • ∇ v x := fun x hx ↦ by
    refine ext_inner_right ℝ fun ξ ↦ ?_
    rw [inner_gradient_left (𝕜 := ℝ), hfd_w x hx, smul_apply, smul_eq_mul,
      ← inner_gradient_left (𝕜 := ℝ), inner_smul_left, RCLike.conj_to_real]
  refine ⟨hw_cd, hgrad_w, fun x hx ↦ ?_⟩
  have hpos : 0 < v x + ε := add_pos_of_nonneg_of_pos (hv_nn x hx) hε
  have hv_at : ContDiffAt ℝ 2 v x := hv.contDiffAt (hG₀.mem_nhds hx)
  have hw_at : ContDiffAt ℝ 2 w x := hw_cd.contDiffAt (hG₀.mem_nhds hx)
  have hhess_entry : ∀ i j : Fin n,
      mongeAmpereHessian w x i j =
        (v x + ε)⁻¹ * mongeAmpereHessian v x i j - (∇ w x) i * (∇ w x) j := fun i j ↦ by
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have hfd_eval : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffAt ℝ 2 g x →
        fderiv ℝ (fun y ↦ fderiv ℝ g y ej) x ei = mongeAmpereHessian g x i j := fun g hg ↦ by
      have hg1 : DifferentiableAt ℝ (fderiv ℝ g) x :=
        (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x
        hg1.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ ej) ∘ fderiv ℝ g) x ei = _
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        mongeAmpereHessian_apply]
    have hev : (fun y ↦ fderiv ℝ w y ej) =ᶠ[𝓝 x] fun y ↦ (v y + ε)⁻¹ * fderiv ℝ v y ej :=
      Filter.eventually_of_mem (hG₀.mem_nhds hx) fun y hy ↦ by
        dsimp only
        rw [hfd_w y hy, smul_apply, smul_eq_mul]
    have hd1 : DifferentiableAt ℝ (fun y ↦ (v y + ε)⁻¹) x :=
      ((hv_at.differentiableAt two_ne_zero).add (differentiableAt_const ε)).inv hpos.ne'
    have hd2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y ej) x := by
      have hg1 : DifferentiableAt ℝ (fderiv ℝ v) x :=
        (hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact (ContinuousLinearMap.apply ℝ ℝ ej).differentiableAt.comp x hg1
    have hfd_inv : fderiv ℝ (fun y ↦ (v y + ε)⁻¹) x ei = -((v x + ε) ^ 2)⁻¹ * (∇ v x) i := by
      have h1 : HasFDerivAt (fun y ↦ v y + ε) (fderiv ℝ v x) x :=
        (hv_at.differentiableAt two_ne_zero).hasFDerivAt.add_const ε
      have h2 := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x h1
      change fderiv ℝ ((fun t : ℝ ↦ t⁻¹) ∘ fun y ↦ v y + ε) x ei = _
      rw [h2.fderiv, smul_apply, smul_eq_mul, ← inner_gradient_left (𝕜 := ℝ),
        EuclideanSpace.inner_single_right]
      simp
    rw [← hfd_eval w hw_at, hev.fderiv_eq, fderiv_fun_mul hd1 hd2]
    change (v x + ε)⁻¹ * fderiv ℝ (fun y ↦ fderiv ℝ v y ej) x ei +
      fderiv ℝ v x ej * fderiv ℝ (fun y ↦ (v y + ε)⁻¹) x ei = _
    rw [hfd_eval v hv_at, hfd_inv, ← inner_gradient_left (𝕜 := ℝ),
      EuclideanSpace.inner_single_right, hgrad_w x hx]
    simp only [PiLp.smul_apply, smul_eq_mul, one_mul, conj_trivial]
    rw [← inv_pow]
    ring
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hhess_entry,
    mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise trace identity `tr(cof(D²u) D²u) = n · det(D²u)`. -/
public theorem trace_mongeAmpereCofactor_mul_hessian {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (mongeAmpereCofactor u x * mongeAmpereHessian u x).trace = (n : ℝ) * mongeAmpereDet u x := by
  rw [mongeAmpereCofactor_def, Matrix.adjugate_mul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, det_mongeAmpereHessian, mul_comm]

/-- Weighted PSD bilinear Young inequality: for `U.PosSemidef` and `t > 0`,
`2 * (a ⬝ᵥ (U *ᵥ c)) ≤ t * (a ⬝ᵥ (U *ᵥ a)) + t⁻¹ * (c ⬝ᵥ (U *ᵥ c))`. -/
public theorem two_dotProduct_mulVec_le_of_posSemidef {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef) {t : ℝ} (ht : 0 < t)
    (a c : Fin n → ℝ) :
    2 * (a ⬝ᵥ (U *ᵥ c)) ≤ t * (a ⬝ᵥ (U *ᵥ a)) + t⁻¹ * (c ⬝ᵥ (U *ᵥ c)) := by
  have hsymm : Uᵀ = U := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU.isHermitian.eq
  have hcomm : c ⬝ᵥ (U *ᵥ a) = a ⬝ᵥ (U *ᵥ c) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  have hnn : 0 ≤ (t • a - c) ⬝ᵥ (U *ᵥ (t • a - c)) := by
    simpa [star_trivial] using hU.dotProduct_mulVec_nonneg (t • a - c)
  have hexp : (t • a - c) ⬝ᵥ (U *ᵥ (t • a - c)) =
      t ^ 2 * (a ⬝ᵥ (U *ᵥ a)) - 2 * t * (a ⬝ᵥ (U *ᵥ c)) + (c ⬝ᵥ (U *ᵥ c)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomm]
    ring
  have hmul : 2 * t * (a ⬝ᵥ (U *ᵥ c)) ≤ t ^ 2 * (a ⬝ᵥ (U *ᵥ a)) + (c ⬝ᵥ (U *ᵥ c)) := by
    linarith
  have hinv := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr ht).le
  have hL : 2 * (a ⬝ᵥ (U *ᵥ c)) = t⁻¹ * (2 * t * (a ⬝ᵥ (U *ᵥ c))) := by
    rw [← mul_assoc, mul_left_comm t⁻¹ 2 t, inv_mul_cancel₀ ht.ne', mul_one]
  have hR : t⁻¹ * (t ^ 2 * (a ⬝ᵥ (U *ᵥ a)) + (c ⬝ᵥ (U *ᵥ c))) =
      t * (a ⬝ᵥ (U *ᵥ a)) + t⁻¹ * (c ⬝ᵥ (U *ᵥ c)) := by
    rw [mul_add, ← mul_assoc, sq, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  linarith

/-- Convex-power splitting `(a + b) ^ n ≤ 2 ^ (n - 1) (a ^ n + b ^ n)` for `a, b ≥ 0`, `n ≥ 1`. -/
private lemma add_pow_le_two_pow_mul_add_pow {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ n ≤ (2 : ℝ) ^ (n - 1) * (a ^ n + b ^ n) := by
  have hc := (convexOn_pow n).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using hc)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
  have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hL : (2 : ℝ) ^ n * (1 / 2 * a + 1 / 2 * b) ^ n = (a + b) ^ n := by
    rw [← mul_pow]; congr 1; ring
  have hR : (2 : ℝ) ^ n * (1 / 2 * a ^ n + 1 / 2 * b ^ n) =
      (2 : ℝ) ^ (n - 1) * (a ^ n + b ^ n) := by
    rw [h2]; ring
  linarith

/-! ### Section 2: ABP critical density theorem on normalized sections -/

/-- **ABP critical density theorem on normalized sections.** Given `n ≥ 1`, `0 < ρ₁ ≤ ρ₂`,
`0 < lam ≤ Lam`, and `M ≥ 0`, there exist universal constants `μ₀, δ₀ > 0` such that if a
nonnegative classical solution `v ∈ C²(S₁)` of `L_{u, b} v = f` on a normalized section
`ball 0 ρ₁ ⊆ S_u(0, 1) ⊆ ball 0 ρ₂` (`u 0 = 0`, `∇ u 0 = 0`) satisfies
`volume.real {p ∈ S_{1/2} | v p < s} ≤ μ₀ * volume.real S_{1/2}` and `‖f‖_{Lⁿ(S₁)} ≤ δ₀ * s`
for some `s > 0`, then `s / 4 < v x` for every `x ∈ S_{1/4}`. -/
public theorem exists_abp_critical_density_convexSection {n : ℕ} (hn : 0 < n)
    {ρ₁ ρ₂ lam Lam M : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M) :
    ∃ (μ₀ δ₀ : ℝ), 0 < μ₀ ∧ 0 < δ₀ ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {s : ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        u 0 = 0 → ∇ u 0 = 0 →
        (∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam) →
        ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ⊆ convexSection Ω u 0 0 1 →
        convexSection Ω u 0 0 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂ →
        closure (convexSection Ω u 0 0 (3 / 4)) ⊆ Ω →
        (∀ p ∈ convexSection Ω u 0 0 1, ‖b p‖ ≤ M) →
        MemLp f n (volume.restrict (convexSection Ω u 0 0 1)) →
        ContDiffOn ℝ 2 v (convexSection Ω u 0 0 1) →
        (∀ p ∈ convexSection Ω u 0 0 1, 0 ≤ v p) →
        (∀ p ∈ convexSection Ω u 0 0 1, linearizedMongeAmpereDriftOp u b v p = f p) →
        0 < s →
        volume.real {p ∈ convexSection Ω u 0 0 (1 / 2) | v p < s} ≤
          μ₀ * volume.real (convexSection Ω u 0 0 (1 / 2)) →
        (eLpNorm f n (volume.restrict (convexSection Ω u 0 0 1))).toReal ≤ δ₀ * s →
        ∀ x ∈ convexSection Ω u 0 0 (1 / 4), s / 4 < v x := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ₁₂
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  obtain ⟨_, L₁, _, hL₁, hgrad12⟩ := exists_ball_subset_and_norm_gradient_le_convexSection hn
    hρ₁ hlam hlamLam (t₁ := 1 / 2) (t₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set R₀ : ℝ := 1 / (16 * ρ₂)
  have hR₀ : 0 < R₀ := by positivity
  set c : ℝ := (2 : ℝ) ^ (n - 1) / ((n : ℝ) ^ n * lam ^ (n - 1))
  have hc : 0 < c := by positivity
  set K_g : ℝ := (n : ℝ) * Lam + M * L₁
  have hK_g : 0 ≤ K_g := by positivity
  set C₁ : ℝ := c * (M ^ n + (R₀ ^ n)⁻¹ * (2 : ℝ) ^ (n - 1) * K_g ^ n)
  set C₂ : ℝ := c * (R₀ ^ n)⁻¹ * (2 : ℝ) ^ (n - 1)
  set A₁ : ℝ := C₁ * (ρ₂ ^ n * ω) + 1
  set A₂ : ℝ := C₂ + 1
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set μ₀ : ℝ := (ω * Real.log 2) / (4 * A₁)
  set δ₀ : ℝ := 2 * ((ω * Real.log 2) / (4 * A₂)) ^ (n : ℝ)⁻¹
  have hμ₀ : 0 < μ₀ := by positivity
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨μ₀, δ₀, hμ₀, hδ₀, fun {Ω u v f b s} hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet
      hball₁ hball₂ hScl34 hb hf hv_cd hv_nn heq hs hmeas hN x₀ hx₀ ↦ ?_⟩
  set S₁ := convexSection Ω u 0 0 1
  set G := convexSection Ω u 0 0 (1 / 2)
  set S₃₄ := convexSection Ω u 0 0 (3 / 4)
  have hS₁o : IsOpen S₁ := isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
  have hGo : IsOpen G := isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
  have hS₁b : Bornology.IsBounded S₁ := isBounded_ball.subset hball₂
  have hS₃₄b : Bornology.IsBounded S₃₄ := hS₁b.subset fun p hp ↦ by
    rw [mem_convexSection_iff] at hp ⊢
    exact ⟨hp.1, by simp [hu0] at hp ⊢; linarith⟩
  have hGb : Bornology.IsBounded G := hS₁b.subset fun p hp ↦ by
    rw [mem_convexSection_iff] at hp ⊢
    exact ⟨hp.1, by simp [hu0] at hp ⊢; linarith⟩
  obtain ⟨hG_S34, hclG_S34, hfrG, _⟩ :=
    convexSection_sublevel_props hΩ hu_cd.continuousOn 0 0 (by norm_num : (1 / 2 : ℝ) < 3 / 4)
      hS₃₄b hScl34
  have hfrG' : ∀ z ∈ frontier G, u z = 1 / 2 := fun z hz ↦ by
    simpa [hu0] using hfrG z hz
  have hS34_S1 : S₃₄ ⊆ S₁ := fun p hp ↦ by
    rw [mem_convexSection_iff] at hp ⊢
    exact ⟨hp.1, by simp [hu0] at hp ⊢; linarith⟩
  have hclG_S1 : closure G ⊆ S₁ := hclG_S34.trans hS34_S1
  have hG_S1 : G ⊆ S₁ := hG_S34.trans hS34_S1
  have hG_Ω : G ⊆ Ω := convexSection_subset
  have hgrad_bd : ∀ p ∈ G, ‖∇ u p‖ ≤ L₁ :=
    (hgrad12 hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet hball₁ hScl34).2
  set v₁ : EuclideanSpace ℝ (Fin n) → ℝ := (2 * s)⁻¹ • v
  set f₁ : EuclideanSpace ℝ (Fin n) → ℝ := (2 * s)⁻¹ • f
  have h2s : 0 < 2 * s := by positivity
  have hv₁_cd : ContDiffOn ℝ 2 v₁ S₁ := hv_cd.const_smul (2 * s)⁻¹
  have hv₁_nn : ∀ p ∈ S₁, 0 ≤ v₁ p := fun p hp ↦ mul_nonneg (by positivity) (hv_nn p hp)
  have hf₁_eq : ∀ p ∈ S₁, linearizedMongeAmpereDriftOp u b v₁ p = f₁ p := fun p hp ↦ by
    rw [show v₁ = (2 * s)⁻¹ • v from rfl, linearizedMongeAmpereDriftOp_smul, heq p hp]; rfl
  have hf₁_lp : MemLp f₁ n (volume.restrict S₁) := hf.const_smul (2 * s)⁻¹
  have hN₁ : (eLpNorm f₁ n (volume.restrict S₁)).toReal ≤ δ₀ / 2 := by
    have hnorm := eLpNorm_const_smul (2 * s)⁻¹ f n (volume.restrict S₁)
    rw [Real.eNorm_eq_ofReal (by positivity)] at hnorm
    rw [show f₁ = (2 * s)⁻¹ • f from rfl, hnorm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    calc (2 * s)⁻¹ * (eLpNorm f n (volume.restrict S₁)).toReal
        ≤ (2 * s)⁻¹ * (δ₀ * s) := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = δ₀ / 2 := by field_simp [hs.ne']
  by_contra hle; push Not at hle
  have hv₁_x₀ : v₁ x₀ ≤ 1 / 8 := by
    change (2 * s)⁻¹ * v x₀ ≤ 1 / 8
    rw [inv_mul_le_iff₀ h2s]; linarith
  have hx₀G : x₀ ∈ G := by
    rw [mem_convexSection_iff] at hx₀ ⊢
    exact ⟨hx₀.1, by simp [hu0] at hx₀ ⊢; linarith⟩
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ (1 / 2 - u p) - v₁ p
  have hw_cd : ContDiffOn ℝ 2 w G :=
    (contDiffOn_const.sub (hu_cd.mono hG_Ω)).sub (hv₁_cd.mono hG_S1)
  have hw_cont : ContinuousOn w (closure G) :=
    (continuousOn_const.sub
      (hu_cd.continuousOn.mono (hclG_S1.trans convexSection_subset))).sub
      (hv₁_cd.continuousOn.mono hclG_S1)
  have hw_bdry : ∀ z ∈ frontier G, w z ≤ 0 := fun z hz ↦ by
    have hzS₁ : z ∈ S₁ := hclG_S1 hz.1
    have huz : u z = 1 / 2 := hfrG' z hz
    have hvz : 0 ≤ v₁ z := hv₁_nn z hzS₁
    simp only [w, huz, sub_self, zero_sub, neg_nonpos]; exact hvz
  have hw_x₀ : 1 / 8 < w x₀ := by
    have hux₀ := mem_convexSection_iff.mp hx₀
    simp only [hu0, LinearMap.zero_apply, sub_zero, zero_add] at hux₀
    simp only [w]; linarith
  have hdiam_le : diam G ≤ 2 * ρ₂ := by
    refine diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦ ?_
    have hyb : ‖y‖ < ρ₂ := by simpa [mem_ball_zero_iff] using hball₂ (hG_S1 hy)
    have hzb : ‖z‖ < ρ₂ := by simpa [mem_ball_zero_iff] using hball₂ (hG_S1 hz)
    rw [dist_eq_norm]; exact (norm_sub_le y z).trans (by linarith)
  have hdiam_pos : 0 < diam G := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hGo x₀ hx₀G
    let y' : EuclideanSpace ℝ (Fin n) := x₀ + (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
    have hy' : y' ∈ G := hball (by
      rw [mem_ball, dist_eq_norm, show y' - x₀ = (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1 by
        simp [y']]
      simpa [norm_smul, abs_of_pos hε] using half_lt_self hε)
    have hd : 0 < dist y' x₀ := by
      rw [dist_eq_norm, show y' - x₀ = (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1 by simp [y']]
      simp [norm_smul, abs_of_pos hε, half_pos hε]
    exact hd.trans_le (dist_le_diam_of_mem hGb hy' hx₀G)
  have hR₀_lt : R₀ < (w x₀ - 0) / diam G := by
    rw [sub_zero, lt_div_iff₀ hdiam_pos]
    calc R₀ * diam G ≤ R₀ * (2 * ρ₂) := mul_le_mul_of_nonneg_left hdiam_le hR₀.le
      _ = 1 / 8 := by simp only [R₀]; field_simp [hρ₂.ne']; ring
      _ < w x₀ := hw_x₀
  set Γ₀ : Set (EuclideanSpace ℝ (Fin n)) := upperContactSet w G ∩ (∇ w ⁻¹' ball 0 R₀)
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin n)) R₀ ⊆ ∇ w '' Γ₀ := by
    have h1 := ball_subset_image_gradient_upperContactSet hGb hGo hw_cont
      (hw_cd.differentiableOn two_ne_zero) hw_bdry hx₀G
    have h2 : ball (0 : EuclideanSpace ℝ (Fin n)) R₀ ⊆ ∇ w '' upperContactSet w G :=
      (Metric.ball_subset_ball hR₀_lt.le).trans h1
    rw [Set.image_inter_preimage]
    exact Set.subset_inter h2 Subset.rfl
  have hΓ₀_m : MeasurableSet Γ₀ := by
    have h1 : MeasurableSet (upperContactSet w G) :=
      measurableSet_upperContactSet hGo (hw_cd.of_le (by norm_num))
    have hgrad_cont : ContinuousOn (∇ w) G := fun y hy ↦
      ((hw_cd.contDiffAt (hGo.mem_nhds hy)).gradient_right (m := 0) (by norm_num)).continuousAt
        |>.continuousWithinAt
    have hopen : IsOpen (G ∩ ∇ w ⁻¹' ball 0 R₀) :=
      hgrad_cont.isOpen_inter_preimage hGo isOpen_ball
    have heq_set : Γ₀ = upperContactSet w G ∩ (G ∩ ∇ w ⁻¹' ball 0 R₀) := by
      ext y; exact ⟨fun h ↦ ⟨h.1, upperContactSet_subset h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    rw [heq_set]
    exact h1.inter hopen.measurableSet
  have hΓ₀_sub : Γ₀ ⊆ {p ∈ G | v p < s} := fun y hy ↦ by
    have hyG : y ∈ G := upperContactSet_subset hy.1
    have hsup := ((mem_upperContactSet_iff_gradient hGo
      (hw_cd.differentiableOn two_ne_zero)).mp hy.1).2 x₀ hx₀G
    have hnorm_grad : ‖∇ w y‖ < R₀ := by simpa [mem_ball_zero_iff] using hy.2
    have hdist_x₀y : ‖x₀ - y‖ ≤ 2 * ρ₂ := by
      rw [← dist_eq_norm]; exact (dist_le_diam_of_mem hGb hx₀G hyG).trans hdiam_le
    have hinner : ⟪∇ w y, x₀ - y⟫_ℝ < 1 / 8 := by
      calc ⟪∇ w y, x₀ - y⟫_ℝ ≤ ‖∇ w y‖ * ‖x₀ - y‖ := real_inner_le_norm _ _
        _ ≤ ‖∇ w y‖ * (2 * ρ₂) := mul_le_mul_of_nonneg_left hdist_x₀y (norm_nonneg _)
        _ < R₀ * (2 * ρ₂) := mul_lt_mul_of_pos_right hnorm_grad (by positivity)
        _ = 1 / 8 := by simp only [R₀]; field_simp [hρ₂.ne']; ring
    have hwy_pos : 0 < w y := by linarith
    have huy_nn : 0 ≤ u y := by
      have htan := convexOn_tangent_plane_le hΩ hu_cd hu_conv h0Ω (hG_Ω hyG)
      simpa [hu0, hgrad0] using htan
    have hv₁_lt : v₁ y < 1 / 2 := by simp only [w] at hwy_pos; linarith
    refine ⟨hyG, ?_⟩
    change (2 * s)⁻¹ * v y < 1 / 2 at hv₁_lt
    rw [inv_mul_lt_iff₀ h2s] at hv₁_lt; linarith
  set g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ -((n : ℝ) * mongeAmpereDet u p + ⟪b p, ∇ u p⟫_ℝ) - f₁ p
  have hw_eq : ∀ p ∈ G, linearizedMongeAmpereDriftOp u b w p = g p := fun p hp ↦ by
    have hu_at : ContDiffAt ℝ 2 u p := hu_cd.contDiffAt (hΩ.mem_nhds (hG_Ω hp))
    have hv₁_at : ContDiffAt ℝ 2 v₁ p := hv₁_cd.contDiffAt (hS₁o.mem_nhds (hG_S1 hp))
    have h12_at : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ)) p :=
      contDiffAt_const
    have hsub1 : ContDiffAt ℝ 2 (fun q ↦ 1 / 2 - u q) p := h12_at.sub hu_at
    change linearizedMongeAmpereDriftOp u b ((fun q ↦ 1 / 2 - u q) - v₁) p = _
    rw [linearizedMongeAmpereDriftOp_sub u b hsub1 hv₁_at, hf₁_eq p (hG_S1 hp)]
    change linearizedMongeAmpereDriftOp u b ((fun _ ↦ 1 / 2) - u) p - f₁ p = _
    rw [linearizedMongeAmpereDriftOp_sub u b h12_at hu_at,
      (linearizedMongeAmpereDriftOp_const u b (1 / 2) univ 0).1 p, zero_sub,
      linearizedMongeAmpereDriftOp_eq_trace_add_inner u b hu_at,
      trace_mongeAmpereCofactor_mul_hessian]
  have hg_bd : ∀ p ∈ G, |g p| ≤ K_g + |f₁ p| := fun p hp ↦ by
    have hdet_p := hdet p (hG_Ω hp)
    have hdet_nn : 0 ≤ mongeAmpereDet u p := hlam.le.trans hdet_p.1
    have hbi : |⟪b p, ∇ u p⟫_ℝ| ≤ M * L₁ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hb p (hG_S1 hp)) (hgrad_bd p hp) (norm_nonneg _) hM)
    have h1 : |g p| ≤ |(n : ℝ) * mongeAmpereDet u p + ⟪b p, ∇ u p⟫_ℝ| + |f₁ p| := by
      simpa only [g, abs_neg] using
        abs_sub (-((n : ℝ) * mongeAmpereDet u p + ⟪b p, ∇ u p⟫_ℝ)) (f₁ p)
    have h2 : |(n : ℝ) * mongeAmpereDet u p + ⟪b p, ∇ u p⟫_ℝ| ≤ K_g := by
      calc |(n : ℝ) * mongeAmpereDet u p + ⟪b p, ∇ u p⟫_ℝ|
          ≤ |(n : ℝ) * mongeAmpereDet u p| + |⟪b p, ∇ u p⟫_ℝ| := abs_add_le _ _
        _ = (n : ℝ) * mongeAmpereDet u p + |⟪b p, ∇ u p⟫_ℝ| := by
            rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hdet_nn)]
        _ ≤ (n : ℝ) * Lam + M * L₁ := by nlinarith [hdet_p.2]
    linarith
  let W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((‖p‖ ^ n + R₀ ^ n)⁻¹)
  have hW_m : Measurable W :=
    ENNReal.continuous_ofReal.measurable.comp
      ((((continuous_norm.pow n).add continuous_const).inv₀
        fun p ↦ (add_pos_of_nonneg_of_pos (pow_nonneg (norm_nonneg p) n)
          (pow_pos hR₀ n)).ne').measurable)
  have hvol_Γ₀_le : volume Γ₀ ≤ ENNReal.ofReal (μ₀ * (ρ₂ ^ n * ω)) := by
    have hG_vol_le : volume.real G ≤ ρ₂ ^ n * ω := by
      have h1 := measureReal_mono (hG_S1.trans hball₂) (measure_ball_lt_top (μ := volume)).ne
      have h2 : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂) = ρ₂ ^ n * ω := by
        rw [Measure.real, Measure.addHaar_ball_of_pos volume 0 hρ₂, finrank_euclideanSpace,
          Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ₂.le n)]
        rfl
      rwa [h2] at h1
    have hΓ₀_fin : volume Γ₀ ≠ ∞ :=
      ((measure_mono (inter_subset_left.trans upperContactSet_subset)).trans_lt
        hGb.measure_lt_top).ne
    have hsub_fin : volume {p ∈ G | v p < s} ≠ ∞ :=
      ((measure_mono (sep_subset G _)).trans_lt hGb.measure_lt_top).ne
    rw [← ENNReal.ofReal_toReal hΓ₀_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    calc volume.real Γ₀ ≤ volume.real {p ∈ G | v p < s} := measureReal_mono hΓ₀_sub hsub_fin
      _ ≤ μ₀ * volume.real G := hmeas
      _ ≤ μ₀ * (ρ₂ ^ n * ω) := mul_le_mul_of_nonneg_left hG_vol_le hμ₀.le
  have hN₁_lint :
      ∫⁻ y in Γ₀, ‖f₁ y‖ₑ ^ n ≤ ENNReal.ofReal ((δ₀ / 2) ^ n) := by
    have hn_ne0 : ((n : ℝ≥0∞) ≠ 0) := by exact_mod_cast hn.ne'
    have hlint_eq : ∫⁻ y in S₁, ‖f₁ y‖ₑ ^ n = eLpNorm f₁ n (volume.restrict S₁) ^ n := by
      calc ∫⁻ y in S₁, ‖f₁ y‖ₑ ^ n
          = ∫⁻ y in S₁, ‖f₁ y‖ₑ ^ (n : ℝ) :=
            setLIntegral_congr_fun hS₁o.measurableSet fun x _ ↦ (ENNReal.rpow_natCast _ n).symm
        _ = ((∫⁻ y in S₁, ‖f₁ y‖ₑ ^ (n : ℝ)) ^ (1 / (n : ℝ))) ^ (n : ℝ) := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'),
              ENNReal.rpow_one]
        _ = eLpNorm f₁ n (volume.restrict S₁) ^ n := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hn_ne0 (ENNReal.natCast_ne_top n)
              hf₁_lp.aestronglyMeasurable, ENNReal.toReal_natCast, ENNReal.rpow_natCast]
    calc ∫⁻ y in Γ₀, ‖f₁ y‖ₑ ^ n
        ≤ ∫⁻ y in S₁, ‖f₁ y‖ₑ ^ n :=
          lintegral_mono_set ((inter_subset_left.trans upperContactSet_subset).trans hG_S1)
      _ = eLpNorm f₁ n (volume.restrict S₁) ^ n := hlint_eq
      _ = ENNReal.ofReal ((eLpNorm f₁ n (volume.restrict S₁)).toReal ^ n) := by
          rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hf₁_lp.eLpNorm_lt_top.ne]
      _ ≤ ENNReal.ofReal ((δ₀ / 2) ^ n) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ENNReal.toReal_nonneg hN₁ n)
  have hchain : ENNReal.ofReal (ω * Real.log 2) ≤
      ENNReal.ofReal (C₁ * (μ₀ * (ρ₂ ^ n * ω)) + C₂ * (δ₀ / 2) ^ n) := by
    calc ENNReal.ofReal (ω * Real.log 2)
        = ∫⁻ p in ball (0 : EuclideanSpace ℝ (Fin n)) R₀, W p := by
          have hrad := lma_radial_log_integral hn hR₀.le hR₀
          rw [div_self hR₀.ne', one_pow, show (1 : ℝ) + 1 = 2 by norm_num] at hrad
          exact hrad.symm
      _ ≤ ∫⁻ p in ∇ w '' Γ₀, W p := lintegral_mono_set hball_sub
      _ ≤ ∫⁻ y in Γ₀, W (∇ w y) * ENNReal.ofReal |(TauCeti.hessianOperator w y).det| :=
          lma_weighted_area_le hΓ₀_m (fun y hy ↦ (hw_cd.contDiffAt
            (hGo.mem_nhds (upperContactSet_subset hy.1))).hasFDerivAt_gradient.hasFDerivWithinAt)
            hW_m
      _ ≤ ∫⁻ y in Γ₀, ENNReal.ofReal c * (ENNReal.ofReal (M ^ n) +
            ENNReal.ofReal ((R₀ ^ n)⁻¹) * ‖g y‖ₑ ^ n) :=
          setLIntegral_mono' hΓ₀_m fun y hy ↦
            lma_abp_pointwise_bound hn hGo hlam hM hR₀ (hu_cd.mono hG_Ω)
              (hu_conv.subset hG_Ω (convex_convexSection hu_conv))
              (fun p hp ↦ (hdet p (hG_Ω hp)).1) (fun p hp ↦ hb p (hG_S1 hp)) hw_cd hw_eq hy.1
      _ ≤ ∫⁻ y in Γ₀, (ENNReal.ofReal C₁ + ENNReal.ofReal C₂ * ‖f₁ y‖ₑ ^ n) := by
          refine setLIntegral_mono' hΓ₀_m fun y hy ↦ ?_
          have hyG : y ∈ G := upperContactSet_subset hy.1
          have hgpow : ‖g y‖ₑ ^ n ≤
              ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * K_g ^ n) +
                ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) * ‖f₁ y‖ₑ ^ n := by
            rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
              ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc |g y| ^ n ≤ (K_g + |f₁ y|) ^ n :=
                  pow_le_pow_left₀ (abs_nonneg _) (hg_bd y hyG) n
              _ ≤ (2 : ℝ) ^ (n - 1) * (K_g ^ n + |f₁ y| ^ n) :=
                  add_pow_le_two_pow_mul_add_pow hn hK_g (abs_nonneg _)
              _ = (2 : ℝ) ^ (n - 1) * K_g ^ n + (2 : ℝ) ^ (n - 1) * |f₁ y| ^ n := by ring
          have hstep : ENNReal.ofReal c * (ENNReal.ofReal (M ^ n) +
                ENNReal.ofReal ((R₀ ^ n)⁻¹) * ‖g y‖ₑ ^ n) ≤
              ENNReal.ofReal c * (ENNReal.ofReal (M ^ n) +
                ENNReal.ofReal ((R₀ ^ n)⁻¹) *
                  (ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * K_g ^ n) +
                    ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) * ‖f₁ y‖ₑ ^ n)) := by gcongr
          refine hstep.trans_eq ?_
          have hC₁ : ENNReal.ofReal c * ENNReal.ofReal (M ^ n) +
              ENNReal.ofReal c * (ENNReal.ofReal ((R₀ ^ n)⁻¹) *
                ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * K_g ^ n)) = ENNReal.ofReal C₁ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; simp only [C₁]; ring
          have hC₂ : ENNReal.ofReal c * (ENNReal.ofReal ((R₀ ^ n)⁻¹) *
              ENNReal.ofReal ((2 : ℝ) ^ (n - 1))) = ENNReal.ofReal C₂ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; simp only [C₂]; ring
          rw [mul_add, mul_add, mul_add, ← add_assoc, hC₁,
            ← mul_assoc (ENNReal.ofReal ((R₀ ^ n)⁻¹)), ← mul_assoc (ENNReal.ofReal c), hC₂]
      _ = ENNReal.ofReal C₁ * volume Γ₀ + ENNReal.ofReal C₂ * ∫⁻ y in Γ₀, ‖f₁ y‖ₑ ^ n := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (μ₀ * (ρ₂ ^ n * ω)) +
            ENNReal.ofReal C₂ * ENNReal.ofReal ((δ₀ / 2) ^ n) := by gcongr
      _ = ENNReal.ofReal (C₁ * (μ₀ * (ρ₂ ^ n * ω)) + C₂ * (δ₀ / 2) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hterm1 : C₁ * (μ₀ * (ρ₂ ^ n * ω)) ≤ ω * Real.log 2 / 4 := by
    have hlt : C₁ * (ρ₂ ^ n * ω) ≤ A₁ := by simp only [A₁]; linarith
    calc C₁ * (μ₀ * (ρ₂ ^ n * ω)) = μ₀ * (C₁ * (ρ₂ ^ n * ω)) := by ring
      _ ≤ μ₀ * A₁ := mul_le_mul_of_nonneg_left hlt hμ₀.le
      _ = ω * Real.log 2 / 4 := by simp only [μ₀]; field_simp [hA₁.ne']
  have hterm2 : C₂ * (δ₀ / 2) ^ n ≤ ω * Real.log 2 / 4 := by
    have hpow : (δ₀ / 2) ^ n = ω * Real.log 2 / (4 * A₂) := by
      have hdiv : δ₀ / 2 = ((ω * Real.log 2) / (4 * A₂)) ^ (n : ℝ)⁻¹ := by
        simp only [δ₀]; ring
      rw [hdiv]
      exact Real.rpow_inv_natCast_pow (by positivity) hn.ne'
    rw [hpow]
    have hlt : C₂ ≤ A₂ := by simp only [A₂]; linarith
    calc C₂ * (ω * Real.log 2 / (4 * A₂))
        ≤ A₂ * (ω * Real.log 2 / (4 * A₂)) := mul_le_mul_of_nonneg_right hlt (by positivity)
      _ = ω * Real.log 2 / 4 := by field_simp [hA₂.ne']
  linarith [mul_pos hω hlog2]

end PaperLib.PDE

end
