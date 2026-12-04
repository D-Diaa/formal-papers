/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ModulatedGroup
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RealZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RhoFactor
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.TVS
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Strong-Dual Holomorphy, Meromorphy, and Analytic Continuation of Real Local Zeta Functions

This module develops a general calculus for `StrongDual ℂ 𝓢(E, ℂ)`-valued (and locally convex
TVS-valued) holomorphic and meromorphic families, together with uniqueness of analytic continuation
from the right half-plane $\mathrm{Re}(s) > 0$, and applies it to the real local zeta functional
$s \mapsto Z_{\mathbb{R}}(\cdot, \varepsilon, s) \in \mathcal{S}(\mathbb{R}, \mathbb{C})'_\beta$.

## Main definitions

* `NumberField.IdelicZeta.localZetaRealIntLogDeriv`: the formal $s$-derivative integral
  $\int_{\mathbb{R}} f(x)\, \log \lvert x\rvert\, \lvert x\rvert^{s - 1}
  \mathrm{sgn}(x)^\varepsilon\, dx$ for $\mathrm{Re}(s) > 0$.
* `NumberField.IdelicZeta.localZetaRealIntLogDerivCLM`: realization of
  `localZetaRealIntLogDeriv` as a continuous linear functional in `StrongDual ℂ 𝓢(ℝ, ℂ)`.

## Main results

* `NumberField.IdelicZeta.exists_sup_seminorm_le_of_isVonNBounded`: uniform finitary Schwartz
  seminorm bounds on von Neumann bounded sets.
* `NumberField.IdelicZeta.hasDerivAt_strongDual_of_schwartz_quadratic_bound`: criterion for
  complex differentiability in `StrongDual ℂ 𝓢(E, ℂ)` from a quadratic Schwartz remainder bound.
* `NumberField.IdelicZeta.HasDerivAt.smul_tvs`, `HasDerivAt.comp_one_sub_tvs`,
  `ContinuousLinearMap.precomp_hasDerivAt_strongDual`, `tendsto_sub_smul_of_simple_pole_tvs`:
  TVS and strong-dual Leibniz, reflection, precomposition, and simple-pole residue rules.
* `NumberField.IdelicZeta.eqOn_of_rightHalfPlane_analyticOnNhd`,
  `eqOn_strongDual_of_rightHalfPlane_analyticOnNhd`: uniqueness of analytic continuation from
  $\mathrm{Re}(s) > 0$ outside a countable pole set.
* `NumberField.IdelicZeta.norm_cexp_sub_one_sub_le`, `abs_log_le_rpow_add_inv`: quadratic Taylor
  and logarithmic power bounds.
* `NumberField.IdelicZeta.hasDerivAt_localZetaRealIntCLM`: strong-dual complex differentiability
  of $s \mapsto Z_{\mathbb{R}}(\cdot, \varepsilon, s)$ on $\mathrm{Re}(s) > 0$.
* `NumberField.IdelicZeta.differentiableAt_localZetaRealCLM_of_not_pole`,
  `analyticAt_localZetaReal_of_not_pole`: global holomorphy away from the simple poles.
* `NumberField.IdelicZeta.tendsto_sub_smul_localZetaRealCLM_zero`,
  `tendsto_sub_smul_localZetaRealCLM_one`: strong-dual simple-pole residue limits.
* `NumberField.IdelicZeta.localZetaReal_unique_continuation`,
  `localZetaRealCLM_unique_continuation`: scalar and strong-dual uniqueness of the meromorphic
  continuation of $Z_{\mathbb{R}}(f, \varepsilon, s)$.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti.Contour
open scoped FourierTransform NNReal SchwartzMap

namespace NumberField.IdelicZeta

open PaperLib.IdelicZeta

/-! ### Strong-Dual Uniform-Bounded Calculus and Analytic Continuation -/

/-- Every finite supremum of Schwartz seminorms is uniformly bounded on any von Neumann bounded
subset of `𝓢(E, ℂ)`. -/
theorem exists_sup_seminorm_le_of_isVonNBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set 𝓢(E, ℂ)} (hB : Bornology.IsVonNBounded ℂ B) (s : Finset (ℕ × ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ B, s.sup (schwartzSeminormFamily ℂ E ℂ) f ≤ C := by
  obtain ⟨r, hr, hbound⟩ :=
    ((schwartz_withSeminorms ℂ E ℂ).isVonNBounded_iff_finset_seminorm_bounded.mp hB) s
  exact ⟨r, hr.le, fun f hf ↦ (hbound f hf).le⟩

/-- **Strong-dual differentiability criterion**: if `Φ : ℂ → StrongDual ℂ 𝓢(E, ℂ)` satisfies a
quadratic Taylor remainder bound near `s₀` controlled by a single finite supremum of Schwartz
seminorms, then `HasDerivAt Φ Φ' s₀` holds in the strong dual topology. -/
theorem hasDerivAt_strongDual_of_schwartz_quadratic_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℂ → StrongDual ℂ 𝓢(E, ℂ)} {Φ' : StrongDual ℂ 𝓢(E, ℂ)} {s₀ : ℂ}
    (hquad : ∃ δ > 0, ∃ s : Finset (ℕ × ℕ), ∃ C ≥ 0,
      ∀ z ∈ Metric.ball s₀ δ, ∀ f : 𝓢(E, ℂ),
        ‖Φ z f - Φ s₀ f - (z - s₀) * Φ' f‖ ≤
          C * ‖z - s₀‖ ^ 2 * s.sup (schwartzSeminormFamily ℂ E ℂ) f) :
    HasDerivAt Φ Φ' s₀ := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS,
    Asymptotics.isLittleOTVS_iff_tendsto_inv_smul]
  · obtain ⟨δ, hδ, s, C, hC, hbound⟩ := hquad
    rw [(ContinuousLinearMap.hasBasis_nhds_zero_of_basis
      (Metric.nhds_basis_ball (x := (0 : ℂ)))).tendsto_right_iff]
    rintro ⟨B, ε⟩ ⟨hB, hε⟩
    obtain ⟨M, hM, hBM⟩ := exists_sup_seminorm_le_of_isVonNBounded hB s
    let r : ℝ := min δ (ε / (C * M + 1))
    have hr : 0 < r := lt_min hδ (div_pos hε (by positivity))
    filter_upwards [Metric.ball_mem_nhds s₀ hr] with z hz f hf
    have hzδ : z ∈ Metric.ball s₀ δ :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
    have hzr : dist z s₀ < ε / (C * M + 1) :=
      (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    rw [Metric.mem_ball, dist_zero_right]
    change ‖((z - s₀)⁻¹ • (Φ z - Φ s₀ - ContinuousLinearMap.toSpanSingleton ℂ Φ' (z - s₀))) f‖ < ε
    rw [smul_apply, sub_apply, sub_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      norm_mul, norm_inv]
    by_cases hzs : z = s₀
    · subst hzs
      simpa using hε
    · have hnorm_pos : 0 < ‖z - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzs)
      have hsub := hbound z hzδ f
      have hfM : s.sup (schwartzSeminormFamily ℂ E ℂ) f ≤ M := hBM f hf
      have hdist : ‖z - s₀‖ < ε / (C * M + 1) := by simpa [Complex.dist_eq] using hzr
      calc ‖z - s₀‖⁻¹ * ‖Φ z f - Φ s₀ f - (z - s₀) * Φ' f‖
          ≤ ‖z - s₀‖⁻¹ * (C * ‖z - s₀‖ ^ 2 * s.sup (schwartzSeminormFamily ℂ E ℂ) f) := by
            gcongr
        _ = C * s.sup (schwartzSeminormFamily ℂ E ℂ) f * ‖z - s₀‖ := by
            rw [sq]
            field_simp [hnorm_pos.ne']
        _ ≤ C * M * ‖z - s₀‖ := by gcongr
        _ ≤ (C * M + 1) * ‖z - s₀‖ := by
            have hle : C * M ≤ C * M + 1 := le_add_of_nonneg_right zero_le_one
            gcongr
        _ < (C * M + 1) * (ε / (C * M + 1)) := by
            exact mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := by
            have hpos : C * M + 1 ≠ 0 := by positivity
            field_simp [hpos]
  · refine Filter.Eventually.of_forall fun z hz ↦ ?_
    have hzs : z = s₀ := sub_eq_zero.mp hz
    subst hzs
    simp

/-- Product rule for `HasDerivAt` of a scalar function multiplying a TVS-valued function. -/
theorem HasDerivAt.smul_tvs
    {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]
    {c : ℂ → ℂ} {c' : ℂ} {Φ : ℂ → F} {Φ' : F} {s₀ : ℂ}
    (hc : HasDerivAt c c' s₀) (hΦ : HasDerivAt Φ Φ' s₀) :
    HasDerivAt (fun z ↦ c z • Φ z) (c s₀ • Φ' + c' • Φ s₀) s₀ := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS,
    Asymptotics.isLittleOTVS_iff_tendsto_inv_smul]
  · let q : ℂ → F := fun z ↦ (z - s₀)⁻¹ • (Φ z - Φ s₀ - (z - s₀) • Φ')
    let r : ℂ → ℂ := fun z ↦ (z - s₀)⁻¹ * (c z - c s₀ - (z - s₀) * c')
    have hq : Tendsto q (𝓝 s₀) (𝓝 0) := by
      have h := hΦ.hasFDerivAt.isLittleOTVS.tendsto_inv_smul
      simpa [q, ContinuousLinearMap.toSpanSingleton_apply] using h
    have hr : Tendsto r (𝓝 s₀) (𝓝 0) := by
      have h := hc.hasFDerivAt.isLittleOTVS.tendsto_inv_smul
      simpa [r, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using h
    have hc_cont : Tendsto c (𝓝 s₀) (𝓝 (c s₀)) := hc.continuousAt.tendsto
    have hc_sub : Tendsto (fun z ↦ c z - c s₀) (𝓝 s₀) (𝓝 0) := by
      have hsub := hc_cont.sub (tendsto_const_nhds (x := c s₀))
      simpa using hsub
    have hlim : Tendsto (fun z ↦ c z • q z + r z • Φ s₀ + (c z - c s₀) • Φ') (𝓝 s₀) (𝓝 0) := by
      have h1 : Tendsto (fun z ↦ c z • q z) (𝓝 s₀) (𝓝 (c s₀ • (0 : F))) := hc_cont.smul hq
      have h2 : Tendsto (fun z ↦ r z • Φ s₀) (𝓝 s₀) (𝓝 ((0 : ℂ) • Φ s₀)) :=
        hr.smul tendsto_const_nhds
      have h3 : Tendsto (fun z ↦ (c z - c s₀) • Φ') (𝓝 s₀) (𝓝 ((0 : ℂ) • Φ')) :=
        hc_sub.smul tendsto_const_nhds
      simpa using (h1.add h2).add h3
    refine hlim.congr fun z ↦ ?_
    simp only [ContinuousLinearMap.toSpanSingleton_apply]
    by_cases hzs : z = s₀
    · subst hzs
      simp [q, r]
    · have hne : z - s₀ ≠ 0 := sub_ne_zero.mpr hzs
      dsimp only [q, r]
      have h1 : ((z - s₀)⁻¹ * (c z - c s₀ - (z - s₀) * c')) • Φ s₀ =
          (z - s₀)⁻¹ • (c z • Φ s₀) - (z - s₀)⁻¹ • (c s₀ • Φ s₀) - c' • Φ s₀ := by
        have hr_eq : (z - s₀)⁻¹ * (c z - c s₀ - (z - s₀) * c') =
            (z - s₀)⁻¹ * c z - (z - s₀)⁻¹ * c s₀ - c' := by
          field_simp [hne]
        rw [hr_eq, sub_smul, sub_smul, mul_smul, mul_smul]
      have h2 : c z • ((z - s₀)⁻¹ • (Φ z - Φ s₀ - (z - s₀) • Φ')) =
          (z - s₀)⁻¹ • (c z • Φ z) - (z - s₀)⁻¹ • (c z • Φ s₀) - c z • Φ' := by
        rw [smul_sub, smul_sub, smul_sub, smul_sub, inv_smul_smul₀ hne Φ',
          smul_comm (c z) (z - s₀)⁻¹ (Φ z), smul_comm (c z) (z - s₀)⁻¹ (Φ s₀)]
      have h3 : (z - s₀)⁻¹ • (c z • Φ z - c s₀ • Φ s₀ - (z - s₀) • (c s₀ • Φ' + c' • Φ s₀)) =
          (z - s₀)⁻¹ • (c z • Φ z) - (z - s₀)⁻¹ • (c s₀ • Φ s₀) - (c s₀ • Φ' + c' • Φ s₀) := by
        rw [smul_sub, smul_sub, inv_smul_smul₀ hne]
      rw [h1, h2, h3, sub_smul (c z) (c s₀) Φ']
      abel
  · refine Filter.Eventually.of_forall fun z hz ↦ ?_
    have hzs : z = s₀ := sub_eq_zero.mp hz
    subst hzs
    simp

/-- Reflection rule `z ↦ Φ (1 - z)` for `HasDerivAt` in a topological vector space. -/
theorem HasDerivAt.comp_one_sub_tvs
    {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [ContinuousSMul ℂ F]
    {Φ : ℂ → F} {Φ' : F} {s₀ : ℂ}
    (hΦ : HasDerivAt Φ Φ' (1 - s₀)) :
    HasDerivAt (fun z ↦ Φ (1 - z)) (-Φ') s₀ := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at hΦ ⊢
  have htend : Tendsto (fun z : ℂ ↦ 1 - z) (𝓝 s₀) (𝓝 (1 - s₀)) :=
    (continuous_const.sub continuous_id).continuousAt.tendsto
  have hcomp := hΦ.comp_tendsto htend
  have hneg : (fun z : ℂ ↦ (1 - z) - (1 - s₀)) =O[ℂ; 𝓝 s₀] (fun z : ℂ ↦ z - s₀) := by
    have heq : (fun z : ℂ ↦ (1 - z) - (1 - s₀)) = fun z : ℂ ↦ -(z - s₀) :=
      funext fun z ↦ by ring
    rw [heq]
    exact (Asymptotics.IsBigOTVS.refl (fun z : ℂ ↦ z - s₀) (𝓝 s₀)).neg_left
  refine (hcomp.trans_isBigOTVS hneg).congr (fun z ↦ ?_) (fun _ ↦ rfl)
  simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  have heq : (1 - z) - (1 - s₀) = -(z - s₀) := by ring
  rw [heq, neg_smul, smul_neg, sub_neg_eq_add]

/-- Precomposition by a fixed continuous linear map `L : 𝓢(E', ℂ) →L[ℂ] 𝓢(E, ℂ)` preserves
`HasDerivAt` in the strong dual topology. -/
theorem ContinuousLinearMap.precomp_hasDerivAt_strongDual
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : 𝓢(E', ℂ) →L[ℂ] 𝓢(E, ℂ))
    {Φ : ℂ → StrongDual ℂ 𝓢(E, ℂ)} {Φ' : StrongDual ℂ 𝓢(E, ℂ)} {s₀ : ℂ}
    (hΦ : HasDerivAt Φ Φ' s₀) :
    HasDerivAt (fun z ↦ (Φ z).comp L) (Φ'.comp L) s₀ := by
  let T : StrongDual ℂ 𝓢(E, ℂ) →L[ℂ] StrongDual ℂ 𝓢(E', ℂ) :=
    ContinuousLinearMap.precomp ℂ L
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at hΦ ⊢
  refine (T.isBigOTVS_comp.trans_isLittleOTVS hΦ).congr_left fun z ↦ ?_
  simp only [Function.comp_apply, T, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  ext f
  simp

/-- Simple-pole residue limit in a topological vector space: if `Φ` agrees near `s₀` (for `z ≠ s₀`)
with `ρ z • Ψ z`, where `(z - s₀) * ρ z → R` and `Ψ` is continuous at `s₀`, then
`(z - s₀) • Φ z → R • Ψ s₀` as `z → s₀` along `𝓝[≠] s₀`. -/
theorem tendsto_sub_smul_of_simple_pole_tvs
    {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [ContinuousSMul ℂ F]
    {Φ : ℂ → F} {ρ : ℂ → ℂ} {Ψ : ℂ → F} {s₀ R : ℂ}
    (hΦ : Φ =ᶠ[𝓝[≠] s₀] fun z ↦ ρ z • Ψ z)
    (hρ : Tendsto (fun z ↦ (z - s₀) * ρ z) (𝓝[≠] s₀) (𝓝 R))
    (hΨ : ContinuousAt Ψ s₀) :
    Tendsto (fun z ↦ (z - s₀) • Φ z) (𝓝[≠] s₀) (𝓝 (R • Ψ s₀)) := by
  have hlim : Tendsto (fun z ↦ ((z - s₀) * ρ z) • Ψ z) (𝓝[≠] s₀) (𝓝 (R • Ψ s₀)) :=
    hρ.smul (hΨ.tendsto.mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [hΦ] with z hz
  rw [hz, smul_smul]

/-- Uniqueness of analytic continuation from the right half-plane `0 < s.re` on the complement of
a countable pole set `P ⊆ {s : ℂ | s.re ≤ 0}`. -/
theorem eqOn_of_rightHalfPlane_analyticOnNhd
    {P : Set ℂ} (hP_count : P.Countable) (hP_re : ∀ s ∈ P, s.re ≤ 0)
    {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Pᶜ) (hg : AnalyticOnNhd ℂ g Pᶜ)
    (heq : ∀ s : ℂ, 0 < s.re → f s = g s) :
    ∀ s ∉ P, f s = g s := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hconn : IsPreconnected Pᶜ :=
    (hP_count.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  have h1_mem : (1 : ℂ) ∈ Pᶜ := fun hmem ↦ by
    have hle := hP_re 1 hmem
    norm_num at hle
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : f =ᶠ[𝓝 (1 : ℂ)] g := by
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re)] with z hz
    exact heq z hz
  intro s hs
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn h1_mem hev hs

/-- Strong-dual uniqueness of analytic continuation from the right half-plane `0 < s.re` outside a
countable pole set `P ⊆ {s : ℂ | s.re ≤ 0}`. -/
theorem eqOn_strongDual_of_rightHalfPlane_analyticOnNhd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set ℂ} (hP_count : P.Countable) (hP_re : ∀ s ∈ P, s.re ≤ 0)
    {Φ₁ Φ₂ : ℂ → StrongDual ℂ 𝓢(E, ℂ)}
    (hΦ₁ : ∀ f : 𝓢(E, ℂ), AnalyticOnNhd ℂ (fun s ↦ Φ₁ s f) Pᶜ)
    (hΦ₂ : ∀ f : 𝓢(E, ℂ), AnalyticOnNhd ℂ (fun s ↦ Φ₂ s f) Pᶜ)
    (heq : ∀ s : ℂ, 0 < s.re → Φ₁ s = Φ₂ s) :
    ∀ s ∉ P, Φ₁ s = Φ₂ s := by
  intro s hs
  ext f
  exact eqOn_of_rightHalfPlane_analyticOnNhd hP_count hP_re (hΦ₁ f) (hΦ₂ f)
    (fun z hz ↦ congrArg (fun T : StrongDual ℂ 𝓢(E, ℂ) ↦ T f) (heq z hz)) s hs

/-! ### Exponential/Logarithm Bounds and `StrongDual ℂ 𝓢(ℝ, ℂ)` Real Zeta Calculus -/

/-- Second-order Taylor bound for the complex exponential:
`‖cexp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖`. -/
theorem norm_cexp_sub_one_sub_le (z : ℂ) :
    ‖cexp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
  have hsum : (∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) = 1 + z := by
    simp [Finset.sum_range_succ]
  rw [hsum, sub_add_eq_sub_sub] at h
  exact h

/-- Two-sided power bound for `|Real.log t|` on `t > 0` for any `ε > 0`:
`|Real.log t| ≤ (t ^ ε + t ^ (-ε)) / ε`. -/
theorem abs_log_le_rpow_add_inv {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    |Real.log t| ≤ (t ^ ε + t ^ (-ε)) / ε := by
  have h1 : Real.log t ≤ t ^ ε / ε := Real.log_le_rpow_div ht.le hε
  have h2 : -Real.log t ≤ t ^ (-ε) / ε := by
    rw [← Real.log_inv, Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
    exact Real.log_le_rpow_div (inv_nonneg.mpr ht.le) hε
  have hp1 : 0 ≤ t ^ ε := Real.rpow_nonneg ht.le _
  have hp2 : 0 ≤ t ^ (-ε) := Real.rpow_nonneg ht.le _
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hle : (t ^ (-ε)) / ε ≤ (t ^ ε + t ^ (-ε)) / ε :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_left hp1) hε.le
    linarith
  · have hle : t ^ ε / ε ≤ (t ^ ε + t ^ (-ε)) / ε :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right hp2) hε.le
    exact h1.trans hle

/-- Helper: integrability of `|x| ^ (a - 1) * (1 + |x|) ^ (-N)` on `ℝ` for `0 < a < N`. -/
private lemma integrable_rpow_one_add_abs_neg_nat {a : ℝ} {N : ℕ} (ha : 0 < a)
    (hN : a < (N : ℝ)) :
    Integrable (fun x : ℝ ↦ |x| ^ (a - 1) * (1 + |x|) ^ (-(N : ℝ))) := by
  have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ (a - 1) * (1 + |x|) ^ (-(N : ℝ))) (Ioi 0) := by
    have hm : MellinConvergent (fun t : ℝ ↦ (((1 + t) ^ (-(N : ℝ)) : ℝ) : ℂ)) (a : ℂ) := by
      refine mellinConvergent_of_isBigO_rpow (a := (N : ℝ)) (b := 0) ?_ ?_ (by simpa using hN)
        ?_ (by simpa using ha)
      · refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
        have ht0 : 0 < t := ht
        exact (continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by change 1 + t ≠ 0; linarith))
      · rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_neg ht.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ht _)
          (Real.rpow_le_rpow ht.le (by linarith) (Nat.cast_nonneg N))
      · rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 < t := ht
        rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.rpow_neg (by positivity)]
        have h1 : (1 : ℝ) ≤ (1 + t) ^ (N : ℝ) :=
          Real.one_le_rpow (by linarith) (Nat.cast_nonneg N)
        simpa using inv_le_one_of_one_le₀ h1
    have hnorm : IntegrableOn
        (fun t : ℝ ↦ ‖(t : ℂ) ^ ((a : ℂ) - 1) • (((1 + t) ^ (-(N : ℝ)) : ℝ) : ℂ)‖) (Ioi 0) :=
      hm.norm
    refine hnorm.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    have hnn : 0 ≤ (1 + t) ^ (-(N : ℝ)) := Real.rpow_nonneg (by linarith) _
    simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, ofReal_re, one_re,
      Complex.norm_real, abs_of_pos ht0, Real.norm_of_nonneg hnn]
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ (a - 1) * (1 + |x|) ^ (-(N : ℝ))) (Iio 0) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
    have hcomp : IntegrableOn
        ((fun x : ℝ ↦ |x| ^ (a - 1) * (1 + |x|) ^ (-(N : ℝ))) ∘ fun x : ℝ ↦ -x)
        ((fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ)) volume := by
      rw [hpre]
      simpa [Function.comp_def, abs_neg] using hpos
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp
  have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
      ext x
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h ▸ le_rfl, h ▸ le_rfl⟩⟩
    rw [ae_eq_univ, hcompl]
    exact Real.volume_singleton
  rw [← integrableOn_univ]
  exact (hneg.union hpos).congr_set_ae hae.symm

/-- Helper: Schwartz decay bound for `‖f x‖` against `(1 + |x|) ^ (-N)`. -/
private lemma norm_schwartz_le_one_add_abs_neg_nat (f : 𝓢(ℝ, ℂ)) (N : ℕ) (x : ℝ) :
    ‖f x‖ ≤ (1 + |x|) ^ (-(N : ℝ)) *
      (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by
  rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀' (by positivity),
    Real.rpow_natCast]
  have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0))
    (k := N) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hsem
  exact hsem

/-- Helper: measurability of `x ↦ (SignType.sign x : ℂ) ^ ε.val`. -/
private lemma measurable_sign_pow_zmod (ε : ZMod 2) :
    Measurable (fun x : ℝ ↦ (SignType.sign x : ℂ) ^ ε.val) := by
  have heq : (fun x : ℝ ↦ (SignType.sign x : ℂ) ^ ε.val) =
      fun x : ℝ ↦ if x < 0 then (-1 : ℂ) ^ ε.val else if 0 < x then (1 : ℂ) ^ ε.val
        else (0 : ℂ) ^ ε.val := by
    ext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [h, sign_neg h]
    · simp [sign_zero]
    · simp [h, not_lt.mpr h.le, sign_pos h]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

/-- Helper: `‖(SignType.sign x : ℂ) ^ ε.val‖ = 1` for `x ≠ 0`. -/
private lemma norm_sign_pow_zmod_eq_one (ε : ZMod 2) {x : ℝ} (hx : x ≠ 0) :
    ‖(SignType.sign x : ℂ) ^ ε.val‖ = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [sign_neg h]
    simp
  · rw [sign_pos h]
    simp

/-- Formal $s$-derivative integral of the real local zeta integral on $\mathrm{Re}(s) > 0$:
$\int_{\mathbb{R}} f(x)\, \log \lvert x\rvert\, \lvert x\rvert^{s - 1}
\mathrm{sgn}(x)^\varepsilon\, dx$. -/
def localZetaRealIntLogDeriv (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) : ℂ :=
  ∫ x : ℝ, f x * ((Real.log |x| : ℝ) : ℂ) * (((|x| : ℝ) : ℂ) ^ (s - 1) *
    (SignType.sign x : ℂ) ^ ε.val)

/-- Unfolding formula for `localZetaRealIntLogDeriv`. -/
theorem localZetaRealIntLogDeriv_def (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    localZetaRealIntLogDeriv f ε s =
      ∫ x : ℝ, f x * ((Real.log |x| : ℝ) : ℂ) * (((|x| : ℝ) : ℂ) ^ (s - 1) *
        (SignType.sign x : ℂ) ^ ε.val) := by
  rfl

/-- Integrability of the integrand of `localZetaRealIntLogDeriv f ε s` on `ℝ` for `0 < s.re`. -/
theorem integrable_localZetaRealIntLogDeriv (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : ℝ ↦
      f x * ((Real.log |x| : ℝ) : ℂ) * (((|x| : ℝ) : ℂ) ^ (s - 1) *
        (SignType.sign x : ℂ) ^ ε.val)) := by
  set δ : ℝ := min (s.re / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hs) zero_lt_one
  have hδ_le : δ ≤ s.re / 2 := min_le_left _ _
  set N : ℕ := Nat.ceil (s.re + δ) + 2
  have hN1 : s.re + δ < (N : ℝ) := by
    have hceil : s.re + δ ≤ (Nat.ceil (s.re + δ) : ℝ) := Nat.le_ceil _
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hN2 : s.re - δ < (N : ℝ) := by linarith
  have ha1 : 0 < s.re + δ := by linarith
  have ha2 : 0 < s.re - δ := by linarith
  have hw_int : Integrable (fun x : ℝ ↦
      (|x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1)) * (1 + |x|) ^ (-(N : ℝ))) := by
    have hfun : (fun x : ℝ ↦ (|x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1)) *
        (1 + |x|) ^ (-(N : ℝ))) =
        fun x : ℝ ↦ |x| ^ (s.re + δ - 1) * (1 + |x|) ^ (-(N : ℝ)) +
          |x| ^ (s.re - δ - 1) * (1 + |x|) ^ (-(N : ℝ)) :=
      funext fun x ↦ add_mul _ _ _
    rw [hfun]
    exact (integrable_rpow_one_add_abs_neg_nat ha1 hN1).add
      (integrable_rpow_one_add_abs_neg_nat ha2 hN2)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
      f x * ((Real.log |x| : ℝ) : ℂ) * (((|x| : ℝ) : ℂ) ^ (s - 1) *
        (SignType.sign x : ℂ) ^ ε.val)) volume := by
    have h1 : Measurable (fun x : ℝ ↦ ((Real.log |x| : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp continuous_abs.measurable)
    have h2 : Measurable (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ (s - 1)) :=
      (Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const _
    exact ((f.continuous.measurable.mul h1).mul
      (h2.mul (measurable_sign_pow_zmod ε))).aestronglyMeasurable
  refine (hw_int.const_mul
    (δ⁻¹ * (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f))).mono' hmeas ?_
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hlog : |Real.log (|x|)| ≤ (|x| ^ δ + |x| ^ (-δ)) / δ :=
    abs_log_le_rpow_add_inv hx_pos hδ
  have hf_le := norm_schwartz_le_one_add_abs_neg_nat f N x
  have hpow : (|x| ^ δ + |x| ^ (-δ)) * |x| ^ (s.re - 1) =
      |x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1) := by
    rw [add_mul, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
    ring_nf
  simp only [norm_mul, norm_sign_pow_zmod_eq_one ε hx, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, one_re,
    Complex.norm_real, Real.norm_eq_abs]
  calc ‖f x‖ * |Real.log (|x|)| * |x| ^ (s.re - 1)
      ≤ ((1 + |x|) ^ (-(N : ℝ)) *
          (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f)) *
          ((|x| ^ δ + |x| ^ (-δ)) / δ) * |x| ^ (s.re - 1) := by
        gcongr
    _ = δ⁻¹ * (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) *
          (((|x| ^ δ + |x| ^ (-δ)) * |x| ^ (s.re - 1)) * (1 + |x|) ^ (-(N : ℝ))) := by
        ring
    _ = δ⁻¹ * (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) *
          ((|x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1)) * (1 + |x|) ^ (-(N : ℝ))) := by
        rw [hpow]

/-- Continuity of `f ↦ localZetaRealIntLogDeriv f ε s` as a continuous linear functional in
`StrongDual ℂ 𝓢(ℝ, ℂ)` for `0 < s.re`. -/
def localZetaRealIntLogDerivCLM (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) : StrongDual ℂ 𝓢(ℝ, ℂ) := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun f ↦ localZetaRealIntLogDeriv f ε s) ?_ ?_ ?_
  · intro f g
    rw [localZetaRealIntLogDeriv, localZetaRealIntLogDeriv, localZetaRealIntLogDeriv,
      ← integral_add (integrable_localZetaRealIntLogDeriv f ε hs)
        (integrable_localZetaRealIntLogDeriv g ε hs)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [add_mul]
  · intro c f
    rw [localZetaRealIntLogDeriv_def, localZetaRealIntLogDeriv_def, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [mul_assoc]
  · set δ : ℝ := min (s.re / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hs) zero_lt_one
    have hδ_le : δ ≤ s.re / 2 := min_le_left _ _
    set N : ℕ := Nat.ceil (s.re + δ) + 2
    have hN1 : s.re + δ < (N : ℝ) := by
      have hceil : s.re + δ ≤ (Nat.ceil (s.re + δ) : ℝ) := Nat.le_ceil _
      simp only [N, Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hN2 : s.re - δ < (N : ℝ) := by linarith
    have hw_int : Integrable (fun x : ℝ ↦
        (|x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1)) * (1 + |x|) ^ (-(N : ℝ))) := by
      have hfun : (fun x : ℝ ↦ (|x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1)) *
          (1 + |x|) ^ (-(N : ℝ))) =
          fun x : ℝ ↦ |x| ^ (s.re + δ - 1) * (1 + |x|) ^ (-(N : ℝ)) +
            |x| ^ (s.re - δ - 1) * (1 + |x|) ^ (-(N : ℝ)) :=
        funext fun x ↦ add_mul _ _ _
      rw [hfun]
      exact (integrable_rpow_one_add_abs_neg_nat (by linarith) hN1).add
        (integrable_rpow_one_add_abs_neg_nat (by linarith) hN2)
    refine ⟨Finset.Iic (N, 0),
      δ⁻¹ * 2 ^ N * ∫ x : ℝ, (|x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1)) *
        (1 + |x|) ^ (-(N : ℝ)),
      by positivity, fun f ↦ ?_⟩
    rw [localZetaRealIntLogDeriv]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ᵐ x : ℝ,
        ‖f x * ((Real.log |x| : ℝ) : ℂ) * (((|x| : ℝ) : ℂ) ^ (s - 1) *
          (SignType.sign x : ℂ) ^ ε.val)‖ ≤
          ((|x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1)) * (1 + |x|) ^ (-(N : ℝ))) *
            (δ⁻¹ * 2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by
      have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx
      have hx_pos : 0 < |x| := abs_pos.mpr hx
      have hlog : |Real.log (|x|)| ≤ (|x| ^ δ + |x| ^ (-δ)) / δ :=
        abs_log_le_rpow_add_inv hx_pos hδ
      have hf_le := norm_schwartz_le_one_add_abs_neg_nat f N x
      have hpow : (|x| ^ δ + |x| ^ (-δ)) * |x| ^ (s.re - 1) =
          |x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1) := by
        rw [add_mul, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        ring_nf
      simp only [norm_mul, norm_sign_pow_zmod_eq_one ε hx, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, one_re,
        Complex.norm_real, Real.norm_eq_abs]
      calc ‖f x‖ * |Real.log (|x|)| * |x| ^ (s.re - 1)
          ≤ ((1 + |x|) ^ (-(N : ℝ)) *
              (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f)) *
              ((|x| ^ δ + |x| ^ (-δ)) / δ) * |x| ^ (s.re - 1) := by
            gcongr
        _ = (((|x| ^ δ + |x| ^ (-δ)) * |x| ^ (s.re - 1)) * (1 + |x|) ^ (-(N : ℝ))) *
              (δ⁻¹ * 2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by
            ring
        _ = ((|x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1)) * (1 + |x|) ^ (-(N : ℝ))) *
              (δ⁻¹ * 2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by
            rw [hpow]
    calc ∫ x : ℝ, ‖f x * ((Real.log |x| : ℝ) : ℂ) * (((|x| : ℝ) : ℂ) ^ (s - 1) *
            (SignType.sign x : ℂ) ^ ε.val)‖
        ≤ ∫ x : ℝ, ((|x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1)) * (1 + |x|) ^ (-(N : ℝ))) *
            (δ⁻¹ * 2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) :=
          integral_mono_ae (integrable_localZetaRealIntLogDeriv f ε hs).norm
            (hw_int.mul_const _) hpt
      _ = (δ⁻¹ * 2 ^ N * ∫ x : ℝ, (|x| ^ (s.re + δ - 1) + |x| ^ (s.re - δ - 1)) *
              (1 + |x|) ^ (-(N : ℝ))) *
            (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := by
          rw [integral_mul_const]; ring

/-- Applying `localZetaRealIntLogDerivCLM ε hs` to `f` gives `localZetaRealIntLogDeriv f ε s`. -/
@[simp]
theorem localZetaRealIntLogDerivCLM_apply (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℝ, ℂ)) :
    localZetaRealIntLogDerivCLM ε hs f = localZetaRealIntLogDeriv f ε s := by
  rfl

/-- Helper: pointwise quadratic Taylor remainder bound for `t ^ (s - 1)` when `0 < t` and
`‖s - s₀‖ < δ`. -/
private lemma norm_cpow_taylor_remainder_le {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {s s₀ : ℂ}
    (hs : ‖s - s₀‖ < δ) :
    ‖(t : ℂ) ^ (s - 1) - (t : ℂ) ^ (s₀ - 1) -
        (s - s₀) * ((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (s₀ - 1)‖ ≤
      ‖s - s₀‖ ^ 2 * (8 / δ ^ 2) * (t ^ (s₀.re + 3 * δ - 1) + t ^ (s₀.re - 3 * δ - 1)) := by
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  let w : ℂ := (s - s₀) * ((Real.log t : ℝ) : ℂ)
  have hcpow : (t : ℂ) ^ (s - 1) = (t : ℂ) ^ (s₀ - 1) * cexp w := by
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.cpow_def_of_ne_zero ht_ne,
      ← Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_log ht.le]
    dsimp only [w]
    ring
  have hfac : (t : ℂ) ^ (s - 1) - (t : ℂ) ^ (s₀ - 1) -
      (s - s₀) * ((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (s₀ - 1) =
      (t : ℂ) ^ (s₀ - 1) * (cexp w - 1 - w) := by
    rw [hcpow]
    dsimp only [w]
    ring
  have hexp_w : Real.exp ‖w‖ ≤ t ^ δ + t ^ (-δ) := by
    have hw_le : ‖w‖ ≤ δ * |Real.log t| := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
    have hexp1 : Real.exp (δ * |Real.log t|) ≤ Real.exp (δ * Real.log t) +
        Real.exp (-(δ * Real.log t)) := by
      rcases le_total 0 (Real.log t) with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos h, mul_neg]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hpow1 : Real.exp (δ * Real.log t) = t ^ δ := by
      rw [Real.rpow_def_of_pos ht, mul_comm]
    have hpow2 : Real.exp (-(δ * Real.log t)) = t ^ (-δ) := by
      rw [Real.rpow_def_of_pos ht, mul_neg, mul_comm]
    exact (Real.exp_le_exp.mpr hw_le).trans (hexp1.trans_eq (by rw [hpow1, hpow2]))
  have hcube : (t ^ δ + t ^ (-δ)) ^ 3 ≤ 8 * (t ^ (3 * δ) + t ^ (-3 * δ)) := by
    let m : ℝ := max (t ^ δ) (t ^ (-δ))
    have hle : t ^ δ + t ^ (-δ) ≤ 2 * m := by
      have := le_max_left (t ^ δ) (t ^ (-δ))
      have := le_max_right (t ^ δ) (t ^ (-δ))
      linarith
    have h3 : (t ^ δ + t ^ (-δ)) ^ 3 ≤ (2 * m) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
    have hm3 : m ^ 3 ≤ (t ^ δ) ^ 3 + (t ^ (-δ)) ^ 3 := by
      rcases le_total (t ^ δ) (t ^ (-δ)) with h | h
      · have hm_eq : m = t ^ (-δ) := max_eq_right h
        rw [hm_eq]
        exact le_add_of_nonneg_left (by positivity)
      · have hm_eq : m = t ^ δ := max_eq_left h
        rw [hm_eq]
        exact le_add_of_nonneg_right (by positivity)
    have hp1 : (t ^ δ) ^ 3 = t ^ (3 * δ) := by
      rw [← Real.rpow_natCast (t ^ δ) 3, ← Real.rpow_mul ht.le]
      ring_nf
    have hp2 : (t ^ (-δ)) ^ 3 = t ^ (-3 * δ) := by
      rw [← Real.rpow_natCast (t ^ (-δ)) 3, ← Real.rpow_mul ht.le]
      ring_nf
    calc (t ^ δ + t ^ (-δ)) ^ 3 ≤ (2 * m) ^ 3 := h3
      _ = 8 * m ^ 3 := by ring
      _ ≤ 8 * ((t ^ δ) ^ 3 + (t ^ (-δ)) ^ 3) := by gcongr
      _ = 8 * (t ^ (3 * δ) + t ^ (-3 * δ)) := by rw [hp1, hp2]
  have hlog : |Real.log t| ≤ (t ^ δ + t ^ (-δ)) / δ := abs_log_le_rpow_add_inv ht hδ
  rw [hfac, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  calc t ^ (s₀.re - 1) * ‖cexp w - 1 - w‖
      ≤ t ^ (s₀.re - 1) * (‖w‖ ^ 2 * Real.exp ‖w‖) := by
        gcongr
        exact norm_cexp_sub_one_sub_le w
    _ = t ^ (s₀.re - 1) * (‖s - s₀‖ ^ 2 * |Real.log t| ^ 2 * Real.exp ‖w‖) := by
        simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    _ ≤ t ^ (s₀.re - 1) * (‖s - s₀‖ ^ 2 * ((t ^ δ + t ^ (-δ)) / δ) ^ 2 * (t ^ δ + t ^ (-δ))) := by
        gcongr
    _ = ‖s - s₀‖ ^ 2 * ((1 / δ ^ 2) * ((t ^ δ + t ^ (-δ)) ^ 3 * t ^ (s₀.re - 1))) := by ring
    _ ≤ ‖s - s₀‖ ^ 2 * ((1 / δ ^ 2) * (8 * (t ^ (3 * δ) + t ^ (-3 * δ)) * t ^ (s₀.re - 1))) := by
        gcongr
    _ = ‖s - s₀‖ ^ 2 * (8 / δ ^ 2) *
          (t ^ (3 * δ) * t ^ (s₀.re - 1) + t ^ (-3 * δ) * t ^ (s₀.re - 1)) := by ring
    _ = ‖s - s₀‖ ^ 2 * (8 / δ ^ 2) * (t ^ (s₀.re + 3 * δ - 1) + t ^ (s₀.re - 3 * δ - 1)) := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]
        ring_nf

/-- **Strong-dual holomorphy on `Re(s) > 0`**: `s ↦ localZetaRealIntCLM ε hs` is complex
differentiable in `StrongDual ℂ 𝓢(ℝ, ℂ)` at every `s₀` with `0 < s₀.re`, with derivative
`localZetaRealIntLogDerivCLM ε hs₀`. -/
theorem hasDerivAt_localZetaRealIntCLM (ε : ZMod 2) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt (fun s : ℂ ↦ if hs : 0 < s.re then localZetaRealIntCLM ε hs else 0)
      (localZetaRealIntLogDerivCLM ε hs₀) s₀ := by
  refine hasDerivAt_strongDual_of_schwartz_quadratic_bound ?_
  set δ : ℝ := min (s₀.re / 8) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le : δ ≤ s₀.re / 8 := min_le_left _ _
  set N : ℕ := Nat.ceil (s₀.re + 3 * δ) + 2
  have hN1 : s₀.re + 3 * δ < (N : ℝ) := by
    have hceil : s₀.re + 3 * δ ≤ (Nat.ceil (s₀.re + 3 * δ) : ℝ) := Nat.le_ceil _
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hN2 : s₀.re - 3 * δ < (N : ℝ) := by linarith
  have hw_int : Integrable (fun x : ℝ ↦
      (|x| ^ (s₀.re + 3 * δ - 1) + |x| ^ (s₀.re - 3 * δ - 1)) * (1 + |x|) ^ (-(N : ℝ))) := by
    have hfun : (fun x : ℝ ↦ (|x| ^ (s₀.re + 3 * δ - 1) + |x| ^ (s₀.re - 3 * δ - 1)) *
        (1 + |x|) ^ (-(N : ℝ))) =
        fun x : ℝ ↦ |x| ^ (s₀.re + 3 * δ - 1) * (1 + |x|) ^ (-(N : ℝ)) +
          |x| ^ (s₀.re - 3 * δ - 1) * (1 + |x|) ^ (-(N : ℝ)) :=
      funext fun x ↦ add_mul _ _ _
    rw [hfun]
    exact (integrable_rpow_one_add_abs_neg_nat (by linarith) hN1).add
      (integrable_rpow_one_add_abs_neg_nat (by linarith) hN2)
  refine ⟨δ, hδ, Finset.Iic (N, 0),
    (8 / δ ^ 2 * 2 ^ N) * ∫ x : ℝ, (|x| ^ (s₀.re + 3 * δ - 1) + |x| ^ (s₀.re - 3 * δ - 1)) *
      (1 + |x|) ^ (-(N : ℝ)),
    by positivity, fun s hs f ↦ ?_⟩
  have hnorm_s : ‖s - s₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
  have hre_sub : |s.re - s₀.re| < δ :=
    lt_of_le_of_lt (by simpa [sub_re] using Complex.abs_re_le_norm (s - s₀)) hnorm_s
  have hs_pos : 0 < s.re := by linarith [(abs_lt.mp hre_sub).1]
  let g_int : ℂ → ℝ → ℂ := fun z x ↦
    f x * (((|x| : ℝ) : ℂ) ^ (z - 1) * (SignType.sign x : ℂ) ^ ε.val)
  have hint_g : ∀ {z : ℂ}, 0 < z.re → Integrable (g_int z) := by
    intro z hz
    set M : ℕ := Nat.ceil z.re + 2
    have hM : z.re < (M : ℝ) := by
      have hceil : z.re ≤ (Nat.ceil z.re : ℝ) := Nat.le_ceil _
      simp only [M, Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hmeas : AEStronglyMeasurable (g_int z) volume := by
      have h1 : Measurable (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ (z - 1)) :=
        (Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const _
      exact (f.continuous.measurable.mul
        (h1.mul (measurable_sign_pow_zmod ε))).aestronglyMeasurable
    refine ((integrable_rpow_one_add_abs_neg_nat hz hM).const_mul
      (2 ^ M * (Finset.Iic (M, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f)).mono' hmeas ?_
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hf_le := norm_schwartz_le_one_add_abs_neg_nat f M x
    simp only [g_int, norm_mul, norm_sign_pow_zmod_eq_one ε hx, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, one_re]
    calc ‖f x‖ * |x| ^ (z.re - 1)
        ≤ ((1 + |x|) ^ (-(M : ℝ)) *
            (2 ^ M * (Finset.Iic (M, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f)) *
            |x| ^ (z.re - 1) := by gcongr
      _ = 2 ^ M * (Finset.Iic (M, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f *
            (|x| ^ (z.re - 1) * (1 + |x|) ^ (-(M : ℝ))) := by ring
  have hdiff :
      (if hs' : 0 < s.re then localZetaRealIntCLM ε hs' else 0) f -
        (if hs' : 0 < s₀.re then localZetaRealIntCLM ε hs' else 0) f -
        (s - s₀) * localZetaRealIntLogDerivCLM ε hs₀ f =
      ∫ x : ℝ, (g_int s x - g_int s₀ x -
        (s - s₀) * (f x * ((Real.log |x| : ℝ) : ℂ) *
          (((|x| : ℝ) : ℂ) ^ (s₀ - 1) * (SignType.sign x : ℂ) ^ ε.val))) := by
    rw [dite_eq_left hs_pos, dite_eq_left hs₀,
      localZetaRealIntCLM_apply, localZetaRealIntCLM_apply,
      localZetaRealIntLogDerivCLM_apply, localZetaRealInt_def, localZetaRealInt_def,
      localZetaRealIntLogDeriv_def, ← integral_const_mul]
    change (∫ x : ℝ, g_int s x) - (∫ x : ℝ, g_int s₀ x) - _ = _
    rw [← integral_sub (hint_g hs_pos) (hint_g hs₀)]
    exact (integral_sub ((hint_g hs_pos).sub (hint_g hs₀))
      ((integrable_localZetaRealIntLogDeriv f ε hs₀).const_mul (s - s₀))).symm
  have hint_diff : Integrable (fun x : ℝ ↦ g_int s x - g_int s₀ x -
      (s - s₀) * (f x * ((Real.log |x| : ℝ) : ℂ) *
        (((|x| : ℝ) : ℂ) ^ (s₀ - 1) * (SignType.sign x : ℂ) ^ ε.val))) :=
    ((hint_g hs_pos).sub (hint_g hs₀)).sub
      ((integrable_localZetaRealIntLogDeriv f ε hs₀).const_mul (s - s₀))
  rw [hdiff]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ᵐ x : ℝ,
      ‖g_int s x - g_int s₀ x -
          (s - s₀) * (f x * ((Real.log |x| : ℝ) : ℂ) *
            (((|x| : ℝ) : ℂ) ^ (s₀ - 1) * (SignType.sign x : ℂ) ^ ε.val))‖ ≤
        ((|x| ^ (s₀.re + 3 * δ - 1) + |x| ^ (s₀.re - 3 * δ - 1)) * (1 + |x|) ^ (-(N : ℝ))) *
          ((8 / δ ^ 2 * 2 ^ N) * ‖s - s₀‖ ^ 2 *
            (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hfac :
        g_int s x - g_int s₀ x -
          (s - s₀) * (f x * ((Real.log |x| : ℝ) : ℂ) *
            (((|x| : ℝ) : ℂ) ^ (s₀ - 1) * (SignType.sign x : ℂ) ^ ε.val)) =
        f x * ((((|x| : ℝ) : ℂ) ^ (s - 1) - ((|x| : ℝ) : ℂ) ^ (s₀ - 1) -
          (s - s₀) * ((Real.log |x| : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s₀ - 1)) *
          (SignType.sign x : ℂ) ^ ε.val) := by
      dsimp only [g_int]
      ring
    have htay := norm_cpow_taylor_remainder_le hx_pos hδ hnorm_s
    have hf_le := norm_schwartz_le_one_add_abs_neg_nat f N x
    rw [hfac, norm_mul, norm_mul, norm_sign_pow_zmod_eq_one ε hx, mul_one]
    calc ‖f x‖ * ‖((|x| : ℝ) : ℂ) ^ (s - 1) - ((|x| : ℝ) : ℂ) ^ (s₀ - 1) -
            (s - s₀) * ((Real.log |x| : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s₀ - 1)‖
        ≤ ((1 + |x|) ^ (-(N : ℝ)) *
            (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f)) *
            (‖s - s₀‖ ^ 2 * (8 / δ ^ 2) *
              (|x| ^ (s₀.re + 3 * δ - 1) + |x| ^ (s₀.re - 3 * δ - 1))) := by
          gcongr
      _ = ((|x| ^ (s₀.re + 3 * δ - 1) + |x| ^ (s₀.re - 3 * δ - 1)) * (1 + |x|) ^ (-(N : ℝ))) *
            ((8 / δ ^ 2 * 2 ^ N) * ‖s - s₀‖ ^ 2 *
              (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by ring
  calc ∫ x : ℝ, ‖g_int s x - g_int s₀ x -
          (s - s₀) * (f x * ((Real.log |x| : ℝ) : ℂ) *
            (((|x| : ℝ) : ℂ) ^ (s₀ - 1) * (SignType.sign x : ℂ) ^ ε.val))‖
      ≤ ∫ x : ℝ, ((|x| ^ (s₀.re + 3 * δ - 1) + |x| ^ (s₀.re - 3 * δ - 1)) *
            (1 + |x|) ^ (-(N : ℝ))) *
          ((8 / δ ^ 2 * 2 ^ N) * ‖s - s₀‖ ^ 2 *
            (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) :=
        integral_mono_ae hint_diff.norm (hw_int.mul_const _) hpt
    _ = (8 / δ ^ 2 * 2 ^ N * ∫ x : ℝ,
            (|x| ^ (s₀.re + 3 * δ - 1) + |x| ^ (s₀.re - 3 * δ - 1)) *
              (1 + |x|) ^ (-(N : ℝ))) *
          ‖s - s₀‖ ^ 2 * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := by
        rw [integral_mul_const]; ring

/-- Helper: `Gammaℝ` is analytic away from `{-2k : k ∈ ℕ}`. -/
private lemma analyticAt_Gammaℝ_of_ne_neg_two_mul {s : ℂ}
    (hs : ∀ k : ℕ, s ≠ -((2 * k : ℕ) : ℂ)) : AnalyticAt ℂ Gammaℝ s := by
  have hne : Gammaℝ s ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := Gammaℝ_eq_zero_iff.mp hz
    exact hs k (by push_cast; exact hk)
  have h := (differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero hne)
  simpa only [Pi.inv_def, inv_inv] using h

/-- Helper: `rhoReal ε` is analytic away from its simple poles. -/
private lemma analyticAt_rhoReal_of_not_pole (ε : ZMod 2) {s : ℂ}
    (h0 : ε = 0 → ∀ k : ℕ, s ≠ -((2 * k : ℕ) : ℂ))
    (h1 : ε = 1 → ∀ k : ℕ, s ≠ -((2 * k + 1 : ℕ) : ℂ)) :
    AnalyticAt ℂ (rhoReal ε) s := by
  have hε : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  rcases hε ε with rfl | rfl
  · have hfun : rhoReal 0 = fun z : ℂ ↦ Gammaℝ z * (Gammaℝ (1 - z))⁻¹ := by
      ext z
      rw [rhoReal_zero, rhoRealEven_def, div_eq_mul_inv]
    rw [hfun]
    have hnum := analyticAt_Gammaℝ_of_ne_neg_two_mul (h0 rfl)
    have hden : AnalyticAt ℂ (fun z : ℂ ↦ (Gammaℝ (1 - z))⁻¹) s :=
      (differentiable_Gammaℝ_inv.comp
        ((differentiable_const (1 : ℂ)).sub differentiable_id)).analyticAt s
    exact hnum.mul hden
  · have hfun : rhoReal 1 = fun z : ℂ ↦ -I * (Gammaℝ (z + 1) * (Gammaℝ (2 - z))⁻¹) := by
      ext z
      rw [rhoReal_one, rhoRealOdd_def, div_eq_mul_inv]
    rw [hfun]
    have hs1 : ∀ k : ℕ, s + 1 ≠ -((2 * k : ℕ) : ℂ) := fun k hk ↦
      h1 rfl k (by
        have heq : s = -((2 * k : ℕ) : ℂ) - 1 := eq_sub_of_add_eq hk
        rw [heq]
        push_cast
        ring)
    have hnum : AnalyticAt ℂ (fun z : ℂ ↦ Gammaℝ (z + 1)) s :=
      AnalyticAt.comp (g := Gammaℝ) (f := fun z ↦ z + 1)
        (analyticAt_Gammaℝ_of_ne_neg_two_mul hs1) (analyticAt_id.add analyticAt_const)
    have hden : AnalyticAt ℂ (fun z : ℂ ↦ (Gammaℝ (2 - z))⁻¹) s :=
      (differentiable_Gammaℝ_inv.comp
        ((differentiable_const (2 : ℂ)).sub differentiable_id)).analyticAt s
    exact analyticAt_const.mul (hnum.mul hden)

/-- Helper: `localZetaRealCLM ε s` equals `localZetaRealIntCLM ε hs` on `0 < s.re`. -/
private lemma localZetaRealCLM_eq_int_of_re_pos (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    localZetaRealCLM ε s = localZetaRealIntCLM ε hs := by
  ext f
  rw [localZetaRealCLM_apply, localZetaReal_eq_int_of_re_pos f ε hs, localZetaRealIntCLM_apply]

/-- Helper: `localZetaRealCLM ε s` equals the functional-equation CLM on `s.re < 1`. -/
private lemma localZetaRealCLM_eq_rho_smul_of_re_lt_one (ε : ZMod 2) {s : ℂ} (hs : s.re < 1) :
    localZetaRealCLM ε s =
      rhoReal ε s •
        ((if hz : 0 < (1 - s).re then localZetaRealIntCLM ε hz else 0).comp
          (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ))) := by
  have hs' : 0 < (1 - s).re := by simp; linarith
  ext f
  rw [localZetaRealCLM_apply, localZetaReal_eq_rho_mul_int_of_re_lt_one f ε hs,
    smul_apply, ContinuousLinearMap.comp_apply, dite_eq_left hs',
    FourierTransform.fourierInvCLM_apply, localZetaRealIntCLM_apply, smul_eq_mul]

/-- Helper: `HasDerivAt` for the reflected-Fourier strong-dual family on `s.re < 1`. -/
private lemma hasDerivAt_localZetaReal_fourierInv_one_sub (ε : ZMod 2) {s₀ : ℂ}
    (hs₀ : s₀.re < 1) :
    ∃ Φ', HasDerivAt
      (fun z : ℂ ↦
        (if hz : 0 < (1 - z).re then localZetaRealIntCLM ε hz else 0).comp
          (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ)))
      Φ' s₀ := by
  have hs₀' : 0 < (1 - s₀).re := by simp; linarith
  have hbase := hasDerivAt_localZetaRealIntCLM ε hs₀'
  have hrefl := HasDerivAt.comp_one_sub_tvs hbase
  have hcomp := ContinuousLinearMap.precomp_hasDerivAt_strongDual
    (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ)) hrefl
  exact ⟨_, hcomp⟩

/-- **Strong-dual global holomorphy away from poles**: for every `ε : ZMod 2`,
`localZetaRealCLM ε` is complex differentiable in `StrongDual ℂ 𝓢(ℝ, ℂ)` at every non-pole
`s : ℂ`. -/
theorem differentiableAt_localZetaRealCLM_of_not_pole (ε : ZMod 2) {s : ℂ}
    (h0 : ε = 0 → ∀ k : ℕ, s ≠ -((2 * k : ℕ) : ℂ))
    (h1 : ε = 1 → ∀ k : ℕ, s ≠ -((2 * k + 1 : ℕ) : ℂ)) :
    DifferentiableAt ℂ (localZetaRealCLM ε) s := by
  by_cases hs : 0 < s.re
  · have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : localZetaRealCLM ε =ᶠ[𝓝 s]
        fun z : ℂ ↦ if hz : 0 < z.re then localZetaRealIntCLM ε hz else 0 := by
      filter_upwards [hopen.mem_nhds hs] with z hz
      rw [dite_eq_left hz, localZetaRealCLM_eq_int_of_re_pos ε hz]
    exact ((hasDerivAt_localZetaRealIntCLM ε hs).hasFDerivAt.congr_of_eventuallyEq
      hev).differentiableAt
  · have hs1 : s.re < 1 := by linarith
    have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    obtain ⟨Φ', hΦ'⟩ := hasDerivAt_localZetaReal_fourierInv_one_sub ε hs1
    have hrho : HasDerivAt (rhoReal ε) (deriv (rhoReal ε) s) s :=
      (analyticAt_rhoReal_of_not_pole ε h0 h1).differentiableAt.hasDerivAt
    have hprod := HasDerivAt.smul_tvs hrho hΦ'
    have hev : localZetaRealCLM ε =ᶠ[𝓝 s] fun z : ℂ ↦ rhoReal ε z •
        ((if hz : 0 < (1 - z).re then localZetaRealIntCLM ε hz else 0).comp
          (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ))) := by
      filter_upwards [hopen.mem_nhds hs1] with z hz
      exact localZetaRealCLM_eq_rho_smul_of_re_lt_one ε hz
    exact (hprod.hasFDerivAt.congr_of_eventuallyEq hev).differentiableAt

/-- Away from its simple poles, `localZetaReal f ε` is analytic at `s`. -/
theorem analyticAt_localZetaReal_of_not_pole (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (h0 : ε = 0 → ∀ k : ℕ, s ≠ -((2 * k : ℕ) : ℂ))
    (h1 : ε = 1 → ∀ k : ℕ, s ≠ -((2 * k + 1 : ℕ) : ℂ)) :
    AnalyticAt ℂ (localZetaReal f ε) s := by
  by_cases hs : 0 < s.re
  · exact analyticAt_localZetaReal_of_re_pos f ε hs
  · have hs1 : s.re < 1 := by linarith
    refine ((analyticAt_rhoReal_of_not_pole ε h0 h1).mul
      (analyticAt_localZetaRealInt_fourierInv_one_sub f ε hs1)).congr ?_
    exact (localZetaReal_eventuallyEq_rho_mul_int hs1 f ε).symm

/-- **Strong-dual simple-pole residue limit (even case)**: in `StrongDual ℂ 𝓢(ℝ, ℂ)`,
`(s + 2k) • localZetaRealCLM 0 s → localZetaRealZeroResidueCLM k` as `s → -2k` (`s ≠ -2k`). -/
theorem tendsto_sub_smul_localZetaRealCLM_zero (k : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - -((2 * k : ℕ) : ℂ)) • localZetaRealCLM 0 s)
      (𝓝[≠] (-((2 * k : ℕ) : ℂ))) (𝓝 (localZetaRealZeroResidueCLM k)) := by
  set s₀ : ℂ := -((2 * k : ℕ) : ℂ)
  have hs₀ : s₀.re < 1 := by
    simp only [s₀, neg_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  obtain ⟨Φ', hΦ'⟩ := hasDerivAt_localZetaReal_fourierInv_one_sub 0 hs₀
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hev : localZetaRealCLM 0 =ᶠ[𝓝[≠] s₀] fun z : ℂ ↦ rhoRealEven z •
      ((if hz : 0 < (1 - z).re then localZetaRealIntCLM 0 hz else 0).comp
        (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ))) := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hs₀)] with z hz
    rw [localZetaRealCLM_eq_rho_smul_of_re_lt_one 0 hz, rhoReal_zero]
  have hρ : Tendsto (fun z ↦ (z - s₀) * rhoRealEven z) (𝓝[≠] s₀)
      (𝓝 (residue rhoRealEven s₀)) :=
    tendsto_sub_mul_nhds_residue (meromorphic_rhoRealEven s₀)
      (neg_one_le_meromorphicOrderAt_rhoRealEven s₀)
  have hlim := tendsto_sub_smul_of_simple_pole_tvs hev hρ hΦ'.hasFDerivAt.continuousAt
  have heq_res : residue rhoRealEven s₀ •
      ((if hz : 0 < (1 - s₀).re then localZetaRealIntCLM 0 hz else 0).comp
        (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ))) =
      localZetaRealZeroResidueCLM k := by
    have hs₀' : 0 < (1 - s₀).re := by
      simp [s₀]
      linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
    ext f
    rw [localZetaRealZeroResidueCLM_apply, residue_localZetaReal_zero_eq_mul,
      smul_apply, ContinuousLinearMap.comp_apply, dite_eq_left hs₀',
      FourierTransform.fourierInvCLM_apply, localZetaRealIntCLM_apply, smul_eq_mul]
    simp [s₀, sub_neg_eq_add]
  rwa [heq_res] at hlim

/-- **Strong-dual simple-pole residue limit (odd case)**: in `StrongDual ℂ 𝓢(ℝ, ℂ)`,
`(s + 2k + 1) • localZetaRealCLM 1 s → localZetaRealOneResidueCLM k` as `s → -(2k + 1)`
(`s ≠ -(2k + 1)`). -/
theorem tendsto_sub_smul_localZetaRealCLM_one (k : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - -((2 * k + 1 : ℕ) : ℂ)) • localZetaRealCLM 1 s)
      (𝓝[≠] (-((2 * k + 1 : ℕ) : ℂ))) (𝓝 (localZetaRealOneResidueCLM k)) := by
  set s₀ : ℂ := -((2 * k + 1 : ℕ) : ℂ)
  have hs₀ : s₀.re < 1 := by
    simp only [s₀, neg_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]
  obtain ⟨Φ', hΦ'⟩ := hasDerivAt_localZetaReal_fourierInv_one_sub 1 hs₀
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hev : localZetaRealCLM 1 =ᶠ[𝓝[≠] s₀] fun z : ℂ ↦ rhoRealOdd z •
      ((if hz : 0 < (1 - z).re then localZetaRealIntCLM 1 hz else 0).comp
        (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ))) := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hs₀)] with z hz
    rw [localZetaRealCLM_eq_rho_smul_of_re_lt_one 1 hz, rhoReal_one]
  have hρ : Tendsto (fun z ↦ (z - s₀) * rhoRealOdd z) (𝓝[≠] s₀)
      (𝓝 (residue rhoRealOdd s₀)) :=
    tendsto_sub_mul_nhds_residue (meromorphic_rhoRealOdd s₀)
      (neg_one_le_meromorphicOrderAt_rhoRealOdd s₀)
  have hlim := tendsto_sub_smul_of_simple_pole_tvs hev hρ hΦ'.hasFDerivAt.continuousAt
  have heq_res : residue rhoRealOdd s₀ •
      ((if hz : 0 < (1 - s₀).re then localZetaRealIntCLM 1 hz else 0).comp
        (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ))) =
      localZetaRealOneResidueCLM k := by
    have hs₀' : 0 < (1 - s₀).re := by
      simp [s₀]
      linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]
    ext f
    rw [localZetaRealOneResidueCLM_apply, residue_localZetaReal_one_eq_mul,
      smul_apply, ContinuousLinearMap.comp_apply, dite_eq_left hs₀',
      FourierTransform.fourierInvCLM_apply, localZetaRealIntCLM_apply, smul_eq_mul]
    congr 2
    simp [s₀]
    ring
  rwa [heq_res] at hlim

/-- **Uniqueness of the meromorphic continuation of `localZetaReal f ε`**: any function `g : ℂ → ℂ`
that is analytic away from the simple poles `{-2k : k ∈ ℕ}` (for `ε = 0`) or
`{-(2k + 1) : k ∈ ℕ}` (for `ε = 1`) and agrees with `localZetaRealInt f ε` on `0 < s.re`
coincides with `localZetaReal f ε` at every non-pole `s : ℂ`. -/
theorem localZetaReal_unique_continuation (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {g : ℂ → ℂ}
    (hg_an : ∀ s : ℂ,
      (ε = 0 → ∀ k : ℕ, s ≠ -((2 * k : ℕ) : ℂ)) →
      (ε = 1 → ∀ k : ℕ, s ≠ -((2 * k + 1 : ℕ) : ℂ)) →
      AnalyticAt ℂ g s)
    (hg_eq : ∀ s : ℂ, 0 < s.re → g s = localZetaRealInt f ε s)
    {s : ℂ}
    (h0 : ε = 0 → ∀ k : ℕ, s ≠ -((2 * k : ℕ) : ℂ))
    (h1 : ε = 1 → ∀ k : ℕ, s ≠ -((2 * k + 1 : ℕ) : ℂ)) :
    g s = localZetaReal f ε s := by
  let P : Set ℂ :=
    {z : ℂ | ¬ ((ε = 0 → ∀ k : ℕ, z ≠ -((2 * k : ℕ) : ℂ)) ∧
      (ε = 1 → ∀ k : ℕ, z ≠ -((2 * k + 1 : ℕ) : ℂ)))}
  have hP_sub : P ⊆ Set.range (fun n : ℕ ↦ -(n : ℂ)) := by
    intro z hz
    simp only [P, mem_ofPred_eq, not_and, not_forall, not_not] at hz
    by_cases hz0 : ε = 0 → ∀ k : ℕ, z ≠ -((2 * k : ℕ) : ℂ)
    · obtain ⟨_, k, hk⟩ := hz hz0
      exact ⟨2 * k + 1, by rw [hk]⟩
    · push Not at hz0
      obtain ⟨_, k, hk⟩ := hz0
      exact ⟨2 * k, by rw [hk]⟩
  have hP_count : P.Countable := (Set.countable_range _).mono hP_sub
  have hP_re : ∀ z ∈ P, z.re ≤ 0 := fun z hz ↦ by
    obtain ⟨n, rfl⟩ := hP_sub hz
    simp only [neg_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg_on : AnalyticOnNhd ℂ g Pᶜ := fun z hz ↦ by
    simp only [P, mem_compl_iff, mem_ofPred_eq, not_not] at hz
    exact hg_an z hz.1 hz.2
  have hZ_on : AnalyticOnNhd ℂ (localZetaReal f ε) Pᶜ := fun z hz ↦ by
    simp only [P, mem_compl_iff, mem_ofPred_eq, not_not] at hz
    exact analyticAt_localZetaReal_of_not_pole f ε hz.1 hz.2
  have heq : ∀ z : ℂ, 0 < z.re → g z = localZetaReal f ε z := fun z hz ↦ by
    rw [hg_eq z hz, localZetaReal_eq_int_of_re_pos f ε hz]
  have hs_not : s ∉ P := by
    simp only [P, mem_ofPred_eq, not_not]
    exact ⟨h0, h1⟩
  exact eqOn_of_rightHalfPlane_analyticOnNhd hP_count hP_re hg_on hZ_on heq s hs_not

/-- **Strong-dual uniqueness of the meromorphic continuation of `localZetaRealCLM ε`**: any
`StrongDual ℂ 𝓢(ℝ, ℂ)`-valued family `Φ` whose scalar evaluations `z ↦ Φ z f` are analytic away
from the simple poles `{-2k : k ∈ ℕ}` (for `ε = 0`) or `{-(2k + 1) : k ∈ ℕ}` (for `ε = 1`) and
that agrees with `localZetaRealIntCLM ε` on `0 < s.re` coincides with `localZetaRealCLM ε` at
every non-pole `s : ℂ`. -/
theorem localZetaRealCLM_unique_continuation (ε : ZMod 2) {Φ : ℂ → StrongDual ℂ 𝓢(ℝ, ℂ)}
    (hΦ_an : ∀ f : 𝓢(ℝ, ℂ), ∀ s : ℂ,
      (ε = 0 → ∀ k : ℕ, s ≠ -((2 * k : ℕ) : ℂ)) →
      (ε = 1 → ∀ k : ℕ, s ≠ -((2 * k + 1 : ℕ) : ℂ)) →
      AnalyticAt ℂ (fun z ↦ Φ z f) s)
    (hΦ_eq : ∀ s : ℂ, (hs : 0 < s.re) → Φ s = localZetaRealIntCLM ε hs)
    {s : ℂ}
    (h0 : ε = 0 → ∀ k : ℕ, s ≠ -((2 * k : ℕ) : ℂ))
    (h1 : ε = 1 → ∀ k : ℕ, s ≠ -((2 * k + 1 : ℕ) : ℂ)) :
    Φ s = localZetaRealCLM ε s := by
  ext f
  rw [localZetaRealCLM_apply]
  exact localZetaReal_unique_continuation f ε (hΦ_an f)
    (fun z hz ↦ by
      have hz' := congrArg (fun T : StrongDual ℂ 𝓢(ℝ, ℂ) ↦ T f) (hΦ_eq z hz)
      simpa [localZetaRealIntCLM_apply] using hz')
    h0 h1

end NumberField.IdelicZeta
