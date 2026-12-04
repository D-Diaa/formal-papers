/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.Normalization
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Shared Holomorphic 1-Form Gluing Infrastructure

This module provides shared local-to-global 1-form gluing infrastructure on the normalization
`C.Normalization` of an ordinary nodal real plane curve, reused by both the polar 1-form in
`PolarCount` and the projective secant 1-form in `SecantForm`:

* Public holomorphic chart transition lemmas (`holChart_transition_contDiffOn`,
  `holChart_transition_analyticAt`, `holChart_deriv_transition_comp`,
  `holChart_deriv_transition_ne_zero`, `holChart_continuousOn_deriv_transition`,
  `holChartTranslate_deriv_transition`, `holChartTranslate_deriv_transition_symm`).
* Cross product `wedge3` on `ℂ³` and its equivalence with linear independence
  (`wedge3_ne_zero_iff_linearIndependent`).
* `immersion_lift_change`: relating two `LocalImmersion`s at the same point via an analytic
  nonvanishing scaling factor and the holomorphic chart transition derivative.
* `NodalPlaneCurve.LocalImmersion.eventually_shift`: shifting a `LocalImmersion` to nearby
  points in the same chart.
* `oneFormOfLocalVal`: assembling a global `ContinuousOneForm C.Normalization` from a
  chart-covariant, locally continuous assignment on `LocalImmersion`s.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ContDiff Manifold ComplexConjugate LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### Public holomorphic chart transition helpers -/

section ChartTransitions

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

theorem holChart_transition_contDiffOn (e₁ e₂ : HolChart M) :
    ContDiffOn ℂ ∞ (e₁.1.symm ≫ₕ e₂.1) (e₁.1.symm ≫ₕ e₂.1).source := by
  have h := (IsManifold.compatible_of_mem_maximalAtlas e₁.2 e₂.2).1
  simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, contDiffOn_univ] using h

theorem holChart_transition_differentiableAt (e₁ e₂ : HolChart M) {x : M}
    (hx₁ : x ∈ e₁.1.source) (hx₂ : x ∈ e₂.1.source) :
    DifferentiableAt ℂ (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x) := by
  have hmem : e₁.1 x ∈ (e₁.1.symm ≫ₕ e₂.1).source := by
    simp [e₁.1.map_source hx₁, e₁.1.left_inv hx₁, hx₂]
  have hdiff := (holChart_transition_contDiffOn e₁ e₂).differentiableOn (by simp)
  exact hdiff.differentiableAt ((e₁.1.symm ≫ₕ e₂.1).open_source.mem_nhds hmem)

theorem holChart_transition_analyticAt (e₁ e₂ : HolChart M) {x : M}
    (hx₁ : x ∈ e₁.1.source) (hx₂ : x ∈ e₂.1.source) :
    AnalyticAt ℂ (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x) := by
  have hmem : e₁.1 x ∈ (e₁.1.symm ≫ₕ e₂.1).source := by
    simp [e₁.1.map_source hx₁, e₁.1.left_inv hx₁, hx₂]
  have hdiff := (holChart_transition_contDiffOn e₁ e₂).differentiableOn (by simp)
  exact hdiff.analyticAt ((e₁.1.symm ≫ₕ e₂.1).open_source.mem_nhds hmem)

theorem holChart_deriv_transition_comp (e₁ e₂ e₃ : HolChart M) {x : M}
    (hx₁ : x ∈ e₁.1.source) (hx₂ : x ∈ e₂.1.source) (hx₃ : x ∈ e₃.1.source) :
    deriv (e₂.1.symm ≫ₕ e₃.1) (e₂.1 x) * deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x) =
      deriv (e₁.1.symm ≫ₕ e₃.1) (e₁.1 x) := by
  have hd₁₂ := holChart_transition_differentiableAt e₁ e₂ hx₁ hx₂
  have hd₂₃ := holChart_transition_differentiableAt e₂ e₃ hx₂ hx₃
  have hval : (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x) = e₂.1 x := by
    simp [OpenPartialHomeomorph.coe_trans, e₁.1.left_inv hx₁]
  have hcomp : HasDerivAt ((e₂.1.symm ≫ₕ e₃.1) ∘ (e₁.1.symm ≫ₕ e₂.1))
      (deriv (e₂.1.symm ≫ₕ e₃.1) (e₂.1 x) *
        deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x)) (e₁.1 x) := by
    rw [← hval]
    exact (hval.symm ▸ hd₂₃.hasDerivAt).comp (e₁.1 x) hd₁₂.hasDerivAt
  have hev : ((e₂.1.symm ≫ₕ e₃.1) ∘ (e₁.1.symm ≫ₕ e₂.1)) =ᶠ[𝓝 (e₁.1 x)]
      (e₁.1.symm ≫ₕ e₃.1) := by
    have hU : IsOpen ((e₁.1.symm ≫ₕ e₂.1).source ∩ (e₁.1.symm ≫ₕ e₃.1).source) :=
      (e₁.1.symm ≫ₕ e₂.1).open_source.inter (e₁.1.symm ≫ₕ e₃.1).open_source
    have hmem : e₁.1 x ∈
        (e₁.1.symm ≫ₕ e₂.1).source ∩ (e₁.1.symm ≫ₕ e₃.1).source := by
      simp [e₁.1.map_source hx₁, e₁.1.left_inv hx₁, hx₂, hx₃]
    filter_upwards [hU.mem_nhds hmem] with z hz
    have hz2 : e₁.1.symm z ∈ e₂.1.source := hz.1.2
    simp [OpenPartialHomeomorph.coe_trans, e₂.1.left_inv hz2]
  exact (hcomp.congr_of_eventuallyEq hev.symm).deriv.symm

theorem holChart_deriv_transition_self (e : HolChart M) {x : M} (hx : x ∈ e.1.source) :
    deriv (e.1.symm ≫ₕ e.1) (e.1 x) = 1 := by
  have hev : (e.1.symm ≫ₕ e.1 : ℂ → ℂ) =ᶠ[𝓝 (e.1 x)] id := by
    filter_upwards [e.1.open_target.mem_nhds (e.1.map_source hx)] with z hz
    simp [OpenPartialHomeomorph.coe_trans, e.1.right_inv hz]
  exact ((hasDerivAt_id (e.1 x)).congr_of_eventuallyEq hev).deriv

theorem holChart_deriv_transition_ne_zero (e₁ e₂ : HolChart M) {x : M}
    (hx₁ : x ∈ e₁.1.source) (hx₂ : x ∈ e₂.1.source) :
    deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x) ≠ 0 := by
  have h := holChart_deriv_transition_comp e₁ e₂ e₁ hx₁ hx₂ hx₁
  rw [holChart_deriv_transition_self e₁ hx₁] at h
  exact right_ne_zero_of_mul_eq_one h

theorem holChart_continuousOn_deriv_transition (e₁ e₂ : HolChart M) :
    ContinuousOn (fun x : M ↦ deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x))
      (e₁.1.source ∩ e₂.1.source) := by
  have hcont : ContinuousOn (deriv (e₁.1.symm ≫ₕ e₂.1))
      (e₁.1.symm ≫ₕ e₂.1).source :=
    ((holChart_transition_contDiffOn e₁ e₂).deriv_of_isOpen
      (e₁.1.symm ≫ₕ e₂.1).open_source (m := 0) (by simp)).continuousOn
  refine hcont.comp (e₁.1.continuousOn.mono inter_subset_left) fun x hx ↦ ?_
  simp [e₁.1.map_source hx.1, e₁.1.left_inv hx.1, hx.2]

variable [IsManifold 𝓘(ℂ, ℂ) ∞ M]

theorem holChartTranslate_deriv_transition (e : HolChart M) (c : ℂ) {x : M}
    (hx : x ∈ e.1.source) :
    deriv (e.1.symm ≫ₕ (holChartTranslate e c).1) (e.1 x) = 1 := by
  have hev : (e.1.symm ≫ₕ (holChartTranslate e c).1 : ℂ → ℂ) =ᶠ[𝓝 (e.1 x)]
      (fun z ↦ z - c) := by
    filter_upwards [e.1.open_target.mem_nhds (e.1.map_source hx)] with z hz
    simp [OpenPartialHomeomorph.coe_trans, holChartTranslate_val, e.1.right_inv hz]
  have hd : HasDerivAt (fun z : ℂ ↦ z - c) 1 (e.1 x) := by
    simpa using (hasDerivAt_id' (e.1 x)).sub_const c
  exact (hd.congr_of_eventuallyEq hev).deriv

theorem holChartTranslate_deriv_transition_symm (e : HolChart M) (c : ℂ) {x : M}
    (hx : x ∈ e.1.source) :
    deriv ((holChartTranslate e c).1.symm ≫ₕ e.1) ((holChartTranslate e c).1 x) = 1 := by
  have hx' : x ∈ (holChartTranslate e c).1.source := by
    simpa [holChartTranslate_val] using hx
  have h := holChart_deriv_transition_comp e (holChartTranslate e c) e hx hx' hx
  rw [holChartTranslate_deriv_transition e c hx, mul_one,
    holChart_deriv_transition_self e hx] at h
  exact h

end ChartTransitions

/-! ### Cross product on `ℂ³` and immersion lift changes -/

/-- The standard cross product `a × b` of two vectors in `ℂ³`. -/
def wedge3 (a b : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem wedge3_eq (a b : Fin 3 → ℂ) :
    wedge3 a b = ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by
  rw [wedge3]

theorem wedge3_smul_left (c : ℂ) (a b : Fin 3 → ℂ) :
    wedge3 (c • a) b = c • wedge3 a b := by
  ext k; fin_cases k <;> simp [wedge3] <;> ring

theorem wedge3_smul_right (c : ℂ) (a b : Fin 3 → ℂ) :
    wedge3 a (c • b) = c • wedge3 a b := by
  ext k; fin_cases k <;> simp [wedge3] <;> ring

theorem wedge3_self (a : Fin 3 → ℂ) : wedge3 a a = 0 := by
  ext k; fin_cases k <;> simp [wedge3] <;> ring

theorem wedge3_add_left (a b c : Fin 3 → ℂ) :
    wedge3 (a + b) c = wedge3 a c + wedge3 b c := by
  ext k; fin_cases k <;> simp [wedge3] <;> ring

theorem wedge3_add_right (a b c : Fin 3 → ℂ) :
    wedge3 a (b + c) = wedge3 a b + wedge3 a c := by
  ext k; fin_cases k <;> simp [wedge3] <;> ring

theorem wedge3_neg_right (a b : Fin 3 → ℂ) :
    wedge3 a (-b) = -wedge3 a b := by
  ext k; fin_cases k <;> simp [wedge3] <;> ring

theorem wedge3_swap (a b : Fin 3 → ℂ) :
    wedge3 a b = -wedge3 b a := by
  ext k; fin_cases k <;> simp [wedge3] <;> ring

theorem wedge3_ne_zero_iff_linearIndependent (a b : Fin 3 → ℂ) :
    wedge3 a b ≠ 0 ↔ LinearIndependent ℂ ![a, b] := by
  constructor
  · intro hne
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 • a + g 1 • b = 0 := by simpa [Fin.sum_univ_two] using hg
    have h0 : g 0 = 0 := by
      by_contra hg0_ne
      have ha : a = (-g 1 / g 0) • b := by
        ext k
        have hk := congr_fun hg0 k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        rw [div_mul_eq_mul_div, eq_div_iff hg0_ne]
        linear_combination hk
      have : wedge3 a b = 0 := by
        rw [ha, wedge3_smul_left, wedge3_self, smul_zero]
      exact hne this
    have h1 : g 1 = 0 := by
      by_contra hg1_ne
      have hb0 : b = 0 := by
        have h1' : g 1 • b = 0 := by simpa [h0] using hg0
        exact (smul_eq_zero.mp h1').resolve_left hg1_ne
      have : wedge3 a b = 0 := by
        rw [hb0]; ext k; fin_cases k <;> simp [wedge3]
      exact hne this
    intro i; fin_cases i <;> [exact h0; exact h1]
  · intro hli h0
    have ha_ne : a ≠ 0 := fun ha ↦
      (one_ne_zero (α := ℂ)) (by simpa using
        Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, ha]) 0)
    have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [wedge3] using congr_fun h0 0
    have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [wedge3] using congr_fun h0 1
    have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [wedge3] using congr_fun h0 2
    by_cases ha0 : a 0 ≠ 0
    · have hcomb : b 0 • a + (-a 0) • b = 0 := by
        ext i; fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · ring
        · linear_combination -hc2
        · linear_combination hc1
      have := Fintype.linearIndependent_iff.mp hli ![b 0, -a 0]
        (by simpa [Fin.sum_univ_two] using hcomb) 1
      exact ha0 (neg_eq_zero.mp (by simpa using this))
    · by_cases ha1 : a 1 ≠ 0
      · have hcomb : b 1 • a + (-a 1) • b = 0 := by
          ext i; fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          · linear_combination hc2
          · ring
          · linear_combination -hc0
        have := Fintype.linearIndependent_iff.mp hli ![b 1, -a 1]
          (by simpa [Fin.sum_univ_two] using hcomb) 1
        exact ha1 (neg_eq_zero.mp (by simpa using this))
      · have ha2 : a 2 ≠ 0 := fun h2 ↦ ha_ne (funext fun i ↦ by
          fin_cases i <;> [exact not_not.mp ha0; exact not_not.mp ha1; exact h2])
        have hcomb : b 2 • a + (-a 2) • b = 0 := by
          ext i; fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          · linear_combination -hc1
          · linear_combination hc0
          · ring
        have := Fintype.linearIndependent_iff.mp hli ![b 2, -a 2]
          (by simpa [Fin.sum_univ_two] using hcomb) 1
        exact ha2 (neg_eq_zero.mp (by simpa using this))

/-- Comparing two `LocalImmersion`s `L₁, L₂` at the same point `y : C.Normalization`:
near `0`, `L₂.γ (h z) = c z • L₁.γ z` for an analytic nonvanishing function `c`, where
`h = L₁.φ.1.symm ≫ₕ L₂.φ.1` has `h 0 = 0`, `deriv h 0 ≠ 0`, and
`deriv L₂.γ 0 = (deriv h 0)⁻¹ • (deriv c 0 • L₁.γ 0 + c 0 • deriv L₁.γ 0)`. -/
theorem immersion_lift_change {C : NodalPlaneCurve} {y : C.Normalization}
    (L₁ L₂ : C.LocalImmersion y) :
    let h : ℂ → ℂ := L₁.φ.1.symm ≫ₕ L₂.φ.1
    AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 ≠ 0 ∧
      ∃ c : ℂ → ℂ, AnalyticAt ℂ c 0 ∧ c 0 ≠ 0 ∧
        (∀ᶠ z in 𝓝 (0 : ℂ), L₂.γ (h z) = c z • L₁.γ z) ∧
        deriv L₂.γ 0 =
          (deriv h 0)⁻¹ • (deriv c 0 • L₁.γ 0 + c 0 • deriv L₁.γ 0) := by
  intro h
  have hh_an : AnalyticAt ℂ h 0 := by
    have := holChart_transition_analyticAt L₁.φ L₂.φ L₁.hy L₂.hy
    rwa [L₁.hφy] at this
  have hh0 : h 0 = 0 := by
    simp [h, OpenPartialHomeomorph.coe_trans, ← L₁.hφy, L₁.φ.1.left_inv L₁.hy, L₂.hφy]
  have hh'_ne : deriv h 0 ≠ 0 := by
    have := holChart_deriv_transition_ne_zero L₁.φ L₂.φ L₁.hy L₂.hy
    rwa [L₁.hφy] at this
  have hk_ex : ∃ k₀ : Fin 3, L₁.γ 0 k₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact L₁.hγ0_ne (funext hall)
  obtain ⟨k₀, hk₀⟩ := hk_ex
  let c : ℂ → ℂ := fun z ↦ L₂.γ (h z) k₀ / L₁.γ z k₀
  have hc_an : AnalyticAt ℂ c 0 := by
    have hnum : AnalyticAt ℂ (fun z ↦ L₂.γ (h z) k₀) 0 := by
      have h2 := L₂.hγ_anal k₀
      rw [← hh0] at h2
      exact h2.comp hh_an
    exact hnum.div (L₁.hγ_anal k₀) hk₀
  have hh_tend : Tendsto h (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [hh0] using hh_an.continuousAt.tendsto
  have hmem_src : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ (L₁.φ.1.symm ≫ₕ L₂.φ.1).source := by
    have h0 : (0 : ℂ) ∈ (L₁.φ.1.symm ≫ₕ L₂.φ.1).source := by
      rw [← L₁.hφy]; simp [L₁.φ.1.map_source L₁.hy, L₁.φ.1.left_inv L₁.hy, L₂.hy]
    exact (L₁.φ.1.symm ≫ₕ L₂.φ.1).open_source.mem_nhds h0
  have hrel_ev : ∀ᶠ z in 𝓝 (0 : ℂ), L₂.γ (h z) = c z • L₁.γ z := by
    have hpull := hh_tend.eventually L₂.hγ_ev
    have hk₀_ev : ∀ᶠ z in 𝓝 (0 : ℂ), L₁.γ z k₀ ≠ 0 :=
      (L₁.hγ_anal k₀).continuousAt.eventually_ne hk₀
    filter_upwards [L₁.hγ_ev, hpull, hmem_src, hk₀_ev] with z ⟨_, hne₁, hres₁⟩
        ⟨_, hne₂, hres₂⟩ hsrc hzk₀
    have hpt : L₂.φ.1.symm (h z) = L₁.φ.1.symm z := by
      change L₂.φ.1.symm (L₂.φ.1 (L₁.φ.1.symm z)) = L₁.φ.1.symm z
      exact L₂.φ.1.left_inv hsrc.2
    have hmk : Projectivization.mk ℂ (L₂.γ (h z)) hne₂ =
        Projectivization.mk ℂ (L₁.γ z) hne₁ := by
      rw [← hres₂, hpt, hres₁]
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
    have hα_eq : α = c z := by
      have hk := congr_fun hα k₀
      simp only [Pi.smul_apply, smul_eq_mul] at hk
      simp only [c, ← hk, mul_div_cancel_right₀ _ hzk₀]
    rw [← hα, hα_eq]
  have hc0_eq : L₂.γ 0 = c 0 • L₁.γ 0 := by
    have h := hrel_ev.self_of_nhds
    rwa [hh0] at h
  have hc0_ne : c 0 ≠ 0 := fun h0 ↦ L₂.hγ0_ne (by simpa [h0] using hc0_eq)
  have hderiv_eq : deriv L₂.γ 0 =
      (deriv h 0)⁻¹ • (deriv c 0 • L₁.γ 0 + c 0 • deriv L₁.γ 0) := by
    have hdiff₁ : ∀ k, DifferentiableAt ℂ (fun z ↦ L₁.γ z k) 0 :=
      fun k ↦ (L₁.hγ_anal k).differentiableAt
    have hdiff₂ : ∀ k, DifferentiableAt ℂ (fun z ↦ L₂.γ z k) 0 :=
      fun k ↦ (L₂.hγ_anal k).differentiableAt
    ext k
    rw [deriv_pi_apply hdiff₂]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, deriv_pi_apply hdiff₁]
    have hcomp : HasDerivAt (fun z ↦ L₂.γ (h z) k)
        (deriv (fun w ↦ L₂.γ w k) 0 * deriv h 0) 0 := by
      have h2' : HasDerivAt (fun w ↦ L₂.γ w k) (deriv (fun w ↦ L₂.γ w k) 0) (h 0) := by
        rw [hh0]; exact (hdiff₂ k).hasDerivAt
      exact HasDerivAt.comp (0 : ℂ) h2' hh_an.differentiableAt.hasDerivAt
    have hprod : HasDerivAt (fun z ↦ c z * L₁.γ z k)
        (deriv c 0 * L₁.γ 0 k + c 0 * deriv (fun w ↦ L₁.γ w k) 0) 0 :=
      hc_an.differentiableAt.hasDerivAt.fun_mul (hdiff₁ k).hasDerivAt
    have heq : (fun z ↦ L₂.γ (h z) k) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ c z * L₁.γ z k) :=
      hrel_ev.mono fun z hz ↦ by simpa using congr_fun hz k
    have hval := (hcomp.congr_of_eventuallyEq heq.symm).unique hprod
    calc deriv (fun w ↦ L₂.γ w k) 0
        = (deriv h 0)⁻¹ * (deriv (fun w ↦ L₂.γ w k) 0 * deriv h 0) := by
            field_simp [hh'_ne]
      _ = (deriv h 0)⁻¹ * (deriv c 0 * L₁.γ 0 k + c 0 * deriv (fun w ↦ L₁.γ w k) 0) := by
            rw [hval]
  exact ⟨hh_an, hh0, hh'_ne, c, hc_an, hc0_ne, hrel_ev, hderiv_eq⟩

/-- Shifting a `LocalImmersion` `L` at `y₀` to nearby points `L.φ.1.symm z` via
`holChartTranslate L.φ z` and `t ↦ L.γ (z + t)`. -/
theorem NodalPlaneCurve.LocalImmersion.eventually_shift {C : NodalPlaneCurve}
    {y₀ : C.Normalization} (L : C.LocalImmersion y₀) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      ∃ L' : C.LocalImmersion (L.φ.1.symm z),
        L'.φ = holChartTranslate L.φ z ∧
        L'.γ = (fun t ↦ L.γ (z + t)) ∧
        deriv L'.γ 0 = deriv L.γ z := by
  have hγ_an_ev : ∀ k : Fin 3, ∀ᶠ z in 𝓝 (0 : ℂ),
      AnalyticAt ℂ (fun w ↦ L.γ w k) z :=
    fun k ↦ (L.hγ_anal k).eventually_analyticAt
  have hγ_all_an : ∀ᶠ z in 𝓝 (0 : ℂ),
      ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ L.γ w k) z := by
    filter_upwards [hγ_an_ev 0, hγ_an_ev 1, hγ_an_ev 2] with z h0 h1 h2 k
    fin_cases k <;> assumption
  have hli_ev : ∀ᶠ z in 𝓝 (0 : ℂ), LinearIndependent ℂ ![L.γ z, deriv L.γ z] := by
    have hne0 : wedge3 (L.γ 0) (deriv L.γ 0) ≠ 0 :=
      (wedge3_ne_zero_iff_linearIndependent _ _).mpr L.hγ_li
    have hk_ex : ∃ k : Fin 3, wedge3 (L.γ 0) (deriv L.γ 0) k ≠ 0 := by
      by_contra hall; push Not at hall; exact hne0 (funext hall)
    obtain ⟨k, hk⟩ := hk_ex
    have hcont_w : ContinuousAt (fun z ↦ wedge3 (L.γ z) (deriv L.γ z) k) 0 := by
      have hcγ : ∀ j, ContinuousAt (fun z ↦ L.γ z j) 0 :=
        fun j ↦ (L.hγ_anal j).continuousAt
      have hcγ' : ∀ j, ContinuousAt (fun z ↦ deriv (fun w ↦ L.γ w j) z) 0 :=
        fun j ↦ (L.hγ_anal j).deriv.continuousAt
      have heq : (fun z ↦ deriv L.γ z) =ᶠ[𝓝 (0 : ℂ)]
          (fun z j ↦ deriv (fun w ↦ L.γ w j) z) := by
        filter_upwards [hγ_all_an] with z hz
        ext j; exact deriv_pi_apply (fun j ↦ (hz j).differentiableAt) j
      have hcongr : (fun z ↦ wedge3 (L.γ z) (deriv L.γ z) k) =ᶠ[𝓝 (0 : ℂ)]
          (fun z ↦ wedge3 (L.γ z) (fun j ↦ deriv (fun w ↦ L.γ w j) z) k) :=
        heq.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz]
      refine ContinuousAt.congr ?_ hcongr.symm
      fin_cases k
      · change ContinuousAt (fun z ↦
          L.γ z 1 * deriv (fun w ↦ L.γ w 2) z - L.γ z 2 * deriv (fun w ↦ L.γ w 1) z) 0
        exact ((hcγ 1).mul (hcγ' 2)).sub ((hcγ 2).mul (hcγ' 1))
      · change ContinuousAt (fun z ↦
          L.γ z 2 * deriv (fun w ↦ L.γ w 0) z - L.γ z 0 * deriv (fun w ↦ L.γ w 2) z) 0
        exact ((hcγ 2).mul (hcγ' 0)).sub ((hcγ 0).mul (hcγ' 2))
      · change ContinuousAt (fun z ↦
          L.γ z 0 * deriv (fun w ↦ L.γ w 1) z - L.γ z 1 * deriv (fun w ↦ L.γ w 0) z) 0
        exact ((hcγ 0).mul (hcγ' 1)).sub ((hcγ 1).mul (hcγ' 0))
    filter_upwards [hcont_w.eventually_ne hk] with z hzk
    exact (wedge3_ne_zero_iff_linearIndependent _ _).mp fun h0 ↦ hzk (by simp [h0])
  filter_upwards [L.hγ_ev.eventually_nhds, hγ_all_an, hli_ev] with z hz_nhds hz_an hz_li
  obtain ⟨hz_tgt, hγz_ne, hres_z⟩ := hz_nhds.self_of_nhds
  let φ' : HolChart C.Normalization := holChartTranslate L.φ z
  let γ' : ℂ → Fin 3 → ℂ := fun t ↦ L.γ (z + t)
  have hshift_an : ∀ k : Fin 3, AnalyticAt ℂ (fun t ↦ γ' t k) 0 := fun k ↦ by
    have hadd : AnalyticAt ℂ (fun t : ℂ ↦ z + t) 0 := analyticAt_const.add analyticAt_id
    have hzk := hz_an k
    rw [show z = (fun t : ℂ ↦ z + t) 0 by simp] at hzk
    exact hzk.comp hadd
  have hderiv_shift : deriv γ' 0 = deriv L.γ z := by
    ext k
    rw [deriv_pi_apply (fun j ↦ (hshift_an j).differentiableAt),
      deriv_pi_apply (fun j ↦ (hz_an j).differentiableAt)]
    have hadd : HasDerivAt (fun t : ℂ ↦ z + t) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) z).fun_add (hasDerivAt_id' (0 : ℂ))
    have h1 : HasDerivAt (fun w ↦ L.γ w k) (deriv (fun w ↦ L.γ w k) z) (z + 0) := by
      simpa using (hz_an k).differentiableAt.hasDerivAt
    have hc : HasDerivAt (fun t : ℂ ↦ L.γ (z + t) k) (deriv (fun w ↦ L.γ w k) z * 1) 0 :=
      HasDerivAt.comp (0 : ℂ) h1 hadd
    simpa [γ'] using hc.deriv
  have hγ'_ev : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ φ'.1.target ∧ ∃ hne : γ' t ≠ 0,
      C.resolve (φ'.1.symm t) = Projectivization.mk ℂ (γ' t) hne := by
    have hadd_tend : Tendsto (fun t : ℂ ↦ z + t) (𝓝 (0 : ℂ)) (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).add (tendsto_id (x := 𝓝 (0 : ℂ)))
    filter_upwards [hadd_tend.eventually hz_nhds] with t ⟨ht_tgt, hne, hres⟩
    refine ⟨?_, hne, ?_⟩
    · simp only [φ', holChartTranslate_val, OpenPartialHomeomorph.transHomeomorph_target,
        Set.mem_preimage, Homeomorph.subRight_symm_apply]
      simpa [add_comm] using ht_tgt
    · have hsymm : φ'.1.symm t = L.φ.1.symm (z + t) := by
        simp [φ', holChartTranslate_val, add_comm]
      rw [hsymm]; exact hres
  refine ⟨⟨φ', ?_, ?_, γ', hshift_an, by simpa [γ'] using hγz_ne, ?_, hγ'_ev, ?_⟩,
    rfl, rfl, hderiv_shift⟩
  · simp [φ', holChartTranslate_val, L.φ.1.map_target hz_tgt]
  · simp [φ', holChartTranslate_val, L.φ.1.right_inv hz_tgt]
  · simpa [γ'] using hres_z.symm
  · simpa [γ', hderiv_shift] using hz_li

/-- Assemble a global `ContinuousOneForm C.Normalization` from a chart-covariant, locally
continuous evaluation `val y L` on `LocalImmersion`s. -/
theorem oneFormOfLocalVal {C : NodalPlaneCurve}
    (val : ∀ y : C.Normalization, C.LocalImmersion y → ℂ)
    (hchange : ∀ (y : C.Normalization) (L₁ L₂ : C.LocalImmersion y),
      val y L₂ = (deriv (L₁.φ.1.symm ≫ₕ L₂.φ.1) 0)⁻¹ * val y L₁)
    (hcont : ∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
      ∃ f : ℂ → ℂ, ContinuousAt f 0 ∧ f 0 = val y₀ L ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
          L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
            val (L.φ.1.symm z) L' = f z) :
    ∃ α : ContinuousOneForm C.Normalization,
      (∀ (y : C.Normalization) (L : C.LocalImmersion y), α.repr L.φ y = val y L) ∧
      (∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
        ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
          L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
            α.repr L.φ (L.φ.1.symm z) = val (L.φ.1.symm z) L') := by
  classical
  let L_of : ∀ y : C.Normalization, C.LocalImmersion y :=
    fun y ↦ Classical.choice (C.exists_localImmersion y)
  let r : HolChart C.Normalization → C.Normalization → ℂ := fun e y ↦
    if y ∈ e.1.source then
      (deriv ((L_of y).φ.1.symm ≫ₕ e.1) 0)⁻¹ * val y (L_of y)
    else 0
  have hr_change : ∀ (e₁ e₂ : HolChart C.Normalization) {y : C.Normalization},
      y ∈ e₁.1.source → y ∈ e₂.1.source →
        r e₂ y = (deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 y))⁻¹ * r e₁ y := by
    intro e₁ e₂ y hy₁ hy₂
    simp only [r, hy₁, hy₂, ↓reduceIte]
    have hcomp := holChart_deriv_transition_comp (L_of y).φ e₁ e₂ (L_of y).hy hy₁ hy₂
    rw [(L_of y).hφy] at hcomp
    rw [← hcomp, mul_inv, mul_assoc]
  have hr_L : ∀ (y : C.Normalization) (L : C.LocalImmersion y), r L.φ y = val y L := by
    intro y L
    simp only [r, L.hy, ↓reduceIte]
    exact (hchange y (L_of y) L).symm
  have hr_shift : ∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
        L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
          r L.φ (L.φ.1.symm z) = val (L.φ.1.symm z) L' := by
    intro y₀ L
    have h0_tgt : (0 : ℂ) ∈ L.φ.1.target := L.hφy ▸ L.φ.1.map_source L.hy
    filter_upwards [L.φ.1.open_target.mem_nhds h0_tgt] with z hz L' hφ' _
    have hsrc : L.φ.1.symm z ∈ L.φ.1.source := L.φ.1.map_target hz
    have hch := hr_change L'.φ L.φ L'.hy hsrc
    rw [hr_L _ L'] at hch
    have hder : deriv (L'.φ.1.symm ≫ₕ L.φ.1) (L'.φ.1 (L.φ.1.symm z)) = 1 := by
      rw [hφ']
      exact holChartTranslate_deriv_transition_symm L.φ z hsrc
    rw [hder, inv_one, one_mul] at hch
    exact hch
  have hr_cont : ∀ e : HolChart C.Normalization, ContinuousOn (r e) e.1.source := by
    intro e y₀ hy₀
    refine (ContinuousAt.continuousWithinAt ?_)
    let L := L_of y₀
    obtain ⟨f, hf_cont, hf0, hf_ev⟩ := hcont y₀ L
    have hcomp_ev : ∀ᶠ z in 𝓝 (0 : ℂ), r L.φ (L.φ.1.symm z) = f z := by
      filter_upwards [L.eventually_shift, hr_shift y₀ L, hf_ev] with z
        ⟨L', hφ', hγ', _⟩ h1 h2
      rw [h1 L' hφ' hγ', h2 L' hφ' hγ']
    have hcont_L_at : ContinuousAt (r L.φ) y₀ := by
      have hφ_tend : Tendsto L.φ.1 (𝓝 y₀) (𝓝 (0 : ℂ)) := by
        have h :=
          (L.φ.1.continuousOn.continuousAt (L.φ.1.open_source.mem_nhds L.hy)).tendsto
        rwa [L.hφy] at h
      have hev_y : r L.φ =ᶠ[𝓝 y₀] fun y ↦ f (L.φ.1 y) := by
        filter_upwards [hφ_tend.eventually hcomp_ev,
          L.φ.1.open_source.mem_nhds L.hy] with y hy hsrc
        rwa [L.φ.1.left_inv hsrc] at hy
      have hfc : ContinuousAt (fun y ↦ f (L.φ.1 y)) y₀ := by
        have hf' : ContinuousAt f (L.φ.1 y₀) := by rwa [L.hφy]
        exact hf'.comp
          (L.φ.1.continuousOn.continuousAt (L.φ.1.open_source.mem_nhds L.hy))
      exact hfc.congr hev_y.symm
    have hopen : IsOpen (L.φ.1.source ∩ e.1.source) :=
      L.φ.1.open_source.inter e.1.open_source
    have hmem : y₀ ∈ L.φ.1.source ∩ e.1.source := ⟨L.hy, hy₀⟩
    have hev_e : r e =ᶠ[𝓝 y₀]
        fun y ↦ (deriv (L.φ.1.symm ≫ₕ e.1) (L.φ.1 y))⁻¹ * r L.φ y := by
      filter_upwards [hopen.mem_nhds hmem] with y ⟨hyL, hye⟩
      exact hr_change L.φ e hyL hye
    have htr_cont :
        ContinuousAt (fun y ↦ (deriv (L.φ.1.symm ≫ₕ e.1) (L.φ.1 y))⁻¹) y₀ :=
      ((holChart_continuousOn_deriv_transition L.φ e).continuousAt
        (hopen.mem_nhds hmem)).inv₀ (holChart_deriv_transition_ne_zero L.φ e L.hy hy₀)
    exact (htr_cont.mul hcont_L_at).congr hev_e.symm
  exact ⟨⟨r, hr_cont, hr_change⟩, hr_L, hr_shift⟩

/-! ### Filter-based wrappers for local index power bounds -/

/-- Filter-based wrapper for `ContinuousOneForm.localIndex_eq_pow_of_lt_norm` at a chart centered
at `0`. -/
theorem localIndex_eq_pow_of_eventually_lt {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M] (α : ContinuousOneForm M)
    (φ : HolChart M) {y : M}
    (hy : y ∈ φ.1.source) (hφy : φ.1 y = 0) {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hlt : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ‖α.repr φ (φ.1.symm z) - c * z ^ k‖ < ‖c‖ * ‖z‖ ^ k) :
    α.localIndex y = (k : ℤ) := by
  have h0_tgt : (0 : ℂ) ∈ φ.1.target := hφy ▸ φ.1.map_source hy
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp φ.1.open_target 0 h0_tgt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
  obtain ⟨r₂, hr₂, hb₂⟩ := hlt
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine α.localIndex_eq_pow_of_lt_norm φ hy hr ?_ hc hk ?_
  · rw [hφy]; exact (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hball₁
  · intro w hw_pos hw_lt
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    have hdist : dist w 0 < r₂ := by
      simpa [dist_zero_right] using lt_of_lt_of_le hw_lt (min_le_right r₁ r₂)
    have hlt' := hb₂ hdist hw_ne
    simpa [hφy, norm_mul, norm_pow] using hlt'

/-- Filter-based wrapper for `ContinuousOneForm.localIndex_eq_neg_pow_of_lt_norm` at a chart
centered at `0`. -/
theorem localIndex_eq_neg_pow_of_eventually_lt {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M] (α : ContinuousOneForm M)
    (φ : HolChart M) {y : M}
    (hy : y ∈ φ.1.source) (hφy : φ.1 y = 0) {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hlt : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ‖α.repr φ (φ.1.symm z) - c * (conj z) ^ k‖ < ‖c‖ * ‖z‖ ^ k) :
    α.localIndex y = -(k : ℤ) := by
  have h0_tgt : (0 : ℂ) ∈ φ.1.target := hφy ▸ φ.1.map_source hy
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp φ.1.open_target 0 h0_tgt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
  obtain ⟨r₂, hr₂, hb₂⟩ := hlt
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine α.localIndex_eq_neg_pow_of_lt_norm φ hy hr ?_ hc hk ?_
  · rw [hφy]; exact (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hball₁
  · intro w hw_pos hw_lt
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    have hdist : dist w 0 < r₂ := by
      simpa [dist_zero_right] using lt_of_lt_of_le hw_lt (min_le_right r₁ r₂)
    have hlt' := hb₂ hdist hw_ne
    simpa [hφy, map_pow, norm_mul, norm_pow, Complex.norm_conj] using hlt'

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
