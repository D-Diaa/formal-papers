/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.HilbertSphereMorse

import PaperLib.Analysis.CalculusOfVariations.SphereRadialTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Two-Pass Quantitative Path Deformation on the Hilbert Sphere

This module proves the quantitative two-pass (even/odd interval) mountain pass deformation lemma
`PaperLib.CalculusOfVariations.exists_ps_morse_point_along_path` on
`PaperLib.CalculusOfVariations.hilbertSphere j μ`, combining the first-order radial-step descent
(`case1_interval_step`) with the second-order 2D Fang--Ghoussoub unit-field descent
(`case2_interval_step`).

## Main declarations

- `PaperLib.CalculusOfVariations.exists_ps_morse_point_along_path`: quantitative deformation
  selection theorem on `PaperLib.CalculusOfVariations.hilbertSphere j μ` producing an approximate
  critical point with constrained derivative norm `≤ ε^(α/(2(α+2)))` and approximate constrained
  Morse index `≤ 1`.

## Source correspondence

- Borthwick--Chang--Jeanjean--Soave (2024) / Fang--Ghoussoub (1994), Section 3 (Fang--Ghoussoub
  quantitative deformation step in the proof of Theorem 1 of Borthwick--Chang--Jeanjean--Soave).

## References

* J. Borthwick, X. Chang, L. Jeanjean, and N. Soave, *Bounded Palais--Smale sequences with
  Morse type information for some constrained functionals*, Trans. Amer. Math. Soc. **377**
  (2024), 4481--4517.
* G. Fang and N. Ghoussoub, *Morse-type information on Palais--Smale sequences obtained by
  minimax principles*, Comm. Pure Appl. Math. **47** (1994), 1595--1653.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace PaperLib.CalculusOfVariations

section DeformationLemma

private noncomputable def plateauCutoff (a₀ a₁ b₁ b₀ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - a₀) / (a₁ - a₀)) ((b₀ - t) / (b₀ - b₁))))

private theorem continuous_plateauCutoff (a₀ a₁ b₁ b₀ : ℝ) :
    Continuous (plateauCutoff a₀ a₁ b₁ b₀) := by
  change Continuous (fun t : ℝ ↦ max 0 (min 1 (min ((t - a₀) / (a₁ - a₀)) ((b₀ - t) / (b₀ - b₁)))))
  fun_prop

private theorem plateauCutoff_bounds (a₀ a₁ b₁ b₀ t : ℝ) :
    0 ≤ plateauCutoff a₀ a₁ b₁ b₀ t ∧ plateauCutoff a₀ a₁ b₁ b₀ t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem plateauCutoff_eq_zero_of_le {a₀ a₁ b₁ b₀ t : ℝ} (ha : a₀ < a₁) (ht : t ≤ a₀) :
    plateauCutoff a₀ a₁ b₁ b₀ t = 0 := by
  have h1 : (t - a₀) / (a₁ - a₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans h1))

private theorem plateauCutoff_eq_zero_of_ge {a₀ a₁ b₁ b₀ t : ℝ} (hb : b₁ < b₀) (ht : b₀ ≤ t) :
    plateauCutoff a₀ a₁ b₁ b₀ t = 0 := by
  have h1 : (b₀ - t) / (b₀ - b₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans h1))

private theorem plateauCutoff_eq_one {a₀ a₁ b₁ b₀ t : ℝ} (ha : a₀ < a₁) (hb : b₁ < b₀)
    (ht₁ : a₁ ≤ t) (ht₂ : t ≤ b₁) : plateauCutoff a₀ a₁ b₁ b₀ t = 1 := by
  have h1 : 1 ≤ (t - a₀) / (a₁ - a₀) := (one_le_div (by linarith)).mpr (by linarith)
  have h2 : 1 ≤ (b₀ - t) / (b₀ - b₁) := (one_le_div (by linarith)).mpr (by linarith)
  dsimp [plateauCutoff]
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]


private theorem foldl_disjoint_support {X : Type*} [TopologicalSpace X]
    {S : ℕ → Set (Icc (0 : ℝ) 1)}
    {step : ℕ → C(Icc (0 : ℝ) 1, X) → C(Icc (0 : ℝ) 1, X)}
    (hsupp : ∀ k γ t, t ∉ S k → step k γ t = γ t)
    (hsame : ∀ k γ₁ γ₂, (∀ t ∈ S k, γ₁ t = γ₂ t) → ∀ t ∈ S k, step k γ₁ t = step k γ₂ t)
    {l : List ℕ} (hl : l.Nodup)
    (hdisj : ∀ k₁ ∈ l, ∀ k₂ ∈ l, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂))
    (γ₀ : C(Icc (0 : ℝ) 1, X)) :
    (∀ t, (∀ k ∈ l, t ∉ S k) → l.foldl (fun γ k ↦ step k γ) γ₀ t = γ₀ t) ∧
    (∀ k ∈ l, ∀ t ∈ S k, l.foldl (fun γ k ↦ step k γ) γ₀ t = step k γ₀ t) := by
  induction l generalizing γ₀ with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    have hdisj_as : ∀ k₁ ∈ as, ∀ k₂ ∈ as, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) :=
      fun k₁ hk₁ k₂ hk₂ ↦ hdisj k₁ (List.mem_cons_of_mem a hk₁) k₂ (List.mem_cons_of_mem a hk₂)
    obtain ⟨ih_out, ih_in⟩ := ih hl.2 hdisj_as (step a γ₀)
    refine ⟨fun t ht ↦ ?_, fun k hk t ht ↦ ?_⟩
    · rw [List.foldl_cons, ih_out t (fun k hk ↦ ht k (List.mem_cons_of_mem a hk)),
        hsupp a γ₀ t (ht a List.mem_cons_self)]
    · rw [List.foldl_cons]
      rcases List.mem_cons.mp hk with hka | hkas
      · rw [hka] at ht ⊢
        exact ih_out t fun k' hk' hmem ↦ (hdisj a List.mem_cons_self k'
          (List.mem_cons_of_mem a hk') (fun h ↦ hl.1 (h ▸ hk'))).le_bot ⟨ht, hmem⟩
      · have hne : a ≠ k := fun h ↦ hl.1 (h ▸ hkas)
        have hdisj_ak := hdisj a List.mem_cons_self k (List.mem_cons_of_mem a hkas) hne
        rw [ih_in k hkas t ht]
        exact hsame k (step a γ₀) γ₀
          (fun s hs ↦ hsupp a γ₀ s fun hsa ↦ hdisj_ak.le_bot ⟨hsa, hs⟩) t ht

private noncomputable def radialStep {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) (μ : ℝ) (hμ : 0 < μ) (a₀ a₁ b₁ b₀ : ℝ) (hab0 : a₀ ≤ b₀) (s_step : ℝ)
    (γ_curr : C(Icc (0 : ℝ) 1, E)) (v_field : C(Icc a₀ b₀, E)) : C(Icc (0 : ℝ) 1, E) :=
  ⟨fun t ↦ radialCurve j μ (γ_curr t)
      (obliqueProj j μ (γ_curr t) (v_field (projIcc a₀ b₀ hab0 t.1)))
      (plateauCutoff a₀ a₁ b₁ b₀ t.1 * s_step), by
    let v_ext : C(Icc (0 : ℝ) 1, E) :=
      ⟨fun t ↦ obliqueProj j μ (γ_curr t) (v_field (projIcc a₀ b₀ hab0 t.1)), by
        have h1 : Continuous (fun t : Icc (0 : ℝ) 1 ↦ obliqueProjCLM j μ (γ_curr t)) :=
          (continuous_obliqueProjCLM j μ).comp γ_curr.continuous
        have h2 : Continuous (fun t : Icc (0 : ℝ) 1 ↦ v_field (projIcc a₀ b₀ hab0 t.1)) :=
          v_field.continuous.comp (continuous_projIcc.comp continuous_subtype_val)
        simpa only [obliqueProjCLM_apply] using h1.clm_apply h2⟩
    let s_ext : Icc (0 : ℝ) 1 → ℝ := fun t ↦ plateauCutoff a₀ a₁ b₁ b₀ t.1 * s_step
    have hs_cont : Continuous s_ext :=
      ((continuous_plateauCutoff a₀ a₁ b₁ b₀).comp continuous_subtype_val).mul continuous_const
    exact continuous_radialCurve_comp hμ γ_curr.continuous v_ext.continuous hs_cont⟩

private lemma radialStep_apply {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : E →L[ℝ] H) (μ : ℝ) (hμ : 0 < μ)
    (a₀ a₁ b₁ b₀ : ℝ) (hab0 : a₀ ≤ b₀) (s_step : ℝ) (γ_curr : C(Icc (0 : ℝ) 1, E))
    (v_field : C(Icc a₀ b₀, E)) (t : Icc (0 : ℝ) 1) :
    radialStep j μ hμ a₀ a₁ b₁ b₀ hab0 s_step γ_curr v_field t =
      radialCurve j μ (γ_curr t) (obliqueProj j μ (γ_curr t) (v_field (projIcc a₀ b₀ hab0 t.1)))
        (plateauCutoff a₀ a₁ b₁ b₀ t.1 * s_step) := rfl

private lemma quad_max_bound {ζ ε₁ s : ℝ} (hζ : 0 < ζ) :
    2 * ε₁ * s - (ζ / 8) * s ^ 2 ≤ 8 * ε₁ ^ 2 / ζ := by
  have h : 0 ≤ (ζ * s - 8 * ε₁) ^ 2 / (8 * ζ) := div_nonneg (sq_nonneg _) (by positivity)
  have heq : 8 * ε₁ ^ 2 / ζ - (2 * ε₁ * s - (ζ / 8) * s ^ 2) =
      (ζ * s - 8 * ε₁) ^ 2 / (8 * ζ) := by
    field_simp [hζ.ne']; ring
  linarith

private theorem radialStep_eq_self {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : E →L[ℝ] H) (μ : ℝ) (hμ : 0 < μ)
    {a₀ a₁ b₁ b₀ : ℝ} (ha : a₀ < a₁) (hb : b₁ < b₀) (hab0 : a₀ ≤ b₀) (s_step : ℝ)
    (γ_c : C(Icc (0 : ℝ) 1, E)) (v_field : C(Icc a₀ b₀, E))
    {t : Icc (0 : ℝ) 1} (ht : t.1 ∉ Icc a₀ b₀) :
    radialStep j μ hμ a₀ a₁ b₁ b₀ hab0 s_step γ_c v_field t = γ_c t := by
  rw [radialStep_apply]
  by_cases hle : t.1 ≤ a₀
  · rw [plateauCutoff_eq_zero_of_le ha hle, zero_mul, radialCurve_zero]
  · push Not at hle
    have hge : b₀ ≤ t.1 := le_of_not_gt fun hlt ↦ ht ⟨hle.le, hlt.le⟩
    rw [plateauCutoff_eq_zero_of_ge hb hge, zero_mul, radialCurve_zero]

private theorem radialStep_mem_paths {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {j : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    {w₁ w₂ : E} {a₀ a₁ b₁ b₀ s_step : ℝ} (ha0 : 0 < a₀) (ha : a₀ < a₁) (hb : b₁ < b₀)
    (hb0 : b₀ < 1) (hab0 : a₀ ≤ b₀) {γ_c : C(Icc (0 : ℝ) 1, E)}
    (hγ : γ_c ∈ sphereMountainPassPaths j μ w₁ w₂) (v_field : C(Icc a₀ b₀, E)) :
    radialStep j μ hμ a₀ a₁ b₁ b₀ hab0 s_step γ_c v_field ∈ sphereMountainPassPaths j μ w₁ w₂ :=
  ⟨fun t ↦ radialCurve_mem_sphere hμ ((mem_sphereMountainPassPaths_iff.mp hγ).1 t)
    (by
      rw [obliqueProj_def]
      exact sub_inner_div_smul_mem_hilbertSphereTangent hμ
        ((mem_sphereMountainPassPaths_iff.mp hγ).1 t) _) _,
   by
     rw [radialStep_eq_self j μ hμ ha hb hab0 s_step γ_c v_field (fun h ↦ by linarith [h.1])]
     exact (mem_sphereMountainPassPaths_iff.mp hγ).2.1,
   by
     rw [radialStep_eq_self j μ hμ ha hb hab0 s_step γ_c v_field (fun h ↦ by linarith [h.2])]
     exact (mem_sphereMountainPassPaths_iff.mp hγ).2.2⟩

private theorem radialStep_eq_of_eq_on {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) (μ : ℝ) (hμ : 0 < μ) (a₀ a₁ b₁ b₀ s_step : ℝ) (hab0 : a₀ ≤ b₀)
    {γ₁ γ₂ : C(Icc (0 : ℝ) 1, E)} (v_field : C(Icc a₀ b₀, E))
    (heq : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc a₀ b₀ → γ₁ t = γ₂ t) :
    ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc a₀ b₀ →
      radialStep j μ hμ a₀ a₁ b₁ b₀ hab0 s_step γ₁ v_field t =
        radialStep j μ hμ a₀ a₁ b₁ b₀ hab0 s_step γ₂ v_field t := fun t ht ↦ by
  rw [radialStep_apply, radialStep_apply, heq t ht]

private theorem case1_interval_step {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {j : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {φ : E → ℝ} {α : ℝ}
    (hα_pos : 0 < α) {w₁ w₂ : E} {K M L₀ C_R C₂ B₂ s_max C_P C₁ δ η₀ s₁ ε : ℝ}
    (hM_pos : 0 < M) (hL₀_pos : 0 < L₀) (hCR : 0 < C_R) (hC₂ : 0 < C₂)
    (hs₁_pos : 0 < s₁) (hs₁_max : s₁ ≤ s_max) (hs_max_le : s_max ≤ 1)
    (hs₁_CR : C_R * s₁ ≤ η₀ / 4) (hs₁_B₂C₂ : (B₂ + C₂) * s₁ ≤ δ / 2)
    (hη₀_pos : 0 < η₀) (hη₀_rpow : η₀ ≤ η₀ ^ α) (hη₀_pow_C₁ : C₁ * η₀ ^ α ≤ δ / 2)
    (h10ε : 10 * ε ≤ (δ / 4) * s₁) (hδ_pos : 0 < δ) (hε_pos : 0 < ε)
    (hM : ∀ u₁ u₂, ‖u₁‖ ≤ K + 1 → ‖u₂‖ ≤ K + 1 →
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α)
    (hLH : ∀ u, ‖u‖ ≤ K + 1 → ‖fderiv ℝ φ u‖ ≤ L₀)
    (hball : ∀ x : E, ‖x‖ ≤ K + 1 / 2 → ∀ v : E, ‖v‖ ≤ 2 → ∀ s ∈ Icc 0 s_max,
      ‖radialCurve j μ x v s - x‖ ≤ C_R * s)
    (hcurves : ∀ x ∈ hilbertSphere j μ, ‖x‖ ≤ K + 1 / 2 →
      ∀ v ∈ hilbertSphereTangent j x, ‖v‖ ≤ 2 →
      let g : ℝ → ℝ := fun s ↦ φ (radialCurve j μ x v s)
      let g' : ℝ → ℝ := fun s ↦ fderiv ℝ φ (radialCurve j μ x v s) (radialCurve' j μ x v s)
      let g'' : ℝ → ℝ := fun s ↦
        fderiv ℝ (fderiv ℝ φ) (radialCurve j μ x v s)
          (radialCurve' j μ x v s) (radialCurve' j μ x v s) +
          fderiv ℝ φ (radialCurve j μ x v s) (radialCurve'' j μ x v s)
      (∀ s, HasDerivAt g (g' s) s) ∧ (∀ s, HasDerivAt g' (g'' s) s) ∧
      g' 0 = fderiv ℝ φ x v ∧ |g'' 0| ≤ B₂ ∧ ∀ s ∈ Icc 0 s_max, |g'' s - g'' 0| ≤ C₂ * s ^ α)
    (hC₁ : 2 * M + L₀ * C_P ≤ C₁) {a₀ a₁ b₁ b₀ : ℝ}
    (ha : a₀ < a₁) (hb : b₁ < b₀) (hab0 : a₀ ≤ b₀)
    {γ_base : C(Icc (0 : ℝ) 1, E)} (hγ_base : γ_base ∈ sphereMountainPassPaths j μ w₁ w₂)
    {u_k : E} (hu_norm : ‖u_k‖ ≤ K)
    (hbase_near : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc a₀ b₀ → ‖γ_base t - u_k‖ ≤ η₀ / 2)
    (hbase_norm : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc a₀ b₀ → ‖γ_base t‖ ≤ K + 1 / 2)
    (hproj_unif : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc a₀ b₀ → ∀ w ∈ hilbertSphereTangent j u_k,
      ‖w‖ = 1 → ‖obliqueProj j μ (γ_base t) w - w‖ ≤ C_P * η₀ ∧
        ‖obliqueProj j μ (γ_base t) w‖ ≤ 2)
    (hcase1 : δ < constrainedDerivNorm j u_k (fderiv ℝ φ u_k)) :
    ∃ (s_step : ℝ) (v_field : C(Icc a₀ b₀, E)), 0 ≤ s_step ∧
      let step_k := radialStep j μ hμ a₀ a₁ b₁ b₀ hab0 s_step γ_base v_field
      (∀ t, ‖step_k t - γ_base t‖ ≤ η₀ / 4) ∧
      (∀ t, φ (step_k t) ≤ φ (γ_base t) + ε / 4) ∧
      (∀ t : Icc (0 : ℝ) 1, a₁ ≤ t.1 → t.1 ≤ b₁ → φ (step_k t) ≤ φ (γ_base t) - 10 * ε) := by
  obtain ⟨v_k, hv_tan, hv_norm, hv_lt⟩ := exists_unit_mem_tangent_apply_lt_neg hδ_pos.le hcase1
  let v_field : C(Icc a₀ b₀, E) := ContinuousMap.const _ v_k
  refine ⟨s₁, v_field, hs₁_pos.le, ?_⟩
  let step_k := radialStep j μ hμ a₀ a₁ b₁ b₀ hab0 s₁ γ_base v_field
  have hstep_drop : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc a₀ b₀ → ∀ s ∈ Icc 0 s₁,
      let v' := obliqueProj j μ (γ_base t) v_k
      φ (radialCurve j μ (γ_base t) v' s) ≤ φ (γ_base t) - (δ / 4) * s := by
    intro t ht s hs v'
    obtain ⟨hv'_sub, hv'_bd⟩ := hproj_unif t ht v_k hv_tan hv_norm
    have hx_sph := (mem_sphereMountainPassPaths_iff.mp hγ_base).1 t
    have hx_bd := hbase_norm t ht
    have hv'_tan : v' ∈ hilbertSphereTangent j (γ_base t) := by
      dsimp only [v']; rw [obliqueProj_def]
      exact sub_inner_div_smul_mem_hilbertSphereTangent hμ hx_sph v_k
    have hx_near : ‖γ_base t - u_k‖ ≤ η₀ := by linarith [hbase_near t ht]
    have hd_diff : |fderiv ℝ φ (γ_base t) v' - fderiv ℝ φ u_k v_k| ≤ δ / 2 := by
      have hsp : fderiv ℝ φ (γ_base t) v' - fderiv ℝ φ u_k v_k =
          (fderiv ℝ φ (γ_base t) - fderiv ℝ φ u_k) v' + fderiv ℝ φ u_k (v' - v_k) := by
        rw [sub_apply, map_sub]; ring
      have hpow : ‖γ_base t - u_k‖ ^ α ≤ η₀ ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) hx_near hα_pos.le
      have hCP_nn : 0 ≤ C_P :=
        nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hv'_sub) hη₀_pos
      have t1 : |(fderiv ℝ φ (γ_base t) - fderiv ℝ φ u_k) v'| ≤ M * η₀ ^ α * 2 := by
        have hb := (fderiv ℝ φ (γ_base t) - fderiv ℝ φ u_k).le_opNorm v'
        rw [Real.norm_eq_abs] at hb
        exact hb.trans (mul_le_mul ((hM _ _ (by linarith) (by linarith)).trans
          (mul_le_mul_of_nonneg_left hpow hM_pos.le)) hv'_bd (norm_nonneg _)
          (mul_nonneg hM_pos.le (Real.rpow_nonneg hη₀_pos.le _)))
      have t2 : |fderiv ℝ φ u_k (v' - v_k)| ≤ L₀ * C_P * η₀ ^ α := by
        have hb := (fderiv ℝ φ u_k).le_opNorm (v' - v_k); rw [Real.norm_eq_abs] at hb
        exact hb.trans ((mul_le_mul (hLH u_k (by linarith)) (hv'_sub.trans
          (mul_le_mul_of_nonneg_left hη₀_rpow hCP_nn))
          (norm_nonneg _) hL₀_pos.le).trans_eq (by ring))
      rw [hsp]
      have hsum := (abs_add_le _ _).trans (add_le_add t1 t2)
      have hmul := mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg hη₀_pos.le α)
      rw [add_mul] at hmul
      linarith
    have hg'_lt : fderiv ℝ φ (γ_base t) v' ≤ -δ / 2 := by
      linarith [(le_abs_self _).trans hd_diff, hv_lt]
    obtain ⟨hder₁, hder₂, _, hg''0_bd, hg''_diff⟩ :=
      hcurves (γ_base t) hx_sph hx_bd v' hv'_tan hv'_bd
    have hg''_le : ∀ τ ∈ Icc 0 s₁,
        fderiv ℝ (fderiv ℝ φ) (radialCurve j μ (γ_base t) v' τ)
          (radialCurve' j μ (γ_base t) v' τ) (radialCurve' j μ (γ_base t) v' τ) +
          fderiv ℝ φ (radialCurve j μ (γ_base t) v' τ)
            (radialCurve'' j μ (γ_base t) v' τ) ≤ B₂ + C₂ := fun τ hτ ↦ by
      have h1 := hg''_diff τ ⟨hτ.1, hτ.2.trans hs₁_max⟩
      have hτp : τ ^ α ≤ 1 := Real.rpow_le_one hτ.1 (hτ.2.trans (hs₁_max.trans hs_max_le)) hα_pos.le
      linarith [(abs_le.mp hg''0_bd).2, (abs_le.mp h1).2, mul_le_of_le_one_right hC₂.le hτp]
    have htay := quad_taylor_upper_of_second_deriv_le hs₁_pos.le hder₁ hder₂ hg''_le hs
    rw [radialCurve_zero, radialCurve'_zero] at htay
    have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans hg''0_bd
    have hsq_le : ((B₂ + C₂) / 2) * s ^ 2 ≤ (δ / 4) * s := by
      have h1 : (B₂ + C₂) * s ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_left hs.2 (by linarith)).trans hs₁_B₂C₂
      calc ((B₂ + C₂) / 2) * s ^ 2 = ((B₂ + C₂) * s / 2) * s := by ring
        _ ≤ ((δ / 2) / 2) * s := mul_le_mul_of_nonneg_right (by linarith) hs.1
        _ = (δ / 4) * s := by ring
    linarith [mul_le_mul_of_nonneg_right hg'_lt hs.1]
  have hout : ∀ t : Icc (0 : ℝ) 1, t.1 ∉ Icc a₀ b₀ → step_k t = γ_base t := fun t ht ↦
    radialStep_eq_self j μ hμ ha hb hab0 s₁ γ_base v_field ht
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ht1 ht2 ↦ ?_⟩
  · by_cases htJ : t.1 ∈ Icc a₀ b₀
    · have hψ := plateauCutoff_bounds a₀ a₁ b₁ b₀ t.1
      have hs_mem : plateauCutoff a₀ a₁ b₁ b₀ t.1 * s₁ ∈ Icc 0 s_max :=
        ⟨mul_nonneg hψ.1 hs₁_pos.le, (mul_le_of_le_one_left hs₁_pos.le hψ.2).trans hs₁_max⟩
      have h1 := hball (γ_base t) (hbase_norm t htJ) _
        (hproj_unif t htJ v_k hv_tan hv_norm).2 _ hs_mem
      have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs₁_pos.le hψ.2) hCR.le
      rw [show step_k t = _ from radialStep_apply j μ hμ a₀ a₁ b₁ b₀ hab0 s₁ γ_base v_field t,
        projIcc_of_mem hab0 htJ]
      exact h1.trans (h2.trans hs₁_CR)
    · rw [hout t htJ, sub_self, norm_zero]; positivity
  · by_cases htJ : t.1 ∈ Icc a₀ b₀
    · have hψ := plateauCutoff_bounds a₀ a₁ b₁ b₀ t.1
      have hs_mem : plateauCutoff a₀ a₁ b₁ b₀ t.1 * s₁ ∈ Icc 0 s₁ :=
        ⟨mul_nonneg hψ.1 hs₁_pos.le, mul_le_of_le_one_left hs₁_pos.le hψ.2⟩
      have hdrop := hstep_drop t htJ _ hs_mem
      dsimp only [v_field, ContinuousMap.const_apply] at *
      rw [show step_k t = _ from radialStep_apply j μ hμ a₀ a₁ b₁ b₀ hab0 s₁ γ_base v_field t]
      dsimp only [v_field, ContinuousMap.const_apply]
      linarith [mul_nonneg (by positivity : 0 ≤ δ / 4) hs_mem.1]
    · rw [hout t htJ]; linarith
  · have htJ : t.1 ∈ Icc a₀ b₀ := ⟨ha.le.trans ht1, ht2.trans hb.le⟩
    have hdrop := hstep_drop t htJ s₁ ⟨hs₁_pos.le, le_rfl⟩
    rw [show step_k t = _ from radialStep_apply j μ hμ a₀ a₁ b₁ b₀ hab0 s₁ γ_base v_field t,
      plateauCutoff_eq_one ha hb ht1 ht2, one_mul]
    dsimp only [v_field, ContinuousMap.const_apply]
    linarith

private theorem case2_interval_step {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {j : E →L[ℝ] H} (hj : ‖j‖ ≤ 1) {μ : ℝ} (hμ : 0 < μ) {φ : E → ℝ} {α : ℝ}
    (hα_pos : 0 < α) (hφ_c2 : ContDiff ℝ 2 φ) {w₁ w₂ : E}
    {K M L₀ H₀ C_R C₂ s_max C_P C₃ ζ η₀ s₂ ε₁ ε : ℝ}
    (hM_pos : 0 < M) (hL₀_pos : 0 < L₀) (hH₀_pos : 0 < H₀) (hCR : 0 < C_R) (hC₂ : 0 < C₂)
    (hs₂_pos : 0 < s₂) (hs₂_max : s₂ ≤ s_max) (hs₂_CR : C_R * s₂ ≤ η₀ / 4)
    (hs₂_C₂ : C₂ * s₂ ^ α ≤ ζ / 4) (hη₀_pos : 0 < η₀) (hη₀_rpow : η₀ ≤ η₀ ^ α)
    (hη₀_pow_C₃ : C₃ * η₀ ^ α ≤ ζ / 2) (h10ε : 10 * ε ≤ (ζ / 16) * s₂ ^ 2)
    (hζ_pos : 0 < ζ) (hε₁_pos : 0 < ε₁) (hε₁_s₂ : 2 * ε₁ * s₂ ≤ (ζ / 16) * s₂ ^ 2)
    (hε₁_sq : 8 * ε₁ ^ 2 / ζ ≤ ε / 4) (hε_pos : 0 < ε)
    (hM : ∀ u₁ u₂, ‖u₁‖ ≤ K + 1 → ‖u₂‖ ≤ K + 1 →
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
        ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α)
    (hLH : ∀ u, ‖u‖ ≤ K + 1 → ‖fderiv ℝ φ u‖ ≤ L₀ ∧ ‖fderiv ℝ (fderiv ℝ φ) u‖ ≤ H₀)
    (hball : ∀ x : E, ‖x‖ ≤ K + 1 / 2 → ∀ v : E, ‖v‖ ≤ 2 → ∀ s ∈ Icc 0 s_max,
      ‖radialCurve j μ x v s - x‖ ≤ C_R * s)
    (hcurves : ∀ x ∈ hilbertSphere j μ, ‖x‖ ≤ K + 1 / 2 →
      ∀ v ∈ hilbertSphereTangent j x, ‖v‖ ≤ 2 →
      let g : ℝ → ℝ := fun s ↦ φ (radialCurve j μ x v s)
      let g' : ℝ → ℝ := fun s ↦ fderiv ℝ φ (radialCurve j μ x v s) (radialCurve' j μ x v s)
      let g'' : ℝ → ℝ := fun s ↦
        fderiv ℝ (fderiv ℝ φ) (radialCurve j μ x v s)
          (radialCurve' j μ x v s) (radialCurve' j μ x v s) +
          fderiv ℝ φ (radialCurve j μ x v s) (radialCurve'' j μ x v s)
      (∀ s, HasDerivAt g (g' s) s) ∧ (∀ s, HasDerivAt g' (g'' s) s) ∧
      g' 0 = fderiv ℝ φ x v ∧ g'' 0 = constrainedSecondDeriv j φ x v v ∧
      ∀ s ∈ Icc 0 s_max, |g'' s - g'' 0| ≤ C₂ * s ^ α)
    (hC₃ : 4 * M + 3 * H₀ * C_P +
      (4 * (M * (K + 1) + L₀) / μ + 3 * L₀ * (K + 1) * C_P / μ) ≤ C₃)
    {a₀ a₁ b₁ b₀ : ℝ} (ha0 : 0 < a₀) (ha : a₀ < a₁) (ha1b1 : a₁ ≤ b₁) (hb : b₁ < b₀)
    (hb0 : b₀ < 1) (hab0 : a₀ ≤ b₀) {γ_base : C(Icc (0 : ℝ) 1, E)}
    (hγ_base : γ_base ∈ sphereMountainPassPaths j μ w₁ w₂) {u_k : E}
    (hu_sph : u_k ∈ hilbertSphere j μ) (hu_norm : ‖u_k‖ ≤ K)
    (hbase_near : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc a₀ b₀ → ‖γ_base t - u_k‖ ≤ η₀ / 2)
    (hbase_norm : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc a₀ b₀ → ‖γ_base t‖ ≤ K + 1 / 2)
    (hproj_unif : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc a₀ b₀ → ∀ w ∈ hilbertSphereTangent j u_k,
      ‖w‖ = 1 → ‖obliqueProj j μ (γ_base t) w - w‖ ≤ C_P * η₀ ∧
        ‖obliqueProj j μ (γ_base t) w‖ ≤ 2)
    (hcase2 : 2 ≤ approxConstrainedMorseIndex j φ u_k ζ) :
    ∃ (s_step : ℝ) (v_field : C(Icc a₀ b₀, E)), 0 ≤ s_step ∧
      let step_k := radialStep j μ hμ a₀ a₁ b₁ b₀ hab0 s_step γ_base v_field
      (∀ t, ‖step_k t - γ_base t‖ ≤ η₀ / 4) ∧
      (∀ t, φ (step_k t) ≤ φ (γ_base t) + ε / 4) ∧
      (∀ t : Icc (0 : ℝ) 1, a₁ ≤ t.1 → t.1 ≤ b₁ → φ (step_k t) ≤ φ (γ_base t) - 10 * ε) := by
  obtain ⟨W, hW_le, _, hW_rank, hW_neg⟩ :=
    exists_finrank_two_isNegDefOn_of_two_le_approxConstrainedMorseIndex hcase2
  let γJ : C(Icc a₀ b₀, E) :=
    ⟨fun t ↦ γ_base ⟨t.1, ⟨ha0.le.trans t.2.1, t.2.2.trans hb0.le⟩⟩,
      γ_base.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
  let L_fn : C(Icc a₀ b₀, W →L[ℝ] ℝ) :=
    ⟨fun t ↦ (fderiv ℝ φ (γJ t)).comp ((obliqueProjCLM j μ (γJ t)).comp W.subtypeL), by
      have hf1 : Continuous (fun t ↦ fderiv ℝ φ (γJ t)) :=
        (hφ_c2.continuous_fderiv (by norm_num)).comp γJ.continuous
      have hf2 : Continuous (fun t ↦ (obliqueProjCLM j μ (γJ t)).comp W.subtypeL) :=
        ((ContinuousLinearMap.compL ℝ W E E |>.flip W.subtypeL).continuous).comp
          ((continuous_obliqueProjCLM j μ).comp γJ.continuous)
      exact hf1.clm_comp hf2⟩
  obtain ⟨w_k, hw_norm, hw_le⟩ :=
    exists_continuous_unit_field_twoDim hW_rank (ha.trans (ha1b1.trans_lt hb)) L_fn hε₁_pos
  let v_field : C(Icc a₀ b₀, E) := ⟨fun t ↦ (w_k t : E), continuous_subtype_val.comp w_k.continuous⟩
  refine ⟨s₂, v_field, hs₂_pos.le, ?_⟩
  let step_k := radialStep j μ hμ a₀ a₁ b₁ b₀ hab0 s₂ γ_base v_field
  have hstep_drop : ∀ t : Icc (0 : ℝ) 1, ∀ ht : t.1 ∈ Icc a₀ b₀, ∀ s ∈ Icc 0 s₂,
      let w := (w_k ⟨t.1, ht⟩ : E)
      let v' := obliqueProj j μ (γ_base t) w
      φ (radialCurve j μ (γ_base t) v' s) ≤ φ (γ_base t) + 2 * ε₁ * s - (ζ / 8) * s ^ 2 := by
    intro t ht s hs w v'
    have hw_mem := (w_k ⟨t.1, ht⟩).2
    have hw_n : ‖w‖ = 1 := hw_norm ⟨t.1, ht⟩
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_n
    obtain ⟨hv'_sub, hv'_bd⟩ := hproj_unif t ht w (hW_le hw_mem) hw_n
    have hx_sph := (mem_sphereMountainPassPaths_iff.mp hγ_base).1 t
    have hx_bd := hbase_norm t ht
    have hv'_tan : v' ∈ hilbertSphereTangent j (γ_base t) := by
      dsimp only [v']; rw [obliqueProj_def]
      exact sub_inner_div_smul_mem_hilbertSphereTangent hμ hx_sph w
    have hcsd := constrainedSecondDeriv_obliqueProj_sub_le hj hμ hα_pos hM_pos hL₀_pos hH₀_pos
      hη₀_pos hη₀_rpow hM hLH hC₃ hx_sph hu_sph (by linarith) (by linarith)
      (by linarith [hbase_near t ht]) hw_n hv'_sub hv'_bd
    have hc2_neg : constrainedSecondDeriv j φ u_k w w ≤ -ζ := by
      have hneg := hW_neg w hw_mem hw_ne
      rw [hw_n, one_pow, mul_one] at hneg; linarith
    have hcsd_neg : constrainedSecondDeriv j φ (γ_base t) v' v' ≤ -ζ / 2 := by
      linarith [(le_abs_self _).trans hcsd, hη₀_pow_C₃]
    obtain ⟨hder₁, hder₂, _, hg''0, hg''_diff⟩ :=
      hcurves (γ_base t) hx_sph hx_bd v' hv'_tan hv'_bd
    have hg''_le : ∀ τ ∈ Icc 0 s₂,
        fderiv ℝ (fderiv ℝ φ) (radialCurve j μ (γ_base t) v' τ)
          (radialCurve' j μ (γ_base t) v' τ) (radialCurve' j μ (γ_base t) v' τ) +
          fderiv ℝ φ (radialCurve j μ (γ_base t) v' τ)
            (radialCurve'' j μ (γ_base t) v' τ) ≤ -ζ / 4 := fun τ hτ ↦ by
      have h1 := hg''_diff τ ⟨hτ.1, hτ.2.trans hs₂_max⟩
      have hC := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.1 hτ.2 hα_pos.le) hC₂.le).trans
        hs₂_C₂
      linarith [(abs_le.mp h1).2, hg''0]
    have htay := quad_taylor_upper_of_second_deriv_le hs₂_pos.le hder₁ hder₂ hg''_le hs
    rw [radialCurve_zero, radialCurve'_zero] at htay
    have hg'0_le : fderiv ℝ φ (γ_base t) v' ≤ 2 * ε₁ := by
      have h := hw_le ⟨t.1, ht⟩
      change fderiv ℝ φ (γ_base t) (obliqueProjCLM j μ (γ_base t) w) ≤ 2 * ε₁ at h
      rwa [obliqueProjCLM_apply] at h
    linarith [mul_le_mul_of_nonneg_right hg'0_le hs.1]
  have hout : ∀ t : Icc (0 : ℝ) 1, t.1 ∉ Icc a₀ b₀ → step_k t = γ_base t := fun t ht ↦
    radialStep_eq_self j μ hμ ha hb hab0 s₂ γ_base v_field ht
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ht1 ht2 ↦ ?_⟩
  · by_cases htJ : t.1 ∈ Icc a₀ b₀
    · have hψ := plateauCutoff_bounds a₀ a₁ b₁ b₀ t.1
      have hs_mem : plateauCutoff a₀ a₁ b₁ b₀ t.1 * s₂ ∈ Icc 0 s_max :=
        ⟨mul_nonneg hψ.1 hs₂_pos.le, (mul_le_of_le_one_left hs₂_pos.le hψ.2).trans hs₂_max⟩
      have h1 := hball (γ_base t) (hbase_norm t htJ) _
        (hproj_unif t htJ (w_k ⟨t.1, htJ⟩).1 (hW_le (w_k ⟨t.1, htJ⟩).2)
          (hw_norm ⟨t.1, htJ⟩)).2 _ hs_mem
      have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs₂_pos.le hψ.2) hCR.le
      have hvf : v_field (projIcc a₀ b₀ hab0 t.1) = (w_k ⟨t.1, htJ⟩ : E) := by
        rw [projIcc_of_mem hab0 htJ]; rfl
      rw [show step_k t = _ from radialStep_apply j μ hμ a₀ a₁ b₁ b₀ hab0 s₂ γ_base v_field t, hvf]
      exact h1.trans (h2.trans hs₂_CR)
    · rw [hout t htJ, sub_self, norm_zero]; positivity
  · by_cases htJ : t.1 ∈ Icc a₀ b₀
    · have hψ := plateauCutoff_bounds a₀ a₁ b₁ b₀ t.1
      have hs_mem : plateauCutoff a₀ a₁ b₁ b₀ t.1 * s₂ ∈ Icc 0 s₂ :=
        ⟨mul_nonneg hψ.1 hs₂_pos.le, mul_le_of_le_one_left hs₂_pos.le hψ.2⟩
      have hdrop := hstep_drop t htJ _ hs_mem
      have hq := quad_max_bound (ε₁ := ε₁) (s := plateauCutoff a₀ a₁ b₁ b₀ t.1 * s₂) hζ_pos
      have hvf : v_field (projIcc a₀ b₀ hab0 t.1) = (w_k ⟨t.1, htJ⟩ : E) := by
        rw [projIcc_of_mem hab0 htJ]; rfl
      rw [show step_k t = _ from radialStep_apply j μ hμ a₀ a₁ b₁ b₀ hab0 s₂ γ_base v_field t, hvf]
      linarith
    · rw [hout t htJ]; linarith
  · have htJ : t.1 ∈ Icc a₀ b₀ := ⟨ha.le.trans ht1, ht2.trans hb.le⟩
    have hdrop := hstep_drop t htJ s₂ ⟨hs₂_pos.le, le_rfl⟩
    have hvf : v_field (projIcc a₀ b₀ hab0 t.1) = (w_k ⟨t.1, htJ⟩ : E) := by
      rw [projIcc_of_mem hab0 htJ]; rfl
    rw [show step_k t = _ from radialStep_apply j μ hμ a₀ a₁ b₁ b₀ hab0 s₂ γ_base v_field t,
      hvf, plateauCutoff_eq_one ha hb ht1 ht2, one_mul]
    linarith

private theorem deformParams_exists {α C_P C₁ C₃ C_R B₂ C₂ s_max gap : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hCP : 0 < C_P) (hC₁ : 0 < C₁) (hC₃ : 0 < C₃)
    (hCR : 0 < C_R) (hB₂ : 0 < B₂) (hC₂ : 0 < C₂) (hs_max : 0 < s_max) (hgap : 0 < gap) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      let δ := ε ^ (α / (2 * (α + 2)))
      let ζ := ε ^ (α / (2 * (α + 2)))
      ε ≤ gap / 3 ∧ 0 < δ ∧ 0 < ζ ∧
      ∃ η₀ s₁ s₂ ε₁ : ℝ,
        0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ C_P * η₀ ≤ 1 / 2 ∧ η₀ ≤ η₀ ^ α ∧
        C₁ * η₀ ^ α ≤ δ / 2 ∧ C₃ * η₀ ^ α ≤ ζ / 2 ∧
        0 < s₁ ∧ s₁ ≤ s_max ∧ C_R * s₁ ≤ η₀ / 4 ∧ (B₂ + C₂) * s₁ ≤ δ / 2 ∧
        0 < s₂ ∧ s₂ ≤ s_max ∧ C_R * s₂ ≤ η₀ / 4 ∧ C₂ * s₂ ^ α ≤ ζ / 4 ∧
        10 * ε ≤ (δ / 4) * s₁ ∧ 10 * ε ≤ (ζ / 16) * s₂ ^ 2 ∧
        0 < ε₁ ∧ 2 * ε₁ * s₂ ≤ (ζ / 16) * s₂ ^ 2 ∧ 8 * ε₁ ^ 2 / ζ ≤ ε / 4 := by
  let c_η : ℝ := min (1 / 2) (min (1 / (2 * C_P))
    (min ((1 / (2 * C₁)) ^ (1 / α)) ((1 / (2 * C₃)) ^ (1 / α))))
  let c_s1 : ℝ := min s_max (min (c_η / (4 * C_R)) (1 / (2 * (B₂ + C₂ + 1))))
  let c_s2 : ℝ := min s_max (min (c_η / (4 * C_R)) ((1 / (4 * C₂)) ^ (1 / α)))
  let c_drop : ℝ := min (c_s1 / 4) (c_s2 ^ 2 / 16)
  let ε₀ : ℝ := min 1 (min ((c_drop / 10) ^ 2) (gap / 3))
  have hc_η_pos : 0 < c_η := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)))
  have hc_s1_pos : 0 < c_s1 := lt_min hs_max (lt_min (by positivity) (by positivity))
  have hc_s2_pos : 0 < c_s2 :=
    lt_min hs_max (lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
  have hc_drop_pos : 0 < c_drop := lt_min (by positivity) (by positivity)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one
    (lt_min (sq_pos_of_pos (div_pos hc_drop_pos (by norm_num))) (by positivity))
  have hrpow_inv : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ y ^ (1 / α) → x ^ α ≤ y := by
    intro x y hx hy hle
    calc x ^ α ≤ (y ^ (1 / α)) ^ α := Real.rpow_le_rpow hx.le hle hα_pos.le
      _ = y ^ ((1 / α) * α) := (Real.rpow_mul hy.le _ _).symm
      _ = y := by rw [one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_le ↦ ?_⟩
  set δ : ℝ := ε ^ (α / (2 * (α + 2)))
  set ζ : ℝ := ε ^ (α / (2 * (α + 2)))
  have hε_le1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hε_gap : ε ≤ gap / 3 := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_drop : ε ≤ (c_drop / 10) ^ 2 :=
    hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  let p : ℝ := α / (2 * (α + 2)); let r : ℝ := 1 / (2 * (α + 2))
  have hp_pos : 0 < p := by positivity
  have hr_pos : 0 < r := by positivity
  have hp_le_r : p ≤ r := div_le_div_of_nonneg_right hα_le (by positivity)
  have hpr_lt : p + r ≤ 1 / 2 := by
    dsimp [p, r]; rw [← add_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hp2r_eq : p + 2 * r = 1 / 2 := by
    dsimp [p, r]
    rw [mul_one_div, ← add_div]
    exact (div_eq_iff (by positivity)).mpr (by ring)
  have hαr_eq : r * α = p := by
    dsimp [p, r]; ring
  let η₀ : ℝ := c_η * ε ^ r; let s₁ : ℝ := c_s1 * ε ^ r; let s₂ : ℝ := c_s2 * ε ^ r
  let ε₁ : ℝ := min ((ζ / 32) * s₂) (Real.sqrt (ε * ζ / 32))
  have hεr_le1 : ε ^ r ≤ 1 := Real.rpow_le_one hε_pos.le hε_le1 hr_pos.le
  have hεr_pos : 0 < ε ^ r := Real.rpow_pos_of_pos hε_pos r
  have hεp_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε_pos p
  have hδ_eq : δ = ε ^ p := rfl
  have hζ_eq : ζ = ε ^ p := rfl
  have hεr_le_εp : ε ^ r ≤ ε ^ p := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 hp_le_r
  have hη₀_pos : 0 < η₀ := mul_pos hc_η_pos hεr_pos
  have hη₀_half : η₀ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hεr_pos.le).trans
      (mul_le_of_le_one_right (by positivity) hεr_le1)
  have hη₀_CP : C_P * η₀ ≤ 1 / 2 := by
    have hc : c_η ≤ 1 / (2 * C_P) := (min_le_right _ _).trans (min_le_left _ _)
    calc C_P * η₀ ≤ C_P * ((1 / (2 * C_P)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc hεr_le1 hεr_pos.le (by positivity)) hCP.le
      _ = 1 / 2 := by field_simp [hCP.ne']
  have hη₀_rpow : η₀ ≤ η₀ ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hη₀_pos.le (hη₀_half.trans (by norm_num)) hα_pos.le hα_le
  have hη₀_pow_C₁ : C₁ * η₀ ^ α ≤ δ / 2 := by
    have hca := hrpow_inv hc_η_pos (by positivity)
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hpow : η₀ ^ α ≤ (1 / (2 * C₁)) * ε ^ p := by
      rw [show η₀ ^ α = c_η ^ α * (ε ^ r) ^ α from Real.mul_rpow hc_η_pos.le hεr_pos.le,
        ← Real.rpow_mul hε_pos.le, hαr_eq]
      exact mul_le_mul_of_nonneg_right hca hεp_pos.le
    calc C₁ * η₀ ^ α ≤ C₁ * ((1 / (2 * C₁)) * ε ^ p) := mul_le_mul_of_nonneg_left hpow hC₁.le
      _ = δ / 2 := by rw [hδ_eq]; field_simp [hC₁.ne']
  have hη₀_pow_C₃ : C₃ * η₀ ^ α ≤ ζ / 2 := by
    have hca := hrpow_inv hc_η_pos (by positivity)
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpow : η₀ ^ α ≤ (1 / (2 * C₃)) * ε ^ p := by
      rw [show η₀ ^ α = c_η ^ α * (ε ^ r) ^ α from Real.mul_rpow hc_η_pos.le hεr_pos.le,
        ← Real.rpow_mul hε_pos.le, hαr_eq]
      exact mul_le_mul_of_nonneg_right hca hεp_pos.le
    calc C₃ * η₀ ^ α ≤ C₃ * ((1 / (2 * C₃)) * ε ^ p) := mul_le_mul_of_nonneg_left hpow hC₃.le
      _ = ζ / 2 := by rw [hζ_eq]; field_simp [hC₃.ne']
  have hs₁_pos : 0 < s₁ := mul_pos hc_s1_pos hεr_pos
  have hs₁_max : s₁ ≤ s_max := (mul_le_of_le_one_right hc_s1_pos.le hεr_le1).trans (min_le_left _ _)
  have hs₁_CR : C_R * s₁ ≤ η₀ / 4 := by
    have hc : c_s1 ≤ c_η / (4 * C_R) := (min_le_right _ _).trans (min_le_left _ _)
    calc C_R * s₁ ≤ C_R * ((c_η / (4 * C_R)) * ε ^ r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hεr_pos.le) hCR.le
      _ = η₀ / 4 := by dsimp [η₀]; field_simp [hCR.ne']
  have hs₁_B₂C₂ : (B₂ + C₂) * s₁ ≤ δ / 2 := by
    have hc : c_s1 ≤ 1 / (2 * (B₂ + C₂ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hden : (B₂ + C₂ + 1) ≠ 0 := by positivity
    calc (B₂ + C₂) * s₁ ≤ (B₂ + C₂) * ((1 / (2 * (B₂ + C₂ + 1))) * ε ^ p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc hεr_le_εp hεr_pos.le (by positivity))
            (by positivity)
      _ ≤ (B₂ + C₂ + 1) * ((1 / (2 * (B₂ + C₂ + 1))) * ε ^ p) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ / 2 := by rw [hδ_eq]; field_simp [hden]
  have hs₂_pos : 0 < s₂ := mul_pos hc_s2_pos hεr_pos
  have hs₂_max : s₂ ≤ s_max := (mul_le_of_le_one_right hc_s2_pos.le hεr_le1).trans (min_le_left _ _)
  have hs₂_CR : C_R * s₂ ≤ η₀ / 4 := by
    have hc : c_s2 ≤ c_η / (4 * C_R) := (min_le_right _ _).trans (min_le_left _ _)
    calc C_R * s₂ ≤ C_R * ((c_η / (4 * C_R)) * ε ^ r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hεr_pos.le) hCR.le
      _ = η₀ / 4 := by dsimp [η₀]; field_simp [hCR.ne']
  have hs₂_C₂ : C₂ * s₂ ^ α ≤ ζ / 4 := by
    have hca := hrpow_inv hc_s2_pos (by positivity)
      ((min_le_right _ _).trans (min_le_right _ _))
    have hpow : s₂ ^ α ≤ (1 / (4 * C₂)) * ε ^ p := by
      rw [show s₂ ^ α = c_s2 ^ α * (ε ^ r) ^ α from Real.mul_rpow hc_s2_pos.le hεr_pos.le,
        ← Real.rpow_mul hε_pos.le, hαr_eq]
      exact mul_le_mul_of_nonneg_right hca hεp_pos.le
    calc C₂ * s₂ ^ α ≤ C₂ * ((1 / (4 * C₂)) * ε ^ p) := mul_le_mul_of_nonneg_left hpow hC₂.le
      _ = ζ / 4 := by rw [hζ_eq]; field_simp [hC₂.ne']
  have hε_sqrt : 10 * ε ≤ c_drop * ε ^ (1 / 2 : ℝ) := by
    have h1 : Real.sqrt ε ≤ c_drop / 10 := Real.sqrt_le_iff.mpr ⟨by positivity, hε_drop⟩
    rw [Real.sqrt_eq_rpow] at h1
    calc 10 * ε = 10 * (ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hε_pos]; norm_num
      _ ≤ 10 * ((c_drop / 10) * ε ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by norm_num)
      _ = c_drop * ε ^ (1 / 2 : ℝ) := by ring
  have h10ε_case1 : 10 * ε ≤ (δ / 4) * s₁ := by
    calc 10 * ε ≤ c_drop * ε ^ (1 / 2 : ℝ) := hε_sqrt
      _ ≤ (c_s1 / 4) * ε ^ (p + r) := mul_le_mul (min_le_left _ _)
          (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 hpr_lt) (by positivity) (by positivity)
      _ = (δ / 4) * s₁ := by rw [hδ_eq]; dsimp [s₁]; rw [Real.rpow_add hε_pos]; ring
  have h10ε_case2 : 10 * ε ≤ (ζ / 16) * s₂ ^ 2 := by
    calc 10 * ε ≤ c_drop * ε ^ (1 / 2 : ℝ) := hε_sqrt
      _ ≤ (c_s2 ^ 2 / 16) * ε ^ (p + 2 * r) := by
          rw [hp2r_eq]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (ζ / 16) * s₂ ^ 2 := by
          rw [hζ_eq]; dsimp [s₂]
          rw [mul_pow, ← Real.rpow_natCast (ε ^ r) 2, ← Real.rpow_mul hε_pos.le,
            show r * ((2 : ℕ) : ℝ) = 2 * r by push_cast; ring, Real.rpow_add hε_pos]
          ring
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hε₁_s₂ : 2 * ε₁ * s₂ ≤ (ζ / 16) * s₂ ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
      hs₂_pos.le).trans_eq (by ring)
  have hε₁_sq : 8 * ε₁ ^ 2 / ζ ≤ ε / 4 := by
    have hsq : ε₁ ^ 2 ≤ ε * ζ / 32 :=
      (pow_le_pow_left₀ hε₁_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
      hεp_pos.le).trans_eq (by rw [hζ_eq]; field_simp [hεp_pos.ne']; ring)
  exact ⟨hε_gap, hεp_pos, hεp_pos, η₀, s₁, s₂, ε₁, hη₀_pos, hη₀_half, hη₀_CP, hη₀_rpow,
    hη₀_pow_C₁, hη₀_pow_C₃, hs₁_pos, hs₁_max, hs₁_CR, hs₁_B₂C₂, hs₂_pos, hs₂_max, hs₂_CR, hs₂_C₂,
    h10ε_case1, h10ε_case2, hε₁_pos, hε₁_s₂, hε₁_sq⟩

private theorem partition_intervals_geom {N : ℕ} (hN_ge : 4 ≤ N) {r₀ δ_γ : ℝ}
    (h2N : 2 / (N : ℝ) < min r₀ δ_γ) {K₀ : Set (Icc (0 : ℝ) 1)}
    (hr₀ : ∀ t : Icc (0 : ℝ) 1, ((t : ℝ) < r₀ ∨ 1 - r₀ < (t : ℝ)) → t ∉ K₀) :
    let I_sub : ℕ → Set (Icc (0 : ℝ) 1) := fun k ↦ {t | (k : ℝ) / N ≤ t.1 ∧ t.1 ≤ (k + 1 : ℝ) / N}
    let a₀ : ℕ → ℝ := fun k ↦ (k : ℝ) / N - 1 / (4 * N)
    let a₁ : ℕ → ℝ := fun k ↦ (k : ℝ) / N
    let b₁ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) / N
    let b₀ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) / N + 1 / (4 * N)
    let J_sub : ℕ → Set (Icc (0 : ℝ) 1) := fun k ↦ {t | a₀ k ≤ t.1 ∧ t.1 ≤ b₀ k}
    (∀ k < N, (I_sub k ∩ K₀).Nonempty → 1 ≤ k ∧ k ≤ N - 2) ∧
    (∀ k, 1 ≤ k → k ≤ N - 2 →
      0 < a₀ k ∧ a₀ k < a₁ k ∧ a₁ k < b₁ k ∧ b₁ k < b₀ k ∧ b₀ k < 1) ∧
    (∀ k₁ k₂, k₁ < k₂ → k₁ % 2 = k₂ % 2 → Disjoint (J_sub k₁) (J_sub k₂)) ∧
    (∀ k, 1 ≤ k → k ≤ N - 2 → ∀ t_k ∈ I_sub k, ∀ t ∈ J_sub k, dist t t_k < δ_γ) ∧
    (∀ k k', k ≠ k' → k % 2 = k' % 2 → ∀ t ∈ I_sub k, t ∉ J_sub k') ∧
    (∀ t : Icc (0 : ℝ) 1, ∃ k < N, t ∈ I_sub k) := by
  intro I_sub a₀ a₁ b₁ b₀ J_sub
  have hN_pos : (0 : ℝ) < N := by positivity
  have h4N : (0 : ℝ) < 4 * N := by positivity
  have hact : ∀ k < N, (I_sub k ∩ K₀).Nonempty → 1 ≤ k ∧ k ≤ N - 2 := by
    intro k hkN ⟨t, htI, htK⟩
    refine ⟨?_, ?_⟩
    · by_contra! hk0
      have hk_zero : k = 0 := Nat.lt_one_iff.mp hk0; subst hk_zero
      have h12 : ((0 : ℕ) + 1 : ℝ) / N < 2 / N := div_lt_div_of_pos_right (by norm_num) hN_pos
      exact hr₀ t (Or.inl (lt_of_le_of_lt htI.2 (h12.trans (h2N.trans_le (min_le_left _ _))))) htK
    · by_contra! hk_hi
      have hkeq : k = N - 1 := by omega
      have hkm : (k : ℝ) / N = 1 - 1 / (N : ℝ) := by
        rw [hkeq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_div, div_self hN_pos.ne']
      have h12 : 1 - 2 / (N : ℝ) < 1 - 1 / (N : ℝ) := by
        have : 1 / (N : ℝ) < 2 / N := div_lt_div_of_pos_right one_lt_two hN_pos
        linarith
      have hr : 2 / (N : ℝ) < r₀ := h2N.trans_le (min_le_left _ _)
      exact hr₀ t (Or.inr (by linarith [htI.1])) htK
  have hunit : ∀ k, 1 ≤ k → k ≤ N - 2 →
      0 < a₀ k ∧ a₀ k < a₁ k ∧ a₁ k < b₁ k ∧ b₁ k < b₀ k ∧ b₀ k < 1 := by
    intro k hk1 hk2
    have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk_le : (k : ℝ) ≤ (N : ℝ) - 2 := by
      rw [← Nat.cast_two, ← Nat.cast_sub (by omega : 2 ≤ N)]; exact_mod_cast hk2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [a₀]; rw [sub_pos, div_lt_div_iff₀ h4N hN_pos]; nlinarith
    · dsimp [a₀, a₁]; linarith [show 0 < 1 / (4 * (N : ℝ)) by positivity]
    · dsimp [a₁, b₁]; exact div_lt_div_of_pos_right (by linarith) hN_pos
    · dsimp [b₁, b₀]; linarith [show 0 < 1 / (4 * (N : ℝ)) by positivity]
    · dsimp [b₀]
      have heq : ((k : ℝ) + 1) / N + 1 / (4 * N) = (4 * (k : ℝ) + 5) / (4 * N) := by
        field_simp [hN_pos.ne']; ring
      rw [heq, div_lt_one h4N]; linarith
  have hdisj : ∀ k₁ k₂, k₁ < k₂ → k₁ % 2 = k₂ % 2 → Disjoint (J_sub k₁) (J_sub k₂) := by
    intro k₁ k₂ hlt hpar
    rw [Set.disjoint_left]; intro t ht₁ ht₂
    have hk2 : (k₁ : ℝ) + 2 ≤ k₂ := by exact_mod_cast (by omega : k₁ + 2 ≤ k₂)
    have h1 : b₀ k₁ = (4 * (k₁ : ℝ) + 5) / (4 * N) := by
      dsimp [b₀]; rw [eq_div_iff h4N.ne']; field_simp [hN_pos.ne']; ring
    have h2 : a₀ k₂ = (4 * (k₂ : ℝ) - 1) / (4 * N) := by
      dsimp [a₀]; rw [eq_div_iff h4N.ne']; field_simp [hN_pos.ne']
    have hgap : b₀ k₁ < a₀ k₂ := by rw [h1, h2]; exact div_lt_div_of_pos_right (by linarith) h4N
    linarith [ht₁.2, ht₂.1]
  have hdist : ∀ k, 1 ≤ k → k ≤ N - 2 → ∀ t_k ∈ I_sub k, ∀ t ∈ J_sub k, dist t t_k < δ_γ := by
    intro k _ _ t_k htk t ht
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hb_eq : b₀ k - a₁ k = 5 / (4 * N) := by
      dsimp [b₀, a₁]; rw [eq_div_iff h4N.ne']; field_simp [hN_pos.ne']; ring
    have ha_eq : a₀ k - b₁ k = -(5 / (4 * N)) := by
      dsimp [a₀, b₁]; rw [← neg_div, eq_div_iff h4N.ne']; field_simp [hN_pos.ne']; ring
    have h54 : 5 / (4 * (N : ℝ)) < 2 / N := by rw [div_lt_div_iff₀ h4N hN_pos]; linarith
    have hlt := h54.trans (h2N.trans_le (min_le_right _ _))
    exact ⟨by linarith only [ht.1, htk.2, ha_eq, hlt],
      by linarith only [ht.2, htk.1, hb_eq, hlt]⟩
  have hsep : ∀ k k', k ≠ k' → k % 2 = k' % 2 → ∀ t ∈ I_sub k, t ∉ J_sub k' := by
    intro k k' hne hpar t htI htJ'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk2 : (k : ℝ) + 2 ≤ k' := by exact_mod_cast (by omega : k + 2 ≤ k')
      have h1 : b₁ k = (4 * (k : ℝ) + 4) / (4 * N) := by
        dsimp [b₁]; rw [div_eq_div_iff hN_pos.ne' h4N.ne']; ring
      have h2 : a₀ k' = (4 * (k' : ℝ) - 1) / (4 * N) := by
        dsimp [a₀]; rw [eq_div_iff h4N.ne']; field_simp [hN_pos.ne']
      have hgap : b₁ k < a₀ k' := by rw [h1, h2]; exact div_lt_div_of_pos_right (by linarith) h4N
      linarith [htI.2, htJ'.1]
    · have hk2 : (k' : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : k' + 2 ≤ k)
      have h1 : b₀ k' = (4 * (k' : ℝ) + 5) / (4 * N) := by
        dsimp [b₀]; rw [eq_div_iff h4N.ne']; field_simp [hN_pos.ne']; ring
      have h2 : a₁ k = (4 * (k : ℝ)) / (4 * N) := by
        dsimp [a₁]; rw [div_eq_div_iff hN_pos.ne' h4N.ne']; ring
      have hgap : b₀ k' < a₁ k := by rw [h1, h2]; exact div_lt_div_of_pos_right (by linarith) h4N
      linarith [htI.1, htJ'.2]
  have hcov : ∀ t : Icc (0 : ℝ) 1, ∃ k < N, t ∈ I_sub k := fun t ↦ by
    let k : ℕ := min (N - 1) (Nat.floor (t.1 * N))
    refine ⟨k, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) zero_lt_one), ?_⟩
    by_cases ht1 : t.1 = 1
    · have hfl : Nat.floor (t.1 * N) = N := by rw [ht1, one_mul]; exact Nat.floor_natCast N
      have hkeq : k = N - 1 := by dsimp [k]; rw [hfl]; exact min_eq_left (Nat.sub_le N 1)
      rw [hkeq]
      exact ⟨by
          rw [ht1, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, div_le_one hN_pos]; linarith,
        by rw [ht1, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_add_cancel,
          div_self hN_pos.ne']⟩
    · have ht_lt : t.1 < 1 := lt_of_le_of_ne t.2.2 ht1
      have hfl_lt : Nat.floor (t.1 * N) < N :=
        (Nat.floor_lt (mul_nonneg t.2.1 hN_pos.le)).mpr
          (by linarith [mul_lt_mul_of_pos_right ht_lt hN_pos])
      have hkeq : k = Nat.floor (t.1 * N) := min_eq_right (Nat.le_sub_one_of_lt hfl_lt)
      rw [hkeq]
      exact ⟨(div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg t.2.1 hN_pos.le)),
        (le_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (t.1 * N)).le⟩
  exact ⟨hact, hunit, hdisj, hdist, hsep, hcov⟩

/-- **Two-Pass Quantitative Deformation Lemma on the Hilbert Sphere.**
If every point of a path `γ ∈ sphereMountainPassPaths j μ w₁ w₂` in the strip
`c - ε ≤ φ(γ t) ≤ c + ε` (where `‖γ t‖ ≤ K`) fails the approximate Palais--Smale-Morse condition
(`constrainedDerivNorm j (γ t) (fderiv ℝ φ (γ t)) ≤ δ` and
`approxConstrainedMorseIndex j φ (γ t) ζ ≤ 1`, with `δ = ζ = ε^(α/(2(α+2)))`), then a two-pass
even/odd radial deformation lowers the path supremum strictly below `c - ε/2`, contradicting the
minimax lower bound. -/
theorem exists_ps_morse_point_along_path
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {j : E →L[ℝ] H} (hj : ‖j‖ ≤ 1) {μ : ℝ} (hμ : 0 < μ)
    {φ : E → ℝ} {α : ℝ} (hφ : IsLocallyHolderDeriv φ α)
    {w₁ w₂ : E} {c : ℝ} (hmp : max (φ w₁) (φ w₂) < c) {K : ℝ} (hK : 0 ≤ K) :
    ∃ ε₀ > 0, ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      let δ : ℝ := ε ^ (α / (2 * (α + 2)))
      let ζ : ℝ := ε ^ (α / (2 * (α + 2)))
      ∀ (γ : C(Icc (0 : ℝ) 1, E)),
        γ ∈ sphereMountainPassPaths j μ w₁ w₂ →
        (∀ t : Icc (0 : ℝ) 1, φ (γ t) ≤ c + ε) →
        (∀ t : Icc (0 : ℝ) 1, c - ε ≤ φ (γ t) → ‖γ t‖ ≤ K) →
        (∀ γ' ∈ sphereMountainPassPaths j μ w₁ w₂,
          c ≤ sSup (Set.range (φ ∘ γ'))) →
        ∃ t : Icc (0 : ℝ) 1,
          c - ε ≤ φ (γ t) ∧
          constrainedDerivNorm j (γ t) (fderiv ℝ φ (γ t)) ≤ δ ∧
          approxConstrainedMorseIndex j φ (γ t) ζ ≤ 1 := by
  have hα_pos := hφ.1; have hα_le := hφ.2.1; have hφ_c2 := hφ.2.2.1
  obtain ⟨M, L₀, H₀, hM_pos, hL₀_pos, hH₀_pos, hM, hLH⟩ :=
    isLocallyHolderDeriv_ball_bounds hφ (by linarith : 0 < K + 1)
  obtain ⟨C_R, C₂, B₂, s_max, hCR, hC₂, hB₂, hs_max, hs_max_le, hball_sym, hcurves_sym⟩ :=
    radialCurve_comp_taylor_bounds j hμ hφ (R_x := K + 1 / 2) (R_x' := K + 1) (R_v := 2)
      (by linarith) (by linarith) (by norm_num)
  have hball : ∀ x : E, ‖x‖ ≤ K + 1 / 2 → ∀ v : E, ‖v‖ ≤ 2 → ∀ s ∈ Icc 0 s_max,
      ‖radialCurve j μ x v s - x‖ ≤ C_R * s ∧ ‖radialCurve j μ x v s‖ ≤ K + 1 := by
    intro x hx v hv s hs
    simpa only [abs_of_nonneg hs.1] using
      hball_sym x hx v hv s (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  have hcurves : ∀ x ∈ hilbertSphere j μ, ‖x‖ ≤ K + 1 / 2 →
      ∀ v ∈ hilbertSphereTangent j x, ‖v‖ ≤ 2 →
      let g : ℝ → ℝ := fun s ↦ φ (radialCurve j μ x v s)
      let g' : ℝ → ℝ := fun s ↦ fderiv ℝ φ (radialCurve j μ x v s) (radialCurve' j μ x v s)
      let g'' : ℝ → ℝ := fun s ↦
        fderiv ℝ (fderiv ℝ φ) (radialCurve j μ x v s)
          (radialCurve' j μ x v s) (radialCurve' j μ x v s) +
          fderiv ℝ φ (radialCurve j μ x v s) (radialCurve'' j μ x v s)
      (∀ s, HasDerivAt g (g' s) s) ∧ (∀ s, HasDerivAt g' (g'' s) s) ∧
      g' 0 = fderiv ℝ φ x v ∧ g'' 0 = constrainedSecondDeriv j φ x v v ∧
      |g'' 0| ≤ B₂ ∧ ∀ s ∈ Icc 0 s_max, |g'' s - g'' 0| ≤ C₂ * s ^ α := by
    intro x hxs hx v hvt hv
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcurves_sym x hxs hx v hvt hv
    exact ⟨h1, h2, h3, h4, h5, fun s hs ↦ by
      simpa only [abs_of_nonneg hs.1] using
        h6 s (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)⟩
  let C_P : ℝ := (K + 1) / μ + 1
  let C₁ : ℝ := 2 * M + L₀ * C_P + 1
  let C₃ : ℝ := 4 * M + 3 * H₀ * C_P + 4 * (M * (K + 1) + L₀) / μ +
    3 * L₀ * (K + 1) * C_P / μ + 1
  obtain ⟨ε₀, hε₀_pos, hparams⟩ := deformParams_exists hα_pos hα_le (C_P := C_P) (C₁ := C₁)
    (C₃ := C₃) (by positivity) (by positivity) (by positivity) hCR hB₂ hC₂ hs_max
    (sub_pos.mpr hmp)
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_le γ hγ_mem hγ_up hγ_K hγ_lb ↦ ?_⟩
  obtain ⟨hε_gap, hδ_pos, hζ_pos, η₀, s₁, s₂, ε₁, hη₀_pos, hη₀_half, hη₀_CP, hη₀_rpow,
    hη₀_pow_C₁, hη₀_pow_C₃, hs₁_pos, hs₁_max, hs₁_CR, hs₁_B₂C₂, hs₂_pos, hs₂_max, hs₂_CR, hs₂_C₂,
    h10ε_case1, h10ε_case2, hε₁_pos, hε₁_s₂, hε₁_sq⟩ := hparams ε hε_pos hε_le
  set δ : ℝ := ε ^ (α / (2 * (α + 2)))
  set ζ : ℝ := ε ^ (α / (2 * (α + 2)))
  by_contra! hno
  let K₀ : Set (Icc (0 : ℝ) 1) := {t | c - ε ≤ φ (γ t)}
  have hφ_cont := hφ_c2.continuous
  have h0_lt : φ (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) < c - ε := by
    rw [(mem_sphereMountainPassPaths_iff.mp hγ_mem).2.1]; linarith [le_max_left (φ w₁) (φ w₂)]
  have h1_lt : φ (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) < c - ε := by
    rw [(mem_sphereMountainPassPaths_iff.mp hγ_mem).2.2]; linarith [le_max_right (φ w₁) (φ w₂)]
  obtain ⟨r₀, hr₀_pos, hr₀⟩ : ∃ r₀ > 0, ∀ t : Icc (0 : ℝ) 1,
      ((t : ℝ) < r₀ ∨ 1 - r₀ < (t : ℝ)) → t ∉ K₀ := by
    have hcont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ φ (γ t)) := hφ_cont.comp γ.continuous
    let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let t₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
    obtain ⟨d₀, hd₀, hball0⟩ := Metric.mem_nhds_iff.mp
      ((hcont.continuousAt (x := t₀)).tendsto.eventually (gt_mem_nhds h0_lt))
    obtain ⟨d₁, hd₁, hball1⟩ := Metric.mem_nhds_iff.mp
      ((hcont.continuousAt (x := t₁)).tendsto.eventually (gt_mem_nhds h1_lt))
    refine ⟨min d₀ d₁, lt_min hd₀ hd₁, fun t ht htK ↦ ?_⟩
    rcases ht with htl | htr
    · have hd : dist t t₀ < d₀ := by
        rw [Subtype.dist_eq, Real.dist_eq, show (t₀ : ℝ) = 0 from rfl, sub_zero,
          abs_of_nonneg t.2.1]
        exact htl.trans_le (min_le_left _ _)
      exact absurd htK (not_le.mpr (hball0 hd))
    · have hd : dist t t₁ < d₁ := by
        rw [Subtype.dist_eq, Real.dist_eq, show (t₁ : ℝ) = 1 from rfl, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr t.2.2)]
        linarith [min_le_right d₀ d₁]
      exact absurd htK (not_le.mpr (hball1 hd))
  obtain ⟨δ_γ, hδγ_pos, hδγ⟩ := Metric.uniformContinuous_iff.mp
    ((isCompact_iff_compactSpace.mp isCompact_Icc).uniformContinuous_of_continuous γ.continuous)
    (η₀ / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (lt_min (div_pos hr₀_pos zero_lt_two)
    (div_pos hδγ_pos zero_lt_two))
  let N : ℕ := max 4 (N₀ + 1)
  have h2N_lt : 2 / (N : ℝ) < min r₀ δ_γ := by
    have h1 : 1 / (N : ℝ) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_right 4 (N₀ + 1))
    have h2 := (mul_lt_mul_of_pos_left (h1.trans_lt hN₀) zero_lt_two).trans_eq
      (by rw [mul_min_of_nonneg _ _ zero_le_two, mul_div_cancel₀ _ two_ne_zero,
        mul_div_cancel₀ _ two_ne_zero])
    simpa [div_eq_mul_inv, mul_comm] using h2
  let I_sub : ℕ → Set (Icc (0 : ℝ) 1) := fun k ↦ {t | (k : ℝ) / N ≤ t.1 ∧ t.1 ≤ (k + 1 : ℝ) / N}
  let a₀ : ℕ → ℝ := fun k ↦ (k : ℝ) / N - 1 / (4 * N)
  let a₁ : ℕ → ℝ := fun k ↦ (k : ℝ) / N
  let b₁ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) / N
  let b₀ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) / N + 1 / (4 * N)
  let J_sub : ℕ → Set (Icc (0 : ℝ) 1) := fun k ↦ {t | a₀ k ≤ t.1 ∧ t.1 ≤ b₀ k}
  obtain ⟨h_active_bounds, hJ_in_unit, hJ_disj, hJ_dist0, hJ_sep, hI_cov⟩ :=
    partition_intervals_geom (le_max_left 4 (N₀ + 1)) h2N_lt hr₀
  have hJ_dist : ∀ k, 1 ≤ k → k ≤ N - 2 → ∀ t_k ∈ I_sub k, ∀ t ∈ J_sub k,
      ‖γ t - γ t_k‖ < η₀ / 4 := fun k hk1 hk2 t_k htk t ht ↦
    dist_eq_norm (γ t) (γ t_k) ▸ hδγ (hJ_dist0 k hk1 hk2 t_k htk t ht)
  have hpass : ∀ (parity : ℕ) (γ_base : C(Icc (0 : ℝ) 1, E)),
      γ_base ∈ sphereMountainPassPaths j μ w₁ w₂ →
      (∀ t : Icc (0 : ℝ) 1, ‖γ_base t - γ t‖ ≤ η₀ / 4) →
      ∃ γ_next ∈ sphereMountainPassPaths j μ w₁ w₂,
        (∀ t : Icc (0 : ℝ) 1, ‖γ_next t - γ_base t‖ ≤ η₀ / 4) ∧
        (∀ t : Icc (0 : ℝ) 1, φ (γ_next t) ≤ φ (γ_base t) + ε / 4) ∧
        (∀ k < N, k % 2 = parity → (I_sub k ∩ K₀).Nonempty →
          ∀ t ∈ I_sub k, φ (γ_next t) ≤ φ (γ_base t) - 10 * ε) ∧
        (∀ k < N, k % 2 = parity → ¬ (I_sub k ∩ K₀).Nonempty →
          ∀ t ∈ I_sub k, γ_next t = γ_base t) := by
    intro parity γ_base hγ_base hγ_close
    classical
    let active : ℕ → Prop := fun k ↦ k < N ∧ k % 2 = parity ∧ (I_sub k ∩ K₀).Nonempty
    let l : List ℕ := (List.range N).filter (fun k ↦ decide (active k))
    have hstep_ex : ∀ k : ℕ, (hk : active k) → ∃ (s_step : ℝ) (v_field : C(Icc (a₀ k) (b₀ k), E)),
        0 ≤ s_step ∧
        let hJ := hJ_in_unit k (h_active_bounds k hk.1 hk.2.2).1 (h_active_bounds k hk.1 hk.2.2).2
        let step_k := radialStep j μ hμ (a₀ k) (a₁ k) (b₁ k) (b₀ k)
          (hJ.2.1.le.trans (hJ.2.2.1.le.trans hJ.2.2.2.1.le)) s_step γ_base v_field
        (∀ t, ‖step_k t - γ_base t‖ ≤ η₀ / 4) ∧
        (∀ t, φ (step_k t) ≤ φ (γ_base t) + ε / 4) ∧
        (∀ t ∈ I_sub k, φ (step_k t) ≤ φ (γ_base t) - 10 * ε) := by
      intro k ⟨hkN, _, hk_ne⟩
      obtain ⟨hk1, hk2⟩ := h_active_bounds k hkN hk_ne
      obtain ⟨ha0_pos, ha0_lt, ha1_lt, hb1_lt, hb0_lt⟩ := hJ_in_unit k hk1 hk2
      obtain ⟨t_k, htk_I, htk_K⟩ := hk_ne
      let u_k := γ t_k
      have hu_sph : u_k ∈ hilbertSphere j μ := (mem_sphereMountainPassPaths_iff.mp hγ_mem).1 t_k
      have hu_norm : ‖u_k‖ ≤ K := hγ_K t_k htk_K
      have hbase_near : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc (a₀ k) (b₀ k) → ‖γ_base t - u_k‖ ≤ η₀ / 2 :=
        fun t ht ↦ by
          have h1 := norm_sub_le_norm_sub_add_norm_sub (γ_base t) (γ t) u_k
          linarith [(hJ_dist k hk1 hk2 t_k htk_I t ht).le, hγ_close t]
      have hbase_norm : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc (a₀ k) (b₀ k) → ‖γ_base t‖ ≤ K + 1 / 2 :=
        fun t ht ↦ by
          have h1 := norm_sub_le_norm_sub_add_norm_sub (γ_base t) u_k 0
          simp only [sub_zero] at h1; linarith [hbase_near t ht]
      have hproj_unif : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Icc (a₀ k) (b₀ k) →
          ∀ w ∈ hilbertSphereTangent j u_k, ‖w‖ = 1 →
            ‖obliqueProj j μ (γ_base t) w - w‖ ≤ C_P * η₀ ∧
            ‖obliqueProj j μ (γ_base t) w‖ ≤ 2 := fun t ht w hw hw_n ↦ by
        have h1 := obliqueProj_sub_norm_le hj hμ hw hw_n (x := γ_base t)
        have hdiv : ‖γ_base t‖ / μ ≤ C_P := by
          dsimp [C_P]
          linarith [div_le_div_of_nonneg_right (by linarith [hbase_norm t ht] : ‖γ_base t‖ ≤ K + 1)
            hμ.le]
        have hsub : ‖obliqueProj j μ (γ_base t) w - w‖ ≤ C_P * η₀ :=
          h1.trans (mul_le_mul hdiv ((hbase_near t ht).trans (by linarith)) (norm_nonneg _)
            (by positivity))
        have hnw : ‖obliqueProj j μ (γ_base t) w‖ ≤ ‖w‖ + C_P * η₀ := by
          have := norm_sub_norm_le (obliqueProj j μ (γ_base t) w) w; linarith
        exact ⟨hsub, by linarith [hw_n]⟩
      by_cases hcase1 : δ < constrainedDerivNorm j u_k (fderiv ℝ φ u_k)
      · obtain ⟨s_step, v_field, hs_nn, h1, h2, h3⟩ := case1_interval_step hμ hα_pos hM_pos
          hL₀_pos hCR hC₂ hs₁_pos hs₁_max hs_max_le hs₁_CR hs₁_B₂C₂ hη₀_pos hη₀_rpow hη₀_pow_C₁
          h10ε_case1 hδ_pos hε_pos (fun u₁ u₂ h1 h2 ↦ (hM u₁ u₂ h1 h2).1)
          (fun u h1 ↦ (hLH u h1).1) (fun x hx v hv s hs ↦ (hball x hx v hv s hs).1)
          (fun x hxs hx v hvt hv ↦
            ⟨(hcurves x hxs hx v hvt hv).1, (hcurves x hxs hx v hvt hv).2.1,
              (hcurves x hxs hx v hvt hv).2.2.1, (hcurves x hxs hx v hvt hv).2.2.2.2.1,
              (hcurves x hxs hx v hvt hv).2.2.2.2.2⟩)
          (by dsimp [C₁]; linarith) ha0_lt hb1_lt _ hγ_base hu_norm hbase_near
          hbase_norm hproj_unif hcase1
        exact ⟨s_step, v_field, hs_nn, h1, h2, fun t ht ↦ h3 t ht.1 ht.2⟩
      · have hcase2 : 1 < approxConstrainedMorseIndex j φ u_k ζ :=
          hno t_k htk_K (not_lt.mp hcase1)
        obtain ⟨s_step, v_field, hs_nn, h1, h2, h3⟩ := case2_interval_step hj hμ hα_pos hφ_c2
          hM_pos hL₀_pos hH₀_pos hCR hC₂ hs₂_pos hs₂_max hs₂_CR hs₂_C₂ hη₀_pos hη₀_rpow
          hη₀_pow_C₃ h10ε_case2 hζ_pos hε₁_pos hε₁_s₂ hε₁_sq hε_pos hM hLH
          (fun x hx v hv s hs ↦ (hball x hx v hv s hs).1)
          (fun x hxs hx v hvt hv ↦
            ⟨(hcurves x hxs hx v hvt hv).1, (hcurves x hxs hx v hvt hv).2.1,
              (hcurves x hxs hx v hvt hv).2.2.1, (hcurves x hxs hx v hvt hv).2.2.2.1,
              (hcurves x hxs hx v hvt hv).2.2.2.2.2⟩)
          (by dsimp [C₃]; linarith) ha0_pos ha0_lt ha1_lt.le hb1_lt hb0_lt _ hγ_base hu_sph
          hu_norm hbase_near hbase_norm hproj_unif (Order.add_one_le_of_lt hcase2)
        exact ⟨s_step, v_field, hs_nn, h1, h2, fun t ht ↦ h3 t ht.1 ht.2⟩
    choose s_step v_field _ hst_close hst_up hst_drop using hstep_ex
    let step : ℕ → C(Icc (0 : ℝ) 1, E) → C(Icc (0 : ℝ) 1, E) := fun k γ_c ↦
      if h : active k then
        let hJ := hJ_in_unit k (h_active_bounds k h.1 h.2.2).1 (h_active_bounds k h.1 h.2.2).2
        radialStep j μ hμ (a₀ k) (a₁ k) (b₁ k) (b₀ k)
          (hJ.2.1.le.trans (hJ.2.2.1.le.trans hJ.2.2.2.1.le)) (s_step k h) γ_c (v_field k h)
      else γ_c
    have hstep_pos : ∀ k (ha : active k) γ_c, step k γ_c =
        radialStep j μ hμ (a₀ k) (a₁ k) (b₁ k) (b₀ k)
          ((hJ_in_unit k (h_active_bounds k ha.1 ha.2.2).1
            (h_active_bounds k ha.1 ha.2.2).2).2.1.le.trans
            (((hJ_in_unit k (h_active_bounds k ha.1 ha.2.2).1
              (h_active_bounds k ha.1 ha.2.2).2).2.2.1.le).trans
              (hJ_in_unit k (h_active_bounds k ha.1 ha.2.2).1
                (h_active_bounds k ha.1 ha.2.2).2).2.2.2.1.le))
          (s_step k ha) γ_c (v_field k ha) := fun k ha γ_c ↦ by
      dsimp only [step]; split_ifs; rfl
    have hsupp : ∀ k γ_c t, t ∉ J_sub k → step k γ_c t = γ_c t := fun k γ_c t ht ↦ by
      dsimp only [step]; split_ifs with h
      · have hJ := hJ_in_unit k (h_active_bounds k h.1 h.2.2).1 (h_active_bounds k h.1 h.2.2).2
        exact radialStep_eq_self j μ hμ hJ.2.1 hJ.2.2.2.1
          (hJ.2.1.le.trans (hJ.2.2.1.le.trans hJ.2.2.2.1.le)) (s_step k h) γ_c (v_field k h) ht
      · rfl
    have hsame : ∀ k γ₁ γ₂, (∀ t ∈ J_sub k, γ₁ t = γ₂ t) →
        ∀ t ∈ J_sub k, step k γ₁ t = step k γ₂ t := fun k γ₁ γ₂ heq t ht ↦ by
      dsimp only [step]; split_ifs with h
      · have hJ := hJ_in_unit k (h_active_bounds k h.1 h.2.2).1 (h_active_bounds k h.1 h.2.2).2
        exact radialStep_eq_of_eq_on j μ hμ (a₀ k) (a₁ k) (b₁ k) (b₀ k) (s_step k h)
          (hJ.2.1.le.trans (hJ.2.2.1.le.trans hJ.2.2.2.1.le)) (v_field k h) heq t ht
      · exact heq t ht
    have hmem_l : ∀ {k}, k ∈ l ↔ active k := fun {k} ↦ by
      simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
    have hdisj : ∀ k₁ ∈ l, ∀ k₂ ∈ l, k₁ ≠ k₂ → Disjoint (J_sub k₁) (J_sub k₂) := by
      intro k₁ hk₁ k₂ hk₂ hne
      have ha₁ := hmem_l.mp hk₁; have ha₂ := hmem_l.mp hk₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hJ_disj k₁ k₂ hlt (ha₁.2.1.trans ha₂.2.1.symm)
      · exact (hJ_disj k₂ k₁ hgt (ha₂.2.1.trans ha₁.2.1.symm)).symm
    obtain ⟨hfold_out, hfold_in⟩ := foldl_disjoint_support hsupp hsame ((List.nodup_range).filter _)
      hdisj γ_base
    let γ_next : C(Icc (0 : ℝ) 1, E) := l.foldl (fun γ_c k ↦ step k γ_c) γ_base
    have hγ_next_mem : γ_next ∈ sphereMountainPassPaths j μ w₁ w₂ := by
      have hmem_fold : ∀ (ls : List ℕ) (γ₀ : C(Icc (0 : ℝ) 1, E)),
          γ₀ ∈ sphereMountainPassPaths j μ w₁ w₂ →
          ls.foldl (fun γ_c k ↦ step k γ_c) γ₀ ∈ sphereMountainPassPaths j μ w₁ w₂ := by
        intro ls; induction ls with
        | nil => exact fun _ hγ₀ ↦ hγ₀
        | cons a as ih =>
          intro γ₀ hγ₀; rw [List.foldl_cons]; refine ih _ ?_
          dsimp only [step]; split_ifs with h
          · have hJ := hJ_in_unit a (h_active_bounds a h.1 h.2.2).1 (h_active_bounds a h.1 h.2.2).2
            exact radialStep_mem_paths hμ hJ.1 hJ.2.1 hJ.2.2.2.1 hJ.2.2.2.2
              (hJ.2.1.le.trans (hJ.2.2.1.le.trans hJ.2.2.2.1.le)) hγ₀ (v_field a h)
          · exact hγ₀
      exact hmem_fold l γ_base hγ_base
    refine ⟨γ_next, hγ_next_mem, fun t ↦ ?_, fun t ↦ ?_, fun k hkN hkpar hk_ne t htI ↦ ?_,
      fun k _ hkpar hk_empty t htI ↦ ?_⟩
    · by_cases hex : ∃ k ∈ l, t ∈ J_sub k
      · obtain ⟨k, hkl, htk⟩ := hex
        have ha := hmem_l.mp hkl
        rw [show γ_next t = step k γ_base t from hfold_in k hkl t htk, hstep_pos k ha γ_base]
        exact hst_close k ha t
      · push Not at hex
        rw [show γ_next t = γ_base t from hfold_out t hex, sub_self, norm_zero]; positivity
    · by_cases hex : ∃ k ∈ l, t ∈ J_sub k
      · obtain ⟨k, hkl, htk⟩ := hex
        have ha := hmem_l.mp hkl
        rw [show γ_next t = step k γ_base t from hfold_in k hkl t htk, hstep_pos k ha γ_base]
        exact hst_up k ha t
      · push Not at hex
        rw [show γ_next t = γ_base t from hfold_out t hex]; linarith
    · have ha : active k := ⟨hkN, hkpar, hk_ne⟩
      have hkl := hmem_l.mpr ha
      have hJ := hJ_in_unit k (h_active_bounds k hkN hk_ne).1 (h_active_bounds k hkN hk_ne).2
      have htJ : t ∈ J_sub k := ⟨hJ.2.1.le.trans htI.1, htI.2.trans hJ.2.2.2.1.le⟩
      rw [show γ_next t = step k γ_base t from hfold_in k hkl t htJ, hstep_pos k ha γ_base]
      exact hst_drop k ha t htI
    · refine hfold_out t fun k' hk' htJ' ↦ ?_
      have ha' := hmem_l.mp hk'
      exact hJ_sep k k' (fun h ↦ hk_empty (h ▸ ha'.2.2)) (hkpar.trans ha'.2.1.symm) t htI htJ'
  obtain ⟨γ₁, hγ₁_mem, hγ₁_close, hγ₁_up, hγ₁_drop, hγ₁_keep⟩ :=
    hpass 0 γ hγ_mem (fun t ↦ by simp only [sub_self, norm_zero]; positivity)
  obtain ⟨γ₂, hγ₂_mem, _, hγ₂_up, hγ₂_drop, hγ₂_keep⟩ := hpass 1 γ₁ hγ₁_mem hγ₁_close
  have hγ₁_even : ∀ k < N, k % 2 = 0 → ∀ t ∈ I_sub k, φ (γ₁ t) ≤ c - ε := by
    intro k hkN hkpar t htI
    by_cases hne : (I_sub k ∩ K₀).Nonempty
    · linarith [hγ₁_drop k hkN hkpar hne t htI, hγ_up t]
    · rw [hγ₁_keep k hkN hkpar hne t htI]
      have ht_not : ¬ (c - ε ≤ φ (γ t)) := fun htK ↦ hne ⟨t, htI, htK⟩
      linarith
  have hγ₂_le : ∀ t : Icc (0 : ℝ) 1, φ (γ₂ t) ≤ c - ε / 2 := fun t ↦ by
    obtain ⟨k, hkN, htI⟩ := hI_cov t
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · linarith [hγ₂_up t, hγ₁_even k hkN hk0 t htI]
    · by_cases hne : (I_sub k ∩ K₀).Nonempty
      · linarith [hγ₂_drop k hkN hk1 hne t htI, hγ₁_up t, hγ_up t]
      · rw [hγ₂_keep k hkN hk1 hne t htI]
        have ht_not : ¬ (c - ε ≤ φ (γ t)) := fun htK ↦ hne ⟨t, htI, htK⟩
        linarith [hγ₁_up t]
  have hsup_le : sSup (Set.range (φ ∘ γ₂)) ≤ c - ε / 2 :=
    (sSup_range_comp_le_iff hφ_cont).mpr hγ₂_le
  linarith [hγ_lb γ₂ hγ₂_mem]

end DeformationLemma

end PaperLib.CalculusOfVariations
