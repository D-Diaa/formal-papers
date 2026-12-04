/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Wave.SemilinearCauchy

import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Observation-Cylinder Wave Geometry, Active-Source Inclusions, and Duhamel–Born Response

Building on the canonical wave Cauchy layer `PaperLib.Analysis.PDE.Wave.SemilinearCauchy`, this
module establishes under standard Lean axioms the observation-cylinder and causal-diamond geometry
on `TauCeti.Spacetime3`, isometric active-source submodule inclusions, bounded observation-cylinder
linear and symmetric trilinear wave response operators, small-ball cubic local well-posedness for
smooth and admissible coefficient pairs, the uniform `O(‖f‖⁵)` Duhamel–Born cubic expansion on
`sourceBall ρ s T ϱ`, and the free-wave `L²` energy estimate on inner observation cylinders.

## Main declarations

* `PaperLib.isCompact_closure_innerObsCylinder`, `PaperLib.closure_innerObsCylinder_eq`,
  `PaperLib.backwardCausalConeSlab_closure_innerObsCylinder_eq`,
  `PaperLib.mem_closure_innerCausalDiamond_of_mem_backwardCausalConeSlab`,
  `PaperLib.zero_mem_backwardCausalConeSlab_notMem_closure_innerCausalDiamond`
* `PaperLib.obsSourceSubmodule_mono`, `PaperLib.obsSourceSubmoduleInclusion`,
  `PaperLib.obsSourceSubmoduleInclusion_def`, `PaperLib.coe_obsSourceSubmoduleInclusion`,
  `PaperLib.norm_obsSourceSubmoduleInclusion_apply`,
  `PaperLib.norm_obsSourceSubmoduleInclusion_le`
* `PaperLib.linearSourceToSolutionOp`, `PaperLib.linearSourceToSolutionOp_apply`,
  `PaperLib.norm_linearSourceToSolutionOp_le`,
  `PaperLib.cubicTrilinearResponseFullOp`, `PaperLib.isSymmetric_cubicTrilinearResponseFullOp`,
  `PaperLib.cubicTrilinearResponseOp`, `PaperLib.isSymmetric_cubicTrilinearResponseOp`,
  `PaperLib.isLinearWaveSolution_cubicTrilinearResponseFullOp`,
  `PaperLib.norm_cubicTrilinearResponseOp_le`
* `PaperLib.isWellPosedCubicWaveOnBall_of_contDiff`,
  `PaperLib.isWellPosedCubicWaveOnBall_of_admissible`,
  `PaperLib.cubicSourceToSolutionMap_born_expansion_uniform`,
  `PaperLib.freeWave_l2_innerObsCylinder_le`

## References

* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4,
  Thms. 6.2.1–6.2.2, and §6.3 Thm. 6.3.1.
* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §2.4 Thm. 6 & §7.2 Thm. 2.
* M. E. Taylor, *Partial Differential Equations III* (Springer, 2011), Ch. 13, Prop. 3.7.
* J. Shatah and M. Struwe, *Geometric Wave Equations* (AMS, 2000).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology WithLp
open scoped ContDiff RealInnerProductSpace

namespace PaperLib

open TauCeti

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Observation-cylinder and causal-diamond geometry -/

section ObservationCylinderGeometry

/-- The closure of `innerObsCylinder T t₁ ρ₁` is compact in `Spacetime3`. -/
theorem isCompact_closure_innerObsCylinder (T t₁ ρ₁ : ℝ) :
    IsCompact (closure (innerObsCylinder T t₁ ρ₁)) :=
  (isCompact_closure_innerCausalDiamond T t₁ ρ₁).of_isClosed_subset isClosed_closure
    (closure_mono (innerObsCylinder_subset_innerCausalDiamond T t₁ ρ₁))

/-- Explicit description of `closure (innerObsCylinder T t₁ ρ₁)` when `2 * t₁ < T` and `0 < ρ₁`. -/
theorem closure_innerObsCylinder_eq {T t₁ ρ₁ : ℝ} (ht : 2 * t₁ < T) (hρ : 0 < ρ₁) :
    closure (innerObsCylinder T t₁ ρ₁) =
      {p : Spacetime3 | t₁ ≤ p.snd ∧ p.snd ≤ T - t₁ ∧ ‖p.fst‖ ≤ ρ₁} := by
  have hcf : Continuous (fun z : Spacetime3 ↦ z.fst) := (WithLp.fstL 2 ℝ E3 ℝ).continuous
  have hcs : Continuous (fun z : Spacetime3 ↦ z.snd) := (WithLp.sndL 2 ℝ E3 ℝ).continuous
  have hclosed : IsClosed {p : Spacetime3 | t₁ ≤ p.snd ∧ p.snd ≤ T - t₁ ∧ ‖p.fst‖ ≤ ρ₁} :=
    (isClosed_le continuous_const hcs).inter
      ((isClosed_le hcs continuous_const).inter (isClosed_le hcf.norm continuous_const))
  refine Subset.antisymm (closure_minimal (fun p hp ↦ ?_) hclosed) fun z ⟨ht1, ht2, hx⟩ ↦ ?_
  · rw [mem_innerObsCylinder_iff] at hp
    exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let c : Spacetime3 := mkSpacetime (T / 2) 0
    let θ : ℝ := min (1 / 2) (ε / (2 * (‖z - c‖ + 1)))
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt : θ < 1 := by linarith [min_le_left (1 / 2) (ε / (2 * (‖z - c‖ + 1)))]
    let w : Spacetime3 := (1 - θ) • z + θ • c
    have hw_snd : w.snd = (1 - θ) * z.snd + θ * (T / 2) := by simp [w, c]
    have hw_norm : ‖w.fst‖ = (1 - θ) * ‖z.fst‖ := by
      have hfst : w.fst = (1 - θ) • z.fst := by simp [w, c]
      rw [hfst, norm_smul, Real.norm_of_nonneg (by linarith)]
    refine ⟨w, ?_, ?_⟩
    · rw [mem_innerObsCylinder_iff, hw_snd, hw_norm]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · have hzw : z - w = θ • (z - c) := by dsimp [w]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, hzw, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have hmul : θ * (2 * (‖z - c‖ + 1)) ≤ ε :=
        (le_div_iff₀ (by positivity : 0 < 2 * (‖z - c‖ + 1))).mp (min_le_right _ _)
      nlinarith [norm_nonneg (z - c)]

/-- Explicit frustum formula for `backwardConeSlab T (closure (innerObsCylinder T t₁ ρ₁))`
when `0 ≤ t₁`, `2 * t₁ < T`, and `0 < ρ₁`. -/
theorem backwardCausalConeSlab_closure_innerObsCylinder_eq {T t₁ ρ₁ : ℝ}
    (ht0 : 0 ≤ t₁) (ht : 2 * t₁ < T) (hρ : 0 < ρ₁) :
    backwardConeSlab T (closure (innerObsCylinder T t₁ ρ₁)) =
      {q : Spacetime3 | q.snd ∈ Set.Icc 0 (T - t₁) ∧ ‖q.fst‖ ≤ ρ₁ + T - t₁ - q.snd} := by
  rw [closure_innerObsCylinder_eq ht hρ, backwardConeSlab_truncatedCylinder_eq ht0 ht hρ]

/-- **Forward-backward causal diamond intersection**: any `q` in
`backwardConeSlab T (closure (innerObsCylinder T t₁ ρ₁))` with `t₁ ≤ q.snd` and
`‖q.fst‖ ≤ ρ₁ + (q.snd - t₁)` belongs to `closure (innerCausalDiamond T t₁ ρ₁)`. -/
theorem mem_closure_innerCausalDiamond_of_mem_backwardCausalConeSlab {T t₁ ρ₁ : ℝ}
    (ht0 : 0 ≤ t₁) (ht : 2 * t₁ < T) (hρ : 0 < ρ₁) {q : Spacetime3}
    (hq : q ∈ backwardConeSlab T (closure (innerObsCylinder T t₁ ρ₁)))
    (htq : t₁ ≤ q.snd) (hxq : ‖q.fst‖ ≤ ρ₁ + (q.snd - t₁)) :
    q ∈ closure (innerCausalDiamond T t₁ ρ₁) := by
  rw [backwardCausalConeSlab_closure_innerObsCylinder_eq ht0 ht hρ] at hq
  rw [closure_innerCausalDiamond_eq ht hρ]
  exact ⟨htq, hq.1.2, by linarith, hq.2⟩

/-- **Sharpness of `t₁ ≤ q.snd`**: when `0 < t₁`, `2 * t₁ < T`, and `0 < ρ₁`, the origin `0` lies in
`backwardConeSlab T (closure (innerObsCylinder T t₁ ρ₁))` yet outside
`closure (innerCausalDiamond T t₁ ρ₁)`. -/
theorem zero_mem_backwardCausalConeSlab_notMem_closure_innerCausalDiamond {T t₁ ρ₁ : ℝ}
    (ht_pos : 0 < t₁) (ht : 2 * t₁ < T) (hρ : 0 < ρ₁) :
    (0 : Spacetime3) ∈ backwardConeSlab T (closure (innerObsCylinder T t₁ ρ₁)) ∧
      (0 : Spacetime3) ∉ closure (innerCausalDiamond T t₁ ρ₁) := by
  have h0_fst : (0 : Spacetime3).fst = 0 := rfl
  have h0_snd : (0 : Spacetime3).snd = 0 := rfl
  rw [backwardCausalConeSlab_closure_innerObsCylinder_eq ht_pos.le ht hρ,
    closure_innerCausalDiamond_eq ht hρ]
  simp only [Set.mem_ofPred, Set.mem_Icc, h0_fst, h0_snd, norm_zero]
  exact ⟨⟨⟨le_rfl, by linarith⟩, by linarith⟩, fun hmem ↦ by linarith [hmem.1]⟩

end ObservationCylinderGeometry

/-! ### 2. Active-source submodule inclusions -/

section ActiveSourceInclusions

/-- Monotonicity of `obsSourceSubmodule` in the spatial support radius `R₁ ≤ R₂`. -/
theorem obsSourceSubmodule_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (s : ℕ) (T : ℝ) :
    obsSourceSubmodule R₁ s T ≤ obsSourceSubmodule R₂ s T := by
  intro F hF
  rw [mem_obsSourceSubmodule_iff] at hF ⊢
  let hK₁ := Metric.isClosed_closedBall (x := (0 : E3)) (ε := R₁)
  let hK₂ := Metric.isClosed_closedBall (x := (0 : E3)) (ε := R₂)
  let hle₁ := extComplOpens_le (⊤ : Opens E3) hK₁
  have hW : extComplOpens (⊤ : Opens E3) hK₂ ≤ extComplOpens (⊤ : Opens E3) hK₁ := fun x hx ↦ by
    change x ∈ (extComplOpens (⊤ : Opens E3) hK₁ : Set E3)
    rw [coe_extComplOpens]
    exact ⟨fun hx1 ↦ ((coe_extComplOpens (⊤ : Opens E3) hK₂).subset hx).1
      (Metric.closedBall_subset_closedBall hR hx1), trivial⟩
  refine SpacetimeSobolev.ext fun k hk t ↦ ?_
  rw [SpacetimeSobolev.restrictSpatial_slice, SpacetimeSobolev.zero_slice,
    ← Wkp.restrictL_restrictL hle₁ hW, ← SpacetimeSobolev.restrictSpatial_slice hle₁ F k hk t,
    hF, SpacetimeSobolev.zero_slice, map_zero]

/-- Continuous linear isometric inclusion
`obsSourceSubmodule R₁ s T →L[ℝ] obsSourceSubmodule R₂ s T` for `R₁ ≤ R₂`. -/
def obsSourceSubmoduleInclusion {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (s : ℕ) (T : ℝ) :
    obsSourceSubmodule R₁ s T →L[ℝ] obsSourceSubmodule R₂ s T :=
  LinearMap.mkContinuous (Submodule.inclusion (obsSourceSubmodule_mono hR s T)) 1 fun _ ↦ by
    rw [one_mul]; exact le_rfl

theorem obsSourceSubmoduleInclusion_def {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (s : ℕ) (T : ℝ) :
    obsSourceSubmoduleInclusion hR s T =
      LinearMap.mkContinuous (Submodule.inclusion (obsSourceSubmodule_mono hR s T)) 1 fun _ ↦ by
        rw [one_mul]; exact le_rfl := (rfl)

@[simp, grind =]
theorem coe_obsSourceSubmoduleInclusion {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (s : ℕ) (T : ℝ)
    (f : obsSourceSubmodule R₁ s T) :
    (obsSourceSubmoduleInclusion hR s T f : SpacetimeSobolev ⊤ s T) =
      (f : SpacetimeSobolev ⊤ s T) := (rfl)

@[grind =]
theorem norm_obsSourceSubmoduleInclusion_apply {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (s : ℕ) (T : ℝ)
    (f : obsSourceSubmodule R₁ s T) : ‖obsSourceSubmoduleInclusion hR s T f‖ = ‖f‖ := (rfl)

/-- Operator norm bound `‖obsSourceSubmoduleInclusion hR s T‖ ≤ 1`. -/
theorem norm_obsSourceSubmoduleInclusion_le {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (s : ℕ) (T : ℝ) :
    ‖obsSourceSubmoduleInclusion hR s T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

end ActiveSourceInclusions

/-! ### 3. Observation-cylinder forward operators & Duhamel–Born expansion -/

section MultilinearHelpers

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private lemma multilinear3_sub_fst
    (M : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E₁) E₂) (x y b c : E₁) :
    M ![x - y, b, c] = M ![x, b, c] - M ![y, b, c] := by
  have h := M.map_update_sub ![x, b, c] 0 x y
  rwa [show update (![x, b, c] : Fin 3 → E₁) 0 (x - y) = ![x - y, b, c] by
      ext i; fin_cases i <;> rfl,
    show update (![x, b, c] : Fin 3 → E₁) 0 x = ![x, b, c] by ext i; fin_cases i <;> rfl,
    show update (![x, b, c] : Fin 3 → E₁) 0 y = ![y, b, c] by ext i; fin_cases i <;> rfl] at h

private lemma multilinear3_sub_snd
    (M : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E₁) E₂) (a x y c : E₁) :
    M ![a, x - y, c] = M ![a, x, c] - M ![a, y, c] := by
  have h := M.map_update_sub ![a, x, c] 1 x y
  rwa [show update (![a, x, c] : Fin 3 → E₁) 1 (x - y) = ![a, x - y, c] by
      ext i; fin_cases i <;> rfl,
    show update (![a, x, c] : Fin 3 → E₁) 1 x = ![a, x, c] by ext i; fin_cases i <;> rfl,
    show update (![a, x, c] : Fin 3 → E₁) 1 y = ![a, y, c] by ext i; fin_cases i <;> rfl] at h

private lemma multilinear3_sub_thd
    (M : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E₁) E₂) (a b x y : E₁) :
    M ![a, b, x - y] = M ![a, b, x] - M ![a, b, y] := by
  have h := M.map_update_sub ![a, b, x] 2 x y
  rwa [show update (![a, b, x] : Fin 3 → E₁) 2 (x - y) = ![a, b, x - y] by
      ext i; fin_cases i <;> rfl,
    show update (![a, b, x] : Fin 3 → E₁) 2 x = ![a, b, x] by ext i; fin_cases i <;> rfl,
    show update (![a, b, x] : Fin 3 → E₁) 2 y = ![a, b, y] by ext i; fin_cases i <;> rfl] at h

private lemma multilinear3_diag_sub_expansion
    (M : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E₁) E₂) (a d : E₁) :
    M ![a - d, a - d, a - d] - M ![a, a, a] =
      -(M ![a, a, d] + M ![a, d, a] + M ![d, a, a]) +
        (M ![a, d, d] + M ![d, a, d] + M ![d, d, a]) - M ![d, d, d] := by
  rw [multilinear3_sub_fst M a d (a - d) (a - d),
    multilinear3_sub_snd M a a d (a - d), multilinear3_sub_snd M d a d (a - d),
    multilinear3_sub_thd M a a a d, multilinear3_sub_thd M a d a d,
    multilinear3_sub_thd M d a a d, multilinear3_sub_thd M d d a d]
  abel

private lemma multilinear3_bound_of_le
    (M : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E₁) E₂)
    {x₁ x₂ x₃ : E₁} {b₁ b₂ b₃ N_M : ℝ} (hM : ‖M‖ ≤ N_M)
    (h1 : ‖x₁‖ ≤ b₁) (h2 : ‖x₂‖ ≤ b₂) (h3 : ‖x₃‖ ≤ b₃) :
    ‖M ![x₁, x₂, x₃]‖ ≤ N_M * b₁ * b₂ * b₃ := by
  have hb1 : 0 ≤ b₁ := (norm_nonneg _).trans h1
  have hb2 : 0 ≤ b₂ := (norm_nonneg _).trans h2
  have h := M.le_opNorm ![x₁, x₂, x₃]
  rw [show (∏ i : Fin 3, ‖(![x₁, x₂, x₃] : Fin 3 → E₁) i‖) = ‖x₁‖ * ‖x₂‖ * ‖x₃‖ by
    simp [Fin.prod_univ_three, mul_assoc]] at h
  have hprod : ‖x₁‖ * ‖x₂‖ * ‖x₃‖ ≤ b₁ * b₂ * b₃ :=
    mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hb1) h3 (norm_nonneg _) (mul_nonneg hb1 hb2)
  exact (h.trans (mul_le_mul hM hprod (by positivity) ((norm_nonneg _).trans hM))).trans_eq
    (by ring)

private lemma norm_multilinear3_diag_sub_le
    (M : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E₁) E₂)
    {a d : E₁} {N_M C_a K r : ℝ}
    (hNM : 0 ≤ N_M) (hCa : 0 ≤ C_a) (hK : 0 ≤ K) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hM : ‖M‖ ≤ N_M) (ha : ‖a‖ ≤ C_a * r) (hd : ‖d‖ ≤ K * r ^ 3) :
    ‖M ![a - d, a - d, a - d] - M ![a, a, a]‖ ≤
      (3 * N_M * C_a ^ 2 * K + 3 * N_M * C_a * K ^ 2 + N_M * K ^ 3) * r ^ 5 := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hr7 : r ^ 7 ≤ r ^ 5 := by nlinarith [pow_nonneg hr0 5]
  have hr9 : r ^ 9 ≤ r ^ 5 := by nlinarith [pow_nonneg hr0 5]
  have h7_aux : N_M * C_a * K ^ 2 * r ^ 7 ≤ N_M * C_a * K ^ 2 * r ^ 5 :=
    mul_le_mul_of_nonneg_left hr7 (by positivity)
  have h9_aux : N_M * K ^ 3 * r ^ 9 ≤ N_M * K ^ 3 * r ^ 5 :=
    mul_le_mul_of_nonneg_left hr9 (by positivity)
  have haad : ‖M ![a, a, d]‖ ≤ N_M * C_a ^ 2 * K * r ^ 5 :=
    (multilinear3_bound_of_le M hM ha ha hd).trans_eq (by ring)
  have hada : ‖M ![a, d, a]‖ ≤ N_M * C_a ^ 2 * K * r ^ 5 :=
    (multilinear3_bound_of_le M hM ha hd ha).trans_eq (by ring)
  have hdaa : ‖M ![d, a, a]‖ ≤ N_M * C_a ^ 2 * K * r ^ 5 :=
    (multilinear3_bound_of_le M hM hd ha ha).trans_eq (by ring)
  have hadd : ‖M ![a, d, d]‖ ≤ N_M * C_a * K ^ 2 * r ^ 5 :=
    ((multilinear3_bound_of_le M hM ha hd hd).trans_eq (by ring)).trans h7_aux
  have hdad : ‖M ![d, a, d]‖ ≤ N_M * C_a * K ^ 2 * r ^ 5 :=
    ((multilinear3_bound_of_le M hM hd ha hd).trans_eq (by ring)).trans h7_aux
  have hdda : ‖M ![d, d, a]‖ ≤ N_M * C_a * K ^ 2 * r ^ 5 :=
    ((multilinear3_bound_of_le M hM hd hd ha).trans_eq (by ring)).trans h7_aux
  have hddd : ‖M ![d, d, d]‖ ≤ N_M * K ^ 3 * r ^ 5 :=
    ((multilinear3_bound_of_le M hM hd hd hd).trans_eq (by ring)).trans h9_aux
  rw [multilinear3_diag_sub_expansion]
  grw [norm_sub_le, norm_add_le, norm_neg, norm_add_le, norm_add_le, norm_add_le, norm_add_le]
  linarith

end MultilinearHelpers

section ObservationCylinderOperators

/-- Continuous linear observation-cylinder source-to-solution operator
`ℒ_V : obsSourceSubmodule ρ s T →L[ℝ] SpacetimeSobolev (spatialBallOpens ρ) s T`. -/
def linearSourceToSolutionOp (ρ T : ℝ) (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) :
    obsSourceSubmodule ρ s T →L[ℝ] SpacetimeSobolev (spatialBallOpens ρ) s T :=
  ((SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)).comp
    (obsSourceSubmodule (ρ + T) s T).subtypeL).comp (linearWavePropOp ρ T V hs)

theorem linearSourceToSolutionOp_def (ρ T : ℝ) (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) :
    linearSourceToSolutionOp ρ T V hs =
      ((SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)).comp
        (obsSourceSubmodule (ρ + T) s T).subtypeL).comp (linearWavePropOp ρ T V hs) := (rfl)

/-- Agreement of `linearSourceToSolutionOp` with `linearSourceToSolutionMap` on smooth
potentials. -/
@[grind =]
theorem linearSourceToSolutionOp_apply {ρ T : ℝ} (hT : 0 < T)
    {V : Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) {s : ℕ} (hs : 2 ≤ s)
    (f : obsSourceSubmodule ρ s T) :
    linearSourceToSolutionOp ρ T V hs f = linearSourceToSolutionMap ρ V hs f := by
  rw [linearSourceToSolutionOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, coe_linearWavePropOp hT hV hs f, linearSourceToSolutionMap_def]

/-- Uniform operator-norm bound for `linearSourceToSolutionOp` across `C^{s+2}`-bounded potentials
on `spacetimeCylinderCompact T (ρ + T)`. -/
theorem norm_linearSourceToSolutionOp_le {ρ T M_V : ℝ} (hT : 0 < T) (hMV : 0 ≤ M_V)
    {s : ℕ} (hs : 2 ≤ s) :
    ∃ C_lin : ℝ, 0 < C_lin ∧
      ∀ V : Spacetime3 → ℝ, ContDiff ℝ ∞ V →
        HasCompactCkBound (s + 2) (spacetimeCylinderCompact T (ρ + T)) M_V V →
        ‖linearSourceToSolutionOp ρ T V hs‖ ≤ C_lin := by
  obtain ⟨C_lin, hC_pos, hC⟩ := norm_linearWavePropOp_le (R := ρ) hT hMV hs
  refine ⟨C_lin, hC_pos, fun V hV hbnd ↦ ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun f ↦ ?_⟩
  exact (SpacetimeSobolev.norm_restrictSpatial_le _ _).trans
    (((linearWavePropOp ρ T V hs).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (hC V hV hbnd) (norm_nonneg f)))

/-- Whole-space trilinear wave response operator
`(f₀, f₁, f₂) ↦ Q_V(h · Q_V f₀ · Q_V f₁ · Q_V f₂)` into `obsSourceSubmodule (ρ + 2 * T) s T`. -/
def cubicTrilinearResponseFullOp (ρ T : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 3 ≤ s) :
    _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ obsSourceSubmodule ρ s T)
      (obsSourceSubmodule (ρ + 2 * T) s T) :=
  ((obsSourceSubmoduleInclusion (by linarith : ρ + T + T ≤ ρ + 2 * T) s T).comp
    (linearWavePropOp (ρ + T) T V (by omega : 2 ≤ s))).compContinuousMultilinearMap
    ((cubicWaveProdOp (ρ + T) T h hs).compContinuousLinearMap
      fun _ ↦ linearWavePropOp ρ T V (by omega : 2 ≤ s))

theorem cubicTrilinearResponseFullOp_def (ρ T : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 3 ≤ s) :
    cubicTrilinearResponseFullOp ρ T V h hs =
      ((obsSourceSubmoduleInclusion (by linarith : ρ + T + T ≤ ρ + 2 * T) s T).comp
        (linearWavePropOp (ρ + T) T V (by omega : 2 ≤ s))).compContinuousMultilinearMap
        ((cubicWaveProdOp (ρ + T) T h hs).compContinuousLinearMap
          fun _ ↦ linearWavePropOp ρ T V (by omega : 2 ≤ s)) := (rfl)

@[simp, grind =]
theorem coe_cubicTrilinearResponseFullOp (ρ T : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 3 ≤ s)
    (f : Fin 3 → obsSourceSubmodule ρ s T) :
    (cubicTrilinearResponseFullOp ρ T V h hs f : SpacetimeSobolev ⊤ s T) =
      (linearWavePropOp (ρ + T) T V (by omega : 2 ≤ s)
        (cubicWaveProdOp (ρ + T) T h hs
          fun i ↦ linearWavePropOp ρ T V (by omega : 2 ≤ s) (f i))).1 := (rfl)

/-- `cubicTrilinearResponseFullOp` is symmetric under all permutations of `Fin 3`. -/
theorem isSymmetric_cubicTrilinearResponseFullOp (ρ T : ℝ) (V h : Spacetime3 → ℝ)
    {s : ℕ} (hs : 3 ≤ s) :
    ContinuousMultilinearMap.IsSymmetric (cubicTrilinearResponseFullOp ρ T V h hs) :=
  ((isSymmetric_cubicWaveProdOp (ρ + T) T h hs).compContinuousLinearMap_right
    _).compContinuousLinearMap_left _

/-- Observation-cylinder trilinear wave response operator
`T_{V, h} : (obsSourceSubmodule ρ s T)³ →L[ℝ] SpacetimeSobolev (spatialBallOpens ρ) s T`. -/
def cubicTrilinearResponseOp (ρ T : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 3 ≤ s) :
    _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ obsSourceSubmodule ρ s T)
      (SpacetimeSobolev (spatialBallOpens ρ) s T) :=
  ((SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)).comp
    (obsSourceSubmodule (ρ + 2 * T) s T).subtypeL).compContinuousMultilinearMap
    (cubicTrilinearResponseFullOp ρ T V h hs)

theorem cubicTrilinearResponseOp_def (ρ T : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 3 ≤ s) :
    cubicTrilinearResponseOp ρ T V h hs =
      ((SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)).comp
        (obsSourceSubmodule (ρ + 2 * T) s T).subtypeL).compContinuousMultilinearMap
        (cubicTrilinearResponseFullOp ρ T V h hs) := (rfl)

@[simp, grind =]
theorem cubicTrilinearResponseOp_apply (ρ T : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 3 ≤ s)
    (f : Fin 3 → obsSourceSubmodule ρ s T) :
    cubicTrilinearResponseOp ρ T V h hs f =
      SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)
        (cubicTrilinearResponseFullOp ρ T V h hs f).1 := (rfl)

/-- `cubicTrilinearResponseOp` is symmetric under all permutations of `Fin 3`. -/
theorem isSymmetric_cubicTrilinearResponseOp (ρ T : ℝ) (V h : Spacetime3 → ℝ)
    {s : ℕ} (hs : 3 ≤ s) :
    ContinuousMultilinearMap.IsSymmetric (cubicTrilinearResponseOp ρ T V h hs) :=
  (isSymmetric_cubicTrilinearResponseFullOp ρ T V h hs).compContinuousLinearMap_left _

/-- PDE characterization of `cubicTrilinearResponseFullOp`: solves `(□ + V) w = h · u₀ · u₁ · u₂`
with vanishing initial data at `t = 0`. -/
theorem isLinearWaveSolution_cubicTrilinearResponseFullOp {ρ T : ℝ} (hT : 0 < T)
    {V h : Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) {s : ℕ} (hs : 3 ≤ s)
    (f : Fin 3 → obsSourceSubmodule ρ s T) :
    IsLinearWaveSolution V (by omega : 2 ≤ s)
      (cubicWaveProdOp (ρ + T) T h hs
        (fun i ↦ linearWavePropOp ρ T V (by omega : 2 ≤ s) (f i))).1
      (cubicTrilinearResponseFullOp ρ T V h hs f).1 :=
  isLinearWaveSolution_linearWavePropOp hT hV (by omega : 2 ≤ s) _

/-- **Uniform operator-norm bound for `cubicTrilinearResponseFullOp` and
`cubicTrilinearResponseOp`** across smooth pairs `(V, h)` bounded in `C^{s+2}` on
`spacetimeCylinderCompact T (ρ + 2 * T)`. -/
theorem norm_cubicTrilinearResponseOp_le {ρ T M_coeff : ℝ} (hT : 0 < T)
    (hM : 0 ≤ M_coeff) {s : ℕ} (hs : 3 ≤ s) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧
      ∀ (V h : Spacetime3 → ℝ), ContDiff ℝ ∞ V → ContDiff ℝ ∞ h →
        HasCompactCkBound (s + 2) (spacetimeCylinderCompact T (ρ + 2 * T)) M_coeff V →
        HasCompactCkBound (s + 2) (spacetimeCylinderCompact T (ρ + 2 * T)) M_coeff h →
        ‖cubicTrilinearResponseFullOp ρ T V h hs‖ ≤ C_T ∧
          ‖cubicTrilinearResponseOp ρ T V h hs‖ ≤ C_T := by
  have hs2 : 2 ≤ s := by omega
  obtain ⟨C_lin1, hC1_pos, hC1⟩ := norm_linearWavePropOp_le (R := ρ) hT hM hs2
  obtain ⟨C_lin2, hC2_pos, hC2⟩ := norm_linearWavePropOp_le (R := ρ + T) hT hM hs2
  obtain ⟨C_alg, hCalg_pos, hCalg⟩ := norm_cubicWaveProdOp_le (R := ρ + T) hT hs
  refine ⟨C_lin2 * (C_alg * M_coeff) * C_lin1 ^ 3, by positivity, fun V h hV hh hbV hbh ↦ ?_⟩
  have hn1 := hC1 V hV (hbV.mono_set (spacetimeCylinderCompact_mono le_rfl (by linarith)))
  have hn2 := hC2 V hV (hbV.mono_set (spacetimeCylinderCompact_mono le_rfl (by linarith)))
  have hna := hCalg M_coeff hM h hh ((hbh.mono_order (by omega : s ≤ s + 2)).mono_set
    (spacetimeCylinderCompact_mono le_rfl (by linarith)))
  let incl := obsSourceSubmoduleInclusion (by linarith : ρ + T + T ≤ ρ + 2 * T) s T
  let S₁ := linearWavePropOp ρ T V hs2
  let S₂ := linearWavePropOp (ρ + T) T V hs2
  let M_op := cubicWaveProdOp (ρ + T) T h hs
  have hincl : ‖incl.comp S₂‖ ≤ C_lin2 := by
    have hb : ‖incl‖ * ‖S₂‖ ≤ 1 * C_lin2 :=
      mul_le_mul (norm_obsSourceSubmoduleInclusion_le _ s T) hn2 (norm_nonneg S₂) zero_le_one
    exact ((ContinuousLinearMap.opNorm_comp_le incl S₂).trans hb).trans_eq (one_mul C_lin2)
  have hM_S1 : ‖M_op.compContinuousLinearMap (fun _ : Fin 3 ↦ S₁)‖ ≤
      (C_alg * M_coeff) * C_lin1 ^ 3 := by
    have hcomp :=
      _root_.ContinuousMultilinearMap.norm_compContinuousLinearMap_le M_op (fun _ : Fin 3 ↦ S₁)
    rw [show (∏ _ : Fin 3, ‖S₁‖) = ‖S₁‖ ^ 3 by simp] at hcomp
    exact hcomp.trans (mul_le_mul hna (pow_le_pow_left₀ (norm_nonneg S₁) hn1 3)
      (by positivity) (by positivity))
  have hfull : ‖cubicTrilinearResponseFullOp ρ T V h hs‖ ≤
      C_lin2 * (C_alg * M_coeff) * C_lin1 ^ 3 := by
    rw [cubicTrilinearResponseFullOp_def]
    exact ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul hincl hM_S1 (norm_nonneg (M_op.compContinuousLinearMap fun _ ↦ S₁))
        hC2_pos.le)).trans_eq (by ring)
  refine ⟨hfull, _root_.ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun f ↦ ?_⟩
  exact (SpacetimeSobolev.norm_restrictSpatial_le _ _).trans
    (((cubicTrilinearResponseFullOp ρ T V h hs).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hfull (Finset.prod_nonneg fun i _ ↦ norm_nonneg (f i))))

/-- Every smooth coefficient pair `(V, h)` (`0 < ρ`, `0 < T`, `4 ≤ s`) enjoys small-ball local
well-posedness `IsWellPosedCubicWaveOnBall ρ V h (by omega) T ϱ` for some `0 < ϱ ≤ 1`. -/
theorem isWellPosedCubicWaveOnBall_of_contDiff {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    {V h : Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h) {s : ℕ} (hs : 4 ≤ s) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ϱ ≤ 1 ∧ IsWellPosedCubicWaveOnBall ρ V h (by omega : 2 ≤ s) T ϱ := by
  have hK : IsCompact (spacetimeCylinderCompact T (ρ + 2 * T)) :=
    isCompact_spacetimeCylinderCompact T (ρ + 2 * T)
  obtain ⟨M₁, hM₁_pos, hbV⟩ := exists_hasCompactCkBound_of_contDiff hK hV (s + 2)
  obtain ⟨M₂, _, hbh⟩ := exists_hasCompactCkBound_of_contDiff hK hh (s + 2)
  obtain ⟨ϱ, hϱ_pos, hϱ_le, C_u, hCu_pos, h_cub⟩ :=
    cubicWave_smallBall_wellPosed hρ hT (hM₁_pos.le.trans (le_max_left M₁ M₂)) hs
  refine ⟨ϱ, hϱ_pos, hϱ_le, ?_⟩
  rw [isWellPosedCubicWaveOnBall_def]
  exact ⟨hϱ_pos, C_u, hCu_pos, fun f hf ↦
    let hres := h_cub V h hV hh (hbV.mono_bound (le_max_left M₁ M₂))
      (hbh.mono_bound (le_max_right M₁ M₂)) f hf
    ⟨hres.1, hres.2.2⟩⟩

/-- Every admissible cubic wave pair `[IsAdmissibleCubicWavePair V h]` (`0 < ρ`, `0 < T`, `4 ≤ s`)
satisfies `IsWellPosedCubicWaveOnBall ρ V h (by omega) T ϱ` on a source ball of radius
`0 < ϱ ≤ 1`. -/
theorem isWellPosedCubicWaveOnBall_of_admissible {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (V h : Spacetime3 → ℝ) [IsAdmissibleCubicWavePair V h] {s : ℕ} (hs : 4 ≤ s) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ϱ ≤ 1 ∧ IsWellPosedCubicWaveOnBall ρ V h (by omega : 2 ≤ s) T ϱ :=
  isWellPosedCubicWaveOnBall_of_contDiff hρ hT
    (IsAdmissibleCubicWavePair.contDiff_potential (h := h))
    (IsAdmissibleCubicWavePair.contDiff_cubic (V := V)) hs

/-- **Uniform Duhamel–Born cubic expansion of `cubicSourceToSolutionMap`**: for every `0 < ρ`,
`0 < T`, `0 ≤ M_coeff`, and `4 ≤ s`, there exist `0 < ϱ ≤ 1` and `C_R ≥ 0` depending only on
`(ρ, T, M_coeff, s)` such that for all smooth `V, h` bounded by `M_coeff` in `C^{s+2}` on
`spacetimeCylinderCompact T (ρ + 2 * T)`, `𝒫_{V, h}(f) = ℒ_V(f) - T_{V, h}(f, f, f) + R_rem(f)` on
`sourceBall ρ s T ϱ` with `‖R_rem(f)‖ ≤ C_R * ‖f‖ ^ 5`. -/
theorem cubicSourceToSolutionMap_born_expansion_uniform
    {ρ T M_coeff : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hM : 0 ≤ M_coeff) {s : ℕ} (hs : 4 ≤ s) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ϱ ≤ 1 ∧
      ∃ C_R : ℝ, 0 ≤ C_R ∧
        ∀ (V h : Spacetime3 → ℝ), ContDiff ℝ ∞ V → ContDiff ℝ ∞ h →
          HasCompactCkBound (s + 2) (spacetimeCylinderCompact T (ρ + 2 * T)) M_coeff V →
          HasCompactCkBound (s + 2) (spacetimeCylinderCompact T (ρ + 2 * T)) M_coeff h →
          ∃ R_rem : obsSourceSubmodule ρ s T → SpacetimeSobolev (spatialBallOpens ρ) s T,
            (∀ f ∈ sourceBall ρ s T ϱ,
              cubicSourceToSolutionMap ρ V h (by omega : 2 ≤ s) f =
                linearSourceToSolutionOp ρ T V (by omega : 2 ≤ s) f -
                  cubicTrilinearResponseOp ρ T V h (by omega : 3 ≤ s) ![f, f, f] +
                  R_rem f) ∧
            (∀ f ∈ sourceBall ρ s T ϱ, ‖R_rem f‖ ≤ C_R * ‖f‖ ^ 5) := by
  have hs2 : 2 ≤ s := by omega
  have hs3 : 3 ≤ s := by omega
  obtain ⟨ϱ, hϱ_pos, hϱ_le, C_u, hCu_pos, h_cub⟩ :=
    cubicWave_smallBall_wellPosed hρ hT hM hs
  obtain ⟨C_lin1, hC1_pos, hC1⟩ := norm_linearWavePropOp_le (R := ρ) hT hM hs2
  obtain ⟨C_lin2, hC2_pos, hC2⟩ := norm_linearWavePropOp_le (R := ρ + T) hT hM hs2
  obtain ⟨C_alg, hCalg_pos, hCalg⟩ := norm_cubicWaveProdOp_le (R := ρ + T) hT hs3
  let N_nl : ℝ := C_alg * M_coeff
  let K : ℝ := C_lin2 * N_nl * C_u ^ 3
  let C_R : ℝ := C_lin2 * (3 * N_nl * C_lin1 ^ 2 * K + 3 * N_nl * C_lin1 * K ^ 2 + N_nl * K ^ 3)
  have hNnl_nonneg : 0 ≤ N_nl := by positivity
  have hK_nonneg : 0 ≤ K := by positivity
  have hCR_nonneg : 0 ≤ C_R := by positivity
  refine ⟨ϱ, hϱ_pos, hϱ_le, C_R, hCR_nonneg, fun V h hV hh hbV hbh ↦ ?_⟩
  let R_rem : obsSourceSubmodule ρ s T → SpacetimeSobolev (spatialBallOpens ρ) s T := fun f ↦
    cubicSourceToSolutionMap ρ V h hs2 f -
      (linearSourceToSolutionOp ρ T V hs2 f -
        cubicTrilinearResponseOp ρ T V h hs3 ![f, f, f])
  refine ⟨R_rem, fun f _ ↦ by dsimp only [R_rem]; abel, fun f hf ↦ ?_⟩
  have hn1 := hC1 V hV (hbV.mono_set (spacetimeCylinderCompact_mono le_rfl (by linarith)))
  have hn2 := hC2 V hV (hbV.mono_set (spacetimeCylinderCompact_mono le_rfl (by linarith)))
  have hna : ‖cubicWaveProdOp (ρ + T) T h hs3‖ ≤ N_nl := hCalg M_coeff hM h hh
    ((hbh.mono_order (by omega : s ≤ s + 2)).mono_set
      (spacetimeCylinderCompact_mono le_rfl (by linarith)))
  obtain ⟨huniq_u, hu_mem, hu_norm_top⟩ := h_cub V h hV hh hbV hbh f hf
  have hu_sol : IsCubicWaveSolution V h hs2 f.1 (cubicWaveSolution V h hs2 f.1) :=
    cubicWaveSolution_spec ((hasUniqueCubicWaveSolution_def V h hs2 f.1 ▸ huniq_u).exists)
  let u : obsSourceSubmodule (ρ + T) s T := ⟨cubicWaveSolution V h hs2 f.1, hu_mem⟩
  have hu_norm : ‖u‖ ≤ C_u * ‖f‖ := hu_norm_top
  let S₁ := linearWavePropOp ρ T V hs2
  let S₂ := linearWavePropOp (ρ + T) T V hs2
  let M_op := cubicWaveProdOp (ρ + T) T h hs3
  let a : obsSourceSubmodule (ρ + T) s T := S₁ f
  have hG_ae : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (Wkp.value s ((M_op ![u, u, u]).1.evalTime t) : E3 → ℝ) =ᵐ[volume]
        fun x ↦ h (mkSpacetime t x) * (u.1.continuousRep hs2 (mkSpacetime t x)) ^ 3 := by
    intro t ht
    filter_upwards [cubicWaveProdOp_evalTime_ae_eq hT hh hs3 ![u, u, u]
      ⟨ht.1.le, ht.2.le⟩] with x hx
    rw [hx, Fin.prod_univ_three]
    change h (mkSpacetime t x) *
        (u.1.continuousRep hs2 (mkSpacetime t x) * u.1.continuousRep hs2 (mkSpacetime t x) *
          u.1.continuousRep hs2 (mkSpacetime t x)) =
      h (mkSpacetime t x) * u.1.continuousRep hs2 (mkSpacetime t x) ^ 3
    ring
  have hu_duhamel : u.1 = a.1 - (S₂ (M_op ![u, u, u])).1 :=
    hu_sol.eq_duhamel_of_unique_homogeneous
      (linearWave_unique_zero_of_contDiff hT hV hs2)
      (isLinearWaveSolution_linearWavePropOp hT hV hs2 f)
      (isLinearWaveSolution_linearWavePropOp hT hV hs2 (M_op ![u, u, u])) hG_ae
  let d : obsSourceSubmodule (ρ + T) s T := a - u
  have hu_eq_sub : u = a - d := (sub_sub_cancel a u).symm
  have hd_val : d.1 = (S₂ (M_op ![u, u, u])).1 := by
    change a.1 - u.1 = (S₂ (M_op ![u, u, u])).1; rw [hu_duhamel]; abel
  let restr : SpacetimeSobolev ⊤ s T →L[ℝ] SpacetimeSobolev (spatialBallOpens ρ) s T :=
    SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)
  have hR_eq : R_rem f = -restr (S₂ (M_op ![a - d, a - d, a - d] - M_op ![a, a, a])).1 := by
    dsimp only [R_rem]
    rw [cubicSourceToSolutionMap_def, linearSourceToSolutionOp_apply hT hV hs2 f,
      linearSourceToSolutionMap_def, cubicTrilinearResponseOp_apply,
      coe_cubicTrilinearResponseFullOp]
    change restr u.1 - (restr (linearWaveSolution V hs2 f.1) -
        restr (S₂ (M_op (fun i ↦ S₁ ((![f, f, f] : Fin 3 → _) i)))).1) =
      -restr (S₂ (M_op ![a - d, a - d, a - d] - M_op ![a, a, a])).1
    have ha_val : linearWaveSolution V hs2 f.1 = a.1 :=
      (coe_linearWavePropOp hT hV hs2 f).symm
    have hvec_a : (fun i : Fin 3 ↦ S₁ ((![f, f, f] : Fin 3 → _) i)) = ![a, a, a] := by
      ext i; fin_cases i <;> rfl
    have h_u_sub : u.1 = a.1 - d.1 := congrArg Subtype.val hu_eq_sub
    have hd_sub : d.1 = (S₂ (M_op ![a - d, a - d, a - d])).1 := by rwa [← hu_eq_sub]
    rw [ha_val, hvec_a, h_u_sub, hd_sub, map_sub S₂, Submodule.coe_sub, map_sub restr,
      map_sub restr]
    abel
  rw [hR_eq, norm_neg]
  have hf_le_one : ‖f‖ ≤ 1 := (mem_sourceBall_iff f |>.mp hf).trans hϱ_le
  have ha_norm : ‖a‖ ≤ C_lin1 * ‖f‖ :=
    (S₁.le_opNorm f).trans (mul_le_mul_of_nonneg_right hn1 (norm_nonneg f))
  have hM_uuu : ‖M_op ![u, u, u]‖ ≤ N_nl * C_u ^ 3 * ‖f‖ ^ 3 :=
    (multilinear3_bound_of_le M_op hna hu_norm hu_norm hu_norm).trans_eq (by ring)
  have hd_norm : ‖d‖ ≤ K * ‖f‖ ^ 3 := by
    calc ‖d‖ = ‖d.1‖ := rfl
      _ = ‖(S₂ (M_op ![u, u, u])).1‖ := by rw [hd_val]
      _ = ‖S₂ (M_op ![u, u, u])‖ := rfl
      _ ≤ ‖S₂‖ * ‖M_op ![u, u, u]‖ := S₂.le_opNorm _
      _ ≤ C_lin2 * (N_nl * C_u ^ 3 * ‖f‖ ^ 3) := mul_le_mul hn2 hM_uuu (norm_nonneg _) hC2_pos.le
      _ = K * ‖f‖ ^ 3 := by dsimp only [K]; ring
  have hdiff_nl : ‖M_op ![a - d, a - d, a - d] - M_op ![a, a, a]‖ ≤
      (3 * N_nl * C_lin1 ^ 2 * K + 3 * N_nl * C_lin1 * K ^ 2 + N_nl * K ^ 3) * ‖f‖ ^ 5 :=
    norm_multilinear3_diag_sub_le M_op hNnl_nonneg hC1_pos.le hK_nonneg
      (norm_nonneg f) hf_le_one hna ha_norm hd_norm
  calc ‖restr (S₂ (M_op ![a - d, a - d, a - d] - M_op ![a, a, a])).1‖
      ≤ ‖(S₂ (M_op ![a - d, a - d, a - d] - M_op ![a, a, a])).1‖ :=
        SpacetimeSobolev.norm_restrictSpatial_le _ _
    _ = ‖S₂ (M_op ![a - d, a - d, a - d] - M_op ![a, a, a])‖ := rfl
    _ ≤ ‖S₂‖ * ‖M_op ![a - d, a - d, a - d] - M_op ![a, a, a]‖ := S₂.le_opNorm _
    _ ≤ C_lin2 *
          ((3 * N_nl * C_lin1 ^ 2 * K + 3 * N_nl * C_lin1 * K ^ 2 + N_nl * K ^ 3) * ‖f‖ ^ 5) :=
        mul_le_mul hn2 hdiff_nl (norm_nonneg _) hC2_pos.le
    _ = C_R * ‖f‖ ^ 5 := by dsimp only [C_R]; ring

/-- **Free-wave `L²` inner-observation-cylinder estimate**: for `0 ≤ t₁`, `2 * t₁ < T`, `0 < ρ₁`,
`2 ≤ s`, and any whole-space free wave `IsLinearWaveSolution 0 hs G w` (`□w = G`),
`(w.continuousRep hs)^2` is integrable on `innerObsCylinder T t₁ ρ₁` and bounded in `L¹` by
`T ^ 4` times the integral of `(G.continuousRep hs)^2` over
`backwardConeSlab T (closure (innerObsCylinder T t₁ ρ₁))`. -/
theorem freeWave_l2_innerObsCylinder_le {T t₁ ρ₁ : ℝ} (ht0 : 0 ≤ t₁) (ht : 2 * t₁ < T)
    (hρ : 0 < ρ₁) {s : ℕ} (hs : 2 ≤ s) {G w : SpacetimeSobolev ⊤ s T}
    (hw : IsLinearWaveSolution 0 hs G w) :
    IntegrableOn (fun p ↦ (w.continuousRep hs p) ^ 2) (innerObsCylinder T t₁ ρ₁) volume ∧
      ∫ p in innerObsCylinder T t₁ ρ₁, (w.continuousRep hs p) ^ 2 ≤
        T ^ 4 * ∫ p in backwardConeSlab T (closure (innerObsCylinder T t₁ ρ₁)),
          (G.continuousRep hs p) ^ 2 := by
  rw [closure_innerObsCylinder_eq ht hρ, innerObsCylinder_def]
  exact freeWave_l2_truncatedCylinder_le ht0 ht hρ hs hw

end ObservationCylinderOperators

end PaperLib

end
end
