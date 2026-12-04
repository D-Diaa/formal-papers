/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.SCDMapping.GraphicallyLipschitzian

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.LiminfLimsup

/-!
# Semismooth*, Γ-Semismooth*, and SCD-Semismooth* Mappings

Semismoothness* for set-valued mappings, relative `Γ`-semismoothness*, SCD-semismoothness*,
primal projection-distance / limit / sequential characterizations, and smooth / graphically
Lipschitzian transfer:

1. **Cone-valued maps, semismoothness*, and `Γ`-semismoothness***: `IsConeValued`,
   `IsSemismoothStarAt`, `IsGammaSemismoothStarAt`, `IsGammaSemismoothStarAround`,
   `IsGammaSemismoothStar`.
2. **SCD-semismoothness* and primal characterizations**: `unionAdjointSCDeriv`,
   `IsSCDSemismoothStarAt`, `IsSCDSemismoothStarAround`, `IsSCDSemismoothStar`,
   `IsSCDSemismoothStarAt.hasSCDPropertyAround`, `IsSemismoothStarAt.isSCDSemismoothStarAt`,
   and the equivalent primal projection-distance, `Tendsto`, `limsup`, and sequential
   characterizations (`isSCDSemismoothStarAt_iff_primal_infDist`,
   `isSCDSemismoothStarAt_iff_tendsto`, `isSCDSemismoothStarAt_iff_limsup_eq_zero`,
   `isSCDSemismoothStarAt_iff_seq`).
3. **Smooth and graphically Lipschitzian criteria**:
   `isSCDSemismoothStarAt_singleton_of_contDiffAt` and
   `isSCDSemismoothStarAt_of_isGraphicallyLipschitzianAt`.

## Main declarations
- `VariationalAnalysis.IsConeValued`, `VariationalAnalysis.IsSemismoothStarAt`,
  `VariationalAnalysis.IsGammaSemismoothStarAt`,
  `VariationalAnalysis.IsGammaSemismoothStarAround`,
  `VariationalAnalysis.IsGammaSemismoothStar`.
- `VariationalAnalysis.unionAdjointSCDeriv`, `VariationalAnalysis.IsSCDSemismoothStarAt`,
  `VariationalAnalysis.IsSCDSemismoothStarAround`, `VariationalAnalysis.IsSCDSemismoothStar`.
- `VariationalAnalysis.isSCDSemismoothStarAt_iff_primal_infDist`,
  `VariationalAnalysis.scdSemismoothQuotient`,
  `VariationalAnalysis.isSCDSemismoothStarAt_iff_tendsto`,
  `VariationalAnalysis.isSCDSemoothStarAt_iff_limsup_eq_zero`,
  `VariationalAnalysis.isSCDSemoothStarAt_iff_seq`.
- `VariationalAnalysis.isSCDSemismoothStarAt_singleton_of_contDiffAt`,
  `VariationalAnalysis.isSCDSemismoothStarAt_of_isGraphicallyLipschitzianAt`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace VariationalAnalysis

namespace VariationalAnalysis

noncomputable section

private lemma exists_ball_lipschitzOnWith_of_contDiffAt {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₁ → E₂} {x₀ : E₁} (hf : ContDiffAt ℝ 1 f x₀) :
    ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K f (Metric.ball x₀ r) := by
  have hcont_df : ContinuousAt (fderiv ℝ f) x₀ := hf.continuousAt_fderiv one_ne_zero
  have hev_c1 : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 f x := hf.eventually (by decide)
  have hev_bd : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f x₀‖ + 1 :=
    (continuous_norm.continuousAt.comp hcont_df).eventually
      (Iic_mem_nhds (by linarith : ‖fderiv ℝ f x₀‖ < ‖fderiv ℝ f x₀‖ + 1))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hev_c1.and hev_bd)
  refine ⟨‖fderiv ℝ f x₀‖₊ + 1, r, hr, (convex_ball x₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ ((hball hx).1.differentiableAt one_ne_zero))
    (fun x hx ↦ by simpa [← NNReal.coe_le_coe] using (hball hx).2)⟩

private lemma exists_ball_hasFDerivAt_sub_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ → E₂} {D : E₁ →L[ℝ] E₂} {x₀ : E₁}
    (hg : HasFDerivAt g D x₀) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball x₀ δ, ‖g x - g x₀ - D (x - x₀)‖ ≤ η * ‖x - x₀‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((hasFDerivAt_iff_tendsto.1 hg).eventually (Metric.ball_mem_nhds 0 hη))
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  by_cases hxx : x = x₀
  · subst hxx; simp
  · have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx)
    have h1 := Metric.mem_ball.1 (hball hx)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 hpos.le) (norm_nonneg _)), mul_comm] at h1
    exact (mul_inv_le_iff₀ hpos).1 h1.le

private lemma opNorm_le_of_sub_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (T₁ T₂ : E₁ →L[ℝ] E₂) {r : ℝ} (h : ‖T₁ - T₂‖ ≤ r) :
    ‖T₂‖ ≤ ‖T₁‖ + r := by
  calc ‖T₂‖ = ‖T₁ - (T₁ - T₂)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖T₁‖ + ‖T₁ - T₂‖ := norm_sub_le _ _
    _ ≤ ‖T₁‖ + r := by linarith

private lemma tendsto_nhdsWithin_zero_iff_seq {E : Type*}
    [PseudoMetricSpace E] {S : Set E} {a : E} (g : E → ℝ) :
    Tendsto g (𝓝[S] a) (𝓝 0) ↔
      ∀ p : ℕ → E, Tendsto p atTop (𝓝 a) → (∀ k, p k ∈ S) →
        Tendsto (fun k ↦ g (p k)) atTop (𝓝 0) := by
  constructor
  · intro hg p hp_lim hp_mem
    exact hg.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim
      (Eventually.of_forall hp_mem))
  · intro hseq
    by_contra hnot
    rw [Metric.tendsto_nhdsWithin_nhds] at hnot
    push Not at hnot
    rcases hnot with ⟨ε, hε, hball⟩
    choose p hp_mem hp_dist hp_ge using
      fun k : ℕ ↦ hball ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
    have hp_lim : Tendsto p atTop (𝓝 a) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun k hk ↦ (hp_dist k).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le
    have hlim := hseq p hp_lim hp_mem
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 0 hε))
    have h1 := hp_ge N
    have h2 := Metric.mem_ball.1 (hN N le_rfl)
    linarith

private lemma norm_withLp_prod_le_two_mul_norm {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (x : E₁) (y : E₂) :
    ‖WithLp.toLp 2 (x, y)‖ ≤ 2 * ‖(x, y)‖ := by
  have hsq : ‖WithLp.toLp 2 (x, y)‖ ^ 2 ≤ (2 * ‖(x, y)‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ (2 * ‖(x, y)‖) ^ 2
    have hx : ‖x‖ ≤ ‖(x, y)‖ := le_max_left _ _
    have hy : ‖y‖ ≤ ‖(x, y)‖ := le_max_right _ _
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x, y)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

private lemma norm_le_norm_withLp_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (x : E₁) (y : E₂) :
    ‖(x, y)‖ ≤ ‖WithLp.toLp 2 (x, y)‖ := by
  have hsq : ‖(x, y)‖ ^ 2 ≤ ‖WithLp.toLp 2 (x, y)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change max ‖x‖ ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2
    rcases le_total ‖x‖ ‖y‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma norm_orthogonal_starProjection_le {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] (x : H) :
    ‖Kᗮ.starProjection x‖ ≤ ‖x‖ :=
  (Kᗮ.starProjection.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) Kᗮ.starProjection_norm_le)

/-! ### 1. Cone-Valued Mappings, Semismoothness*, and Γ-Semismoothness* -/

section SemismoothStarDefs

/-- A set-valued mapping `Γ : E₁ → Set E₂` is cone-valued if for every `z ∈ dom Γ`, `Γ z` is
closed under nonnegative real scalar multiplication. -/
def IsConeValued {E₁ E₂ : Type*} [SMul ℝ E₂] (Γ : E₁ → Set E₂) : Prop :=
  ∀ z ∈ SetValuedMap.dom Γ, ∀ t : ℝ, 0 ≤ t → ∀ w ∈ Γ z, t • w ∈ Γ z

/-- Definitional formula for `IsConeValued`. -/
theorem isConeValued_def {E₁ E₂ : Type*} [SMul ℝ E₂] (Γ : E₁ → Set E₂) :
    IsConeValued Γ =
      ∀ z ∈ SetValuedMap.dom Γ, ∀ t : ℝ, 0 ≤ t → ∀ w ∈ Γ z, t • w ∈ Γ z := rfl

@[grind =]
theorem isConeValued_iff {E₁ E₂ : Type*} [SMul ℝ E₂] (Γ : E₁ → Set E₂) :
    IsConeValued Γ ↔
      ∀ z ∈ SetValuedMap.dom Γ, ∀ t : ℝ, 0 ≤ t → ∀ w ∈ Γ z, t • w ∈ Γ z := Iff.rfl

/-- `F` is semismooth* at `(xBar, yBar) ∈ graph F` if `(xBar, yBar) ∈ graph F` and for every
`ε > 0` there is `δ > 0` such that for all `(x, y) ∈ graph F ∩ B_δ(xBar, yBar)` and all
`(v*, u*)` in the limiting coderivative graph (`u* ∈ innerLimitingCoderivative F x y v*`),
`|⟪u*, x - xBar⟫ - ⟪v*, y - yBar⟫| ≤ ε ‖(x - xBar, y - yBar)‖₂ ‖(v*, u*)‖₂`. -/
def IsSemismoothStarAt {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (xBar : E₁) (yBar : E₂) : Prop :=
  (xBar, yBar) ∈ SetValuedMap.graph F ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y, (x, y) ∈ SetValuedMap.graph F ∩ Metric.ball (xBar, yBar) δ →
        ∀ vStar uStar, uStar ∈ innerLimitingCoderivative F x y vStar →
          |⟪uStar, x - xBar⟫_ℝ - ⟪vStar, y - yBar⟫_ℝ| ≤
            ε * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖ * ‖WithLp.toLp 2 (vStar, uStar)‖

/-- Definitional formula for `IsSemismoothStarAt`. -/
theorem isSemismoothStarAt_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (xBar : E₁) (yBar : E₂) :
    IsSemismoothStarAt F xBar yBar =
      ((xBar, yBar) ∈ SetValuedMap.graph F ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x y, (x, y) ∈ SetValuedMap.graph F ∩ Metric.ball (xBar, yBar) δ →
            ∀ vStar uStar, uStar ∈ innerLimitingCoderivative F x y vStar →
              |⟪uStar, x - xBar⟫_ℝ - ⟪vStar, y - yBar⟫_ℝ| ≤
                ε * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖ * ‖WithLp.toLp 2 (vStar, uStar)‖) := rfl

@[simp, grind =]
theorem isSemismoothStarAt_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (xBar : E₁) (yBar : E₂) :
    IsSemismoothStarAt F xBar yBar ↔
      (xBar, yBar) ∈ SetValuedMap.graph F ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x y, (x, y) ∈ SetValuedMap.graph F ∩ Metric.ball (xBar, yBar) δ →
            ∀ vStar uStar, uStar ∈ innerLimitingCoderivative F x y vStar →
              |⟪uStar, x - xBar⟫_ℝ - ⟪vStar, y - yBar⟫_ℝ| ≤
                ε * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖ * ‖WithLp.toLp 2 (vStar, uStar)‖ := Iff.rfl

/-- Relative `Γ`-semismoothness* at `(xBar, yBar) ∈ graph F`: `Γ` is cone-valued,
`graph F ∩ U ⊆ dom Γ` on some neighborhood `U` of `(xBar, yBar)`, and the semismooth* inequality
holds for all `(v*, u*) ∈ Γ(x, y)`. -/
def IsGammaSemismoothStarAt {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (Γ : E₁ × E₂ → Set (E₂ × E₁))
    (xBar : E₁) (yBar : E₂) : Prop :=
  (xBar, yBar) ∈ SetValuedMap.graph F ∧
    IsConeValued Γ ∧
    (∃ U ∈ 𝓝 (xBar, yBar), SetValuedMap.graph F ∩ U ⊆ SetValuedMap.dom Γ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y, (x, y) ∈ SetValuedMap.graph F ∩ Metric.ball (xBar, yBar) δ →
        ∀ vStar uStar, (vStar, uStar) ∈ Γ (x, y) →
          |⟪uStar, x - xBar⟫_ℝ - ⟪vStar, y - yBar⟫_ℝ| ≤
            ε * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖ * ‖WithLp.toLp 2 (vStar, uStar)‖

/-- Definitional formula for `IsGammaSemismoothStarAt`. -/
theorem isGammaSemismoothStarAt_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (Γ : E₁ × E₂ → Set (E₂ × E₁))
    (xBar : E₁) (yBar : E₂) :
    IsGammaSemismoothStarAt F Γ xBar yBar =
      ((xBar, yBar) ∈ SetValuedMap.graph F ∧
        IsConeValued Γ ∧
        (∃ U ∈ 𝓝 (xBar, yBar), SetValuedMap.graph F ∩ U ⊆ SetValuedMap.dom Γ) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x y, (x, y) ∈ SetValuedMap.graph F ∩ Metric.ball (xBar, yBar) δ →
            ∀ vStar uStar, (vStar, uStar) ∈ Γ (x, y) →
              |⟪uStar, x - xBar⟫_ℝ - ⟪vStar, y - yBar⟫_ℝ| ≤
                ε * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖ * ‖WithLp.toLp 2 (vStar, uStar)‖) := rfl

@[simp, grind =]
theorem isGammaSemismoothStarAt_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (Γ : E₁ × E₂ → Set (E₂ × E₁))
    (xBar : E₁) (yBar : E₂) :
    IsGammaSemismoothStarAt F Γ xBar yBar ↔
      (xBar, yBar) ∈ SetValuedMap.graph F ∧
        IsConeValued Γ ∧
        (∃ U ∈ 𝓝 (xBar, yBar), SetValuedMap.graph F ∩ U ⊆ SetValuedMap.dom Γ) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x y, (x, y) ∈ SetValuedMap.graph F ∩ Metric.ball (xBar, yBar) δ →
            ∀ vStar uStar, (vStar, uStar) ∈ Γ (x, y) →
              |⟪uStar, x - xBar⟫_ℝ - ⟪vStar, y - yBar⟫_ℝ| ≤
                ε * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖ * ‖WithLp.toLp 2 (vStar, uStar)‖ := Iff.rfl

/-- `F` is `Γ`-semismooth* around `(xBar, yBar)` if `F` is `Γ`-semismooth* at all graph points
in some neighborhood of `(xBar, yBar)`. -/
def IsGammaSemismoothStarAround {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (Γ : E₁ × E₂ → Set (E₂ × E₁))
    (xBar : E₁) (yBar : E₂) : Prop :=
  (xBar, yBar) ∈ SetValuedMap.graph F ∧
    ∃ U ∈ 𝓝 (xBar, yBar),
      ∀ x y, (x, y) ∈ SetValuedMap.graph F ∩ U → IsGammaSemismoothStarAt F Γ x y

/-- Definitional formula for `IsGammaSemismoothStarAround`. -/
theorem isGammaSemismoothStarAround_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (Γ : E₁ × E₂ → Set (E₂ × E₁))
    (xBar : E₁) (yBar : E₂) :
    IsGammaSemismoothStarAround F Γ xBar yBar =
      ((xBar, yBar) ∈ SetValuedMap.graph F ∧
        ∃ U ∈ 𝓝 (xBar, yBar),
          ∀ x y, (x, y) ∈ SetValuedMap.graph F ∩ U → IsGammaSemismoothStarAt F Γ x y) := rfl

@[simp, grind =]
theorem isGammaSemismoothStarAround_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (Γ : E₁ × E₂ → Set (E₂ × E₁))
    (xBar : E₁) (yBar : E₂) :
    IsGammaSemismoothStarAround F Γ xBar yBar ↔
      (xBar, yBar) ∈ SetValuedMap.graph F ∧
        ∃ U ∈ 𝓝 (xBar, yBar),
          ∀ x y, (x, y) ∈ SetValuedMap.graph F ∩ U → IsGammaSemismoothStarAt F Γ x y := Iff.rfl

/-- `IsGammaSemismoothStarAround F Γ xBar yBar` implies `IsGammaSemismoothStarAt F Γ xBar yBar`.
-/
theorem IsGammaSemismoothStarAround.isGammaSemismoothStarAt {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {F : E₁ → Set E₂} {Γ : E₁ × E₂ → Set (E₂ × E₁)}
    {xBar : E₁} {yBar : E₂}
    (h : IsGammaSemismoothStarAround F Γ xBar yBar) :
    IsGammaSemismoothStarAt F Γ xBar yBar := by
  obtain ⟨hxy, U, hU, hforall⟩ := h
  exact hforall xBar yBar ⟨hxy, mem_of_mem_nhds hU⟩

/-- Global `Γ`-semismoothness*: `F` is `Γ`-semismooth* at every point of `graph F`. -/
def IsGammaSemismoothStar {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (Γ : E₁ × E₂ → Set (E₂ × E₁)) : Prop :=
  ∀ x y, (x, y) ∈ SetValuedMap.graph F → IsGammaSemismoothStarAt F Γ x y

/-- Definitional formula for `IsGammaSemismoothStar`. -/
theorem isGammaSemismoothStar_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (Γ : E₁ × E₂ → Set (E₂ × E₁)) :
    IsGammaSemismoothStar F Γ =
      ∀ x y, (x, y) ∈ SetValuedMap.graph F → IsGammaSemismoothStarAt F Γ x y := rfl

@[simp, grind =]
theorem isGammaSemismoothStar_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → Set E₂) (Γ : E₁ × E₂ → Set (E₂ × E₁)) :
    IsGammaSemismoothStar F Γ ↔
      ∀ x y, (x, y) ∈ SetValuedMap.graph F → IsGammaSemismoothStarAt F Γ x y := Iff.rfl

end SemismoothStarDefs

/-! ### 2. SCD-Semismoothness* and Primal Characterizations -/

section SCDSemismoothStar

/-- Union of all adjoint SC derivative subspaces `(⋃ 𝒮* F)(x, y) ⊆ E m × E n`. -/
def unionAdjointSCDeriv {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  ⋃ LStar ∈ adjointSCDeriv F p.1 p.2, (LStar : Set _)

/-- Definitional formula for `unionAdjointSCDeriv`. -/
theorem unionAdjointSCDeriv_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    unionAdjointSCDeriv F p =
      ⋃ LStar ∈ adjointSCDeriv F p.1 p.2, (LStar : Set _) := rfl

@[simp, grind =]
theorem mem_unionAdjointSCDeriv_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    w ∈ unionAdjointSCDeriv F p ↔
      ∃ LStar ∈ adjointSCDeriv F p.1 p.2, w ∈ LStar := by
  rw [unionAdjointSCDeriv_def, mem_iUnion₂]
  exact ⟨fun ⟨L, hL, hw⟩ ↦ ⟨L, hL, hw⟩, fun ⟨L, hL, hw⟩ ↦ ⟨L, hL, hw⟩⟩

/-- `unionAdjointSCDeriv F` is always cone-valued. -/
@[simp]
theorem isConeValued_unionAdjointSCDeriv {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    IsConeValued (unionAdjointSCDeriv F) := by
  intro z _ t _ w hw
  rw [mem_unionAdjointSCDeriv_iff] at hw ⊢
  rcases hw with ⟨LStar, hLStar, hwL⟩
  exact ⟨LStar, hLStar, smul_mem_subspacePlane LStar t hwL⟩

/-- Effective domain membership `(x, y) ∈ dom (unionAdjointSCDeriv F)` is equivalent to
`(adjointSCDeriv F x y).Nonempty`. -/
@[grind =]
theorem mem_dom_unionAdjointSCDeriv_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (x, y) ∈ SetValuedMap.dom (unionAdjointSCDeriv F) ↔
      (adjointSCDeriv F x y).Nonempty := by
  rw [SetValuedMap.mem_dom_iff]
  constructor
  · rintro ⟨w, hw⟩
    rw [mem_unionAdjointSCDeriv_iff] at hw
    exact ⟨hw.choose, hw.choose_spec.1⟩
  · rintro ⟨LStar, hLStar⟩
    exact ⟨(0, 0), (mem_unionAdjointSCDeriv_iff F (x, y) (0, 0)).2
      ⟨LStar, hLStar, zero_mem_subspacePlane LStar⟩⟩

/-- `F` is SCD-semismooth* at `(xBar, yBar) ∈ graph F` if `F` is `(⋃ 𝒮* F)`-semismooth* at
`(xBar, yBar)`. -/
def IsSCDSemismoothStarAt {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsGammaSemismoothStarAt F (unionAdjointSCDeriv F) xBar yBar

/-- Definitional formula for `IsSCDSemismoothStarAt`. -/
theorem isSCDSemismoothStarAt_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsSCDSemismoothStarAt F xBar yBar =
      IsGammaSemismoothStarAt F (unionAdjointSCDeriv F) xBar yBar := rfl

@[simp, grind =]
theorem isSCDSemismoothStarAt_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsSCDSemismoothStarAt F xBar yBar ↔
      IsGammaSemismoothStarAt F (unionAdjointSCDeriv F) xBar yBar := Iff.rfl

/-- `F` is SCD-semismooth* around `(xBar, yBar)` if `F` is `(⋃ 𝒮* F)`-semismooth* around
`(xBar, yBar)`. -/
def IsSCDSemismoothStarAround {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsGammaSemismoothStarAround F (unionAdjointSCDeriv F) xBar yBar

/-- Definitional formula for `IsSCDSemismoothStarAround`. -/
theorem isSCDSemismoothStarAround_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsSCDSemismoothStarAround F xBar yBar =
      IsGammaSemismoothStarAround F (unionAdjointSCDeriv F) xBar yBar := rfl

@[simp, grind =]
theorem isSCDSemismoothStarAround_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsSCDSemismoothStarAround F xBar yBar ↔
      IsGammaSemismoothStarAround F (unionAdjointSCDeriv F) xBar yBar := Iff.rfl

/-- `F` is an SCD-semismooth* mapping if `F` is `(⋃ 𝒮* F)`-semismooth* at every point of
`graph F`. -/
def IsSCDSemismoothStar {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsGammaSemismoothStar F (unionAdjointSCDeriv F)

/-- Definitional formula for `IsSCDSemismoothStar`. -/
theorem isSCDSemismoothStar_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    IsSCDSemismoothStar F = IsGammaSemismoothStar F (unionAdjointSCDeriv F) := rfl

@[simp, grind =]
theorem isSCDSemismoothStar_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    IsSCDSemismoothStar F ↔ IsGammaSemismoothStar F (unionAdjointSCDeriv F) := Iff.rfl

/-- `IsSCDSemismoothStarAround F xBar yBar` implies `IsSCDSemismoothStarAt F xBar yBar`. -/
theorem IsSCDSemismoothStarAround.isSCDSemismoothStarAt {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin m)}
    (h : IsSCDSemismoothStarAround F xBar yBar) :
    IsSCDSemismoothStarAt F xBar yBar :=
  IsGammaSemismoothStarAround.isGammaSemismoothStarAt h

/-- Every mapping `F` that is SCD-semismooth* at `(xBar, yBar)` has the SCD property around
`(xBar, yBar)`. -/
theorem IsSCDSemismoothStarAt.hasSCDPropertyAround {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin m)}
    (h : IsSCDSemismoothStarAt F xBar yBar) :
    HasSCDPropertyAround F xBar yBar := by
  rw [isSCDSemismoothStarAt_iff, isGammaSemismoothStarAt_iff] at h
  rcases h with ⟨hxy, _, ⟨U, hU, hdom⟩, _⟩
  refine ⟨hxy, U, hU, fun x y hmem ↦ ⟨hmem.1, ?_⟩⟩
  have h1 := hdom hmem
  rwa [mem_dom_unionAdjointSCDeriv_iff] at h1

/-- Every mapping `F` that is semismooth* at `(xBar, yBar)` and has the SCD property around
`(xBar, yBar)` is SCD-semismooth* at `(xBar, yBar)`. -/
theorem IsSemismoothStarAt.isSCDSemismoothStarAt {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin m)}
    (hss : IsSemismoothStarAt F xBar yBar) (hscd : HasSCDPropertyAround F xBar yBar) :
    IsSCDSemismoothStarAt F xBar yBar := by
  rw [isSemismoothStarAt_iff] at hss
  rw [hasSCDPropertyAround_iff] at hscd
  rw [isSCDSemismoothStarAt_iff, isGammaSemismoothStarAt_iff]
  refine ⟨hss.1, isConeValued_unionAdjointSCDeriv F, ?_, ?_⟩
  · obtain ⟨_, U, hU, hforall⟩ := hscd
    refine ⟨U, hU, fun p hp ↦ ?_⟩
    rw [mem_dom_unionAdjointSCDeriv_iff]
    exact (hforall p.1 p.2 hp).2
  · intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hss.2 ε hε
    refine ⟨δ, hδ, fun x y hxy vStar uStar hw ↦ ?_⟩
    rw [mem_unionAdjointSCDeriv_iff] at hw
    rcases hw with ⟨LStar, hLStar, hmemL⟩
    exact hbound x y hxy vStar uStar
      (adjointSCDeriv_subset_innerLimitingCoderivative hLStar vStar uStar hmemL)

/-- Primal projection-distance characterization of `IsSCDSemismoothStarAt`:
`IsSCDSemismoothStarAt F xBar yBar` holds iff `HasSCDPropertyAround F xBar yBar` and for every
`ε > 0` there exists `δ > 0` such that `dist((x - xBar, y - yBar), L) ≤ ε ‖(x - xBar, y - yBar)‖₂`
for every `(x, y) ∈ graph F ∩ B_δ(xBar, yBar)` and every `L ∈ 𝒮 F(x, y)`. -/
theorem isSCDSemismoothStarAt_iff_primal_infDist {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsSCDSemismoothStarAt F xBar yBar ↔
      HasSCDPropertyAround F xBar yBar ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x y, (x, y) ∈ SetValuedMap.graph F ∩ Metric.ball (xBar, yBar) δ →
            ∀ L ∈ primalSCDeriv F x y,
              Metric.infDist (WithLp.toLp 2 (x - xBar, y - yBar)) (toEuclideanL2 L : Set _) ≤
                ε * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖ := by
  constructor
  · intro h
    refine ⟨h.hasSCDPropertyAround, ?_⟩
    rw [isSCDSemismoothStarAt_iff, isGammaSemismoothStarAt_iff] at h
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := h.2.2.2 ε hε
    refine ⟨δ, hδ, fun x y hxy L hL ↦ ?_⟩
    rw [infDist_toEuclideanL2_le_iff_forall_adjointSubspace L (x - xBar) (y - yBar) hε.le]
    intro vStar uStar hmem
    have hLStar : adjointSubspace L ∈ adjointSCDeriv F x y := by
      rw [mem_adjointSCDeriv_iff, adjointSubspace_adjointSubspace]
      exact hL
    exact hbound x y hxy vStar uStar
      ((mem_unionAdjointSCDeriv_iff F (x, y) (vStar, uStar)).2 ⟨adjointSubspace L, hLStar, hmem⟩)
  · rintro ⟨hscd, hinf⟩
    have hscd' := hscd
    rw [hasSCDPropertyAround_iff] at hscd'
    rw [isSCDSemismoothStarAt_iff, isGammaSemismoothStarAt_iff]
    refine ⟨hscd'.1, isConeValued_unionAdjointSCDeriv F, ?_, ?_⟩
    · obtain ⟨_, U, hU, hforall⟩ := hscd'
      refine ⟨U, hU, fun p hp ↦ ?_⟩
      rw [mem_dom_unionAdjointSCDeriv_iff]
      exact (hforall p.1 p.2 hp).2
    · intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hinf ε hε
      refine ⟨δ, hδ, fun x y hxy vStar uStar hw ↦ ?_⟩
      rw [mem_unionAdjointSCDeriv_iff] at hw
      rcases hw with ⟨LStar, hLStar, hmem⟩
      have hL : adjointSubspace LStar ∈ primalSCDeriv F x y :=
        (mem_adjointSCDeriv_iff F x y LStar).1 hLStar
      have hle := hbound x y hxy (adjointSubspace LStar) hL
      rw [infDist_toEuclideanL2_le_iff_forall_adjointSubspace (adjointSubspace LStar)
        (x - xBar) (y - yBar) hε.le, adjointSubspace_adjointSubspace] at hle
      exact hle vStar uStar hmem

/-- Primal relative semismoothness* quotient
`sup_{L ∈ 𝒮 F(x, y)} dist((x - xBar, y - yBar), L) / ‖(x - xBar, y - yBar)‖₂`. -/
def scdSemismoothQuotient {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun L : SubspacePlane n m ↦
    Metric.infDist (WithLp.toLp 2 (p.1 - xBar, p.2 - yBar)) (toEuclideanL2 L : Set _) /
      ‖WithLp.toLp 2 (p.1 - xBar, p.2 - yBar)‖) '' primalSCDeriv F p.1 p.2)

/-- Definitional formula for `scdSemismoothQuotient`. -/
theorem scdSemismoothQuotient_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    scdSemismoothQuotient F xBar yBar p =
      sSup ((fun L : SubspacePlane n m ↦
        Metric.infDist (WithLp.toLp 2 (p.1 - xBar, p.2 - yBar)) (toEuclideanL2 L : Set _) /
          ‖WithLp.toLp 2 (p.1 - xBar, p.2 - yBar)‖) '' primalSCDeriv F p.1 p.2) := rfl

/-- `scdSemismoothQuotient F xBar yBar p` is always nonnegative. -/
theorem scdSemismoothQuotient_nonneg {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    0 ≤ scdSemismoothQuotient F xBar yBar p := by
  rw [scdSemismoothQuotient_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨L, _, rfl⟩
  exact div_nonneg Metric.infDist_nonneg (norm_nonneg _)

/-- Every term in `scdSemismoothQuotient` is at most `1`. -/
private lemma infDist_div_norm_le_one {n m : ℕ}
    (L : SubspacePlane n m) (dx : EuclideanSpace ℝ (Fin n)) (dy : EuclideanSpace ℝ (Fin m)) :
    Metric.infDist (WithLp.toLp 2 (dx, dy)) (toEuclideanL2 L : Set _) /
      ‖WithLp.toLp 2 (dx, dy)‖ ≤ 1 := by
  let z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (dx, dy)
  by_cases hz : ‖z‖ = 0
  · simp [z, hz]
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    rw [infDist_toEuclideanL2_eq_norm_orthogonal_starProjection]
    exact (div_le_one hz_pos).2 (norm_orthogonal_starProjection_le (toEuclideanL2 L) z)

/-- `scdSemismoothQuotient F xBar yBar p` is always at most `1`. -/
theorem scdSemismoothQuotient_le_one {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    scdSemismoothQuotient F xBar yBar p ≤ 1 := by
  rw [scdSemismoothQuotient_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨L, _, hEq⟩
  subst hEq
  exact infDist_div_norm_le_one L _ _

private lemma scdSemismoothQuotient_le_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m))
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hp_ne : p ≠ (xBar, yBar)) (hp_scd : (primalSCDeriv F p.1 p.2).Nonempty)
    {ε : ℝ} :
    scdSemismoothQuotient F xBar yBar p ≤ ε ↔
      ∀ L ∈ primalSCDeriv F p.1 p.2,
        Metric.infDist (WithLp.toLp 2 (p.1 - xBar, p.2 - yBar)) (toEuclideanL2 L : Set _) ≤
          ε * ‖WithLp.toLp 2 (p.1 - xBar, p.2 - yBar)‖ := by
  let z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (p.1 - xBar, p.2 - yBar)
  have hz_pos : 0 < ‖z‖ := by
    refine norm_pos_iff.2 fun hz0 ↦ hp_ne ?_
    have h1 : p.1 - xBar = 0 := congrArg WithLp.fst hz0
    have h2 : p.2 - yBar = 0 := congrArg WithLp.snd hz0
    ext i
    · exact sub_eq_zero.1 (congr_fun (congrArg WithLp.ofLp h1) i)
    · exact sub_eq_zero.1 (congr_fun (congrArg WithLp.ofLp h2) i)
  have hbdd : BddAbove ((fun L : SubspacePlane n m ↦
      Metric.infDist z (toEuclideanL2 L : Set _) / ‖z‖) '' primalSCDeriv F p.1 p.2) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨L, _, hEq⟩
    subst hEq
    exact infDist_div_norm_le_one L (p.1 - xBar) (p.2 - yBar)
  rw [scdSemismoothQuotient_def]
  constructor
  · intro hsup L hL
    have hle : Metric.infDist z (toEuclideanL2 L : Set _) / ‖z‖ ≤ ε :=
      (le_csSup hbdd (mem_image_of_mem _ hL)).trans hsup
    exact (div_le_iff₀ hz_pos).1 hle
  · intro hforall
    refine csSup_le (hp_scd.image _) ?_
    rintro _ ⟨L, hL, hEq⟩
    subst hEq
    exact (div_le_iff₀ hz_pos).2 (hforall L hL)

/-- Limit characterization of `IsSCDSemismoothStarAt`:
`IsSCDSemismoothStarAt F xBar yBar` holds iff `HasSCDPropertyAround F xBar yBar` and
`scdSemismoothQuotient F xBar yBar` tends to `0` along `𝓝[graph F \ {(xBar, yBar)}] (xBar, yBar)`.
-/
theorem isSCDSemismoothStarAt_iff_tendsto {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsSCDSemismoothStarAt F xBar yBar ↔
      HasSCDPropertyAround F xBar yBar ∧
        Tendsto (scdSemismoothQuotient F xBar yBar)
          (𝓝[SetValuedMap.graph F \ {(xBar, yBar)}] (xBar, yBar)) (𝓝 0) := by
  rw [isSCDSemismoothStarAt_iff_primal_infDist]
  refine and_congr_right fun hscd ↦ ?_
  obtain ⟨_, U, hU, hforall⟩ := (hasSCDPropertyAround_iff F xBar yBar).1 hscd
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 hU
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro hinf ε hε
    obtain ⟨δ, hδ, hbound⟩ := hinf (ε / 2) (half_pos hε)
    refine ⟨min δ r₀, lt_min hδ hr₀, fun p hp_mem hp_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (scdSemismoothQuotient_nonneg F xBar yBar p)]
    have hp_scd : (primalSCDeriv F p.1 p.2).Nonempty :=
      (hasSCDPropertyAt_iff_nonempty_primalSCDeriv F p.1 p.2).1
        (hforall p.1 p.2 ⟨hp_mem.1, hball₀ (hp_dist.trans_le (min_le_right _ _))⟩) |>.2
    have hq_le : scdSemismoothQuotient F xBar yBar p ≤ ε / 2 :=
      (scdSemismoothQuotient_le_iff F xBar yBar hp_mem.2 hp_scd).2
        (hbound p.1 p.2 ⟨hp_mem.1, hp_dist.trans_le (min_le_left _ _)⟩)
    linarith
  · intro htend ε hε
    obtain ⟨δ, hδ, hball⟩ := htend ε hε
    refine ⟨min δ r₀, lt_min hδ hr₀, fun x y ⟨hxy, hdist⟩ L hL ↦ ?_⟩
    by_cases heq : (x, y) = (xBar, yBar)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
      have h0 : WithLp.toLp 2 ((x - x, y - y) :
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) = 0 := by
        rw [sub_self, sub_self]
        rfl
      rw [h0, norm_zero, mul_zero]
      exact le_of_eq
        ((Submodule.isClosed_of_finiteDimensional (toEuclideanL2 L)).mem_iff_infDist_zero
          ⟨0, (toEuclideanL2 L).zero_mem⟩ |>.1 (toEuclideanL2 L).zero_mem)
    · have hp_scd : (primalSCDeriv F x y).Nonempty :=
        (hasSCDPropertyAt_iff_nonempty_primalSCDeriv F x y).1
          (hforall x y ⟨hxy, hball₀ (Metric.mem_ball.2
            ((Metric.mem_ball.1 hdist).trans_le (min_le_right _ _)))⟩) |>.2
      have h1 := hball ⟨hxy, heq⟩ ((Metric.mem_ball.1 hdist).trans_le (min_le_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (scdSemismoothQuotient_nonneg F xBar yBar (x, y))]
        at h1
      exact (scdSemismoothQuotient_le_iff F xBar yBar heq hp_scd).1 h1.le L hL

/-- `limsup` characterization of `IsSCDSemismoothStarAt`:
`IsSCDSemoothStarAt F xBar yBar` holds iff `HasSCDPropertyAround F xBar yBar` and
`Filter.limsup (scdSemismoothQuotient F xBar yBar) (𝓝[graph F \ {(xBar, yBar)}] (xBar, yBar)) = 0`.
-/
theorem isSCDSemismoothStarAt_iff_limsup_eq_zero {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsSCDSemismoothStarAt F xBar yBar ↔
      HasSCDPropertyAround F xBar yBar ∧
        Filter.limsup (scdSemismoothQuotient F xBar yBar)
          (𝓝[SetValuedMap.graph F \ {(xBar, yBar)}] (xBar, yBar)) = 0 := by
  rw [isSCDSemismoothStarAt_iff_tendsto]
  refine and_congr_right fun _ ↦ ?_
  let l := 𝓝[SetValuedMap.graph F \ {(xBar, yBar)}] (xBar, yBar)
  have hbd : Filter.IsBoundedUnder (· ≤ ·) l (scdSemismoothQuotient F xBar yBar) :=
    ⟨1, Filter.eventually_map.2 (Eventually.of_forall (scdSemismoothQuotient_le_one F xBar yBar))⟩
  constructor
  · intro htend
    by_cases hl : l.NeBot
    · exact htend.limsup_eq
    · rw [not_neBot] at hl
      change Filter.limsup (scdSemismoothQuotient F xBar yBar) l = 0
      rw [hl, Filter.limsup_eq]
      simp
  · intro hlim
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlt : ∀ᶠ p in l, scdSemismoothQuotient F xBar yBar p < ε :=
      eventually_lt_of_limsup_lt (by rw [hlim]; exact hε) hbd
    exact hlt.mono fun p hp ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (scdSemismoothQuotient_nonneg F xBar yBar p)]
      exact hp

/-- Sequential characterization of `IsSCDSemismoothStarAt`:
`IsSCDSemismoothStarAt F xBar yBar` holds iff `HasSCDPropertyAround F xBar yBar` and for every
sequence `(x_k, y_k) → (xBar, yBar)` in `graph F \ {(xBar, yBar)}` and every selection
`L_k ∈ 𝒮 F(x_k, y_k)`, `dist((x_k - xBar, y_k - yBar), L_k) / ‖(x_k - xBar, y_k - yBar)‖₂ → 0`.
-/
theorem isSCDSemismoothStarAt_iff_seq {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsSCDSemismoothStarAt F xBar yBar ↔
      HasSCDPropertyAround F xBar yBar ∧
        ∀ (p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
          (L : ℕ → SubspacePlane n m),
          (∀ k, p k ∈ SetValuedMap.graph F \ {(xBar, yBar)}) →
          Tendsto p atTop (𝓝 (xBar, yBar)) →
          (∀ k, L k ∈ primalSCDeriv F (p k).1 (p k).2) →
          Tendsto (fun k ↦
            Metric.infDist (WithLp.toLp 2 ((p k).1 - xBar, (p k).2 - yBar))
              (toEuclideanL2 (L k) : Set _) /
              ‖WithLp.toLp 2 ((p k).1 - xBar, (p k).2 - yBar)‖) atTop (𝓝 0) := by
  rw [isSCDSemismoothStarAt_iff_tendsto]
  refine and_congr_right fun hscd ↦ ?_
  obtain ⟨_, U, hU, hforall⟩ := (hasSCDPropertyAround_iff F xBar yBar).1 hscd
  constructor
  · intro htend p L hp_mem hp_lim hL_mem
    have htend_p : Tendsto (scdSemismoothQuotient F xBar yBar ∘ p) atTop (𝓝 0) :=
      htend.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim
        (Eventually.of_forall hp_mem))
    refine squeeze_zero (fun k ↦ div_nonneg Metric.infDist_nonneg (norm_nonneg _)) (fun k ↦ ?_)
      htend_p
    have hbdd : BddAbove ((fun M : SubspacePlane n m ↦
        Metric.infDist (WithLp.toLp 2 ((p k).1 - xBar, (p k).2 - yBar)) (toEuclideanL2 M : Set _) /
          ‖WithLp.toLp 2 ((p k).1 - xBar, (p k).2 - yBar)‖) ''
        primalSCDeriv F (p k).1 (p k).2) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨M, _, hEq⟩
      subst hEq
      exact infDist_div_norm_le_one M _ _
    exact le_csSup hbdd (mem_image_of_mem _ (hL_mem k))
  · intro hseq
    rw [tendsto_nhdsWithin_zero_iff_seq]
    intro p hp_lim hp_mem
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hstep : ∀ N : ℕ, ∃ m : ℕ,
        N < m ∧ ε ≤ dist (scdSemismoothQuotient F xBar yBar (p m)) 0 := by
      intro N
      obtain ⟨m, hm, hle⟩ := hnot (N + 1)
      exact ⟨m, Nat.lt_of_succ_le hm, hle⟩
    let φ : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ acc ↦ (hstep acc).choose)
    have hφ_strict : StrictMono φ :=
      strictMono_nat_of_lt_succ fun k ↦ (hstep (φ k)).choose_spec.1
    have hφ_gt : ∀ k : ℕ, ε ≤ dist (scdSemismoothQuotient F xBar yBar (p (φ k))) 0 :=
      fun k ↦ Nat.casesOn k (hstep 0).choose_spec.2 (fun k ↦ (hstep (φ k)).choose_spec.2)
    have hp_ev : ∀ᶠ k in atTop, p (φ k) ∈ U :=
      (hp_lim.comp hφ_strict.tendsto_atTop).eventually hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 hp_ev
    have hex : ∀ k : ℕ, ∃ L ∈ primalSCDeriv F (p (φ (k + N))).1 (p (φ (k + N))).2,
        ε / 2 < Metric.infDist (WithLp.toLp 2 ((p (φ (k + N))).1 - xBar,
          (p (φ (k + N))).2 - yBar)) (toEuclideanL2 L : Set _) /
          ‖WithLp.toLp 2 ((p (φ (k + N))).1 - xBar, (p (φ (k + N))).2 - yBar)‖ := by
      intro k
      let q := p (φ (k + N))
      have hq_scd : (primalSCDeriv F q.1 q.2).Nonempty :=
        (hasSCDPropertyAt_iff_nonempty_primalSCDeriv F q.1 q.2).1
          (hforall q.1 q.2 ⟨(hp_mem _).1, hN (k + N) (Nat.le_add_left N k)⟩) |>.2
      have hq_gt : ε ≤ scdSemismoothQuotient F xBar yBar q := by
        have h1 := hφ_gt (k + N)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (scdSemismoothQuotient_nonneg F xBar yBar q)]
          at h1
        exact h1
      have hlt_sup : ε / 2 < scdSemismoothQuotient F xBar yBar q := by linarith
      obtain ⟨y, ⟨L, hL, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hq_scd.image _) hlt_sup
      exact ⟨L, hL, hy⟩
    choose L hL_mem hL_gt using hex
    have hlim0 := hseq (fun k ↦ p (φ (k + N))) L
      (fun k ↦ hp_mem (φ (k + N)))
      ((hp_lim.comp hφ_strict.tendsto_atTop).comp (tendsto_add_atTop_nat N))
      hL_mem
    have hle0 : ε / 2 ≤ 0 :=
      ge_of_tendsto hlim0 (Eventually.of_forall fun k ↦ (hL_gt k).le)
    linarith

end SCDSemismoothStar

/-! ### 3. Smooth and Graphically Lipschitzian SCD-Semismoothness* Criteria -/

section SCDSemismoothStarCriteria

private lemma infDist_rangeGraphSubspace_le {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (dx : EuclideanSpace ℝ (Fin n)) (dy : EuclideanSpace ℝ (Fin m)) :
    Metric.infDist (WithLp.toLp 2 (dx, dy)) (toEuclideanL2 (rangeGraphSubspace A) : Set _) ≤
      ‖dy - A dx‖ := by
  let z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (dx, dy)
  let q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (dx, A dx)
  have hq_mem : q ∈ (toEuclideanL2 (rangeGraphSubspace A) : Set _) := by
    rw [SetLike.mem_coe, ← mem_toProductSubspace_iff, ← mem_subspacePlane_iff,
      mem_rangeGraphSubspace_iff]
  have hdiff : z - q = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), dy - A dx) := by
    change WithLp.toLp 2 (dx - dx, dy - A dx) = _
    rw [sub_self]
  have hnorm : ‖z - q‖ = ‖dy - A dx‖ := by
    rw [hdiff, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 + ‖dy - A dx‖ ^ 2 = ‖dy - A dx‖ ^ 2
    rw [norm_zero, zero_pow two_ne_zero, zero_add]
  have hproj0 : (toEuclideanL2 (rangeGraphSubspace A))ᗮ.starProjection q = 0 := by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.2 hq_mem, sub_self]
  have hsub : (toEuclideanL2 (rangeGraphSubspace A))ᗮ.starProjection z =
      (toEuclideanL2 (rangeGraphSubspace A))ᗮ.starProjection (z - q) := by
    rw [map_sub, hproj0, sub_zero]
  rw [infDist_toEuclideanL2_eq_norm_orthogonal_starProjection, hsub, ← hnorm]
  exact norm_orthogonal_starProjection_le (toEuclideanL2 (rangeGraphSubspace A)) (z - q)

/-- Every single-valued mapping `f` that is `C¹` at `xBar` is SCD-semismooth* at `(xBar, f xBar)`.
-/
theorem isSCDSemismoothStarAt_singleton_of_contDiffAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 1 f xBar) :
    IsSCDSemismoothStarAt (fun z ↦ {f z}) xBar (f xBar) := by
  obtain ⟨K, r₀, hr₀, hLip⟩ := exists_ball_lipschitzOnWith_of_contDiffAt hf
  have hscd : HasSCDPropertyAround (fun z ↦ {f z}) xBar (f xBar) :=
    hasSCDPropertyAround_of_lipschitzOnWith Metric.isOpen_ball (Metric.mem_ball_self hr₀) hLip
  have hhas : HasFDerivAt f (fderiv ℝ f xBar) xBar :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hcont_df : ContinuousAt (fderiv ℝ f) xBar := hf.continuousAt_fderiv one_ne_zero
  rw [isSCDSemismoothStarAt_iff_primal_infDist]
  refine ⟨hscd, fun ε hε ↦ ?_⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := exists_ball_hasFDerivAt_sub_le hhas (half_pos hε)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1 hcont_df (ε / 2) (half_pos hε)
  refine ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂), fun x y ⟨hxy, hdist⟩ L hL ↦ ?_⟩
  change y = f x at hxy
  subst hxy
  have hx_dist : dist x xBar < min r₀ (min r₁ r₂) :=
    (le_max_left (dist x xBar) (dist (f x) (f xBar))).trans_lt (Metric.mem_ball.1 hdist)
  have hx_r₀ : x ∈ Metric.ball xBar r₀ :=
    Metric.mem_ball.2 (hx_dist.trans_le (min_le_left _ _))
  have hx_r₁ : x ∈ Metric.ball xBar r₁ :=
    Metric.mem_ball.2 (hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hx_r₂ : x ∈ Metric.ball xBar r₂ :=
    Metric.mem_ball.2 (hx_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hLip_x : LocallyLipschitzAt f x :=
    hLip.locallyLipschitzAt (Metric.isOpen_ball.mem_nhds hx_r₀)
  rw [primalSCDeriv_singleton_eq_of_locallyLipschitzAt hLip_x] at hL
  rcases hL with ⟨A, ⟨u, hu_lim, _, hAu_lim⟩, rfl⟩
  have hA_norm : ‖fderiv ℝ f xBar - A‖ ≤ ε / 2 := by
    have hnorm_lim : Tendsto (fun k ↦ ‖fderiv ℝ f xBar - fderiv ℝ f (u k)‖)
        atTop (𝓝 ‖fderiv ℝ f xBar - A‖) :=
      (tendsto_const_nhds.sub hAu_lim).norm
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hu_lim.eventually (Metric.ball_mem_nhds x (sub_pos.2 (Metric.mem_ball.1 hx_r₂))))
    refine le_of_tendsto hnorm_lim (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩)
    have huk_r₂ : dist (u k) xBar < r₂ := by
      linarith [dist_triangle (u k) x xBar, Metric.mem_ball.1 (hN k hk)]
    rw [← dist_eq_norm, dist_comm]
    exact (hball₂ huk_r₂).le
  have herr1 : ‖f x - f xBar - fderiv ℝ f xBar (x - xBar)‖ ≤ (ε / 2) * ‖x - xBar‖ :=
    hball₁ x hx_r₁
  have herr2 : ‖(fderiv ℝ f xBar - A) (x - xBar)‖ ≤ (ε / 2) * ‖x - xBar‖ :=
    calc ‖(fderiv ℝ f xBar - A) (x - xBar)‖
        ≤ ‖fderiv ℝ f xBar - A‖ * ‖x - xBar‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε / 2) * ‖x - xBar‖ := mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _)
  have herr : ‖f x - f xBar - A (x - xBar)‖ ≤ ε * ‖x - xBar‖ := by
    have hdecomp : f x - f xBar - A (x - xBar) =
        (f x - f xBar - fderiv ℝ f xBar (x - xBar)) + (fderiv ℝ f xBar - A) (x - xBar) := by
      simp only [sub_apply]
      abel
    rw [hdecomp]
    calc ‖(f x - f xBar - fderiv ℝ f xBar (x - xBar)) + (fderiv ℝ f xBar - A) (x - xBar)‖
        ≤ ‖f x - f xBar - fderiv ℝ f xBar (x - xBar)‖ +
            ‖(fderiv ℝ f xBar - A) (x - xBar)‖ := norm_add_le _ _
      _ ≤ (ε / 2) * ‖x - xBar‖ + (ε / 2) * ‖x - xBar‖ := add_le_add herr1 herr2
      _ = ε * ‖x - xBar‖ := by ring
  calc Metric.infDist (WithLp.toLp 2 (x - xBar, f x - f xBar))
          (toEuclideanL2 (rangeGraphSubspace A) : Set _)
      ≤ ‖f x - f xBar - A (x - xBar)‖ :=
        infDist_rangeGraphSubspace_le A (x - xBar) (f x - f xBar)
    _ ≤ ε * ‖x - xBar‖ := herr
    _ ≤ ε * ‖WithLp.toLp 2 (x - xBar, f x - f xBar)‖ := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        exact (le_max_left ‖x - xBar‖ ‖f x - f xBar‖).trans
          (norm_le_norm_withLp_prod (x - xBar) (f x - f xBar))

/-- Graphically Lipschitzian transfer of SCD-semismoothness*: if `F` is graphically Lipschitzian
at `(xBar, yBar)` via `(Φ, U, K, f)` and `f` is semismooth with respect to `bouligandJacobian f`
at `uBar = (Φ (xBar, yBar)).1`, then `F` is SCD-semismooth* at `(xBar, yBar)`. -/
theorem isSCDSemismoothStarAt_of_isGraphicallyLipschitzianAt {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin m)}
    (Φ : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hp : (xBar, yBar) ∈ Φ.source)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦinv : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hLip : LipschitzOnWith K f U)
    (hxy : (xBar, yBar) ∈ SetValuedMap.graph F)
    (himg : Φ '' (SetValuedMap.graph F ∩ Φ.source) =
      SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ))
    (hf_ss : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ Metric.ball (Φ (xBar, yBar)).1 δ, ∀ A ∈ bouligandJacobian f u,
        ‖f u - f (Φ (xBar, yBar)).1 - A (u - (Φ (xBar, yBar)).1)‖ ≤
          ε * ‖u - (Φ (xBar, yBar)).1‖) :
    IsSCDSemismoothStarAt F xBar yBar := by
  have hscd : HasSCDPropertyAround F xBar yBar :=
    hasSCDPropertyAround_of_isGraphicallyLipschitzianAt
      ⟨hxy, Φ, U, K, f, hp, hΦ, hΦinv, hU, hLip, himg⟩
  let uBar := (Φ (xBar, yBar)).1
  have hqBar_mem : Φ (xBar, yBar) ∈ SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ) := by
    rw [← himg]
    exact ⟨(xBar, yBar), ⟨hxy, hp⟩, rfl⟩
  rcases hqBar_mem with ⟨hqBar_graph, huBarU, _⟩
  have hqBar_eq : Φ (xBar, yBar) = (uBar, f uBar) := Prod.ext rfl hqBar_graph
  let DΦ := c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv (xBar, yBar) hp
  obtain ⟨LΦ, rΦ, hrΦ, hLipΦ⟩ :=
    exists_ball_lipschitzOnWith_of_contDiffAt (hΦ.contDiffAt (Φ.open_source.mem_nhds hp))
  have hΦ_cont : ContinuousAt Φ (xBar, yBar) :=
    Φ.continuousOn.continuousAt (Φ.open_source.mem_nhds hp)
  have hΦinv_has : HasFDerivAt Φ.symm DΦ.symm.toContinuousLinearMap (Φ (xBar, yBar)) :=
    ((hΦinv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hp))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hΦinv_df_cont : ContinuousAt (fderiv ℝ Φ.symm) (Φ (xBar, yBar)) :=
    (hΦinv.continuousOn_fderiv_of_isOpen Φ.open_target le_rfl).continuousAt
      (Φ.open_target.mem_nhds (Φ.map_source hp))
  rw [isSCDSemismoothStarAt_iff_primal_infDist]
  refine ⟨hscd, fun ε hε ↦ ?_⟩
  let C₁ : ℝ := (LΦ : ℝ) + 1
  have hC₁ : 0 < C₁ := by positivity
  let C₂ : ℝ := ‖DΦ.symm.toContinuousLinearMap‖ + 1
  have hC₂ : 0 < C₂ := by positivity
  let C_tot : ℝ := 2 * (C₁ * (1 + (K : ℝ)) + C₁ * (1 + (K : ℝ)) + C₂ * C₁)
  have hC_tot : 0 < C_tot := by positivity
  let η : ℝ := ε / C_tot
  have hη : 0 < η := div_pos hε hC_tot
  obtain ⟨δ_f, hδ_f, hball_f⟩ := hf_ss η hη
  obtain ⟨δ_symm, hδ_symm, hball_symm⟩ := exists_ball_hasFDerivAt_sub_le hΦinv_has hη
  obtain ⟨δ_df, hδ_df, hball_df⟩ :=
    Metric.continuousAt_iff.1 hΦinv_df_cont (min 1 η) (lt_min one_pos hη)
  have hnhds_p : Φ.source ∩ Metric.ball (xBar, yBar) rΦ ∈ 𝓝 (xBar, yBar) :=
    inter_mem (Φ.open_source.mem_nhds hp) (Metric.ball_mem_nhds (xBar, yBar) hrΦ)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hnhds_p
  have hnhds_q : U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin m))) ∩
      (Metric.ball (Φ (xBar, yBar)) δ_symm ∩ Metric.ball (Φ (xBar, yBar)) δ_df) ∈
      𝓝 (Φ (xBar, yBar)) :=
    inter_mem ((hU.prod isOpen_univ).mem_nhds ⟨huBarU, mem_univ _⟩)
      (inter_mem (Metric.ball_mem_nhds _ hδ_symm) (Metric.ball_mem_nhds _ hδ_df))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1
    ((hΦ_cont.tendsto.eventually hnhds_q).and
      (Metric.ball_mem_nhds (xBar, yBar) (div_pos hδ_f hC₁)))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x y ⟨hxy_F, hdist_p⟩ L hL ↦ ?_⟩
  have hp_r₁ : (x, y) ∈ Metric.ball (xBar, yBar) r₁ :=
    Metric.mem_ball.2 ((Metric.mem_ball.1 hdist_p).trans_le (min_le_left _ _))
  have hp_r₂ : (x, y) ∈ Metric.ball (xBar, yBar) r₂ :=
    Metric.mem_ball.2 ((Metric.mem_ball.1 hdist_p).trans_le (min_le_right _ _))
  rcases hball₁ hp_r₁ with ⟨hp_src, hp_VΦ⟩
  rcases hball₂ hp_r₂ with ⟨⟨⟨huU, _⟩, hq_symm, hq_df⟩, hp_df⟩
  have hq_mem : Φ (x, y) ∈ SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ) := by
    rw [← himg]
    exact ⟨(x, y), ⟨hxy_F, hp_src⟩, rfl⟩
  let u := (Φ (x, y)).1
  have hq_eq : Φ (x, y) = (u, f u) := Prod.ext rfl hq_mem.1
  have hu_dist : ‖u - uBar‖ ≤ C₁ * ‖(x - xBar, y - yBar)‖ := by
    have h1 := hLipΦ.dist_le_mul (x, y) hp_VΦ (xBar, yBar) (hball₁ (Metric.mem_ball_self hr₁)).2
    have h2 : ‖u - uBar‖ ≤ dist (Φ (x, y)) (Φ (xBar, yBar)) := by
      rw [dist_eq_norm]
      exact le_max_left _ _
    have h3 : dist (x, y) (xBar, yBar) = ‖(x - xBar, y - yBar)‖ := dist_eq_norm _ _
    rw [h3] at h1
    calc ‖u - uBar‖ ≤ (LΦ : ℝ) * ‖(x - xBar, y - yBar)‖ := h2.trans h1
      _ ≤ C₁ * ‖(x - xBar, y - yBar)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hu_ball : u ∈ Metric.ball uBar δ_f := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt : ‖(x - xBar, y - yBar)‖ < δ_f / C₁ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hp_df
    calc ‖u - uBar‖ ≤ C₁ * ‖(x - xBar, y - yBar)‖ := hu_dist
      _ < C₁ * (δ_f / C₁) := mul_lt_mul_of_pos_left hlt hC₁
      _ = δ_f := mul_div_cancel₀ δ_f hC₁.ne'
  rw [primalSCDeriv_eq_of_isGraphicallyLipschitzianAt Φ hp_src hΦ hΦinv U hU K f hLip hxy_F himg]
    at hL
  rcases hL with ⟨A, hA_mem, rfl⟩
  let Dxy := c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv (x, y) hp_src
  let qL : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    Dxy.symm (u - uBar, A (u - uBar))
  have hqL_mem : qL ∈ mapProdLinearEquiv Dxy.symm (rangeGraphSubspace A) := by
    rw [mem_mapProdLinearEquiv_iff, Dxy.symm_symm, Dxy.apply_symm_apply, mem_rangeGraphSubspace_iff]
  have hq_norm : ‖(u - uBar, f u - f uBar)‖ ≤ (1 + (K : ℝ)) * ‖u - uBar‖ := by
    have hf_dist : ‖f u - f uBar‖ ≤ (K : ℝ) * ‖u - uBar‖ := by
      simpa [dist_eq_norm] using hLip.dist_le_mul u huU uBar huBarU
    change max ‖u - uBar‖ ‖f u - f uBar‖ ≤ (1 + (K : ℝ)) * ‖u - uBar‖
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [K.coe_nonneg])
    · exact hf_dist.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hDxy_diff : ‖DΦ.symm.toContinuousLinearMap - Dxy.symm.toContinuousLinearMap‖ ≤ min 1 η := by
    dsimp only [DΦ, Dxy]
    rw [c1OpenPartialHomeomorphDerivAt_symm_toCLM, c1OpenPartialHomeomorphDerivAt_symm_toCLM,
      ← dist_eq_norm, dist_comm]
    exact (hball_df hq_df).le
  have hDxy_norm : ‖Dxy.symm.toContinuousLinearMap‖ ≤ C₂ :=
    opNorm_le_of_sub_le DΦ.symm.toContinuousLinearMap Dxy.symm.toContinuousLinearMap
      (hDxy_diff.trans (min_le_left _ _))
  have herr1 : ‖(x - xBar, y - yBar) - DΦ.symm.toContinuousLinearMap (u - uBar, f u - f uBar)‖ ≤
      η * ‖(u - uBar, f u - f uBar)‖ := by
    have h1 := hball_symm (Φ (x, y)) hq_symm
    have heq1 : Φ.symm (Φ (x, y)) - Φ.symm (Φ (xBar, yBar)) = (x - xBar, y - yBar) := by
      rw [Φ.left_inv hp_src, Φ.left_inv hp]
      rfl
    have heq2 : Φ (x, y) - Φ (xBar, yBar) = (u - uBar, f u - f uBar) := by
      rw [hq_eq, hqBar_eq]
      rfl
    rwa [heq1, heq2] at h1
  have herr2 : ‖(DΦ.symm.toContinuousLinearMap - Dxy.symm.toContinuousLinearMap)
      (u - uBar, f u - f uBar)‖ ≤ η * ‖(u - uBar, f u - f uBar)‖ :=
    calc ‖(DΦ.symm.toContinuousLinearMap - Dxy.symm.toContinuousLinearMap)
            (u - uBar, f u - f uBar)‖
        ≤ ‖DΦ.symm.toContinuousLinearMap - Dxy.symm.toContinuousLinearMap‖ *
            ‖(u - uBar, f u - f uBar)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ η * ‖(u - uBar, f u - f uBar)‖ :=
        mul_le_mul_of_nonneg_right (hDxy_diff.trans (min_le_right _ _)) (norm_nonneg _)
  have herr3 : ‖Dxy.symm.toContinuousLinearMap ((0 : EuclideanSpace ℝ (Fin n)),
      f u - f uBar - A (u - uBar))‖ ≤ C₂ * (η * ‖u - uBar‖) := by
    have hnorm0 : ‖((0 : EuclideanSpace ℝ (Fin n)), f u - f uBar - A (u - uBar))‖ =
        ‖f u - f uBar - A (u - uBar)‖ := by
      change max ‖(0 : EuclideanSpace ℝ (Fin n))‖ ‖f u - f uBar - A (u - uBar)‖ = _
      rw [norm_zero, max_eq_right (norm_nonneg _)]
    calc ‖Dxy.symm.toContinuousLinearMap ((0 : EuclideanSpace ℝ (Fin n)),
            f u - f uBar - A (u - uBar))‖
        ≤ ‖Dxy.symm.toContinuousLinearMap‖ *
            ‖((0 : EuclideanSpace ℝ (Fin n)), f u - f uBar - A (u - uBar))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₂ * (η * ‖u - uBar‖) := by
          rw [hnorm0]
          exact mul_le_mul hDxy_norm (hball_f u hu_ball A hA_mem) (norm_nonneg _) hC₂.le
  have hdecomp : (x - xBar, y - yBar) - qL =
      ((x - xBar, y - yBar) - DΦ.symm.toContinuousLinearMap (u - uBar, f u - f uBar)) +
      (DΦ.symm.toContinuousLinearMap - Dxy.symm.toContinuousLinearMap) (u - uBar, f u - f uBar) +
      Dxy.symm.toContinuousLinearMap ((0 : EuclideanSpace ℝ (Fin n)),
        f u - f uBar - A (u - uBar)) := by
    have hDxy_split : Dxy.symm.toContinuousLinearMap (u - uBar, A (u - uBar)) =
        Dxy.symm.toContinuousLinearMap (u - uBar, f u - f uBar) -
        Dxy.symm.toContinuousLinearMap ((0 : EuclideanSpace ℝ (Fin n)),
          f u - f uBar - A (u - uBar)) := by
      rw [← map_sub]
      congr 1
      exact Prod.ext (by simp) (by simp)
    change (x - xBar, y - yBar) - Dxy.symm.toContinuousLinearMap (u - uBar, A (u - uBar)) = _
    rw [sub_apply, hDxy_split]
    abel
  have hnorm_diff : ‖(x - xBar, y - yBar) - qL‖ ≤
      (ε / 2) * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖ := by
    have h1 : ‖(x - xBar, y - yBar) - qL‖ ≤
        η * ‖(u - uBar, f u - f uBar)‖ + η * ‖(u - uBar, f u - f uBar)‖ +
          C₂ * (η * ‖u - uBar‖) := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add herr1 herr2)) herr3)
    have h2 : η * ‖(u - uBar, f u - f uBar)‖ ≤
        η * (C₁ * (1 + (K : ℝ)) * ‖(x - xBar, y - yBar)‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hη.le
      calc ‖(u - uBar, f u - f uBar)‖ ≤ (1 + (K : ℝ)) * ‖u - uBar‖ := hq_norm
        _ ≤ (1 + (K : ℝ)) * (C₁ * ‖(x - xBar, y - yBar)‖) :=
          mul_le_mul_of_nonneg_left hu_dist (by positivity)
        _ = C₁ * (1 + (K : ℝ)) * ‖(x - xBar, y - yBar)‖ := by ring
    have h3 : C₂ * (η * ‖u - uBar‖) ≤ η * (C₂ * C₁ * ‖(x - xBar, y - yBar)‖) := by
      calc C₂ * (η * ‖u - uBar‖) = η * (C₂ * ‖u - uBar‖) := by ring
        _ ≤ η * (C₂ * (C₁ * ‖(x - xBar, y - yBar)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_dist hC₂.le) hη.le
        _ = η * (C₂ * C₁ * ‖(x - xBar, y - yBar)‖) := by ring
    have h4 : η * (C₁ * (1 + (K : ℝ)) * ‖(x - xBar, y - yBar)‖) +
        η * (C₁ * (1 + (K : ℝ)) * ‖(x - xBar, y - yBar)‖) +
        η * (C₂ * C₁ * ‖(x - xBar, y - yBar)‖) =
        (ε / 2) * ‖(x - xBar, y - yBar)‖ := by
      dsimp only [η, C_tot]
      field_simp [hC_tot.ne']
    calc ‖(x - xBar, y - yBar) - qL‖
        ≤ (ε / 2) * ‖(x - xBar, y - yBar)‖ :=
          (h1.trans (add_le_add (add_le_add h2 h2) h3)).trans_eq h4
      _ ≤ (ε / 2) * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖ :=
        mul_le_mul_of_nonneg_left (norm_le_norm_withLp_prod _ _) (half_pos hε).le
  let z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (x - xBar, y - yBar)
  let qL_lp : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 qL
  let M := mapProdLinearEquiv Dxy.symm (rangeGraphSubspace A)
  have hqL_lp_mem : qL_lp ∈ (toEuclideanL2 M : Set _) :=
    (mem_toProductSubspace_iff M qL).1 hqL_mem
  have hproj0 : (toEuclideanL2 M)ᗮ.starProjection qL_lp = 0 := by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.2 hqL_lp_mem, sub_self]
  have hsub : (toEuclideanL2 M)ᗮ.starProjection z =
      (toEuclideanL2 M)ᗮ.starProjection (z - qL_lp) := by
    rw [map_sub, hproj0, sub_zero]
  have hzq_eq : z - qL_lp = WithLp.toLp 2 ((x - xBar, y - yBar) - qL) := rfl
  rw [infDist_toEuclideanL2_eq_norm_orthogonal_starProjection, hsub]
  calc ‖(toEuclideanL2 M)ᗮ.starProjection (z - qL_lp)‖
      ≤ ‖z - qL_lp‖ := norm_orthogonal_starProjection_le (toEuclideanL2 M) (z - qL_lp)
    _ ≤ 2 * ‖(x - xBar, y - yBar) - qL‖ := by
        rw [hzq_eq]
        exact norm_withLp_prod_le_two_mul_norm _ _
    _ ≤ 2 * ((ε / 2) * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖) :=
        mul_le_mul_of_nonneg_left hnorm_diff (by norm_num)
    _ = ε * ‖WithLp.toLp 2 (x - xBar, y - yBar)‖ := by ring

end SCDSemismoothStarCriteria

end

end VariationalAnalysis

