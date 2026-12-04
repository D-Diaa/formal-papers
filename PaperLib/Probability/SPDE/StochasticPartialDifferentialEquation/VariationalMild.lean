/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.CubicTaylor
public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSemilinear
public import PaperLib.Probability.StochasticPartialDifferentialEquation.SpectralGalerkin

import PaperLib.Probability.StochasticPartialDifferentialEquation.DissipativeMild

/-!
# Spatial Variational Mild Equations and Fréchet Differentiability

Higher-order spatial variational mild equations `mildVariation1`, `mildVariation2`, and
`mildVariation3` for dissipative spectral semilinear mild evolutions under standard Lean axioms,
exponential decay bounds under `ContDiff.IsContDiffBounded`, and Fréchet differentiability of the
initial-value mild solution map.

## Main definitions

* `PaperLib.ProbabilityTheory.mildVariation1`, `PaperLib.ProbabilityTheory.mildVariation2`,
  `PaperLib.ProbabilityTheory.mildVariation3`: first-, second-, and third-order spatial variational
  mild solutions.
* `PaperLib.ProbabilityTheory.mildVariation1Linear`, `PaperLib.ProbabilityTheory.mildVariation1CLM`:
  continuous linear operator realizing the first spatial variation.

## Main results

* `PaperLib.ProbabilityTheory.isMildSemilinearSolution_mildVariation1`,
  `PaperLib.ProbabilityTheory.isMildSemilinearSolution_mildVariation2`,
  `PaperLib.ProbabilityTheory.isMildSemilinearSolution_mildVariation3`: global mild solvability of
  the spatial variational equations.
* `PaperLib.ProbabilityTheory.norm_mildVariation1_le_exp`,
  `PaperLib.ProbabilityTheory.norm_mildVariation2_le_exp`,
  `PaperLib.ProbabilityTheory.norm_mildVariation3_le_exp`: exponential time-decay bounds for
  first-, second-, and third-order spatial variations.
* `PaperLib.ProbabilityTheory.hasFDerivAt_mildSemilinearSolution`: Fréchet differentiability of the
  spectral mild semilinear solution map with respect to initial data.

## References

* S. Cerrai, *Second Order PDEs in Finite and Infinite Dimension*, Lecture Notes in Mathematics
  1762, Springer, 2001, `doi:10.1007/b80743`.
* G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, `doi:10.1017/cbo9781107295513`.
-/

public section

noncomputable section

open Filter Topology MeasureTheory Set TauCeti.Semigroups ProbabilityTheory
open scoped InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Spatial Variational Mild Definitions and Solvability -/

section MildVariationDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- First-order spatial variational mild solution `η(t) = D_x u(t; x₀) l` solving
`η(t) = S(t) l + ∫_0^t S(t - s) DF(u(s))(η(s)) ds`. -/
@[expose] def mildVariation1 (S : StronglyContinuousSemigroup H) (F : H → H)
    (u : ℝ≥0 → H) (l : H) : ℝ≥0 → H :=
  mildSemilinearSolution S (fun s v ↦ fderiv ℝ F (u s) v) l 0

/-- Definitional expansion of `mildVariation1` in terms of `mildSemilinearSolution`. -/
theorem mildVariation1_def (S : StronglyContinuousSemigroup H) (F : H → H)
    (u : ℝ≥0 → H) (l : H) :
    mildVariation1 S F u l =
      mildSemilinearSolution S (fun s v ↦ fderiv ℝ F (u s) v) l 0 := rfl

/-- Initial value of the first spatial variation: `mildVariation1 S F u l 0 = l`. -/
@[simp]
theorem mildVariation1_apply_zero (S : StronglyContinuousSemigroup H) (F : H → H)
    (u : ℝ≥0 → H) (l : H) : mildVariation1 S F u l 0 = l := by
  simp [mildVariation1]

/-- Second-order spatial variational mild solution `ζ(t) = D²_x u(t; x₀)(l₁, l₂)` solving
`ζ(t) = ∫_0^t S(t - s) (DF(u(s))(ζ(s)) + D²F(u(s))(η₁(s), η₂(s))) ds`. -/
@[expose] def mildVariation2 (S : StronglyContinuousSemigroup H) (F : H → H)
    (u η₁ η₂ : ℝ≥0 → H) : ℝ≥0 → H :=
  mildSemilinearSolution S
    (fun s v ↦ fderiv ℝ F (u s) v + fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (η₂ s)) 0 0

/-- Definitional expansion of `mildVariation2` in terms of `mildSemilinearSolution`. -/
theorem mildVariation2_def (S : StronglyContinuousSemigroup H) (F : H → H)
    (u η₁ η₂ : ℝ≥0 → H) :
    mildVariation2 S F u η₁ η₂ = mildSemilinearSolution S
      (fun s v ↦ fderiv ℝ F (u s) v + fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (η₂ s)) 0 0 := rfl

/-- Initial value of the second spatial variation: `mildVariation2 S F u η₁ η₂ 0 = 0`. -/
@[simp]
theorem mildVariation2_apply_zero (S : StronglyContinuousSemigroup H) (F : H → H)
    (u η₁ η₂ : ℝ≥0 → H) : mildVariation2 S F u η₁ η₂ 0 = 0 := by
  simp [mildVariation2]

/-- Third-order spatial variational mild solution `ξ(t) = D³_x u(t; x₀)(l₁, l₂, l₃)` solving
`ξ(t) = ∫_0^t S(t - s) (DF(u(s))(ξ(s)) + D²F(u(s))(η₁, ζ₂₃) + D²F(u(s))(η₂, ζ₁₃) +`
`D²F(u(s))(η₃, ζ₁₂) + D³F(u(s))(η₁, η₂, η₃)) ds`. -/
@[expose] def mildVariation3 (S : StronglyContinuousSemigroup H) (F : H → H)
    (u η₁ η₂ η₃ ζ₁₂ ζ₁₃ ζ₂₃ : ℝ≥0 → H) : ℝ≥0 → H :=
  mildSemilinearSolution S (fun s v ↦
    fderiv ℝ F (u s) v + fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (ζ₂₃ s) +
      fderiv ℝ (fderiv ℝ F) (u s) (η₂ s) (ζ₁₃ s) +
      fderiv ℝ (fderiv ℝ F) (u s) (η₃ s) (ζ₁₂ s) +
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (u s) (η₁ s) (η₂ s) (η₃ s)) 0 0

/-- Definitional expansion of `mildVariation3` in terms of `mildSemilinearSolution`. -/
theorem mildVariation3_def (S : StronglyContinuousSemigroup H) (F : H → H)
    (u η₁ η₂ η₃ ζ₁₂ ζ₁₃ ζ₂₃ : ℝ≥0 → H) :
    mildVariation3 S F u η₁ η₂ η₃ ζ₁₂ ζ₁₃ ζ₂₃ = mildSemilinearSolution S (fun s v ↦
      fderiv ℝ F (u s) v + fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (ζ₂₃ s) +
        fderiv ℝ (fderiv ℝ F) (u s) (η₂ s) (ζ₁₃ s) +
        fderiv ℝ (fderiv ℝ F) (u s) (η₃ s) (ζ₁₂ s) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (u s) (η₁ s) (η₂ s) (η₃ s)) 0 0 := rfl

/-- Initial value of the third spatial variation:
`mildVariation3 S F u η₁ η₂ η₃ ζ₁₂ ζ₁₃ ζ₂₃ 0 = 0`. -/
@[simp]
theorem mildVariation3_apply_zero (S : StronglyContinuousSemigroup H) (F : H → H)
    (u η₁ η₂ η₃ ζ₁₂ ζ₁₃ ζ₂₃ : ℝ≥0 → H) :
    mildVariation3 S F u η₁ η₂ η₃ ζ₁₂ ζ₁₃ ζ₂₃ 0 = 0 := by
  simp [mildVariation3]

/-- Joint continuity of `(s, v) ↦ fderiv ℝ F (u s) v` for `C^1` map `F` and continuous `u`. -/
lemma continuous_fderiv_eval {F : H → H} (hF : ContDiff ℝ 1 F)
    {u : ℝ≥0 → H} (hu : Continuous u) :
    Continuous (Function.uncurry fun (s : ℝ≥0) (v : H) ↦ fderiv ℝ F (u s) v) :=
  isBoundedBilinearMap_apply.continuous.comp
    ((((hF.continuous_fderiv one_ne_zero).comp hu).comp continuous_fst).prodMk continuous_snd)

private lemma continuous_fderiv_two_eval {F : H → H} (hF : ContDiff ℝ 2 F)
    {u a b : ℝ≥0 → H} (hu : Continuous u) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun s : ℝ≥0 ↦ fderiv ℝ (fderiv ℝ F) (u s) (a s) (b s)) :=
  have hF2 : Continuous (fun x : H ↦ fderiv ℝ (fderiv ℝ F) x) :=
    (hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  isBoundedBilinearMap_apply.continuous.comp
    ((isBoundedBilinearMap_apply.continuous.comp ((hF2.comp hu).prodMk ha)).prodMk hb)

private lemma continuous_fderiv_three_eval {F : H → H} (hF : ContDiff ℝ 3 F)
    {u a b c : ℝ≥0 → H} (hu : Continuous u) (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun s : ℝ≥0 ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (u s) (a s) (b s) (c s)) :=
  have hF3 : Continuous (fun x : H ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x) :=
    ((hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).continuous_fderiv one_ne_zero
  isBoundedBilinearMap_apply.continuous.comp
    ((isBoundedBilinearMap_apply.continuous.comp
      ((isBoundedBilinearMap_apply.continuous.comp ((hF3.comp hu).prodMk ha)).prodMk hb)).prodMk
        hc)

section CompleteVariations

variable [CompleteSpace H]

/-- Global mild solvability of the first spatial variational equation `mildVariation1`. -/
theorem isMildSemilinearSolution_mildVariation1 (S : StronglyContinuousSemigroup H)
    {F : H → H} (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : 0 ≤ L)
    (hF_bd : ∀ x : H, ‖fderiv ℝ F x‖ ≤ L) {u : ℝ≥0 → H} (hu : Continuous u) (l : H) :
    IsMildSemilinearSolution S (fun s v ↦ fderiv ℝ F (u s) v) l 0
      (mildVariation1 S F u l) :=
  isMildSemilinearSolution_mildSemilinearSolution S (continuous_fderiv_eval hF hu) hL
    (fun s v w ↦ by
      rw [← map_sub]
      exact ((fderiv ℝ F (u s)).le_opNorm (v - w)).trans
        (mul_le_mul_of_nonneg_right (hF_bd (u s)) (norm_nonneg _)))
    l continuous_const

/-- Global mild solvability of the second spatial variational equation `mildVariation2`. -/
theorem isMildSemilinearSolution_mildVariation2 (S : StronglyContinuousSemigroup H)
    {F : H → H} (hF : ContDiff ℝ 2 F) {L : ℝ} (hL : 0 ≤ L)
    (hF_bd : ∀ x : H, ‖fderiv ℝ F x‖ ≤ L) {u η₁ η₂ : ℝ≥0 → H}
    (hu : Continuous u) (hη₁ : Continuous η₁) (hη₂ : Continuous η₂) :
    IsMildSemilinearSolution S
      (fun s v ↦ fderiv ℝ F (u s) v + fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (η₂ s)) 0 0
      (mildVariation2 S F u η₁ η₂) := by
  have hadd := continuous_fderiv_two_eval hF hu hη₁ hη₂
  have hcont : Continuous (Function.uncurry fun (s : ℝ≥0) (v : H) ↦
      fderiv ℝ F (u s) v + fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (η₂ s)) :=
    (continuous_fderiv_eval (hF.of_le (by norm_num)) hu).add (hadd.comp continuous_fst)
  refine isMildSemilinearSolution_mildSemilinearSolution S hcont hL (fun s v w ↦ ?_) 0
    continuous_const
  rw [add_sub_add_right_eq_sub, ← map_sub]
  exact ((fderiv ℝ F (u s)).le_opNorm (v - w)).trans
    (mul_le_mul_of_nonneg_right (hF_bd (u s)) (norm_nonneg _))

/-- Global mild solvability of the third spatial variational equation `mildVariation3`. -/
theorem isMildSemilinearSolution_mildVariation3 (S : StronglyContinuousSemigroup H)
    {F : H → H} (hF : ContDiff ℝ 3 F) {L : ℝ} (hL : 0 ≤ L)
    (hF_bd : ∀ x : H, ‖fderiv ℝ F x‖ ≤ L) {u η₁ η₂ η₃ ζ₁₂ ζ₁₃ ζ₂₃ : ℝ≥0 → H}
    (hu : Continuous u) (hη₁ : Continuous η₁) (hη₂ : Continuous η₂) (hη₃ : Continuous η₃)
    (hζ₁₂ : Continuous ζ₁₂) (hζ₁₃ : Continuous ζ₁₃) (hζ₂₃ : Continuous ζ₂₃) :
    IsMildSemilinearSolution S (fun s v ↦
      fderiv ℝ F (u s) v + fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (ζ₂₃ s) +
        fderiv ℝ (fderiv ℝ F) (u s) (η₂ s) (ζ₁₃ s) +
        fderiv ℝ (fderiv ℝ F) (u s) (η₃ s) (ζ₁₂ s) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (u s) (η₁ s) (η₂ s) (η₃ s)) 0 0
      (mildVariation3 S F u η₁ η₂ η₃ ζ₁₂ ζ₁₃ ζ₂₃) := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hcont_rem :=
    (((continuous_fderiv_two_eval hF2 hu hη₁ hζ₂₃).add
      (continuous_fderiv_two_eval hF2 hu hη₂ hζ₁₃)).add
      (continuous_fderiv_two_eval hF2 hu hη₃ hζ₁₂)).add
      (continuous_fderiv_three_eval hF hu hη₁ hη₂ hη₃)
  have hcont_tot : Continuous (Function.uncurry fun s v ↦
      fderiv ℝ F (u s) v + fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (ζ₂₃ s) +
        fderiv ℝ (fderiv ℝ F) (u s) (η₂ s) (ζ₁₃ s) +
        fderiv ℝ (fderiv ℝ F) (u s) (η₃ s) (ζ₁₂ s) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (u s) (η₁ s) (η₂ s) (η₃ s)) :=
    ((continuous_fderiv_eval (hF.of_le (by norm_num)) hu).add
      (hcont_rem.comp continuous_fst)).congr fun p ↦ by
      simp only [Pi.add_apply, Function.comp_apply, Function.uncurry_def]; abel
  refine isMildSemilinearSolution_mildSemilinearSolution S hcont_tot hL (fun s v w ↦ ?_) 0
    continuous_const
  have hsub :
      (fderiv ℝ F (u s) v + fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (ζ₂₃ s) +
          fderiv ℝ (fderiv ℝ F) (u s) (η₂ s) (ζ₁₃ s) +
          fderiv ℝ (fderiv ℝ F) (u s) (η₃ s) (ζ₁₂ s) +
          fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (u s) (η₁ s) (η₂ s) (η₃ s)) -
        (fderiv ℝ F (u s) w + fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (ζ₂₃ s) +
          fderiv ℝ (fderiv ℝ F) (u s) (η₂ s) (ζ₁₃ s) +
          fderiv ℝ (fderiv ℝ F) (u s) (η₃ s) (ζ₁₂ s) +
          fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (u s) (η₁ s) (η₂ s) (η₃ s)) =
      fderiv ℝ F (u s) (v - w) := by rw [map_sub]; abel
  rw [hsub]
  exact ((fderiv ℝ F (u s)).le_opNorm (v - w)).trans
    (mul_le_mul_of_nonneg_right (hF_bd (u s)) (norm_nonneg _))

end CompleteVariations

end MildVariationDefs

/-! ### 2. Exponential Decay of Spatial Variations and Fréchet Differentiability -/

section SpectralVariations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℝ H)

omit [CompleteSpace H] in
private lemma norm_fderiv_two_apply_le {F : H → H} {C : ℝ} {x v₁ v₂ : H}
    (hC : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ F) x v₁ v₂‖ ≤ C * ‖v₁‖ * ‖v₂‖ :=
  ((fderiv ℝ (fderiv ℝ F) x v₁).le_opNorm v₂).trans
    (mul_le_mul_of_nonneg_right
      (((fderiv ℝ (fderiv ℝ F) x).le_opNorm v₁).trans
        (mul_le_mul_of_nonneg_right hC (norm_nonneg v₁)))
      (norm_nonneg v₂))

omit [CompleteSpace H] in
private lemma norm_fderiv_three_apply_le {F : H → H} {C : ℝ} {x v₁ v₂ v₃ : H}
    (hC : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x v₁ v₂ v₃‖ ≤ C * ‖v₁‖ * ‖v₂‖ * ‖v₃‖ :=
  ((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x v₁ v₂).le_opNorm v₃).trans
    (mul_le_mul_of_nonneg_right
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x v₁).le_opNorm v₂).trans
        (mul_le_mul_of_nonneg_right
          (((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x).le_opNorm v₁).trans
            (mul_le_mul_of_nonneg_right hC (norm_nonneg v₁)))
          (norm_nonneg v₂)))
      (norm_nonneg v₃))

omit [CompleteSpace H] in
private lemma inner_fderiv_le_of_dissipative {F : H → H} (hF : Differentiable ℝ F)
    {K : ℝ} (hF_diss : ∀ x y : H, ⟪x - y, F x - F y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    (x v : H) : ⟪v, fderiv ℝ F x v⟫_ℝ ≤ K * ‖v‖ ^ 2 := by
  have hline : HasDerivAt (fun t : ℝ ↦ F (x + t • v)) (fderiv ℝ F x v) 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf : HasFDerivAt F (fderiv ℝ F (x + (0 : ℝ) • v)) (x + (0 : ℝ) • v) :=
      (hF (x + (0 : ℝ) • v)).hasFDerivAt
    exact (hf.comp_hasDerivAt 0 hg).congr_deriv (by simp)
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • v) - F x)) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ F x v)) := by
    simpa [slope_def_module, smul_smul] using hline.tendsto_slope_zero_right
  have hin : Tendsto (fun t : ℝ ↦ ⟪v, t⁻¹ • (F (x + t • v) - F x)⟫_ℝ) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪v, fderiv ℝ F x v⟫_ℝ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim
  refine le_of_tendsto hin ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hd := hF_diss (x + t • v) x
  rw [add_sub_cancel_left] at hd
  have hnorm : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  rw [real_inner_smul_left] at hd; rw [real_inner_smul_right]; rw [hnorm] at hd
  have hdiv := div_le_div_of_nonneg_right hd (sq_nonneg t)
  calc t⁻¹ * ⟪v, F (x + t • v) - F x⟫_ℝ
      = (t * ⟪v, F (x + t • v) - F x⟫_ℝ) / t ^ 2 := by field_simp [ht.ne']
    _ ≤ (K * (t ^ 2 * ‖v‖ ^ 2)) / t ^ 2 := hdiv
    _ = K * ‖v‖ ^ 2 := by field_simp [ht.ne']

private lemma norm_linear_forcing_mild_le {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {lam K : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam)
    {F : H → H} (hF : ContDiff ℝ 1 F)
    (hF_diss : ∀ x y : H, ⟪x - y, F x - F y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    {u g w : ℝ≥0 → H} (hu : Continuous u) (hg : Continuous g) {w₀ : H}
    (hw : IsMildSemilinearSolution (b.spectralSemigroup ev hev)
      (fun s v ↦ fderiv ℝ F (u s) v + g s) w₀ 0 w)
    {c₀ c₁ : ℝ} (hc₀ : c₀ < lam - K)
    (hg_bd : ∀ s : ℝ≥0, ‖g s‖ ≤ c₁ * Real.exp (-c₀ * (s : ℝ))) (t : ℝ≥0) :
    ‖w t‖ ^ 2 ≤ Real.exp (-2 * c₀ * (t : ℝ)) * ‖w₀‖ ^ 2 +
      (c₁ ^ 2 / (lam - K - c₀) ^ 2) * Real.exp (-2 * c₀ * (t : ℝ)) := by
  -- Step 1: Set up the Young-inequality exponent `α` and real-time Duhamel form.
  let ε : ℝ := (lam - K - c₀) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let α : ℝ := 2 * (lam - K - ε)
  have hα_gt : 2 * c₀ < α := by dsimp [α, ε]; linarith
  have hα_sub : α - 2 * c₀ = lam - K - c₀ := by dsimp [α, ε]; ring
  let wR : ℝ → H := fun s ↦ w s.toNNReal
  let fR : ℝ → H := fun s ↦ fderiv ℝ F (u s.toNNReal) (w s.toNNReal) + g s.toNNReal
  let grR : ℝ → ℝ := fun s ↦ (1 / (2 * ε)) * ‖g s.toNNReal‖ ^ 2
  have hfR_cont : Continuous fR :=
    ((continuous_fderiv_eval hF hu).comp
      (continuous_real_toNNReal.prodMk (hw.continuous.comp continuous_real_toNNReal))).add
      (hg.comp continuous_real_toNNReal)
  have hw_eq : ∀ τ : ℝ, 0 ≤ τ → wR τ = b.spectralSemigroupOp ev hev τ (wR 0) +
      ∫ s in (0 : ℝ)..τ, b.spectralSemigroupOp ev hev (τ - s) (fR s) := fun τ hτ ↦ by
    have h1 := hw.eq_at τ.toNNReal; rw [mildSemilinearPicard_apply] at h1
    dsimp [wR, fR]; rw [Real.toNNReal_zero, hw.apply_zero, h1]
    simp [b.spectralSemigroup_apply, b.spectralSemigroup_realOperator, Real.coe_toNNReal τ hτ]
  -- Step 2: Apply linearized dissipativity and Young's inequality to feed the energy bound.
  have hineq : ∀ τ : ℝ, 0 ≤ τ →
      α * ‖wR τ‖ ^ 2 + 2 * (-lam * ‖wR τ‖ ^ 2 + ⟪wR τ, fR τ⟫_ℝ) ≤ grR τ := fun τ _ ↦ by
    have hdiss := inner_fderiv_le_of_dissipative (hF.differentiable one_ne_zero) hF_diss
      (u τ.toNNReal) (wR τ)
    have hcs := real_inner_le_norm (wR τ) (g τ.toNNReal)
    have hsq : 0 ≤ (Real.sqrt (2 * ε) * ‖wR τ‖ - (1 / Real.sqrt (2 * ε)) * ‖g τ.toNNReal‖) ^ 2 :=
      sq_nonneg _
    have hsq1 : Real.sqrt (2 * ε) ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
    have hsq2 : (1 / Real.sqrt (2 * ε)) ^ 2 = 1 / (2 * ε) := by rw [div_pow, one_pow, hsq1]
    have hprod : Real.sqrt (2 * ε) * (1 / Real.sqrt (2 * ε)) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsplit : ⟪wR τ, fR τ⟫_ℝ =
        ⟪wR τ, fderiv ℝ F (u τ.toNNReal) (wR τ)⟫_ℝ + ⟪wR τ, g τ.toNNReal⟫_ℝ := by
      dsimp [fR]; rw [inner_add_right]
    have hexp : (Real.sqrt (2 * ε) * ‖wR τ‖ - (1 / Real.sqrt (2 * ε)) * ‖g τ.toNNReal‖) ^ 2 =
        Real.sqrt (2 * ε) ^ 2 * ‖wR τ‖ ^ 2 -
          2 * (Real.sqrt (2 * ε) * (1 / Real.sqrt (2 * ε))) * (‖wR τ‖ * ‖g τ.toNNReal‖) +
          (1 / Real.sqrt (2 * ε)) ^ 2 * ‖g τ.toNNReal‖ ^ 2 := by ring
    rw [hsq1, hsq2, hprod] at hexp
    dsimp [grR]
    nlinarith [hdiss, hcs, hsq]
  have hbound := spectral_duhamel_energy_bound b ev hev hge hlam
    (hw.continuous.comp continuous_real_toNNReal) hfR_cont hw_eq
    (continuous_const.mul ((hg.comp continuous_real_toNNReal).norm.pow 2)) hineq t.coe_nonneg
  -- Step 3: Integrate the exponential forcing bound and rescale by `exp (-α * t)`.
  have hρ_pos : 0 < lam - K - c₀ := by linarith
  have hint_le : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (α * s) * grR s ≤
      (c₁ ^ 2 / (lam - K - c₀) ^ 2) * Real.exp ((α - 2 * c₀) * (t : ℝ)) := by
    have hint1 : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (α * s) * grR s ≤
        ∫ s in (0 : ℝ)..(t : ℝ), (1 / (2 * ε) * c₁ ^ 2) * Real.exp ((α - 2 * c₀) * s) := by
      refine intervalIntegral.integral_mono_on t.coe_nonneg
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.mul ((hg.comp continuous_real_toNNReal).norm.pow 2))).intervalIntegrable
            0 (t : ℝ))
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 (t : ℝ)) fun s hs ↦ ?_
      have hgs := hg_bd s.toNNReal; rw [Real.coe_toNNReal s hs.1] at hgs
      have hsq : ‖g s.toNNReal‖ ^ 2 ≤ c₁ ^ 2 * Real.exp (-2 * c₀ * s) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hgs 2).trans_eq ?_
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      calc Real.exp (α * s) * grR s
          ≤ Real.exp (α * s) * ((1 / (2 * ε)) * (c₁ ^ 2 * Real.exp (-2 * c₀ * s))) := by
            dsimp [grR]; gcongr
        _ = (1 / (2 * ε) * c₁ ^ 2) * (Real.exp (α * s) * Real.exp (-2 * c₀ * s)) := by ring
        _ = (1 / (2 * ε) * c₁ ^ 2) * Real.exp ((α - 2 * c₀) * s) := by
            rw [← Real.exp_add]; congr 2; ring
    have hint2 : ∫ s in (0 : ℝ)..(t : ℝ),
          (1 / (2 * ε) * c₁ ^ 2) * Real.exp ((α - 2 * c₀) * s) =
        (1 / (2 * ε) * c₁ ^ 2) * ((Real.exp ((α - 2 * c₀) * (t : ℝ)) - 1) / (α - 2 * c₀)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.exp (by rw [hα_sub]; exact hρ_pos.ne'),
        integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]; ring
    refine hint1.trans (hint2.le.trans ?_)
    have hconst : (1 / (2 * ε) * c₁ ^ 2) / (α - 2 * c₀) = c₁ ^ 2 / (lam - K - c₀) ^ 2 := by
      rw [hα_sub]; dsimp [ε]; field_simp [hρ_pos.ne']
    rw [← hconst]
    calc (1 / (2 * ε) * c₁ ^ 2) * ((Real.exp ((α - 2 * c₀) * (t : ℝ)) - 1) / (α - 2 * c₀))
        = (1 / (2 * ε) * c₁ ^ 2) / (α - 2 * c₀) * (Real.exp ((α - 2 * c₀) * (t : ℝ)) - 1) := by ring
      _ ≤ (1 / (2 * ε) * c₁ ^ 2) / (α - 2 * c₀) * Real.exp ((α - 2 * c₀) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hwt : wR (t : ℝ) = w t := by simp [wR]
  have hw0 : wR 0 = w₀ := by simp [wR, hw.apply_zero]
  have hbound' : Real.exp (α * (t : ℝ)) * ‖wR (t : ℝ)‖ ^ 2 ≤
      ‖wR 0‖ ^ 2 + ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (α * s) * grR s := hbound
  rw [hwt, hw0] at hbound'
  have hmul := mul_le_mul_of_nonneg_left (hbound'.trans (add_le_add le_rfl hint_le))
    (Real.exp_pos (-(α * (t : ℝ)))).le
  have h1 : Real.exp (-(α * (t : ℝ))) * (Real.exp (α * (t : ℝ)) * ‖w t‖ ^ 2) = ‖w t‖ ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h2 : Real.exp (-(α * (t : ℝ))) * ‖w₀‖ ^ 2 ≤ Real.exp (-2 * c₀ * (t : ℝ)) * ‖w₀‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    nlinarith [t.coe_nonneg, hα_gt]
  have h3 : Real.exp (-(α * (t : ℝ))) *
      ((c₁ ^ 2 / (lam - K - c₀) ^ 2) * Real.exp ((α - 2 * c₀) * (t : ℝ))) =
      (c₁ ^ 2 / (lam - K - c₀) ^ 2) * Real.exp (-2 * c₀ * (t : ℝ)) := by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [h1, mul_add, h3] at hmul; linarith [hmul, h2]

/-- Exponential decay of the first spatial variation `mildVariation1` under spectral
dissipativity `ev k ≥ lam ≥ 0` and `⟪x - y, F x - F y⟫_ℝ ≤ K * ‖x - y‖ ^ 2`. -/
theorem norm_mildVariation1_le_exp {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {lam K L : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    {F : H → H} (hF : ContDiff ℝ 1 F) (hF_bd : ∀ x : H, ‖fderiv ℝ F x‖ ≤ L)
    (hF_diss : ∀ x y : H, ⟪x - y, F x - F y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    {u : ℝ≥0 → H} (hu : Continuous u) (l : H) (t : ℝ≥0) :
    ‖mildVariation1 (b.spectralSemigroup ev hev) F u l t‖ ≤
      Real.exp (-(lam - K) * (t : ℝ)) * ‖l‖ := by
  have hsol := isMildSemilinearSolution_mildVariation1 (b.spectralSemigroup ev hev) hF hL hF_bd hu l
  have h0 : IsMildSemilinearSolution (b.spectralSemigroup ev hev)
      (fun s v ↦ fderiv ℝ F (u s) v) 0 0 0 :=
    ⟨continuous_const, fun s ↦ by simp [mildSemilinearPicard_apply]⟩
  have hlin_diss : ∀ (s : ℝ≥0) (v w : H),
      ⟪v - w, fderiv ℝ F (u s) v - fderiv ℝ F (u s) w⟫_ℝ ≤ K * ‖v - w‖ ^ 2 := fun s v w ↦ by
    rw [← map_sub]
    exact inner_fderiv_le_of_dissipative (hF.differentiable one_ne_zero) hF_diss (u s) (v - w)
  simpa using norm_sub_le_exp_of_isMildSemilinearSolution b hev hge hlam
    (continuous_fderiv_eval hF hu) hlin_diss hsol h0 t

/-- Exponential decay of the second spatial variation `mildVariation2`:
`‖ζ t‖ ≤ (C₂ * ‖l₁‖ * ‖l₂‖) * exp (-c₀ * t)` for any `c₀ < lam - K` with `c₀ ≤ 2 * (lam - K)`. -/
theorem norm_mildVariation2_le_exp {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {lam K c₀ : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam)
    (hc₀ : c₀ < lam - K) (hc₀2 : c₀ ≤ 2 * (lam - K))
    {F : H → H} (hF : ContDiff.IsContDiffBounded 2 F)
    (hF_diss : ∀ x y : H, ⟪x - y, F x - F y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    {u : ℝ≥0 → H} (hu : Continuous u) (l₁ l₂ : H) (t : ℝ≥0) :
    let η₁ := mildVariation1 (b.spectralSemigroup ev hev) F u l₁
    let η₂ := mildVariation1 (b.spectralSemigroup ev hev) F u l₂
    ‖mildVariation2 (b.spectralSemigroup ev hev) F u η₁ η₂ t‖ ≤
      (ContDiff.contDiffBoundedSeminorm 2 F / (lam - K - c₀) * ‖l₁‖ * ‖l₂‖) *
        Real.exp (-c₀ * (t : ℝ)) := by
  dsimp only
  -- Step 1: Establish mild solvability and continuity of the quadratic forcing term.
  let S := b.spectralSemigroup ev hev
  let η₁ := mildVariation1 S F u l₁; let η₂ := mildVariation1 S F u l₂
  have hF1 := ContDiff.norm_fderiv_le_contDiffBoundedSeminorm hF (by norm_num)
  have hF2 := ContDiff.norm_fderiv_two_le_contDiffBoundedSeminorm hF le_rfl
  have hC2_nn := ContDiff.contDiffBoundedSeminorm_nonneg 2 F
  have hη₁_sol := isMildSemilinearSolution_mildVariation1 S
    (hF.contDiff.of_le (by norm_num)) hC2_nn hF1 hu l₁
  have hη₂_sol := isMildSemilinearSolution_mildVariation1 S
    (hF.contDiff.of_le (by norm_num)) hC2_nn hF1 hu l₂
  have hζ_sol := isMildSemilinearSolution_mildVariation2 S hF.contDiff hC2_nn hF1 hu
    hη₁_sol.continuous hη₂_sol.continuous
  have hg_cont : Continuous (fun s : ℝ≥0 ↦ fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (η₂ s)) :=
    continuous_fderiv_two_eval hF.contDiff hu hη₁_sol.continuous hη₂_sol.continuous
  -- Step 2: Bound the forcing norm by exponential decay of `η₁` and `η₂`.
  have hg_bd : ∀ s : ℝ≥0, ‖fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (η₂ s)‖ ≤
      (ContDiff.contDiffBoundedSeminorm 2 F * ‖l₁‖ * ‖l₂‖) * Real.exp (-c₀ * (s : ℝ)) :=
    fun s ↦ by
    have h1 := norm_mildVariation1_le_exp b hev hge hlam hC2_nn
      (hF.contDiff.of_le (by norm_num)) hF1 hF_diss hu l₁ s
    have h2 := norm_mildVariation1_le_exp b hev hge hlam hC2_nn
      (hF.contDiff.of_le (by norm_num)) hF1 hF_diss hu l₂ s
    have hbil : ‖fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (η₂ s)‖ ≤
        ContDiff.contDiffBoundedSeminorm 2 F * ‖η₁ s‖ * ‖η₂ s‖ :=
      norm_fderiv_two_apply_le (hF2 (u s))
    have hexp : Real.exp (-(lam - K) * (s : ℝ)) * Real.exp (-(lam - K) * (s : ℝ)) ≤
        Real.exp (-c₀ * (s : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [s.coe_nonneg, hc₀2]
    have hprod : ContDiff.contDiffBoundedSeminorm 2 F * ‖η₁ s‖ * ‖η₂ s‖ ≤
        ContDiff.contDiffBoundedSeminorm 2 F * (Real.exp (-(lam - K) * (s : ℝ)) * ‖l₁‖) *
          (Real.exp (-(lam - K) * (s : ℝ)) * ‖l₂‖) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hC2_nn) h2 (norm_nonneg _) ?_
      exact mul_nonneg hC2_nn (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    calc ‖fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (η₂ s)‖
        ≤ ContDiff.contDiffBoundedSeminorm 2 F *
            (Real.exp (-(lam - K) * (s : ℝ)) * ‖l₁‖) *
            (Real.exp (-(lam - K) * (s : ℝ)) * ‖l₂‖) := hbil.trans hprod
      _ = (ContDiff.contDiffBoundedSeminorm 2 F * ‖l₁‖ * ‖l₂‖) *
            (Real.exp (-(lam - K) * (s : ℝ)) * Real.exp (-(lam - K) * (s : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  -- Step 3: Apply the linear inhomogeneous bound with zero initial datum.
  have hsq := norm_linear_forcing_mild_le b hev hge hlam (hF.contDiff.of_le (by norm_num))
    hF_diss hu hg_cont hζ_sol hc₀ hg_bd t
  simp only [norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : 0 < lam - K - c₀ := by linarith
  refine le_of_sq_le_sq (hsq.trans_eq ?_) (by positivity)
  have hexp2 : Real.exp (-2 * c₀ * (t : ℝ)) = Real.exp (-c₀ * (t : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc Real.exp (-2 * c₀ * (t : ℝ)) * 0 +
        (ContDiff.contDiffBoundedSeminorm 2 F * ‖l₁‖ * ‖l₂‖) ^ 2 /
          (lam - K - c₀) ^ 2 * Real.exp (-2 * c₀ * (t : ℝ))
      = ((ContDiff.contDiffBoundedSeminorm 2 F / (lam - K - c₀) *
            ‖l₁‖ * ‖l₂‖) * Real.exp (-c₀ * (t : ℝ))) ^ 2 := by
        rw [mul_zero, zero_add, hexp2]; field_simp [hpos.ne']

/-- Exponential decay of the third spatial variation `mildVariation3`:
`‖ξ t‖ ≤ (C₃ * ‖l₁‖ * ‖l₂‖ * ‖l₃‖) * exp (-c₀ * t)` for any `0 ≤ c₀ < lam - K`. -/
theorem norm_mildVariation3_le_exp {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {lam K c₀ : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam)
    (hc₀_nn : 0 ≤ c₀) (hc₀ : c₀ < lam - K) (hc₀2 : c₀ ≤ 2 * (lam - K))
    {F : H → H} (hF : ContDiff.IsContDiffBounded 3 F)
    (hF_diss : ∀ x y : H, ⟪x - y, F x - F y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    {u : ℝ≥0 → H} (hu : Continuous u) (l₁ l₂ l₃ : H) (t : ℝ≥0) :
    let S := b.spectralSemigroup ev hev
    let η₁ := mildVariation1 S F u l₁
    let η₂ := mildVariation1 S F u l₂
    let η₃ := mildVariation1 S F u l₃
    let ζ₁₂ := mildVariation2 S F u η₁ η₂
    let ζ₁₃ := mildVariation2 S F u η₁ η₃
    let ζ₂₃ := mildVariation2 S F u η₂ η₃
    let M := ContDiff.contDiffBoundedSeminorm 3 F
    let C₂ := M / (lam - K - c₀)
    let C₃ := (3 * M * C₂ + M) / (lam - K - c₀)
    ‖mildVariation3 S F u η₁ η₂ η₃ ζ₁₂ ζ₁₃ ζ₂₃ t‖ ≤
      (C₃ * ‖l₁‖ * ‖l₂‖ * ‖l₃‖) * Real.exp (-c₀ * (t : ℝ)) := by
  dsimp only
  -- Step 1: Establish continuity of lower-order variations and the forcing term `g`.
  let S := b.spectralSemigroup ev hev
  let η₁ := mildVariation1 S F u l₁
  let η₂ := mildVariation1 S F u l₂
  let η₃ := mildVariation1 S F u l₃
  let ζ₁₂ := mildVariation2 S F u η₁ η₂
  let ζ₁₃ := mildVariation2 S F u η₁ η₃
  let ζ₂₃ := mildVariation2 S F u η₂ η₃
  let M := ContDiff.contDiffBoundedSeminorm 3 F
  have hM_nn : 0 ≤ M := ContDiff.contDiffBoundedSeminorm_nonneg 3 F
  have hF1 := ContDiff.norm_fderiv_le_contDiffBoundedSeminorm hF (by norm_num)
  have hF2 := ContDiff.norm_fderiv_two_le_contDiffBoundedSeminorm hF (by norm_num)
  have hF3 := ContDiff.norm_fderiv_three_le_contDiffBoundedSeminorm hF le_rfl
  have hη₁ := isMildSemilinearSolution_mildVariation1 S
    (hF.contDiff.of_le (by norm_num)) hM_nn hF1 hu l₁
  have hη₂ := isMildSemilinearSolution_mildVariation1 S
    (hF.contDiff.of_le (by norm_num)) hM_nn hF1 hu l₂
  have hη₃ := isMildSemilinearSolution_mildVariation1 S
    (hF.contDiff.of_le (by norm_num)) hM_nn hF1 hu l₃
  have hζ₁₂ := isMildSemilinearSolution_mildVariation2 S
    (hF.contDiff.of_le (by norm_num)) hM_nn hF1 hu hη₁.continuous hη₂.continuous
  have hζ₁₃ := isMildSemilinearSolution_mildVariation2 S
    (hF.contDiff.of_le (by norm_num)) hM_nn hF1 hu hη₁.continuous hη₃.continuous
  have hζ₂₃ := isMildSemilinearSolution_mildVariation2 S
    (hF.contDiff.of_le (by norm_num)) hM_nn hF1 hu hη₂.continuous hη₃.continuous
  have hξ := isMildSemilinearSolution_mildVariation3 S hF.contDiff hM_nn hF1 hu
    hη₁.continuous hη₂.continuous hη₃.continuous hζ₁₂.continuous hζ₁₃.continuous hζ₂₃.continuous
  let g : ℝ≥0 → H := fun s ↦ fderiv ℝ (fderiv ℝ F) (u s) (η₁ s) (ζ₂₃ s) +
    fderiv ℝ (fderiv ℝ F) (u s) (η₂ s) (ζ₁₃ s) + fderiv ℝ (fderiv ℝ F) (u s) (η₃ s) (ζ₁₂ s) +
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (u s) (η₁ s) (η₂ s) (η₃ s)
  have hg_cont : Continuous g := by
    have hF2c : ContDiff ℝ 2 F := hF.contDiff.of_le (by norm_num)
    exact (((continuous_fderiv_two_eval hF2c hu hη₁.continuous hζ₂₃.continuous).add
      (continuous_fderiv_two_eval hF2c hu hη₂.continuous hζ₁₃.continuous)).add
      (continuous_fderiv_two_eval hF2c hu hη₃.continuous hζ₁₂.continuous)).add
      (continuous_fderiv_three_eval hF.contDiff hu hη₁.continuous hη₂.continuous hη₃.continuous)
  -- Step 2: Bound each term in `g s` using first- and second-order variation decay.
  have hpos : 0 < lam - K - c₀ := by linarith
  let C₂ := M / (lam - K - c₀)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hM2_le : ContDiff.contDiffBoundedSeminorm 2 F ≤ M :=
    ContDiff.contDiffBoundedSeminorm_mono (by norm_num)
  have hζ_le : ∀ (a d : H) (s : ℝ≥0), ‖mildVariation2 S F u
      (mildVariation1 S F u a) (mildVariation1 S F u d) s‖ ≤
      (C₂ * ‖a‖ * ‖d‖) * Real.exp (-c₀ * (s : ℝ)) := fun a d s ↦ by
    have hz := norm_mildVariation2_le_exp b hev hge hlam hc₀ hc₀2
      (hF.of_le (by norm_num)) hF_diss hu a d s
    have hdiv : ContDiff.contDiffBoundedSeminorm 2 F / (lam - K - c₀) ≤ C₂ :=
      div_le_div_of_nonneg_right hM2_le hpos.le
    exact hz.trans (by gcongr)
  have hη_le : ∀ (a : H) (s : ℝ≥0), ‖mildVariation1 S F u a s‖ ≤
      Real.exp (-(lam - K) * (s : ℝ)) * ‖a‖ := fun a s ↦
    norm_mildVariation1_le_exp b hev hge hlam hM_nn
      (hF.contDiff.of_le (by norm_num)) hF1 hF_diss hu a s
  have hg_bd : ∀ s : ℝ≥0,
      ‖g s‖ ≤ ((3 * M * C₂ + M) * ‖l₁‖ * ‖l₂‖ * ‖l₃‖) * Real.exp (-c₀ * (s : ℝ)) := by
    intro s
    have hle1 : Real.exp (-(lam - K) * (s : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg, hc₀_nn, hc₀])
    have hexp1 : Real.exp (-(lam - K) * (s : ℝ)) * Real.exp (-c₀ * (s : ℝ)) ≤
        Real.exp (-c₀ * (s : ℝ)) := mul_le_of_le_one_left (Real.exp_pos _).le hle1
    have hexp3 : Real.exp (-(lam - K) * (s : ℝ)) * Real.exp (-(lam - K) * (s : ℝ)) *
        Real.exp (-(lam - K) * (s : ℝ)) ≤ Real.exp (-c₀ * (s : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; nlinarith [s.coe_nonneg, hc₀, hc₀_nn]
    have hb2 : ∀ a e d : H, ‖fderiv ℝ (fderiv ℝ F) (u s) (mildVariation1 S F u a s)
        (mildVariation2 S F u (mildVariation1 S F u e) (mildVariation1 S F u d) s)‖ ≤
        M * C₂ * ‖a‖ * ‖e‖ * ‖d‖ * Real.exp (-c₀ * (s : ℝ)) := fun a e d ↦ by
      let v₁ := mildVariation1 S F u a s
      let v₂ := mildVariation2 S F u (mildVariation1 S F u e) (mildVariation1 S F u d) s
      have hbil : ‖fderiv ℝ (fderiv ℝ F) (u s) v₁ v₂‖ ≤ M * ‖v₁‖ * ‖v₂‖ :=
        norm_fderiv_two_apply_le (hF2 (u s))
      have ha1 : ‖v₁‖ ≤ Real.exp (-(lam - K) * (s : ℝ)) * ‖a‖ := hη_le a s
      have hbd : ‖v₂‖ ≤ (C₂ * ‖e‖ * ‖d‖) * Real.exp (-c₀ * (s : ℝ)) := hζ_le e d s
      have hmul_bd : M * ‖v₁‖ * ‖v₂‖ ≤ M * (Real.exp (-(lam - K) * (s : ℝ)) * ‖a‖) *
          ((C₂ * ‖e‖ * ‖d‖) * Real.exp (-c₀ * (s : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ha1 hM_nn) hbd (norm_nonneg v₂) ?_
        exact mul_nonneg hM_nn (mul_nonneg (Real.exp_pos _).le (norm_nonneg a))
      calc ‖fderiv ℝ (fderiv ℝ F) (u s) v₁ v₂‖
          ≤ M * (Real.exp (-(lam - K) * (s : ℝ)) * ‖a‖) *
              ((C₂ * ‖e‖ * ‖d‖) * Real.exp (-c₀ * (s : ℝ))) := hbil.trans hmul_bd
        _ = M * C₂ * ‖a‖ * ‖e‖ * ‖d‖ *
              (Real.exp (-(lam - K) * (s : ℝ)) * Real.exp (-c₀ * (s : ℝ))) := by ring
        _ ≤ M * C₂ * ‖a‖ * ‖e‖ * ‖d‖ * Real.exp (-c₀ * (s : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
    have hb3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (u s) (η₁ s) (η₂ s) (η₃ s)‖ ≤
        M * ‖l₁‖ * ‖l₂‖ * ‖l₃‖ * Real.exp (-c₀ * (s : ℝ)) := by
      have htri : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (u s) (η₁ s) (η₂ s) (η₃ s)‖ ≤
          M * ‖η₁ s‖ * ‖η₂ s‖ * ‖η₃ s‖ :=
        norm_fderiv_three_apply_le (hF3 (u s))
      have h1 := hη_le l₁ s; have h2 := hη_le l₂ s; have h3 := hη_le l₃ s
      calc _ ≤ M * (Real.exp (-(lam - K) * (s : ℝ)) * ‖l₁‖) *
            (Real.exp (-(lam - K) * (s : ℝ)) * ‖l₂‖) *
            (Real.exp (-(lam - K) * (s : ℝ)) * ‖l₃‖) := htri.trans (by gcongr)
        _ = M * ‖l₁‖ * ‖l₂‖ * ‖l₃‖ * (Real.exp (-(lam - K) * (s : ℝ)) *
              Real.exp (-(lam - K) * (s : ℝ)) * Real.exp (-(lam - K) * (s : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp3 (by positivity)
    have h12 := hb2 l₁ l₂ l₃; have h21 := hb2 l₂ l₁ l₃; have h31 := hb2 l₃ l₁ l₂
    have hn := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h12 h21)) h31)) hb3)
    exact hn.trans_eq (by ring)
  -- Step 3: Apply the linear inhomogeneous bound to `ξ`.
  have hξ_sol : IsMildSemilinearSolution S (fun s v ↦ fderiv ℝ F (u s) v + g s) 0 0
      (mildVariation3 S F u η₁ η₂ η₃ ζ₁₂ ζ₁₃ ζ₂₃) := by
    refine ⟨hξ.continuous, fun s ↦ ?_⟩
    simpa [g, mildSemilinearPicard_apply, add_assoc] using hξ.eq_at s
  have hsq := norm_linear_forcing_mild_le b hev hge hlam (hF.contDiff.of_le (by norm_num))
    hF_diss hu hg_cont hξ_sol hc₀ hg_bd t
  simp only [norm_zero, zero_pow two_ne_zero] at hsq
  refine le_of_sq_le_sq (hsq.trans_eq ?_) (by positivity)
  have hexp2 : Real.exp (-2 * c₀ * (t : ℝ)) = Real.exp (-c₀ * (t : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc Real.exp (-2 * c₀ * (t : ℝ)) * 0 +
        ((3 * M * C₂ + M) * ‖l₁‖ * ‖l₂‖ * ‖l₃‖) ^ 2 /
          (lam - K - c₀) ^ 2 * Real.exp (-2 * c₀ * (t : ℝ))
      = (((3 * M * C₂ + M) / (lam - K - c₀) *
            ‖l₁‖ * ‖l₂‖ * ‖l₃‖) * Real.exp (-c₀ * (t : ℝ))) ^ 2 := by
        rw [mul_zero, zero_add, hexp2]; field_simp [hpos.ne']

private lemma isMildSemilinearSolution_of_isContDiffBounded {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {F : H → H} (hF : ContDiff.IsContDiffBounded 2 F)
    {z : ℝ≥0 → H} (hz : Continuous z) (x : H) :
    IsMildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F) x z
      (mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F) x z) :=
  have hF1 := ContDiff.norm_fderiv_le_contDiffBoundedSeminorm hF (by norm_num)
  have hL_nn := ContDiff.contDiffBoundedSeminorm_nonneg 2 F
  have hFd : Differentiable ℝ F := hF.contDiff.differentiable (by decide)
  have hF_lip : ∀ a d : H, ‖F a - F d‖ ≤ ContDiff.contDiffBoundedSeminorm 2 F * ‖a - d‖ :=
    fun a d ↦ Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ ↦ hFd w) (fun w _ ↦ hF1 w) convex_univ trivial trivial
  have hFc : Continuous (Function.uncurry (fun (_ : ℝ≥0) (y : H) ↦ F y)) :=
    hF.contDiff.continuous.comp continuous_snd
  isMildSemilinearSolution_mildSemilinearSolution (b.spectralSemigroup ev hev) hFc hL_nn
    (fun _ ↦ hF_lip) x hz

private lemma isMildSemilinearSolution_mildVariation1_add {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {F : H → H} (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : 0 ≤ L)
    (hF_bd : ∀ x : H, ‖fderiv ℝ F x‖ ≤ L) {u : ℝ≥0 → H} (hu : Continuous u) (l₁ l₂ : H) :
    let S := b.spectralSemigroup ev hev
    IsMildSemilinearSolution S (fun s v ↦ fderiv ℝ F (u s) v) (l₁ + l₂) 0
      (fun s ↦ mildVariation1 S F u l₁ s + mildVariation1 S F u l₂ s) := by
  let S := b.spectralSemigroup ev hev
  have h1 := isMildSemilinearSolution_mildVariation1 S hF hL hF_bd hu l₁
  have h2 := isMildSemilinearSolution_mildVariation1 S hF hL hF_bd hu l₂
  have hFd_cont := continuous_fderiv_eval hF hu
  refine ⟨h1.continuous.add h2.continuous, fun s ↦ ?_⟩
  have hs1 := h1.eq_at s; have hs2 := h2.eq_at s
  rw [mildSemilinearPicard_apply] at hs1 hs2 ⊢
  have hi1 := (continuous_spectral_duhamel b ev hev
    (hFd_cont.comp (continuous_real_toNNReal.prodMk
      (h1.continuous.comp continuous_real_toNNReal))) (s : ℝ)).intervalIntegrable
        (μ := volume) 0 (s : ℝ)
  have hi2 := (continuous_spectral_duhamel b ev hev
    (hFd_cont.comp (continuous_real_toNNReal.prodMk
      (h2.continuous.comp continuous_real_toNNReal))) (s : ℝ)).intervalIntegrable
        (μ := volume) 0 (s : ℝ)
  dsimp only [S, Function.comp_apply, Function.uncurry_apply_pair] at hi1 hi2 hs1 hs2 ⊢
  rw [hs1, hs2]
  simp only [b.spectralSemigroup_realOperator, Pi.zero_apply, map_zero, sub_self, add_zero]
  rw [add_add_add_comm, ← intervalIntegral.integral_add hi1 hi2, map_add]
  congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [map_add]

private lemma isMildSemilinearSolution_mildVariation1_smul {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {F : H → H} (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : 0 ≤ L)
    (hF_bd : ∀ x : H, ‖fderiv ℝ F x‖ ≤ L) {u : ℝ≥0 → H} (hu : Continuous u) (c : ℝ) (l : H) :
    let S := b.spectralSemigroup ev hev
    IsMildSemilinearSolution S (fun s v ↦ fderiv ℝ F (u s) v) (c • l) 0
      (fun s ↦ c • mildVariation1 S F u l s) := by
  let S := b.spectralSemigroup ev hev
  have h1 := isMildSemilinearSolution_mildVariation1 S hF hL hF_bd hu l
  refine ⟨continuous_const.smul h1.continuous, fun s ↦ ?_⟩
  have hs1 := h1.eq_at s
  rw [mildSemilinearPicard_apply] at hs1 ⊢
  have hzero : ((0 : ℝ≥0 → H) s - (S s) ((0 : ℝ≥0 → H) 0)) = 0 := by simp
  have hterm1 : mildVariation1 S F u l s =
      (S s) l + ∫ (s_1 : ℝ) in (0 : ℝ)..(s : ℝ),
        (S.realOperator ((s : ℝ) - s_1))
          ((fderiv ℝ F (u s_1.toNNReal)) (mildVariation1 S F u l s_1.toNNReal)) := by
    simpa using hs1
  have hterm2 : ((S s) (c • l) + ∫ (s_1 : ℝ) in (0 : ℝ)..(s : ℝ),
        (S.realOperator ((s : ℝ) - s_1))
          ((fderiv ℝ F (u s_1.toNNReal))
            (c • mildVariation1 S F u l s_1.toNNReal))) +
        ((0 : ℝ≥0 → H) s - (S s) ((0 : ℝ≥0 → H) 0)) =
      c • ((S s) l + ∫ (s_1 : ℝ) in (0 : ℝ)..(s : ℝ),
        (S.realOperator ((s : ℝ) - s_1))
          ((fderiv ℝ F (u s_1.toNNReal)) (mildVariation1 S F u l s_1.toNNReal))) := by
    rw [hzero, add_zero, smul_add, map_smul, ← intervalIntegral.integral_smul]
    congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [b.spectralSemigroup_realOperator, map_smul, ContinuousLinearMap.map_smul]
  exact (congrArg (c • ·) hterm1).trans hterm2.symm

/-- Linear map underlying `mildVariation1CLM` for the first spatial variation. -/
def mildVariation1Linear {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {F : H → H} (hF : ContDiff.IsContDiffBounded 2 F)
    {z : ℝ≥0 → H} (hz : Continuous z) (x : H) (t : ℝ≥0) : H →ₗ[ℝ] H :=
  let S := b.spectralSemigroup ev hev
  let u := fun y : H ↦ mildSemilinearSolution S (fun _ ↦ F) y z
  have hF1 := ContDiff.norm_fderiv_le_contDiffBoundedSeminorm hF (by norm_num)
  have hL_nn := ContDiff.contDiffBoundedSeminorm_nonneg 2 F
  have hux := isMildSemilinearSolution_of_isContDiffBounded b hev hF hz x
  have hFd_cont : Continuous (fun p : ℝ≥0 × H ↦ fderiv ℝ F (u x p.1) p.2) :=
    continuous_fderiv_eval (hF.contDiff.of_le (by norm_num)) hux.continuous
  have hFd_lip : ∀ (s : ℝ≥0) (v w : H), ‖fderiv ℝ F (u x s) v - fderiv ℝ F (u x s) w‖ ≤
      ContDiff.contDiffBoundedSeminorm 2 F * ‖v - w‖ := fun s v w ↦ by
    rw [← map_sub]
    exact ((fderiv ℝ F (u x s)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hF1 _) (norm_nonneg _))
  { toFun := fun l ↦ mildVariation1 S F (u x) l t
    map_add' := fun l₁ l₂ ↦ by
      have h12 := isMildSemilinearSolution_mildVariation1 S
        (hF.contDiff.of_le (by norm_num)) hL_nn hF1 hux.continuous (l₁ + l₂)
      have hadd := isMildSemilinearSolution_mildVariation1_add b hev
        (hF.contDiff.of_le (by norm_num)) hL_nn hF1 hux.continuous l₁ l₂
      exact congrFun (h12.unique hFd_cont hL_nn hFd_lip hadd) t
    map_smul' := fun c l ↦ by
      have hsc := isMildSemilinearSolution_mildVariation1 S
        (hF.contDiff.of_le (by norm_num)) hL_nn hF1 hux.continuous (c • l)
      have hsmul := isMildSemilinearSolution_mildVariation1_smul b hev
        (hF.contDiff.of_le (by norm_num)) hL_nn hF1 hux.continuous c l
      exact congrFun (hsc.unique hFd_cont hL_nn hFd_lip hsmul) t }

/-- Operator-norm bound for `mildVariation1Linear` under spectral dissipativity. -/
lemma mildVariation1_norm_bound {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {lam K : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam)
    {F : H → H} (hF : ContDiff.IsContDiffBounded 2 F)
    (hF_diss : ∀ x y : H, ⟪x - y, F x - F y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    {z : ℝ≥0 → H} (hz : Continuous z) (x : H) (t : ℝ≥0) (l : H) :
    ‖mildVariation1Linear b hev hF hz x t l‖ ≤
      Real.exp (-(lam - K) * (t : ℝ)) * ‖l‖ := by
  have hF1 := ContDiff.norm_fderiv_le_contDiffBoundedSeminorm hF (by norm_num)
  have hL_nn := ContDiff.contDiffBoundedSeminorm_nonneg 2 F
  have hux := isMildSemilinearSolution_of_isContDiffBounded b hev hF hz x
  exact norm_mildVariation1_le_exp b hev hge hlam hL_nn (hF.contDiff.of_le (by norm_num))
    hF1 hF_diss hux.continuous l t

/-- Continuous linear map realizing the first spatial variation
`l ↦ mildVariation1 (b.spectralSemigroup ev hev) F (u x) l t`. -/
def mildVariation1CLM {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {lam K : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam)
    {F : H → H} (hF : ContDiff.IsContDiffBounded 2 F)
    (hF_diss : ∀ x y : H, ⟪x - y, F x - F y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    {z : ℝ≥0 → H} (hz : Continuous z) (x : H) (t : ℝ≥0) : H →L[ℝ] H :=
  (mildVariation1Linear b hev hF hz x t).mkContinuous
    (Real.exp (-(lam - K) * (t : ℝ)))
    (mildVariation1_norm_bound b hev hge hlam hF hF_diss hz x t)

/-- Pointwise evaluation of `mildVariation1CLM` as `mildVariation1`. -/
@[simp]
theorem mildVariation1CLM_apply {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {lam K : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam)
    {F : H → H} (hF : ContDiff.IsContDiffBounded 2 F)
    (hF_diss : ∀ x y : H, ⟪x - y, F x - F y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    {z : ℝ≥0 → H} (hz : Continuous z) (x : H) (t : ℝ≥0) (l : H) :
    mildVariation1CLM b hev hge hlam hF hF_diss hz x t l =
      mildVariation1 (b.spectralSemigroup ev hev) F
        (mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F) x z) l t := by
  rw [mildVariation1CLM, LinearMap.mkContinuous_apply, mildVariation1Linear]; rfl

/-- **Fréchet differentiability of the spectral mild semilinear solution map**: for fixed `t : ℝ≥0`
and continuous perturbation `z`,
`x ↦ mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F) x z t`
has Fréchet derivative `mildVariation1CLM b hev hge hlam hF hF_diss hz x t` at `x`. -/
theorem hasFDerivAt_mildSemilinearSolution {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {lam K : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam) (hc_pos : 0 < lam - K)
    {F : H → H} (hF : ContDiff.IsContDiffBounded 2 F)
    (hF_diss : ∀ x y : H, ⟪x - y, F x - F y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    {z : ℝ≥0 → H} (hz : Continuous z) (x : H) (t : ℝ≥0) :
    let S := b.spectralSemigroup ev hev
    let u := fun y : H ↦ mildSemilinearSolution S (fun _ ↦ F) y z
    HasFDerivAt (fun y : H ↦ u y t)
      (mildVariation1CLM b hev hge hlam hF hF_diss hz x t) x := by
  dsimp only
  -- Step 1: Set up the base mild solution `u x` and reduce Fréchet differentiability to `O(‖y‖²)`.
  let S := b.spectralSemigroup ev hev
  let u := fun y : H ↦ mildSemilinearSolution S (fun _ ↦ F) y z
  have hF1 := ContDiff.norm_fderiv_le_contDiffBoundedSeminorm hF (by norm_num)
  let M := ContDiff.contDiffBoundedSeminorm 2 F
  have hM_nn : 0 ≤ M := ContDiff.contDiffBoundedSeminorm_nonneg 2 F
  have hFc : Continuous (Function.uncurry (fun (_ : ℝ≥0) (y : H) ↦ F y)) :=
    hF.contDiff.continuous.comp continuous_snd
  have hux := isMildSemilinearSolution_of_isContDiffBounded b hev hF hz x
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := M / (2 * (lam - K))
  have hlo : (fun y : H ↦ ‖y‖ ^ 2) =o[𝓝 (0 : H)] (fun y : H ↦ y) := by
    have h1 : (fun r : ℝ ↦ r ^ 2) =o[𝓝 (0 : ℝ)] (fun r : ℝ ↦ r) :=
      Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)
    rw [← Asymptotics.isLittleO_norm_right]
    exact h1.comp_tendsto (continuous_norm.tendsto' (0 : H) 0 norm_zero)
  refine (Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun y ↦ ?_)).trans_isLittleO hlo
  -- Step 2: Show `d s = u (x + y) s - u x s - η s` solves a forced linear mild equation.
  have huy := isMildSemilinearSolution_of_isContDiffBounded b hev hF hz (x + y)
  have hη := isMildSemilinearSolution_mildVariation1 S (hF.contDiff.of_le (by norm_num))
    hM_nn hF1 hux.continuous y
  let d : ℝ≥0 → H := fun s ↦ u (x + y) s - u x s - mildVariation1 S F (u x) y s
  let g : ℝ≥0 → H := fun s ↦
    F (u (x + y) s) - F (u x s) - fderiv ℝ F (u x s) (u (x + y) s - u x s)
  have hd_sol : IsMildSemilinearSolution S (fun s v ↦ fderiv ℝ F (u x s) v + g s) 0 0 d := by
    refine ⟨(huy.continuous.sub hux.continuous).sub hη.continuous, fun s ↦ ?_⟩
    have hs1 := huy.eq_at s; have hs2 := hux.eq_at s; have hs3 := hη.eq_at s
    rw [mildSemilinearPicard_apply] at hs1 hs2 hs3 ⊢
    have hi1 := (continuous_spectral_duhamel b ev hev
      (hF.contDiff.continuous.comp (huy.continuous.comp continuous_real_toNNReal))
      (s : ℝ)).intervalIntegrable (μ := volume) 0 (s : ℝ)
    have hi2 := (continuous_spectral_duhamel b ev hev
      (hF.contDiff.continuous.comp (hux.continuous.comp continuous_real_toNNReal))
      (s : ℝ)).intervalIntegrable (μ := volume) 0 (s : ℝ)
    have hi3 := (continuous_spectral_duhamel b ev hev
      ((continuous_fderiv_eval (hF.contDiff.of_le (by norm_num)) hux.continuous).comp
        (continuous_real_toNNReal.prodMk (hη.continuous.comp continuous_real_toNNReal)))
      (s : ℝ)).intervalIntegrable (μ := volume) 0 (s : ℝ)
    dsimp only [S, d, u, Function.comp_apply,
      Function.uncurry_apply_pair] at hi1 hi2 hi3 hs1 hs2 hs3 ⊢
    rw [hs1, hs2, hs3]
    simp only [b.spectralSemigroup_realOperator, Pi.zero_apply, map_zero, sub_self, add_zero]
    rw [map_add (b.spectralSemigroup ev hev s)]
    have hint : (∫ r : ℝ in (0 : ℝ)..(s : ℝ),
          b.spectralSemigroupOp ev hev ((s : ℝ) - r)
            (F (mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F)
              (x + y) z r.toNNReal))) -
        (∫ r : ℝ in (0 : ℝ)..(s : ℝ),
          b.spectralSemigroupOp ev hev ((s : ℝ) - r)
            (F (mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F) x z r.toNNReal))) -
        (∫ r : ℝ in (0 : ℝ)..(s : ℝ),
          b.spectralSemigroupOp ev hev ((s : ℝ) - r)
            (fderiv ℝ F (mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F)
              x z r.toNNReal)
              (mildVariation1 (b.spectralSemigroup ev hev) F
                (mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F) x z)
                y r.toNNReal))) =
        ∫ r : ℝ in (0 : ℝ)..(s : ℝ),
          b.spectralSemigroupOp ev hev ((s : ℝ) - r)
            (fderiv ℝ F (mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F)
              x z r.toNNReal)
              (mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F)
                  (x + y) z r.toNNReal -
                mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F) x z r.toNNReal -
                mildVariation1 (b.spectralSemigroup ev hev) F
                  (mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F) x z)
                  y r.toNNReal) +
              g r.toNNReal) := by
      rw [← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [← map_sub, ← map_sub]; congr 1; dsimp [g]; rw [map_sub, map_sub]; abel
    have hkill : ∀ a1 a2 a3 a4 a5 a6 c : H,
        (a3 - a4 - a5 = a6) →
        ((a1 + a2 + a3 + c) - (a1 + a4 + c) - (a2 + a5) = 0 + a6) := by
      intro a1 a2 a3 a4 a5 a6 c h; rw [zero_add, ← h]; abel
    exact hkill _ _ _ _ _ _ _ hint
  -- Step 3: Bound the Taylor remainder `g s` uniformly by `(M / 2) * ‖y‖²` and conclude.
  have hg_cont : Continuous g :=
    ((hF.contDiff.continuous.comp huy.continuous).sub
      (hF.contDiff.continuous.comp hux.continuous)).sub
      ((continuous_fderiv_eval (hF.contDiff.of_le (by norm_num)) hux.continuous).comp
        (continuous_id.prodMk (huy.continuous.sub hux.continuous)))
  have hg_bd : ∀ s : ℝ≥0, ‖g s‖ ≤ (M / 2 * ‖y‖ ^ 2) * Real.exp (-(0 : ℝ) * (s : ℝ)) :=
    fun s ↦ by
    have hrem : ‖g s‖ ≤ (M / 2) * ‖u (x + y) s - u x s‖ ^ 2 := by
      simpa [g, Convex.taylorRemainder_def] using
        Convex.norm_taylorRemainder_le_of_convex isOpen_univ hF.contDiff.contDiffOn convex_univ
          (Set.subset_univ _)
          (fun z _ ↦ ContDiff.norm_fderiv_two_le_contDiffBoundedSeminorm hF le_rfl z)
          (Set.mem_univ (u (x + y) s)) (Set.mem_univ (u x s))
    have hdiff := norm_sub_le_exp_of_isMildSemilinearSolution b hev hge hlam
      hFc (fun _ ↦ hF_diss) huy hux s
    rw [add_sub_cancel_left] at hdiff
    have hexp1 : Real.exp (-(lam - K) * (s : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg, hc_pos])
    have hdiff1 : ‖u (x + y) s - u x s‖ ≤ ‖y‖ :=
      hdiff.trans (mul_le_of_le_one_left (norm_nonneg _) hexp1)
    have hsq : ‖u (x + y) s - u x s‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      nlinarith [norm_nonneg (u (x + y) s - u x s), norm_nonneg y]
    simpa using hrem.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hsq := norm_linear_forcing_mild_le b hev hge hlam (hF.contDiff.of_le (by norm_num))
    hF_diss hux.continuous hg_cont hd_sol hc_pos hg_bd t
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero,
    mul_one, zero_add, sub_zero] at hsq
  have hsq' : ‖d t‖ ^ 2 ≤ (C * ‖y‖ ^ 2) ^ 2 :=
    hsq.trans_eq (by dsimp [C]; field_simp [hc_pos.ne'])
  simpa [d, mildVariation1CLM_apply, Real.norm_of_nonneg (sq_nonneg ‖y‖)] using
    le_of_sq_le_sq hsq' (by positivity)

end SpectralVariations

/-! ### 3. Domain-Authentic `[Nontrivial]` Witness -/

section Witnesses

private theorem witness_variational_mild_l2 (x₀ l : lp (fun _ : ℕ ↦ ℝ) 2) (t : ℝ≥0) :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
    let ev : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
    let hev : ∀ k, 0 ≤ ev k := fun _ ↦ sq_nonneg _
    let F : H → H := fun _ ↦ b 0
    let u := fun y : H ↦ mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ ↦ F) y 0
    Nontrivial H ∧
    (∃ D : H →L[ℝ] H,
      (∀ v : H, D v = mildVariation1 (b.spectralSemigroup ev hev) F (u x₀) v t) ∧
      HasFDerivAt (fun y : H ↦ u y t) D x₀) ∧
    ‖mildVariation1 (b.spectralSemigroup ev hev) F (u x₀) l t‖ ≤
      Real.exp (-(1 : ℝ) * (t : ℝ)) * ‖l‖ := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
  let ev : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ sq_nonneg _
  let F : H → H := fun _ ↦ b 0
  have hnt : Nontrivial H := ⟨b 0, 0, fun h ↦ by
    have hn : ‖b 0‖ = ‖(0 : H)‖ := congrArg norm h
    simp [b.orthonormal.1 0] at hn⟩
  have hF_bd : ContDiff.IsContDiffBounded 2 F := ContDiff.isContDiffBounded_const 2 (b 0)
  have hF_diss : ∀ x y : H, ⟪x - y, F x - F y⟫_ℝ ≤ (0 : ℝ) * ‖x - y‖ ^ 2 := fun x y ↦ by
    simp [F]
  have hge : ∀ k, (1 : ℝ) ≤ ev k := fun k ↦
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hc_pos : (0 : ℝ) < 1 - (0 : ℝ) := by norm_num
  have hd := hasFDerivAt_mildSemilinearSolution b hev hge zero_le_one hc_pos hF_bd hF_diss
    (z := (0 : ℝ≥0 → H)) continuous_const x₀ t
  have hF1 := ContDiff.norm_fderiv_le_contDiffBoundedSeminorm hF_bd (by norm_num)
  have hL_nn := ContDiff.contDiffBoundedSeminorm_nonneg 2 F
  have hux := isMildSemilinearSolution_of_isContDiffBounded b hev hF_bd
    (z := (0 : ℝ≥0 → H)) continuous_const x₀
  have hvar := norm_mildVariation1_le_exp b hev hge zero_le_one hL_nn
    (hF_bd.contDiff.of_le (by norm_num)) hF1 hF_diss hux.continuous l t
  rw [show -(1 - (0 : ℝ)) * (t : ℝ) = -(1 : ℝ) * (t : ℝ) by ring] at hvar
  exact ⟨hnt, ⟨mildVariation1CLM b hev hge zero_le_one hF_bd hF_diss continuous_const x₀ t,
    fun v ↦ mildVariation1CLM_apply b hev hge zero_le_one hF_bd hF_diss continuous_const x₀ t v,
    hd⟩, hvar⟩

end Witnesses

end PaperLib.ProbabilityTheory
