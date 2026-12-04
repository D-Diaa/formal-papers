/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.GraphHardy
public import PaperLib.Analysis.EllipticBoundarySystems.NitscheDistance
public import PaperLib.Analysis.EllipticBoundarySystems.WholeSpaceKorn

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nitsche Strain-Preserving Extension and Epigraph Korn Inequality

Pure-proof under standard Lean axioms of Nitsche's (1981) Korn inequality on the epigraph of a
globally Lipschitz
function `φ : E → ℝ`:

Using the `C²` Nitsche regularized distance `ψ` from `exists_nitscheRegularizedDistance`, we
reflect a compactly supported `C¹` vector field `w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)` across
the graph `{z | z.fst = φ z.snd}` via
`nitscheExt φ ψ w z = 2 w(Φ₁ z) - w(Φ₂ z) + 4 ⟪w(Φ₁ z) - w(Φ₂ z), e₀⟫ ∇ψ(z)`.
This extension is continuous across the graph, compactly supported, globally Lipschitz
(`lipschitzWith_of_continuous_of_norm_fderiv_le_graph`), and satisfies an exact symmetric-strain
pullback identity cancelling all skew-symmetric derivatives of `w`. Combining 1D vertical FTC,
change of variables, Hardy's `L²` inequality (`integral_hardy_Ioi_sq_le`), and whole-space Korn
(`integral_hsNormSq_le_two_mul_symm_of_lipschitz`) yields `epigraph_korn_inequality`.

## Main declarations

* `TauCeti.PDE.epigraph_korn_inequality`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section EpigraphKorn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fubini theorem on `WithLp 2 (ℝ × E)` integrating out the vertical coordinate first. -/
private theorem integral_withLp_prod_eq_iterated [MeasurableSpace E] [BorelSpace E]
    {F : WithLp 2 (ℝ × E) → ℝ} (hF : Integrable F volume) :
    ∫ z : WithLp 2 (ℝ × E), F z =
      ∫ y : E, ∫ t : ℝ, F (WithLp.toLp 2 (t, y)) := by
  let e : WithLp 2 (ℝ × E) ≃ᵐ ℝ × E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := WithLp.volume_preserving_ofLp ℝ E
  have h1 : ∫ z : WithLp 2 (ℝ × E), F z = ∫ p : ℝ × E, F (WithLp.toLp 2 p) := by
    have := hmp.integral_comp' (fun p : ℝ × E ↦ F (WithLp.toLp 2 p))
    simpa [e] using this
  have hF' : Integrable (fun p : ℝ × E ↦ F (WithLp.toLp 2 p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcomp_eq : (fun p : ℝ × E ↦ F (WithLp.toLp 2 p)) ∘ e = F :=
      funext fun z ↦ by simp [e]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).1 (by rwa [hcomp_eq])
  rw [h1, Measure.volume_eq_prod]
  exact integral_prod_symm _ hF'

/-- The `y`-slice integral `y ↦ ∫ t, F (t, y)` is integrable on `E` when `F` is integrable on
`WithLp 2 (ℝ × E)`. -/
private theorem integrable_slice_withLp_prod [MeasurableSpace E] [BorelSpace E]
    {F : WithLp 2 (ℝ × E) → ℝ} (hF : Integrable F volume) :
    Integrable (fun y : E ↦ ∫ t : ℝ, F (WithLp.toLp 2 (t, y))) volume := by
  let e : WithLp 2 (ℝ × E) ≃ᵐ ℝ × E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := WithLp.volume_preserving_ofLp ℝ E
  have hF' : Integrable (fun p : ℝ × E ↦ F (WithLp.toLp 2 p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcomp_eq : (fun p : ℝ × E ↦ F (WithLp.toLp 2 p)) ∘ e = F :=
      funext fun z ↦ by simp [e]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).1 (by rwa [hcomp_eq])
  exact hF'.integral_prod_right

/-- Unit vertical basis vector `(1, 0)` in `WithLp 2 (ℝ × E)`. -/
private abbrev vertUnit (E : Type*) [Zero E] : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 ((1 : ℝ), (0 : E))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem norm_vertUnit : ‖vertUnit E‖ = 1 := by
  simp [vertUnit, WithLp.norm_toLp_fst]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem abs_le_norm_toLp2 (s : ℝ) (y : E) : |s| ≤ ‖WithLp.toLp 2 (s, y)‖ := by
  have hsq : ‖WithLp.toLp 2 (s, y)‖ ^ 2 = ‖s‖ ^ 2 + ‖y‖ ^ 2 := by
    simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (s, y))
  rw [← Real.norm_eq_abs]
  exact le_of_sq_le_sq (by nlinarith [hsq, sq_nonneg ‖y‖]) (norm_nonneg _)

/-- Vertical Nitsche reflection map `z ↦ z + (c * ψ z) • e₀`. -/
private abbrev reflMap (ψ : WithLp 2 (ℝ × E) → ℝ) (c : ℝ) (z : WithLp 2 (ℝ × E)) :
    WithLp 2 (ℝ × E) :=
  z + (c * ψ z) • vertUnit E

/-- Differential of `reflMap ψ c` at `z`: `id + (c • Dψ z).smulRight e₀`. -/
private abbrev reflDMap (ψ : WithLp 2 (ℝ × E) → ℝ) (c : ℝ) (z : WithLp 2 (ℝ × E)) :
    WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
  ContinuousLinearMap.id ℝ _ + (c • fderiv ℝ ψ z).smulRight (vertUnit E)

/-- Nitsche reflection extension of `w` below the graph of `φ` using regularized distance `ψ`. -/
private def nitscheExt (φ : E → ℝ) (ψ : WithLp 2 (ℝ × E) → ℝ)
    (w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) (z : WithLp 2 (ℝ × E)) :
    WithLp 2 (ℝ × E) :=
  if z.fst < φ z.snd then
    let e₀ := vertUnit E
    let z₁ := reflMap ψ 2 z
    let z₂ := reflMap ψ 4 z
    let g := (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm (fderiv ℝ ψ z)
    (2 : ℝ) • w z₁ - w z₂ + (4 * ⟪w z₁ - w z₂, e₀⟫_ℝ) • g
  else w z

omit [FiniteDimensional ℝ E] in
/-- Pointwise inner-product derivative of `q ↦ ⟪w (reflMap ψ c q), reflDMap ψ c q h₂⟫`
at a point `z` where `ψ` is `C²` and `w` is `C¹`. -/
private theorem hasFDerivAt_pullback_inner_term
    {ψ : WithLp 2 (ℝ × E) → ℝ} {w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    {z : WithLp 2 (ℝ × E)} (hψ : ContDiffAt ℝ 2 ψ z) (hw : ContDiff ℝ 1 w)
    (c : ℝ) (h₂ : WithLp 2 (ℝ × E)) :
    HasFDerivAt (fun q ↦ ⟪w (reflMap ψ c q), reflDMap ψ c q h₂⟫_ℝ)
      ((innerSL ℝ (reflDMap ψ c z h₂)).comp ((fderiv ℝ w (reflMap ψ c z)).comp (reflDMap ψ c z)) +
        (c * ⟪w (reflMap ψ c z), vertUnit E⟫_ℝ) •
          ((ContinuousLinearMap.apply ℝ ℝ h₂).comp (fderiv ℝ (fderiv ℝ ψ) z))) z := by
  have hψ_diff : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
    (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have hDψ_diff : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) z) z :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hΦ_diff : HasFDerivAt (reflMap ψ c) (reflDMap ψ c z) z :=
    (hasFDerivAt_id z).fun_add ((hψ_diff.const_mul c).smul_const (vertUnit E))
  have hwΦ_diff : HasFDerivAt (fun q ↦ w (reflMap ψ c q))
      ((fderiv ℝ w (reflMap ψ c z)).comp (reflDMap ψ c z)) z :=
    ((hw.differentiable one_ne_zero (reflMap ψ c z)).hasFDerivAt).comp z hΦ_diff
  have hDΦh₂_diff : HasFDerivAt (fun q ↦ reflDMap ψ c q h₂)
      ((c • ((ContinuousLinearMap.apply ℝ ℝ h₂).comp
        (fderiv ℝ (fderiv ℝ ψ) z))).smulRight (vertUnit E)) z := by
    have hscal : HasFDerivAt (fun q ↦ c * fderiv ℝ ψ q h₂)
        (c • ((ContinuousLinearMap.apply ℝ ℝ h₂).comp (fderiv ℝ (fderiv ℝ ψ) z))) z :=
      (((ContinuousLinearMap.apply ℝ ℝ h₂).hasFDerivAt.comp z hDψ_diff).const_mul c)
    simpa [reflDMap, add_comm] using (hscal.smul_const (vertUnit E)).const_add h₂
  have hprod := hwΦ_diff.inner ℝ hDΦh₂_diff
  refine hprod.congr_fderiv ?_
  ext h₁
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.apply_apply, fderivInnerCLM_apply, innerSL_apply_apply,
    inner_smul_right, smul_eq_mul]
  have hcomm := real_inner_comm (fderiv ℝ w (reflMap ψ c z) (reflDMap ψ c z h₁)) (reflDMap ψ c z h₂)
  change _ + ⟪fderiv ℝ w (reflMap ψ c z) (reflDMap ψ c z h₁), reflDMap ψ c z h₂⟫_ℝ =
    ⟪reflDMap ψ c z h₂, fderiv ℝ w (reflMap ψ c z) (reflDMap ψ c z h₁)⟫_ℝ + _
  rw [hcomm]
  ring

/-- Operator-norm bound via inner products. -/
private theorem opNorm_le_of_abs_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →L[ℝ] H} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ h₁ h₂ : H, |⟪A h₁, h₂⟫_ℝ| ≤ M * ‖h₁‖ * ‖h₂‖) :
    ‖A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound A hM fun h₁ ↦ ?_
  by_cases h0 : ‖A h₁‖ = 0
  · rw [h0]; exact mul_nonneg hM (norm_nonneg _)
  · have hpos : 0 < ‖A h₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hself := h h₁ (A h₁)
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hself
    exact le_of_mul_le_mul_right hself hpos

/-- 1D vertical FTC bound along `e₀`: `|⟪w (z + 2 ψz • e₀) - w (z + 4 ψz • e₀), e₀⟫|` is bounded
by the integral of `‖symmPartOp (fderiv ℝ w)‖` over `[0, 7 (φ z.snd - z.fst)]`. -/
private theorem abs_inner_sub_le_vertical_symm_integral
    {φ : E → ℝ} {w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hw : ContDiff ℝ 1 w)
    {z : WithLp 2 (ℝ × E)} {ψz : ℝ} (hz : z.fst < φ z.snd)
    (hψ_lo : (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ ψz)
    (hψ_hi : ψz ≤ 2 * (φ z.snd - z.fst)) :
    |⟪w (z + (2 * ψz) • vertUnit E) - w (z + (4 * ψz) • vertUnit E), vertUnit E⟫_ℝ| ≤
      ∫ u in (0 : ℝ)..(7 * (φ z.snd - z.fst)),
        ‖symmPartOp (fderiv ℝ w (WithLp.toLp 2 (φ z.snd + u, z.snd)))‖ := by
  let e₀ := vertUnit E
  have hψ_pos : 0 < ψz := by linarith
  have he₀_norm : ‖e₀‖ = 1 := norm_vertUnit
  let g : ℝ → ℝ := fun s ↦ ⟪e₀, w (z + s • e₀)⟫_ℝ
  let g' : ℝ → ℝ := fun s ↦ ⟪e₀, fderiv ℝ w (z + s • e₀) e₀⟫_ℝ
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • e₀) e₀ s := by
      simpa using ((hasDerivAt_id s).smul_const e₀).const_add z
    have hcomp :=
      ((hw.differentiable one_ne_zero (z + s • e₀)).hasFDerivAt).comp_hasDerivAt s hline
    exact ((innerSL ℝ e₀).hasFDerivAt).comp_hasDerivAt s hcomp
  have hg'_cont : Continuous g' := by
    have hcont_fd : Continuous (fderiv ℝ w) := hw.continuous_fderiv one_ne_zero
    have hline_cont : Continuous (fun s : ℝ ↦ z + s • e₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact Continuous.inner continuous_const
      (((ContinuousLinearMap.apply ℝ (WithLp 2 (ℝ × E)) e₀).continuous).comp
        (hcont_fd.comp hline_cont))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hg_deriv s) (hg'_cont.intervalIntegrable (2 * ψz) (4 * ψz))
  have hsub : ⟪w (z + (2 * ψz) • e₀) - w (z + (4 * ψz) • e₀), e₀⟫_ℝ =
      -(g (4 * ψz) - g (2 * ψz)) := by
    rw [real_inner_comm, inner_sub_right]; dsimp [g]; ring
  let S : ℝ → ℝ := fun u ↦ ‖symmPartOp (fderiv ℝ w (WithLp.toLp 2 (φ z.snd + u, z.snd)))‖
  have hS_cont : Continuous S := by
    have hcont_fd : Continuous (fderiv ℝ w) := hw.continuous_fderiv one_ne_zero
    have hpath : Continuous (fun u : ℝ ↦ WithLp.toLp 2 (φ z.snd + u, z.snd)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        ((continuous_const.add continuous_id).prodMk continuous_const)
    exact (continuous_symmPartOp.comp (hcont_fd.comp hpath)).norm
  have hS_nonneg : ∀ u, 0 ≤ S u := fun _ ↦ norm_nonneg _
  have hshift_eq : ∀ s : ℝ,
      z + s • e₀ = WithLp.toLp 2 (φ z.snd + (s - (φ z.snd - z.fst)), z.snd) := fun s ↦ by
    apply (WithLp.ext_iff 2).2; ext1
    · change z.fst + s * 1 = φ z.snd + (s - (φ z.snd - z.fst)); ring
    · change z.snd + s • (0 : E) = z.snd; simp
  have hg'_le : ∀ s : ℝ, |g' s| ≤ S (s - (φ z.snd - z.fst)) := fun s ↦ by
    have hsymm_diag : g' s = ⟪symmPartOp (fderiv ℝ w (z + s • e₀)) e₀, e₀⟫_ℝ := by
      rw [inner_symmPartOp, real_inner_comm e₀ (fderiv ℝ w (z + s • e₀) e₀)]
      change ⟪e₀, fderiv ℝ w (z + s • e₀) e₀⟫_ℝ =
        (1 / 2 : ℝ) * (⟪e₀, fderiv ℝ w (z + s • e₀) e₀⟫_ℝ + ⟪e₀, fderiv ℝ w (z + s • e₀) e₀⟫_ℝ)
      ring
    rw [hsymm_diag, hshift_eq s]
    calc |⟪symmPartOp (fderiv ℝ w (WithLp.toLp 2 (φ z.snd + (s - (φ z.snd - z.fst)), z.snd)))
            e₀, e₀⟫_ℝ|
        ≤ ‖symmPartOp (fderiv ℝ w (WithLp.toLp 2 (φ z.snd + (s - (φ z.snd - z.fst)), z.snd)))
            e₀‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
      _ ≤ (S (s - (φ z.snd - z.fst)) * ‖e₀‖) * ‖e₀‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ e₀) (norm_nonneg _)
      _ = S (s - (φ z.snd - z.fst)) := by rw [he₀_norm, mul_one, mul_one]
  set a := 2 * ψz - (φ z.snd - z.fst)
  set b := 4 * ψz - (φ z.snd - z.fst)
  have ha_pos : 0 ≤ a := by dsimp [a]; linarith
  have hb_le : b ≤ 7 * (φ z.snd - z.fst) := by dsimp [b]; linarith
  calc |⟪w (z + (2 * ψz) • e₀) - w (z + (4 * ψz) • e₀), e₀⟫_ℝ|
      = |∫ s in (2 * ψz)..(4 * ψz), g' s| := by rw [hsub, abs_neg, hftc]
    _ ≤ ∫ s in (2 * ψz)..(4 * ψz), |g' s| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (by linarith : 2 * ψz ≤ 4 * ψz)
            (f := g')
    _ ≤ ∫ s in (2 * ψz)..(4 * ψz), S (s - (φ z.snd - z.fst)) :=
        intervalIntegral.integral_mono_on (by linarith) (hg'_cont.abs.intervalIntegrable _ _)
          ((hS_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
          fun s _ ↦ hg'_le s
    _ = ∫ u in a..b, S u :=
        intervalIntegral.integral_comp_sub_right S (φ z.snd - z.fst)
    _ ≤ ∫ u in (0 : ℝ)..(7 * (φ z.snd - z.fst)), S u := by
        have h1 : ∫ u in a..b, S u ≤ ∫ u in (0 : ℝ)..b, S u := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hS_cont.intervalIntegrable 0 a) (hS_cont.intervalIntegrable a b)]
          exact le_add_of_nonneg_left
            (intervalIntegral.integral_nonneg ha_pos fun u _ ↦ hS_nonneg u)
        have h2 : ∫ u in (0 : ℝ)..b, S u ≤ ∫ u in (0 : ℝ)..(7 * (φ z.snd - z.fst)), S u := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hS_cont.intervalIntegrable 0 b)
            (hS_cont.intervalIntegrable b (7 * (φ z.snd - z.fst)))]
          exact le_add_of_nonneg_right
            (intervalIntegral.integral_nonneg hb_le fun u _ ↦ hS_nonneg u)
        exact h1.trans h2

omit [FiniteDimensional ℝ E] in
/-- 1D integrability of `t ↦ S (t + c * ψ (t, y)) ^ 2` on `Iio (φ y)`. -/
private theorem integrableOn_refl_comp_sq
    {φ : E → ℝ} {ψ : WithLp 2 (ℝ × E) → ℝ} {y : E} {c : ℝ}
    (hc : c = 2 ∨ c = 4)
    (hψ_bd : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ ψ z ∧ ψ z ≤ 2 * (φ z.snd - z.fst))
    (hψ_c2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z)
    {S : ℝ → ℝ} (hS_cont : Continuous S) (hS_cpt : HasCompactSupport S) :
    IntegrableOn (fun t : ℝ ↦ S (t + c * ψ (WithLp.toLp 2 (t, y))) ^ 2) (Iio (φ y)) volume := by
  have hline_cont : Continuous (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  obtain ⟨R, hR⟩ := hS_cpt.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max (|R| + 1) (|φ y| + 1)
  let K : Set ℝ := Icc (φ y - 3 * (M + |φ y|)) (φ y)
  have hcont_on : ContinuousOn
      (fun t : ℝ ↦ S (t + c * ψ (WithLp.toLp 2 (t, y))) ^ 2) (Iio (φ y)) := fun t ht ↦ by
    have hψc : ContinuousAt (fun s : ℝ ↦ ψ (WithLp.toLp 2 (s, y))) t :=
      ContinuousAt.comp (g := ψ) (f := fun s : ℝ ↦ WithLp.toLp 2 (s, y))
        (hψ_c2 (WithLp.toLp 2 (t, y)) ht).continuousAt hline_cont.continuousAt
    exact (hS_cont.pow 2).continuousAt.comp_continuousWithinAt
      (continuousAt_id.add (continuousAt_const.mul hψc)).continuousWithinAt
  have hS2_cpt : HasCompactSupport (fun s : ℝ ↦ S s ^ 2) :=
    hS_cpt.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
  obtain ⟨B, hB⟩ := (hS_cont.pow 2).bddAbove_range_of_hasCompactSupport hS2_cpt
  have hint_K : Integrable (K.indicator fun _ : ℝ ↦ max B 0) (volume.restrict (Iio (φ y))) :=
    (integrable_indicator_iff isCompact_Icc.measurableSet).2
      (integrableOn_const (hs :=
        ((Measure.restrict_apply_le _ _).trans_lt isCompact_Icc.measure_lt_top).ne))
  refine hint_K.mono' (hcont_on.aestronglyMeasurable measurableSet_Iio) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases htK : t ∈ K
  · rw [Set.indicator_of_mem htK]
    exact (hB ⟨_, rfl⟩).trans (le_max_left B 0)
  · rw [Set.indicator_of_notMem htK]
    have hnot : t + c * ψ (WithLp.toLp 2 (t, y)) ∉ tsupport S := fun hmem ↦ by
      have hball : |t + c * ψ (WithLp.toLp 2 (t, y))| ≤ R := by
        simpa [mem_closedBall, dist_zero_right] using hR hmem
      have hlo := (hψ_bd (WithLp.toLp 2 (t, y)) ht).1
      simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hlo
      have hlt : t < φ y := ht
      have hτ_lo : φ y + (1 / 3 : ℝ) * (φ y - t) ≤ t + c * ψ (WithLp.toLp 2 (t, y)) := by
        rcases hc with rfl | rfl <;> linarith
      have hR_le : R ≤ M := le_trans (le_abs_self R) (le_trans (by linarith) (le_max_left _ _))
      have hτ_le : t + c * ψ (WithLp.toLp 2 (t, y)) ≤ M :=
        (le_abs_self _).trans (hball.trans hR_le)
      exact htK ⟨by linarith [le_abs_self (φ y), neg_abs_le (φ y)], hlt.le⟩
    rw [image_eq_zero_of_notMem_tsupport hnot]
    norm_num

omit [FiniteDimensional ℝ E] in
/-- 1D change-of-variables bound for `t ↦ S (t + c * ψ (t, y)) ^ 2` on `Iio (φ y)`. -/
private theorem setIntegral_refl_comp_sq_le
    {φ : E → ℝ} {ψ : WithLp 2 (ℝ × E) → ℝ} {y : E} {c : ℝ}
    (hc : c = 2 ∨ c = 4)
    (hψ_bd : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ ψ z ∧ ψ z ≤ 2 * (φ z.snd - z.fst))
    (hψ_c2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z)
    (hψ_dt : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      (-2 : ℝ) ≤ fderiv ℝ ψ z (vertUnit E) ∧
        fderiv ℝ ψ z (vertUnit E) ≤ -(2 / 3 : ℝ))
    {S : ℝ → ℝ} (hS_cont : Continuous S) (hS_cpt : HasCompactSupport S) :
    ∫ t in Iio (φ y), S (t + c * ψ (WithLp.toLp 2 (t, y))) ^ 2 ≤
      3 * ∫ s in Ioi (φ y), S s ^ 2 := by
  let τ : ℝ → ℝ := fun t ↦ t + c * ψ (WithLp.toLp 2 (t, y))
  let τ' : ℝ → ℝ := fun t ↦ 1 + c * fderiv ℝ ψ (WithLp.toLp 2 (t, y)) (vertUnit E)
  have hτ_deriv : ∀ t ∈ Iio (φ y), HasDerivAt τ (τ' t) t := fun t ht ↦ by
    have hp : (WithLp.toLp 2 (t, y)).fst < φ (WithLp.toLp 2 (t, y)).snd := ht
    have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) (vertUnit E) t := by
      have heq : (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) =
          fun s ↦ WithLp.toLp 2 ((0 : ℝ), y) + s • vertUnit E := by
        funext s; apply (WithLp.ext_iff 2).2; ext1 <;> simp [vertUnit]
      rw [heq]
      simpa using ((hasDerivAt_id t).smul_const (vertUnit E)).const_add
        (WithLp.toLp 2 ((0 : ℝ), y))
    have hψd := ((hψ_c2 _ hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hline
    exact (hasDerivAt_id t).add (hψd.const_mul c)
  have hτ'_neg : ∀ t ∈ Iio (φ y), τ' t ≤ -(1 / 3 : ℝ) := fun t ht ↦ by
    have hdt := (hψ_dt (WithLp.toLp 2 (t, y)) ht).2
    dsimp [τ']
    rcases hc with rfl | rfl <;> linarith
  have hτ_anti : StrictAntiOn τ (Iio (φ y)) :=
    strictAntiOn_of_deriv_neg (convex_Iio (φ y))
      (fun t ht ↦ (hτ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Iio (φ y) := interior_subset ht
        rw [(hτ_deriv t ht').deriv]
        linarith [hτ'_neg t ht'])
  have hτ_img_sub : τ '' Iio (φ y) ⊆ Ioi (φ y) := by
    rintro _ ⟨t, ht, rfl⟩
    have hlo := (hψ_bd (WithLp.toLp 2 (t, y)) ht).1
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hlo
    have hlt : t < φ y := ht
    rw [mem_Ioi]; dsimp [τ]
    rcases hc with rfl | rfl <;> linarith
  have hS2_cpt : HasCompactSupport (fun s : ℝ ↦ S s ^ 2) :=
    hS_cpt.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
  have hS2_int : Integrable (fun s : ℝ ↦ S s ^ 2) volume :=
    (hS_cont.pow 2).integrable_of_hasCompactSupport hS2_cpt
  have hcomp_int : IntegrableOn (fun t : ℝ ↦ S (τ t) ^ 2) (Iio (φ y)) volume :=
    integrableOn_refl_comp_sq hc hψ_bd hψ_c2 hS_cont hS_cpt
  have habs_ge : ∀ t ∈ Iio (φ y), (1 / 3 : ℝ) ≤ |τ' t| := fun t ht ↦ by
    have hneg := hτ'_neg t ht
    rw [abs_of_neg (by linarith)]
    linarith
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Iio (φ y)) (f := τ) (f' := τ') measurableSet_Iio
    (fun t ht ↦ (hτ_deriv t ht).hasDerivWithinAt) hτ_anti.injOn (fun s ↦ S s ^ 2)
  have hjac_int : IntegrableOn (fun t : ℝ ↦ |τ' t| * S (τ t) ^ 2) (Iio (φ y)) volume := by
    have hle_7 : ∀ t ∈ Iio (φ y), |τ' t| ≤ 7 := fun t ht ↦ by
      have hdt := hψ_dt (WithLp.toLp 2 (t, y)) ht
      have hneg := hτ'_neg t ht
      rw [abs_of_neg (by linarith)]
      dsimp [τ']
      rcases hc with rfl | rfl <;> linarith
    have hpath_c : Continuous (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hcont_τ' : ContinuousOn τ' (Iio (φ y)) := fun t ht ↦ by
      have hfd_c : ContinuousAt (fderiv ℝ ψ) (WithLp.toLp 2 (t, y)) :=
        ((hψ_c2 (WithLp.toLp 2 (t, y)) ht).fderiv_right (m := 1) (by norm_num)).continuousAt
      have h1 :
          ContinuousAt (fun s : ℝ ↦ fderiv ℝ ψ (WithLp.toLp 2 (s, y)) (vertUnit E)) t :=
        ContinuousAt.comp (g := ContinuousLinearMap.apply ℝ ℝ (vertUnit E))
          (ContinuousLinearMap.apply ℝ ℝ (vertUnit E)).continuous.continuousAt
          (hfd_c.comp (g := fderiv ℝ ψ) (f := fun s : ℝ ↦ WithLp.toLp 2 (s, y))
            hpath_c.continuousAt)
      exact (continuousAt_const.add (continuousAt_const.mul h1)).continuousWithinAt
    have hcont_Sτ : ContinuousOn (fun t : ℝ ↦ S (τ t) ^ 2) (Iio (φ y)) :=
      fun t ht ↦ (hS_cont.pow 2).continuousAt.comp_continuousWithinAt
        (hτ_deriv t ht).continuousAt.continuousWithinAt
    refine (hcomp_int.const_mul 7).mono'
      (((hcont_τ'.abs).mul hcont_Sτ).aestronglyMeasurable measurableSet_Iio) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hle_7 t ht) (sq_nonneg _)
  have hstep1 : (1 / 3 : ℝ) * ∫ t in Iio (φ y), S (τ t) ^ 2 ≤
      ∫ t in Iio (φ y), |τ' t| * S (τ t) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hcomp_int.const_mul _) hjac_int measurableSet_Iio fun t ht ↦
      mul_le_mul_of_nonneg_right (habs_ge t ht) (sq_nonneg _)
  have hstep2 : ∫ s in τ '' Iio (φ y), S s ^ 2 ≤ ∫ s in Ioi (φ y), S s ^ 2 :=
    setIntegral_mono_set hS2_int.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hτ_img_sub.eventuallySubset
  simp only [smul_eq_mul] at hjac
  linarith

/-- Differentiability and inner-product derivative of `nitscheExt φ ψ w` below the graph. -/
private theorem nitscheExt_neg_diff_and_inner
    {φ : E → ℝ} (hφ : Continuous φ) {ψ : WithLp 2 (ℝ × E) → ℝ}
    (hψ_c2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z)
    {w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hw_c1 : ContDiff ℝ 1 w)
    {z : WithLp 2 (ℝ × E)} (hz : z.fst < φ z.snd) :
    DifferentiableAt ℝ (nitscheExt φ ψ w) z ∧
    (∀ h₁ h₂ : WithLp 2 (ℝ × E),
      ⟪fderiv ℝ (nitscheExt φ ψ w) z h₁, h₂⟫_ℝ =
        2 * ⟪fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₁), reflDMap ψ 2 z h₂⟫_ℝ -
          ⟪fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ +
          4 * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ *
            ⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ) := by
  have hGneg_open : IsOpen {q : WithLp 2 (ℝ × E) | q.fst < φ q.snd} :=
    isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ E).fst
      (hφ.comp (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
  let gradψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
    fun q ↦ (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm (fderiv ℝ ψ q)
  have hdiff : DifferentiableAt ℝ (nitscheExt φ ψ w) z := by
    have hev : nitscheExt φ ψ w =ᶠ[𝓝 z] fun q ↦
        (2 : ℝ) • w (reflMap ψ 2 q) - w (reflMap ψ 4 q) +
          (4 * ⟪w (reflMap ψ 2 q) - w (reflMap ψ 4 q), vertUnit E⟫_ℝ) • gradψ q := by
      filter_upwards [hGneg_open.mem_nhds hz] with q hq
      simp only [nitscheExt, ite_eq_left (show q.fst < φ q.snd from hq), gradψ]
    have hψd : DifferentiableAt ℝ ψ z := (hψ_c2 z hz).differentiableAt (by norm_num)
    have hDψd : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
      ((hψ_c2 z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hΦ₁d : DifferentiableAt ℝ (reflMap ψ 2) z :=
      differentiableAt_id.add ((hψd.const_mul 2).smul_const (vertUnit E))
    have hΦ₂d : DifferentiableAt ℝ (reflMap ψ 4) z :=
      differentiableAt_id.add ((hψd.const_mul 4).smul_const (vertUnit E))
    have hw₁d : DifferentiableAt ℝ (fun q ↦ w (reflMap ψ 2 q)) z :=
      (hw_c1.differentiable one_ne_zero _).comp z hΦ₁d
    have hw₂d : DifferentiableAt ℝ (fun q ↦ w (reflMap ψ 4 q)) z :=
      (hw_c1.differentiable one_ne_zero _).comp z hΦ₂d
    have hgradd : DifferentiableAt ℝ gradψ z :=
      (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.differentiableAt.comp z hDψd
    have hscal : DifferentiableAt ℝ (fun q ↦
        4 * ⟪w (reflMap ψ 2 q) - w (reflMap ψ 4 q), vertUnit E⟫_ℝ) z :=
      ((hw₁d.sub hw₂d).inner ℝ (differentiableAt_const (vertUnit E))).const_mul 4
    exact (((hw₁d.const_smul (2 : ℝ)).sub hw₂d).add (hscal.smul hgradd)).congr_of_eventuallyEq hev
  refine ⟨hdiff, fun h₁ h₂ ↦ ?_⟩
  have hinner_eq : ∀ q : WithLp 2 (ℝ × E), q.fst < φ q.snd →
      ⟪nitscheExt φ ψ w q, h₂⟫_ℝ =
        2 * ⟪w (reflMap ψ 2 q), reflDMap ψ 2 q h₂⟫_ℝ -
          ⟪w (reflMap ψ 4 q), reflDMap ψ 4 q h₂⟫_ℝ :=
    fun q hq ↦ by
      simp only [nitscheExt, ite_eq_left hq, reflDMap, add_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        inner_add_left, inner_sub_left, inner_smul_left, inner_add_right, inner_smul_right,
        conj_trivial, InnerProductSpace.toDual_symm_apply]
      ring
  have hL : HasFDerivAt (fun q ↦ ⟪nitscheExt φ ψ w q, h₂⟫_ℝ)
      ((innerSL ℝ h₂).comp (fderiv ℝ (nitscheExt φ ψ w) z)) z := by
    have h1 := ((innerSL ℝ h₂).hasFDerivAt).comp z hdiff.hasFDerivAt
    have hfun : (fun q ↦ ⟪nitscheExt φ ψ w q, h₂⟫_ℝ) = (innerSL ℝ h₂) ∘ nitscheExt φ ψ w := by
      funext q; simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm h₂]
    rwa [hfun]
  have hR1 := hasFDerivAt_pullback_inner_term (hψ_c2 z hz) hw_c1 2 h₂
  have hR2 := hasFDerivAt_pullback_inner_term (hψ_c2 z hz) hw_c1 4 h₂
  have hR := (hR1.const_mul 2).sub hR2
  have hev : (fun q ↦ ⟪nitscheExt φ ψ w q, h₂⟫_ℝ) =ᶠ[𝓝 z]
      fun q ↦ 2 * ⟪w (reflMap ψ 2 q), reflDMap ψ 2 q h₂⟫_ℝ -
        ⟪w (reflMap ψ 4 q), reflDMap ψ 4 q h₂⟫_ℝ := by
    filter_upwards [hGneg_open.mem_nhds hz] with q hq
    exact hinner_eq q hq
  have heq := congrArg (fun L : WithLp 2 (ℝ × E) →L[ℝ] ℝ ↦ L h₁)
    ((hL.congr_of_eventuallyEq hev.symm).unique hR)
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, add_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply, smul_eq_mul] at heq
  change ⟪h₂, fderiv ℝ (nitscheExt φ ψ w) z h₁⟫_ℝ =
      2 * (⟪reflDMap ψ 2 z h₂, fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₁)⟫_ℝ +
          2 * ⟪w (reflMap ψ 2 z), vertUnit E⟫_ℝ * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂) -
        (⟪reflDMap ψ 4 z h₂, fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₁)⟫_ℝ +
          4 * ⟪w (reflMap ψ 4 z), vertUnit E⟫_ℝ * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂) at heq
  rw [real_inner_comm (fderiv ℝ (nitscheExt φ ψ w) z h₁) h₂,
    real_inner_comm (fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₁)) (reflDMap ψ 2 z h₂),
    real_inner_comm (fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₁))
      (reflDMap ψ 4 z h₂)] at heq
  rw [heq, inner_sub_left]
  ring

/-- Continuity of `nitscheExt φ ψ w` across the graph of `φ`. -/
private theorem nitscheExt_continuous
    {φ : E → ℝ} (hφ : Continuous φ) {ψ : WithLp 2 (ℝ × E) → ℝ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hψ_bd : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ ψ z ∧ ψ z ≤ 2 * (φ z.snd - z.fst))
    (hψ_c2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z)
    (hψ_d1 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ‖fderiv ℝ ψ z‖ ≤ C₁)
    {w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hw_c1 : ContDiff ℝ 1 w) :
    Continuous (nitscheExt φ ψ w) := by
  let H := WithLp 2 (ℝ × E)
  let e₀ := vertUnit E
  have he₀_norm : ‖e₀‖ = 1 := norm_vertUnit
  have hGpos_open : IsOpen {q : H | φ q.snd < q.fst} :=
    isOpen_lt (hφ.comp (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
      (WithLp.prod_continuous_ofLp 2 ℝ E).fst
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hlt : z.fst < φ z.snd
  · exact (nitscheExt_neg_diff_and_inner hφ hψ_c2 hw_c1 hlt).1.continuousAt
  · by_cases hgt : φ z.snd < z.fst
    · have hev : nitscheExt φ ψ w =ᶠ[𝓝 z] w := by
        filter_upwards [hGpos_open.mem_nhds hgt] with q hq
        simp only [nitscheExt, ite_eq_right (not_lt.2 (show φ q.snd < q.fst from hq).le)]
      exact (hw_c1.continuous.continuousAt).congr hev.symm
    · have heq_z : z.fst = φ z.snd := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      have hEw_z : nitscheExt φ ψ w z = w z := by simp only [nitscheExt, ite_eq_right hlt]
      rw [ContinuousAt, hEw_z, Metric.tendsto_nhds]
      intro ε hε
      have hw_at := Metric.tendsto_nhds.1 (hw_c1.continuous.continuousAt (x := z))
      have hδ_pos : 0 < ε / (4 + 8 * C₁) := by positivity
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 (hw_at (ε / (4 + 8 * C₁)) hδ_pos)
      have hgap_cont : Continuous (fun q : H ↦ φ q.snd - q.fst) :=
        (hφ.comp (WithLp.prod_continuous_ofLp 2 ℝ E).snd).sub
          (WithLp.prod_continuous_ofLp 2 ℝ E).fst
      have hgap_z : φ z.snd - z.fst = 0 := by linarith
      have hgap_nhds : ∀ᶠ q in 𝓝 z, |φ q.snd - q.fst| < δ₁ / 16 := by
        have := Metric.tendsto_nhds.1 (hgap_cont.continuousAt (x := z)) (δ₁ / 16) (by positivity)
        simpa [hgap_z, Real.dist_eq] using this
      filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < δ₁ / 2 by positivity),
        hgap_nhds] with q hq_ball hq_gap
      have hdist_qz : dist q z < δ₁ / 2 := by simpa [Metric.mem_ball] using hq_ball
      by_cases hq_lt : q.fst < φ q.snd
      · have hψ_hi := (hψ_bd q hq_lt).2
        have hψ_pos : 0 < ψ q := by linarith [(hψ_bd q hq_lt).1]
        have hgap_lt : φ q.snd - q.fst < δ₁ / 16 := by
          rwa [abs_of_pos (sub_pos.2 hq_lt)] at hq_gap
        let z₁ := q + (2 * ψ q) • e₀
        let z₂ := q + (4 * ψ q) • e₀
        let g := (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ ψ q)
        have hd1 : dist z₁ z < δ₁ := by
          calc dist z₁ z ≤ dist z₁ q + dist q z := dist_triangle _ _ _
            _ = ‖(2 * ψ q) • e₀‖ + dist q z := by simp [z₁, dist_eq_norm]
            _ = 2 * ψ q + dist q z := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀_norm, mul_one]
            _ < δ₁ := by linarith
        have hd2 : dist z₂ z < δ₁ := by
          calc dist z₂ z ≤ dist z₂ q + dist q z := dist_triangle _ _ _
            _ = ‖(4 * ψ q) • e₀‖ + dist q z := by simp [z₂, dist_eq_norm]
            _ = 4 * ψ q + dist q z := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀_norm, mul_one]
            _ < δ₁ := by linarith
        have hw1 : ‖w z₁ - w z‖ < ε / (4 + 8 * C₁) := by simpa [dist_eq_norm] using hδ₁ hd1
        have hw2 : ‖w z₂ - w z‖ < ε / (4 + 8 * C₁) := by simpa [dist_eq_norm] using hδ₁ hd2
        have hw12 : ‖w z₁ - w z₂‖ ≤ ‖w z₁ - w z‖ + ‖w z₂ - w z‖ := by
          calc ‖w z₁ - w z₂‖ = ‖(w z₁ - w z) - (w z₂ - w z)‖ := by abel_nf
            _ ≤ ‖w z₁ - w z‖ + ‖w z₂ - w z‖ := norm_sub_le _ _
        have hgrad_bd : ‖g‖ ≤ C₁ := by
          rw [LinearIsometryEquiv.norm_map]; exact hψ_d1 q hq_lt
        have hdiff : nitscheExt φ ψ w q - w z =
            (2 : ℝ) • (w z₁ - w z) - (w z₂ - w z) + (4 * ⟪w z₁ - w z₂, e₀⟫_ℝ) • g := by
          simp only [nitscheExt, ite_eq_left hq_lt, reflMap, z₁, z₂, g, e₀, smul_sub]
          module
        rw [dist_eq_norm, hdiff]
        have hnorm_tri : ‖(2 : ℝ) • (w z₁ - w z) - (w z₂ - w z) +
            (4 * ⟪w z₁ - w z₂, e₀⟫_ℝ) • g‖ ≤
            2 * ‖w z₁ - w z‖ + ‖w z₂ - w z‖ + 4 * ‖w z₁ - w z₂‖ * C₁ := by
          have hinn : |⟪w z₁ - w z₂, e₀⟫_ℝ| ≤ ‖w z₁ - w z₂‖ := by
            simpa [he₀_norm] using abs_real_inner_le_norm (w z₁ - w z₂) e₀
          calc ‖(2 : ℝ) • (w z₁ - w z) - (w z₂ - w z) + (4 * ⟪w z₁ - w z₂, e₀⟫_ℝ) • g‖
              ≤ ‖(2 : ℝ) • (w z₁ - w z) - (w z₂ - w z)‖ +
                  ‖(4 * ⟪w z₁ - w z₂, e₀⟫_ℝ) • g‖ := norm_add_le _ _
            _ ≤ (‖(2 : ℝ) • (w z₁ - w z)‖ + ‖w z₂ - w z‖) +
                  4 * |⟪w z₁ - w z₂, e₀⟫_ℝ| * ‖g‖ := by
                gcongr
                · exact norm_sub_le _ _
                · rw [norm_smul, Real.norm_eq_abs, abs_mul,
                    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            _ ≤ (2 * ‖w z₁ - w z‖ + ‖w z₂ - w z‖) + 4 * ‖w z₁ - w z₂‖ * C₁ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                have ht3 : 4 * |⟪w z₁ - w z₂, e₀⟫_ℝ| * ‖g‖ ≤ 4 * ‖w z₁ - w z₂‖ * C₁ := by gcongr
                linarith
        have h48 : (0 : ℝ) < 4 + 8 * C₁ := by positivity
        have heq_ε : (4 + 8 * C₁) * (ε / (4 + 8 * C₁)) = ε := by field_simp [h48.ne']
        have h4c : 4 * ‖w z₁ - w z₂‖ * C₁ ≤
            4 * C₁ * ‖w z₁ - w z‖ + 4 * C₁ * ‖w z₂ - w z‖ := by nlinarith [hC₁, hw12]
        have hlt1 : (2 + 4 * C₁) * ‖w z₁ - w z‖ + (1 + 4 * C₁) * ‖w z₂ - w z‖ <
            (3 + 8 * C₁) * (ε / (4 + 8 * C₁)) := by nlinarith
        have hlt2 : (3 + 8 * C₁) * (ε / (4 + 8 * C₁)) < (4 + 8 * C₁) * (ε / (4 + 8 * C₁)) :=
          mul_lt_mul_of_pos_right (by linarith) hδ_pos
        linarith
      · simp only [nitscheExt, ite_eq_right hq_lt]
        exact (hδ₁ (by linarith)).trans_le (div_le_self hε.le (by linarith))

/-- Compact support of `nitscheExt φ ψ w` when `w` has compact support. -/
private theorem nitscheExt_hasCompactSupport
    {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) {ψ : WithLp 2 (ℝ × E) → ℝ}
    (hψ_bd : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ ψ z ∧ ψ z ≤ 2 * (φ z.snd - z.fst))
    {w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hw_cpt : HasCompactSupport w) :
    HasCompactSupport (nitscheExt φ ψ w) := by
  let H := WithLp 2 (ℝ × E)
  let e₀ := vertUnit E
  obtain ⟨R, hR⟩ := hw_cpt.isCompact.isBounded.subset_closedBall (0 : H)
  set R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  set B : ℝ := |φ 0| + (L : ℝ) * R₀
  have hB_nonneg : 0 ≤ B := by positivity
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : H) (4 * R₀ + 4 * B + 1)) fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_cases hlt : z.fst < φ z.snd
  · have hnonzero : w (z + (2 * ψ z) • e₀) ≠ 0 ∨ w (z + (4 * ψ z) • e₀) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hz
      simp [nitscheExt, ite_eq_left hlt, reflMap, e₀, hboth.1, hboth.2]
    have hbound_c : ∀ c : ℝ, (c = 2 ∨ c = 4) → w (z + (c * ψ z) • e₀) ≠ 0 →
        ‖z‖ ≤ 4 * R₀ + 4 * B + 1 := fun c hc hne ↦ by
      have hmem : z + (c * ψ z) • e₀ ∈ closedBall (0 : H) R := hR (subset_tsupport w hne)
      rw [mem_closedBall_zero_iff] at hmem
      have hnorm_R₀ : ‖z + (c * ψ z) • e₀‖ ≤ R₀ := hmem.trans (le_max_left R 0)
      have hsnd : ‖z.snd‖ ≤ R₀ := by
        have h1 : ‖(z + (c * ψ z) • e₀).snd‖ ≤ ‖z + (c * ψ z) • e₀‖ := by
          have := WithLp.prod_norm_sq_eq_of_L2 (z + (c * ψ z) • e₀)
          exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖(z + (c * ψ z) • e₀).fst‖])
            (norm_nonneg _)
        simpa [e₀, vertUnit] using h1.trans hnorm_R₀
      have hφ_bd : |φ z.snd| ≤ B := by
        have hlip : |φ z.snd - φ 0| ≤ (L : ℝ) * ‖z.snd‖ := by
          simpa [Real.dist_eq, dist_zero_right] using hφ.dist_le_mul z.snd 0
        have h1 : |φ z.snd| ≤ |φ 0| + |φ z.snd - φ 0| := by
          simpa using abs_add_le (φ 0) (φ z.snd - φ 0)
        nlinarith [L.coe_nonneg]
      have hfst_hi : (z + (c * ψ z) • e₀).fst ≤ R₀ := by
        have h1 : |(z + (c * ψ z) • e₀).fst| ≤ ‖z + (c * ψ z) • e₀‖ := by
          have := WithLp.prod_norm_sq_eq_of_L2 (z + (c * ψ z) • e₀)
          rw [← Real.norm_eq_abs]
          exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖(z + (c * ψ z) • e₀).snd‖])
            (norm_nonneg _)
        exact (le_abs_self _).trans (h1.trans hnorm_R₀)
      have hfst_lo :
          φ z.snd + (1 / 3 : ℝ) * (φ z.snd - z.fst) ≤ (z + (c * ψ z) • e₀).fst := by
        have hlo := (hψ_bd z hlt).1
        change φ z.snd + (1 / 3 : ℝ) * (φ z.snd - z.fst) ≤ z.fst + c * ψ z * 1
        rcases hc with rfl | rfl <;> linarith
      have hzfst_abs : |z.fst| ≤ 3 * R₀ + 4 * B := by
        rw [abs_le]
        constructor <;> linarith [le_abs_self (φ z.snd), neg_abs_le (φ z.snd)]
      have hsq : ‖z‖ ^ 2 ≤ (4 * R₀ + 4 * B + 1) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
        nlinarith [sq_nonneg |z.fst|, sq_nonneg ‖z.snd‖, abs_nonneg z.fst, norm_nonneg z.snd]
      exact le_of_sq_le_sq hsq (by positivity)
    rcases hnonzero with h1 | h2
    · exact hbound_c 2 (Or.inl rfl) h1
    · exact hbound_c 4 (Or.inr rfl) h2
  · have hwz : w z ≠ 0 := by simpa [nitscheExt, ite_eq_right hlt] using hz
    have hmem : z ∈ closedBall (0 : H) R := hR (subset_tsupport w hwz)
    rw [mem_closedBall_zero_iff] at hmem
    linarith [hmem.trans (le_max_left R 0)]

omit [FiniteDimensional ℝ E] in
/-- Operator norm bound for `id + (c • fderiv ℝ ψ z).smulRight e₀`. -/
private theorem norm_refl_dphi_le {ψ : WithLp 2 (ℝ × E) → ℝ} {C₁ c : ℝ}
    (hc : 0 ≤ c) {z : WithLp 2 (ℝ × E)} (hψ_d1 : ‖fderiv ℝ ψ z‖ ≤ C₁) :
    ‖ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E)) +
      (c • fderiv ℝ ψ z).smulRight (vertUnit E)‖ ≤ 1 + c * C₁ := by
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans hψ_d1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  calc ‖v + (c * fderiv ℝ ψ z v) • vertUnit E‖
      ≤ ‖v‖ + ‖(c * fderiv ℝ ψ z v) • vertUnit E‖ := norm_add_le _ _
    _ = ‖v‖ + c * |fderiv ℝ ψ z v| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, norm_vertUnit, mul_one]
    _ ≤ ‖v‖ + c * (C₁ * ‖v‖) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm (fderiv ℝ ψ z) v).trans
          (mul_le_mul_of_nonneg_right hψ_d1 (norm_nonneg _))
    _ = (1 + c * C₁) * ‖v‖ := by ring

/-- Pointwise derivative norm bound for `nitscheExt φ ψ w` below the graph of `φ`. -/
private theorem nitscheExt_neg_fderiv_norm_le
    {φ : E → ℝ} (hφ : Continuous φ) {ψ : WithLp 2 (ℝ × E) → ℝ} {C₁ C₂ M_Dw : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM_Dw_nonneg : 0 ≤ M_Dw)
    (hψ_bd : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ ψ z ∧ ψ z ≤ 2 * (φ z.snd - z.fst))
    (hψ_c2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z)
    (hψ_d1 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ‖fderiv ℝ ψ z‖ ≤ C₁)
    (hψ_d2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ C₂ / ψ z)
    {w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hw_c1 : ContDiff ℝ 1 w)
    (hM_Dw : ∀ x : WithLp 2 (ℝ × E), ‖fderiv ℝ w x‖ ≤ M_Dw)
    {z : WithLp 2 (ℝ × E)} (hz : z.fst < φ z.snd) :
    DifferentiableAt ℝ (nitscheExt φ ψ w) z ∧
      ‖fderiv ℝ (nitscheExt φ ψ w) z‖ ≤
        (2 * (1 + 2 * C₁) ^ 2 + (1 + 4 * C₁) ^ 2 + 8 * C₂ + 1) * M_Dw := by
  have hnd := nitscheExt_neg_diff_and_inner hφ hψ_c2 hw_c1 hz
  refine ⟨hnd.1, ?_⟩
  refine opNorm_le_of_abs_inner_le (by positivity) fun h₁ h₂ ↦ ?_
  rw [hnd.2 h₁ h₂]
  have hψ_pos : 0 < ψ z := by linarith [(hψ_bd z hz).1]
  have hd1 : ‖reflDMap ψ 2 z‖ ≤ 1 + 2 * C₁ := norm_refl_dphi_le (by norm_num) (hψ_d1 z hz)
  have hd2 : ‖reflDMap ψ 4 z‖ ≤ 1 + 4 * C₁ := norm_refl_dphi_le (by norm_num) (hψ_d1 z hz)
  have ht1 : |⟪fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₁), reflDMap ψ 2 z h₂⟫_ℝ| ≤
      (1 + 2 * C₁) ^ 2 * M_Dw * ‖h₁‖ * ‖h₂‖ := by
    calc |⟪fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₁), reflDMap ψ 2 z h₂⟫_ℝ|
        ≤ ‖fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₁)‖ * ‖reflDMap ψ 2 z h₂‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ w (reflMap ψ 2 z)‖ * ‖reflDMap ψ 2 z h₁‖) * ‖reflDMap ψ 2 z h₂‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (M_Dw * ((1 + 2 * C₁) * ‖h₁‖)) * ((1 + 2 * C₁) * ‖h₂‖) := by
          gcongr
          · exact hM_Dw _
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _))
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _))
      _ = (1 + 2 * C₁) ^ 2 * M_Dw * ‖h₁‖ * ‖h₂‖ := by ring
  have ht2 : |⟪fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ| ≤
      (1 + 4 * C₁) ^ 2 * M_Dw * ‖h₁‖ * ‖h₂‖ := by
    calc |⟪fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ|
        ≤ ‖fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₁)‖ * ‖reflDMap ψ 4 z h₂‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ w (reflMap ψ 4 z)‖ * ‖reflDMap ψ 4 z h₁‖) * ‖reflDMap ψ 4 z h₂‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (M_Dw * ((1 + 4 * C₁) * ‖h₁‖)) * ((1 + 4 * C₁) * ‖h₂‖) := by
          gcongr
          · exact hM_Dw _
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hd2 (norm_nonneg _))
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hd2 (norm_nonneg _))
      _ = (1 + 4 * C₁) ^ 2 * M_Dw * ‖h₁‖ * ‖h₂‖ := by ring
  have hmvt : ‖w (reflMap ψ 2 z) - w (reflMap ψ 4 z)‖ ≤ M_Dw * (2 * ψ z) := by
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hw_c1.differentiable one_ne_zero x)
      (fun x _ ↦ hM_Dw x) convex_univ (mem_univ (reflMap ψ 4 z)) (mem_univ (reflMap ψ 2 z))
    have hdiff_Φ : reflMap ψ 2 z - reflMap ψ 4 z = (-(2 * ψ z)) • vertUnit E := by
      simp only [reflMap]; module
    rw [hdiff_Φ, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * ψ z), norm_vertUnit, mul_one] at h1
    exact h1
  have ht3 : |4 * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ *
      ⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ| ≤
      8 * C₂ * M_Dw * ‖h₁‖ * ‖h₂‖ := by
    have hd2_apply : |fderiv ℝ (fderiv ℝ ψ) z h₁ h₂| ≤ (C₂ / ψ z) * ‖h₁‖ * ‖h₂‖ := by
      calc |fderiv ℝ (fderiv ℝ ψ) z h₁ h₂|
          = ‖fderiv ℝ (fderiv ℝ ψ) z h₁ h₂‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) z h₁‖ * ‖h₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) z‖ * ‖h₁‖) * ‖h₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((C₂ / ψ z) * ‖h₁‖) * ‖h₂‖ := by gcongr; exact hψ_d2 z hz
        _ = (C₂ / ψ z) * ‖h₁‖ * ‖h₂‖ := by ring
    have hinn : |⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ| ≤ M_Dw * (2 * ψ z) := by
      have hcs := abs_real_inner_le_norm (w (reflMap ψ 2 z) - w (reflMap ψ 4 z)) (vertUnit E)
      rw [norm_vertUnit, mul_one] at hcs
      exact hcs.trans hmvt
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc 4 * |fderiv ℝ (fderiv ℝ ψ) z h₁ h₂| *
            |⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ|
        ≤ 4 * ((C₂ / ψ z) * ‖h₁‖ * ‖h₂‖) * (M_Dw * (2 * ψ z)) := by gcongr
      _ = 8 * C₂ * M_Dw * ‖h₁‖ * ‖h₂‖ := by field_simp [hψ_pos.ne']; ring
  calc |2 * ⟪fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₁), reflDMap ψ 2 z h₂⟫_ℝ -
          ⟪fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ +
          4 * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ *
            ⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ|
      ≤ |2 * ⟪fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₁), reflDMap ψ 2 z h₂⟫_ℝ -
          ⟪fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ| +
        |4 * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ *
          ⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ| := abs_add_le _ _
    _ ≤ (2 * |⟪fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₁), reflDMap ψ 2 z h₂⟫_ℝ| +
          |⟪fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ|) +
        |4 * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ *
          ⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ| := by
        gcongr
        have hsub := abs_sub
          (2 * ⟪fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₁), reflDMap ψ 2 z h₂⟫_ℝ)
          ⟪fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ
        rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsub
    _ ≤ (2 * ((1 + 2 * C₁) ^ 2 * M_Dw * ‖h₁‖ * ‖h₂‖) +
          (1 + 4 * C₁) ^ 2 * M_Dw * ‖h₁‖ * ‖h₂‖) +
        8 * C₂ * M_Dw * ‖h₁‖ * ‖h₂‖ := by gcongr
    _ ≤ (2 * (1 + 2 * C₁) ^ 2 + (1 + 4 * C₁) ^ 2 + 8 * C₂ + 1) * M_Dw * ‖h₁‖ * ‖h₂‖ := by
        have hnn : 0 ≤ M_Dw * ‖h₁‖ * ‖h₂‖ := by positivity
        nlinarith

/-- Pointwise symmetric-strain Hilbert--Schmidt bound for `nitscheExt φ ψ w` below the graph. -/
private theorem nitscheExt_neg_symm_hsNormSq_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (ℝ × E)))
    {φ : E → ℝ} (hφ : Continuous φ) {ψ : WithLp 2 (ℝ × E) → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hψ_bd : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ ψ z ∧ ψ z ≤ 2 * (φ z.snd - z.fst))
    (hψ_c2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z)
    (hψ_d1 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ‖fderiv ℝ ψ z‖ ≤ C₁)
    (hψ_d2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ C₂ / ψ z)
    {w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hw_c1 : ContDiff ℝ 1 w)
    {z : WithLp 2 (ℝ × E)} (hz : z.fst < φ z.snd) :
    hsNormSq b (symmPartOp (fderiv ℝ (nitscheExt φ ψ w) z)) ≤
      (Fintype.card ι : ℝ) *
        (3 * (2 * (1 + 2 * C₁) ^ 2) ^ 2 * ‖symmPartOp (fderiv ℝ w (reflMap ψ 2 z))‖ ^ 2 +
          3 * ((1 + 4 * C₁) ^ 2) ^ 2 * ‖symmPartOp (fderiv ℝ w (reflMap ψ 4 z))‖ ^ 2 +
          3 * (42 * C₂) ^ 2 *
            ((∫ u in (0 : ℝ)..(7 * (φ z.snd - z.fst)),
              ‖symmPartOp (fderiv ℝ w (WithLp.toLp 2 (φ z.snd + u, z.snd)))‖) /
              (7 * (φ z.snd - z.fst))) ^ 2) := by
  let A₁ : ℝ := 2 * (1 + 2 * C₁) ^ 2
  let A₂ : ℝ := (1 + 4 * C₁) ^ 2
  let A₃ : ℝ := 42 * C₂
  let S : WithLp 2 (ℝ × E) → ℝ := fun p ↦ ‖symmPartOp (fderiv ℝ w p)‖
  have hgap_pos : 0 < φ z.snd - z.fst := sub_pos.2 hz
  have hψ_pos : 0 < ψ z := by linarith [(hψ_bd z hz).1]
  set I_hardy : ℝ := (∫ u in (0 : ℝ)..(7 * (φ z.snd - z.fst)),
    S (WithLp.toLp 2 (φ z.snd + u, z.snd))) / (7 * (φ z.snd - z.fst))
  have hI_nonneg : 0 ≤ I_hardy := div_nonneg
    (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ norm_nonneg _) (by positivity)
  have hnd := nitscheExt_neg_diff_and_inner hφ hψ_c2 hw_c1 hz
  have hop_le : ‖symmPartOp (fderiv ℝ (nitscheExt φ ψ w) z)‖ ≤
      A₁ * S (reflMap ψ 2 z) + A₂ * S (reflMap ψ 4 z) + A₃ * I_hardy := by
    refine opNorm_le_of_abs_inner_le (by positivity) fun h₁ h₂ ↦ ?_
    have hsymm_eq : ⟪symmPartOp (fderiv ℝ (nitscheExt φ ψ w) z) h₁, h₂⟫_ℝ =
        2 * ⟪symmPartOp (fderiv ℝ w (reflMap ψ 2 z)) (reflDMap ψ 2 z h₁), reflDMap ψ 2 z h₂⟫_ℝ -
          ⟪symmPartOp (fderiv ℝ w (reflMap ψ 4 z)) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ +
          4 * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ *
            ⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ := by
      have hsymm_d2 : fderiv ℝ (fderiv ℝ ψ) z h₂ h₁ = fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ :=
        ((hψ_c2 z hz).isSymmSndFDerivAt (by simp)) h₂ h₁
      rw [inner_symmPartOp, inner_symmPartOp, inner_symmPartOp,
        real_inner_comm (fderiv ℝ (nitscheExt φ ψ w) z h₂) h₁,
        real_inner_comm (fderiv ℝ w (reflMap ψ 2 z) (reflDMap ψ 2 z h₂)) (reflDMap ψ 2 z h₁),
        real_inner_comm (fderiv ℝ w (reflMap ψ 4 z) (reflDMap ψ 4 z h₂)) (reflDMap ψ 4 z h₁),
        hnd.2 h₁ h₂, hnd.2 h₂ h₁, hsymm_d2]
      ring
    rw [hsymm_eq]
    have hd1 : ‖reflDMap ψ 2 z‖ ≤ 1 + 2 * C₁ := norm_refl_dphi_le (by norm_num) (hψ_d1 z hz)
    have hd2 : ‖reflDMap ψ 4 z‖ ≤ 1 + 4 * C₁ := norm_refl_dphi_le (by norm_num) (hψ_d1 z hz)
    have ht1 : |⟪symmPartOp (fderiv ℝ w (reflMap ψ 2 z)) (reflDMap ψ 2 z h₁),
        reflDMap ψ 2 z h₂⟫_ℝ| ≤ (1 + 2 * C₁) ^ 2 * S (reflMap ψ 2 z) * ‖h₁‖ * ‖h₂‖ := by
      calc |⟪symmPartOp (fderiv ℝ w (reflMap ψ 2 z)) (reflDMap ψ 2 z h₁),
              reflDMap ψ 2 z h₂⟫_ℝ|
          ≤ ‖symmPartOp (fderiv ℝ w (reflMap ψ 2 z)) (reflDMap ψ 2 z h₁)‖ *
              ‖reflDMap ψ 2 z h₂‖ := abs_real_inner_le_norm _ _
        _ ≤ (S (reflMap ψ 2 z) * ‖reflDMap ψ 2 z h₁‖) * ‖reflDMap ψ 2 z h₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (S (reflMap ψ 2 z) * ((1 + 2 * C₁) * ‖h₁‖)) * ((1 + 2 * C₁) * ‖h₂‖) := by
            gcongr
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _))
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _))
        _ = (1 + 2 * C₁) ^ 2 * S (reflMap ψ 2 z) * ‖h₁‖ * ‖h₂‖ := by ring
    have ht2 : |⟪symmPartOp (fderiv ℝ w (reflMap ψ 4 z)) (reflDMap ψ 4 z h₁),
        reflDMap ψ 4 z h₂⟫_ℝ| ≤ (1 + 4 * C₁) ^ 2 * S (reflMap ψ 4 z) * ‖h₁‖ * ‖h₂‖ := by
      calc |⟪symmPartOp (fderiv ℝ w (reflMap ψ 4 z)) (reflDMap ψ 4 z h₁),
              reflDMap ψ 4 z h₂⟫_ℝ|
          ≤ ‖symmPartOp (fderiv ℝ w (reflMap ψ 4 z)) (reflDMap ψ 4 z h₁)‖ *
              ‖reflDMap ψ 4 z h₂‖ := abs_real_inner_le_norm _ _
        _ ≤ (S (reflMap ψ 4 z) * ‖reflDMap ψ 4 z h₁‖) * ‖reflDMap ψ 4 z h₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (S (reflMap ψ 4 z) * ((1 + 4 * C₁) * ‖h₁‖)) * ((1 + 4 * C₁) * ‖h₂‖) := by
            gcongr
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hd2 (norm_nonneg _))
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hd2 (norm_nonneg _))
        _ = (1 + 4 * C₁) ^ 2 * S (reflMap ψ 4 z) * ‖h₁‖ * ‖h₂‖ := by ring
    have ht3 : |4 * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ *
        ⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ| ≤
        A₃ * I_hardy * ‖h₁‖ * ‖h₂‖ := by
      have hd2_apply : |fderiv ℝ (fderiv ℝ ψ) z h₁ h₂| ≤ (C₂ / ψ z) * ‖h₁‖ * ‖h₂‖ := by
        calc |fderiv ℝ (fderiv ℝ ψ) z h₁ h₂|
            = ‖fderiv ℝ (fderiv ℝ ψ) z h₁ h₂‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) z h₁‖ * ‖h₂‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) z‖ * ‖h₁‖) * ‖h₂‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ((C₂ / ψ z) * ‖h₁‖) * ‖h₂‖ := by gcongr; exact hψ_d2 z hz
          _ = (C₂ / ψ z) * ‖h₁‖ * ‖h₂‖ := by ring
      have hftc := abs_inner_sub_le_vertical_symm_integral hw_c1 hz
        (hψ_bd z hz).1 (hψ_bd z hz).2
      have hinv_le : (4 * C₂) / ψ z ≤ A₃ / (7 * (φ z.snd - z.fst)) := by
        rw [div_le_div_iff₀ hψ_pos (by positivity)]
        dsimp [A₃]; nlinarith [(hψ_bd z hz).1]
      have hI_int_nn : 0 ≤ ∫ u in (0 : ℝ)..(7 * (φ z.snd - z.fst)),
          S (WithLp.toLp 2 (φ z.snd + u, z.snd)) :=
        intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ norm_nonneg _
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * |fderiv ℝ (fderiv ℝ ψ) z h₁ h₂| *
              |⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ|
          ≤ 4 * ((C₂ / ψ z) * ‖h₁‖ * ‖h₂‖) *
              (∫ u in (0 : ℝ)..(7 * (φ z.snd - z.fst)),
                S (WithLp.toLp 2 (φ z.snd + u, z.snd))) := by gcongr
        _ = ((4 * C₂) / ψ z) *
              (∫ u in (0 : ℝ)..(7 * (φ z.snd - z.fst)),
                S (WithLp.toLp 2 (φ z.snd + u, z.snd))) * ‖h₁‖ * ‖h₂‖ := by ring
        _ ≤ (A₃ / (7 * (φ z.snd - z.fst))) *
              (∫ u in (0 : ℝ)..(7 * (φ z.snd - z.fst)),
                S (WithLp.toLp 2 (φ z.snd + u, z.snd))) * ‖h₁‖ * ‖h₂‖ := by gcongr
        _ = A₃ * I_hardy * ‖h₁‖ * ‖h₂‖ := by dsimp [I_hardy]; ring
    calc |2 * ⟪symmPartOp (fderiv ℝ w (reflMap ψ 2 z)) (reflDMap ψ 2 z h₁), reflDMap ψ 2 z h₂⟫_ℝ -
            ⟪symmPartOp (fderiv ℝ w (reflMap ψ 4 z)) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ +
            4 * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ *
              ⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ|
        ≤ |2 * ⟪symmPartOp (fderiv ℝ w (reflMap ψ 2 z)) (reflDMap ψ 2 z h₁), reflDMap ψ 2 z h₂⟫_ℝ -
            ⟪symmPartOp (fderiv ℝ w (reflMap ψ 4 z)) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ| +
          |4 * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ *
            ⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ| := abs_add_le _ _
      _ ≤ (2 * |⟪symmPartOp (fderiv ℝ w (reflMap ψ 2 z)) (reflDMap ψ 2 z h₁),
              reflDMap ψ 2 z h₂⟫_ℝ| +
            |⟪symmPartOp (fderiv ℝ w (reflMap ψ 4 z)) (reflDMap ψ 4 z h₁),
              reflDMap ψ 4 z h₂⟫_ℝ|) +
          |4 * fderiv ℝ (fderiv ℝ ψ) z h₁ h₂ *
            ⟪w (reflMap ψ 2 z) - w (reflMap ψ 4 z), vertUnit E⟫_ℝ| := by
          gcongr
          have hsub := abs_sub
            (2 * ⟪symmPartOp (fderiv ℝ w (reflMap ψ 2 z)) (reflDMap ψ 2 z h₁),
              reflDMap ψ 2 z h₂⟫_ℝ)
            ⟪symmPartOp (fderiv ℝ w (reflMap ψ 4 z)) (reflDMap ψ 4 z h₁), reflDMap ψ 4 z h₂⟫_ℝ
          rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsub
      _ ≤ (2 * ((1 + 2 * C₁) ^ 2 * S (reflMap ψ 2 z) * ‖h₁‖ * ‖h₂‖) +
            (1 + 4 * C₁) ^ 2 * S (reflMap ψ 4 z) * ‖h₁‖ * ‖h₂‖) +
          A₃ * I_hardy * ‖h₁‖ * ‖h₂‖ := by gcongr
      _ = (A₁ * S (reflMap ψ 2 z) + A₂ * S (reflMap ψ 4 z) + A₃ * I_hardy) * ‖h₁‖ * ‖h₂‖ := by
          dsimp [A₁, A₂]; ring
  have hsq3 : (A₁ * S (reflMap ψ 2 z) + A₂ * S (reflMap ψ 4 z) + A₃ * I_hardy) ^ 2 ≤
      3 * A₁ ^ 2 * S (reflMap ψ 2 z) ^ 2 + 3 * A₂ ^ 2 * S (reflMap ψ 4 z) ^ 2 +
        3 * A₃ ^ 2 * I_hardy ^ 2 := by
    nlinarith [sq_nonneg (A₁ * S (reflMap ψ 2 z) - A₂ * S (reflMap ψ 4 z)),
      sq_nonneg (A₂ * S (reflMap ψ 4 z) - A₃ * I_hardy),
      sq_nonneg (A₃ * I_hardy - A₁ * S (reflMap ψ 2 z))]
  calc hsNormSq b (symmPartOp (fderiv ℝ (nitscheExt φ ψ w) z))
      ≤ (Fintype.card ι : ℝ) * ‖symmPartOp (fderiv ℝ (nitscheExt φ ψ w) z)‖ ^ 2 :=
        hsNormSq_le_card_mul_opNorm_sq b _
    _ ≤ (Fintype.card ι : ℝ) *
          (A₁ * S (reflMap ψ 2 z) + A₂ * S (reflMap ψ 4 z) + A₃ * I_hardy) ^ 2 := by gcongr
    _ ≤ (Fintype.card ι : ℝ) *
          (3 * A₁ ^ 2 * S (reflMap ψ 2 z) ^ 2 + 3 * A₂ ^ 2 * S (reflMap ψ 4 z) ^ 2 +
            3 * A₃ ^ 2 * I_hardy ^ 2) := by gcongr

/-- `fderiv ℝ (nitscheExt φ ψ w)` is continuous at every point strictly below the graph `φ`. -/
private theorem nitscheExt_continuousAt_fderiv
    {φ : E → ℝ} (hφ : Continuous φ) {ψ : WithLp 2 (ℝ × E) → ℝ}
    (hψ_c2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z)
    {w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hw_c1 : ContDiff ℝ 1 w)
    {z : WithLp 2 (ℝ × E)} (hz : z.fst < φ z.snd) :
    ContinuousAt (fderiv ℝ (nitscheExt φ ψ w)) z := by
  have hGneg_open : IsOpen {p : WithLp 2 (ℝ × E) | p.fst < φ p.snd} :=
    isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ E).fst
      (hφ.comp (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
  let f1 : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun p ↦ (2 : ℝ) • w (reflMap ψ 2 p)
  let f2 : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun p ↦ w (reflMap ψ 4 p)
  let sc : WithLp 2 (ℝ × E) → ℝ := fun p ↦
    4 * ⟪w (reflMap ψ 2 p) - w (reflMap ψ 4 p), vertUnit E⟫_ℝ
  let gr : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun p ↦
    (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm (fderiv ℝ ψ p)
  let loc : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun p ↦ f1 p - f2 p + sc p • gr p
  have hev_fd : fderiv ℝ (nitscheExt φ ψ w) =ᶠ[𝓝 z] fderiv ℝ loc := by
    filter_upwards [hGneg_open.mem_nhds hz] with q hq
    have hq_ev : nitscheExt φ ψ w =ᶠ[𝓝 q] loc := by
      filter_upwards [hGneg_open.mem_nhds hq] with p hp
      simp only [nitscheExt, ite_eq_left (show p.fst < φ p.snd from hp), loc, f1, f2, sc, gr]
    exact hq_ev.fderiv_eq
  have hψ1 : ContDiffAt ℝ 1 ψ z := (hψ_c2 z hz).of_le (by norm_num)
  have hDψ1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) z := (hψ_c2 z hz).fderiv_right (m := 1) (by norm_num)
  have hΦ₁c : ContDiffAt ℝ 1 (reflMap ψ 2) z :=
    contDiffAt_id.add (((contDiffAt_const (c := (2 : ℝ))).mul hψ1).smul
      (contDiffAt_const (c := vertUnit E)))
  have hΦ₂c : ContDiffAt ℝ 1 (reflMap ψ 4) z :=
    contDiffAt_id.add (((contDiffAt_const (c := (4 : ℝ))).mul hψ1).smul
      (contDiffAt_const (c := vertUnit E)))
  have hw₁c : ContDiffAt ℝ 1 (fun p ↦ w (reflMap ψ 2 p)) z := hw_c1.contDiffAt.comp z hΦ₁c
  have hw₂c : ContDiffAt ℝ 1 f2 z := hw_c1.contDiffAt.comp z hΦ₂c
  have hf1c : ContDiffAt ℝ 1 f1 z := (contDiffAt_const (c := (2 : ℝ))).smul hw₁c
  have hgc : ContDiffAt ℝ 1 gr z :=
    (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.toContinuousLinearEquiv.contDiff
      |>.contDiffAt.comp z hDψ1
  have hsc : ContDiffAt ℝ 1 sc z :=
    (contDiffAt_const (c := (4 : ℝ))).mul
      ((hw₁c.sub hw₂c).inner ℝ (contDiffAt_const (c := vertUnit E)))
  have hc1_loc : ContDiffAt ℝ 1 loc z := (hf1c.sub hw₂c).add (hsc.smul hgc)
  exact (hc1_loc.continuousAt_fderiv one_ne_zero).congr hev_fd.symm

/-- Integrability of the symmetric-strain HS norm squared along a vertical slice below `φ y`. -/
private theorem nitscheExt_slice_integrableOn {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (ℝ × E)))
    {φ : E → ℝ} (hφ : Continuous φ) {ψ : WithLp 2 (ℝ × E) → ℝ} {M_E : ℝ}
    (hψ_c2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z)
    {w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hw_c1 : ContDiff ℝ 1 w)
    (hEw_cpt : HasCompactSupport (nitscheExt φ ψ w))
    (hEw_neg_bd : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      ‖fderiv ℝ (nitscheExt φ ψ w) z‖ ≤ M_E)
    (y : E) :
    IntegrableOn
      (fun t : ℝ ↦ hsNormSq b (symmPartOp (fderiv ℝ (nitscheExt φ ψ w) (WithLp.toLp 2 (t, y)))))
      (Iio (φ y)) volume := by
  have hline_cont : Continuous (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hcont_on : ContinuousOn
      (fun t : ℝ ↦ hsNormSq b (symmPartOp (fderiv ℝ (nitscheExt φ ψ w) (WithLp.toLp 2 (t, y)))))
      (Iio (φ y)) := fun t ht ↦ by
    have hfd_cont := nitscheExt_continuousAt_fderiv hφ hψ_c2 hw_c1 (z := WithLp.toLp 2 (t, y)) ht
    have hfd_line :
        ContinuousAt (fun s : ℝ ↦ fderiv ℝ (nitscheExt φ ψ w) (WithLp.toLp 2 (s, y))) t :=
      hfd_cont.comp (g := fderiv ℝ (nitscheExt φ ψ w)) (f := fun s : ℝ ↦ WithLp.toLp 2 (s, y))
        hline_cont.continuousAt
    exact (((continuous_hsNormSq b).comp continuous_symmPartOp).continuousAt.comp
      (g := fun A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) ↦ hsNormSq b (symmPartOp A))
      hfd_line).continuousWithinAt
  obtain ⟨R, hR⟩ := hEw_cpt.isCompact.isBounded.subset_closedBall (0 : WithLp 2 (ℝ × E))
  let K : Set ℝ := Icc (-max R 0) (max R 0)
  have hint_K : Integrable (K.indicator fun _ : ℝ ↦ (Fintype.card ι : ℝ) * M_E ^ 2)
      (volume.restrict (Iio (φ y))) :=
    (integrable_indicator_iff isCompact_Icc.measurableSet).2
      (integrableOn_const (hs :=
        ((Measure.restrict_apply_le _ _).trans_lt isCompact_Icc.measure_lt_top).ne))
  refine hint_K.mono' (hcont_on.aestronglyMeasurable measurableSet_Iio) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSq_nonneg b _)]
  by_cases htK : t ∈ K
  · rw [Set.indicator_of_mem htK]
    calc hsNormSq b (symmPartOp (fderiv ℝ (nitscheExt φ ψ w) (WithLp.toLp 2 (t, y))))
        ≤ hsNormSq b (fderiv ℝ (nitscheExt φ ψ w) (WithLp.toLp 2 (t, y))) :=
          hsNormSq_symmPartOp_le b _
      _ ≤ (Fintype.card ι : ℝ) * ‖fderiv ℝ (nitscheExt φ ψ w) (WithLp.toLp 2 (t, y))‖ ^ 2 :=
          hsNormSq_le_card_mul_opNorm_sq b _
      _ ≤ (Fintype.card ι : ℝ) * M_E ^ 2 := by gcongr; exact hEw_neg_bd _ ht
  · rw [Set.indicator_of_notMem htK]
    have hnot : WithLp.toLp 2 (t, y) ∉ tsupport (nitscheExt φ ψ w) := fun hmem ↦ by
      have hball := hR hmem
      rw [mem_closedBall_zero_iff] at hball
      exact htK (abs_le.1 ((abs_le_norm_toLp2 t y).trans (hball.trans (le_max_left R 0))))
    have hev0 : nitscheExt φ ψ w =ᶠ[𝓝 (WithLp.toLp 2 (t, y))] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 hnot
    rw [hev0.fderiv_eq,
      show (0 : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) = fun _ ↦ 0 from rfl,
      fderiv_const_apply]
    simp

/-- 1D vertical slice symmetric-strain estimate on `Iio (φ y)` vs `Ioi (φ y)`. -/
private theorem nitscheExt_slice_symm_bound {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (ℝ × E)))
    {φ : E → ℝ} (hφ : Continuous φ) {ψ : WithLp 2 (ℝ × E) → ℝ} {C₁ C₂ M_E : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hψ_bd : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ ψ z ∧ ψ z ≤ 2 * (φ z.snd - z.fst))
    (hψ_c2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z)
    (hψ_dt : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      (-2 : ℝ) ≤ fderiv ℝ ψ z (vertUnit E) ∧
        fderiv ℝ ψ z (vertUnit E) ≤ -(2 / 3 : ℝ))
    (hψ_d1 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ‖fderiv ℝ ψ z‖ ≤ C₁)
    (hψ_d2 : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ C₂ / ψ z)
    {w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hw_c1 : ContDiff ℝ 1 w)
    (hw_cpt : HasCompactSupport w) (hEw_cpt : HasCompactSupport (nitscheExt φ ψ w))
    (hEw_neg_bd : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      ‖fderiv ℝ (nitscheExt φ ψ w) z‖ ≤ M_E)
    (y : E) :
    ∫ t in Iio (φ y),
        hsNormSq b (symmPartOp (fderiv ℝ (nitscheExt φ ψ w) (WithLp.toLp 2 (t, y)))) ≤
      (Fintype.card ι : ℝ) *
        (9 * (2 * (1 + 2 * C₁) ^ 2) ^ 2 + 9 * ((1 + 4 * C₁) ^ 2) ^ 2 +
          (12 / 7 : ℝ) * (42 * C₂) ^ 2) *
        ∫ s in Ioi (φ y), hsNormSq b (symmPartOp (fderiv ℝ w (WithLp.toLp 2 (s, y)))) := by
  let H := WithLp 2 (ℝ × E)
  let Ew : H → H := nitscheExt φ ψ w
  let A₁ : ℝ := 2 * (1 + 2 * C₁) ^ 2
  let A₂ : ℝ := (1 + 4 * C₁) ^ 2
  let A₃ : ℝ := 42 * C₂
  let C_ext : ℝ :=
    (Fintype.card ι : ℝ) * (9 * A₁ ^ 2 + 9 * A₂ ^ 2 + (12 / 7 : ℝ) * A₃ ^ 2)
  have hC_ext_nonneg : 0 ≤ C_ext := by positivity
  let S : H → ℝ := fun p ↦ ‖symmPartOp (fderiv ℝ w p)‖
  have hS_cont : Continuous S :=
    (continuous_symmPartOp.comp (hw_c1.continuous_fderiv one_ne_zero)).norm
  have hS_cpt : HasCompactSupport S :=
    (hw_cpt.fderiv ℝ).comp_left (g := fun A : H →L[ℝ] H ↦ ‖symmPartOp A‖) (by simp)
  let S_y : ℝ → ℝ := fun s ↦ S (WithLp.toLp 2 (s, y))
  let g_y : ℝ → ℝ := fun u ↦ S_y (φ y + u)
  have hline_cont : Continuous (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hS_y_cont : Continuous S_y := hS_cont.comp hline_cont
  have hS_y_cpt : HasCompactSupport S_y := by
    obtain ⟨R, hR⟩ := hS_cpt.isCompact.isBounded.subset_closedBall (0 : H)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -max R 0) (b := max R 0)) fun s hs ↦ ?_
    have hmem := hR (subset_tsupport S hs)
    rw [mem_closedBall_zero_iff] at hmem
    exact abs_le.1 ((abs_le_norm_toLp2 s y).trans (hmem.trans (le_max_left R 0)))
  have hg_y_cont : Continuous g_y := hS_y_cont.comp (continuous_const.add continuous_id)
  have hg_y_nonneg : ∀ u, 0 ≤ g_y u := fun _ ↦ norm_nonneg _
  have hg_y_supp : ∃ M : ℝ, 0 < M ∧ ∀ u, M ≤ u → g_y u = 0 := by
    obtain ⟨R, hR⟩ := hS_y_cpt.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max 1 (|R| + |φ y| + 1), by positivity, fun u hu ↦ ?_⟩
    by_contra hne
    have hmem := hR (subset_tsupport S_y hne)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
    have h1 : |R| + |φ y| + 1 ≤ u := le_trans (le_max_right _ _) hu
    linarith [le_abs_self (φ y + u), le_abs_self R, neg_abs_le (φ y)]
  have hLHS_slice_int : IntegrableOn
      (fun t : ℝ ↦ hsNormSq b (symmPartOp (fderiv ℝ Ew (WithLp.toLp 2 (t, y)))))
      (Iio (φ y)) volume :=
    nitscheExt_slice_integrableOn b hφ hψ_c2 hw_c1 hEw_cpt hEw_neg_bd y
  let T₁ : ℝ → ℝ := fun t ↦ S_y (t + 2 * ψ (WithLp.toLp 2 (t, y))) ^ 2
  let T₂ : ℝ → ℝ := fun t ↦ S_y (t + 4 * ψ (WithLp.toLp 2 (t, y))) ^ 2
  let H_y : ℝ → ℝ :=
    fun t ↦ ((∫ u in (0 : ℝ)..(7 * (φ y - t)), g_y u) / (7 * (φ y - t))) ^ 2
  have hT₁_int : IntegrableOn T₁ (Iio (φ y)) volume :=
    integrableOn_refl_comp_sq (Or.inl rfl) hψ_bd hψ_c2 hS_y_cont hS_y_cpt
  have hT₂_int : IntegrableOn T₂ (Iio (φ y)) volume :=
    integrableOn_refl_comp_sq (Or.inr rfl) hψ_bd hψ_c2 hS_y_cont hS_y_cpt
  let aff : ℝ → ℝ := fun t ↦ 7 * (φ y - t)
  have haff_img : aff '' Iio (φ y) = Ioi (0 : ℝ) := by
    ext r; simp only [mem_image, mem_Iio, mem_Ioi, aff]
    exact ⟨fun ⟨t, ht, h⟩ ↦ by linarith,
      fun hr ↦ ⟨φ y - r / 7, by linarith, by ring⟩⟩
  have haff_deriv : ∀ t ∈ Iio (φ y), HasDerivWithinAt aff (-7) (Iio (φ y)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 7 * (φ y - s)) (-7) t := by
      simpa using ((hasDerivAt_const t (φ y)).sub (hasDerivAt_id t)).const_mul 7
    exact h1.hasDerivWithinAt
  have haff_inj : InjOn aff (Iio (φ y)) := fun t₁ _ t₂ _ h ↦ by dsimp [aff] at h; linarith
  have hhardy_int := integrableOn_hardy_Ioi_sq hg_y_cont hg_y_nonneg hg_y_supp
  have hH_y_int : IntegrableOn H_y (Iio (φ y)) volume := by
    have hH_y_cont : ContinuousOn H_y (Iio (φ y)) := fun t ht ↦ by
      have hpos : 0 < 7 * (φ y - t) := by linarith [show t < φ y from ht]
      have hprim : Continuous (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, g_y u) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hg_y_cont.intervalIntegrable a b) 0
      have haff_c : Continuous aff := continuous_const.mul (continuous_const.sub continuous_id)
      exact (((hprim.comp haff_c).continuousAt.div haff_c.continuousAt hpos.ne').pow
        2).continuousWithinAt
    have hH_y_meas : AEStronglyMeasurable H_y (volume.restrict (Iio (φ y))) :=
      hH_y_cont.aestronglyMeasurable measurableSet_Iio
    have hlin : ∫⁻ t in Iio (φ y), ‖H_y t‖ₑ < ⊤ := by
      let F_hardy : ℝ → ℝ := fun r ↦ ((∫ u in (0 : ℝ)..r, g_y u) / r) ^ 2
      have h7 : ∫⁻ t in Iio (φ y), (7 : ENNReal) * ‖H_y t‖ₑ =
          ∫⁻ r in Ioi (0 : ℝ), ‖F_hardy r‖ₑ := by
        have h1 := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
          (s := Iio (φ y)) (f := aff) (f' := fun _ ↦ (-7 : ℝ)) measurableSet_Iio haff_deriv
          haff_inj (fun r ↦ ‖F_hardy r‖ₑ)
        rw [haff_img] at h1
        have h7eq : ENNReal.ofReal |(-7 : ℝ)| = 7 := by norm_num
        simpa [h7eq, F_hardy, H_y, aff] using h1.symm
      rw [lintegral_const_mul'' 7 hH_y_meas.eNorm] at h7
      have hfin : ∫⁻ r in Ioi (0 : ℝ), ‖F_hardy r‖ₑ < ⊤ := hhardy_int.2
      rw [← h7] at hfin
      rcases ENNReal.mul_lt_top_iff.1 hfin with ⟨_, h⟩ | h | h
      · exact h
      · norm_num at h
      · simp [h]
    exact ⟨hH_y_meas, hlin⟩
  have hH_y_le : ∫ t in Iio (φ y), H_y t ≤ (4 / 7 : ℝ) * ∫ s in Ioi (φ y), S_y s ^ 2 := by
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Iio (φ y)) (f := aff) (f' := fun _ ↦ (-7 : ℝ)) measurableSet_Iio haff_deriv
      haff_inj (fun r ↦ ((∫ u in (0 : ℝ)..r, g_y u) / r) ^ 2)
    rw [haff_img] at hjac
    have h7abs : |(-7 : ℝ)| = 7 := by norm_num
    simp only [h7abs, smul_eq_mul, integral_const_mul] at hjac
    have hhardy := integral_hardy_Ioi_sq_le hg_y_cont hg_y_nonneg hg_y_supp
    have hshift_pos : ∫ u in Ioi (0 : ℝ), g_y u ^ 2 = ∫ s in Ioi (φ y), S_y s ^ 2 := by
      have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Ioi (0 : ℝ)) (f := fun u : ℝ ↦ φ y + u) (f' := fun _ ↦ (1 : ℝ))
        measurableSet_Ioi
        (fun u _ ↦ ((hasDerivAt_id u).const_add (φ y)).hasDerivWithinAt)
        (fun u₁ _ u₂ _ h ↦ by linarith) (fun s ↦ S_y s ^ 2)
      have himg : (fun u : ℝ ↦ φ y + u) '' Ioi (0 : ℝ) = Ioi (φ y) := by
        ext s; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨u, hu, h⟩ ↦ by linarith,
          fun hs ↦ ⟨s - φ y, by linarith, by ring⟩⟩
      rw [himg] at h1
      simpa [g_y] using h1.symm
    rw [hshift_pos] at hhardy
    change ∫ t in Iio (φ y), ((∫ u in (0 : ℝ)..(aff t), g_y u) / aff t) ^ 2 ≤ _
    linarith
  have hT₁_le : ∫ t in Iio (φ y), T₁ t ≤ 3 * ∫ s in Ioi (φ y), S_y s ^ 2 :=
    setIntegral_refl_comp_sq_le (Or.inl rfl) hψ_bd hψ_c2 hψ_dt hS_y_cont hS_y_cpt
  have hT₂_le : ∫ t in Iio (φ y), T₂ t ≤ 3 * ∫ s in Ioi (φ y), S_y s ^ 2 :=
    setIntegral_refl_comp_sq_le (Or.inr rfl) hψ_bd hψ_c2 hψ_dt hS_y_cont hS_y_cpt
  have hS_y_le_hs : ∫ s in Ioi (φ y), S_y s ^ 2 ≤
      ∫ s in Ioi (φ y), hsNormSq b (symmPartOp (fderiv ℝ w (WithLp.toLp 2 (s, y)))) := by
    have hS_y2_cpt : HasCompactSupport (fun s : ℝ ↦ S_y s ^ 2) :=
      hS_y_cpt.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
    have hS_y2_int : IntegrableOn (fun s ↦ S_y s ^ 2) (Ioi (φ y)) volume :=
      ((hS_y_cont.pow 2).integrable_of_hasCompactSupport hS_y2_cpt).integrableOn
    have hhs_y_int : IntegrableOn
        (fun s ↦ hsNormSq b (symmPartOp (fderiv ℝ w (WithLp.toLp 2 (s, y)))))
        (Ioi (φ y)) volume := by
      have hc : Continuous
          (fun s ↦ hsNormSq b (symmPartOp (fderiv ℝ w (WithLp.toLp 2 (s, y))))) :=
        (((continuous_hsNormSq b).comp continuous_symmPartOp).comp
          (hw_c1.continuous_fderiv one_ne_zero)).comp hline_cont
      have hcpt : HasCompactSupport
          (fun s ↦ hsNormSq b (symmPartOp (fderiv ℝ w (WithLp.toLp 2 (s, y))))) := by
        obtain ⟨R, hR⟩ := hw_cpt.isCompact.isBounded.subset_closedBall (0 : H)
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -max R 0) (b := max R 0)) fun s hs ↦ ?_
        have hmem : WithLp.toLp 2 (s, y) ∈ tsupport w := by
          by_contra hnot
          apply hs
          have hev0 : w =ᶠ[𝓝 (WithLp.toLp 2 (s, y))] 0 :=
            notMem_tsupport_iff_eventuallyEq.1 hnot
          dsimp only
          rw [hev0.fderiv_eq, show (0 : H → H) = fun _ ↦ (0 : H) from rfl, fderiv_const_apply]
          simp
        have hball := hR hmem
        rw [mem_closedBall_zero_iff] at hball
        exact abs_le.1 ((abs_le_norm_toLp2 s y).trans (hball.trans (le_max_left R 0)))
      exact (hc.integrable_of_hasCompactSupport hcpt).integrableOn
    exact setIntegral_mono_on hS_y2_int hhs_y_int measurableSet_Ioi fun s _ ↦
      opNorm_sq_le_hsNormSq b _
  have hRHS_slice_int : IntegrableOn
      (fun t : ℝ ↦ (Fintype.card ι : ℝ) *
        (3 * A₁ ^ 2 * T₁ t + 3 * A₂ ^ 2 * T₂ t + 3 * A₃ ^ 2 * H_y t))
      (Iio (φ y)) volume :=
    (((hT₁_int.const_mul _).fun_add (hT₂_int.const_mul _)).fun_add
      (hH_y_int.const_mul _)).const_mul _
  calc ∫ t in Iio (φ y), hsNormSq b (symmPartOp (fderiv ℝ Ew (WithLp.toLp 2 (t, y))))
      ≤ ∫ t in Iio (φ y), (Fintype.card ι : ℝ) *
          (3 * A₁ ^ 2 * T₁ t + 3 * A₂ ^ 2 * T₂ t + 3 * A₃ ^ 2 * H_y t) := by
        refine setIntegral_mono_on hLHS_slice_int hRHS_slice_int measurableSet_Iio fun t ht ↦ ?_
        have hpt := nitscheExt_neg_symm_hsNormSq_le b hφ hC₁ hC₂ hψ_bd hψ_c2 hψ_d1 hψ_d2
          hw_c1 (z := WithLp.toLp 2 (t, y)) ht
        have heq1 : reflMap ψ 2 (WithLp.toLp 2 (t, y)) =
            WithLp.toLp 2 (t + 2 * ψ (WithLp.toLp 2 (t, y)), y) := by
          apply (WithLp.ext_iff 2).2; ext1 <;> simp [reflMap, vertUnit]
        have heq2 : reflMap ψ 4 (WithLp.toLp 2 (t, y)) =
            WithLp.toLp 2 (t + 4 * ψ (WithLp.toLp 2 (t, y)), y) := by
          apply (WithLp.ext_iff 2).2; ext1 <;> simp [reflMap, vertUnit]
        have hfst : (WithLp.toLp 2 (t, y)).fst = t := rfl
        have hsnd : (WithLp.toLp 2 (t, y)).snd = y := rfl
        simpa only [Ew, A₁, A₂, A₃, T₁, T₂, H_y, S_y, g_y, S, heq1, heq2, hfst, hsnd] using hpt
    _ = (Fintype.card ι : ℝ) *
          (3 * A₁ ^ 2 * (∫ t in Iio (φ y), T₁ t) +
            3 * A₂ ^ 2 * (∫ t in Iio (φ y), T₂ t) +
            3 * A₃ ^ 2 * (∫ t in Iio (φ y), H_y t)) := by
        rw [integral_const_mul,
          integral_add ((hT₁_int.const_mul _).fun_add (hT₂_int.const_mul _))
            (hH_y_int.const_mul _),
          integral_add (hT₁_int.const_mul _) (hT₂_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ (Fintype.card ι : ℝ) *
          (3 * A₁ ^ 2 * (3 * ∫ s in Ioi (φ y), S_y s ^ 2) +
            3 * A₂ ^ 2 * (3 * ∫ s in Ioi (φ y), S_y s ^ 2) +
            3 * A₃ ^ 2 * ((4 / 7 : ℝ) * ∫ s in Ioi (φ y), S_y s ^ 2)) := by gcongr
    _ = C_ext * ∫ s in Ioi (φ y), S_y s ^ 2 := by dsimp [C_ext]; ring
    _ ≤ C_ext * ∫ s in Ioi (φ y),
          hsNormSq b (symmPartOp (fderiv ℝ w (WithLp.toLp 2 (s, y)))) :=
        mul_le_mul_of_nonneg_left hS_y_le_hs hC_ext_nonneg

/-- **Nitsche's Epigraph Korn Inequality**: for any globally `L`-Lipschitz function `φ : E → ℝ`
and orthonormal basis `b` of `WithLp 2 (ℝ × E)`, there exists `C > 0` (independent of `w`) such
that every `w ∈ C_c¹(WithLp 2 (ℝ × E), WithLp 2 (ℝ × E))` satisfies
`∫_{z.fst > φ z.snd} ‖Dw(z)‖_HS² ≤ C ∫_{z.fst > φ z.snd} ‖symmPartOp (Dw(z))‖_HS²`. -/
theorem epigraph_korn_inequality [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (ℝ × E)))
    {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E),
        ContDiff ℝ 1 w → HasCompactSupport w →
        ∫ z in {z : WithLp 2 (ℝ × E) | φ z.snd < z.fst}, hsNormSq b (fderiv ℝ w z) ≤
          C * ∫ z in {z : WithLp 2 (ℝ × E) | φ z.snd < z.fst},
            hsNormSq b (symmPartOp (fderiv ℝ w z)) := by
  obtain ⟨ψ, C₁, C₂, hC₁, hC₂, hψ_bd, hψ_c2, hψ_dt, hψ_d1, hψ_d2⟩ :=
    exists_nitscheRegularizedDistance hφ
  let H := WithLp 2 (ℝ × E)
  let A₁ : ℝ := 2 * (1 + 2 * C₁) ^ 2
  let A₂ : ℝ := (1 + 4 * C₁) ^ 2
  let A₃ : ℝ := 42 * C₂
  let C_ext : ℝ := (Fintype.card ι : ℝ) * (9 * A₁ ^ 2 + 9 * A₂ ^ 2 + (12 / 7 : ℝ) * A₃ ^ 2)
  have hC_ext_nonneg : 0 ≤ C_ext := by positivity
  refine ⟨2 * (1 + C_ext), by positivity, fun w hw_c1 hw_cpt ↦ ?_⟩
  let Gpos : Set H := {z : H | φ z.snd < z.fst}
  let Gneg : Set H := {z : H | z.fst < φ z.snd}
  let Γ : Set H := {z : H | z.fst = φ z.snd}
  have hGpos_open : IsOpen Gpos :=
    isOpen_lt (hφ.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
      (WithLp.prod_continuous_ofLp 2 ℝ E).fst
  have hGneg_open : IsOpen Gneg :=
    isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ E).fst
      (hφ.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
  let Ew : H → H := nitscheExt φ ψ w
  have hEw_pos_eq : ∀ z ∈ Gpos, Ew =ᶠ[𝓝 z] w := fun z hz ↦ by
    filter_upwards [hGpos_open.mem_nhds hz] with q hq
    simp only [Ew, nitscheExt, ite_eq_right (not_lt.2 (show φ q.snd < q.fst from hq).le)]
  have hEw_cont : Continuous Ew :=
    nitscheExt_continuous hφ.continuous hC₁ hψ_bd hψ_c2 hψ_d1 hw_c1
  have hEw_cpt : HasCompactSupport Ew := nitscheExt_hasCompactSupport hφ hψ_bd hw_cpt
  obtain ⟨M_Dw, hM_Dw⟩ :=
    (hw_c1.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (hw_cpt.fderiv ℝ).norm
  have hM_Dw_nonneg : 0 ≤ M_Dw := (norm_nonneg _).trans (hM_Dw ⟨0, rfl⟩)
  let M_E : ℝ≥0 := ((A₁ + A₂ + 8 * C₂ + 1) * M_Dw).toNNReal
  have hM_E_val : (M_E : ℝ) = (A₁ + A₂ + 8 * C₂ + 1) * M_Dw :=
    Real.coe_toNNReal _ (by positivity)
  have hEw_pos_bd : ∀ z : H, φ z.snd < z.fst →
      DifferentiableAt ℝ Ew z ∧ ‖fderiv ℝ Ew z‖ ≤ M_E := fun z hz ↦ by
    have hev := hEw_pos_eq z hz
    refine ⟨(hw_c1.differentiable one_ne_zero z).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.fderiv_eq, hM_E_val]
    have h1 : ‖fderiv ℝ w z‖ ≤ M_Dw := hM_Dw ⟨z, rfl⟩
    nlinarith [show 0 ≤ A₁ by positivity, show 0 ≤ A₂ by positivity]
  have hEw_neg_bd : ∀ z : H, z.fst < φ z.snd →
      DifferentiableAt ℝ Ew z ∧ ‖fderiv ℝ Ew z‖ ≤ M_E := fun z hz ↦ by
    have h := nitscheExt_neg_fderiv_norm_le hφ.continuous hC₁ hC₂ hM_Dw_nonneg
      hψ_bd hψ_c2 hψ_d1 hψ_d2 hw_c1 (fun x ↦ hM_Dw ⟨x, rfl⟩) hz
    refine ⟨h.1, ?_⟩
    rw [hM_E_val]
    exact h.2
  have hEw_lip : LipschitzWith (M_E * (2 * L + 2)) Ew :=
    lipschitzWith_of_continuous_of_norm_fderiv_le_graph hφ hEw_cont hEw_pos_bd hEw_neg_bd
  have hΓ_zero : volume Γ = 0 := volume_graph_eq_zero hφ.continuous
  have hcompl_eq : (Gpos ∪ Gneg)ᶜ = Γ := by
    ext z; simp only [mem_compl_iff, mem_union, Gpos, Gneg, Γ, mem_ofPred_eq, not_or, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  have hae_union : ∀ᵐ z ∂volume, z ∈ Gpos ∪ Gneg := by
    rw [ae_iff]
    change volume (Gpos ∪ Gneg)ᶜ = 0
    rw [hcompl_eq]; exact hΓ_zero
  have hEw_ae_fderiv : ∀ᵐ z ∂volume, HasFDerivAt Ew (fderiv ℝ Ew z) z := by
    filter_upwards [hae_union] with z hz
    rcases hz with hpos | hneg
    · exact (hEw_pos_bd z hpos).1.hasFDerivAt
    · exact (hEw_neg_bd z hneg).1.hasFDerivAt
  have hkorn_whole : ∫ z : H, hsNormSq b (fderiv ℝ Ew z) ≤
      2 * ∫ z : H, hsNormSq b (symmPartOp (fderiv ℝ Ew z)) :=
    integral_hsNormSq_le_two_mul_symm_of_lipschitz b hEw_lip hEw_cpt hEw_ae_fderiv
  have hint_hs_Ew : Integrable (fun z : H ↦ hsNormSq b (fderiv ℝ Ew z)) volume := by
    have hmeas : AEStronglyMeasurable (fun z : H ↦ hsNormSq b (fderiv ℝ Ew z)) volume :=
      (continuous_hsNormSq b).comp_aestronglyMeasurable
        (measurable_fderiv ℝ Ew).aestronglyMeasurable
    have hK_int : Integrable ((tsupport Ew).indicator
        fun _ : H ↦ (Fintype.card ι : ℝ) * (M_E : ℝ) ^ 2) volume :=
      (integrable_indicator_iff hEw_cpt.isCompact.measurableSet).2
        (integrableOn_const (hs := hEw_cpt.isCompact.measure_lt_top.ne))
    refine hK_int.mono' hmeas ?_
    filter_upwards [hae_union] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSq_nonneg b _)]
    by_cases hz_supp : z ∈ tsupport Ew
    · rw [Set.indicator_of_mem hz_supp]
      have hfd_le : ‖fderiv ℝ Ew z‖ ≤ M_E := by
        rcases hz with hpos | hneg
        · exact (hEw_pos_bd z hpos).2
        · exact (hEw_neg_bd z hneg).2
      exact (hsNormSq_le_card_mul_opNorm_sq b _).trans (by gcongr)
    · rw [Set.indicator_of_notMem hz_supp]
      have hev0 : Ew =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz_supp
      rw [hev0.fderiv_eq, show (0 : H → H) = fun _ ↦ (0 : H) from rfl, fderiv_const_apply]; simp
  have hint_symm_Ew : Integrable (fun z : H ↦ hsNormSq b (symmPartOp (fderiv ℝ Ew z))) volume :=
    hint_hs_Ew.mono'
      (((continuous_hsNormSq b).comp continuous_symmPartOp).comp_aestronglyMeasurable
        (measurable_fderiv ℝ Ew).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSq_nonneg b _)]
        exact hsNormSq_symmPartOp_le b _)
  have hint_symm_w : Integrable (fun z : H ↦ hsNormSq b (symmPartOp (fderiv ℝ w z))) volume := by
    have hcont : Continuous (fun z : H ↦ hsNormSq b (symmPartOp (fderiv ℝ w z))) :=
      ((continuous_hsNormSq b).comp continuous_symmPartOp).comp
        (hw_c1.continuous_fderiv one_ne_zero)
    have hcpt : HasCompactSupport (fun z : H ↦ hsNormSq b (symmPartOp (fderiv ℝ w z))) :=
      (hw_cpt.fderiv ℝ).comp_left (g := fun A : H →L[ℝ] H ↦ hsNormSq b (symmPartOp A)) (by simp)
    exact hcont.integrable_of_hasCompactSupport hcpt
  have hGneg_bound : ∫ z in Gneg, hsNormSq b (symmPartOp (fderiv ℝ Ew z)) ≤
      C_ext * ∫ z in Gpos, hsNormSq b (symmPartOp (fderiv ℝ w z)) := by
    have hF_neg_int : Integrable
        (Gneg.indicator fun z : H ↦ hsNormSq b (symmPartOp (fderiv ℝ Ew z))) volume :=
      hint_symm_Ew.indicator hGneg_open.measurableSet
    have hF_pos_int : Integrable
        (Gpos.indicator fun z : H ↦ hsNormSq b (symmPartOp (fderiv ℝ w z))) volume :=
      hint_symm_w.indicator hGpos_open.measurableSet
    rw [← integral_indicator hGneg_open.measurableSet,
      ← integral_indicator hGpos_open.measurableSet,
      integral_withLp_prod_eq_iterated hF_neg_int, integral_withLp_prod_eq_iterated hF_pos_int,
      ← integral_const_mul]
    refine integral_mono (integrable_slice_withLp_prod hF_neg_int)
      ((integrable_slice_withLp_prod hF_pos_int).const_mul C_ext) fun y ↦ ?_
    have hneg_eq : (∫ t : ℝ, (Gneg.indicator
        fun z : H ↦ hsNormSq b (symmPartOp (fderiv ℝ Ew z))) (WithLp.toLp 2 (t, y))) =
        ∫ t in Iio (φ y), hsNormSq b (symmPartOp (fderiv ℝ Ew (WithLp.toLp 2 (t, y)))) := by
      rw [← integral_indicator measurableSet_Iio]; congr 1
    have hpos_eq : (∫ t : ℝ, (Gpos.indicator
        fun z : H ↦ hsNormSq b (symmPartOp (fderiv ℝ w z))) (WithLp.toLp 2 (t, y))) =
        ∫ s in Ioi (φ y), hsNormSq b (symmPartOp (fderiv ℝ w (WithLp.toLp 2 (s, y)))) := by
      rw [← integral_indicator measurableSet_Ioi]; congr 1
    rw [hneg_eq, hpos_eq]
    exact nitscheExt_slice_symm_bound b hφ.continuous hC₁ hC₂ hψ_bd hψ_c2 hψ_dt hψ_d1
      hψ_d2 hw_c1 hw_cpt hEw_cpt (fun z hz ↦ (hEw_neg_bd z hz).2) y
  have hdisj : Disjoint Gpos Gneg := Set.disjoint_left.2 fun z h1 h2 ↦
    not_lt_of_gt (show φ z.snd < z.fst from h1) h2
  have hae_univ : (Gpos ∪ Gneg : Set H) =ᵐ[volume] (univ : Set H) := by
    rw [ae_eq_univ, hcompl_eq]; exact hΓ_zero
  have hsplit_grad : ∫ z : H, hsNormSq b (fderiv ℝ Ew z) =
      (∫ z in Gpos, hsNormSq b (fderiv ℝ Ew z)) +
        ∫ z in Gneg, hsNormSq b (fderiv ℝ Ew z) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hae_univ,
      setIntegral_union hdisj hGneg_open.measurableSet hint_hs_Ew.integrableOn
        hint_hs_Ew.integrableOn]
  have hsplit_symm : ∫ z : H, hsNormSq b (symmPartOp (fderiv ℝ Ew z)) =
      (∫ z in Gpos, hsNormSq b (symmPartOp (fderiv ℝ Ew z))) +
        ∫ z in Gneg, hsNormSq b (symmPartOp (fderiv ℝ Ew z)) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hae_univ,
      setIntegral_union hdisj hGneg_open.measurableSet hint_symm_Ew.integrableOn
        hint_symm_Ew.integrableOn]
  have hGpos_grad : ∫ z in Gpos, hsNormSq b (fderiv ℝ Ew z) =
      ∫ z in Gpos, hsNormSq b (fderiv ℝ w z) :=
    setIntegral_congr_fun hGpos_open.measurableSet fun z hz ↦ by rw [(hEw_pos_eq z hz).fderiv_eq]
  have hGpos_symm : ∫ z in Gpos, hsNormSq b (symmPartOp (fderiv ℝ Ew z)) =
      ∫ z in Gpos, hsNormSq b (symmPartOp (fderiv ℝ w z)) :=
    setIntegral_congr_fun hGpos_open.measurableSet fun z hz ↦ by rw [(hEw_pos_eq z hz).fderiv_eq]
  have hGneg_grad_nn : 0 ≤ ∫ z in Gneg, hsNormSq b (fderiv ℝ Ew z) :=
    setIntegral_nonneg hGneg_open.measurableSet fun z _ ↦ hsNormSq_nonneg b _
  rw [hsplit_grad, hsplit_symm, hGpos_grad, hGpos_symm] at hkorn_whole
  linarith

end EpigraphKorn

end TauCeti.PDE
