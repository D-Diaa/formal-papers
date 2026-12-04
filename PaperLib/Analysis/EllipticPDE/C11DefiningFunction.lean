/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C11MinkowskiGauge
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Defining-Function Characterization of Uniformly Convex `C^{1,1}` Domains

Representation theorem characterizing geometrically uniformly convex bounded `C^{1,1}` domains
`Ω ⊆ ℝⁿ` (`n ≥ 1`) by `C^{1,1}` uniformly convex defining functions `ρ` with almost-everywhere
positive Hessian lower bound `D²ρ ≥ c₀ I`, including the global defining function
`ρ(x) = gauge (Ω - x_*) (x - x_*) ^ 2 - 1` on `ℝⁿ`.

## Main declarations

* `TauCeti.PDE.IsC11UniformlyConvexOn`, `TauCeti.PDE.isC11UniformlyConvexOn_def`,
  `TauCeti.PDE.isC11UniformlyConvexOn_iff`
* `TauCeti.PDE.strongConvexity_of_isC11UniformlyConvexOn`,
  `TauCeti.PDE.convexOn_sub_half_norm_sq_of_isC11UniformlyConvexOn`,
  `TauCeti.PDE.convexOn_of_isC11UniformlyConvexOn`
* `TauCeti.PDE.convex_of_definingFunction`,
  `TauCeti.PDE.gradient_ne_zero_of_definingFunction`,
  `TauCeti.PDE.c1OutwardNormal_eq_of_definingFunction`,
  `TauCeti.PDE.isUniformlyConvexC11Domain_of_definingFunction`
* `TauCeti.PDE.IsUniformlyConvexC1Domain.isStrictlyConvexDomain`,
  `TauCeti.PDE.IsUniformlyConvexC11Domain.isStrictlyConvexDomain`
* `TauCeti.PDE.exists_global_c11_definingFunction_of_isUniformlyConvexC11Domain`,
  `TauCeti.PDE.isUniformlyConvexC11Domain_iff_exists_definingFunction`
* `TauCeti.PDE.isC11UniformlyConvexOn_norm_sq_sub_one`,
  `TauCeti.PDE.not_isC11UniformlyConvexOn_norm_pow_four_sub_one`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

/-! ### Section 1: Strong convexity of `C^{1,1}` functions from a.e. Hessian lower bounds -/

section StrongConvexity

variable {n : ℕ}

/-- A function `ρ : ℝⁿ → ℝ` is `C^{1,1}` uniformly convex on `U` with constant `c₀` if `0 < c₀`,
`ρ` is `C¹` on `U`, `∇ ρ` is locally Lipschitz on `U`, and for a.e. `x ∈ U`,
`c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ` for every `v : ℝⁿ`. -/
def IsC11UniformlyConvexOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c₀ : ℝ) : Prop :=
  0 < c₀ ∧ ContDiffOn ℝ 1 ρ U ∧ LocallyLipschitzOn U (∇ ρ) ∧
    ∀ᵐ x ∂volume.restrict U, ∀ v : EuclideanSpace ℝ (Fin n),
      c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ

/-- Unfolding equality for `TauCeti.PDE.IsC11UniformlyConvexOn`. -/
theorem isC11UniformlyConvexOn_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c₀ : ℝ) :
    IsC11UniformlyConvexOn U ρ c₀ =
      (0 < c₀ ∧ ContDiffOn ℝ 1 ρ U ∧ LocallyLipschitzOn U (∇ ρ) ∧
        ∀ᵐ x ∂volume.restrict U, ∀ v : EuclideanSpace ℝ (Fin n),
          c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) := by
  rw [IsC11UniformlyConvexOn]

@[simp, grind =]
theorem isC11UniformlyConvexOn_iff (U : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c₀ : ℝ) :
    IsC11UniformlyConvexOn U ρ c₀ ↔
      0 < c₀ ∧ ContDiffOn ℝ 1 ρ U ∧ LocallyLipschitzOn U (∇ ρ) ∧
        ∀ᵐ x ∂volume.restrict U, ∀ v : EuclideanSpace ℝ (Fin n),
          c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ := by
  rw [IsC11UniformlyConvexOn]

private lemma hasDerivAt_affine_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • v) v t₀ :=
  ((hasDerivAt_id t₀).smul_const v).const_add x |>.congr_deriv (one_smul ℝ v)

private lemma gradient_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) (x : E) :
    ∇ (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) x = c • x := by
  have hf : HasFDerivAt (fun z : E ↦ (c / 2) * ‖z‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (c • x)) x := by
    have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (c / 2)
    convert h1 using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

private lemma gradient_sub_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : Set E} {ρ : E → ℝ} (hU : IsOpen U) (hρ : ContDiffOn ℝ 1 ρ U) (c : ℝ)
    {x : E} (hx : x ∈ U) :
    ∇ (fun z : E ↦ ρ z - (c / 2) * ‖z‖ ^ 2) x = ∇ ρ x - c • x := by
  have hd1 : DifferentiableAt ℝ ρ x := (hρ.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) x :=
    ((contDiff_norm_sq (𝕜 := ℝ) (E := E) (n := (1 : ℕ∞))).differentiable one_ne_zero x).const_mul
      (c / 2)
  have hf : HasFDerivAt (fun z : E ↦ ρ z - (c / 2) * ‖z‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (∇ ρ x - c • x)) x := by
    have h1 := hd1.hasGradientAt.hasFDerivAt.sub hd2.hasGradientAt.hasFDerivAt
    rw [gradient_half_norm_sq c x, ← map_sub] at h1
    exact h1
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

private lemma inner_gradient_sub_nonneg_of_ae_hessian_nonneg
    {U : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hψ_cd : ContDiffOn ℝ 1 ψ U)
    (hψ_lip : LocallyLipschitzOn U (∇ ψ))
    (hhess : ∀ᵐ x ∂volume.restrict U, ∀ v : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪fderiv ℝ (∇ ψ) x v, v⟫_ℝ)
    {p q : EuclideanSpace ℝ (Fin n)} (hp : p ∈ U) (hq : q ∈ U) :
    0 ≤ ⟪∇ ψ q - ∇ ψ p, q - p⟫_ℝ := by
  let v := q - p
  have hseg : segment ℝ p q ⊆ U := hconv.segment_subset hp hq
  have hseg_eq : segment ℝ p q = (fun t : ℝ ↦ p + t • v) '' Icc 0 1 := by
    ext w; constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
      simp only [v, show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
      simp only [v, sub_smul, one_smul, smul_sub]; abel
  have hseg_cpt : IsCompact (segment ℝ p q) := by
    rw [hseg_eq]
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hseg_cpt.exists_thickening_subset_open hU hseg
  have hK_cpt : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2) + segment ℝ p q) :=
    (isCompact_closedBall 0 (δ / 2)).add hseg_cpt
  have hK_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2) + segment ℝ p q ⊆ U := by
    rintro w ⟨z, hz, y, hy, rfl⟩
    refine hδ_sub (mem_thickening_iff.mpr ⟨y, hy, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt (half_lt_self hδ_pos)
  obtain ⟨K, hK_lip⟩ := (hψ_lip.mono hK_sub).exists_lipschitzOnWith_of_compact hK_cpt
  have hae_diff : ∀ᵐ x ∂volume.restrict U, DifferentiableAt ℝ (∇ ψ) x := by
    rw [ae_restrict_iff' hU.measurableSet]
    exact hψ_lip.ae_differentiableAt_of_mem hU
  let good : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ∈ U ∧ DifferentiableAt ℝ (∇ ψ) x ∧ ∀ w, 0 ≤ ⟪fderiv ℝ (∇ ψ) x w, w⟫_ℝ}
  have hbad_null : (volume : Measure (EuclideanSpace ℝ (Fin n))) (U \ good) = 0 := by
    have hae : ∀ᵐ x ∂volume.restrict U, x ∈ good := by
      filter_upwards [ae_restrict_mem hU.measurableSet, hae_diff, hhess] with x hxU hd hh
      exact ⟨hxU, hd, hh⟩
    have hnot : (volume.restrict U) {x | x ∉ good} = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply' hU.measurableSet] at hnot
    exact measure_mono_null (fun x (hx : x ∈ U \ good) ↦
      (⟨hx.2, hx.1⟩ : x ∈ {w | w ∉ good} ∩ U)) hnot
  obtain ⟨M, hM_sub, hM_meas, hM_null⟩ := exists_measurable_superset_of_null hbad_null
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun tz ↦ p + tz.2 + tz.1 • v
  have hΦ_meas : Measurable Φ := by fun_prop
  have hae_z : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), p + z + t • v ∉ M := by
    refine (Measure.ae_ae_comm (hM_meas.compl.preimage hΦ_meas)).mp ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [ae_iff]
    have hpre : {z : EuclideanSpace ℝ (Fin n) | ¬ p + z + t • v ∉ M} =
        (fun z ↦ (p + t • v) + z) ⁻¹' M := by
      ext z; simp only [mem_ofPred_eq, not_not, mem_preimage]
      have heq : p + z + t • v = p + t • v + z := by abel
      rw [heq]
    rw [hpre]
    exact (measurePreserving_add_left volume (p + t • v)).measure_preimage
      hM_meas.nullMeasurableSet |>.trans hM_null
  have hmem_K : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2),
      ∀ t ∈ Icc (0 : ℝ) 1, p + z + t • v ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2) + segment ℝ p q := by
    intro z hz t ht
    refine ⟨z, hz, p + t • v, ?_, ?_⟩
    · rw [hseg_eq]; exact ⟨t, ht, rfl⟩
    · change z + (p + t • v) = p + z + t • v; abel
  have hnonneg_ball : ∀ r ∈ Ioo (0 : ℝ) (δ / 2),
      ∃ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
        0 ≤ ⟪∇ ψ (q + z) - ∇ ψ (p + z), v⟫_ℝ := by
    intro r hr
    have hball_pos : (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 :=
      (Metric.measure_ball_pos volume 0 hr.1).ne'
    have hrestrict : ∀ᵐ z ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r),
        ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), p + z + t • v ∉ M :=
      ae_restrict_of_ae hae_z
    have hne : NeBot (ae (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r))) :=
      ae_neBot.mpr (by simp [hball_pos])
    obtain ⟨z, hz_ae, hz_ball⟩ :=
      (hrestrict.and (ae_restrict_mem measurableSet_ball)).exists
    have hz_cb : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2) :=
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz_ball).le.trans hr.2.le)
    refine ⟨z, hz_ball, ?_⟩
    let g : ℝ → ℝ := fun t ↦ ⟪∇ ψ (p + z + t • v), v⟫_ℝ
    have hg_lip : LipschitzOnWith (‖v‖₊ * (K * ‖v‖₊)) g (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
      rw [Real.dist_eq, ← inner_sub_left]
      calc |⟪∇ ψ (p + z + t₁ • v) - ∇ ψ (p + z + t₂ • v), v⟫_ℝ|
          ≤ ‖∇ ψ (p + z + t₁ • v) - ∇ ψ (p + z + t₂ • v)‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ ((K : ℝ) * dist (p + z + t₁ • v) (p + z + t₂ • v)) * ‖v‖ := by
            gcongr
            rw [← dist_eq_norm]
            exact hK_lip.dist_le_mul _ (hmem_K z hz_cb t₁ ht₁) _ (hmem_K z hz_cb t₂ ht₂)
        _ = (‖v‖₊ * (K * ‖v‖₊) : ℝ≥0) * dist t₁ t₂ := by
            rw [dist_eq_norm, show p + z + t₁ • v - (p + z + t₂ • v) = (t₁ - t₂) • v by
              rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
            push_cast; ring
    have hg_ac : AbsolutelyContinuousOnInterval g 0 1 := hg_lip.absolutelyContinuousOnInterval
    have hftc : ∫ t in (0 : ℝ)..1, deriv g t = g 1 - g 0 :=
      hg_ac.integral_deriv_eq_sub_of_finiteDimensional
    have hg10 : g 1 - g 0 = ⟪∇ ψ (q + z) - ∇ ψ (p + z), v⟫_ℝ := by
      simp only [g, one_smul, zero_smul, add_zero, ← inner_sub_left]
      have hqp : p + z + v = q + z := by dsimp only [v]; abel
      rw [hqp]
    rw [← hg10, ← hftc, intervalIntegral.integral_of_le zero_le_one]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hz_ae, ae_restrict_mem measurableSet_Ioc] with t htM htIoc
    have ht_memU : p + z + t • v ∈ U := hK_sub (hmem_K z hz_cb t (Ioc_subset_Icc_self htIoc))
    have ht_good : p + z + t • v ∈ good := by
      by_contra hnot
      exact htM (hM_sub ⟨ht_memU, hnot⟩)
    have hgd : HasDerivAt g ⟪fderiv ℝ (∇ ψ) (p + z + t • v) v, v⟫_ℝ t := by
      have hf1 : HasFDerivAt (∇ ψ) (fderiv ℝ (∇ ψ) (p + z + t • v)) (p + z + t • v) :=
        ht_good.2.1.hasFDerivAt
      have hsub : HasDerivAt (∇ ψ ∘ fun s : ℝ ↦ p + z + s • v)
          (fderiv ℝ (∇ ψ) (p + z + t • v) v) t :=
        hf1.comp_hasDerivAt t (hasDerivAt_affine_line (p + z) v t)
      exact (hsub.inner ℝ (hasDerivAt_const t v)).congr_deriv (by simp)
    rw [hgd.deriv]
    exact ht_good.2.2 v
  have hcont0 : ContinuousAt (fun z ↦ ⟪∇ ψ (q + z) - ∇ ψ (p + z), v⟫_ℝ) 0 := by
    have hgc : ContinuousOn (∇ ψ) U :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
        (hψ_cd.continuousOn_fderiv_of_isOpen hU le_rfl)
    have h1 : ContinuousAt (fun z ↦ ∇ ψ (q + z)) 0 :=
      (hgc.continuousAt (hU.mem_nhds hq)).comp_of_eq
        (continuous_const.add continuous_id).continuousAt (add_zero q)
    have h2 : ContinuousAt (fun z ↦ ∇ ψ (p + z)) 0 :=
      (hgc.continuousAt (hU.mem_nhds hp)).comp_of_eq
        (continuous_const.add continuous_id).continuousAt (add_zero p)
    exact (h1.sub h2).inner continuousAt_const
  by_contra hlt; push Not at hlt
  have hev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ⟪∇ ψ (q + z) - ∇ ψ (p + z), v⟫_ℝ < 0 :=
    hcont0.eventually (Iio_mem_nhds (by simpa using hlt))
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp hev
  let r := min (r₀ / 2) (δ / 4)
  have hr : r ∈ Ioo (0 : ℝ) (δ / 2) :=
    ⟨lt_min (by positivity) (by positivity), (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨z, hz_ball, hz_ge⟩ := hnonneg_ball r hr
  have hz_lt : ⟪∇ ψ (q + z) - ∇ ψ (p + z), v⟫_ℝ < 0 :=
    hr₀_sub ((mem_ball.mp hz_ball).trans_le ((min_le_left _ _).trans (by linarith)))
  linarith

/-- **Strong convexity of `C^{1,1}` functions** (`lem:c11-strong-convexity`): on an open convex set
`U`, `IsC11UniformlyConvexOn U ρ c₀` implies the quadratic lower bound
`ρ x + ⟪∇ ρ x, y - x⟫_ℝ + (c₀ / 2) * ‖y - x‖ ^ 2 ≤ ρ y` for all `x, y ∈ U`. -/
theorem strongConvexity_of_isC11UniformlyConvexOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hρ : IsC11UniformlyConvexOn U ρ c₀) :
    ∀ x ∈ U, ∀ y ∈ U, ρ x + ⟪∇ ρ x, y - x⟫_ℝ + (c₀ / 2) * ‖y - x‖ ^ 2 ≤ ρ y := by
  obtain ⟨hc₀, hρ_cd, hρ_lip, hhess⟩ := (isC11UniformlyConvexOn_iff U ρ c₀).mp hρ
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ρ z - (c₀ / 2) * ‖z‖ ^ 2
  have hψ_cd : ContDiffOn ℝ 1 ψ U :=
    hρ_cd.sub (contDiffOn_const.mul
      (contDiff_norm_sq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).contDiffOn)
  have hgrad_eq : EqOn (∇ ψ) (fun z ↦ ∇ ρ z - c₀ • z) U :=
    fun z hz ↦ gradient_sub_half_norm_sq hU hρ_cd c₀ hz
  have hψ_lip : LocallyLipschitzOn U (∇ ψ) := by
    intro x hx
    obtain ⟨K, t, ht, hKt⟩ := hρ_lip hx
    have hsmul : LipschitzWith ‖c₀‖₊ (fun z : EuclideanSpace ℝ (Fin n) ↦ c₀ • z) :=
      lipschitzWith_smul c₀
    refine ⟨K + ‖c₀‖₊, t ∩ U, Filter.inter_mem ht self_mem_nhdsWithin, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rw [hgrad_eq ha.2, hgrad_eq hb.2]
    exact ((hKt.mono inter_subset_left).sub hsmul.lipschitzOnWith).dist_le_mul a ha b hb
  have hψ_hess : ∀ᵐ x ∂volume.restrict U, ∀ v : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪fderiv ℝ (∇ ψ) x v, v⟫_ℝ := by
    have hae_diff : ∀ᵐ x ∂volume.restrict U, DifferentiableAt ℝ (∇ ρ) x := by
      rw [ae_restrict_iff' hU.measurableSet]
      exact hρ_lip.ae_differentiableAt_of_mem hU
    filter_upwards [ae_restrict_mem hU.measurableSet, hae_diff, hhess] with x hxU hd hh v
    have hev : ∇ ψ =ᶠ[𝓝 x] fun z ↦ ∇ ρ z - c₀ • z :=
      Eventually.mono (hU.mem_nhds hxU) fun z hz ↦ hgrad_eq hz
    have hfd : HasFDerivAt (∇ ψ) (fderiv ℝ (∇ ρ) x - c₀ • ContinuousLinearMap.id ℝ _) x := by
      refine (hd.hasFDerivAt.sub ?_).congr_of_eventuallyEq hev
      exact (ContinuousLinearMap.id ℝ _).hasFDerivAt.const_smul c₀
    rw [hfd.fderiv, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linarith [hh v]
  have hmono : ∀ p ∈ U, ∀ q ∈ U, 0 ≤ ⟪∇ ψ q - ∇ ψ p, q - p⟫_ℝ :=
    fun p hp q hq ↦ inner_gradient_sub_nonneg_of_ae_hessian_nonneg hU hconv hψ_cd hψ_lip
      hψ_hess hp hq
  intro x hx y hy
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    hconv.add_smul_sub_mem hx hy ht
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (ψ ∘ γ) ⟪∇ ψ (γ t), y - x⟫_ℝ t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hψd : DifferentiableAt ℝ ψ (γ t) :=
      (hψ_cd.contDiffAt (hU.mem_nhds (hγ_mem t ht))).differentiableAt one_ne_zero
    exact (hψd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_affine_line x (y - x) t)).congr_deriv
      (by rw [← inner_gradient_left])
  have hcont : ContinuousOn (fun t : ℝ ↦ ⟪∇ ψ (γ t), y - x⟫_ℝ) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hgc : ContinuousOn (∇ ψ) U :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
        (hψ_cd.continuousOn_fderiv_of_isOpen hU le_rfl)
    exact (hgc.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      hγ_mem).inner continuousOn_const
  have hftc : ∫ t in (0 : ℝ)..1, ⟪∇ ψ (γ t), y - x⟫_ℝ = ψ y - ψ x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    simpa [γ] using h
  have hge : ⟪∇ ψ x, y - x⟫_ℝ ≤ ψ y - ψ x := by
    rw [← hftc]
    have hconst : ∫ _t in (0 : ℝ)..1, ⟪∇ ψ x, y - x⟫_ℝ = ⟪∇ ψ x, y - x⟫_ℝ := by simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      hcont.intervalIntegrable fun t ht ↦ ?_
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [γ]
    · have hm := hmono x hx (γ t) (hγ_mem t ht)
      rw [show γ t - x = t • (y - x) by simp [γ], real_inner_smul_right] at hm
      have h0 : 0 ≤ ⟪∇ ψ (γ t) - ∇ ψ x, y - x⟫_ℝ :=
        nonneg_of_mul_nonneg_right hm ht0
      rw [inner_sub_left] at h0; linarith
  have hgx : ∇ ψ x = ∇ ρ x - c₀ • x := hgrad_eq hx
  rw [hgx, inner_sub_left, real_inner_smul_left] at hge
  have hsq : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hxy : ⟪x, y - x⟫_ℝ = ⟪x, y⟫_ℝ - ‖x‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  simp only [ψ] at hge
  nlinarith

/-- On an open convex set `U`, `IsC11UniformlyConvexOn U ρ c₀` implies convexity of
`x ↦ ρ x - (c₀ / 2) * ‖x‖ ^ 2` on `U`. -/
theorem convexOn_sub_half_norm_sq_of_isC11UniformlyConvexOn
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hρ : IsC11UniformlyConvexOn U ρ c₀) :
    ConvexOn ℝ U (fun x ↦ ρ x - (c₀ / 2) * ‖x‖ ^ 2) := by
  have hsc := strongConvexity_of_isC11UniformlyConvexOn hU hconv hρ
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ U := hconv hx hy ha hb hab
  have h1 := hsc z hz x hx
  have h2 := hsc z hz y hy
  have hsqx : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪z, x⟫_ℝ + ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hsqy : ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪z, y⟫_ℝ + ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hlin : a * ⟪∇ ρ z, x - z⟫_ℝ + b * ⟪∇ ρ z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z by
        rw [smul_sub, smul_sub, add_smul]; abel,
      hab, one_smul, sub_self, inner_zero_right]
  have hlin2 : a * ⟪z, x⟫_ℝ + b * ⟪z, y⟫_ℝ = ‖z‖ ^ 2 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      real_inner_self_eq_norm_sq]
  have hcombine := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  simp only [smul_eq_mul]
  calc ρ z - c₀ / 2 * ‖z‖ ^ 2
      = (a + b) * ρ z + (a * ⟪∇ ρ z, x - z⟫_ℝ + b * ⟪∇ ρ z, y - z⟫_ℝ) -
          c₀ / 2 * (2 * (a * ⟪z, x⟫_ℝ + b * ⟪z, y⟫_ℝ) - (a + b) * ‖z‖ ^ 2) := by
            rw [hab, hlin, hlin2]; ring
    _ = a * (ρ z + ⟪∇ ρ z, x - z⟫_ℝ + c₀ / 2 * ‖x - z‖ ^ 2) +
          b * (ρ z + ⟪∇ ρ z, y - z⟫_ℝ + c₀ / 2 * ‖y - z‖ ^ 2) -
          (a * (c₀ / 2 * ‖x‖ ^ 2) + b * (c₀ / 2 * ‖y‖ ^ 2)) := by
            rw [hsqx, hsqy]; ring
    _ ≤ a * ρ x + b * ρ y - (a * (c₀ / 2 * ‖x‖ ^ 2) + b * (c₀ / 2 * ‖y‖ ^ 2)) := by
            linarith [hcombine]
    _ = a * (ρ x - c₀ / 2 * ‖x‖ ^ 2) + b * (ρ y - c₀ / 2 * ‖y‖ ^ 2) := by ring

/-- On an open convex set `U`, every `C^{1,1}` uniformly convex function `ρ` is convex on `U`. -/
theorem convexOn_of_isC11UniformlyConvexOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hρ : IsC11UniformlyConvexOn U ρ c₀) :
    ConvexOn ℝ U ρ := by
  have hsc := strongConvexity_of_isC11UniformlyConvexOn hU hconv hρ
  have hc₀ : 0 < c₀ := hρ.1
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ U := hconv hx hy ha hb hab
  have h1 : ρ z + ⟪∇ ρ z, x - z⟫_ℝ ≤ ρ x := by
    have := hsc z hz x hx; nlinarith [sq_nonneg ‖x - z‖]
  have h2 : ρ z + ⟪∇ ρ z, y - z⟫_ℝ ≤ ρ y := by
    have := hsc z hz y hy; nlinarith [sq_nonneg ‖y - z‖]
  have hlin : a * ⟪∇ ρ z, x - z⟫_ℝ + b * ⟪∇ ρ z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z by
        rw [smul_sub, smul_sub, add_smul]; abel,
      hab, one_smul, sub_self, inner_zero_right]
  have hcombine := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  simp only [smul_eq_mul]
  calc ρ z = (a + b) * ρ z + (a * ⟪∇ ρ z, x - z⟫_ℝ + b * ⟪∇ ρ z, y - z⟫_ℝ) := by
          rw [hab, hlin]; ring
    _ = a * (ρ z + ⟪∇ ρ z, x - z⟫_ℝ) + b * (ρ z + ⟪∇ ρ z, y - z⟫_ℝ) := by ring
    _ ≤ a * ρ x + b * ρ y := hcombine

end StrongConvexity

/-! ### Section 2: Uniform convexity and outward normal from a `C^{1,1}` defining function -/

section FromDefiningFunction

variable {n : ℕ}

private lemma eq_or_eq_neg_of_unit_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : ∀ τ : E, ⟪τ, v⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0) :
    u = v ∨ u = -v := by
  have hτu : ⟪u, u - ⟪u, v⟫_ℝ • v⟫_ℝ = 0 := horth _ (by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hτu
  rcases mul_eq_zero.mp (by nlinarith : (⟪u, v⟫_ℝ - 1) * (⟪u, v⟫_ℝ + 1) = 0) with h1 | hm1
  · left; exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_sub_sq_real, hu, hv]; linarith
  · right; exact eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_add_sq_real, hu, hv]; linarith

/-- Every domain represented as `{x ∈ U | ρ x < 0}` for a `C^{1,1}` uniformly convex function `ρ`
on an open convex set `U` is convex. -/
theorem convex_of_definingFunction {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : ℝ}
    (hU : IsOpen U) (hconvU : Convex ℝ U) (hρ : IsC11UniformlyConvexOn U ρ c₀)
    (hΩ_eq : Ω = {x ∈ U | ρ x < 0}) : Convex ℝ Ω := by
  rw [hΩ_eq]
  exact (convexOn_of_isC11UniformlyConvexOn hU hconvU hρ).convex_lt 0

/-- The gradient of a `C^{1,1}` uniformly convex defining function never vanishes on
`frontier Ω`. -/
theorem gradient_ne_zero_of_definingFunction {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : ℝ} (hne : Ω.Nonempty)
    (hU : IsOpen U) (hconvU : Convex ℝ U) (hclU : closure Ω ⊆ U)
    (hρ : IsC11UniformlyConvexOn U ρ c₀)
    (hΩ_eq : Ω = {x ∈ U | ρ x < 0}) (hfr_eq : frontier Ω = {x ∈ U | ρ x = 0})
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) : ∇ ρ x ≠ 0 := by
  intro h0
  rcases hne with ⟨y, hy⟩
  have hxU : x ∈ U := hclU (frontier_subset_closure hx)
  have hyU : y ∈ U := hclU (subset_closure hy)
  have hρx : ρ x = 0 := (show x ∈ {z ∈ U | ρ z = 0} by rwa [← hfr_eq]).2
  have hρy : ρ y < 0 := (show y ∈ {z ∈ U | ρ z < 0} by rwa [← hΩ_eq]).2
  have hsc := strongConvexity_of_isC11UniformlyConvexOn hU hconvU hρ x hxU y hyU
  rw [hρx, h0, inner_zero_left, zero_add, zero_add] at hsc
  have hc₀ : 0 < c₀ := hρ.1
  nlinarith [sq_nonneg ‖y - x‖]

/-- Representation formula `ν(x) = ‖∇ ρ x‖⁻¹ • ∇ ρ x` (`eq:rep-normal`) on `frontier Ω` for any
`C^{1,1}` uniformly convex defining function `ρ` of a `C¹` domain `Ω`. -/
theorem c1OutwardNormal_eq_of_definingFunction {hn : 0 < n}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : ℝ}
    (hΩ : IsC1Domain hn Ω) (hU : IsOpen U) (hconvU : Convex ℝ U) (hclU : closure Ω ⊆ U)
    (hρ : IsC11UniformlyConvexOn U ρ c₀)
    (hΩ_eq : Ω = {x ∈ U | ρ x < 0}) (hfr_eq : frontier Ω = {x ∈ U | ρ x = 0})
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    c1OutwardNormal hn Ω x = ‖∇ ρ x‖⁻¹ • ∇ ρ x := by
  have hg_ne : ∇ ρ x ≠ 0 :=
    gradient_ne_zero_of_definingFunction hΩ.nonempty hU hconvU hclU hρ hΩ_eq hfr_eq hx
  let u := ‖∇ ρ x‖⁻¹ • ∇ ρ x
  have hu_n : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne)]
  have horth : ∀ τ, ⟪τ, c1OutwardNormal hn Ω x⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0 := fun τ hτ ↦ by
    obtain ⟨γ, hγ0, hγd, hγf⟩ := exists_c1_boundary_curve hΩ hx hτ
    have hxU : x ∈ U := hclU (frontier_subset_closure hx)
    have hρd : DifferentiableAt ℝ ρ x :=
      (hρ.2.1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (ρ ∘ γ) ⟪∇ ρ x, τ⟫_ℝ 0 := by
      have hf0 : HasFDerivAt ρ (fderiv ℝ ρ x) (γ 0) := by rw [hγ0]; exact hρd.hasFDerivAt
      exact (hf0.comp_hasDerivAt 0 hγd).congr_deriv (by rw [← inner_gradient_left])
    have hev0 : (ρ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] 0 :=
      hγf.mono fun t ht ↦ (show γ t ∈ {z ∈ U | ρ z = 0} by rwa [← hfr_eq]).2
    have hgτ : ⟪∇ ρ x, τ⟫_ℝ = 0 :=
      (hcomp.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const 0 0)
    simp [u, real_inner_smul_left, hgτ]
  rcases eq_or_eq_neg_of_unit_orth hu_n (norm_c1OutwardNormal hΩ hx) horth with heq | hneg
  · exact heq.symm
  · exfalso
    obtain ⟨ε, hε, hspec⟩ :=
      (isBoundaryOutwardNormal_iff.mp (isBoundaryOutwardNormal_c1OutwardNormal hΩ)).2 x hx
    let y := x - (ε / 2) • c1OutwardNormal hn Ω x
    have hyΩ : y ∈ Ω := (hspec (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).1
    have hxU : x ∈ U := hclU (frontier_subset_closure hx)
    have hyU : y ∈ U := hclU (subset_closure hyΩ)
    have hρx : ρ x = 0 := (show x ∈ {z ∈ U | ρ z = 0} by rwa [← hfr_eq]).2
    have hρy : ρ y < 0 := (show y ∈ {z ∈ U | ρ z < 0} by rwa [← hΩ_eq]).2
    have hsc := strongConvexity_of_isC11UniformlyConvexOn hU hconvU hρ x hxU y hyU
    have hg_eq : ∇ ρ x = -(‖∇ ρ x‖ • c1OutwardNormal hn Ω x) :=
      calc ∇ ρ x = (‖∇ ρ x‖ * ‖∇ ρ x‖⁻¹) • ∇ ρ x := by
              rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg_ne), one_smul]
        _ = ‖∇ ρ x‖ • u := mul_smul _ _ _
        _ = ‖∇ ρ x‖ • (-c1OutwardNormal hn Ω x) := by rw [hneg]
        _ = -(‖∇ ρ x‖ • c1OutwardNormal hn Ω x) := smul_neg _ _
    have hinner : ⟪∇ ρ x, y - x⟫_ℝ = (ε / 2) * ‖∇ ρ x‖ := by
      nth_rw 1 [hg_eq]
      rw [show y - x = -((ε / 2) • c1OutwardNormal hn Ω x) by simp [y],
        inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_c1OutwardNormal hΩ hx]
      ring
    rw [hρx, zero_add, hinner] at hsc
    have hc₀ : 0 < c₀ := hρ.1
    have hgn_pos : 0 < ‖∇ ρ x‖ := norm_pos_iff.mpr hg_ne
    nlinarith [sq_nonneg ‖y - x‖, half_pos hε]

/-- **Direction `(ii) ⟹ (i)`** (`thm:c11-defining-function`): a bounded `C^{1,1}` domain admitting
a `C^{1,1}` uniformly convex defining function on an open convex neighborhood `U ⊇ closure Ω` is
geometrically uniformly convex. -/
theorem isUniformlyConvexC11Domain_of_definingFunction {hn : 0 < n}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : ℝ}
    (hΩ : IsC11Domain hn Ω) (hU : IsOpen U) (hconvU : Convex ℝ U) (hclU : closure Ω ⊆ U)
    (hρ : IsC11UniformlyConvexOn U ρ c₀)
    (hΩ_eq : Ω = {x ∈ U | ρ x < 0}) (hfr_eq : frontier Ω = {x ∈ U | ρ x = 0}) :
    IsUniformlyConvexC11Domain hn Ω := by
  have hC1 := hΩ.isC1Domain
  have hgrad_cont : ContinuousOn (∇ ρ) (frontier Ω) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hρ.2.1.continuousOn_fderiv_of_isOpen hU le_rfl)).mono (frontier_subset_closure.trans hclU)
  obtain ⟨M₀, hM₀⟩ := hC1.isCompact_frontier.exists_bound_of_continuousOn hgrad_cont
  let M := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc₀ : 0 < c₀ := hρ.1
  refine (isUniformlyConvexC11Domain_iff hn Ω).mpr
    ⟨hΩ, c₀ / (2 * M), by positivity, fun x hx y hy ↦ ?_⟩
  have hxU : x ∈ U := hclU (frontier_subset_closure hx)
  have hyU : y ∈ U := hclU hy
  have hρx : ρ x = 0 := (show x ∈ {z ∈ U | ρ z = 0} by rwa [← hfr_eq]).2
  have hρy : ρ y ≤ 0 := by
    by_cases hyΩ : y ∈ Ω
    · exact ((show y ∈ {z ∈ U | ρ z < 0} by rwa [← hΩ_eq]).2).le
    · have hyf : y ∈ frontier Ω := ⟨hy, by rwa [hC1.isOpen.interior_eq]⟩
      exact ((show y ∈ {z ∈ U | ρ z = 0} by rwa [← hfr_eq]).2).le
  have hsc := strongConvexity_of_isC11UniformlyConvexOn hU hconvU hρ x hxU y hyU
  rw [hρx, zero_add] at hsc
  have hle_grad : ⟪∇ ρ x, y - x⟫_ℝ ≤ -(c₀ / 2) * ‖y - x‖ ^ 2 := by linarith
  have hgn_pos : 0 < ‖∇ ρ x‖ := norm_pos_iff.mpr
    (gradient_ne_zero_of_definingFunction hC1.nonempty hU hconvU hclU hρ hΩ_eq hfr_eq hx)
  have hgn_le : ‖∇ ρ x‖ ≤ M := (hM₀ x hx).trans (le_max_left _ _)
  rw [c1OutwardNormal_eq_of_definingFunction hC1 hU hconvU hclU hρ hΩ_eq hfr_eq hx,
    real_inner_smul_left]
  calc ‖∇ ρ x‖⁻¹ * ⟪∇ ρ x, y - x⟫_ℝ
      ≤ ‖∇ ρ x‖⁻¹ * (-(c₀ / 2) * ‖y - x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle_grad (inv_nonneg.mpr hgn_pos.le)
    _ = -(c₀ / (2 * ‖∇ ρ x‖)) * ‖y - x‖ ^ 2 := by ring
    _ ≤ -(c₀ / (2 * M)) * ‖y - x‖ ^ 2 := by
        have hdiv : c₀ / (2 * M) ≤ c₀ / (2 * ‖∇ ρ x‖) :=
          div_le_div_of_nonneg_left hc₀.le (mul_pos two_pos hgn_pos) (by linarith)
        nlinarith [sq_nonneg ‖y - x‖]

end FromDefiningFunction

/-! ### Section 3: Strict convexity, global defining function, and equivalence -/

section GlobalDefiningFunction

variable {n : ℕ}

/-- Every geometrically uniformly convex bounded `C¹` domain is strictly convex. -/
theorem IsUniformlyConvexC1Domain.isStrictlyConvexDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexC1Domain hn Ω) :
    IsStrictlyConvexDomain Ω := by
  obtain ⟨hC1, κ, hκ, hunif⟩ := (isUniformlyConvexC1Domain_iff hn Ω).mp hΩ
  refine (isStrictlyConvexDomain_iff_inner_c1OutwardNormal_neg hC1 hΩ.convex).mpr
    fun x hx y hy hyx ↦ ?_
  have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))
  nlinarith [hunif x hx y hy]

/-- Every uniformly convex bounded `C^{1,1}` domain is strictly convex. -/
theorem IsUniformlyConvexC11Domain.isStrictlyConvexDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexC11Domain hn Ω) :
    IsStrictlyConvexDomain Ω :=
  hΩ.isUniformlyConvexC1Domain.isStrictlyConvexDomain

private lemma isUniformlyConvexC11Domain_preimage_add {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexC11Domain hn Ω)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsUniformlyConvexC11Domain hn {z | z + x₀ ∈ Ω} ∧
      closure {z | z + x₀ ∈ Ω} = {z | z + x₀ ∈ closure Ω} ∧
      frontier {z | z + x₀ ∈ Ω} = {z | z + x₀ ∈ frontier Ω} := by
  let Ωs : Set (EuclideanSpace ℝ (Fin n)) := {z | z + x₀ ∈ Ω}
  let T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := Homeomorph.addRight x₀
  have hΩs_eq : Ωs = T ⁻¹' Ω := rfl
  have hcl_s : closure Ωs = {z | z + x₀ ∈ closure Ω} := by
    rw [hΩs_eq, ← T.preimage_closure]; rfl
  have hfr_s : frontier Ωs = {z | z + x₀ ∈ frontier Ω} := by
    rw [hΩs_eq, ← T.preimage_frontier]; rfl
  obtain ⟨h11, κ, hκ, hunif⟩ := (isUniformlyConvexC11Domain_iff hn Ω).mp hΩ
  obtain ⟨hopen, hbdd, hne, hcharts⟩ := (isC11Domain_iff hn Ω).mp h11
  have hopen_s : IsOpen Ωs := hopen.preimage T.continuous
  have hbdd_s : Bornology.IsBounded Ωs := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖x₀‖, fun z hz ↦ ?_⟩
    have hzx : ‖z + x₀‖ ≤ R := hR (z + x₀) hz
    calc ‖z‖ = ‖(z + x₀) - x₀‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖z + x₀‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ R + ‖x₀‖ := by linarith
  have hne_s : Ωs.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y - x₀, by change (y - x₀) + x₀ ∈ Ω; rwa [sub_add_cancel]⟩
  have hchart_at : ∀ z₀ ∈ frontier Ωs,
      ∃ (Us V : Set (EuclideanSpace ℝ (Fin n)))
        (Φs Ψs : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
        IsOpen Us ∧ IsOpen V ∧ z₀ ∈ Us ∧ MapsTo Φs Us V ∧ MapsTo Ψs V Us ∧
        LeftInvOn Ψs Φs Us ∧ RightInvOn Ψs Φs V ∧
        ContDiffOn ℝ 1 Φs Us ∧ ContDiffOn ℝ 1 Ψs V ∧
        LipschitzOnWith K (fderiv ℝ Φs) Us ∧ LipschitzOnWith K (fderiv ℝ Ψs) V ∧
        (∀ z ∈ Us, z ∈ Ωs ↔ 0 < (Φs z) ⟨0, hn⟩) ∧
        c1OutwardNormal hn Ωs z₀ = c1OutwardNormal hn Ω (z₀ + x₀) := by
    intro z₀ hz₀
    have hz₀_fr : z₀ + x₀ ∈ frontier Ω := by rwa [hfr_s] at hz₀
    obtain ⟨U, V, Φ, Ψ, K, hU, hV, hmem, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hΦlip, hΨlip, hchart⟩ :=
      hcharts (z₀ + x₀) hz₀_fr
    let Us : Set (EuclideanSpace ℝ (Fin n)) := T ⁻¹' U
    let Φs : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ Φ (z + x₀)
    let Ψs : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ Ψ y - x₀
    have hUs_open : IsOpen Us := hU.preimage T.continuous
    have hΦs_maps : MapsTo Φs Us V := fun z hz ↦ hΦUV hz
    have hΨs_maps : MapsTo Ψs V Us := fun y hy ↦ by
      change Ψ y - x₀ + x₀ ∈ U; rw [sub_add_cancel]; exact hΨVU hy
    have hLs : LeftInvOn Ψs Φs Us := fun z hz ↦ by
      have hz' : z + x₀ ∈ U := hz
      change Ψ (Φ (z + x₀)) - x₀ = z; rw [hL hz', add_sub_cancel_right]
    have hRs : RightInvOn Ψs Φs V := fun y hy ↦ by
      change Φ (Ψ y - x₀ + x₀) = y; rw [sub_add_cancel]; exact hR hy
    have hΦs_cd : ContDiffOn ℝ 1 Φs Us :=
      hΦcd.comp (contDiffOn_id.add contDiffOn_const) (fun _ hz ↦ hz)
    have hΨs_cd : ContDiffOn ℝ 1 Ψs V := hΨcd.sub contDiffOn_const
    have hfd_Φs : ∀ z ∈ Us, fderiv ℝ Φs z = fderiv ℝ Φ (z + x₀) := fun z hz ↦ by
      have hz' : z + x₀ ∈ U := hz
      have hΦd := ((hΦcd.contDiffAt (hU.mem_nhds hz')).differentiableAt one_ne_zero).hasFDerivAt
      have h1 : HasFDerivAt Φs (fderiv ℝ Φ (z + x₀)) z := by
        simpa [Φs, Function.comp_def] using hΦd.comp z ((hasFDerivAt_id z).add_const x₀)
      exact h1.fderiv
    have hfd_Ψs : ∀ y ∈ V, fderiv ℝ Ψs y = fderiv ℝ Ψ y := fun y hy ↦ by
      have hΨd := ((hΨcd.contDiffAt (hV.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
      exact (hΨd.sub_const x₀).fderiv
    have hΦs_lip : LipschitzOnWith K (fderiv ℝ Φs) Us :=
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
        rw [hfd_Φs a ha, hfd_Φs b hb]
        simpa [dist_eq_norm] using hΦlip.dist_le_mul (a + x₀) ha (b + x₀) hb
    have hΨs_lip : LipschitzOnWith K (fderiv ℝ Ψs) V :=
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
        rw [hfd_Ψs a ha, hfd_Ψs b hb]; exact hΨlip.dist_le_mul a ha b hb
    have hchart_s : ∀ z ∈ Us, z ∈ Ωs ↔ 0 < (Φs z) ⟨0, hn⟩ := fun z hz ↦ hchart (z + x₀) hz
    have hν_eq : c1OutwardNormal hn Ωs z₀ = c1OutwardNormal hn Ω (z₀ + x₀) := by
      rw [c1OutwardNormal_eq_of_chart hopen_s hUs_open hV hΦs_maps hΨs_maps hLs hRs hΦs_cd hΨs_cd
            hchart_s hmem hz₀,
          c1OutwardNormal_eq_of_chart hopen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hmem hz₀_fr]
      let c0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
          (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
      have hΦd := ((hΦcd.contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
      have hfd1 : fderiv ℝ (fun w ↦ Φs w ⟨0, hn⟩) z₀ = c0.comp (fderiv ℝ Φ (z₀ + x₀)) := by
        have h1 : HasFDerivAt (fun w ↦ Φs w ⟨0, hn⟩) (c0.comp (fderiv ℝ Φ (z₀ + x₀))) z₀ := by
          simpa [Φs, c0, Function.comp_def] using
            (c0.hasFDerivAt.comp (z₀ + x₀) hΦd).comp z₀ ((hasFDerivAt_id z₀).add_const x₀)
        exact h1.fderiv
      have hfd2 : fderiv ℝ (fun w ↦ Φ w ⟨0, hn⟩) (z₀ + x₀) = c0.comp (fderiv ℝ Φ (z₀ + x₀)) := by
        have h2 : HasFDerivAt (fun w ↦ Φ w ⟨0, hn⟩) (c0.comp (fderiv ℝ Φ (z₀ + x₀))) (z₀ + x₀) := by
          simpa [c0, Function.comp_def] using c0.hasFDerivAt.comp (z₀ + x₀) hΦd
        exact h2.fderiv
      have hgrad_eq : ∇ (fun w ↦ Φs w ⟨0, hn⟩) z₀ = ∇ (fun w ↦ Φ w ⟨0, hn⟩) (z₀ + x₀) := by
        rw [gradient, gradient, hfd1, hfd2]
      rw [hgrad_eq]
    exact ⟨Us, V, Φs, Ψs, K, hUs_open, hV, hmem, hΦs_maps, hΨs_maps, hLs, hRs, hΦs_cd, hΨs_cd,
      hΦs_lip, hΨs_lip, hchart_s, hν_eq⟩
  have h11_s : IsC11Domain hn Ωs := (isC11Domain_iff hn Ωs).mpr
    ⟨hopen_s, hbdd_s, hne_s, fun z₀ hz₀ ↦ by
      obtain ⟨Us, V, Φs, Ψs, K, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11', h12, _⟩ :=
        hchart_at z₀ hz₀
      exact ⟨Us, V, Φs, Ψs, K, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11', h12⟩⟩
  have hν_trans : ∀ z ∈ frontier Ωs, c1OutwardNormal hn Ωs z = c1OutwardNormal hn Ω (z + x₀) :=
    fun z hz ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hν⟩ := hchart_at z hz; exact hν
  refine ⟨(isUniformlyConvexC11Domain_iff hn Ωs).mpr ⟨h11_s, κ, hκ, fun z hz w hw ↦ ?_⟩,
    hcl_s, hfr_s⟩
  have hz' : z + x₀ ∈ frontier Ω := by rwa [hfr_s] at hz
  have hw' : w + x₀ ∈ closure Ω := by rwa [hcl_s] at hw
  rw [hν_trans z hz]
  simpa [add_sub_add_right_eq_sub] using hunif (z + x₀) hz' (w + x₀) hw'

/-- **Direction `(i) ⟹ (ii)` with global `U = ℝⁿ`** (`thm:c11-defining-function`): every uniformly
convex bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) admits a global `C^{1,1}` uniformly convex
defining function `ρ : ℝⁿ → ℝ` with globally Lipschitz gradient, representing `Ω = {x | ρ x < 0}`
and `frontier Ω = {x | ρ x = 0}`, whose normalized gradient equals `c1OutwardNormal hn Ω` on
`frontier Ω`. -/
theorem exists_global_c11_definingFunction_of_isUniformlyConvexC11Domain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexC11Domain hn Ω) :
    ∃ (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c₀ : ℝ),
      ContDiff ℝ 1 ρ ∧ (∃ K : ℝ≥0, LipschitzWith K (∇ ρ)) ∧
      IsC11UniformlyConvexOn Set.univ ρ c₀ ∧
      Ω = {x | ρ x < 0} ∧ frontier Ω = {x | ρ x = 0} ∧
      ∀ x ∈ frontier Ω, c1OutwardNormal hn Ω x = ‖∇ ρ x‖⁻¹ • ∇ ρ x := by
  have h11 : IsC11Domain hn Ω := ((isUniformlyConvexC11Domain_iff hn Ω).mp hΩ).1
  obtain ⟨x₀, hx₀⟩ := h11.nonempty
  let Ωs : Set (EuclideanSpace ℝ (Fin n)) := {z | z + x₀ ∈ Ω}
  obtain ⟨hΩs, _, hfr_s⟩ := isUniformlyConvexC11Domain_preimage_add hΩ x₀
  have h11s : IsC11Domain hn Ωs := ((isUniformlyConvexC11Domain_iff hn Ωs).mp hΩs).1
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωs := by simpa [Ωs] using hx₀
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ gauge Ωs (x - x₀) ^ 2 - 1
  have hρ_eq : ρ = fun x ↦ 2 * F (x - x₀) - 1 := by ext x; dsimp only [ρ, F]; ring
  have hF_cd : ContDiff ℝ 1 F := contDiff_half_gauge_sq_of_origin_mem hΩs h0
  have hρ_cd : ContDiff ℝ 1 ρ := by
    rw [hρ_eq]
    exact (contDiff_const.mul (hF_cd.comp (contDiff_id.sub contDiff_const))).sub contDiff_const
  have hgrad_ρ : ∀ x, ∇ ρ x = (2 : ℝ) • ∇ F (x - x₀) := fun x ↦ by
    have hFd := (hF_cd.differentiable one_ne_zero (x - x₀)).hasFDerivAt
    have hρd : HasFDerivAt ρ ((2 : ℝ) • fderiv ℝ F (x - x₀)) x := by
      rw [hρ_eq]
      simpa using ((hFd.comp x ((hasFDerivAt_id x).sub_const x₀)).const_mul 2).sub_const 1
    rw [gradient, gradient, hρd.fderiv, map_smul]
  obtain ⟨KF, hKF⟩ := exists_lipschitzWith_gradient_half_gauge_sq_of_origin_mem hΩs h0
  have hKρ : LipschitzWith (2 * KF) (∇ ρ) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [hgrad_ρ a, hgrad_ρ b, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← dist_eq_norm]
      have h1 := hKF.dist_le_mul (a - x₀) (b - x₀)
      rw [dist_sub_right] at h1
      push_cast; linarith
  obtain ⟨c, hc_pos, hhess_F⟩ := ae_hessian_lower_bound_half_gauge_sq_of_origin_mem hΩs h0
  have hae_diff_F : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      DifferentiableAt ℝ (∇ F) z := by
    have hloc : LocallyLipschitzOn Set.univ (∇ F) := hKF.locallyLipschitz.locallyLipschitzOn
    filter_upwards [hloc.ae_differentiableAt_of_mem isOpen_univ] with z hz using hz (mem_univ z)
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ x - x₀) volume volume :=
    measurePreserving_sub_right volume x₀
  have hae_hess_ρ : ∀ᵐ x ∂volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ v : EuclideanSpace ℝ (Fin n), (2 * c) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ := by
    rw [Measure.restrict_univ]
    filter_upwards [hmp.quasiMeasurePreserving.ae (hhess_F.and hae_diff_F)] with
      x ⟨hhess_x, hdiff_x⟩ v
    have hfd_grad : fderiv ℝ (∇ ρ) x = (2 : ℝ) • fderiv ℝ (∇ F) (x - x₀) := by
      have heq : ∇ ρ = (2 : ℝ) • ((∇ F) ∘ fun w ↦ w - x₀) := by
        ext w i; exact congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) (hgrad_ρ w)
      rw [heq]
      simpa using
        ((hdiff_x.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).const_smul (2 : ℝ)).fderiv
    rw [hfd_grad, smul_apply, real_inner_smul_left]
    linarith [hhess_x v]
  have hρ_uc : IsC11UniformlyConvexOn Set.univ ρ (2 * c) :=
    (isC11UniformlyConvexOn_iff _ _ _).mpr
      ⟨by positivity, hρ_cd.contDiffOn, hKρ.locallyLipschitz.locallyLipschitzOn, hae_hess_ρ⟩
  have h0_nhds : Ωs ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := h11s.isOpen.mem_nhds h0
  have hΩ_eq : Ω = {x | ρ x < 0} := by
    ext x
    change x ∈ Ω ↔ gauge Ωs (x - x₀) ^ 2 - 1 < 0
    have hg0 : 0 ≤ gauge Ωs (x - x₀) := gauge_nonneg _
    have hlt_iff : gauge Ωs (x - x₀) ^ 2 - 1 < 0 ↔ gauge Ωs (x - x₀) < 1 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [hlt_iff, gauge_lt_one_iff_mem_interior hΩs.convex h0_nhds, h11s.isOpen.interior_eq]
    change x ∈ Ω ↔ (x - x₀) + x₀ ∈ Ω; rw [sub_add_cancel]
  have hfr_eq : frontier Ω = {x | ρ x = 0} := by
    ext x
    change x ∈ frontier Ω ↔ gauge Ωs (x - x₀) ^ 2 - 1 = 0
    have hg0 : 0 ≤ gauge Ωs (x - x₀) := gauge_nonneg _
    have heq_iff : gauge Ωs (x - x₀) ^ 2 - 1 = 0 ↔ gauge Ωs (x - x₀) = 1 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [heq_iff, gauge_eq_one_iff_mem_frontier hΩs.convex h0_nhds, hfr_s]
    change x ∈ frontier Ω ↔ (x - x₀) + x₀ ∈ frontier Ω; rw [sub_add_cancel]
  have hΩ_eq' : Ω = {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) | ρ x < 0} := by
    simpa using hΩ_eq
  have hfr_eq' : frontier Ω = {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) | ρ x = 0} := by
    simpa using hfr_eq
  exact ⟨ρ, 2 * c, hρ_cd, ⟨2 * KF, hKρ⟩, hρ_uc, hΩ_eq, hfr_eq, fun x hx ↦
    c1OutwardNormal_eq_of_definingFunction h11.isC1Domain isOpen_univ convex_univ
      (subset_univ _) hρ_uc hΩ_eq' hfr_eq' hx⟩

/-- **Defining-function characterization of uniformly convex `C^{1,1}` domains**
(`thm:c11-defining-function`): a bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is geometrically
uniformly convex if and only if there exist an open convex neighborhood `U ⊇ closure Ω`, a
function `ρ : ℝⁿ → ℝ`, and `c₀ > 0` with `IsC11UniformlyConvexOn U ρ c₀`,
`Ω = {x ∈ U | ρ x < 0}`, and `frontier Ω = {x ∈ U | ρ x = 0}`. -/
theorem isUniformlyConvexC11Domain_iff_exists_definingFunction {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC11Domain hn Ω) :
    IsUniformlyConvexC11Domain hn Ω ↔
      ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c₀ : ℝ),
        IsOpen U ∧ Convex ℝ U ∧ closure Ω ⊆ U ∧ IsC11UniformlyConvexOn U ρ c₀ ∧
        Ω = {x ∈ U | ρ x < 0} ∧ frontier Ω = {x ∈ U | ρ x = 0} := by
  constructor
  · intro hunif
    obtain ⟨ρ, c₀, _, _, hρ_uc, hΩ_eq, hfr_eq, _⟩ :=
      exists_global_c11_definingFunction_of_isUniformlyConvexC11Domain hunif
    exact ⟨Set.univ, ρ, c₀, isOpen_univ, convex_univ, subset_univ _, hρ_uc,
      by simpa using hΩ_eq, by simpa using hfr_eq⟩
  · rintro ⟨U, ρ, c₀, hU, hconvU, hclU, hρ, hΩ_eq, hfr_eq⟩
    exact isUniformlyConvexC11Domain_of_definingFunction hΩ hU hconvU hclU hρ hΩ_eq hfr_eq

/-- Positive witness: `x ↦ ‖x‖ ^ 2 - 1` is `C^{1,1}` uniformly convex on `ℝⁿ` with constant `2`. -/
theorem isC11UniformlyConvexOn_norm_sq_sub_one (n : ℕ) :
    IsC11UniformlyConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ ‖x‖ ^ 2 - 1) 2 := by
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
  have hρ_cd : ContDiffOn ℝ 1 ρ Set.univ :=
    ((contDiff_norm_sq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).sub contDiff_const).contDiffOn
  have hgrad : ∇ ρ = fun x : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • x := by
    ext x i
    have hf : HasFDerivAt ρ (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • x)) x := by
      convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 : ℝ)) using 1
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
        innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul, Nat.cast_ofNat]
    rw [(hasGradientAt_iff_hasFDerivAt.mpr hf).gradient]
  refine (isC11UniformlyConvexOn_iff _ _ _).mpr
    ⟨by norm_num, hρ_cd, ?_, Filter.Eventually.of_forall fun x v ↦ ?_⟩
  · rw [hgrad]
    exact (lipschitzWith_smul (2 : ℝ)).locallyLipschitz.locallyLipschitzOn
  · rw [hgrad]
    have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • z) x =
        (2 : ℝ) • ContinuousLinearMap.id ℝ _ :=
      ((ContinuousLinearMap.id ℝ _).hasFDerivAt.const_smul (2 : ℝ)).fderiv
    rw [hfd, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Negative witness: for `n ≥ 1`, `x ↦ ‖x‖ ^ 4 - 1` is not `C^{1,1}` uniformly convex on `ℝⁿ`
for any `c₀ : ℝ` (its Hessian vanishes at the origin). -/
theorem not_isC11UniformlyConvexOn_norm_pow_four_sub_one (hn : 0 < n) (c₀ : ℝ) :
    ¬ IsC11UniformlyConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ ‖x‖ ^ 4 - 1) c₀ := by
  intro hρ
  have hc₀ : 0 < c₀ := hρ.1
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 4 - 1
  have hρ_eq : ρ = fun x ↦ (‖x‖ ^ 2) ^ 2 - 1 := by ext x; dsimp only [ρ]; ring
  have hgrad0 : ∇ ρ 0 = 0 := by
    have hsq0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
      simpa using (hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin n))).hasFDerivAt
    have hρ0 : HasFDerivAt ρ (InnerProductSpace.toDual ℝ _ (0 : EuclideanSpace ℝ (Fin n))) 0 := by
      rw [hρ_eq, map_zero]
      have h1 := (hsq0.pow 2).sub_const (1 : ℝ)
      simpa using h1
    exact (hasGradientAt_iff_hasFDerivAt.mpr hρ0).gradient
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let t : ℝ := min 1 (c₀ / 4)
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_lec : t ≤ c₀ / 4 := min_le_right _ _
  have hsc := strongConvexity_of_isC11UniformlyConvexOn isOpen_univ convex_univ hρ 0 (mem_univ _)
    (t • e₀) (mem_univ _)
  have hnorm_te : ‖t • e₀‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
  simp only [ρ, norm_zero, zero_pow (by norm_num : 4 ≠ 0), zero_sub, sub_zero,
    hgrad0, inner_zero_left, add_zero, hnorm_te] at hsc
  have ht_sq_lt : t ^ 2 < c₀ / 2 := by nlinarith
  nlinarith [sq_pos_of_pos ht_pos]

end GlobalDefiningFunction

end TauCeti.PDE
