/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Singularity

import PaperLib.Analysis.Complex.BoundaryLimits.Lindelof
import PaperLib.Analysis.Complex.InnerFunction.SchwarzReflection
import PaperLib.Dynamics.Complex.BlaschkeProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Garnett's Singularity Characterization for Inner Functions (Garnett II.6.6)

Pure-proof under standard Lean axioms of Garnett's neighborhood-closure characterization of
boundary singularities of an
inner function `g` on `Metric.ball (0 : ℂ) 1`:

- `Complex.IsInnerFunction.mem_innerSingularitySet_iff_forall_closure_image_eq`:
  for `ξ ∈ sphere 0 1`, `(ξ : OnePoint ℂ) ∈ innerSingularitySet g` if and only if for every
  `δ > 0`, `closure (g '' (ball 0 1 ∩ ball ξ δ)) = closedBall 0 1`.
- `Complex.IsInnerFunction.mem_innerSingularitySet_iff_forall_nhds_closure_image_eq`:
  neighborhood-filter form `∀ N ∈ 𝓝 ξ, closure (g '' (ball 0 1 ∩ N)) = closedBall 0 1`.

## Proof strategy

The forward direction is contrapositive: if `closure (g '' (ball 0 1 ∩ ball ξ δ)) ≠ closedBall 0 1`,
pick `w ∈ ball 0 1` at positive distance `ε` from `g '' (ball 0 1 ∩ ball ξ δ)`. Replacing `g` by
its postcomposition with the disk automorphism `diskInvolMobius w` yields an inner function `h`
with `‖h z‖ ≥ c > 0` on `ball 0 1 ∩ ball ξ δ` (and `g = diskInvolMobius w ∘ h`). Mapping the unit
disk conformally onto a circular sub-disk `ball ((1 - t) • ξ) t` tangent to `sphere 0 1` at `ξ`
cannot see an arc; instead we map `ball 0 1` conformally onto an explicit disk-lens inside
`ball 0 1 ∩ ball ξ δ` bounded by an arc of `sphere 0 1` containing `ξ` and an orthogonal circle
arc through two boundary points `ζ±`, via the Cayley map `cayleyAt (-ξ)` to the upper half-plane,
the conformal square-root map onto the open half-disk `ball 0 R ∩ {Im > 0}`, and `cayleyAtInv`.
This yields a biholomorphism `Φ` of `ball 0 1` onto a subdomain `U ⊆ ball 0 1 ∩ ball ξ δ` that
extends conformally across an open arc of `sphere 0 1` around `1` onto an open arc of `sphere 0 1`
around `ξ`.

Pulling back `h` gives a bounded harmonic function `u(z) = -log ‖h (Φ z)‖` on `ball 0 1`. Using
`Complex.tendsto_stolz_of_bounded_of_tendsto_curve` from `BoundaryLimits.Lindelof` together with
Lebesgue null-set preservation under real-differentiable circle-angle lifts
(`MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`), `u` has radial
limit `0` almost everywhere on an open arc around `1`. Bounded harmonic arc-vanishing
(`Complex.tendsto_ball_zero_of_ae_radial_zero`) forces `‖h z‖ → 1` at every point of an open arc
of `sphere 0 1` around `ξ`, so circle-to-circle Schwarz reflection
(`Complex.exists_holomorphic_extension_of_tendsto_norm_eq_one`) analytically continues `h`—and
hence `g = diskInvolMobius w ∘ h`—to a neighborhood of `ξ`.
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric OnePoint Set Topology
open scoped ComplexConjugate Real

namespace Complex

section GarnettCharacterization

/-! #### Circle measure null-set preservation under smooth local diffeomorphisms -/

private lemma unitCircleParam_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    unitCircleParam (θ + (k : ℝ) * (2 * π)) = unitCircleParam θ := by
  rw [unitCircleParam_def, unitCircleParam_def]
  push_cast
  rw [mul_add, Complex.exp_add]
  have h1 : Complex.exp (I * ((k : ℂ) * (2 * ↑π))) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨k, by ring⟩
  rw [h1, mul_one]

private lemma volume_preimage_unitCircleParam_eq_zero {s : Set ℂ} (hs : unitCircleMeasure s = 0) :
    volume (unitCircleParam ⁻¹' s) = 0 := by
  obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null (preimage_mono hst) ?_
  have ht_vol0 : volume (unitCircleParam ⁻¹' t ∩ Ioc (0 : ℝ) (2 * π)) = 0 := by
    have h1 : ENNReal.ofReal (2 * π)⁻¹ *
        volume (unitCircleParam ⁻¹' t ∩ Ioc (0 : ℝ) (2 * π)) = 0 := by
      simpa [unitCircleMeasure_def, smul_apply, smul_eq_mul,
        Measure.map_apply measurable_unitCircleParam ht_meas,
        Measure.restrict_apply (measurable_unitCircleParam ht_meas)] using ht0
    have hne : ENNReal.ofReal (2 * π)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
    exact (mul_eq_zero.mp h1).resolve_left hne
  have hcov : unitCircleParam ⁻¹' t ⊆
      ⋃ k : ℤ, (fun θ : ℝ ↦ θ + -((k : ℝ) * (2 * π))) ⁻¹'
        (unitCircleParam ⁻¹' t ∩ Ioc (0 : ℝ) (2 * π)) := by
    intro θ hθ
    let k : ℤ := ⌈θ / (2 * π)⌉ - 1
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · change unitCircleParam (θ + -((k : ℝ) * (2 * π))) ∈ t
      have heq : θ + -((k : ℝ) * (2 * π)) = θ + ((-k : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [heq, unitCircleParam_add_int_mul_two_pi]; exact hθ
    · have hpos : (0 : ℝ) < 2 * π := Real.two_pi_pos
      have h1 : θ / (2 * π) ≤ (⌈θ / (2 * π)⌉ : ℝ) := Int.le_ceil _
      have h2 : ((⌈θ / (2 * π)⌉ : ℝ) - 1) < θ / (2 * π) := by
        have := Int.ceil_lt_add_one (θ / (2 * π)); linarith
      have hk : (k : ℝ) = (⌈θ / (2 * π)⌉ : ℝ) - 1 := by dsimp [k]; push_cast; rfl
      rw [mem_Ioc]
      constructor
      · have : ((⌈θ / (2 * π)⌉ : ℝ) - 1) * (2 * π) < θ := (lt_div_iff₀ hpos).mp h2
        dsimp only; rw [← sub_eq_add_neg, hk]; linarith
      · have : θ ≤ (⌈θ / (2 * π)⌉ : ℝ) * (2 * π) := (div_le_iff₀ hpos).mp h1
        dsimp only; rw [← sub_eq_add_neg, hk]; linarith
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
  rw [measure_preimage_add_right]
  exact ht_vol0

private lemma unitCircleMeasure_preimage_mul_eq_zero {u : ℂ} (hu : ‖u‖ = 1) {s : Set ℂ}
    (hs : unitCircleMeasure s = 0) :
    unitCircleMeasure ((fun z : ℂ ↦ u * z) ⁻¹' s) = 0 := by
  obtain ⟨α, hα⟩ := Complex.norm_eq_one_iff u |>.mp hu
  have hu_eq : u = unitCircleParam α := by
    rw [unitCircleParam_def, mul_comm]; exact hα.symm
  obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null (preimage_mono hst) ?_
  have hfull_vol0 : volume (unitCircleParam ⁻¹' t) = 0 :=
    volume_preimage_unitCircleParam_eq_zero ht0
  have hmeas_pre : MeasurableSet ((fun z : ℂ ↦ u * z) ⁻¹' t) :=
    (measurable_const.mul measurable_id) ht_meas
  rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_unitCircleParam hmeas_pre,
    Measure.restrict_apply (measurable_unitCircleParam hmeas_pre)]
  have hsub_shift : unitCircleParam ⁻¹' ((fun z : ℂ ↦ u * z) ⁻¹' t) ∩ Ioc (0 : ℝ) (2 * π) ⊆
      (fun θ : ℝ ↦ θ + α) ⁻¹' (unitCircleParam ⁻¹' t) := by
    intro θ ⟨hθ, _⟩
    change unitCircleParam (θ + α) ∈ t
    have hmul : unitCircleParam (θ + α) = u * unitCircleParam θ := by
      rw [hu_eq, unitCircleParam_def, unitCircleParam_def, unitCircleParam_def]
      push_cast; rw [mul_add, Complex.exp_add, mul_comm]
    rw [hmul]; exact hθ
  have hvol_zero : volume (unitCircleParam ⁻¹' ((fun z : ℂ ↦ u * z) ⁻¹' t) ∩
      Ioc (0 : ℝ) (2 * π)) = 0 := by
    refine measure_mono_null hsub_shift ?_
    rw [measure_preimage_add_right]
    exact hfull_vol0
  rw [hvol_zero, mul_zero]

private lemma unitCircleMeasure_eq_zero_of_volume_preimage_eq_zero {s : Set ℂ}
    (hs : volume (unitCircleParam ⁻¹' s ∩ Ioc (0 : ℝ) (2 * π)) = 0) :
    unitCircleMeasure s = 0 := by
  classical
  obtain ⟨E, hE_sub, hE_meas, hE0⟩ := exists_measurable_superset_of_null hs
  let S₀ : Set ℂ := unitCircleParam '' (E ∩ Ioc (0 : ℝ) (2 * π))
  have hS_sub : s ∩ unitCircleSet ⊆ S₀ := by
    intro ζ ⟨hζs, hζc⟩
    have hnorm : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζc
    obtain ⟨θ, hθ⟩ := Complex.norm_eq_one_iff ζ |>.mp hnorm
    let k : ℤ := ⌈θ / (2 * π)⌉ - 1
    let θ' : ℝ := θ - (k : ℝ) * (2 * π)
    have hθ'_ioc : θ' ∈ Ioc (0 : ℝ) (2 * π) := by
      have hpos : (0 : ℝ) < 2 * π := Real.two_pi_pos
      have h1 : θ / (2 * π) ≤ (⌈θ / (2 * π)⌉ : ℝ) := Int.le_ceil _
      have h2 : ((⌈θ / (2 * π)⌉ : ℝ) - 1) < θ / (2 * π) := by
        have := Int.ceil_lt_add_one (θ / (2 * π)); linarith
      have hk : (k : ℝ) = (⌈θ / (2 * π)⌉ : ℝ) - 1 := by dsimp [k]; push_cast; rfl
      rw [mem_Ioc]; dsimp [θ']; rw [hk]
      constructor
      · have : ((⌈θ / (2 * π)⌉ : ℝ) - 1) * (2 * π) < θ := (lt_div_iff₀ hpos).mp h2
        linarith
      · have : θ ≤ (⌈θ / (2 * π)⌉ : ℝ) * (2 * π) := (div_le_iff₀ hpos).mp h1
        linarith
    have hparam : unitCircleParam θ' = ζ := by
      rw [unitCircleParam_def]
      have h1 : I * (θ' : ℂ) = (θ : ℂ) * I + ((-k : ℤ) : ℂ) * (2 * ↑π * I) := by
        dsimp [θ']; push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨-k, rfl⟩, mul_one, hθ]
    exact ⟨θ', ⟨hE_sub ⟨by rwa [mem_preimage, hparam], hθ'_ioc⟩, hθ'_ioc⟩, hparam⟩
  have harg_inv : ∀ θ ∈ Ioc (0 : ℝ) (2 * π),
      (if arg (unitCircleParam θ) ≤ 0 then arg (unitCircleParam θ) + 2 * π
        else arg (unitCircleParam θ)) = θ := by
    intro θ hθ_ioc
    rcases le_or_gt θ π with hle | hgt
    · have harg : arg (unitCircleParam θ) = θ := by
        rw [unitCircleParam_def, mul_comm, Complex.arg_exp_mul_I,
          (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hθ_ioc.1, Real.pi_pos], by linarith⟩]
      simp [harg, not_le.mpr hθ_ioc.1]
    · have harg : arg (unitCircleParam θ) = θ - 2 * π := by
        rw [unitCircleParam_def, mul_comm,
          show (θ : ℂ) * I = ((θ - 2 * π : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.arg_exp_mul_I,
          (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith [hθ_ioc.2]⟩]
      simp [harg, show θ - 2 * π ≤ 0 by linarith [hθ_ioc.2]]
  have hzero_inter : unitCircleMeasure (s ∩ unitCircleSet) = 0 := by
    let T : Set ℂ := {z : ℂ | z ∈ unitCircleSet ∧
      (if arg z ≤ 0 then arg z + 2 * π else arg z) ∈ E ∩ Ioc (0 : ℝ) (2 * π)}
    have hT_meas : MeasurableSet T := by
      have harg : Measurable (fun z : ℂ ↦ if arg z ≤ 0 then arg z + 2 * π else arg z) :=
        Measurable.ite (measurableSet_le Complex.measurable_arg measurable_const)
          (Complex.measurable_arg.add measurable_const) Complex.measurable_arg
      exact measurableSet_unitCircleSet.inter (harg (hE_meas.inter measurableSet_Ioc))
    have hS₀_sub : S₀ ⊆ T := by
      rintro _ ⟨θ, ⟨hθE, hθ_ioc⟩, rfl⟩
      refine ⟨unitCircleParam_mem_unitCircleSet θ, ?_⟩
      rw [harg_inv θ hθ_ioc]; exact ⟨hθE, hθ_ioc⟩
    refine measure_mono_null (hS_sub.trans hS₀_sub) ?_
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam hT_meas,
      Measure.restrict_apply (measurable_unitCircleParam hT_meas)]
    have hpre_sub : unitCircleParam ⁻¹' T ∩ Ioc (0 : ℝ) (2 * π) ⊆ E := by
      intro θ ⟨hθT, hθ_ioc⟩
      exact (harg_inv θ hθ_ioc ▸ hθT.2).1
    rw [measure_mono_null hpre_sub hE0, mul_zero]
  have hsub : s ⊆ (s ∩ unitCircleSet) ∪ unitCircleSetᶜ := fun z hz ↦
    if h : z ∈ unitCircleSet then Or.inl ⟨hz, h⟩ else Or.inr h
  have hnull_compl : unitCircleMeasure unitCircleSetᶜ = 0 := ae_iff.mp ae_mem_unitCircleSet
  exact measure_mono_null hsub (measure_union_null hzero_inter hnull_compl)

private lemma ae_pullback_of_local_biholo_circle {F₀ G₀ : ℂ → ℂ} {ζ₀ ξ : ℂ} {r₀ ρ₀ : ℝ}
    (hζ₀ : ζ₀ ∈ sphere (0 : ℂ) 1) (hr₀ : 0 < r₀) (hρ₀ : 0 < ρ₀)
    (hF₀_cont : ContinuousAt F₀ ζ₀) (hF₀_ζ₀ : F₀ ζ₀ = ξ)
    (hG₀_diff : DifferentiableOn ℂ G₀ (ball ξ ρ₀))
    (hF₀_maps : MapsTo F₀ (ball ζ₀ r₀ ∩ sphere (0 : ℂ) 1) (ball ξ ρ₀ ∩ sphere (0 : ℂ) 1))
    (hGF : ∀ z ∈ ball ζ₀ r₀ ∩ sphere (0 : ℂ) 1, G₀ (F₀ z) = z)
    (hG₀_ξ : G₀ ξ = ζ₀)
    {P : ℂ → Prop} (hP : ∀ᵐ η ∂unitCircleMeasure, P η) :
    ∃ r₁ ∈ Ioo (0 : ℝ) r₀,
      ∀ᵐ ζ ∂unitCircleMeasure, ζ ∈ ball ζ₀ r₁ ∩ unitCircleSet → P (F₀ ζ) := by
  have hζ₀_norm : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (hζ₀_norm ▸ one_ne_zero)
  have hG₀_cont : ContinuousAt G₀ ξ :=
    hG₀_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ₀))
  have hre_cont : ContinuousAt (fun z : ℂ ↦ (ζ₀⁻¹ * G₀ z).re) ξ :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hG₀_cont)
  have hre_at : (ζ₀⁻¹ * G₀ ξ).re = 1 := by rw [hG₀_ξ, inv_mul_cancel₀ hζ₀_ne]; simp
  have hev_re : ∀ᶠ z in 𝓝 ξ, 0 < (ζ₀⁻¹ * G₀ z).re ∧ z ∈ ball ξ ρ₀ :=
    (hre_cont.eventually (Ioi_mem_nhds (by linarith [hre_at] : (0 : ℝ) < (ζ₀⁻¹ * G₀ ξ).re))).and
      (isOpen_ball.mem_nhds (mem_ball_self hρ₀))
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.eventually_nhds_iff.mp hev_re
  have hev_F : ∀ᶠ ζ in 𝓝 ζ₀, F₀ ζ ∈ ball ξ ρ₁ :=
    hF₀_cont.tendsto.eventually (by rw [hF₀_ζ₀]; exact isOpen_ball.mem_nhds (mem_ball_self hρ₁_pos))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp hev_F
  let r₁ : ℝ := min (r₀ / 2) (min r₂ (1 / 2))
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀) (lt_min hr₂_pos (by norm_num))
  have hr₁_lt_r₀ : r₁ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr₁_le_r₂ : r₁ ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁_le_half : r₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r₁, ⟨hr₁_pos, hr₁_lt_r₀⟩, ?_⟩
  let S : Set ℂ := {ζ : ℂ | ζ ∈ ball ζ₀ r₁ ∩ unitCircleSet ∧ ¬ P (F₀ ζ)}
  have hS_null : unitCircleMeasure S = 0 := by
    let N : Set ℂ := {η : ℂ | ¬ P η} ∩ (ball ξ ρ₁ ∩ sphere (0 : ℂ) 1)
    have hN_null : unitCircleMeasure N = 0 := measure_mono_null inter_subset_left (ae_iff.mp hP)
    let A : Set ℝ := unitCircleParam ⁻¹' N
    have hA_vol0 : volume A = 0 := volume_preimage_unitCircleParam_eq_zero hN_null
    let ψ : ℝ → ℝ := fun θ ↦ (Complex.log (ζ₀⁻¹ * G₀ (unitCircleParam θ))).im
    have hψ_diff : DifferentiableOn ℝ ψ A := by
      intro θ hθ
      have hη_ball : unitCircleParam θ ∈ ball ξ ρ₁ := hθ.2.1
      obtain ⟨hre_pos, hη_ρ₀⟩ := hρ₁_sub (mem_ball.mp hη_ball)
      have hparam_diff : DifferentiableAt ℝ unitCircleParam θ := by
        change DifferentiableAt ℝ (fun t : ℝ ↦ Complex.exp (I * (t : ℂ))) θ
        fun_prop
      have hG_diff_at : DifferentiableAt ℝ G₀ (unitCircleParam θ) :=
        (hG₀_diff.differentiableAt (isOpen_ball.mem_nhds hη_ρ₀)).restrictScalars ℝ
      have hmul_diff : DifferentiableAt ℝ (fun t : ℝ ↦ ζ₀⁻¹ * G₀ (unitCircleParam t)) θ :=
        (differentiableAt_const _).mul (hG_diff_at.comp θ hparam_diff)
      have hslit : ζ₀⁻¹ * G₀ (unitCircleParam θ) ∈ slitPlane := Or.inl hre_pos
      have hlog_diff : DifferentiableAt ℝ Complex.log (ζ₀⁻¹ * G₀ (unitCircleParam θ)) :=
        (Complex.differentiableAt_log hslit).restrictScalars ℝ
      exact (Complex.imCLM.differentiableAt.comp θ
        (hlog_diff.comp θ hmul_diff)).differentiableWithinAt
    have hψA_vol0 : volume (ψ '' A) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        (μ := (volume : Measure ℝ)) hψ_diff hA_vol0
    let S_rot : Set ℂ := (fun z : ℂ ↦ ζ₀ * z) ⁻¹' S
    have hS_rot_sub : unitCircleParam ⁻¹' S_rot ∩ Ioc (0 : ℝ) (2 * π) ⊆
        (ψ '' A) ∪ ((fun t : ℝ ↦ t - 2 * π) ⁻¹' (ψ '' A)) := by
      intro t ⟨ht_pre, ht_ioc⟩
      change ζ₀ * unitCircleParam t ∈ S at ht_pre
      obtain ⟨⟨hζ_r₁, hζ_uc⟩, hnotP⟩ := ht_pre
      have hζ_r₀ : ζ₀ * unitCircleParam t ∈ ball ζ₀ r₀ :=
        ball_subset_ball hr₁_lt_r₀.le hζ_r₁
      have hζ_sph : ζ₀ * unitCircleParam t ∈ sphere (0 : ℂ) 1 := by
        simpa [unitCircleSet_def] using hζ_uc
      have hF_ρ₁ : F₀ (ζ₀ * unitCircleParam t) ∈ ball ξ ρ₁ :=
        hr₂_sub ((mem_ball.mp hζ_r₁).trans_le hr₁_le_r₂)
      have hF_sph : F₀ (ζ₀ * unitCircleParam t) ∈ sphere (0 : ℂ) 1 :=
        (hF₀_maps ⟨hζ_r₀, hζ_sph⟩).2
      have hF_mem_N : F₀ (ζ₀ * unitCircleParam t) ∈ N := ⟨hnotP, hF_ρ₁, hF_sph⟩
      obtain ⟨θ, hθ_eq⟩ := Complex.norm_eq_one_iff (F₀ (ζ₀ * unitCircleParam t)) |>.mp
        (mem_sphere_zero_iff_norm.mp hF_sph)
      have hparam_θ : unitCircleParam θ = F₀ (ζ₀ * unitCircleParam t) := by
        rw [unitCircleParam_def, mul_comm]; exact hθ_eq
      have hθ_A : θ ∈ A := by rwa [mem_preimage, hparam_θ]
      have hG_eq : G₀ (unitCircleParam θ) = ζ₀ * unitCircleParam t := by
        rw [hparam_θ]; exact hGF _ ⟨hζ_r₀, hζ_sph⟩
      have hψ_val : ψ θ = arg (unitCircleParam t) := by
        dsimp only [ψ]
        rw [hG_eq, ← mul_assoc, inv_mul_cancel₀ hζ₀_ne, one_mul, Complex.log_im]
      rcases le_or_gt t π with hle | hgt
      · left
        have harg : arg (unitCircleParam t) = t := by
          rw [unitCircleParam_def, mul_comm, Complex.arg_exp_mul_I,
            (toIocMod_eq_self Real.two_pi_pos).mpr
              ⟨by linarith [ht_ioc.1, Real.pi_pos], by linarith⟩]
        exact ⟨θ, hθ_A, by rw [hψ_val, harg]⟩
      · right
        have harg : arg (unitCircleParam t) = t - 2 * π := by
          rw [unitCircleParam_def, mul_comm,
            show (t : ℂ) * I = ((t - 2 * π : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.arg_exp_mul_I,
            (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith [ht_ioc.2]⟩]
        exact ⟨θ, hθ_A, by rw [hψ_val, harg]⟩
    have hshift_vol0 : volume ((fun t : ℝ ↦ t - 2 * π) ⁻¹' (ψ '' A)) = 0 := by
      have heq : (fun t : ℝ ↦ t - 2 * π) ⁻¹' (ψ '' A) =
          (fun t : ℝ ↦ t + -(2 * π)) ⁻¹' (ψ '' A) := by ext t; simp [sub_eq_add_neg]
      rw [heq, measure_preimage_add_right]
      exact hψA_vol0
    have hS_rot_vol0 : volume (unitCircleParam ⁻¹' S_rot ∩ Ioc (0 : ℝ) (2 * π)) = 0 :=
      measure_mono_null hS_rot_sub (measure_union_null hψA_vol0 hshift_vol0)
    have hS_rot_null : unitCircleMeasure S_rot = 0 :=
      unitCircleMeasure_eq_zero_of_volume_preimage_eq_zero hS_rot_vol0
    have hS_eq : S = (fun z : ℂ ↦ ζ₀⁻¹ * z) ⁻¹' S_rot := by
      ext z; simp [S_rot, ← mul_assoc, mul_inv_cancel₀ hζ₀_ne]
    rw [hS_eq]
    exact unitCircleMeasure_preimage_mul_eq_zero (by rw [norm_inv, hζ₀_norm, inv_one]) hS_rot_null
  have hS_meas_zero :
      unitCircleMeasure {ζ : ℂ | ¬ (ζ ∈ ball ζ₀ r₁ ∩ unitCircleSet → P (F₀ ζ))} = 0 := by
    convert hS_null using 2; ext ζ; simp [S, not_imp, and_assoc]
  exact ae_iff.mpr hS_meas_zero

/-! #### Explicit conformal lens map from `ball 0 1` into `ball 0 1 ∩ ball ξ δ` -/

private lemma exists_conformal_lens_map {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Φ Ψ : ℂ → ℂ) (r₀ ρ₀ : ℝ),
      0 < r₀ ∧ 0 < ρ₀ ∧
      DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) ∧
      MapsTo Φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1 ∩ ball ξ δ) ∧
      DifferentiableOn ℂ Φ (ball (1 : ℂ) r₀) ∧
      DifferentiableOn ℂ Ψ (ball ξ ρ₀) ∧
      Φ 1 = ξ ∧ Ψ ξ = 1 ∧
      MapsTo Φ (ball (1 : ℂ) r₀ ∩ sphere (0 : ℂ) 1) (ball ξ ρ₀ ∩ sphere (0 : ℂ) 1) ∧
      (∀ z ∈ ball (1 : ℂ) r₀ ∩ sphere (0 : ℂ) 1, Ψ (Φ z) = z) ∧
      MapsTo Ψ (ball ξ ρ₀ ∩ ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball ξ ρ₀ ∩ ball (0 : ℂ) 1, Φ (Ψ w) = w) ∧
      ∀ ζ ∈ ball (1 : ℂ) r₀ ∩ sphere (0 : ℂ) 1,
        ∃ M > 0, ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
          ‖Φ ζ - Φ ((r : ℂ) * ζ)‖ ≤ M * (1 - ‖Φ ((r : ℂ) * ζ)‖) := by
  have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ_norm ▸ one_ne_zero)
  -- Work via the Cayley chart `C(w) = ξ * (I - w) / (I + w)` (which maps `0 ↦ ξ`, `ℝ ↦ S¹ \ {-ξ}`,
  -- `{Im > 0} ↦ D`) and its inverse `C⁻¹(z) = I * (ξ - z) / (ξ + z)`.
  let C : ℂ → ℂ := fun w ↦ ξ * ((I - w) / (I + w))
  let Cinv : ℂ → ℂ := fun z ↦ I * (ξ - z) / (ξ + z)
  have hC_zero : C 0 = ξ := by simp [C]
  have hC_cont : ContinuousAt C 0 := by
    have h1 : ContinuousAt (fun w : ℂ ↦ (I - w) / (I + w)) 0 :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
        (by simp [I_ne_zero])
    exact continuousAt_const.mul h1
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.eventually_nhds_iff.mp
    (hC_cont.tendsto.eventually (by rw [hC_zero]; exact isOpen_ball.mem_nhds (mem_ball_self hδ)))
  let R : ℝ := min (R₀ / 2) (1 / 2)
  have hR_pos : 0 < R := lt_min (half_pos hR₀_pos) (by norm_num)
  have hR_lt_R₀ : R < R₀ := (min_le_left _ _).trans_lt (half_lt_self hR₀_pos)
  let s : ℂ → ℂ := fun z ↦ I * (1 - z) / (1 + z)
  let u : ℂ → ℂ := fun z ↦ 1 + s z
  let q : ℂ → ℂ := fun z ↦ Complex.exp (Complex.log (u z) / 2)
  let w : ℂ → ℂ := fun z ↦ (R : ℂ) * ((q z - 1) / (q z + 1))
  let Φ : ℂ → ℂ := fun z ↦ C (w z)
  let qinv : ℂ → ℂ := fun y ↦ ((R : ℂ) + Cinv y) / ((R : ℂ) - Cinv y)
  let sinv : ℂ → ℂ := fun y ↦ qinv y ^ 2 - 1
  let Ψ : ℂ → ℂ := fun y ↦ (I - sinv y) / (I + sinv y)
  have hC_norm_sq : ∀ x : ℂ, ‖I + x‖ ^ 2 - ‖I - x‖ ^ 2 = 4 * x.im := fun x ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [add_re, sub_re, I_re, zero_add, zero_sub, add_im, sub_im, I_im]; ring
  have hC_den_ne : ∀ x : ℂ, 0 ≤ x.im → I + x ≠ 0 := fun x hx h ↦ by
    have : x = -I := eq_neg_of_add_eq_zero_right h
    have him : x.im = -1 := by simp [this]
    linarith
  have hC_maps_disk : ∀ x : ℂ, 0 < x.im → C x ∈ ball (0 : ℂ) 1 := fun x hx ↦ by
    have hpos : 0 < ‖I + x‖ := norm_pos_iff.mpr (hC_den_ne x hx.le)
    rw [mem_ball_zero_iff]; dsimp only [C]
    rw [norm_mul, hξ_norm, one_mul, norm_div, div_lt_one hpos, ← sq_lt_sq₀ (norm_nonneg _) hpos.le]
    linarith [hC_norm_sq x]
  have hC_maps_sphere : ∀ x : ℂ, x.im = 0 → C x ∈ sphere (0 : ℂ) 1 := fun x hx ↦ by
    have hpos : 0 < ‖I + x‖ := norm_pos_iff.mpr (hC_den_ne x hx.ge)
    rw [mem_sphere_zero_iff_norm]; dsimp only [C]
    rw [norm_mul, hξ_norm, one_mul, norm_div, div_eq_one_iff_eq hpos.ne',
      ← sq_eq_sq₀ (norm_nonneg _) hpos.le]
    linarith [hC_norm_sq x]
  have hC_diff : DifferentiableOn ℂ C {x : ℂ | I + x ≠ 0} := fun x hx ↦
    (((differentiableAt_const I).sub differentiableAt_id).div
      ((differentiableAt_const I).add differentiableAt_id) hx |>.const_mul ξ).differentiableWithinAt
  have hCinv_C : ∀ x : ℂ, I + x ≠ 0 → Cinv (C x) = x := fun x hx ↦ by
    have hξC : ξ + C x ≠ 0 := by
      dsimp only [C]
      rw [show ξ + ξ * ((I - x) / (I + x)) = 2 * ξ * I / (I + x) by field_simp [hx]; ring]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hξ_ne) I_ne_zero) hx
    dsimp only [Cinv, C]
    field_simp [hx, hξC, hξ_ne]; ring
  have hC_Cinv : ∀ y : ℂ, ξ + y ≠ 0 → C (Cinv y) = y := fun y hy ↦ by
    have hI : I + Cinv y ≠ 0 := by
      dsimp only [Cinv]
      rw [show I + I * (ξ - y) / (ξ + y) = 2 * ξ * I / (ξ + y) by field_simp [hy]; ring]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hξ_ne) I_ne_zero) hy
    dsimp only [C, Cinv]
    field_simp [hy, hI, hξ_ne]; ring
  have hCinv_im_pos : ∀ y ∈ ball (0 : ℂ) 1, 0 < (Cinv y).im := fun y hy ↦ by
    have hξy : ξ + y ≠ 0 := fun h ↦ by
      have : y = -ξ := eq_neg_of_add_eq_zero_right h
      have : ‖y‖ = 1 := by rw [this, norm_neg, hξ_norm]
      linarith [mem_ball_zero_iff.mp hy]
    have hre : 0 < ((ξ - y) * starRingEnd ℂ (ξ + y)).re := by
      have h1 : (ξ - y) * starRingEnd ℂ (ξ + y) =
          (‖ξ‖ ^ 2 - ‖y‖ ^ 2 : ℂ) + (ξ * starRingEnd ℂ y - y * starRingEnd ℂ ξ) := by
        rw [map_add]
        have h1' : ξ * starRingEnd ℂ ξ = (‖ξ‖ ^ 2 : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have h2' : y * starRingEnd ℂ y = (‖y‖ ^ 2 : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        linear_combination h1' - h2'
      have him : (ξ * starRingEnd ℂ y - y * starRingEnd ℂ ξ).re = 0 := by
        have hcr : (starRingEnd ℂ (y * starRingEnd ℂ ξ)).re = (y * starRingEnd ℂ ξ).re := by simp
        rw [map_mul, Complex.conj_conj, mul_comm] at hcr
        simp only [sub_re]; linarith
      rw [h1, add_re, him, add_zero]
      simp only [sub_re, ← Complex.ofReal_pow, Complex.ofReal_re, hξ_norm, one_pow]
      nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]
    have hdiv : Cinv y = (I * ((ξ - y) * starRingEnd ℂ (ξ + y))) / (‖ξ + y‖ ^ 2 : ℝ) := by
      dsimp only [Cinv]
      rw [div_eq_div_iff hξy (by simp [norm_ne_zero_iff.mpr hξy])]
      simp only [mul_assoc, Complex.conj_mul']
      push_cast; ring
    rw [hdiv, div_ofReal_im, I_mul_im]
    exact div_pos hre (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξy))
  have hs_im_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (s z).im := fun z hz ↦ by
    have h1z : 1 + z ≠ 0 := fun h ↦ by
      have : z = -1 := eq_neg_of_add_eq_zero_right h
      have : ‖z‖ = 1 := by rw [this, norm_neg, norm_one]
      linarith [mem_ball_zero_iff.mp hz]
    have hre : 0 < ((1 - z) * starRingEnd ℂ (1 + z)).re := by
      have h1 : (1 - z) * starRingEnd ℂ (1 + z) =
          (1 - ‖z‖ ^ 2 : ℂ) + (starRingEnd ℂ z - z) := by
        rw [map_add, map_one]
        have hzc : z * starRingEnd ℂ z = (‖z‖ ^ 2 : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        linear_combination -hzc
      have him : (starRingEnd ℂ z - z).re = 0 := by simp
      rw [h1, add_re, him, add_zero]
      simp only [sub_re, one_re, ← Complex.ofReal_pow, Complex.ofReal_re]
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hdiv : s z = (I * ((1 - z) * starRingEnd ℂ (1 + z))) / (‖1 + z‖ ^ 2 : ℝ) := by
      dsimp only [s]
      rw [div_eq_div_iff h1z (by simp [norm_ne_zero_iff.mpr h1z])]
      simp only [mul_assoc, Complex.conj_mul']
      push_cast; ring
    rw [hdiv, div_ofReal_im, I_mul_im]
    exact div_pos hre (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1z))
  have hs_im_zero_of_sphere : ∀ z ∈ sphere (0 : ℂ) 1, 1 + z ≠ 0 → (s z).im = 0 := fun z hz h1z ↦ by
    have hdiv : s z = (I * ((1 - z) * starRingEnd ℂ (1 + z))) / (‖1 + z‖ ^ 2 : ℝ) := by
      dsimp only [s]
      rw [div_eq_div_iff h1z (by simp [norm_ne_zero_iff.mpr h1z])]
      simp only [mul_assoc, Complex.conj_mul']
      push_cast; ring
    rw [hdiv, div_ofReal_im, I_mul_im]
    have hre : ((1 - z) * starRingEnd ℂ (1 + z)).re = 0 := by
      have h1 : (1 - z) * starRingEnd ℂ (1 + z) =
          (1 - ‖z‖ ^ 2 : ℂ) + (starRingEnd ℂ z - z) := by
        rw [map_add, map_one]
        have hzc : z * starRingEnd ℂ z = (‖z‖ ^ 2 : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        linear_combination -hzc
      rw [h1, add_re]
      simp [mem_sphere_zero_iff_norm.mp hz]
    rw [hre, zero_div]
  have hu_im_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (u z).im := fun z hz ↦ by
    simp [u, hs_im_pos z hz]
  have hq_quad : ∀ z ∈ ball (0 : ℂ) 1, 0 < (q z).re ∧ 0 < (q z).im := fun z hz ↦ by
    have him : 0 < (u z).im := hu_im_pos z hz
    have harg_pos : 0 < (u z).arg := by
      have hle : 0 ≤ (u z).arg := Complex.arg_nonneg_iff.mpr him.le
      refine lt_of_le_of_ne hle fun h0 ↦ ?_
      have := (Complex.arg_eq_zero_iff.mp h0.symm).2
      linarith
    have harg_lt : (u z).arg < π := by
      rcases lt_or_eq_of_le (Complex.arg_le_pi (u z)) with h | h
      · exact h
      · exfalso; linarith [(Complex.arg_eq_pi_iff.mp h).2]
    have him_div : (Complex.log (u z) / 2).im = (u z).arg / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
    dsimp only [q]
    rw [Complex.exp_re, Complex.exp_im, him_div]
    exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),
      mul_pos (Real.exp_pos _)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))⟩
  have hw_ball : ∀ z ∈ ball (0 : ℂ) 1, w z ∈ ball (0 : ℂ) R ∧ 0 < (w z).im := fun z hz ↦ by
    obtain ⟨hq_re, hq_im⟩ := hq_quad z hz
    have hden : q z + 1 ≠ 0 := fun h ↦ by
      have : (q z + 1).re = 0 := by rw [h]; simp
      simp only [add_re, one_re] at this; linarith
    have hden_pos : 0 < ‖q z + 1‖ := norm_pos_iff.mpr hden
    have hnorm_lt : ‖(q z - 1) / (q z + 1)‖ < 1 := by
      rw [norm_div, div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [sub_re, add_re, one_re, sub_im, add_im, one_im]; nlinarith
    have him_q : 0 < ((q z - 1) / (q z + 1)).im := by
      have hdiv : (q z - 1) / (q z + 1) =
          ((q z - 1) * starRingEnd ℂ (q z + 1)) / (‖q z + 1‖ ^ 2 : ℝ) := by
        rw [div_eq_div_iff hden (by simp [norm_ne_zero_iff.mpr hden])]
        simp only [mul_assoc, Complex.conj_mul']
        push_cast; ring
      rw [hdiv, div_ofReal_im]
      have him_num : ((q z - 1) * starRingEnd ℂ (q z + 1)).im = 2 * (q z).im := by
        simp [Complex.mul_im]; ring
      rw [him_num]
      exact div_pos (by linarith) (sq_pos_of_ne_zero hden_pos.ne')
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]; dsimp only [w]
      rw [norm_mul, Complex.norm_of_nonneg hR_pos.le]
      calc R * ‖(q z - 1) / (q z + 1)‖ < R * 1 := mul_lt_mul_of_pos_left hnorm_lt hR_pos
        _ = R := mul_one R
    · dsimp only [w]; rw [Complex.im_ofReal_mul]
      exact mul_pos hR_pos him_q
  have hΦ_diff_ball : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) := fun z hz ↦ by
    have h1z : 1 + z ≠ 0 := fun h ↦ by
      have : z = -1 := eq_neg_of_add_eq_zero_right h
      have : ‖z‖ = 1 := by rw [this, norm_neg, norm_one]
      linarith [mem_ball_zero_iff.mp hz]
    have hs_at : DifferentiableAt ℂ s z :=
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_mul I).div
        ((differentiableAt_const (1 : ℂ)).add differentiableAt_id) h1z
    have hu_at : DifferentiableAt ℂ u z := (differentiableAt_const (1 : ℂ)).add hs_at
    have hq_at : DifferentiableAt ℂ q z :=
      ((DifferentiableAt.clog hu_at (Or.inr (hu_im_pos z hz).ne')).div_const 2).cexp
    have hq1_ne : q z + 1 ≠ 0 := fun h ↦ by
      have : (q z + 1).re = 0 := by rw [h]; simp
      simp only [add_re, one_re] at this; linarith [(hq_quad z hz).1]
    have hw_at : DifferentiableAt ℂ w z :=
      ((hq_at.sub_const 1).div (hq_at.add_const 1) hq1_ne).const_mul (R : ℂ)
    have hC_at : DifferentiableAt ℂ C (w z) :=
      hC_diff.differentiableAt ((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
        (hC_den_ne (w z) (hw_ball z hz).2.le))
    exact (hC_at.comp z hw_at).differentiableWithinAt
  have hΦ_maps_ball : MapsTo Φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1 ∩ ball ξ δ) := fun z hz ↦ by
    obtain ⟨hw_R, hw_im⟩ := hw_ball z hz
    exact ⟨hC_maps_disk (w z) hw_im,
      hR₀_sub (by simpa [mem_ball_zero_iff] using (mem_ball_zero_iff.mp hw_R).trans hR_lt_R₀)⟩
  have hs_1 : s 1 = 0 := by simp [s]
  have hu_1 : u 1 = 1 := by simp [u, hs_1]
  have hq_1 : q 1 = 1 := by simp [q, hu_1]
  have hw_1 : w 1 = 0 := by simp [w, hq_1]
  have hΦ_1 : Φ 1 = ξ := by simp [Φ, hw_1, hC_zero]
  have hCinv_ξ : Cinv ξ = 0 := by simp [Cinv]
  have hqinv_ξ : qinv ξ = 1 := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    simp [qinv, hCinv_ξ, div_self hR0]
  have hsinv_ξ : sinv ξ = 0 := by simp [sinv, hqinv_ξ]
  have hΨ_ξ : Ψ ξ = 1 := by simp [Ψ, hsinv_ξ]
  have hCinv_cont_ξ : ContinuousAt Cinv ξ := by
    have hne : ξ + ξ ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hξ_ne
    exact ((continuousAt_const.sub continuousAt_id).const_mul I).div
      (continuousAt_const.add continuousAt_id) hne
  have hev_ξ : ∀ᶠ y in 𝓝 ξ, ξ + y ≠ 0 ∧ ‖Cinv y‖ < R ∧ I + sinv y ≠ 0 := by
    have h1 : ∀ᶠ y in 𝓝 ξ, ξ + y ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne
        (show ξ + ξ ≠ 0 by rw [← two_mul]; exact mul_ne_zero two_ne_zero hξ_ne)
    have h2 : ∀ᶠ y in 𝓝 ξ, ‖Cinv y‖ < R :=
      hCinv_cont_ξ.norm.eventually (Iio_mem_nhds (by simpa [hCinv_ξ] using hR_pos))
    have hqinv_cont : ContinuousAt qinv ξ := by
      have hden : (R : ℂ) - Cinv ξ ≠ 0 := by
        rw [hCinv_ξ, sub_zero]; exact Complex.ofReal_ne_zero.mpr hR_pos.ne'
      exact (continuousAt_const.add hCinv_cont_ξ).div (continuousAt_const.sub hCinv_cont_ξ) hden
    have hsinv_cont : ContinuousAt sinv ξ := (hqinv_cont.pow 2).sub continuousAt_const
    have h3 : ∀ᶠ y in 𝓝 ξ, I + sinv y ≠ 0 :=
      (continuousAt_const.add hsinv_cont).eventually_ne (by simp [hsinv_ξ, I_ne_zero])
    exact h1.and (h2.and h3)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.eventually_nhds_iff.mp hev_ξ
  have hΨ_diff : DifferentiableOn ℂ Ψ (ball ξ ρ₀) := fun y hy ↦ by
    obtain ⟨hξy, hCinv_R, hIs⟩ := hρ₀_sub (mem_ball.mp hy)
    have hCinv_at : DifferentiableAt ℂ Cinv y :=
      (((differentiableAt_const ξ).sub differentiableAt_id).const_mul I).div
        ((differentiableAt_const ξ).add differentiableAt_id) hξy
    have hRsub : (R : ℂ) - Cinv y ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : ‖Cinv y‖ = R := by rw [← h, Complex.norm_of_nonneg hR_pos.le]
      linarith
    have hqinv_at : DifferentiableAt ℂ qinv y :=
      ((differentiableAt_const (R : ℂ)).add hCinv_at).div
        ((differentiableAt_const (R : ℂ)).sub hCinv_at) hRsub
    have hsinv_at : DifferentiableAt ℂ sinv y := (hqinv_at.pow 2).sub_const 1
    exact (((differentiableAt_const I).sub hsinv_at).div
      ((differentiableAt_const I).add hsinv_at) hIs).differentiableWithinAt
  have hev_1 : ∀ᶠ z in 𝓝 (1 : ℂ), 1 + z ≠ 0 ∧ 0 < (u z).re ∧ 0 < (q z).re ∧
      I + w z ≠ 0 ∧ Φ z ∈ ball ξ ρ₀ ∧ ‖w z‖ < R := by
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), 1 + z ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num)
    have hs_cont : ContinuousAt s 1 :=
      ((continuousAt_const.sub continuousAt_id).const_mul I).div
        (continuousAt_const.add continuousAt_id) (by norm_num)
    have hu_cont : ContinuousAt u 1 := continuousAt_const.add hs_cont
    have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < (u z).re :=
      (Complex.continuous_re.continuousAt.comp hu_cont).eventually (Ioi_mem_nhds (by simp [hu_1]))
    have hq_cont : ContinuousAt q 1 :=
      Complex.continuous_exp.continuousAt.comp
        (((Complex.differentiableAt_log (by rw [hu_1]; exact Or.inl (by simp))).continuousAt.comp
          hu_cont).div_const 2)
    have h3 : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < (q z).re :=
      (Complex.continuous_re.continuousAt.comp hq_cont).eventually (Ioi_mem_nhds (by simp [hq_1]))
    have hw_cont : ContinuousAt w 1 :=
      continuousAt_const.mul ((hq_cont.sub continuousAt_const).div (hq_cont.add continuousAt_const)
        (by rw [hq_1]; norm_num))
    have h4 : ∀ᶠ z in 𝓝 (1 : ℂ), I + w z ≠ 0 :=
      (continuousAt_const.add hw_cont).eventually_ne (by simp [hw_1, I_ne_zero])
    have hΦ_cont : ContinuousAt Φ 1 :=
      (by simpa [hw_1] using hC_cont : ContinuousAt C (w 1)).comp hw_cont
    have h5 : ∀ᶠ z in 𝓝 (1 : ℂ), Φ z ∈ ball ξ ρ₀ :=
      hΦ_cont.tendsto.eventually (by rw [hΦ_1]; exact isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))
    have h6 : ∀ᶠ z in 𝓝 (1 : ℂ), ‖w z‖ < R :=
      hw_cont.norm.eventually (Iio_mem_nhds (by simpa [hw_1] using hR_pos))
    exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp hev_1
  have hΦ_diff_r₀ : DifferentiableOn ℂ Φ (ball (1 : ℂ) r₀) := fun z hz ↦ by
    obtain ⟨h1z, hu_re, hq_re, hIw, _, _⟩ := hr₀_sub (mem_ball.mp hz)
    have hs_at : DifferentiableAt ℂ s z :=
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_mul I).div
        ((differentiableAt_const (1 : ℂ)).add differentiableAt_id) h1z
    have hu_at : DifferentiableAt ℂ u z := (differentiableAt_const (1 : ℂ)).add hs_at
    have hq_at : DifferentiableAt ℂ q z :=
      ((DifferentiableAt.clog hu_at (Or.inl hu_re)).div_const 2).cexp
    have hq1_ne : q z + 1 ≠ 0 := fun h ↦ by
      have : (q z + 1).re = 0 := by rw [h]; simp
      simp only [add_re, one_re] at this; linarith
    have hw_at : DifferentiableAt ℂ w z :=
      ((hq_at.sub_const 1).div (hq_at.add_const 1) hq1_ne).const_mul (R : ℂ)
    have hC_at : DifferentiableAt ℂ C (w z) :=
      hC_diff.differentiableAt
        ((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds hIw)
    exact (hC_at.comp z hw_at).differentiableWithinAt
  have hq_sq : ∀ z : ℂ, u z ≠ 0 → q z ^ 2 = u z := fun z huz ↦ by
    dsimp only [q]
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log huz]
  have hΦ_maps_arc : MapsTo Φ (ball (1 : ℂ) r₀ ∩ sphere (0 : ℂ) 1)
      (ball ξ ρ₀ ∩ sphere (0 : ℂ) 1) := fun z ⟨hzr, hzs⟩ ↦ by
    obtain ⟨h1z, hu_re, _, _, hΦρ, _⟩ := hr₀_sub (mem_ball.mp hzr)
    refine ⟨hΦρ, ?_⟩
    have hu_im : (u z).im = 0 := by simp [u, hs_im_zero_of_sphere z hzs h1z]
    have harg0 : (u z).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hu_re.le, hu_im⟩
    have hq_im : (q z).im = 0 := by
      dsimp only [q]
      rw [Complex.exp_im, show (Complex.log (u z) / 2).im = (u z).arg / 2 by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im],
        harg0, zero_div, Real.sin_zero, mul_zero]
    have hw_im : (w z).im = 0 := by
      have hq_real : q z = ((q z).re : ℂ) := Complex.ext rfl (by simp [hq_im])
      have hw_real : w z = ((R * (((q z).re - 1) / ((q z).re + 1)) : ℝ) : ℂ) := by
        dsimp only [w]; rw [hq_real]; push_cast; rfl
      rw [hw_real, Complex.ofReal_im]
    exact hC_maps_sphere (w z) hw_im
  have hΨ_Φ : ∀ z ∈ ball (1 : ℂ) r₀, Ψ (Φ z) = z := fun z hzr ↦ by
    obtain ⟨h1z, hu_re, hq_re, hIw, _, _⟩ := hr₀_sub (mem_ball.mp hzr)
    have hCinv_w : Cinv (Φ z) = w z := hCinv_C (w z) hIw
    have hq1_ne : q z + 1 ≠ 0 := fun h ↦ by
      have : (q z + 1).re = 0 := by rw [h]; simp
      simp only [add_re, one_re] at this; linarith
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hqinv_eq : qinv (Φ z) = q z := by
      dsimp only [qinv]
      rw [hCinv_w]
      dsimp only [w]
      have hsub : (R : ℂ) - (R : ℂ) * ((q z - 1) / (q z + 1)) = 2 * (R : ℂ) / (q z + 1) := by
        field_simp [hq1_ne]; ring
      have hadd : (R : ℂ) + (R : ℂ) * ((q z - 1) / (q z + 1)) = 2 * (R : ℂ) * q z / (q z + 1) := by
        field_simp [hq1_ne]; ring
      rw [hadd, hsub]
      field_simp [hq1_ne, hR0]
    have hu_ne : u z ≠ 0 := fun h ↦ by
      have : (u z).re = 0 := by rw [h]; simp
      linarith
    have hsinv_eq : sinv (Φ z) = s z := by
      dsimp only [sinv]; rw [hqinv_eq, hq_sq z hu_ne]; dsimp only [u]; ring
    dsimp only [Ψ]; rw [hsinv_eq]
    have hIs : I + s z ≠ 0 := by
      dsimp only [s]
      rw [show I + I * (1 - z) / (1 + z) = 2 * I / (1 + z) by field_simp [h1z]; ring]
      exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h1z
    dsimp only [s]
    field_simp [h1z, hIs, I_ne_zero]; ring
  have hqinv_quad_of : ∀ y ∈ ball ξ ρ₀ ∩ ball (0 : ℂ) 1,
      (R : ℂ) - Cinv y ≠ 0 ∧ 0 < (qinv y).re ∧ 0 < (qinv y).im := fun y ⟨hyρ, hyb⟩ ↦ by
    obtain ⟨_, hCinv_R, _⟩ := hρ₀_sub (mem_ball.mp hyρ)
    have hCinv_im : 0 < (Cinv y).im := hCinv_im_pos y hyb
    have hRsub : (R : ℂ) - Cinv y ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : ‖Cinv y‖ = R := by rw [← h, Complex.norm_of_nonneg hR_pos.le]
      linarith
    have hdiv : qinv y = (((R : ℂ) + Cinv y) * starRingEnd ℂ ((R : ℂ) - Cinv y)) /
        (‖(R : ℂ) - Cinv y‖ ^ 2 : ℝ) := by
      dsimp only [qinv]
      rw [div_eq_div_iff hRsub (by simp [norm_ne_zero_iff.mpr hRsub])]
      simp only [mul_assoc, Complex.conj_mul']
      push_cast; ring
    have hden_pos : 0 < ‖(R : ℂ) - Cinv y‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hRsub)
    have hre_num : (((R : ℂ) + Cinv y) * starRingEnd ℂ ((R : ℂ) - Cinv y)).re =
        R ^ 2 - ‖Cinv y‖ ^ 2 := by
      rw [map_sub, Complex.conj_ofReal]
      have hmul : ((R : ℂ) + Cinv y) * ((R : ℂ) - starRingEnd ℂ (Cinv y)) =
          ((R ^ 2 - ‖Cinv y‖ ^ 2 : ℝ) : ℂ) + (R : ℂ) * (Cinv y - starRingEnd ℂ (Cinv y)) := by
        have hc : Cinv y * starRingEnd ℂ (Cinv y) = (‖Cinv y‖ ^ 2 : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        push_cast; linear_combination -hc
      rw [hmul, add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; simp
    have him_num : (((R : ℂ) + Cinv y) * starRingEnd ℂ ((R : ℂ) - Cinv y)).im =
        2 * R * (Cinv y).im := by
      simp [Complex.mul_im]; ring
    refine ⟨hRsub, ?_, ?_⟩
    · rw [hdiv, div_ofReal_re, hre_num]
      exact div_pos (by nlinarith [norm_nonneg (Cinv y)]) hden_pos
    · rw [hdiv, div_ofReal_im, him_num]
      exact div_pos (by positivity) hden_pos
  have hΨ_maps_ball : MapsTo Ψ (ball ξ ρ₀ ∩ ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun y hy ↦ by
    obtain ⟨_, hq_re, hq_im⟩ := hqinv_quad_of y hy
    have hsinv_im : 0 < (sinv y).im := by
      dsimp only [sinv]
      rw [sub_im, one_im, sub_zero, sq, Complex.mul_im]; nlinarith
    have hpos : 0 < ‖I + sinv y‖ := norm_pos_iff.mpr (hC_den_ne (sinv y) hsinv_im.le)
    rw [mem_ball_zero_iff]; dsimp only [Ψ]
    rw [norm_div, div_lt_one hpos, ← sq_lt_sq₀ (norm_nonneg _) hpos.le]
    linarith [hC_norm_sq (sinv y)]
  have hΦ_Ψ : ∀ y ∈ ball ξ ρ₀ ∩ ball (0 : ℂ) 1, Φ (Ψ y) = y := fun y ⟨hyρ, hyb⟩ ↦ by
    obtain ⟨hξy, _, hIs⟩ := hρ₀_sub (mem_ball.mp hyρ)
    obtain ⟨hRsub, hq_re, hq_im⟩ := hqinv_quad_of y ⟨hyρ, hyb⟩
    have hs_Ψ : s (Ψ y) = sinv y := by
      have h1Ψ : 1 + Ψ y ≠ 0 := by
        dsimp only [Ψ]
        rw [show 1 + (I - sinv y) / (I + sinv y) = 2 * I / (I + sinv y) by field_simp [hIs]; ring]
        exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hIs
      dsimp only [s, Ψ]
      field_simp [hIs, h1Ψ, I_ne_zero]; ring
    have hu_Ψ : u (Ψ y) = qinv y ^ 2 := by
      dsimp only [u]; rw [hs_Ψ]; dsimp only [sinv]; ring
    have hq_Ψ : q (Ψ y) = qinv y := by
      have hqinv_ne : qinv y ≠ 0 := fun h ↦ by
        have : (qinv y).re = 0 := by rw [h]; simp
        linarith
      have harg_q : (qinv y).arg ∈ Ioo (0 : ℝ) (π / 2) := by
        have hpos : 0 < (qinv y).arg := by
          have hle : 0 ≤ (qinv y).arg := Complex.arg_nonneg_iff.mpr hq_im.le
          refine lt_of_le_of_ne hle fun h0 ↦ ?_
          have := (Complex.arg_eq_zero_iff.mp h0.symm).2
          linarith
        exact ⟨hpos, (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re))).2⟩
      have hlog_sq : Complex.log (qinv y ^ 2) = 2 * Complex.log (qinv y) := by
        have hexp : Complex.exp (2 * Complex.log (qinv y)) = qinv y ^ 2 := by
          rw [two_mul, Complex.exp_add, Complex.exp_log hqinv_ne, sq]
        rw [← hexp, Complex.log_exp]
        · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, Complex.log_im]
          linarith [harg_q.1, Real.pi_pos]
        · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, Complex.log_im]
          linarith [harg_q.2]
      dsimp only [q]
      rw [hu_Ψ, hlog_sq, mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_log hqinv_ne]
    have hw_Ψ : w (Ψ y) = Cinv y := by
      dsimp only [w]
      rw [hq_Ψ]
      dsimp only [qinv]
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hadd : ((R : ℂ) + Cinv y) / ((R : ℂ) - Cinv y) + 1 =
          2 * (R : ℂ) / ((R : ℂ) - Cinv y) := by field_simp [hRsub]; ring
      have hsub : ((R : ℂ) + Cinv y) / ((R : ℂ) - Cinv y) - 1 =
          2 * Cinv y / ((R : ℂ) - Cinv y) := by field_simp [hRsub]; ring
      rw [hadd, hsub]
      field_simp [hRsub, hR0]
    dsimp only [Φ]
    rw [hw_Ψ, hC_Cinv y hξy]
  have hstolz : ∀ ζ ∈ ball (1 : ℂ) r₀ ∩ sphere (0 : ℂ) 1,
      ∃ M > 0, ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        ‖Φ ζ - Φ ((r : ℂ) * ζ)‖ ≤ M * (1 - ‖Φ ((r : ℂ) * ζ)‖) := by
    intro ζ ⟨hζr, hζs⟩
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζs
    have hΦ_at : HasDerivAt Φ (deriv Φ ζ) ζ :=
      (hΦ_diff_r₀.differentiableAt (isOpen_ball.mem_nhds hζr)).hasDerivAt
    have hΨ_at : HasDerivAt Ψ (deriv Ψ (Φ ζ)) (Φ ζ) :=
      (hΨ_diff.differentiableAt (isOpen_ball.mem_nhds (hΦ_maps_arc ⟨hζr, hζs⟩).1)).hasDerivAt
    have hcomp_id : deriv Ψ (Φ ζ) * deriv Φ ζ = 1 := by
      have hd1 : HasDerivAt (Ψ ∘ Φ) (deriv Ψ (Φ ζ) * deriv Φ ζ) ζ := hΨ_at.comp ζ hΦ_at
      have hd2 : HasDerivAt (Ψ ∘ Φ) 1 ζ :=
        (hasDerivAt_id ζ).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hζr) fun z hz ↦ hΨ_Φ z hz)
      exact hd1.unique hd2
    have hderiv_ne : deriv Φ ζ ≠ 0 := right_ne_zero_of_mul_eq_one hcomp_id
    have hΦζ_norm : ‖Φ ζ‖ = 1 := mem_sphere_zero_iff_norm.mp (hΦ_maps_arc ⟨hζr, hζs⟩).2
    let α : ℂ := starRingEnd ℂ (Φ ζ) * (ζ * deriv Φ ζ)
    have hα_norm : ‖α‖ = ‖deriv Φ ζ‖ := by
      dsimp only [α]
      rw [norm_mul, norm_mul, Complex.norm_conj, hΦζ_norm, hζ_norm, one_mul, one_mul]
    have hα_im : α.im = 0 := by
      let γ : ℝ → ℂ := fun t ↦ ζ * unitCircleParam t
      have hγ_deriv : HasDerivAt γ (I * ζ) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul I
        have h2 : HasDerivAt unitCircleParam I 0 := by
          change HasDerivAt (fun t : ℝ ↦ Complex.exp (I * (t : ℂ))) I 0
          simpa using h1.cexp
        simpa [γ, mul_comm] using h2.const_mul ζ
      have hγ0 : γ 0 = ζ := by simp [γ, unitCircleParam_def]
      have hΦγ_deriv : HasDerivAt (Φ ∘ γ) (deriv Φ ζ * (I * ζ)) 0 := by
        simpa [smul_eq_mul, mul_comm] using hΦ_at.scomp_of_eq (0 : ℝ) hγ_deriv hγ0.symm
      have hnorm_ev : (fun t : ℝ ↦ ‖Φ (γ t)‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hγ_deriv.continuousAt.tendsto.eventually (by
          rw [hγ0]; exact isOpen_ball.mem_nhds hζr)] with t ht
        have hγs : γ t ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm]; dsimp only [γ]
          rw [norm_mul, hζ_norm, norm_unitCircleParam, mul_one]
        rw [mem_sphere_zero_iff_norm.mp (hΦ_maps_arc ⟨ht, hγs⟩).2, one_pow]
      have hsq_deriv : HasDerivAt (fun t : ℝ ↦ ‖Φ (γ t)‖ ^ 2)
          (2 * (starRingEnd ℂ (Φ ζ) * (deriv Φ ζ * (I * ζ))).re) 0 := by
        have h0 : HasDerivAt (fun t : ℝ ↦ ‖(Φ ∘ γ) t‖ ^ 2)
            (2 * inner ℝ ((Φ ∘ γ) 0) (deriv Φ ζ * (I * ζ))) 0 :=
          HasDerivAt.norm_sq hΦγ_deriv
        change HasDerivAt (fun t : ℝ ↦ ‖Φ (γ t)‖ ^ 2)
            (2 * inner ℝ (Φ (γ 0)) (deriv Φ ζ * (I * ζ))) 0 at h0
        rw [hγ0, Complex.inner] at h0
        simpa [mul_comm] using h0
      have h0_eq : 2 * (starRingEnd ℂ (Φ ζ) * (deriv Φ ζ * (I * ζ))).re = 0 :=
        hsq_deriv.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hnorm_ev)
      have hre_eq : (starRingEnd ℂ (Φ ζ) * (deriv Φ ζ * (I * ζ))).re = -α.im := by
        have hmul : starRingEnd ℂ (Φ ζ) * (deriv Φ ζ * (I * ζ)) = I * α := by
          dsimp only [α]; ring
        rw [hmul, Complex.I_mul_re]
      linarith
    let ρ_fn : ℝ → ℂ := fun r ↦ (r : ℂ) * ζ
    have hρ_deriv : HasDerivAt ρ_fn ζ 1 := by
      simpa [ρ_fn] using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const ζ
    have hΦρ_deriv : HasDerivAt (Φ ∘ ρ_fn) (deriv Φ ζ * ζ) 1 := by
      have h1 : ρ_fn 1 = ζ := by simp [ρ_fn]
      simpa [smul_eq_mul, mul_comm] using hΦ_at.scomp_of_eq (1 : ℝ) hρ_deriv h1.symm
    have hsq_deriv : HasDerivAt (fun r : ℝ ↦ ‖Φ (ρ_fn r)‖ ^ 2) (2 * α.re) 1 := by
      have h0 : HasDerivAt (fun r : ℝ ↦ ‖(Φ ∘ ρ_fn) r‖ ^ 2)
          (2 * inner ℝ ((Φ ∘ ρ_fn) 1) (deriv Φ ζ * ζ)) 1 :=
        HasDerivAt.norm_sq hΦρ_deriv
      change HasDerivAt (fun r : ℝ ↦ ‖Φ (ρ_fn r)‖ ^ 2)
          (2 * inner ℝ (Φ (ρ_fn 1)) (deriv Φ ζ * ζ)) 1 at h0
      have h1 : ρ_fn 1 = ζ := by simp [ρ_fn]
      rw [h1, Complex.inner] at h0
      have heq : (deriv Φ ζ * ζ * starRingEnd ℂ (Φ ζ)).re = α.re := by
        congr 1; dsimp only [α]; ring
      simpa [heq] using h0
    have hα_re_nonneg : 0 ≤ α.re := by
      have hslope_tend : Tendsto (fun r : ℝ ↦ (‖Φ (ρ_fn r)‖ ^ 2 - 1) / (r - 1))
          (𝓝[<] (1 : ℝ)) (𝓝 (2 * α.re)) := by
        have h1 : ‖Φ (ρ_fn 1)‖ ^ 2 = 1 := by simp [ρ_fn, hΦζ_norm]
        refine ((hasDerivAt_iff_tendsto_slope.mp hsq_deriv).mono_left
          (nhdsLT_le_nhdsNE (1 : ℝ))).congr fun r ↦ ?_
        rw [slope_def_field, h1]
      have hnonneg : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ (‖Φ (ρ_fn r)‖ ^ 2 - 1) / (r - 1) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hball : ρ_fn r ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]; dsimp only [ρ_fn]
          rw [norm_mul, Complex.norm_of_nonneg hr.1.le, hζ_norm, mul_one]; exact hr.2
        have hlt : ‖Φ (ρ_fn r)‖ < 1 := mem_ball_zero_iff.mp (hΦ_maps_ball hball).1
        exact div_nonneg_of_nonpos (by nlinarith [norm_nonneg (Φ (ρ_fn r))]) (by linarith [hr.2])
      linarith [ge_of_tendsto hslope_tend hnonneg]
    have hα_re_pos : 0 < α.re := by
      have hpos : 0 < ‖α‖ := by rw [hα_norm]; exact norm_pos_iff.mpr hderiv_ne
      have habs : |α.re| = ‖α‖ := by
        have hre_c : (α.re : ℂ) = α := Complex.ext rfl (by simp [hα_im])
        calc |α.re| = ‖(α.re : ℂ)‖ := (Complex.norm_real α.re).symm
          _ = ‖α‖ := by rw [hre_c]
      linarith [abs_of_nonneg hα_re_nonneg]
    have hnum_tend : Tendsto (fun r : ℝ ↦ ‖Φ ζ - Φ (ρ_fn r)‖ / (1 - r))
        (𝓝[<] (1 : ℝ)) (𝓝 ‖deriv Φ ζ‖) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp hΦρ_deriv).mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
      have hs_norm : Tendsto (fun r : ℝ ↦ ‖slope (fun t : ℝ ↦ Φ (ρ_fn t)) 1 r‖)
          (𝓝[<] (1 : ℝ)) (𝓝 ‖deriv Φ ζ * ζ‖) := hs.norm
      rw [norm_mul, hζ_norm, mul_one] at hs_norm
      refine hs_norm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
      have h1 : ρ_fn 1 = ζ := by simp [ρ_fn]
      rw [slope_def_module, h1, norm_smul, Real.norm_eq_abs, abs_inv,
        show |r - 1| = 1 - r by rw [abs_of_neg (sub_neg.mpr hr)]; ring,
        norm_sub_rev, inv_mul_eq_div]
    have hden_tend : Tendsto (fun r : ℝ ↦ (1 - ‖Φ (ρ_fn r)‖ ^ 2) / (1 - r))
        (𝓝[<] (1 : ℝ)) (𝓝 (2 * α.re)) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp hsq_deriv).mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
      have h1 : ‖Φ (ρ_fn 1)‖ ^ 2 = 1 := by simp [ρ_fn, hΦζ_norm]
      rw [slope_def_field, h1]
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne
      have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.ne'
      field_simp [hne, hne']; ring
    refine ⟨4 * (‖deriv Φ ζ‖ + 1) / α.re, by positivity, ?_⟩
    have hev_num : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ‖Φ ζ - Φ (ρ_fn r)‖ / (1 - r) < ‖deriv Φ ζ‖ + 1 :=
      hnum_tend.eventually (Iio_mem_nhds (by linarith))
    have hev_den : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), α.re < (1 - ‖Φ (ρ_fn r)‖ ^ 2) / (1 - r) :=
      hden_tend.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hev_num, hev_den] with r hr hnum hden
    have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
    have hball : ρ_fn r ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; dsimp only [ρ_fn]
      rw [norm_mul, Complex.norm_of_nonneg hr.1.le, hζ_norm, mul_one]; exact hr.2
    have hlt : ‖Φ (ρ_fn r)‖ < 1 := mem_ball_zero_iff.mp (hΦ_maps_ball hball).1
    have h1 : ‖Φ ζ - Φ (ρ_fn r)‖ ≤ (‖deriv Φ ζ‖ + 1) * (1 - r) := ((div_lt_iff₀ hr1).mp hnum).le
    have h2 : α.re * (1 - r) ≤ 1 - ‖Φ (ρ_fn r)‖ ^ 2 := ((lt_div_iff₀ hr1).mp hden).le
    have h3 : 1 - ‖Φ (ρ_fn r)‖ ^ 2 ≤ 2 * (1 - ‖Φ (ρ_fn r)‖) := by
      nlinarith [norm_nonneg (Φ (ρ_fn r))]
    have h4 : 1 - r ≤ (2 / α.re) * (1 - ‖Φ (ρ_fn r)‖) := by
      rw [show (2 / α.re) * (1 - ‖Φ (ρ_fn r)‖) = (2 * (1 - ‖Φ (ρ_fn r)‖)) / α.re by ring,
        le_div_iff₀ hα_re_pos]
      linarith
    calc ‖Φ ζ - Φ (ρ_fn r)‖
        ≤ (‖deriv Φ ζ‖ + 1) * (1 - r) := h1
      _ ≤ (‖deriv Φ ζ‖ + 1) * ((2 / α.re) * (1 - ‖Φ (ρ_fn r)‖)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ((‖deriv Φ ζ‖ + 1) * (2 / α.re)) * (1 - ‖Φ (ρ_fn r)‖) := by ring
      _ ≤ (4 * (‖deriv Φ ζ‖ + 1) / α.re) * (1 - ‖Φ (ρ_fn r)‖) := by
          have hle : (‖deriv Φ ζ‖ + 1) * (2 / α.re) ≤ 4 * (‖deriv Φ ζ‖ + 1) / α.re := by
            rw [show (‖deriv Φ ζ‖ + 1) * (2 / α.re) = 2 * (‖deriv Φ ζ‖ + 1) / α.re by ring]
            exact div_le_div_of_nonneg_right (by linarith [norm_nonneg (deriv Φ ζ)]) hα_re_pos.le
          exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hlt.le)
  exact ⟨Φ, Ψ, r₀, ρ₀, hr₀_pos, hρ₀_pos, hΦ_diff_ball, hΦ_maps_ball, hΦ_diff_r₀, hΨ_diff,
    hΦ_1, hΨ_ξ, hΦ_maps_arc, fun z hz ↦ hΨ_Φ z hz.1, hΨ_maps_ball, hΦ_Ψ, hstolz⟩

/-! #### Bridge from Stolz-ratio bound to `BoundaryLimits.Lindelof` -/

private lemma tendsto_radial_comp_of_stolz_bound {h Φ : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_maps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {ζ η w : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (hη : η ∈ sphere (0 : ℂ) 1)
    (hΦ_ball : MapsTo Φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hΦ_cont : ContinuousAt Φ ζ) (hΦ_ζ : Φ ζ = η)
    (hΦ_stolz : ∃ M > 0, ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      ‖η - Φ ((r : ℂ) * ζ)‖ ≤ M * (1 - ‖Φ ((r : ℂ) * ζ)‖))
    (hh_rad : Tendsto (fun t : ℝ ↦ h ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w)) :
    Tendsto (fun r : ℝ ↦ h (Φ ((r : ℂ) * ζ))) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hη_norm : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (hη_norm ▸ one_ne_zero)
  obtain ⟨M, hM_pos, hM_ev⟩ := hΦ_stolz
  -- Apply `Complex.tendsto_stolz_of_bounded_of_tendsto_curve` along the radial curve `t ↦ t * η`!
  have hstolz_all : ∀ α ∈ Ioo (0 : ℝ) (π / 2), ∀ ρ > 0,
      Tendsto h (𝓝[diskStolzAngle α ρ η] η) (𝓝 w) := by
    refine tendsto_stolz_of_bounded_of_tendsto_curve (C := 1) hh_diff
      (fun z hz ↦ (mem_ball_zero_iff.mp (hh_maps hz)).le) hη
      (γ := fun t : ℝ ↦ (t : ℂ) * η)
      (by fun_prop)
      (fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1, hη_norm, mul_one]; exact ht.2)
      (by
        have hc : Continuous fun t : ℝ ↦ (t : ℂ) * η := by fun_prop
        exact (hc.tendsto' 1 η (by simp)).mono_left nhdsWithin_le_nhds)
      hh_rad
  let α : ℝ := (Real.arctan M + π / 2) / 2
  have hα_pos : 0 < α := by
    have h1 : 0 < Real.arctan M := Real.arctan_pos.mpr hM_pos
    dsimp only [α]; linarith [Real.pi_pos]
  have hα_lt : α < π / 2 := by
    have h1 : Real.arctan M < π / 2 := Real.arctan_lt_pi_div_two M
    dsimp only [α]; linarith
  have hΦ_path : Tendsto (fun r : ℝ ↦ Φ ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 η) := by
    have hp : Continuous fun r : ℝ ↦ (r : ℂ) * ζ := by fun_prop
    have hp_tend : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (𝓝[<] (1 : ℝ)) (𝓝 ζ) :=
      (hp.tendsto' 1 ζ (by simp)).mono_left nhdsWithin_le_nhds
    have hcomp := hΦ_cont.tendsto.comp hp_tend
    rw [hΦ_ζ] at hcomp
    exact hcomp
  have hΦ_in_stolz : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), Φ ((r : ℂ) * ζ) ∈ diskStolzAngle α 1 η := by
    have hev_half : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ‖Φ ((r : ℂ) * ζ) - η / 2‖ < 1 / 2 := by
      have hev_small : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ‖η - Φ ((r : ℂ) * ζ)‖ < 1 / M := by
        have ht : Tendsto (fun r : ℝ ↦ ‖η - Φ ((r : ℂ) * ζ)‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          simpa [sub_self] using ((tendsto_const_nhds (x := η)).sub hΦ_path).norm
        exact ht.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hM_ev, hev_small] with r hr hM_r hsmall
      have hball : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, hζ_norm, mul_one]
        exact hr.2
      have hz_ball : Φ ((r : ℂ) * ζ) ∈ ball (0 : ℂ) 1 := hΦ_ball hball
      set z : ℂ := Φ ((r : ℂ) * ζ)
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
      have hnz : 0 < ‖η - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
        rw [← h, hη_norm] at hz1; exact lt_irrefl 1 hz1)
      have hre_ge : 1 - ‖z‖ ≤ (1 - z / η).re := by
        have h1 : (z / η).re ≤ ‖z / η‖ := Complex.re_le_norm _
        rw [norm_div, hη_norm, div_one] at h1
        simp only [sub_re, one_re]; linarith
      have hre_pos : ‖η - z‖ / M ≤ (1 - z / η).re := by
        rw [div_le_iff₀ hM_pos]
        have := mul_le_mul_of_nonneg_left hre_ge hM_pos.le
        linarith [hM_r]
      have hsq_eq : ‖z - η / 2‖ ^ 2 = ‖η - z‖ ^ 2 - (1 - z / η).re + 1 / 4 := by
        have h1 : z - η / 2 = (z - η) + η / 2 := by ring
        have h2 : (z - η) * starRingEnd ℂ η = -(1 - z / η) := by
          have hconj : starRingEnd ℂ η = η⁻¹ :=
            eq_inv_of_mul_eq_one_left (by rw [Complex.conj_mul', hη_norm]; simp)
          rw [hconj]; field_simp [hη_ne]; ring
        rw [h1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
          show z - η = -(η - z) by ring, Complex.normSq_neg]
        have h3 : Complex.normSq (η / 2) = 1 / 4 := by
          rw [Complex.normSq_eq_norm_sq, norm_div, hη_norm, Complex.norm_ofNat]; norm_num
        have h4 : (-(η - z) * starRingEnd ℂ (η / 2)).re = -(1 - z / η).re / 2 := by
          rw [show -(η - z) = z - η by ring, map_div₀, map_ofNat, ← mul_div_assoc, h2,
            show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, neg_re]
        rw [h3, h4]; ring
      have hlt_sq : ‖z - η / 2‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        have hprod : ‖η - z‖ ^ 2 < ‖η - z‖ / M := by
          rw [sq, lt_div_iff₀ hM_pos]
          have : ‖η - z‖ * M < 1 := (lt_div_iff₀ hM_pos).mp hsmall
          nlinarith
        linarith [hsq_eq, hre_pos, hprod]
      nlinarith [norm_nonneg (z - η / 2)]
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hM_ev, hev_half] with r hr hM_r hhalf
    have hball : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, hζ_norm, mul_one]; exact hr.2
    have hz_ball : Φ ((r : ℂ) * ζ) ∈ ball (0 : ℂ) 1 := hΦ_ball hball
    set z : ℂ := Φ ((r : ℂ) * ζ)
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
    refine ⟨hz_ball, ?_, ?_, hhalf⟩
    · have hre_ge : 1 - ‖z‖ ≤ (1 - z / η).re := by
        have h1 : (z / η).re ≤ ‖z / η‖ := Complex.re_le_norm _
        rw [norm_div, hη_norm, div_one] at h1
        simp only [sub_re, one_re]; linarith
      have hre_pos : 0 < (1 - z / η).re := by linarith
      have hnorm_eq : ‖1 - z / η‖ = ‖η - z‖ := by
        rw [show 1 - z / η = (η - z) / η by field_simp [hη_ne], norm_div, hη_norm, div_one]
      have htan_le : Real.tan |arg (1 - z / η)| ≤ M := by
        rw [← abs_im_div_re_eq_tan_abs_arg hre_pos, abs_div, abs_of_pos hre_pos,
          div_le_iff₀ hre_pos]
        calc |(1 - z / η).im| ≤ ‖1 - z / η‖ := Complex.abs_im_le_norm _
          _ = ‖η - z‖ := hnorm_eq
          _ ≤ M * (1 - ‖z‖) := hM_r
          _ ≤ M * (1 - z / η).re := mul_le_mul_of_nonneg_left hre_ge hM_pos.le
      have habs_lt : |arg (1 - z / η)| < π / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
      have hle_atan : |arg (1 - z / η)| ≤ Real.arctan M := by
        rw [← Real.arctan_tan (by linarith [abs_nonneg (arg (1 - z / η)), Real.pi_pos]) habs_lt]
        exact Real.arctan_mono htan_le
      have h1 : Real.arctan M < π / 2 := Real.arctan_lt_pi_div_two M
      dsimp only [α]; linarith
    · have hhalf_norm : ‖η / 2‖ = 1 / 2 := by rw [norm_div, hη_norm, Complex.norm_ofNat]
      have htri : 1 / 2 < 1 / 2 + ‖z‖ := by
        calc (1 / 2 : ℝ) = ‖η / 2‖ := hhalf_norm.symm
          _ = ‖(η / 2 - z) + z‖ := by ring_nf
          _ ≤ ‖η / 2 - z‖ + ‖z‖ := norm_add_le _ _
          _ = ‖z - η / 2‖ + ‖z‖ := by rw [norm_sub_rev]
          _ < 1 / 2 + ‖z‖ := by linarith
      linarith
  have hΦ_nhdsWithin : Tendsto (fun r : ℝ ↦ Φ ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ))
      (𝓝[diskStolzAngle α 1 η] η) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hΦ_path hΦ_in_stolz
  exact (hstolz_all α ⟨hα_pos, hα_lt⟩ 1 zero_lt_one).comp hΦ_nhdsWithin

/-! #### Main Theorem: Garnett II.6.6 -/

/-- **Garnett's Singularity Characterization (Garnett, Theorem II.6.6)**: for an inner function `g`
on `ball 0 1` and a boundary point `ξ ∈ sphere 0 1`, `(ξ : OnePoint ℂ) ∈ innerSingularitySet g`
if and only if for every `δ > 0`, `closure (g '' (ball 0 1 ∩ ball ξ δ)) = closedBall 0 1`. -/
theorem IsInnerFunction.mem_innerSingularitySet_iff_forall_closure_image_eq {g : ℂ → ℂ}
    (hg : IsInnerFunction g) {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    (ξ : OnePoint ℂ) ∈ innerSingularitySet g ↔
      ∀ δ > 0, closure (g '' (ball (0 : ℂ) 1 ∩ ball ξ δ)) = closedBall (0 : ℂ) 1 := by
  constructor
  · -- Forward direction (contrapositive): if the closure is not `closedBall 0 1`,
    -- then `g` extends holomorphically across `ξ`.
    intro hsing δ hδ
    have hsub : closure (g '' (ball (0 : ℂ) 1 ∩ ball ξ δ)) ⊆ closedBall (0 : ℂ) 1 :=
      closure_minimal (image_subset_iff.mpr fun z hz ↦ ball_subset_closedBall (hg.mapsTo hz.1))
        isClosed_closedBall
    by_contra hne
    have hnot_sub : ¬ closedBall (0 : ℂ) 1 ⊆ closure (g '' (ball (0 : ℂ) 1 ∩ ball ξ δ)) :=
      fun h ↦ hne (Subset.antisymm hsub h)
    obtain ⟨w₀, hw₀_cl, hw₀_not⟩ := Set.not_subset.mp hnot_sub
    -- Since `w₀ ∉ closure (...)` and `closure (...)` is closed, there is an open ball around `w₀`
    -- disjoint from `g '' (ball 0 1 ∩ ball ξ δ)`; shift `w₀` slightly into `ball 0 1`!
    obtain ⟨ε₀, hε₀_pos, hε₀_disj⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w₀ hw₀_not
    let t : ℝ := min (1 / 2) (ε₀ / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt_1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let w : ℂ := ((1 - t : ℝ) : ℂ) * w₀
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht_lt_1.le)]
      calc (1 - t) * ‖w₀‖ ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw₀_cl) (sub_nonneg.mpr ht_lt_1.le)
        _ < 1 := by linarith
    have hw_dist : dist w w₀ < ε₀ / 2 := by
      rw [dist_eq_norm, show w - w₀ = ((-t : ℝ) : ℂ) * w₀ by push_cast [w]; ring,
        norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖w₀‖ ≤ t * 1 :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw₀_cl) ht_pos.le
        _ = t := mul_one t
        _ ≤ ε₀ / 4 := min_le_right _ _
        _ < ε₀ / 2 := by linarith
    have hgz_far : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball ξ δ, ε₀ / 2 ≤ ‖g z - w‖ := fun z hz ↦ by
      by_contra hlt
      push Not at hlt
      have h1 : dist (g z) w₀ < ε₀ :=
        (dist_triangle (g z) w w₀).trans_lt (by rw [dist_eq_norm]; linarith)
      exact hε₀_disj h1 (subset_closure ⟨z, hz, rfl⟩)
    -- Postcompose with the involutive disk automorphism `diskInvolMobius w`:
    -- `h(z) = diskInvolMobius w (g z) = (w - g z) / (1 - conj w * g z)`.
    let h : ℂ → ℂ := fun z ↦ diskInvolMobius w (g z)
    have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
    have hh_inner : IsInnerFunction h := by
      have hmob_inner : IsInnerFunction (diskInvolMobius w) := by
        refine isInnerFunction_of_continuousOn_closedBall
          (differentiableOn_diskInvolMobius hw_norm)
          (fun z hz ↦ mem_ball_zero_iff.mpr (norm_diskInvolMobius_lt_one hw_norm
            (mem_ball_zero_iff.mp hz)))
          (continuousOn_diskInvolMobius hw_norm)
          (fun ζ hζ ↦ mem_unitCircleSet_iff.mpr (norm_diskInvolMobius_eq_one hw_norm
            (mem_unitCircleSet_iff.mp hζ)))
      exact hmob_inner.comp hg
    let c : ℝ := ε₀ / 4
    have hc_pos : 0 < c := by positivity
    have hh_lb : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball ξ δ, c ≤ ‖h z‖ := fun z hz ↦ by
      have hgz1 : ‖g z‖ < 1 := mem_ball_zero_iff.mp (hg.mapsTo hz.1)
      have hden_le : ‖1 - starRingEnd ℂ w * g z‖ ≤ 2 := by
        calc ‖1 - starRingEnd ℂ w * g z‖
            ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w * g z‖ := norm_sub_le _ _
          _ = 1 + ‖w‖ * ‖g z‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
          _ ≤ 1 + 1 * 1 := by gcongr
          _ = 2 := by norm_num
      have hden_pos : 0 < ‖1 - starRingEnd ℂ w * g z‖ := by
        have hmul : ‖starRingEnd ℂ w * g z‖ < 1 := by
          rw [norm_mul, Complex.norm_conj]
          calc ‖w‖ * ‖g z‖ < 1 * 1 := mul_lt_mul'' hw_norm hgz1 (norm_nonneg _) (norm_nonneg _)
            _ = 1 := one_mul 1
        have hne : 1 - starRingEnd ℂ w * g z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          rw [← h, norm_one] at hmul; exact lt_irrefl 1 hmul
        exact norm_pos_iff.mpr hne
      dsimp only [h]
      rw [diskInvolMobius_def, norm_div, norm_sub_rev]
      calc c = (ε₀ / 2) / 2 := by dsimp [c]; ring
        _ ≤ ‖g z - w‖ / 2 := div_le_div_of_nonneg_right (hgz_far z hz) (by norm_num)
        _ ≤ ‖g z - w‖ / ‖1 - starRingEnd ℂ w * g z‖ :=
            div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le
    -- Obtain the conformal lens map `Φ : ball 0 1 → ball 0 1 ∩ ball ξ δ` with local inverse `Ψ`.
    obtain ⟨Φ, Ψ, r₀, ρ₀, hr₀_pos, hρ₀_pos, hΦ_diff_ball, hΦ_maps_ball, hΦ_diff_r₀, hΨ_diff,
      hΦ_1, hΨ_ξ, hΦ_maps_arc, hΨ_Φ, hΨ_maps_ball, hΦ_Ψ, hstolz⟩ :=
      exists_conformal_lens_map hξ hδ
    -- Pull back `-log ‖h (Φ z)‖` to `ball 0 1`.
    let u : ℂ → ℝ := fun z ↦ -Real.log ‖h (Φ z)‖
    have hu_harm : HarmonicOnNhd u (ball (0 : ℂ) 1) := fun z hz ↦ by
      have hcomp_diff : DifferentiableOn ℂ (h ∘ Φ) (ball (0 : ℂ) 1) :=
        hh_inner.differentiableOn.comp hΦ_diff_ball (fun w hw ↦ (hΦ_maps_ball hw).1)
      have hcomp_an : AnalyticAt ℂ (h ∘ Φ) z :=
        (hcomp_diff.analyticOnNhd isOpen_ball) z hz
      have hnz : (h ∘ Φ) z ≠ 0 := by
        change h (Φ z) ≠ 0
        exact norm_ne_zero_iff.mp (by linarith [hh_lb (Φ z) (hΦ_maps_ball hz)])
      exact (hcomp_an.harmonicAt_log_norm hnz).neg
    have hu_bd : ∀ z ∈ ball (0 : ℂ) 1, |u z| ≤ -Real.log c := fun z hz ↦ by
      have h1 : c ≤ ‖h (Φ z)‖ := hh_lb (Φ z) (hΦ_maps_ball hz)
      have h2 : ‖h (Φ z)‖ < 1 := mem_ball_zero_iff.mp (hh_inner.mapsTo (hΦ_maps_ball hz).1)
      have hlog_le : Real.log ‖h (Φ z)‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) h2.le
      have hlog_ge : Real.log c ≤ Real.log ‖h (Φ z)‖ := Real.log_le_log hc_pos h1
      dsimp only [u]
      rw [abs_of_nonneg (neg_nonneg.mpr hlog_le)]
      linarith
    -- Almost everywhere on an open arc around `1`, `u` has radial limit `0`!
    obtain ⟨r₁, hr₁, hae_rad⟩ := ae_pullback_of_local_biholo_circle
      (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) hr₀_pos hρ₀_pos
      (hΦ_diff_r₀.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)))
      hΦ_1 hΨ_diff hΦ_maps_arc hΨ_Φ hΨ_ξ hh_inner.ae_radial_limit
    have hae_u_zero : ∀ᵐ ζ ∂unitCircleMeasure,
        ζ ∈ ball (1 : ℂ) r₁ ∩ unitCircleSet →
          Tendsto (fun r : ℝ ↦ u ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      filter_upwards [hae_rad] with ζ hζ ⟨hζ_r₁, hζ_uc⟩
      obtain ⟨w', hw'_uc, hw'_rad⟩ := hζ ⟨hζ_r₁, hζ_uc⟩
      have hζ_r₀ : ζ ∈ ball (1 : ℂ) r₀ := ball_subset_ball hr₁.2.le hζ_r₁
      have hζ_sph : ζ ∈ sphere (0 : ℂ) 1 := by simpa [unitCircleSet_def] using hζ_uc
      have hΦζ_sph : Φ ζ ∈ sphere (0 : ℂ) 1 := (hΦ_maps_arc ⟨hζ_r₀, hζ_sph⟩).2
      have hΦ_cont : ContinuousAt Φ ζ :=
        hΦ_diff_r₀.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ_r₀)
      have hcomp_rad : Tendsto (fun r : ℝ ↦ h (Φ ((r : ℂ) * ζ))) (𝓝[<] (1 : ℝ)) (𝓝 w') :=
        tendsto_radial_comp_of_stolz_bound hh_inner.differentiableOn hh_inner.mapsTo
          hζ_sph hΦζ_sph (fun z hz ↦ (hΦ_maps_ball hz).1) hΦ_cont rfl (hstolz ζ ⟨hζ_r₀, hζ_sph⟩)
          hw'_rad
      have hw'_norm : ‖w'‖ = 1 := mem_unitCircleSet_iff.mp hw'_uc
      have hlog_tend : Tendsto (fun r : ℝ ↦ -Real.log ‖h (Φ ((r : ℂ) * ζ))‖)
          (𝓝[<] (1 : ℝ)) (𝓝 (-Real.log ‖w'‖)) :=
        ((Real.continuousAt_log (by rw [hw'_norm]; exact one_ne_zero)).tendsto.comp
          hcomp_rad.norm).neg
      simpa [u, hw'_norm, Real.log_one] using hlog_tend
    -- Apply `tendsto_ball_zero_of_ae_radial_zero` at EVERY `ζ ∈ ball 1 (r₁ / 2) ∩ sphere 0 1`!
    have hu_bdy : ∀ ζ ∈ ball (1 : ℂ) (r₁ / 2) ∩ sphere (0 : ℂ) 1,
        Tendsto u (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 0) := fun ζ ⟨hζ_half, hζ_sph⟩ ↦ by
      refine tendsto_ball_zero_of_ae_radial_zero hu_harm hu_bd hζ_sph (half_pos hr₁.1) ?_
      filter_upwards [hae_u_zero] with η hη ⟨hη_b, hη_uc⟩
      have hη_r₁ : η ∈ ball (1 : ℂ) r₁ := by
        rw [mem_ball]
        exact (dist_triangle η ζ 1).trans_lt (by linarith [mem_ball.mp hη_b, mem_ball.mp hζ_half])
      exact hη ⟨hη_r₁, hη_uc⟩
    -- Transfer `u → 0` back via `Ψ` to get `‖h y‖ → 1` on an open arc `ball ξ ρ₁ ∩ sphere 0 1`!
    have hΨ_cont_ξ : ContinuousAt Ψ ξ :=
      hΨ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))
    have hev_Ψ : ∀ᶠ y in 𝓝 ξ, Ψ y ∈ ball (1 : ℂ) (r₁ / 2) ∧ y ∈ ball ξ ρ₀ :=
      (hΨ_cont_ξ.tendsto.eventually (by
        rw [hΨ_ξ]; exact isOpen_ball.mem_nhds (mem_ball_self (half_pos hr₁.1)))).and
        (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))
    obtain ⟨ρ₁', hρ₁'_pos, hρ₁'_sub⟩ := Metric.eventually_nhds_iff.mp hev_Ψ
    let ρ₁ : ℝ := min ρ₁' (1 / 2)
    have hρ₁_pos : 0 < ρ₁ := lt_min hρ₁'_pos (by norm_num)
    have hρ₁_lt_1 : ρ₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hh_bdy : ∀ η ∈ ball ξ ρ₁ ∩ sphere (0 : ℂ) 1,
        Tendsto (fun y ↦ ‖h y‖) (𝓝[ball (0 : ℂ) 1] η) (𝓝 1) := fun η ⟨hη_ρ₁, hη_sph⟩ ↦ by
      obtain ⟨hΨη_half, hη_ρ₀⟩ := hρ₁'_sub ((mem_ball.mp hη_ρ₁).trans_le (min_le_left _ _))
      have hΨη_sph : Ψ η ∈ sphere (0 : ℂ) 1 := by
        -- `Ψ` is continuous at `η`, `Ψ(ball ξ ρ₀ ∩ ball 0 1) ⊆ ball 0 1`, so `‖Ψ η‖ ≤ 1`;
        -- if `‖Ψ η‖ < 1`, `Φ (Ψ η) ∈ ball 0 1` contradicts `Φ (Ψ y) = y → η ∈ sphere 0 1`.
        have hΨ_cont_η : ContinuousAt Ψ η :=
          hΨ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hη_ρ₀)
        have hpath : Tendsto (fun t : ℝ ↦ (t : ℂ) * η) (𝓝[<] (1 : ℝ)) (𝓝 η) := by
          have hp : Continuous fun t : ℝ ↦ (t : ℂ) * η := by fun_prop
          exact (hp.tendsto' 1 η (by simp)).mono_left nhdsWithin_le_nhds
        have hΨ_le : ‖Ψ η‖ ≤ 1 := by
          refine le_of_tendsto (hΨ_cont_η.norm.tendsto.comp hpath) ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
            hpath.eventually (isOpen_ball.mem_nhds hη_ρ₀)] with t ht htρ
          have htb : (t : ℂ) * η ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1.le,
              mem_sphere_zero_iff_norm.mp hη_sph, mul_one]; exact ht.2
          exact (mem_ball_zero_iff.mp (hΨ_maps_ball ⟨htρ, htb⟩)).le
        have hΨ_ge : 1 ≤ ‖Ψ η‖ := by
          by_contra hlt
          push Not at hlt
          have hΦ_at : ContinuousAt Φ (Ψ η) :=
            hΦ_diff_ball.continuousOn.continuousAt
              (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))
          have hlim1 : Tendsto (fun t : ℝ ↦ Φ (Ψ ((t : ℂ) * η))) (𝓝[<] (1 : ℝ)) (𝓝 (Φ (Ψ η))) :=
            hΦ_at.tendsto.comp (hΨ_cont_η.tendsto.comp hpath)
          have hlim2 : Tendsto (fun t : ℝ ↦ Φ (Ψ ((t : ℂ) * η))) (𝓝[<] (1 : ℝ)) (𝓝 η) := by
            refine hpath.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
              hpath.eventually (isOpen_ball.mem_nhds hη_ρ₀)] with t ht htρ
            have htb : (t : ℂ) * η ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1.le,
                mem_sphere_zero_iff_norm.mp hη_sph, mul_one]; exact ht.2
            exact (hΦ_Ψ _ ⟨htρ, htb⟩).symm
          have heq := tendsto_nhds_unique hlim1 hlim2
          have hlt1 : ‖Φ (Ψ η)‖ < 1 :=
            mem_ball_zero_iff.mp (hΦ_maps_ball (mem_ball_zero_iff.mpr hlt)).1
          rw [heq, mem_sphere_zero_iff_norm.mp hη_sph] at hlt1
          exact lt_irrefl 1 hlt1
        exact mem_sphere_zero_iff_norm.mpr (le_antisymm hΨ_le hΨ_ge)
      have hΨ_cont_η : ContinuousAt Ψ η :=
        hΨ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hη_ρ₀)
      have hΨ_within : Tendsto Ψ (𝓝[ball (0 : ℂ) 1] η) (𝓝[ball (0 : ℂ) 1] (Ψ η)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hΨ_cont_η.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hη_ρ₀), self_mem_nhdsWithin]
          with y hyρ hyb
        exact hΨ_maps_ball ⟨hyρ, hyb⟩
      have hu_lim : Tendsto (fun y ↦ u (Ψ y)) (𝓝[ball (0 : ℂ) 1] η) (𝓝 0) :=
        (hu_bdy (Ψ η) ⟨hΨη_half, hΨη_sph⟩).comp hΨ_within
      have hexp_lim : Tendsto (fun y ↦ Real.exp (-u (Ψ y))) (𝓝[ball (0 : ℂ) 1] η) (𝓝 1) := by
        have ht : Tendsto (fun y ↦ -u (Ψ y)) (𝓝[ball (0 : ℂ) 1] η) (𝓝 (0 : ℝ)) := by
          simpa using hu_lim.neg
        have hcomp :
            Tendsto (fun y ↦ Real.exp (-u (Ψ y))) (𝓝[ball (0 : ℂ) 1] η) (𝓝 (Real.exp 0)) :=
          (Real.continuous_exp.tendsto 0).comp ht
        simpa [Real.exp_zero] using hcomp
      refine hexp_lim.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hη_ρ₀), self_mem_nhdsWithin]
        with y hyρ hyb
      dsimp only [u]
      rw [neg_neg, hΦ_Ψ y ⟨hyρ, hyb⟩]
      have hpos : 0 < ‖h y‖ := by
        have hy_lens : y ∈ ball (0 : ℂ) 1 ∩ ball ξ δ := by
          have := hΦ_maps_ball (hΨ_maps_ball ⟨hyρ, hyb⟩)
          rwa [hΦ_Ψ y ⟨hyρ, hyb⟩] at this
        linarith [hh_lb y hy_lens]
      exact Real.exp_log hpos
    -- Apply circle-to-circle Schwarz reflection to `h`!
    obtain ⟨r', hr', H, hH_diff, hH_eq, hH_sph, _⟩ :=
      exists_holomorphic_extension_of_tendsto_norm_eq_one hξ ⟨hρ₁_pos, hρ₁_lt_1⟩
        (hh_inner.differentiableOn.mono inter_subset_right) hh_bdy
    -- Now `g = diskInvolMobius w ∘ h` extends holomorphically to a smaller ball around `ξ`
    -- via `G = diskInvolMobius w ∘ H` (since `‖H ξ‖ = 1` and `‖w‖ < 1`, so `1 - conj w * H ξ ≠ 0`)!
    have hHξ_norm : ‖H ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hH_sph ⟨mem_ball_self hr'.1, hξ⟩)
    have hden_cont : ContinuousAt (fun z ↦ 1 - starRingEnd ℂ w * H z) ξ :=
      continuousAt_const.sub (continuousAt_const.mul
        (hH_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr'.1))))
    have hden_ne : 1 - starRingEnd ℂ w * H ξ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have h1 : ‖starRingEnd ℂ w * H ξ‖ = 1 := by rw [← h, norm_one]
      rw [norm_mul, Complex.norm_conj, hHξ_norm, mul_one] at h1
      linarith
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp
      ((hden_cont.eventually_ne hden_ne).and (isOpen_ball.mem_nhds (mem_ball_self hr'.1)))
    have hG_diff : DifferentiableOn ℂ (fun z ↦ diskInvolMobius w (H z)) (ball ξ r₂) := fun z hz ↦ by
      obtain ⟨hne, hzr'⟩ := hr₂_sub (mem_ball.mp hz)
      have hH_at : DifferentiableAt ℂ H z := hH_diff.differentiableAt (isOpen_ball.mem_nhds hzr')
      exact (((differentiableAt_const w).sub hH_at).div
        ((differentiableAt_const (1 : ℂ)).sub (hH_at.const_mul (starRingEnd ℂ w)))
        hne).differentiableWithinAt
    have hG_eq : EqOn (fun z ↦ diskInvolMobius w (H z)) g (ball ξ r₂ ∩ ball (0 : ℂ) 1) :=
      fun z ⟨hzr₂, hzb⟩ ↦ by
        have hzr' : z ∈ ball ξ r' := (hr₂_sub (mem_ball.mp hzr₂)).2
        dsimp only
        rw [hH_eq ⟨hzr', hzb⟩]
        exact diskInvolMobius_invol hw_norm (mem_ball_zero_iff.mp (hg.mapsTo hzb)).le
    exact coe_notMem_innerSingularitySet_of_differentiableOn hξ hr₂_pos hG_diff hG_eq hsing
  · -- Converse direction: if `ξ` is NOT a singularity, `g` extends holomorphically to `ball ξ r`
    -- with `‖G ξ‖ = 1`, so `g(ball 0 1 ∩ ball ξ δ)` stays near `G ξ ∈ sphere 0 1` and misses `0`!
    intro hall
    by_contra hnot
    obtain ⟨r, hr_pos, G, hG_diff, hG_eq⟩ :=
      exists_differentiableOn_ball_of_notMem_innerSingularitySet hg.mapsTo hξ hnot
    have hG_cont : ContinuousAt G ξ :=
      hG_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
    -- Show `‖G ξ‖ = 1` using `hg.ae_radial_limit` (every `ball ξ δ` has positive circle measure).
    have hGξ_norm : ‖G ξ‖ = 1 := by
      have hdens : ∀ ε > 0, ∃ η ∈ ball ξ ε, ‖G η‖ = 1 := fun ε hε ↦ by
        let ρ : ℝ := min ε r
        have hρ : 0 < ρ := lt_min hε hr_pos
        have hpos : 0 < unitCircleMeasure (ball ξ ρ) :=
          unitCircleMeasure_ball_pos (by simpa [unitCircleSet_def] using hξ) hρ
        have hzero : unitCircleMeasure {η : ℂ | ¬ (∃ w ∈ unitCircleSet,
            Tendsto (fun t : ℝ ↦ g ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w))} = 0 :=
          ae_iff.mp hg.ae_radial_limit
        have hne : (ball ξ ρ ∩ unitCircleSet ∩ {η : ℂ | ∃ w ∈ unitCircleSet,
            Tendsto (fun t : ℝ ↦ g ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w)}).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hsub : ball ξ ρ ⊆ unitCircleSetᶜ ∪ {η : ℂ | ¬ (∃ w ∈ unitCircleSet,
              Tendsto (fun t : ℝ ↦ g ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w))} := fun η hη ↦ by
            by_cases hηs : η ∈ unitCircleSet
            · right; intro hex
              have hmem : η ∈ ball ξ ρ ∩ unitCircleSet ∩ {η : ℂ | ∃ w ∈ unitCircleSet,
                  Tendsto (fun t : ℝ ↦ g ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w)} :=
                ⟨⟨hη, hηs⟩, hex⟩
              rw [hempty] at hmem; exact hmem
            · exact Or.inl hηs
          have hnull1 : unitCircleMeasure unitCircleSetᶜ = 0 := ae_iff.mp ae_mem_unitCircleSet
          have hle := (measure_mono (μ := unitCircleMeasure) hsub).trans (measure_union_le _ _)
          rw [hnull1, hzero, zero_add] at hle
          exact hpos.ne' (le_antisymm hle bot_le)
        obtain ⟨η, ⟨hη_b, hηs⟩, ⟨w, hw_uc, hw_rad⟩⟩ := hne
        have hηr : η ∈ ball ξ r := (mem_ball.mp hη_b).trans_le (min_le_right _ _)
        have hηε : η ∈ ball ξ ε := (mem_ball.mp hη_b).trans_le (min_le_left _ _)
        have hG_at : ContinuousAt G η :=
          hG_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hηr)
        have hpath : Tendsto (fun t : ℝ ↦ (t : ℂ) * η) (𝓝[<] (1 : ℝ)) (𝓝 η) := by
          have hp : Continuous fun t : ℝ ↦ (t : ℂ) * η := by fun_prop
          exact (hp.tendsto' 1 η (by simp)).mono_left nhdsWithin_le_nhds
        have hG_rad : Tendsto (fun t : ℝ ↦ G ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 (G η)) :=
          hG_at.tendsto.comp hpath
        have hg_rad : Tendsto (fun t : ℝ ↦ G ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
          refine hw_rad.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
            hpath.eventually (isOpen_ball.mem_nhds hηr)] with t ht htr
          have htb : (t : ℂ) * η ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1.le,
              mem_unitCircleSet_iff.mp hηs, mul_one]; exact ht.2
          exact (hG_eq ⟨htr, htb⟩).symm
        exact ⟨η, hηε, by rw [tendsto_nhds_unique hG_rad hg_rad, mem_unitCircleSet_iff.mp hw_uc]⟩
      by_contra hne
      have hpos : 0 < |‖G ξ‖ - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨ε, hε, hε_sub⟩ := Metric.continuousAt_iff.mp hG_cont.norm (|‖G ξ‖ - 1| / 2)
        (half_pos hpos)
      obtain ⟨η, hηε, hη_norm⟩ := hdens ε hε
      have h1 := hε_sub hηε
      rw [Real.dist_eq, hη_norm, abs_sub_comm] at h1
      linarith
    obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.eventually_nhds_iff.mp
      (hG_cont.norm.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < ‖G ξ‖)))
    let δ : ℝ := min δ' r
    have hδ_pos : 0 < δ := lt_min hδ'_pos hr_pos
    have h0_mem : (0 : ℂ) ∈ closure (g '' (ball (0 : ℂ) 1 ∩ ball ξ δ)) := by
      rw [hall δ hδ_pos]; exact mem_closedBall_self zero_le_one
    obtain ⟨y, ⟨z, ⟨hzb, hzδ⟩, rfl⟩, hy_dist⟩ :=
      Metric.mem_closure_iff.mp h0_mem (1 / 2) (by norm_num)
    have hzr : z ∈ ball ξ r := (mem_ball.mp hzδ).trans_le (min_le_right _ _)
    have hzδ' : dist z ξ < δ' := (mem_ball.mp hzδ).trans_le (min_le_left _ _)
    have h1 : (1 / 2 : ℝ) < ‖G z‖ := hδ'_sub hzδ'
    rw [hG_eq ⟨hzr, hzb⟩] at h1
    rw [dist_zero_left] at hy_dist
    linarith

/-- Neighborhood-filter form of Garnett's singularity characterization: for an inner function `g`
and `ξ ∈ sphere 0 1`, `(ξ : OnePoint ℂ) ∈ innerSingularitySet g` if and only if
`closure (g '' (ball 0 1 ∩ N)) = closedBall 0 1` for every `N ∈ 𝓝 ξ`. -/
theorem IsInnerFunction.mem_innerSingularitySet_iff_forall_nhds_closure_image_eq {g : ℂ → ℂ}
    (hg : IsInnerFunction g) {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    (ξ : OnePoint ℂ) ∈ innerSingularitySet g ↔
      ∀ N ∈ 𝓝 ξ, closure (g '' (ball (0 : ℂ) 1 ∩ N)) = closedBall (0 : ℂ) 1 := by
  rw [hg.mem_innerSingularitySet_iff_forall_closure_image_eq hξ]
  constructor
  · intro hall N hN
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hN
    refine Subset.antisymm
      (closure_minimal (image_subset_iff.mpr fun z hz ↦ ball_subset_closedBall (hg.mapsTo hz.1))
        isClosed_closedBall) ?_
    rw [← hall δ hδ_pos]
    exact closure_mono (image_mono (inter_subset_inter_right _ hδ_sub))
  · intro hall δ hδ
    exact hall (ball ξ δ) (isOpen_ball.mem_nhds (mem_ball_self hδ))

end GarnettCharacterization

end Complex
