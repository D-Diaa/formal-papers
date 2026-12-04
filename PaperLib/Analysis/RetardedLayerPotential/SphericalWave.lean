module

public import PaperLib.Analysis.RetardedLayerPotential.OutgoingWaves
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Archimedes' Hat-Box Formula and Exact Spherical Retarded Single-Layer Potentials in `ℝ³`

Standard Lean axioms spherical-averaging identities and causal exterior wave solution verification
for
spatially uniform retarded single-layer potentials on Euclidean balls `ball y₀ a ⊂ ℝ³`.

## Main declarations

* `TauCeti.retardedSingleLayerPotential_ball_uniform`: Archimedes' hat-box evaluation of
  `retardedSingleLayerPotential (ball y₀ a) c (fun τ _ ↦ g₀ τ)` across `ℝ³ × ℝ`.
* `TauCeti.newtonianBoundaryIntegral_frontier_ball_three`: closed-form Newtonian potential of a
  sphere (`a` inside and on `closedBall y₀ a`, `a ^ 2 / ‖x - y₀‖` outside).
* `TauCeti.continuousOn_and_waveEq_retardedSingleLayerPotential_ball_uniform`:
  joint continuity on `(interior (ball y₀ a))ᶜ × ℝ` and classical exterior wave equation on
  `(closure (ball y₀ a))ᶜ` for any `C¹` temporal profile `g₀ : ℝ → ℝ`.
* `TauCeti.isCausalExteriorWaveSolution_retardedSingleLayerPotential_ball_uniform`: full causal
  classical exterior Dirichlet wave solution and retarded BIE verification on `ball y₀ a` for any
  causal `C¹` temporal profile `g₀ : ℝ → ℝ`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Archimedes' hat-box formula and causal exterior wave solution on `ball y₀ a` -/

section SphericalHatBox

private lemma setIntegral_unitSphere_three_eq_four_pi_mul_uniform
    (h : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ u in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h u ∂μHE[2] =
      (4 * Real.pi) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h u.1
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hmass : (volume : Measure E3).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
    have hm := Measure.toSphere_apply_univ (μ := (volume : Measure E3))
    rw [finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three] at hm
    simp only [Nat.cast_ofNat, one_pow, ENNReal.ofReal_one, one_mul] at hm
    rw [hm, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have h1 : (μHE[2] : Measure E3).restrict (sphere 0 1) =
      (volume : Measure E3).toSphere.map (↑) := by
    have hr := euclideanHausdorffMeasure_restrict_sphere (E := E3)
    rwa [finrank_euclideanSpace_fin] at hr
  have h2 : (volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) • TauCeti.Probability.uniformSphereMeasure E3 := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, hmass, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      one_smul]
  rw [h1, (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map, h2,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private lemma uniformSphereMeasure_radial_div_integral {a : ℝ} (ha : 0 < a)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) {G : ℝ → ℝ} (hG : Continuous G) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, G ‖z - a • u.1‖ / ‖z - a • u.1‖
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      (2 * a * ‖z‖)⁻¹ * ∫ s in |‖z‖ - a|..(‖z‖ + a), G s := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  set r : ℝ := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hle : |r - a| ≤ r + a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm_sq : ∀ u : sphere (0 : E3) 1, ‖z - a • u.1‖ ^ 2 = r ^ 2 + a ^ 2 - 2 * a * ⟪z, u.1⟫_ℝ :=
    fun u ↦ by
      have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ha.le, hu, mul_one]
      dsimp [r]; ring
  have hnorm_eq : ∀ u : sphere (0 : E3) 1,
      ‖z - a • u.1‖ = √(r ^ 2 + a ^ 2 - 2 * a * ⟪z, u.1⟫_ℝ) := fun u ↦ by
    rw [← hnorm_sq u, Real.sqrt_sq (norm_nonneg _)]
  let J : ℝ → ℝ := fun τ ↦ √(r ^ 2 + a ^ 2 - 2 * a * τ)
  let Q : ℝ → ℝ := fun s ↦ G s / s
  have hJ_meas : Measurable J := by fun_prop
  have hQ_meas : Measurable Q := hG.measurable.div measurable_id
  set σ := TauCeti.Probability.uniformSphereMeasure E3
  have hd : 2 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hmap_law : σ.map (fun u : sphere (0 : E3) 1 ↦ ⟪z, u.1⟫_ℝ) =
      (TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map (fun x ↦ r * (-1 + 2 * x)) := by
    have hcoord := TauCeti.Probability.map_inner_uniformSphereMeasure hd z
    have hdim : ((Module.finrank ℝ E3 : ℝ) - 1) / 2 = 1 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    rw [hdim, TauCeti.Probability.betaMeasure_one_one] at hcoord
    exact hcoord
  have hmeas1 : AEMeasurable (fun u : sphere (0 : E3) 1 ↦ ⟪z, u.1⟫_ℝ) σ :=
    (continuous_const.inner continuous_subtype_val).measurable.aemeasurable
  have hmeas2 : AEMeasurable (fun x : ℝ ↦ r * (-1 + 2 * x))
      (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) := by fun_prop
  have hstep1 : ∫ u : sphere (0 : E3) 1, G ‖z - a • u.1‖ / ‖z - a • u.1‖ ∂σ =
      ∫ x in (0 : ℝ)..1, Q (√((r + a) ^ 2 - 4 * a * r * x)) := by
    have hcongr_u : (fun u : sphere (0 : E3) 1 ↦ G ‖z - a • u.1‖ / ‖z - a • u.1‖) =
        fun u : sphere (0 : E3) 1 ↦ (Q ∘ J) ⟪z, u.1⟫_ℝ := by
      ext u; simp only [Function.comp_apply, Q, J, ← hnorm_eq u]
    rw [hcongr_u, ← integral_map hmeas1 (hQ_meas.comp hJ_meas).aestronglyMeasurable, hmap_law,
      integral_map hmeas2 (hQ_meas.comp hJ_meas).aestronglyMeasurable,
      TauCeti.Probability.integral_uniformMeasure zero_le_one]
    simp only [sub_zero, inv_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Function.comp_apply, J]
    congr 2; ring
  have hstep2 : ∫ x in (0 : ℝ)..1, Q (√((r + a) ^ 2 - 4 * a * r * x)) =
      (4 * a * r)⁻¹ * ∫ y in (r - a) ^ 2..(r + a) ^ 2, Q (√y) := by
    have hc_ne : (-4 * a * r : ℝ) ≠ 0 := by
      have : 0 < 4 * a * r := by positivity
      linarith
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun y ↦ Q (√y)) hc_ne ((r + a) ^ 2)
    have hfn : (∫ x in (0 : ℝ)..1, Q (√((r + a) ^ 2 - 4 * a * r * x))) =
        ∫ x in (0 : ℝ)..1, Q (√((-4 * a * r) * x + (r + a) ^ 2)) :=
      intervalIntegral.integral_congr fun x _ ↦ by congr 2; ring
    have ha_end : (-4 * a * r) * 0 + (r + a) ^ 2 = (r + a) ^ 2 := by ring
    have hb_end : (-4 * a * r) * 1 + (r + a) ^ 2 = (r - a) ^ 2 := by ring
    rw [hfn, hcomp, ha_end, hb_end, smul_eq_mul,
      intervalIntegral.integral_symm ((r - a) ^ 2) ((r + a) ^ 2)]
    ring
  have hstep3 : ∫ s in |r - a|..(r + a), G s =
      (2 : ℝ)⁻¹ * ∫ y in (r - a) ^ 2..(r + a) ^ 2, Q (√y) := by
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := |r - a|) (b := r + a) (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s)
      (g := fun y : ℝ ↦ Q (√y))
      (by fun_prop)
      (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      (fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_le_of_lt (abs_nonneg _) ((min_eq_left hle) ▸ hs.1)
        positivity)
    rw [sq_abs] at hsub
    have hcongr_s : ∫ s in |r - a|..(r + a), ((fun y : ℝ ↦ Q (√y)) ∘ fun s : ℝ ↦ s ^ 2) s *
        (2 * s) = 2 * ∫ s in |r - a|..(r + a), G s := by
      rw [← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      have hae : Ioo (|r - a|) (r + a) =ᵐ[volume] Ioc (|r - a|) (r + a) := Ioo_ae_eq_Ioc
      rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_of_le_of_lt (abs_nonneg _) hs.1
      simp only [Function.comp_apply, Real.sqrt_sq hs_pos.le, Q]
      field_simp [hs_pos.ne']
    rw [hcongr_s] at hsub
    linarith
  rw [hstep1, hstep2,
    show ∫ y in (r - a) ^ 2..(r + a) ^ 2, Q (√y) = 2 * ∫ s in |r - a|..(r + a), G s by
      linarith [hstep3]]
  field_simp [ha.ne', hr.ne']
  ring

/-- **Archimedes' hat-box evaluation of the retarded single-layer potential on a sphere.**
For a spatially uniform continuous temporal density `g₀ : ℝ → ℝ` on `ball y₀ a ⊂ ℝ³` (`a > 0`),
the retarded single-layer potential `retardedSingleLayerPotential (ball y₀ a) c` evaluated at
`(x, t)` equals `a * g₀ (t - c⁻¹ * a)` at the center `x = y₀`, and equals the exact hat-box
average `(a / (2 * ‖x - y₀‖)) * ∫ s in |‖x - y₀‖ - a|..(‖x - y₀‖ + a), g₀ (t - c⁻¹ * s)` for
every `x ≠ y₀` (both on `frontier (ball y₀ a)` and throughout `(closure (ball y₀ a))ᶜ`). -/
theorem retardedSingleLayerPotential_ball_uniform {c a : ℝ} (ha : 0 < a)
    (y₀ : EuclideanSpace ℝ (Fin 3)) {g₀ : ℝ → ℝ} (hg₀ : Continuous g₀)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    retardedSingleLayerPotential (ball y₀ a) c (fun τ _ ↦ g₀ τ) x t =
      if x = y₀ then a * g₀ (t - c⁻¹ * a)
      else (a / (2 * ‖x - y₀‖)) *
        ∫ s in |‖x - y₀‖ - a|..(‖x - y₀‖ + a), g₀ (t - c⁻¹ * s) := by
  rw [retardedSingleLayerPotential_def, frontier_ball y₀ ha.ne',
    setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 y₀ ha, smul_eq_mul,
    setIntegral_unitSphere_three_eq_four_pi_mul_uniform]
  split_ifs with hxy
  · rw [hxy]
    have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g₀ (t - c⁻¹ * ‖y₀ - (y₀ + a • u.1)‖) / (4 * Real.pi * ‖y₀ - (y₀ + a • u.1)‖) =
          g₀ (t - c⁻¹ * a) / (4 * Real.pi * a) := fun u ↦ by
      have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hn : ‖y₀ - (y₀ + a • u.1)‖ = a := by
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ha.le, hu, mul_one]
      rw [hn]
    simp_rw [hconst]
    rw [integral_const]
    have hprob : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real univ =
        1 := by
      have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
      simp [Measure.real]
    rw [hprob, one_smul]
    field_simp [ha.ne', Real.pi_ne_zero]
  · set z : EuclideanSpace ℝ (Fin 3) := x - y₀
    have hz : z ≠ 0 := sub_ne_zero.mpr hxy
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let G : ℝ → ℝ := fun s ↦ g₀ (t - c⁻¹ * s)
    have hG_cont : Continuous G := by fun_prop
    have hcongr_u : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g₀ (t - c⁻¹ * ‖x - (y₀ + a • u.1)‖) / (4 * Real.pi * ‖x - (y₀ + a • u.1)‖) =
          (4 * Real.pi)⁻¹ * (G ‖z - a • u.1‖ / ‖z - a • u.1‖) := fun u ↦ by
      have hvec : x - (y₀ + a • u.1) = z - a • u.1 := by dsimp [z]; abel
      dsimp [G]
      rw [hvec, div_eq_mul_inv, mul_inv]
      ring
    simp_rw [hcongr_u]
    rw [integral_const_mul, uniformSphereMeasure_radial_div_integral ha hz hG_cont]
    dsimp [G]
    field_simp [ha.ne', hr.ne', Real.pi_ne_zero]

/-- **Newtonian single-layer potential on a sphere.**
For `ball y₀ a ⊂ ℝ³` (`a > 0`), `newtonianBoundaryIntegral (frontier (ball y₀ a)) x` equals `a` on
`closedBall y₀ a` (inside and on the sphere) and `a ^ 2 / ‖x - y₀‖` outside `closedBall y₀ a`. -/
theorem newtonianBoundaryIntegral_frontier_ball_three (y₀ : EuclideanSpace ℝ (Fin 3))
    {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianBoundaryIntegral (frontier (ball y₀ a)) x =
      if ‖x - y₀‖ ≤ a then a else a ^ 2 / ‖x - y₀‖ := by
  have heq : newtonianBoundaryIntegral (frontier (ball y₀ a)) x =
      retardedSingleLayerPotential (ball y₀ a) 1 (fun _ _ ↦ 1) x 0 := by
    simp [newtonianBoundaryIntegral_def, retardedSingleLayerPotential_def]
  rw [heq, retardedSingleLayerPotential_ball_uniform ha y₀ continuous_const x 0]
  split_ifs with hxy hle hle
  · simp
  · exfalso; exact hle (by simp [hxy, ha.le])
  · simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hpos : 0 < ‖x - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [abs_of_nonpos (by linarith)]
    field_simp [hpos.ne']
    ring
  · simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [not_le] at hle
    have hpos : 0 < ‖x - y₀‖ := ha.trans hle
    rw [abs_of_pos (by linarith)]
    field_simp [hpos.ne']
    ring

private lemma contDiff_two_spherical_profile {c a : ℝ} (hc : 0 < c)
    {g₀ : ℝ → ℝ} (hg₀ : ContDiff ℝ 1 g₀) :
    ContDiff ℝ 2 (fun τ ↦ 2 * Real.pi * a * ∫ s in -a..a, g₀ (τ - c⁻¹ * s)) := by
  let G : ℝ → ℝ := fun x ↦ ∫ σ in (0 : ℝ)..x, g₀ σ
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (g₀ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg₀.continuous.intervalIntegrable (μ := volume) 0 x)
      (hg₀.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hg₀.continuous.continuousAt
  have hG_diff : Differentiable ℝ G := fun x ↦ (hG_deriv x).differentiableAt
  have hderiv_G : deriv G = g₀ := funext fun x ↦ (hG_deriv x).deriv
  have hG_cd2 : ContDiff ℝ (1 + 1) G :=
    contDiff_succ_iff_deriv.mpr ⟨hG_diff, by simp, hderiv_G ▸ hg₀⟩
  have hF_eq : (fun τ ↦ 2 * Real.pi * a * ∫ s in -a..a, g₀ (τ - c⁻¹ * s)) =
      fun τ ↦ (2 * Real.pi * a * c) * (G (τ + c⁻¹ * a) - G (τ - c⁻¹ * a)) := by
    ext τ
    have hc_ne : (-c⁻¹ : ℝ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hc.ne')
    have hfn : (∫ s in -a..a, g₀ (τ - c⁻¹ * s)) = ∫ s in -a..a, g₀ ((-c⁻¹) * s + τ) :=
      intervalIntegral.integral_congr fun s _ ↦ by congr 1; ring
    have hcomp := intervalIntegral.integral_comp_mul_add (a := -a) (b := a) (f := g₀) hc_ne τ
    have ha_end : (-c⁻¹) * (-a) + τ = τ + c⁻¹ * a := by ring
    have hb_end : (-c⁻¹) * a + τ = τ - c⁻¹ * a := by ring
    have hsplit := intervalIntegral.integral_interval_sub_left
      (a := (0 : ℝ)) (b := τ + c⁻¹ * a) (c := τ - c⁻¹ * a)
      (hg₀.continuous.intervalIntegrable (μ := volume) _ _)
      (hg₀.continuous.intervalIntegrable (μ := volume) _ _)
    rw [hfn, hcomp, ha_end, hb_end, smul_eq_mul, inv_neg, inv_inv,
      intervalIntegral.integral_symm (τ - c⁻¹ * a) (τ + c⁻¹ * a)]
    dsimp [G]
    rw [← hsplit]
    ring
  rw [hF_eq]
  change ContDiff ℝ (1 + 1) _
  exact contDiff_const.mul
    ((hG_cd2.comp (contDiff_id.add contDiff_const)).sub
      (hG_cd2.comp (contDiff_id.sub contDiff_const)))

private lemma retardedSingleLayerPotential_ball_uniform_eq_outgoingSphericalWave
    {c a : ℝ} (ha : 0 < a) (y₀ : EuclideanSpace ℝ (Fin 3))
    {g₀ : ℝ → ℝ} (hg₀ : Continuous g₀)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (ball y₀ a)ᶜ) (t : ℝ) :
    retardedSingleLayerPotential (ball y₀ a) c (fun τ _ ↦ g₀ τ) x t =
      outgoingSphericalWave c y₀
        (fun τ ↦ 2 * Real.pi * a * ∫ s in -a..a, g₀ (τ - c⁻¹ * s)) x t := by
  have hxa : a ≤ ‖x - y₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hx
  have hxy : x ≠ y₀ := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le ha hxa))
  have hr_pos : 0 < ‖x - y₀‖ := lt_of_lt_of_le ha hxa
  rw [retardedSingleLayerPotential_ball_uniform ha y₀ hg₀ x t]
  simp only [hxy, ↓reduceIte]
  rw [abs_of_nonneg (sub_nonneg.mpr hxa), outgoingSphericalWave_def]
  have hshift : (∫ s in -a..a, g₀ (t - c⁻¹ * ‖x - y₀‖ - c⁻¹ * s)) =
      ∫ s in (‖x - y₀‖ - a)..(‖x - y₀‖ + a), g₀ (t - c⁻¹ * s) := by
    have h1 := intervalIntegral.integral_comp_add_right
      (a := -a) (b := a) (f := fun s ↦ g₀ (t - c⁻¹ * s)) ‖x - y₀‖
    have h2 : (∫ s in -a..a, g₀ (t - c⁻¹ * ‖x - y₀‖ - c⁻¹ * s)) =
        ∫ s in -a..a, g₀ (t - c⁻¹ * (s + ‖x - y₀‖)) :=
      intervalIntegral.integral_congr fun s _ ↦ by congr 1; ring
    rw [h2, h1, show -a + ‖x - y₀‖ = ‖x - y₀‖ - a by ring, add_comm a ‖x - y₀‖]
  rw [← hshift]
  field_simp [hr_pos.ne', Real.pi_ne_zero]
  ring

/-- For any `C¹` temporal profile `g₀ : ℝ → ℝ` on `ball y₀ a ⊂ ℝ³` (`a > 0`, `c > 0`),
`u = retardedSingleLayerPotential (ball y₀ a) c (fun τ _ ↦ g₀ τ)` is jointly continuous on
`(interior (ball y₀ a))ᶜ × ℝ` and solves the classical homogeneous exterior wave equation
`SatisfiesClassicalWaveEq c u (closure (ball y₀ a))ᶜ`. -/
theorem continuousOn_and_waveEq_retardedSingleLayerPotential_ball_uniform
    {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (y₀ : EuclideanSpace ℝ (Fin 3))
    {g₀ : ℝ → ℝ} (hg₀ : ContDiff ℝ 1 g₀) :
    let u := retardedSingleLayerPotential (ball y₀ a) c (fun τ _ ↦ g₀ τ)
    ContinuousOn (Function.uncurry u) ((interior (ball y₀ a))ᶜ ×ˢ univ) ∧
      SatisfiesClassicalWaveEq c u (closure (ball y₀ a))ᶜ := by
  intro u
  let F : ℝ → ℝ := fun τ ↦ 2 * Real.pi * a * ∫ s in -a..a, g₀ (τ - c⁻¹ * s)
  have hF_cd : ContDiff ℝ 2 F := contDiff_two_spherical_profile hc hg₀
  have hu_eq : ∀ x ∈ (ball y₀ a)ᶜ, ∀ t : ℝ, u x t = outgoingSphericalWave c y₀ F x t :=
    fun x hx t ↦ retardedSingleLayerPotential_ball_uniform_eq_outgoingSphericalWave ha y₀
      hg₀.continuous hx t
  have hw := satisfiesClassicalWaveEq_outgoingSphericalWave hc y₀ hF_cd
  have hcompl_sub : (ball y₀ a)ᶜ ⊆ {y₀}ᶜ := fun x hx hEq ↦
    hx (by rw [hEq]; exact mem_ball_self ha)
  have hw_ext : SatisfiesClassicalWaveEq c (outgoingSphericalWave c y₀ F) (closure (ball y₀ a))ᶜ :=
    hw.mono fun x hx ↦ hcompl_sub fun hmem ↦ hx (subset_closure hmem)
  refine ⟨?_, ?_⟩
  · rw [isOpen_ball.interior_eq]
    have hcont_w : ContinuousOn (Function.uncurry (outgoingSphericalWave c y₀ F))
        ((ball y₀ a)ᶜ ×ˢ univ) :=
      ((satisfiesClassicalWaveEq_iff.mp hw).2.1.mono (prod_mono_left hcompl_sub)).continuousOn
    exact hcont_w.congr fun p hp ↦ hu_eq p.1 hp.1 p.2
  · rw [satisfiesClassicalWaveEq_iff] at hw_ext ⊢
    have hopen_ext : IsOpen (closure (ball y₀ a))ᶜ := isClosed_closure.isOpen_compl
    have heq_on : EqOn (Function.uncurry u) (Function.uncurry (outgoingSphericalWave c y₀ F))
        ((closure (ball y₀ a))ᶜ ×ˢ univ) := fun p hp ↦
      hu_eq p.1 (fun hm ↦ hp.1 (subset_closure hm)) p.2
    refine ⟨hc, hw_ext.2.1.congr heq_on, fun x hx t ↦ ?_⟩
    have heq_x : EqOn (fun y ↦ u y t) (fun y ↦ outgoingSphericalWave c y₀ F y t)
        (closure (ball y₀ a))ᶜ := fun y hy ↦ hu_eq y (fun hm ↦ hy (subset_closure hm)) t
    have heq_t : u x = outgoingSphericalWave c y₀ F x :=
      funext fun s ↦ hu_eq x (fun hm ↦ hx (subset_closure hm)) s
    have hcongr_lap : Δ (fun y ↦ u y t) x = Δ (fun y ↦ outgoingSphericalWave c y₀ F y t) x :=
      (laplacian_congr_nhds (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(closure (ball y₀ a))ᶜ, hopen_ext.mem_nhds hx, heq_x⟩)).self_of_nhds
    rw [acousticWaveOp_def, heq_t, hcongr_lap, ← acousticWaveOp_def]
    exact hw_ext.2.2 x hx t

private lemma fderiv_and_deriv_outgoingSphericalWave_zero_early
    {c a t₀ : ℝ} (hc : 0 < c) (ha : 0 < a) (y₀ : EuclideanSpace ℝ (Fin 3))
    {g₀ : ℝ → ℝ} (hsupp : ∀ τ ≤ t₀, g₀ τ = 0)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp1 : p.1 ∈ (closure (ball y₀ a))ᶜ) (hp2 : p.2 < t₀ - 1) :
    let F : ℝ → ℝ := fun τ ↦ 2 * Real.pi * a * ∫ s in -a..a, g₀ (τ - c⁻¹ * s)
    let w := outgoingSphericalWave c y₀ F
    fderiv ℝ (fun y ↦ w y p.2) p.1 = 0 ∧ deriv (w p.1) p.2 = 0 := by
  intro F w
  let E3 := EuclideanSpace ℝ (Fin 3)
  let U : Set (E3 × ℝ) := (closure (ball y₀ a))ᶜ ×ˢ Iio t₀
  have hopen_ext : IsOpen (closure (ball y₀ a))ᶜ := isClosed_closure.isOpen_compl
  have hp2_lt : p.2 ∈ Iio t₀ := show p.2 < t₀ by linarith
  have hU_zero : ∀ q : E3 × ℝ, q ∈ U → w q.1 q.2 = 0 := fun q hq ↦ by
    dsimp only [w]
    rw [outgoingSphericalWave_def]
    have hqa : a ≤ ‖q.1 - y₀‖ := by
      have hnot : q.1 ∉ ball y₀ a := fun hm ↦ hq.1 (subset_closure hm)
      simpa [mem_ball, dist_eq_norm, not_lt] using hnot
    have hFq0 : F (q.2 - c⁻¹ * ‖q.1 - y₀‖) = 0 := by
      dsimp [F]
      have hint0 : ∫ s in -a..a, g₀ (q.2 - c⁻¹ * ‖q.1 - y₀‖ - c⁻¹ * s) = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hsupp _ ?_
        have hsum : 0 ≤ ‖q.1 - y₀‖ + s := by linarith [hs.1]
        have hprod : 0 ≤ c⁻¹ * (‖q.1 - y₀‖ + s) := mul_nonneg (inv_nonneg.mpr hc.le) hsum
        have hqt : q.2 < t₀ := hq.2
        linarith
      rw [hint0, mul_zero]
    rw [hFq0, zero_div]
  have hev_x : (fun y ↦ w y p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(closure (ball y₀ a))ᶜ, hopen_ext.mem_nhds hp1,
        fun y hy ↦ hU_zero (y, p.2) ⟨hy, hp2_lt⟩⟩
  have hev_t : w p.1 =ᶠ[𝓝 p.2] fun _ ↦ 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Iio t₀, isOpen_Iio.mem_nhds hp2_lt, fun s hs ↦ hU_zero (p.1, s) ⟨hp1, hs⟩⟩
  exact ⟨by rw [hev_x.fderiv_eq]; simp, by rw [hev_t.deriv_eq]; simp⟩

private lemma memLp_retardedSingleLayerPotential_ball_uniform_cylinder
    {c a t₀ R T : ℝ} (hc : 0 < c) (ha : 0 < a) (y₀ : EuclideanSpace ℝ (Fin 3))
    {g₀ : ℝ → ℝ} (hg₀ : ContDiff ℝ 1 g₀) (hsupp : ∀ τ ≤ t₀, g₀ τ = 0) :
    let u := retardedSingleLayerPotential (ball y₀ a) c (fun τ _ ↦ g₀ τ)
    let S_RT : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := (ball 0 R \ closure (ball y₀ a)) ×ˢ Iic T
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1) 2
        (volume.restrict S_RT) ∧
      MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (u p.1) p.2) 2
        (volume.restrict S_RT) := by
  intro u S_RT
  let E3 := EuclideanSpace ℝ (Fin 3)
  let F : ℝ → ℝ := fun τ ↦ 2 * Real.pi * a * ∫ s in -a..a, g₀ (τ - c⁻¹ * s)
  let w := outgoingSphericalWave c y₀ F
  have hu_eq : ∀ x ∈ (ball y₀ a)ᶜ, ∀ t : ℝ, u x t = w x t :=
    fun x hx t ↦ retardedSingleLayerPotential_ball_uniform_eq_outgoingSphericalWave ha y₀
      hg₀.continuous hx t
  have hw_cd2 : ContDiffOn ℝ 2 (Function.uncurry w) ({y₀}ᶜ ×ˢ univ) :=
    (satisfiesClassicalWaveEq_iff.mp
      (satisfiesClassicalWaveEq_outgoingSphericalWave hc y₀
        (contDiff_two_spherical_profile hc hg₀))).2.1
  let K_RT : Set (E3 × ℝ) := (closedBall 0 R \ ball y₀ a) ×ˢ Icc (t₀ - 1) T
  have hK_compact : IsCompact K_RT :=
    ((isCompact_closedBall (0 : E3) R).diff isOpen_ball).prod isCompact_Icc
  have hK_sub : K_RT ⊆ {y₀}ᶜ ×ˢ univ := fun p hp ↦
    ⟨fun hEq ↦ hp.1.2 (by rw [hEq]; exact mem_ball_self ha), trivial⟩
  have hopen_ext : IsOpen (closure (ball y₀ a))ᶜ := isClosed_closure.isOpen_compl
  have hK_vol : volume K_RT < ⊤ := hK_compact.measure_lt_top
  have hD_open : ContinuousOn (fun p : E3 × ℝ ↦ fderiv ℝ (Function.uncurry w) p)
      ({y₀}ᶜ ×ˢ univ) :=
    hw_cd2.continuousOn_fderiv_of_isOpen (isOpen_compl_singleton.prod isOpen_univ) one_le_two
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hD_open.mono hK_sub)
  let M₀ : ℝ := max 0 M
  have hmeas_S_RT : MeasurableSet S_RT :=
    (isOpen_ball.measurableSet.diff isClosed_closure.measurableSet).prod measurableSet_Iic
  have hsub_ind : ∀ p ∈ S_RT, p ∉ K_RT → p.2 < t₀ - 1 := by
    intro p hp hnotK
    by_contra hge
    rw [not_lt] at hge
    exact hnotK ⟨⟨ball_subset_closedBall hp.1.1, fun hm ↦ hp.1.2 (subset_closure hm)⟩,
      hge, hp.2⟩
  have heq_fderiv_u : ∀ p ∈ S_RT,
      fderiv ℝ (fun y ↦ u y p.2) p.1 = fderiv ℝ (fun y ↦ w y p.2) p.1 := fun p hp ↦
    (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(closure (ball y₀ a))ᶜ, hopen_ext.mem_nhds hp.1.2,
        fun y hy ↦ hu_eq y (fun hm ↦ hy (subset_closure hm)) p.2⟩).fderiv_eq
  have heq_deriv_u : ∀ p ∈ S_RT, deriv (u p.1) p.2 = deriv (w p.1) p.2 := fun p hp ↦ by
    rw [show u p.1 = w p.1 from funext fun s ↦ hu_eq p.1 (fun hm ↦ hp.1.2 (subset_closure hm)) s]
  have hbound_x : ∀ p ∈ S_RT,
      ‖fderiv ℝ (fun y ↦ u y p.2) p.1‖ ≤ K_RT.indicator (fun _ ↦ M₀) p := fun p hp ↦ by
    rw [heq_fderiv_u p hp]
    by_cases hpK : p ∈ K_RT
    · rw [indicator_of_mem hpK]
      have hdiff_p : DifferentiableAt ℝ (Function.uncurry w) p :=
        ((hw_cd2.contDiffAt ((isOpen_compl_singleton.prod isOpen_univ).mem_nhds (hK_sub hpK)))
          |>.differentiableAt (by norm_num))
      have hcomp_x : (fun y ↦ w y p.2) = Function.uncurry w ∘ fun y ↦ (y, p.2) := rfl
      have hfd_x : fderiv ℝ (fun y ↦ w y p.2) p.1 =
          (fderiv ℝ (Function.uncurry w) p).comp (ContinuousLinearMap.inl ℝ _ _) := by
        rw [hcomp_x]
        exact (hdiff_p.hasFDerivAt.comp p.1
          ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv
      rw [hfd_x]
      calc ‖(fderiv ℝ (Function.uncurry w) p).comp (ContinuousLinearMap.inl ℝ _ _)‖
          ≤ ‖fderiv ℝ (Function.uncurry w) p‖ * ‖ContinuousLinearMap.inl ℝ E3 ℝ‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (Function.uncurry w) p‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ _ _) (norm_nonneg _)
        _ ≤ M₀ := by linarith [(hM p hpK).trans (le_max_right 0 M)]
    · rw [indicator_of_notMem hpK,
        (fderiv_and_deriv_outgoingSphericalWave_zero_early hc ha y₀ hsupp hp.1.2
          (hsub_ind p hp hpK)).1, norm_zero]
  have hbound_t : ∀ p ∈ S_RT,
      ‖deriv (u p.1) p.2‖ ≤ K_RT.indicator (fun _ ↦ M₀) p := fun p hp ↦ by
    rw [heq_deriv_u p hp]
    by_cases hpK : p ∈ K_RT
    · rw [indicator_of_mem hpK]
      have hdiff_p : DifferentiableAt ℝ (Function.uncurry w) p :=
        ((hw_cd2.contDiffAt ((isOpen_compl_singleton.prod isOpen_univ).mem_nhds (hK_sub hpK)))
          |>.differentiableAt (by norm_num))
      have hcomp_t : w p.1 = Function.uncurry w ∘ fun s ↦ (p.1, s) := rfl
      have hslice_t : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 := by
        simpa using ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).hasDerivAt
      have hd_t : deriv (w p.1) p.2 = fderiv ℝ (Function.uncurry w) p (0, 1) := by
        rw [hcomp_t]
        exact (hdiff_p.hasFDerivAt.comp_hasDerivAt p.2 hslice_t).deriv
      rw [hd_t]
      calc ‖fderiv ℝ (Function.uncurry w) p (0, 1)‖
          ≤ ‖fderiv ℝ (Function.uncurry w) p‖ * ‖((0 : E3), (1 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (Function.uncurry w) p‖ * 1 := by simp
        _ ≤ M₀ := by linarith [(hM p hpK).trans (le_max_right 0 M)]
    · rw [indicator_of_notMem hpK,
        (fderiv_and_deriv_outgoingSphericalWave_zero_early hc ha y₀ hsupp hp.1.2
          (hsub_ind p hp hpK)).2, norm_zero]
  have hD_cont_S : ContinuousOn (fun p : E3 × ℝ ↦ fderiv ℝ (Function.uncurry w) p) S_RT :=
    hD_open.mono fun p hp ↦
      ⟨fun hEq ↦ hp.1.2 (subset_closure (by rw [hEq]; exact mem_ball_self ha)), trivial⟩
  have haesm_x : AEStronglyMeasurable
      (fun p : E3 × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1) (volume.restrict S_RT) := by
    let clmInl : ((E3 × ℝ) →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E3 (E3 × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E3 ℝ)
    refine (clmInl.continuous.comp_continuousOn hD_cont_S).aestronglyMeasurable hmeas_S_RT
      |>.congr ?_
    filter_upwards [ae_restrict_mem hmeas_S_RT] with p hp
    rw [heq_fderiv_u p hp]
    have hdiff_p : DifferentiableAt ℝ (Function.uncurry w) p :=
      (hw_cd2.contDiffAt ((isOpen_compl_singleton.prod isOpen_univ).mem_nhds
        ⟨fun hEq ↦ hp.1.2 (subset_closure (by rw [hEq]; exact mem_ball_self ha)), trivial⟩))
        |>.differentiableAt (by norm_num)
    have hcomp_x : (fun y ↦ w y p.2) = Function.uncurry w ∘ fun y ↦ (y, p.2) := rfl
    have hfd_x : fderiv ℝ (fun y ↦ w y p.2) p.1 =
        (fderiv ℝ (Function.uncurry w) p).comp (ContinuousLinearMap.inl ℝ _ _) := by
      rw [hcomp_x]
      exact (hdiff_p.hasFDerivAt.comp p.1
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv
    exact hfd_x.symm
  have haesm_t : AEStronglyMeasurable
      (fun p : E3 × ℝ ↦ deriv (u p.1) p.2) (volume.restrict S_RT) := by
    let clmEval : ((E3 × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : E3), (1 : ℝ))
    refine (clmEval.continuous.comp_continuousOn hD_cont_S).aestronglyMeasurable hmeas_S_RT
      |>.congr ?_
    filter_upwards [ae_restrict_mem hmeas_S_RT] with p hp
    rw [heq_deriv_u p hp]
    have hdiff_p : DifferentiableAt ℝ (Function.uncurry w) p :=
      (hw_cd2.contDiffAt ((isOpen_compl_singleton.prod isOpen_univ).mem_nhds
        ⟨fun hEq ↦ hp.1.2 (subset_closure (by rw [hEq]; exact mem_ball_self ha)), trivial⟩))
        |>.differentiableAt (by norm_num)
    have hcomp_t : w p.1 = Function.uncurry w ∘ fun s ↦ (p.1, s) := rfl
    have hslice_t : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 := by
      simpa using ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).hasDerivAt
    have hd_t : deriv (w p.1) p.2 = fderiv ℝ (Function.uncurry w) p (0, 1) := by
      rw [hcomp_t]
      exact (hdiff_p.hasFDerivAt.comp_hasDerivAt p.2 hslice_t).deriv
    simp [clmEval, hd_t]
  have hmem_ind : MemLp (K_RT.indicator fun _ ↦ M₀) 2 (volume.restrict S_RT) :=
    (memLp_indicator_const 2 hK_compact.isClosed.measurableSet.nullMeasurableSet M₀
      (Or.inr hK_vol.ne)).restrict S_RT
  exact ⟨hmem_ind.mono' haesm_x
      ((ae_restrict_iff' hmeas_S_RT).mpr (Eventually.of_forall hbound_x)),
    hmem_ind.mono' haesm_t
      ((ae_restrict_iff' hmeas_S_RT).mpr (Eventually.of_forall hbound_t))⟩

/-- **Causal exterior wave solution produced by `retardedSingleLayerPotential` on a sphere.**
On `ball y₀ a ⊂ ℝ³` (`a > 0`, `c > 0`), for any `C¹` temporal density `g₀ : ℝ → ℝ` vanishing for
`τ ≤ t₀`, `u = retardedSingleLayerPotential (ball y₀ a) c (fun τ _ ↦ g₀ τ)` satisfies both
`SolvesRetardedSingleLayerBIE (ball y₀ a) c (fun τ _ ↦ g₀ τ) (-u)` and
`IsCausalExteriorWaveSolution (ball y₀ a) c (-u) u`. -/
theorem isCausalExteriorWaveSolution_retardedSingleLayerPotential_ball_uniform
    {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (y₀ : EuclideanSpace ℝ (Fin 3))
    {g₀ : ℝ → ℝ} (hg₀ : ContDiff ℝ 1 g₀) {t₀ : ℝ} (hsupp : ∀ τ ≤ t₀, g₀ τ = 0) :
    let u := retardedSingleLayerPotential (ball y₀ a) c (fun τ _ ↦ g₀ τ)
    SolvesRetardedSingleLayerBIE (ball y₀ a) c (fun τ _ ↦ g₀ τ) (-u) ∧
      IsCausalExteriorWaveSolution (ball y₀ a) c (-u) u := by
  intro u
  have hbie : SolvesRetardedSingleLayerBIE (ball y₀ a) c (fun τ _ ↦ g₀ τ) (-u) := by
    rw [solvesRetardedSingleLayerBIE_iff]
    intro x _ t
    simp [u]
  refine ⟨hbie, ?_⟩
  have hbase :=
    continuousOn_and_waveEq_retardedSingleLayerPotential_ball_uniform hc ha y₀ hg₀
  let F : ℝ → ℝ := fun τ ↦ 2 * Real.pi * a * ∫ s in -a..a, g₀ (τ - c⁻¹ * s)
  have hu_eq : ∀ x ∈ (ball y₀ a)ᶜ, ∀ t : ℝ, u x t = outgoingSphericalWave c y₀ F x t :=
    fun x hx t ↦ retardedSingleLayerPotential_ball_uniform_eq_outgoingSphericalWave ha y₀
      hg₀.continuous hx t
  rw [isCausalExteriorWaveSolution_iff]
  refine ⟨hbase.1, hbase.2, fun x _ t ↦ by simp, ?_, fun R _ T ↦
    memLp_retardedSingleLayerPotential_ball_uniform_cylinder hc ha y₀ hg₀ hsupp⟩
  refine ⟨t₀, fun x hx t ht ↦ ?_⟩
  rw [isOpen_ball.interior_eq] at hx
  rw [hu_eq x hx t, outgoingSphericalWave_def]
  have hxa : a ≤ ‖x - y₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hx
  have hF0 : F (t - c⁻¹ * ‖x - y₀‖) = 0 := by
    dsimp [F]
    have hint0 : ∫ s in -a..a, g₀ (t - c⁻¹ * ‖x - y₀‖ - c⁻¹ * s) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hsupp _ ?_
      have hsum : 0 ≤ ‖x - y₀‖ + s := by linarith [hs.1]
      have hprod : 0 ≤ c⁻¹ * (‖x - y₀‖ + s) := mul_nonneg (inv_nonneg.mpr hc.le) hsum
      linarith
    rw [hint0, mul_zero]
  rw [hF0, zero_div]

end SphericalHatBox

end TauCeti

end
