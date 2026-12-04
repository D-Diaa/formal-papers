module

public import PaperLib.Analysis.InnerProductSpace.CowenDouglas
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Cowen–Douglas Curvature, Holomorphic Spanning Sections, and Bidisk Modulus Rigidity

Holomorphic norm polarization, bidisk modulus rigidity, local canonical holomorphic spanning
sections, sub-domain eigenbundle span density, and the scalar Chern curvature invariant of
rank-one Cowen–Douglas operators $T \in B_1(\Omega)$ under standard Lean axioms, building on
`PaperLib.Analysis.InnerProductSpace.CowenDouglas`.

## Main declarations

* Schwarz reflection, holomorphic norm polarization, dense-span unitary extension, and modulus
  rigidity:
  `Complex.hasDerivAt_star_comp_star`,
  `Complex.differentiableOn_star_comp_star`,
  `InnerProductSpace.inner_eq_of_norm_eq_on_ball`,
  `InnerProductSpace.exists_linearIsometryEquiv_of_inner_eq`,
  `Complex.exists_norm_eq_one_mul_eq_of_norm_eq_on_ball`,
  `Complex.exists_norm_eq_one_mul_eq_of_norm_eq_on_ball_prod`,
  `Complex.exists_norm_eq_one_mul_eq_of_norm_eq_on_bidisk`.
* Holomorphic spanning sections and sub-domain eigenbundle fiber density:
  `ContinuousLinearMap.IsHolomorphicSpanningSection`,
  `ContinuousLinearMap.IsHolomorphicSpanningSection.exists_differentiableOn_smul_eq`,
  `ContinuousLinearMap.IsCowenDouglas.exists_canonical_holomorphicSpanningSection_ball`,
  `ContinuousLinearMap.IsCowenDouglas.exists_isHolomorphicSpanningSection_ball`,
  `ContinuousLinearMap.IsCowenDouglas.topologicalClosure_iSup_ker_subset_eq_top`,
  `ContinuousLinearMap.IsCowenDouglas.mono_of_isPreconnected`,
  `ContinuousLinearMap.IsHolomorphicSpanningSection.topologicalClosure_span_image_eq_top`.
* Scalar Chern curvature, holomorphic gauge invariance, planar Laplacian identity, and intrinsic
  Cowen–Douglas curvature:
  `Complex.deriv_deriv_re_add_deriv_deriv_im_eq_laplacian`,
  `ContinuousLinearMap.sectionCurvature`,
  `ContinuousLinearMap.sectionCurvature_nonpos`,
  `ContinuousLinearMap.sectionCurvature_smul_congr`,
  `ContinuousLinearMap.sectionCurvature_eq_neg_quarter_laplacian_log_norm_sq`,
  `ContinuousLinearMap.harmonicOnNhd_log_norm_sq_div_iff_sectionCurvature_eq`,
  `ContinuousLinearMap.cowenDouglasScalarCurvature`,
  `ContinuousLinearMap.cowenDouglasScalarCurvature_unitary_conj`,
  `ContinuousLinearMap.IsCowenDouglas.cowenDouglasScalarCurvature_eq_neg_norm_rightInverse_sq`,
  `ContinuousLinearMap.IsHolomorphicSpanningSection.cowenDouglasScalarCurvature_eq`,
  `ContinuousLinearMap.IsCowenDouglas.cowenDouglasScalarCurvature_neg`.
-/

public section
noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace Topology

/-! ### Section 1: Holomorphic Norm Polarization and Bidisk Modulus Rigidity -/

namespace Complex

/-- **Schwarz reflection for complex derivatives.** If `φ : ℂ → ℂ` has complex derivative `d` at
`star w`, then `z ↦ star (φ (star z))` has complex derivative `star d` at `w`. -/
theorem hasDerivAt_star_comp_star {φ : ℂ → ℂ} {w d : ℂ}
    (hφ : HasDerivAt φ d (star w)) :
    HasDerivAt (fun z : ℂ ↦ star (φ (star z))) (star d) w := by
  have hR : HasFDerivAt (fun z : ℂ ↦ star (φ (star z)))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        (((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).comp
          (Complex.conjCLE : ℂ →L[ℝ] ℂ))) w :=
    Complex.conjCLE.hasFDerivAt.comp w
      ((hφ.hasFDerivAt.restrictScalars ℝ).comp w Complex.conjCLE.hasFDerivAt)
  have hEq : ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      (((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ))) =
      (ContinuousLinearMap.toSpanSingleton ℂ (star d)).restrictScalars ℝ := by
    ext x
    simp [mul_comm]
  rw [hEq] at hR
  exact hasDerivAt_iff_isLittleO.mpr hR.isLittleO

/-- **Schwarz reflection for holomorphic functions.** If `φ : ℂ → ℂ` is complex differentiable on
an open set `U`, then `z ↦ star (φ (star z))` is complex differentiable on `star '' U`. -/
theorem differentiableOn_star_comp_star {φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) :
    DifferentiableOn ℂ (fun z : ℂ ↦ star (φ (star z))) (star '' U) := by
  rintro w ⟨ζ, hζ, rfl⟩
  have hsw : star (star ζ) ∈ U := by simpa using hζ
  exact (hasDerivAt_star_comp_star
    (hφ.differentiableAt (hU.mem_nhds hsw)).hasDerivAt).differentiableAt.differentiableWithinAt

end Complex

namespace InnerProductSpace

section Polarization

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

private lemma hasDerivAt_inner_conj_shift {f : ℂ → H} {c y ζ : ℂ} {u' v' : H}
    (hu : HasDerivAt f u' (c + star (ζ - y)))
    (hv : HasDerivAt f v' (c + (ζ + y))) :
    HasDerivAt (fun z : ℂ ↦ ⟪f (c + star (z - y)), f (c + (z + y))⟫_ℂ)
      (⟪u', f (c + (ζ + y))⟫_ℂ + ⟪f (c + star (ζ - y)), v'⟫_ℂ) ζ := by
  have h1 : HasFDerivAt (fun z : ℂ ↦ c + star (z - y))
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ζ := by
    have hsub : HasFDerivAt (fun z : ℂ ↦ z - y) (ContinuousLinearMap.id ℝ ℂ) ζ :=
      (hasFDerivAt_id ζ).sub_const y
    have hconj : HasFDerivAt (fun z : ℂ ↦ star (z - y)) (Complex.conjCLE : ℂ →L[ℝ] ℂ) ζ :=
      Complex.conjCLE.hasFDerivAt.comp ζ hsub
    exact hconj.const_add c
  have h2 : HasFDerivAt (fun z : ℂ ↦ c + (z + y)) (ContinuousLinearMap.id ℝ ℂ) ζ :=
    ((hasFDerivAt_id ζ).add_const y).const_add c
  have huR : HasFDerivAt (fun z : ℂ ↦ f (c + star (z - y)))
      (((ContinuousLinearMap.toSpanSingleton ℂ u').restrictScalars ℝ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)) ζ :=
    (hu.hasFDerivAt.restrictScalars ℝ).comp ζ h1
  have hvR : HasFDerivAt (fun z : ℂ ↦ f (c + (z + y)))
      ((ContinuousLinearMap.toSpanSingleton ℂ v').restrictScalars ℝ) ζ := by
    have hcomp := (hv.hasFDerivAt.restrictScalars ℝ).comp ζ h2
    rwa [ContinuousLinearMap.comp_id] at hcomp
  have hinner := huR.inner (𝕜 := ℂ) hvR
  set C : ℂ := ⟪u', f (c + (ζ + y))⟫_ℂ + ⟪f (c + star (ζ - y)), v'⟫_ℂ
  have hL : (fderivInnerCLM ℂ (f (c + star (ζ - y)), f (c + (ζ + y)))).comp
      ((((ContinuousLinearMap.toSpanSingleton ℂ u').restrictScalars ℝ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)).prod
        ((ContinuousLinearMap.toSpanSingleton ℂ v').restrictScalars ℝ)) =
      (ContinuousLinearMap.toSpanSingleton ℂ C).restrictScalars ℝ := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      fderivInnerCLM_apply, inner_smul_left, inner_smul_right, C]
    change h * ⟪f (c + star (ζ - y)), v'⟫_ℂ +
        star (star h) * ⟪u', f (c + (ζ + y))⟫_ℂ =
      h * (⟪u', f (c + (ζ + y))⟫_ℂ + ⟪f (c + star (ζ - y)), v'⟫_ℂ)
    rw [star_star]
    ring
  rw [hL] at hinner
  exact hasDerivAt_iff_isLittleO.mpr hinner.isLittleO

private lemma frequently_real_line_ne_zero {ε : ℝ} (hε : 0 < ε) (z₀ d : ℂ) (hd : d ≠ 0) :
    ∃ᶠ z in 𝓝[≠] z₀, ∃ t : ℝ, |t| < ε ∧ t ≠ 0 ∧ z = z₀ + (t : ℂ) * d := by
  rw [Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhdsWithin_iff] at hU
  obtain ⟨δ, hδ, hsub⟩ := hU
  set t : ℝ := min (ε / 2) (δ / (2 * ‖d‖))
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have ht_pos : 0 < t := lt_min (half_pos hε) (div_pos hδ (by positivity))
  have ht_lt_ε : |t| < ε := by
    rw [abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨z₀ + (t : ℂ) * d, hsub ⟨?_, ?_⟩, t, ht_lt_ε, ht_pos.ne', rfl⟩
  · rw [Metric.mem_ball, dist_self_add_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le]
    calc t * ‖d‖ ≤ (δ / (2 * ‖d‖)) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  · simp [ht_pos.ne', hd]

/-- **Holomorphic norm polarization on a disk.** If two Hilbert-space-valued holomorphic maps
`f : ℂ → H` and `g : ℂ → H'` have equal norms at every point of an open disk `Metric.ball c r`,
then their inner products agree pairwise across the entire disk:
`⟪f w, f z⟫_ℂ = ⟪g w, g z⟫_ℂ` for all `w, z ∈ Metric.ball c r`. -/
theorem inner_eq_of_norm_eq_on_ball {c : ℂ} {r : ℝ} {f : ℂ → H} {g : ℂ → H'}
    (hf : DifferentiableOn ℂ f (Metric.ball c r))
    (hg : DifferentiableOn ℂ g (Metric.ball c r))
    (hnorm : ∀ z ∈ Metric.ball c r, ‖f z‖ = ‖g z‖) :
    ∀ w ∈ Metric.ball c r, ∀ z ∈ Metric.ball c r, ⟪f w, f z⟫_ℂ = ⟪g w, g z⟫_ℂ := by
  intro w₀ hw₀ z₀ hz₀
  have hr : 0 < r := dist_nonneg.trans_lt hw₀
  let Ψ : ℂ → ℂ → ℂ := fun z w ↦
    ⟪f (c + star w), f (c + z)⟫_ℂ - ⟪g (c + star w), g (c + z)⟫_ℂ
  have hball_add {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) : c + z ∈ Metric.ball c r := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hball_star {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) :
      c + star w ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_self_add_left, norm_star]
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hΨ_z (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r) :
      AnalyticOnNhd ℂ (fun z ↦ Ψ z w) (Metric.ball (0 : ℂ) r) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball
    have hshift : DifferentiableAt ℂ (fun ζ : ℂ ↦ c + ζ) z :=
      differentiableAt_id.const_add c
    have hfz : DifferentiableAt ℂ (fun ζ ↦ ⟪f (c + star w), f (c + ζ)⟫_ℂ) z :=
      (innerSL ℂ (f (c + star w))).differentiableAt.comp z
        ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_add hz))).comp z hshift)
    have hgz : DifferentiableAt ℂ (fun ζ ↦ ⟪g (c + star w), g (c + ζ)⟫_ℂ) z :=
      (innerSL ℂ (g (c + star w))).differentiableAt.comp z
        ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_add hz))).comp z hshift)
    exact (hfz.sub hgz).differentiableWithinAt
  have hΨ_w (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      AnalyticOnNhd ℂ (fun w ↦ Ψ z w) (Metric.ball (0 : ℂ) r) := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) Metric.isOpen_ball
    let φ : ℂ → ℂ := fun ζ ↦ ⟪f (c + z), f (c + ζ)⟫_ℂ - ⟪g (c + z), g (c + ζ)⟫_ℂ
    have hsw : star w ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hshift : DifferentiableAt ℂ (fun ζ : ℂ ↦ c + ζ) (star w) :=
      differentiableAt_id.const_add c
    have hφ : DifferentiableAt ℂ φ (star w) :=
      ((innerSL ℂ (f (c + z))).differentiableAt.comp (star w)
        ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_add hsw))).comp (star w)
          hshift)).sub
      ((innerSL ℂ (g (c + z))).differentiableAt.comp (star w)
        ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_add hsw))).comp (star w)
          hshift))
    have hEq : (fun ζ ↦ Ψ z ζ) = fun ζ ↦ star (φ (star ζ)) := by
      ext ζ
      simp [Ψ, φ, inner_conj_symm]
    rw [hEq]
    exact (Complex.hasDerivAt_star_comp_star hφ.hasDerivAt).differentiableAt.differentiableWithinAt
  have hdiag (y : ℝ) (hy : |y| < r / 3) (ζ : ℂ) (hζ : ζ ∈ Metric.ball (0 : ℂ) (r / 3)) :
      Ψ (ζ + Complex.I * y) (ζ - Complex.I * y) = 0 := by
    let G : ℂ → ℂ := fun z ↦ Ψ (z + Complex.I * y) (z - Complex.I * y)
    have hG_an : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) (r / 3)) := by
      refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball
      have hz_norm : ‖z‖ < r / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have h1 : z + Complex.I * y ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖z + Complex.I * y‖ ≤ ‖z‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
          _ = ‖z‖ + |y| := by simp [Complex.norm_real]
          _ < r / 3 + r / 3 := add_lt_add hz_norm hy
          _ < r := by linarith
      have h2 : star (z - Complex.I * y) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_star]
        calc ‖z - Complex.I * y‖ ≤ ‖z‖ + ‖Complex.I * (y : ℂ)‖ := norm_sub_le _ _
          _ = ‖z‖ + |y| := by simp [Complex.norm_real]
          _ < r / 3 + r / 3 := add_lt_add hz_norm hy
          _ < r := by linarith
      have hfu := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_add h2))).hasDerivAt
      have hfv := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_add h1))).hasDerivAt
      have hgu := (hg.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_add h2))).hasDerivAt
      have hgv := (hg.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_add h1))).hasDerivAt
      exact ((hasDerivAt_inner_conj_shift hfu hfv).sub
        (hasDerivAt_inner_conj_shift hgu hgv)).differentiableAt.differentiableWithinAt
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 := by
      refine (frequently_real_line_ne_zero (by linarith : 0 < r / 3) 0 1 one_ne_zero).mono ?_
      rintro z ⟨x, hx, _, rfl⟩
      simp only [zero_add, mul_one, G, Ψ]
      have hstar : star ((x : ℂ) - Complex.I * (y : ℂ)) = (x : ℂ) + Complex.I * (y : ℂ) := by
        simp [Complex.conj_ofReal]
      rw [hstar]
      have hmem : c + ((x : ℂ) + Complex.I * (y : ℂ)) ∈ Metric.ball c r := by
        rw [Metric.mem_ball, dist_self_add_left]
        calc ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ≤ ‖(x : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ :=
              norm_add_le _ _
          _ = |x| + |y| := by simp [Complex.norm_real]
          _ < r / 3 + r / 3 := add_lt_add hx hy
          _ < r := by linarith
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm _ hmem, sub_self]
    exact hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 (r / 3)).isPreconnected (Metric.mem_ball_self (by linarith)) hfreq hζ
  have hsmall (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) (r / 6)) (w : ℂ)
      (hw : w ∈ Metric.ball (0 : ℂ) r) : Ψ u w = 0 := by
    have hu_r : u ∈ Metric.ball (0 : ℂ) r :=
      Metric.ball_subset_ball (by linarith) hu
    have hfreq : ∃ᶠ w' in 𝓝[≠] u, Ψ u w' = 0 := by
      have h2I : (-2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      refine (frequently_real_line_ne_zero (by linarith : 0 < r / 6) u (-2 * Complex.I) h2I).mono ?_
      rintro w' ⟨y, hy, _, rfl⟩
      have hζ : u - Complex.I * (y : ℂ) ∈ Metric.ball (0 : ℂ) (r / 3) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hu_norm : ‖u‖ < r / 6 := by simpa [Metric.mem_ball, dist_zero_right] using hu
        calc ‖u - Complex.I * (y : ℂ)‖ ≤ ‖u‖ + ‖Complex.I * (y : ℂ)‖ := norm_sub_le _ _
          _ = ‖u‖ + |y| := by simp [Complex.norm_real]
          _ < r / 6 + r / 6 := add_lt_add hu_norm hy
          _ = r / 3 := by ring
      have heq := hdiag y (by linarith) (u - Complex.I * y) hζ
      have h1 : u - Complex.I * (y : ℂ) + Complex.I * (y : ℂ) = u := by ring
      have h2 : u - Complex.I * (y : ℂ) - Complex.I * (y : ℂ) = u + (y : ℂ) * (-2 * Complex.I) := by
        ring
      rwa [h1, h2] at heq
    exact (hΨ_w u hu_r).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 r).isPreconnected hu_r hfreq hw
  have hall (z w : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) (hw : w ∈ Metric.ball (0 : ℂ) r) :
      Ψ z w = 0 := by
    have hev : (fun ζ ↦ Ψ ζ w) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by linarith : 0 < r / 6)] with ζ hζ
      exact hsmall ζ hζ w hw
    exact (hΨ_z w hw).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 r).isPreconnected (Metric.mem_ball_self hr) hev hz
  have hz' : z₀ - c ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz₀
  have hw' : star (w₀ - c) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_star]
    simpa [Metric.mem_ball, dist_eq_norm] using hw₀
  have h0 := hall (z₀ - c) (star (w₀ - c)) hz' hw'
  simp only [Ψ, star_star, add_sub_cancel] at h0
  exact sub_eq_zero.mp h0

private lemma norm_linearCombination_eq_of_inner_eq {ι : Type*} {a : ι → H} {b : ι → H'}
    (hinner : ∀ i j : ι, ⟪a i, a j⟫_ℂ = ⟪b i, b j⟫_ℂ) (x : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ a x‖ = ‖Finsupp.linearCombination ℂ b x‖ := by
  have hsq : ⟪Finsupp.linearCombination ℂ a x, Finsupp.linearCombination ℂ a x⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ b x, Finsupp.linearCombination ℂ b x⟫_ℂ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, hinner]
  have hre := congrArg RCLike.re hsq
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

/-- **Unitary equivalence from dense Gram-preserving families.** If `a : ι → H` and `b : ι → H'`
have dense `ℂ`-linear spans in complete complex Hilbert spaces `H` and `H'` and satisfy
`⟪a i, a j⟫_ℂ = ⟪b i, b j⟫_ℂ` for all `i, j : ι`, then there exists a linear isometric equivalence
`U : H ≃ₗᵢ[ℂ] H'` sending `a i` to `b i` for every `i : ι`. -/
theorem exists_linearIsometryEquiv_of_inner_eq [CompleteSpace H] [CompleteSpace H']
    {ι : Type*} {a : ι → H} {b : ι → H'}
    (ha : (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤)
    (hb : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤)
    (hinner : ∀ i j : ι, ⟪a i, a j⟫_ℂ = ⟪b i, b j⟫_ℂ) :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ i : ι, U (a i) = b i := by
  let φ : (ι →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ a
  let ψ : (ι →₀ ℂ) →ₗ[ℂ] H' := Finsupp.linearCombination ℂ b
  have hnorm_eq (x : ι →₀ ℂ) : ‖φ x‖ = ‖ψ x‖ :=
    norm_linearCombination_eq_of_inner_eq hinner x
  have hker : LinearMap.ker φ = LinearMap.ker ψ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← norm_eq_zero (a := φ x),
      ← norm_eq_zero (a := ψ x), hnorm_eq]
  let f : LinearMap.range φ ≃ₗ[ℂ] LinearMap.range ψ :=
    φ.quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans ψ.quotKerEquivRange)
  have hf_apply (x : ι →₀ ℂ) :
      (f ⟨φ x, LinearMap.mem_range_self φ x⟩ : H') = ψ x := by
    simp [f, LinearMap.quotKerEquivRange_symm_apply_image,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]
  let e₁ : LinearMap.range φ →ₗ[ℂ] H := (LinearMap.range φ).subtype
  let e₂ : LinearMap.range ψ →ₗ[ℂ] H' := (LinearMap.range ψ).subtype
  have h_dense₁ : DenseRange e₁ := by
    rw [DenseRange, show ⇑e₁ = Subtype.val from rfl, Subtype.range_coe_subtype]
    intro x
    have hx : x ∈ ((Submodule.span ℂ (Set.range a)).topologicalClosure : Set H) := by
      rw [SetLike.mem_coe, ha]; trivial
    rwa [Submodule.topologicalClosure_coe, ← Finsupp.range_linearCombination ℂ (v := a)] at hx
  have h_dense₂ : DenseRange e₂ := by
    rw [DenseRange, show ⇑e₂ = Subtype.val from rfl, Subtype.range_coe_subtype]
    intro y
    have hy : y ∈ ((Submodule.span ℂ (Set.range b)).topologicalClosure : Set H') := by
      rw [SetLike.mem_coe, hb]; trivial
    rwa [Submodule.topologicalClosure_coe, ← Finsupp.range_linearCombination ℂ (v := b)] at hy
  have h_iso : ∀ v : LinearMap.range φ, ‖e₂ (f v)‖ = ‖e₁ v‖ := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    change ‖(f ⟨φ x, LinearMap.mem_range_self φ x⟩ : H')‖ = ‖φ x‖
    rw [hf_apply, hnorm_eq]
  let U : H ≃ₗᵢ[ℂ] H' := f.extendOfIsometry e₁ e₂ h_dense₁ h_dense₂ h_iso
  refine ⟨U, fun i ↦ ?_⟩
  have hai : a i = φ (Finsupp.single i 1) := by simp [φ]
  have hbi : b i = ψ (Finsupp.single i 1) := by simp [ψ]
  rw [hai, hbi]
  simpa [U, e₁, e₂] using
    (f.extendOfIsometry_eq e₁ e₂ h_dense₁ h_dense₂ h_iso
      ⟨φ (Finsupp.single i 1), LinearMap.mem_range_self φ _⟩).trans (hf_apply _)

end Polarization

end InnerProductSpace

namespace Complex

/-- **Holomorphic modulus rigidity on a disk.** If `f, g : ℂ → ℂ` are holomorphic on an open disk
`Metric.ball c r` (`0 < r`) and satisfy `‖f z‖ = ‖g z‖` for all `z ∈ Metric.ball c r`, then there
exists a unimodular constant `u : ℂ` (`‖u‖ = 1`) such that `g z = u * f z` on `Metric.ball c r`. -/
theorem exists_norm_eq_one_mul_eq_of_norm_eq_on_ball {c : ℂ} {r : ℝ} (_hr : 0 < r)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball c r))
    (hg : DifferentiableOn ℂ g (Metric.ball c r))
    (hnorm : ∀ z ∈ Metric.ball c r, ‖f z‖ = ‖g z‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ Metric.ball c r, g z = u * f z := by
  by_cases hall : ∀ z ∈ Metric.ball c r, f z = 0
  · refine ⟨1, norm_one, fun z hz ↦ ?_⟩
    have hg0 : ‖g z‖ = 0 := by rw [← hnorm z hz, hall z hz, norm_zero]
    rw [norm_eq_zero.mp hg0, hall z hz, mul_zero]
  · push Not at hall
    obtain ⟨w₀, hw₀, hfw₀⟩ := hall
    have hgw₀ : g w₀ ≠ 0 := by
      rw [← norm_ne_zero_iff, ← hnorm w₀ hw₀, norm_ne_zero_iff]
      exact hfw₀
    have hpol := InnerProductSpace.inner_eq_of_norm_eq_on_ball hf hg hnorm
    refine ⟨star (f w₀) / star (g w₀), ?_, fun z hz ↦ ?_⟩
    · rw [norm_div, norm_star, norm_star, hnorm w₀ hw₀, div_self (norm_ne_zero_iff.mpr hgw₀)]
    · have hz_eq := hpol w₀ hw₀ z hz
      simp only [RCLike.inner_apply, starRingEnd_apply] at hz_eq
      have hsg : star (g w₀) ≠ 0 := star_ne_zero.mpr hgw₀
      calc g z = (star (g w₀) * g z) / star (g w₀) := by
            rw [mul_div_cancel_left₀ _ hsg]
        _ = (star (f w₀) * f z) / star (g w₀) := by rw [← mul_comm (g z), ← mul_comm (f z), hz_eq]
        _ = (star (f w₀) / star (g w₀)) * f z := by ring

/-- **Holomorphic modulus rigidity on a product of disks.** If `F, G : ℂ → ℂ → ℂ` are holomorphic
in each variable on `Metric.ball c₁ r₁ × Metric.ball c₂ r₂` (`0 < r₁`, `0 < r₂`) and satisfy
`‖F w₁ w₂‖ = ‖G w₁ w₂‖` on the product, then `G` is a constant unimodular multiple of `F` on
`Metric.ball c₁ r₁ × Metric.ball c₂ r₂`. -/
theorem exists_norm_eq_one_mul_eq_of_norm_eq_on_ball_prod {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {F G : ℂ → ℂ → ℂ}
    (hF₁ : ∀ w₂ ∈ Metric.ball c₂ r₂, DifferentiableOn ℂ (fun w₁ ↦ F w₁ w₂) (Metric.ball c₁ r₁))
    (hF₂ : ∀ w₁ ∈ Metric.ball c₁ r₁, DifferentiableOn ℂ (F w₁) (Metric.ball c₂ r₂))
    (hG₁ : ∀ w₂ ∈ Metric.ball c₂ r₂, DifferentiableOn ℂ (fun w₁ ↦ G w₁ w₂) (Metric.ball c₁ r₁))
    (hG₂ : ∀ w₁ ∈ Metric.ball c₁ r₁, DifferentiableOn ℂ (G w₁) (Metric.ball c₂ r₂))
    (hnorm : ∀ w₁ ∈ Metric.ball c₁ r₁, ∀ w₂ ∈ Metric.ball c₂ r₂, ‖F w₁ w₂‖ = ‖G w₁ w₂‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ∀ w₁ ∈ Metric.ball c₁ r₁, ∀ w₂ ∈ Metric.ball c₂ r₂, G w₁ w₂ = u * F w₁ w₂ := by
  by_cases hall : ∀ w₁ ∈ Metric.ball c₁ r₁, ∀ w₂ ∈ Metric.ball c₂ r₂, F w₁ w₂ = 0
  · refine ⟨1, norm_one, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    have hg0 : ‖G w₁ w₂‖ = 0 := by rw [← hnorm w₁ hw₁ w₂ hw₂, hall w₁ hw₁ w₂ hw₂, norm_zero]
    rw [norm_eq_zero.mp hg0, hall w₁ hw₁ w₂ hw₂, mul_zero]
  · push Not at hall
    obtain ⟨w₁0, hw₁0, w₂0, hw₂0, hne₀⟩ := hall
    obtain ⟨u₀, hu₀, hslice₂⟩ := exists_norm_eq_one_mul_eq_of_norm_eq_on_ball hr₂
      (hF₂ w₁0 hw₁0) (hG₂ w₁0 hw₁0) (hnorm w₁0 hw₁0)
    obtain ⟨v₀, _, hslice₁⟩ := exists_norm_eq_one_mul_eq_of_norm_eq_on_ball hr₁
      (hF₁ w₂0 hw₂0) (hG₁ w₂0 hw₂0) (fun w₁ hw₁ ↦ hnorm w₁ hw₁ w₂0 hw₂0)
    have hv₀ : v₀ = u₀ := mul_right_cancel₀ hne₀
      ((hslice₁ w₁0 hw₁0).symm.trans (hslice₂ w₂0 hw₂0))
    refine ⟨u₀, hu₀, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    have hcont : ContinuousAt (fun z ↦ F z w₂0) w₁0 :=
      ((hF₁ w₂0 hw₂0).differentiableAt (Metric.isOpen_ball.mem_nhds hw₁0)).continuousAt
    have hev_ne : ∀ᶠ z in 𝓝 w₁0, F z w₂0 ≠ 0 := hcont.eventually_ne hne₀
    have hev_eq : (fun z ↦ G z w₂ - u₀ * F z w₂) =ᶠ[𝓝 w₁0] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw₁0, hev_ne] with z hz hFz_ne
      obtain ⟨uz, _, huz⟩ := exists_norm_eq_one_mul_eq_of_norm_eq_on_ball hr₂
        (hF₂ z hz) (hG₂ z hz) (hnorm z hz)
      have huz_eq : uz = u₀ := mul_right_cancel₀ hFz_ne
        ((huz w₂0 hw₂0).symm.trans ((hslice₁ z hz).trans (by rw [hv₀])))
      simp [huz w₂ hw₂, huz_eq]
    have han : AnalyticOnNhd ℂ (fun z ↦ G z w₂ - u₀ * F z w₂) (Metric.ball c₁ r₁) :=
      DifferentiableOn.analyticOnNhd
        ((hG₁ w₂ hw₂).sub ((hF₁ w₂ hw₂).const_mul u₀)) Metric.isOpen_ball
    exact sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball c₁ r₁).isPreconnected hw₁0 hev_eq hw₁)

/-- **Holomorphic modulus rigidity on a symmetric bidisk.** Specializes
`exists_norm_eq_one_mul_eq_of_norm_eq_on_ball_prod` to `Metric.ball c r × Metric.ball c r`. -/
theorem exists_norm_eq_one_mul_eq_of_norm_eq_on_bidisk {c : ℂ} {r : ℝ} (hr : 0 < r)
    {F G : ℂ → ℂ → ℂ}
    (hF₁ : ∀ w₂ ∈ Metric.ball c r, DifferentiableOn ℂ (fun w₁ ↦ F w₁ w₂) (Metric.ball c r))
    (hF₂ : ∀ w₁ ∈ Metric.ball c r, DifferentiableOn ℂ (F w₁) (Metric.ball c r))
    (hG₁ : ∀ w₂ ∈ Metric.ball c r, DifferentiableOn ℂ (fun w₁ ↦ G w₁ w₂) (Metric.ball c r))
    (hG₂ : ∀ w₁ ∈ Metric.ball c r, DifferentiableOn ℂ (G w₁) (Metric.ball c r))
    (hnorm : ∀ w₁ ∈ Metric.ball c r, ∀ w₂ ∈ Metric.ball c r, ‖F w₁ w₂‖ = ‖G w₁ w₂‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ∀ w₁ ∈ Metric.ball c r, ∀ w₂ ∈ Metric.ball c r, G w₁ w₂ = u * F w₁ w₂ :=
  exists_norm_eq_one_mul_eq_of_norm_eq_on_ball_prod hr hr hF₁ hF₂ hG₁ hG₂ hnorm

end Complex

/-! ### Section 2: Holomorphic Spanning Sections and Eigenbundle Fiber Density -/

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

section HolomorphicSpanningSection

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- A map `γ : ℂ → H` is a *holomorphic spanning section* of the eigenbundle of `T` over `U ⊆ ℂ`
if `γ` is complex differentiable on `U` and at every `w ∈ U`, `γ w` is a nonzero vector spanning
`ker (T - w • 1)`. -/
def IsHolomorphicSpanningSection (T : H →L[ℂ] H) (U : Set ℂ) (γ : ℂ → H) : Prop :=
  DifferentiableOn ℂ γ U ∧
  ∀ w ∈ U, γ w ≠ 0 ∧
    LinearMap.ker ((T - w • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ℂ ∙ γ w

theorem isHolomorphicSpanningSection_def (T : H →L[ℂ] H) (U : Set ℂ) (γ : ℂ → H) :
    T.IsHolomorphicSpanningSection U γ =
      (DifferentiableOn ℂ γ U ∧
        ∀ w ∈ U, γ w ≠ 0 ∧
          LinearMap.ker ((T - w • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ℂ ∙ γ w) := by rfl

@[simp, grind =]
theorem isHolomorphicSpanningSection_iff {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H} :
    T.IsHolomorphicSpanningSection U γ ↔
      DifferentiableOn ℂ γ U ∧
      ∀ w ∈ U, γ w ≠ 0 ∧
        LinearMap.ker ((T - w • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ℂ ∙ γ w := by rfl

theorem IsHolomorphicSpanningSection.differentiableOn {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicSpanningSection U γ) : DifferentiableOn ℂ γ U := hγ.1

theorem IsHolomorphicSpanningSection.differentiableAt {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicSpanningSection U γ) {w : ℂ} (hU : U ∈ 𝓝 w) :
    DifferentiableAt ℂ γ w := hγ.differentiableOn.differentiableAt hU

theorem IsHolomorphicSpanningSection.analyticOnNhd [CompleteSpace H] {T : H →L[ℂ] H} {U : Set ℂ}
    {γ : ℂ → H} (hγ : T.IsHolomorphicSpanningSection U γ) (hU : IsOpen U) :
    AnalyticOnNhd ℂ γ U := hγ.differentiableOn.analyticOnNhd hU

theorem IsHolomorphicSpanningSection.ne_zero {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicSpanningSection U γ) {w : ℂ} (hw : w ∈ U) : γ w ≠ 0 := (hγ.2 w hw).1

theorem IsHolomorphicSpanningSection.ker_eq {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicSpanningSection U γ) {w : ℂ} (hw : w ∈ U) :
    LinearMap.ker ((T - w • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ℂ ∙ γ w := (hγ.2 w hw).2

theorem IsHolomorphicSpanningSection.mem_ker {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicSpanningSection U γ) {w : ℂ} (hw : w ∈ U) :
    γ w ∈ LinearMap.ker ((T - w • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) :=
  hγ.ker_eq hw ▸ Submodule.mem_span_singleton_self (γ w)

theorem IsHolomorphicSpanningSection.sub_smul_apply {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicSpanningSection U γ) {w : ℂ} (hw : w ∈ U) :
    (T - w • (1 : H →L[ℂ] H)) (γ w) = 0 :=
  LinearMap.mem_ker.mp (hγ.mem_ker hw)

theorem IsHolomorphicSpanningSection.map_eq_smul {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicSpanningSection U γ) {w : ℂ} (hw : w ∈ U) :
    T (γ w) = w • γ w := by
  have h := hγ.sub_smul_apply hw
  rw [sub_apply, smul_apply, one_apply_eq_self] at h
  exact sub_eq_zero.mp h

theorem IsHolomorphicSpanningSection.mono {T : H →L[ℂ] H} {U V : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicSpanningSection U γ) (hVU : V ⊆ U) :
    T.IsHolomorphicSpanningSection V γ :=
  ⟨hγ.differentiableOn.mono hVU, fun w hw ↦ hγ.2 w (hVU hw)⟩

/-- Multiplying a holomorphic spanning section by a nonvanishing holomorphic scalar function yields
another holomorphic spanning section. -/
theorem IsHolomorphicSpanningSection.smul_of_differentiableOn {T : H →L[ℂ] H} {U : Set ℂ}
    {γ : ℂ → H} (hγ : T.IsHolomorphicSpanningSection U γ) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hφ_ne : ∀ w ∈ U, φ w ≠ 0) :
    T.IsHolomorphicSpanningSection U (fun z ↦ φ z • γ z) := by
  refine ⟨hφ.smul hγ.differentiableOn, fun w hw ↦ ⟨smul_ne_zero (hφ_ne w hw) (hγ.ne_zero hw), ?_⟩⟩
  rw [hγ.ker_eq hw]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_span_singleton.mpr
      ⟨(φ w)⁻¹, by rw [smul_smul, inv_mul_cancel₀ (hφ_ne w hw), one_smul]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Pushing a holomorphic spanning section forward along a linear isometric equivalence gives a
holomorphic spanning section of the conjugated operator. -/
theorem IsHolomorphicSpanningSection.comp_linearIsometryEquiv {T : H →L[ℂ] H} {U : Set ℂ}
    {γ : ℂ → H} (hγ : T.IsHolomorphicSpanningSection U γ) (V : H ≃ₗᵢ[ℂ] H') :
    ((V : H →L[ℂ] H') ∘L T ∘L (V.symm : H' →L[ℂ] H)).IsHolomorphicSpanningSection U
      (fun z ↦ V (γ z)) := by
  refine ⟨(V : H →L[ℂ] H').differentiable.comp_differentiableOn hγ.differentiableOn,
    fun w hw ↦ ⟨fun h0 ↦ hγ.ne_zero hw (V.injective (h0.trans (map_zero V).symm)), ?_⟩⟩
  ext y
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change (((V : H →L[ℂ] H') ∘L T ∘L (V.symm : H' →L[ℂ] H)) - w • (1 : H' →L[ℂ] H')) y = 0 ↔
    ∃ a : ℂ, a • V (γ w) = y
  have hconj : (((V : H →L[ℂ] H') ∘L T ∘L (V.symm : H' →L[ℂ] H)) - w • (1 : H' →L[ℂ] H')) y =
      V ((T - w • (1 : H →L[ℂ] H)) (V.symm y)) := by simp
  rw [hconj]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hmem : V.symm y ∈ LinearMap.ker ((T - w • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) :=
      LinearMap.mem_ker.mpr (V.injective (hy.trans (map_zero V).symm))
    rw [hγ.ker_eq hw, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, by rw [← map_smul, ha, V.apply_symm_apply]⟩
  · rintro ⟨a, rfl⟩
    rw [← map_smul, V.symm_apply_apply, map_smul, hγ.sub_smul_apply hw, smul_zero, map_zero]

/-- Any two holomorphic spanning sections of the same operator `T` over an open set `U` are related
by a nonvanishing holomorphic scalar transition function `φ : ℂ → ℂ`. -/
theorem IsHolomorphicSpanningSection.exists_differentiableOn_smul_eq {T : H →L[ℂ] H} {U : Set ℂ}
    {γ₁ γ₂ : ℂ → H} (hU : IsOpen U) (h₁ : T.IsHolomorphicSpanningSection U γ₁)
    (h₂ : T.IsHolomorphicSpanningSection U γ₂) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ U ∧ (∀ z ∈ U, φ z ≠ 0) ∧
      ∀ z ∈ U, γ₂ z = φ z • γ₁ z := by
  let φ : ℂ → ℂ := fun z ↦ ⟪γ₁ z, γ₂ z⟫_ℂ / ⟪γ₁ z, γ₁ z⟫_ℂ
  have hrel (z : ℂ) (hz : z ∈ U) : γ₂ z = φ z • γ₁ z ∧ φ z ≠ 0 := by
    have hmem : γ₂ z ∈ ℂ ∙ γ₁ z := h₁.ker_eq hz ▸ h₂.mem_ker hz
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hinner_ne : ⟪γ₁ z, γ₁ z⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr (h₁.ne_zero hz)
    have hφa : φ z = a := by
      dsimp only [φ]
      rw [← ha, inner_smul_right, mul_div_cancel_right₀ _ hinner_ne]
    refine ⟨hφa ▸ ha.symm, fun h0 ↦ h₂.ne_zero hz ?_⟩
    rw [← ha, ← hφa, h0, zero_smul]
  refine ⟨φ, fun w hw ↦ ?_, fun z hz ↦ (hrel z hz).2, fun z hz ↦ (hrel z hz).1⟩
  let L : H →L[ℂ] ℂ := innerSL ℂ (γ₁ w)
  have hL₁ : DifferentiableAt ℂ (fun z ↦ L (γ₁ z)) w :=
    L.differentiableAt.comp w (h₁.differentiableAt (hU.mem_nhds hw))
  have hL₂ : DifferentiableAt ℂ (fun z ↦ L (γ₂ z)) w :=
    L.differentiableAt.comp w (h₂.differentiableAt (hU.mem_nhds hw))
  have hLw_ne : L (γ₁ w) ≠ 0 := inner_self_ne_zero.mpr (h₁.ne_zero hw)
  have hev : φ =ᶠ[𝓝 w] fun z ↦ L (γ₂ z) / L (γ₁ z) := by
    filter_upwards [hU.mem_nhds hw, hL₁.continuousAt.eventually_ne hLw_ne] with z hz hLz_ne
    have hEq := congrArg L (hrel z hz).1
    rw [map_smul, smul_eq_mul] at hEq
    rw [hEq, mul_div_cancel_right₀ _ hLz_ne]
  exact ((hL₂.div hL₁ hLw_ne).congr_of_eventuallyEq hev).differentiableWithinAt

section Complete

variable [CompleteSpace H]

/-- **Canonical power-series holomorphic spanning section.** For `T ∈ B_1(Ω)` on a complete
Hilbert space, `Metric.ball w₀ δ ⊆ Ω` (`0 < δ`), and a unit vector `e₀` spanning
`ker (T - w₀ • 1)`, the power series `γ z = ∑' n, (z - w₀) ^ n • (R ^ n) e₀` built from
`R = canonicalRightInverse (T - w₀ • 1)` converges on a disk `Metric.ball w₀ r` (`0 < r ≤ δ`) to a
holomorphic spanning section satisfying `γ w₀ = e₀` and `deriv γ w₀ = R e₀`. -/
theorem IsCowenDouglas.exists_canonical_holomorphicSpanningSection_ball {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas 1 Ω T) {w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball w₀ δ ⊆ Ω)
    {e₀ : H} (he₀ : ‖e₀‖ = 1)
    (hker₀ : LinearMap.ker ((T - w₀ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ℂ ∙ e₀) :
    let R := canonicalRightInverse (T - w₀ • (1 : H →L[ℂ] H))
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧
      T.IsHolomorphicSpanningSection (Metric.ball w₀ r)
        (fun z ↦ ∑' n : ℕ, (z - w₀) ^ n • ((R ^ n) e₀)) ∧
      (∑' n : ℕ, (w₀ - w₀) ^ n • ((R ^ n) e₀)) = e₀ ∧
      deriv (fun z ↦ ∑' n : ℕ, (z - w₀) ^ n • ((R ^ n) e₀)) w₀ = R e₀ := by
  intro R
  let A₀ : H →L[ℂ] H := T - w₀ • (1 : H →L[ℂ] H)
  have hw₀ : w₀ ∈ Ω := hball (Metric.mem_ball_self hδ)
  have hsurj : LinearMap.range (A₀ : H →ₗ[ℂ] H) = ⊤ := hT.range_sub_smul_eq_top hw₀
  have hstd : IsStandardRightInverse A₀ R :=
    (isStandardRightInverse_iff_eq_canonicalRightInverse hsurj).mpr rfl
  have hA₀R (x : H) : A₀ (R x) = x := by
    simpa [comp_apply] using DFunLike.congr_fun (isStandardRightInverse_iff.mp hstd).1 x
  have hA₀e₀ : A₀ e₀ = 0 :=
    LinearMap.mem_ker.mp (hker₀ ▸ Submodule.mem_span_singleton_self e₀)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀; exact zero_ne_one he₀
  set M : ℝ := ‖R‖ + 1
  have hM_pos : 0 < M := by positivity
  set r : ℝ := min δ (2 * M)⁻¹
  have hr_pos : 0 < r := lt_min hδ (inv_pos.mpr (by positivity))
  have hr_le : r ≤ δ := min_le_left _ _
  let γ : ℂ → H := fun z ↦ ∑' n : ℕ, (z - w₀) ^ n • ((R ^ n) e₀)
  have hterm_bound (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball w₀ r) :
      ‖(z - w₀) ^ n • ((R ^ n) e₀)‖ ≤ (1 / 2 : ℝ) ^ n := by
    have hz_lt : ‖z - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzR : ‖z - w₀‖ * ‖R‖ ≤ 1 / 2 := by
      have hle1 : r ≤ (2 * M)⁻¹ := min_le_right _ _
      have hle2 : ‖z - w₀‖ * ‖R‖ ≤ (2 * M)⁻¹ * M :=
        mul_le_mul (hz_lt.le.trans hle1) (by linarith [norm_nonneg R] : ‖R‖ ≤ M)
          (norm_nonneg R) (by positivity)
      have hEq : (2 * M)⁻¹ * M = 1 / 2 := by field_simp
      linarith
    have hpow_norm : ∀ k : ℕ, ‖(R ^ k) e₀‖ ≤ ‖R‖ ^ k := by
      intro k
      induction k with
      | zero => simp [he₀]
      | succ m ih =>
        rw [pow_succ', pow_succ']
        exact (R.le_opNorm ((R ^ m) e₀)).trans
          (mul_le_mul_of_nonneg_left ih (norm_nonneg R))
    calc ‖(z - w₀) ^ n • ((R ^ n) e₀)‖
        = ‖z - w₀‖ ^ n * ‖(R ^ n) e₀‖ := by rw [norm_smul, norm_pow]
      _ ≤ ‖z - w₀‖ ^ n * ‖R‖ ^ n :=
          mul_le_mul_of_nonneg_left (hpow_norm n) (pow_nonneg (norm_nonneg _) _)
      _ = (‖z - w₀‖ * ‖R‖) ^ n := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hzR n
  have hsum_ball {z : ℂ} (hz : z ∈ Metric.ball w₀ r) :
      Summable (fun n : ℕ ↦ (z - w₀) ^ n • ((R ^ n) e₀)) :=
    Summable.of_norm_bounded summable_geometric_two (fun n ↦ hterm_bound n hz)
  have hpow_succ (n : ℕ) (x : H) : (R ^ (n + 1)) x = R ((R ^ n) x) := by
    rw [pow_succ']
    rfl
  have hfixed {z : ℂ} (hz : z ∈ Metric.ball w₀ r) :
      γ z = e₀ + (z - w₀) • R (γ z) := by
    have hhs : HasSum (fun n : ℕ ↦ (z - w₀) ^ (n + 1) • ((R ^ (n + 1)) e₀))
        ((z - w₀) • R (γ z)) := by
      have h1 := ((hsum_ball hz).hasSum.map R R.continuous).const_smul (z - w₀)
      refine h1.congr_fun fun n ↦ ?_
      change (z - w₀) ^ (n + 1) • ((R ^ (n + 1)) e₀) =
        (z - w₀) • R ((z - w₀) ^ n • ((R ^ n) e₀))
      rw [map_smul, smul_smul, ← pow_succ', hpow_succ]
    have h0 := (hsum_ball hz).tsum_eq_zero_add
    simp only [pow_zero, one_apply_eq_self, one_smul] at h0
    have h0' : γ z = e₀ + ∑' n : ℕ, (z - w₀) ^ (n + 1) • ((R ^ (n + 1)) e₀) := h0
    exact h0'.trans (congrArg (e₀ + ·) hhs.tsum_eq)
  have hdiff : DifferentiableOn ℂ γ (Metric.ball w₀ r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm summable_geometric_two
      (fun n ↦ ?_) Metric.isOpen_ball (fun n z hz ↦ hterm_bound n hz)
    exact ((differentiableOn_id.sub_const w₀).pow n).smul_const ((R ^ n) e₀)
  have hγ_w₀ : γ w₀ = e₀ := by
    rw [hfixed (Metric.mem_ball_self hr_pos), sub_self, zero_smul, add_zero]
  refine ⟨r, hr_pos, hr_le, ⟨hdiff, fun z hz ↦ ?_⟩, hγ_w₀, ?_⟩
  · have hne : γ z ≠ 0 := fun h0 ↦ he₀_ne <| by
      have hf := hfixed hz
      rw [h0, map_zero, smul_zero, add_zero] at hf
      exact hf.symm
    refine ⟨hne, ?_⟩
    have hAz : A₀ (γ z) = (z - w₀) • γ z := by
      conv_lhs => rw [hfixed hz]
      rw [map_add, hA₀e₀, zero_add, map_smul, hA₀R]
    have hker_mem : γ z ∈ LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) := by
      rw [LinearMap.mem_ker]
      change (T - z • (1 : H →L[ℂ] H)) (γ z) = 0
      have hdecomp : (T - z • (1 : H →L[ℂ] H)) (γ z) = A₀ (γ z) - (z - w₀) • γ z := by
        simp only [A₀, sub_apply, smul_apply, one_apply_eq_self, sub_smul]
        abel
      rw [hdecomp, hAz, sub_self]
    have hsub : ℂ ∙ γ z ≤ LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hker_mem
    have hzΩ : z ∈ Ω := hball (Metric.ball_subset_ball hr_le hz)
    have : FiniteDimensional ℂ (LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) :=
      hT.finiteDimensional_ker hzΩ
    exact (Submodule.eq_of_le_of_finrank_eq hsub
      (by rw [finrank_span_singleton hne, hT.finrank_ker_eq hzΩ])).symm
  · have hev : γ =ᶠ[𝓝 w₀] fun z ↦ e₀ + (z - w₀) • R (γ z) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hr_pos) fun z hz ↦ hfixed hz
    have hRγ : HasDerivAt (fun z ↦ R (γ z)) (R (deriv γ w₀)) w₀ :=
      R.hasFDerivAt.comp_hasDerivAt w₀
        (hdiff.differentiableAt (Metric.ball_mem_nhds w₀ hr_pos)).hasDerivAt
    have hprod : HasDerivAt (fun z ↦ e₀ + (z - w₀) • R (γ z))
        ((0 : H) + ((w₀ - w₀) • R (deriv γ w₀) + (1 : ℂ) • R (γ w₀))) w₀ :=
      (hasDerivAt_const w₀ e₀).add (((hasDerivAt_id w₀).sub_const w₀).fun_smul hRγ)
    rw [hev.deriv_eq, hprod.deriv, hγ_w₀]
    simp

/-- **Local existence of holomorphic spanning sections.** If `T ∈ B_1(Ω)` on an open set `Ω ⊆ ℂ`,
every point `w₀ ∈ Ω` admits an open disk `Metric.ball w₀ r ⊆ Ω` (`0 < r`) carrying a holomorphic
spanning section of `T`. -/
theorem IsCowenDouglas.exists_isHolomorphicSpanningSection_ball {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas 1 Ω T) (hΩ : IsOpen Ω) {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball w₀ r ⊆ Ω ∧
      ∃ γ : ℂ → H, T.IsHolomorphicSpanningSection (Metric.ball w₀ r) γ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ w₀ hw₀
  have hrank : Module.rank ℂ (LinearMap.ker ((T - w₀ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) = 1 := by
    simpa using hT.rank_ker_eq hw₀
  obtain ⟨e₀, he₀, hker₀⟩ := exists_unit_span_of_rank_eq_one hrank
  obtain ⟨r, hr, hrδ, hγ, _, _⟩ :=
    IsCowenDouglas.exists_canonical_holomorphicSpanningSection_ball hT hδ hball he₀ hker₀
  exact ⟨r, hr, (Metric.ball_subset_ball hrδ).trans hball, _, hγ⟩

/-- **Sub-domain eigenbundle span density.** If `T ∈ B_1(Ω)` on a preconnected open set `Ω ⊆ ℂ`
and `U ⊆ Ω` is any nonempty open subset, then `⨆ z ∈ U, ker (T - z • 1)` is already dense in `H`. -/
theorem IsCowenDouglas.topologicalClosure_iSup_ker_subset_eq_top {Ω U : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas 1 Ω T) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hU_sub : U ⊆ Ω) (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    (⨆ z ∈ U,
      LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)).topologicalClosure = ⊤ := by
  let K : ℂ → Submodule ℂ H := fun z ↦ LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro v hv
  have hvU (z : ℂ) (hz : z ∈ U) : v ∈ (K z)ᗮ := fun x hx ↦
    (Submodule.mem_orthogonal _ _).mp hv x
      (Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz hx))
  let W : Set ℂ := {w ∈ Ω | ∀ᶠ z in 𝓝 w, v ∈ (K z)ᗮ}
  let V : Set ℂ := {w ∈ Ω | ¬ ∀ᶠ z in 𝓝 w, v ∈ (K z)ᗮ}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwΩ, hw⟩
    filter_upwards [hΩ.mem_nhds hwΩ, hw.eventually_nhds] with z hzΩ hz
    exact ⟨hzΩ, hz⟩
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwΩ, hnw⟩
    obtain ⟨r, hr, hrΩ, γ, hγ⟩ :=
      IsCowenDouglas.exists_isHolomorphicSpanningSection_ball hT hΩ hwΩ
    refine ⟨r, hr, fun z hz ↦ ⟨hrΩ hz, fun hz_ev ↦ hnw ?_⟩⟩
    let g : ℂ → ℂ := fun ζ ↦ ⟪v, γ ζ⟫_ℂ
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball w r) :=
      DifferentiableOn.analyticOnNhd
        ((innerSL ℂ v).differentiable.comp_differentiableOn hγ.differentiableOn)
        Metric.isOpen_ball
    have hg_ev : g =ᶠ[𝓝 z] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz, hz_ev] with ζ hζ hζ_orth
      dsimp only [g]
      exact inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal _ _).mp hζ_orth (γ ζ) (hγ.mem_ker hζ))
    have hg_zero := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball w r).isPreconnected hz hg_ev
    filter_upwards [Metric.ball_mem_nhds w hr] with ζ hζ
    dsimp only [K]
    rw [hγ.ker_eq hζ, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hgζ : ⟪v, γ ζ⟫_ℂ = 0 := hg_zero hζ
    exact hgζ
  have hdisj : Disjoint W V := Set.disjoint_left.mpr fun _ hw hv' ↦ hv'.2 hw.2
  have hunion : Ω ⊆ W ∪ V := fun w hw ↦ by
    by_cases h : ∀ᶠ z in 𝓝 w, v ∈ (K z)ᗮ
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  obtain ⟨u₀, hu₀⟩ := hU_ne
  have hne : (Ω ∩ W).Nonempty := ⟨u₀, hU_sub hu₀, hU_sub hu₀,
    Filter.eventually_of_mem (hU_open.mem_nhds hu₀) fun z hz ↦ hvU z hz⟩
  have hΩW : Ω ⊆ W := hconn.subset_left_of_subset_union hW_open hV_open hdisj hunion hne
  have hvΩ : v ∈ (⨆ w ∈ Ω, K w)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    refine Submodule.iSup_induction (fun w ↦ ⨆ (_ : w ∈ Ω), K w)
      (motive := fun y ↦ ⟪y, v⟫_ℂ = 0) hx
      (fun w y hy ↦ ?_) (inner_zero_left v)
      (fun x₁ x₂ hx₁ hx₂ ↦ by rw [inner_add_left, hx₁, hx₂, add_zero])
    by_cases hw : w ∈ Ω
    · rw [iSup_pos hw] at hy
      exact (Submodule.mem_orthogonal _ _).mp (hΩW hw).2.self_of_nhds y hy
    · rw [iSup_neg hw, Submodule.mem_bot] at hy
      rw [hy, inner_zero_left]
  have hbot : (⨆ w ∈ Ω, K w)ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp hT.topologicalClosure_iSup_ker_eq_top
  rw [hbot, Submodule.mem_bot] at hvΩ
  exact hvΩ

/-- Restriction of a rank-one Cowen–Douglas operator on a preconnected open set `Ω` to any
nonempty open subset `U ⊆ Ω` remains in `B_1(U)`. -/
theorem IsCowenDouglas.mono_of_isPreconnected {Ω U : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas 1 Ω T) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hU_sub : U ⊆ Ω) (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    IsCowenDouglas 1 U T :=
  isCowenDouglas_iff.mpr
    ⟨hU_sub.trans hT.subset_spectrum,
      fun _ hz ↦ hT.range_sub_smul_eq_top (hU_sub hz),
      IsCowenDouglas.topologicalClosure_iSup_ker_subset_eq_top hT hΩ hconn hU_sub hU_open hU_ne,
      fun _ hz ↦ hT.rank_ker_eq (hU_sub hz)⟩

/-- The `ℂ`-linear span of the values of any holomorphic spanning section of `T ∈ B_1(Ω)` over a
nonempty open subset `U ⊆ Ω` (`Ω` open and preconnected) is dense in `H`. -/
theorem IsHolomorphicSpanningSection.topologicalClosure_span_image_eq_top
    {Ω U : Set ℂ} {T : H →L[ℂ] H} {γ : ℂ → H}
    (hγ : T.IsHolomorphicSpanningSection U γ) (hT : IsCowenDouglas 1 Ω T)
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hU_sub : U ⊆ Ω)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    (Submodule.span ℂ (γ '' U)).topologicalClosure = ⊤ := by
  have hEq : Submodule.span ℂ (γ '' U) =
      ⨆ z ∈ U, LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz (hγ.mem_ker hz))
    · refine iSup₂_le fun z hz ↦ ?_
      rw [hγ.ker_eq hz, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨z, hz, rfl⟩
  rw [hEq]
  exact IsCowenDouglas.topologicalClosure_iSup_ker_subset_eq_top hT hΩ hconn hU_sub hU_open hU_ne

end Complete

end HolomorphicSpanningSection

end ContinuousLinearMap

/-! ### Section 3: Scalar Chern Curvature, Gauge Invariance, and Planar Laplacian Identity -/

namespace Complex

/-- For any `C²` real-valued function `f : ℂ → ℝ` at `z : ℂ`, the sum of iterated coordinate second
derivatives `∂_x² f(z) + ∂_y² f(z)` equals the intrinsic inner-product Laplacian `Δ f z`. -/
theorem deriv_deriv_re_add_deriv_deriv_im_eq_laplacian {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    deriv (fun x : ℝ ↦ deriv (fun u : ℝ ↦ f (u + z.im * Complex.I)) x) z.re +
      deriv (fun y : ℝ ↦ deriv (fun v : ℝ ↦ f (z.re + v * Complex.I)) y) z.im =
      Laplacian.laplacian f z := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdiff_nhds : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
    (hf.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt two_ne_zero
  let ι₁ : ℝ → ℂ := fun u ↦ (u : ℂ) + (z.im : ℂ) * Complex.I
  let ι₂ : ℝ → ℂ := fun v ↦ (z.re : ℂ) + (v : ℂ) * Complex.I
  have hι₁_z : ι₁ z.re = z := re_add_im z
  have hι₂_z : ι₂ z.im = z := re_add_im z
  have hι₁_deriv (u : ℝ) : HasDerivAt ι₁ 1 u := by
    simpa [ι₁] using (ofRealCLM.hasDerivAt (x := u)).add_const ((z.im : ℂ) * Complex.I)
  have hι₂_deriv (v : ℝ) : HasDerivAt ι₂ Complex.I v := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) (1 * Complex.I) v :=
      (ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I
    rw [one_mul] at hmul
    simpa [ι₂] using hmul.const_add (z.re : ℂ)
  have hev₁ : (fun x : ℝ ↦ deriv (fun u : ℝ ↦ f (ι₁ u)) x) =ᶠ[𝓝 z.re]
      fun x : ℝ ↦ fderiv ℝ f (ι₁ x) 1 := by
    have hcont₁ : ContinuousAt ι₁ z.re := (hι₁_deriv z.re).continuousAt
    filter_upwards [hcont₁.preimage_mem_nhds (hι₁_z.symm ▸ hdiff_nhds)] with x hx
    exact (hx.hasFDerivAt.comp_hasDerivAt x (hι₁_deriv x)).deriv
  have hev₂ : (fun y : ℝ ↦ deriv (fun v : ℝ ↦ f (ι₂ v)) y) =ᶠ[𝓝 z.im]
      fun y : ℝ ↦ fderiv ℝ f (ι₂ y) Complex.I := by
    have hcont₂ : ContinuousAt ι₂ z.im := (hι₂_deriv z.im).continuousAt
    filter_upwards [hcont₂.preimage_mem_nhds (hι₂_z.symm ▸ hdiff_nhds)] with y hy
    exact (hy.hasFDerivAt.comp_hasDerivAt y (hι₂_deriv y)).deriv
  have hd₁ : HasDerivAt (fun x : ℝ ↦ fderiv ℝ f (ι₁ x) 1)
      (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1) z.re := by
    have hg₁ : HasFDerivAt (fun w ↦ fderiv ℝ f w 1)
        (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z) (ι₁ z.re) := by
      rw [hι₁_z]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).differentiableAt.comp z hf').hasFDerivAt
    exact hg₁.comp_hasDerivAt z.re (hι₁_deriv z.re)
  have hd₂ : HasDerivAt (fun y : ℝ ↦ fderiv ℝ f (ι₂ y) Complex.I)
      (fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I) z.im := by
    have hg₂ : HasFDerivAt (fun w ↦ fderiv ℝ f w Complex.I)
        (fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z) (ι₂ z.im) := by
      rw [hι₂_z]
      exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).differentiableAt.comp z hf').hasFDerivAt
    exact hg₂.comp_hasDerivAt z.im (hι₂_deriv z.im)
  rw [hev₁.deriv_eq, hd₁.deriv, hev₂.deriv_eq, hd₂.deriv,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hf']

end Complex

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

section SectionCurvature

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- **Scalar Chern curvature** of a section `γ : ℂ → H` at `z : ℂ`:
`𝒦(γ)(z) = -(‖γ z‖² * ‖deriv γ z‖² - ‖⟪γ z, deriv γ z⟫_ℂ‖²) / ‖γ z‖⁴`, corresponding to
`-∂_{z̄} (‖γ(z)‖⁻² ∂_z ‖γ(z)‖²)` for nonvanishing holomorphic `γ`. -/
def sectionCurvature (γ : ℂ → H) (z : ℂ) : ℝ :=
  -(‖γ z‖ ^ 2 * ‖deriv γ z‖ ^ 2 - ‖⟪γ z, deriv γ z⟫_ℂ‖ ^ 2) / ‖γ z‖ ^ 4

theorem sectionCurvature_def (γ : ℂ → H) (z : ℂ) :
    sectionCurvature γ z =
      -(‖γ z‖ ^ 2 * ‖deriv γ z‖ ^ 2 - ‖⟪γ z, deriv γ z⟫_ℂ‖ ^ 2) / ‖γ z‖ ^ 4 := by rfl

/-- Cauchy–Schwarz implies that `sectionCurvature γ z ≤ 0` at every point `z : ℂ`. -/
theorem sectionCurvature_nonpos (γ : ℂ → H) (z : ℂ) : sectionCurvature γ z ≤ 0 := by
  rw [sectionCurvature_def]
  have hcs : ‖⟪γ z, deriv γ z⟫_ℂ‖ ^ 2 ≤ ‖γ z‖ ^ 2 * ‖deriv γ z‖ ^ 2 := by
    calc ‖⟪γ z, deriv γ z⟫_ℂ‖ ^ 2
        ≤ (‖γ z‖ * ‖deriv γ z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (γ z) (deriv γ z)) 2
      _ = ‖γ z‖ ^ 2 * ‖deriv γ z‖ ^ 2 := mul_pow _ _ 2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Local congruence of `sectionCurvature` under `=ᶠ[𝓝 z]`. -/
theorem sectionCurvature_congr_nhds {γ₁ γ₂ : ℂ → H} {z : ℂ} (h : γ₁ =ᶠ[𝓝 z] γ₂) :
    sectionCurvature γ₁ z = sectionCurvature γ₂ z := by
  rw [sectionCurvature_def, sectionCurvature_def, h.self_of_nhds, h.deriv_eq]

private lemma gram_det_eq_re (u v : H) :
    ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2 =
      (⟪u, u⟫_ℂ * ⟪v, v⟫_ℂ - ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ).re := by
  have hu : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have huv : ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm v u, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hu, hv, huv]
  norm_cast

private lemma gram_det_smul_add (c d : ℂ) (u v : H) :
    ‖c • u‖ ^ 2 * ‖c • v + d • u‖ ^ 2 - ‖⟪c • u, c • v + d • u⟫_ℂ‖ ^ 2 =
      ‖c‖ ^ 4 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
  rw [gram_det_eq_re, gram_det_eq_re]
  have halg : ⟪c • u, c • u⟫_ℂ * ⟪c • v + d • u, c • v + d • u⟫_ℂ -
      ⟪c • u, c • v + d • u⟫_ℂ * ⟪c • v + d • u, c • u⟫_ℂ =
      ((star c * c) ^ 2) * (⟪u, u⟫_ℂ * ⟪v, v⟫_ℂ - ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply]
    ring
  have hc : (star c * c) ^ 2 = ((‖c‖ ^ 4 : ℝ) : ℂ) := by
    have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_mul']
      push_cast; rfl
    rw [hcc]
    push_cast
    ring
  rw [halg, hc, Complex.re_ofReal_mul]

/-- **Holomorphic scalar gauge invariance of `sectionCurvature`.** Multiplying a complex
differentiable section `γ : ℂ → H` by a complex differentiable scalar function `φ : ℂ → ℂ` with
`φ z ≠ 0` leaves `sectionCurvature` unchanged at `z`. -/
theorem sectionCurvature_smul_congr {γ : ℂ → H} {φ : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℂ φ z) (hγ : DifferentiableAt ℂ γ z) (hφz : φ z ≠ 0) :
    sectionCurvature (fun w ↦ φ w • γ w) z = sectionCurvature γ z := by
  have hd : deriv (fun w ↦ φ w • γ w) z = φ z • deriv γ z + deriv φ z • γ z := by
    simpa [add_comm] using (hφ.hasDerivAt.fun_smul hγ.hasDerivAt).deriv
  rw [sectionCurvature_def, sectionCurvature_def, hd, gram_det_smul_add, norm_smul, mul_pow]
  have hc4 : ‖φ z‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hφz)
  rw [neg_div, neg_div, mul_div_mul_left _ _ hc4]

/-- Linear isometric equivalences preserve `sectionCurvature` at every point. -/
theorem sectionCurvature_comp_linearIsometryEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂) (γ : ℂ → H₁) (z : ℂ) :
    sectionCurvature (fun w ↦ U (γ w)) z = sectionCurvature γ z := by
  have hd : deriv (fun w ↦ U (γ w)) z = U (deriv γ z) := by
    by_cases hγ : DifferentiableAt ℂ γ z
    · exact ((U : H₁ →L[ℂ] H₂).hasFDerivAt.comp_hasDerivAt z hγ.hasDerivAt).deriv
    · have hUγ : ¬ DifferentiableAt ℂ (fun w ↦ U (γ w)) z := fun h ↦ by
        have hEq : (⇑U.symm ∘ fun w ↦ U (γ w)) = γ := funext fun w ↦ U.symm_apply_apply (γ w)
        exact hγ (hEq ▸ ((U.symm : H₂ →L[ℂ] H₁).differentiableAt.comp z h))
      rw [deriv_zero_of_not_differentiableAt hUγ, deriv_zero_of_not_differentiableAt hγ, map_zero]
  rw [sectionCurvature_def, sectionCurvature_def, hd, U.norm_map, U.norm_map, U.inner_map_map]

private lemma hasFDerivAt_norm_sq_of_hasDerivAt {γ : ℂ → H} {z : ℂ} {u' : H}
    (hγ : HasDerivAt γ u' z) :
    HasFDerivAt (fun w ↦ ‖γ w‖ ^ 2)
      (Complex.reCLM.comp
        ((fderivInnerCLM ℂ (γ z, γ z)).comp
          (((ContinuousLinearMap.toSpanSingleton ℂ u').restrictScalars ℝ).prod
            ((ContinuousLinearMap.toSpanSingleton ℂ u').restrictScalars ℝ)))) z := by
  have hR : HasFDerivAt γ ((ContinuousLinearMap.toSpanSingleton ℂ u').restrictScalars ℝ) z :=
    hγ.hasFDerivAt.restrictScalars ℝ
  have hinner := Complex.reCLM.hasFDerivAt.comp z (hR.inner (𝕜 := ℂ) hR)
  have hEq : (Complex.reCLM ∘ fun t ↦ ⟪γ t, γ t⟫_ℂ) = fun w ↦ ‖γ w‖ ^ 2 := by
    ext w
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (γ w)
  rwa [hEq] at hinner

private lemma fderiv_log_norm_sq_apply {γ : ℂ → H} {z : ℂ}
    (hγ : DifferentiableAt ℂ γ z) (hγz : γ z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun w ↦ Real.log (‖γ w‖ ^ 2)) z v =
      (‖γ z‖ ^ 2)⁻¹ * (2 * (v * ⟪γ z, deriv γ z⟫_ℂ).re) := by
  have hsq := hasFDerivAt_norm_sq_of_hasDerivAt hγ.hasDerivAt
  have hne : ‖γ z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hγz)
  have hlog := hsq.log hne
  rw [hlog.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, fderivInnerCLM_apply, Complex.reCLM_apply,
    inner_smul_left, inner_smul_right, smul_eq_mul]
  congr 1
  have hconj : star v * ⟪deriv γ z, γ z⟫_ℂ = star (v * ⟪γ z, deriv γ z⟫_ℂ) := by
    rw [star_mul, ← inner_conj_symm (γ z) (deriv γ z), starRingEnd_apply, star_star, mul_comm]
  rw [show (starRingEnd ℂ) v * ⟪deriv γ z, γ z⟫_ℂ = star v * ⟪deriv γ z, γ z⟫_ℂ from rfl, hconj]
  set ξ : ℂ := v * ⟪γ z, deriv γ z⟫_ℂ
  change (ξ + star ξ).re = 2 * ξ.re
  simp [Complex.add_re, Complex.conj_re, two_mul]

private lemma wirtinger_inner_holomorphic {u v : ℂ → H} {z : ℂ} {u' v' : H}
    (hu : HasDerivAt u u' z) (hv : HasDerivAt v v' z) :
    fderiv ℝ (fun w ↦ ⟪u w, v w⟫_ℂ) z 1 -
      Complex.I * fderiv ℝ (fun w ↦ ⟪u w, v w⟫_ℂ) z Complex.I = 2 * ⟪u z, v'⟫_ℂ := by
  have huR : HasFDerivAt u ((ContinuousLinearMap.toSpanSingleton ℂ u').restrictScalars ℝ) z :=
    hu.hasFDerivAt.restrictScalars ℝ
  have hvR : HasFDerivAt v ((ContinuousLinearMap.toSpanSingleton ℂ v').restrictScalars ℝ) z :=
    hv.hasFDerivAt.restrictScalars ℝ
  rw [(huR.inner (𝕜 := ℂ) hvR).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    fderivInnerCLM_apply, one_smul, inner_smul_left, inner_smul_right, Complex.conj_I]
  linear_combination ⟪u', v z⟫_ℂ * Complex.I_mul_I - ⟪u z, v'⟫_ℂ * Complex.I_mul_I

private lemma smoothOn_norm_sq_of_differentiableOn [CompleteSpace H] {U : Set ℂ} (hU : IsOpen U)
    {γ : ℂ → H} (hγ : DifferentiableOn ℂ γ U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w ↦ ‖γ w‖ ^ 2) U := by
  have hγ_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ U :=
    ((hγ.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ
  have hEq : (fun w ↦ ‖γ w‖ ^ 2) = fun w ↦ Complex.reCLM ⟪γ w, γ w⟫_ℂ := by
    ext w
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (γ w)).symm
  rw [hEq]
  exact Complex.reCLM.contDiff.comp_contDiffOn (hγ_cd.inner ℂ hγ_cd)

/-- **Planar Laplacian identity for `sectionCurvature`.** For a complex differentiable map
`γ : ℂ → H` into a complete complex Hilbert space on an open set `U ⊆ ℂ` and `z ∈ U` with
`γ z ≠ 0`, `-(1 / 4) * Δ (log ‖γ(·)‖²) z = sectionCurvature γ z`. -/
theorem sectionCurvature_eq_neg_quarter_laplacian_log_norm_sq [CompleteSpace H] {U : Set ℂ}
    (hU : IsOpen U) {γ : ℂ → H} (hγ : DifferentiableOn ℂ γ U) {z : ℂ} (hz : z ∈ U)
    (hγz : γ z ≠ 0) :
    -(1 / 4 : ℝ) * Laplacian.laplacian (fun w ↦ Real.log (‖γ w‖ ^ 2)) z =
      sectionCurvature γ z := by
  set L : ℂ → ℝ := fun w ↦ Real.log (‖γ w‖ ^ 2)
  have hsq_ne : ‖γ z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hγz)
  have hsq_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w ↦ ‖γ w‖ ^ 2) z :=
    (smoothOn_norm_sq_of_differentiableOn hU hγ).contDiffAt (hU.mem_nhds hz)
  have h2_le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h1_le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hL_c2 : ContDiffAt ℝ 2 L z := (hsq_cd.log hsq_ne).of_le h2_le
  have hL' : DifferentiableAt ℝ (fderiv ℝ L) z :=
    (hL_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  set Φ : ℂ → ℂ := fun w ↦ ((‖γ w‖ ^ 2)⁻¹ : ℝ) • ⟪deriv γ w, γ w⟫_ℂ
  have hγ_cont : ContinuousAt γ z := (hγ.differentiableAt (hU.mem_nhds hz)).continuousAt
  have hev_ne : ∀ᶠ w in 𝓝 z, w ∈ U ∧ γ w ≠ 0 :=
    Filter.inter_mem (hU.mem_nhds hz) (hγ_cont.eventually_ne hγz)
  have hev1 : (fun w ↦ fderiv ℝ L w 1) =ᶠ[𝓝 z] fun w ↦ 2 * (Φ w).re := by
    filter_upwards [hev_ne] with w ⟨hwU, hw_ne⟩
    rw [fderiv_log_norm_sq_apply (hγ.differentiableAt (hU.mem_nhds hwU)) hw_ne 1, one_mul]
    simp only [Φ, Complex.real_smul, Complex.re_ofReal_mul, ← inner_conj_symm (deriv γ w) (γ w),
      Complex.conj_re]
    ring
  have hevI : (fun w ↦ fderiv ℝ L w Complex.I) =ᶠ[𝓝 z] fun w ↦ 2 * (Φ w).im := by
    filter_upwards [hev_ne] with w ⟨hwU, hw_ne⟩
    rw [fderiv_log_norm_sq_apply (hγ.differentiableAt (hU.mem_nhds hwU)) hw_ne Complex.I]
    simp only [Φ, Complex.real_smul, Complex.im_ofReal_mul, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, ← inner_conj_symm (deriv γ w) (γ w),
      Complex.conj_im]
    ring
  have hγ'_diff : DifferentiableOn ℂ (deriv γ) U := hγ.deriv hU
  have hγ_at : HasDerivAt γ (deriv γ z) z :=
    (hγ.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hγ'_at : HasDerivAt (deriv γ) (deriv (deriv γ) z) z :=
    (hγ'_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  let N : ℂ → ℂ := fun w ↦ ⟪deriv γ w, γ w⟫_ℂ
  let r : ℂ → ℝ := fun w ↦ (‖γ w‖ ^ 2)⁻¹
  have hN_diff : DifferentiableAt ℝ N z :=
    ((hγ'_at.hasFDerivAt.restrictScalars ℝ).inner (𝕜 := ℂ)
      (hγ_at.hasFDerivAt.restrictScalars ℝ)).differentiableAt
  have hr_diff : DifferentiableAt ℝ r z :=
    ((hsq_cd.of_le h1_le : ContDiffAt ℝ 1 _ z).differentiableAt one_ne_zero).inv hsq_ne
  have hΦ_fderiv : HasFDerivAt Φ
      ((r z) • fderiv ℝ N z + (fderiv ℝ r z).smulRight (N z)) z :=
    hr_diff.hasFDerivAt.smul hN_diff.hasFDerivAt
  have hΦ_diff : DifferentiableAt ℝ Φ z := hΦ_fderiv.differentiableAt
  have h1_eq : fderiv ℝ (fun w ↦ fderiv ℝ L w 1) z 1 = 2 * (fderiv ℝ Φ z 1).re := by
    have hre : DifferentiableAt ℝ (fun w ↦ (Φ w).re) z :=
      Complex.reCLM.differentiableAt.comp z hΦ_diff
    have hre' : fderiv ℝ (fun w ↦ (Φ w).re) z = Complex.reCLM.comp (fderiv ℝ Φ z) :=
      (Complex.reCLM.hasFDerivAt.comp z hΦ_diff.hasFDerivAt).fderiv
    rw [hev1.fderiv_eq, fderiv_const_mul hre, hre']
    simp
  have hI_eq : fderiv ℝ (fun w ↦ fderiv ℝ L w Complex.I) z Complex.I =
      2 * (fderiv ℝ Φ z Complex.I).im := by
    have him : DifferentiableAt ℝ (fun w ↦ (Φ w).im) z :=
      Complex.imCLM.differentiableAt.comp z hΦ_diff
    have him' : fderiv ℝ (fun w ↦ (Φ w).im) z = Complex.imCLM.comp (fderiv ℝ Φ z) :=
      (Complex.imCLM.hasFDerivAt.comp z hΦ_diff.hasFDerivAt).fderiv
    rw [hevI.fderiv_eq, fderiv_const_mul him, him']
    simp
  have hdiv : (fderiv ℝ Φ z 1).re + (fderiv ℝ Φ z Complex.I).im =
      (fderiv ℝ Φ z 1 - Complex.I * fderiv ℝ Φ z Complex.I).re := by
    simp [Complex.sub_re, Complex.mul_re]
  have hr_fderiv_eq : fderiv ℝ r z =
      -((‖γ z‖ ^ 2) ^ 2)⁻¹ • fderiv ℝ (fun w ↦ ‖γ w‖ ^ 2) z := by
    have hsq_d : DifferentiableAt ℝ (fun w ↦ ‖γ w‖ ^ 2) z :=
      (hasFDerivAt_norm_sq_of_hasDerivAt hγ_at).differentiableAt
    exact ((hasDerivAt_inv hsq_ne).comp_hasFDerivAt z hsq_d.hasFDerivAt).fderiv
  have hsq_1 : fderiv ℝ (fun w ↦ ‖γ w‖ ^ 2) z 1 = 2 * (⟪γ z, deriv γ z⟫_ℂ).re := by
    have h := fderiv_log_norm_sq_apply hγ_at.differentiableAt hγz 1
    have hlog := ((hasFDerivAt_norm_sq_of_hasDerivAt hγ_at).differentiableAt.hasFDerivAt.log
      hsq_ne).fderiv
    rw [hlog] at h
    simp only [smul_apply, smul_eq_mul, one_mul] at h
    exact mul_left_cancel₀ (inv_ne_zero hsq_ne) h
  have hsq_I : fderiv ℝ (fun w ↦ ‖γ w‖ ^ 2) z Complex.I = -2 * (⟪γ z, deriv γ z⟫_ℂ).im := by
    have h := fderiv_log_norm_sq_apply hγ_at.differentiableAt hγz Complex.I
    have hlog := ((hasFDerivAt_norm_sq_of_hasDerivAt hγ_at).differentiableAt.hasFDerivAt.log
      hsq_ne).fderiv
    rw [hlog] at h
    simp only [smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub] at h
    linarith [mul_left_cancel₀ (inv_ne_zero hsq_ne) h]
  have hwirt_N := wirtinger_inner_holomorphic hγ'_at hγ_at
  have hwirt_Φ : (fderiv ℝ Φ z 1 - Complex.I * fderiv ℝ Φ z Complex.I).re =
      2 * (‖γ z‖ ^ 2 * ‖deriv γ z‖ ^ 2 - ‖⟪γ z, deriv γ z⟫_ℂ‖ ^ 2) / ‖γ z‖ ^ 4 := by
    rw [hΦ_fderiv.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
    have hrw : (r z : ℂ) * fderiv ℝ N z 1 + (fderiv ℝ r z 1 : ℂ) * N z -
        Complex.I * ((r z : ℂ) * fderiv ℝ N z Complex.I +
          (fderiv ℝ r z Complex.I : ℂ) * N z) =
        (r z : ℂ) * (fderiv ℝ N z 1 - Complex.I * fderiv ℝ N z Complex.I) +
          ((fderiv ℝ r z 1 : ℂ) - Complex.I * (fderiv ℝ r z Complex.I : ℂ)) * N z := by ring
    have hself' : ⟪deriv γ z, deriv γ z⟫_ℂ = ((‖deriv γ z‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hrw, hwirt_N, hr_fderiv_eq]
    simp only [smul_apply, smul_eq_mul, hsq_1, hsq_I, r, N, hself']
    have hr_c : (((-((‖γ z‖ ^ 2) ^ 2)⁻¹ * (2 * (⟪γ z, deriv γ z⟫_ℂ).re) : ℝ) : ℂ) -
        Complex.I * ((-((‖γ z‖ ^ 2) ^ 2)⁻¹ * (-2 * (⟪γ z, deriv γ z⟫_ℂ).im) : ℝ) : ℂ)) =
        -((2 * (‖γ z‖ ^ 4)⁻¹ : ℝ) : ℂ) * ⟪γ z, deriv γ z⟫_ℂ := by
      apply Complex.ext <;> simp <;> ring_nf
    rw [hr_c]
    have hprod : ⟪γ z, deriv γ z⟫_ℂ * ⟪deriv γ z, γ z⟫_ℂ =
        ((‖⟪γ z, deriv γ z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (deriv γ z) (γ z), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hmul : -((2 * (‖γ z‖ ^ 4)⁻¹ : ℝ) : ℂ) * ⟪γ z, deriv γ z⟫_ℂ * ⟪deriv γ z, γ z⟫_ℂ =
        -((2 * (‖γ z‖ ^ 4)⁻¹ : ℝ) : ℂ) * (⟪γ z, deriv γ z⟫_ℂ * ⟪deriv γ z, γ z⟫_ℂ) := by ring
    rw [hmul, hprod]
    have htwo : (2 : ℂ) * ((‖deriv γ z‖ ^ 2 : ℝ) : ℂ) = ((2 * ‖deriv γ z‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [htwo]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hne2 : ‖γ z‖ ≠ 0 := norm_ne_zero_iff.mpr hγz
    field_simp
    ring
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hL', h1_eq, hI_eq]
  have hsum : 2 * (fderiv ℝ Φ z 1).re + 2 * (fderiv ℝ Φ z Complex.I).im =
      2 * ((fderiv ℝ Φ z 1).re + (fderiv ℝ Φ z Complex.I).im) := by ring
  rw [hsum, hdiv, hwirt_Φ, sectionCurvature_def]
  ring

/-- **Harmonic log-ratio criterion for equality of scalar curvatures.** For nonvanishing complex
differentiable maps `γ₁ : ℂ → H₁` and `γ₂ : ℂ → H₂` into complete complex Hilbert spaces on an
open set `U ⊆ ℂ`, `sectionCurvature γ₁ = sectionCurvature γ₂` on `U` if and only if
`z ↦ Real.log (‖γ₁ z‖² / ‖γ₂ z‖²)` is harmonic on a neighborhood of `U`. -/
theorem harmonicOnNhd_log_norm_sq_div_iff_sectionCurvature_eq [CompleteSpace H₁] [CompleteSpace H₂]
    {U : Set ℂ} (hU : IsOpen U) {γ₁ : ℂ → H₁} {γ₂ : ℂ → H₂}
    (hγ₁ : DifferentiableOn ℂ γ₁ U) (hγ₂ : DifferentiableOn ℂ γ₂ U)
    (h₁_ne : ∀ z ∈ U, γ₁ z ≠ 0) (h₂_ne : ∀ z ∈ U, γ₂ z ≠ 0) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log (‖γ₁ z‖ ^ 2 / ‖γ₂ z‖ ^ 2)) U ↔
      ∀ z ∈ U, sectionCurvature γ₁ z = sectionCurvature γ₂ z := by
  let L₁ : ℂ → ℝ := fun z ↦ Real.log (‖γ₁ z‖ ^ 2)
  let L₂ : ℂ → ℝ := fun z ↦ Real.log (‖γ₂ z‖ ^ 2)
  let g : ℂ → ℝ := fun z ↦ Real.log (‖γ₁ z‖ ^ 2 / ‖γ₂ z‖ ^ 2)
  have h2_le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hL₁_c2 (z : ℂ) (hz : z ∈ U) : ContDiffAt ℝ 2 L₁ z :=
    (((smoothOn_norm_sq_of_differentiableOn hU hγ₁).contDiffAt (hU.mem_nhds hz)).log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h₁_ne z hz)))).of_le h2_le
  have hL₂_c2 (z : ℂ) (hz : z ∈ U) : ContDiffAt ℝ 2 L₂ z :=
    (((smoothOn_norm_sq_of_differentiableOn hU hγ₂).contDiffAt (hU.mem_nhds hz)).log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h₂_ne z hz)))).of_le h2_le
  have hg_eq_sub : ∀ z ∈ U, g z = (L₁ - L₂) z := fun z hz ↦
    Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h₁_ne z hz)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h₂_ne z hz)))
  have hlap_sub (z : ℂ) (hz : z ∈ U) :
      Laplacian.laplacian g z = 4 * (sectionCurvature γ₂ z - sectionCurvature γ₁ z) := by
    have hev : g =ᶠ[𝓝 z] L₁ - L₂ :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hg_eq_sub w hw
    have hc1 := sectionCurvature_eq_neg_quarter_laplacian_log_norm_sq hU hγ₁ hz (h₁_ne z hz)
    have hc2 := sectionCurvature_eq_neg_quarter_laplacian_log_norm_sq hU hγ₂ hz (h₂_ne z hz)
    rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
      (hL₁_c2 z hz).laplacian_sub (hL₂_c2 z hz)]
    change Laplacian.laplacian L₁ z - Laplacian.laplacian L₂ z = _
    linarith
  constructor
  · intro hharm z hz
    have hzero : Laplacian.laplacian g z = 0 := (hharm z hz).2.self_of_nhds
    rw [hlap_sub z hz] at hzero
    linarith
  · intro heq z hz
    have hev_g : g =ᶠ[𝓝 z] L₁ - L₂ :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hg_eq_sub w hw
    refine ⟨((hL₁_c2 z hz).sub (hL₂_c2 z hz)).congr_of_eventuallyEq hev_g, ?_⟩
    filter_upwards [hU.mem_nhds hz] with w hw
    change Laplacian.laplacian g w = 0
    rw [hlap_sub w hw, heq w hw, sub_self, mul_zero]

end SectionCurvature

section CowenDouglasCurvature

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- **Intrinsic Cowen–Douglas scalar curvature** `𝒦_T(w)` of a bounded operator `T : H →L[ℂ] H` at
`w : ℂ`, defined without section choices as
`-‖canonicalRightInverse (T - w • 1) ∘L (ker (T - w • 1)).starProjection‖²`. For `T ∈ B_1(Ω)` and
any holomorphic spanning section `γ` near `w ∈ Ω`, this equals `sectionCurvature γ w`. -/
def cowenDouglasScalarCurvature (T : H →L[ℂ] H) (w : ℂ) : ℝ :=
  let A : H →L[ℂ] H := T - w • (1 : H →L[ℂ] H);
  let _ : CompleteSpace ↥(LinearMap.ker (A : H →ₗ[ℂ] H)) := A.isClosed_ker.completeSpace_coe;
  -‖canonicalRightInverse A ∘L (LinearMap.ker (A : H →ₗ[ℂ] H)).starProjection‖ ^ 2

theorem cowenDouglasScalarCurvature_def (T : H →L[ℂ] H) (w : ℂ) :
    T.cowenDouglasScalarCurvature w =
      let A : H →L[ℂ] H := T - w • (1 : H →L[ℂ] H);
      let _ : CompleteSpace ↥(LinearMap.ker (A : H →ₗ[ℂ] H)) := A.isClosed_ker.completeSpace_coe;
      -‖canonicalRightInverse A ∘L (LinearMap.ker (A : H →ₗ[ℂ] H)).starProjection‖ ^ 2 := by rfl

/-- `cowenDouglasScalarCurvature T w ≤ 0` for every operator `T` and every `w : ℂ`. -/
theorem cowenDouglasScalarCurvature_nonpos (T : H →L[ℂ] H) (w : ℂ) :
    T.cowenDouglasScalarCurvature w ≤ 0 := by
  rw [cowenDouglasScalarCurvature_def]
  exact neg_nonpos.mpr (sq_nonneg _)

omit [CompleteSpace H] [CompleteSpace H'] in
private lemma ringInverse_conj_cle (e : H ≃L[ℂ] H') (B : H →L[ℂ] H) :
    Ring.inverse ((e : H →L[ℂ] H') ∘L B ∘L (e.symm : H' →L[ℂ] H)) =
      (e : H →L[ℂ] H') ∘L Ring.inverse B ∘L (e.symm : H' →L[ℂ] H) := by
  let φ : (H →L[ℂ] H) ≃+* (H' →L[ℂ] H') :=
    { toFun := fun M ↦ (e : H →L[ℂ] H') ∘L M ∘L (e.symm : H' →L[ℂ] H)
      invFun := fun N ↦ (e.symm : H' →L[ℂ] H) ∘L N ∘L (e : H →L[ℂ] H')
      left_inv := fun M ↦ by ext x; simp
      right_inv := fun N ↦ by ext y; simp
      map_mul' := fun M₁ M₂ ↦ by ext y; simp [mul_def]
      map_add' := fun M₁ M₂ ↦ by ext y; simp }
  change Ring.inverse (φ B) = φ (Ring.inverse B)
  by_cases hB : IsUnit B
  · obtain ⟨u, rfl⟩ := hB
    let u' : (H' →L[ℂ] H')ˣ := Units.map φ.toMonoidHom u
    have hu' : (u' : H' →L[ℂ] H') = φ (u : H →L[ℂ] H) := rfl
    rw [← hu', Ring.inverse_unit, Ring.inverse_unit]
    rfl
  · have hφB : ¬ IsUnit (φ B) := fun h ↦ hB (by simpa using h.map φ.symm.toMonoidHom)
    rw [Ring.inverse_non_unit _ hφB, Ring.inverse_non_unit _ hB, map_zero]

omit [CompleteSpace H] [CompleteSpace H'] in
private lemma opNorm_conj_lie (U : H ≃ₗᵢ[ℂ] H') (M : H →L[ℂ] H) :
    ‖(U : H →L[ℂ] H') ∘L M ∘L (U.symm : H' →L[ℂ] H)‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg M) fun y ↦ ?_
    change ‖U (M (U.symm y))‖ ≤ ‖M‖ * ‖y‖
    rw [U.norm_map, ← U.symm.norm_map y]
    exact M.le_opNorm (U.symm y)
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h := ((U : H →L[ℂ] H') ∘L M ∘L (U.symm : H' →L[ℂ] H)).le_opNorm (U x)
    change ‖U (M (U.symm (U x)))‖ ≤ _ * ‖U x‖ at h
    rwa [U.symm_apply_apply, U.norm_map, U.norm_map] at h

/-- **Unitary invariance of `cowenDouglasScalarCurvature`.** Conjugating `T` by any linear
isometric equivalence `U : H ≃ₗᵢ[ℂ] H'` preserves `cowenDouglasScalarCurvature` at every `w : ℂ`. -/
theorem cowenDouglasScalarCurvature_unitary_conj (U : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) (w : ℂ) :
    ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)).cowenDouglasScalarCurvature w =
      T.cowenDouglasScalarCurvature w := by
  set A : H →L[ℂ] H := T - w • (1 : H →L[ℂ] H)
  set A' : H' →L[ℂ] H' :=
    ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) - w • (1 : H' →L[ℂ] H')
  let _ : CompleteSpace ↥(LinearMap.ker (A : H →ₗ[ℂ] H)) := A.isClosed_ker.completeSpace_coe
  let _ : CompleteSpace ↥(LinearMap.ker (A' : H' →ₗ[ℂ] H')) := A'.isClosed_ker.completeSpace_coe
  have hA' : A' = (U : H →L[ℂ] H') ∘L A ∘L (U.symm : H' →L[ℂ] H) := by ext y; simp [A, A']
  have hadj : A'† = (U : H →L[ℂ] H') ∘L (A†) ∘L (U.symm : H' →L[ℂ] H) := by
    refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
    rw [hA']
    change ⟪U ((A†) (U.symm x)), y⟫_ℂ = ⟪x, U (A (U.symm y))⟫_ℂ
    rw [← U.apply_symm_apply y, U.inner_map_map, adjoint_inner_left, ← U.inner_map_map,
      U.apply_symm_apply, U.apply_symm_apply]
  have hR' : canonicalRightInverse A' =
      (U : H →L[ℂ] H') ∘L canonicalRightInverse A ∘L (U.symm : H' →L[ℂ] H) := by
    have hcomp : A' ∘L A'† =
        (U.toContinuousLinearEquiv : H →L[ℂ] H') ∘L (A ∘L A†) ∘L
          (U.toContinuousLinearEquiv.symm : H' →L[ℂ] H) := by
      rw [hadj, hA']
      ext y
      simp
    rw [canonicalRightInverse_def, canonicalRightInverse_def, hcomp, hadj,
      ringInverse_conj_cle U.toContinuousLinearEquiv (A ∘L A†)]
    ext y
    simp
  have hP' : (LinearMap.ker (A' : H' →ₗ[ℂ] H')).starProjection =
      (U : H →L[ℂ] H') ∘L (LinearMap.ker (A : H →ₗ[ℂ] H)).starProjection ∘L
        (U.symm : H' →L[ℂ] H) := by
    ext y
    obtain ⟨u, hu, v, hv, hsum⟩ :=
      (LinearMap.ker (A : H →ₗ[ℂ] H)).exists_add_mem_mem_orthogonal (U.symm y)
    have hy : y = U u + U v := by
      calc y = U (U.symm y) := (U.apply_symm_apply y).symm
        _ = U (u + v) := by rw [hsum]
        _ = U u + U v := map_add U u v
    have hu' : U u ∈ LinearMap.ker (A' : H' →ₗ[ℂ] H') := by
      rw [LinearMap.mem_ker]; change A' (U u) = 0; rw [hA']
      change U (A (U.symm (U u))) = 0
      rw [U.symm_apply_apply, show A u = 0 from hu, map_zero]
    have hv' : U v ∈ (LinearMap.ker (A' : H' →ₗ[ℂ] H'))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      have hzs : U.symm z ∈ LinearMap.ker (A : H →ₗ[ℂ] H) := by
        rw [LinearMap.mem_ker]
        have hz' : A' z = 0 := hz
        rw [hA'] at hz'
        exact U.injective (hz'.trans (map_zero U).symm)
      rw [← U.apply_symm_apply z, U.inner_map_map]
      exact (Submodule.mem_orthogonal _ _).mp hv (U.symm z) hzs
    have hL : (LinearMap.ker (A' : H' →ₗ[ℂ] H')).starProjection y = U u := by
      rw [hy, map_add, Submodule.starProjection_eq_self_iff.mpr hu',
        (Submodule.starProjection_apply_eq_zero_iff _).mpr hv', add_zero]
    have hR2 : (LinearMap.ker (A : H →ₗ[ℂ] H)).starProjection (U.symm y) = u := by
      rw [hsum, map_add, Submodule.starProjection_eq_self_iff.mpr hu,
        (Submodule.starProjection_apply_eq_zero_iff _).mpr hv, add_zero]
    rw [hL]
    change U u = U ((LinearMap.ker (A : H →ₗ[ℂ] H)).starProjection (U.symm y))
    rw [hR2]
  rw [cowenDouglasScalarCurvature_def, cowenDouglasScalarCurvature_def]
  change -‖canonicalRightInverse A' ∘L (LinearMap.ker (A' : H' →ₗ[ℂ] H')).starProjection‖ ^ 2 =
    -‖canonicalRightInverse A ∘L (LinearMap.ker (A : H →ₗ[ℂ] H)).starProjection‖ ^ 2
  have hconj : canonicalRightInverse A' ∘L (LinearMap.ker (A' : H' →ₗ[ℂ] H')).starProjection =
      (U : H →L[ℂ] H') ∘L
        (canonicalRightInverse A ∘L (LinearMap.ker (A : H →ₗ[ℂ] H)).starProjection) ∘L
        (U.symm : H' →L[ℂ] H) := by
    rw [hR', hP']
    ext y
    simp
  rw [hconj, opNorm_conj_lie]

/-- When `ker (T - w • 1)` is spanned by a unit vector `e₀`, `cowenDouglasScalarCurvature T w`
equals `-‖canonicalRightInverse (T - w • 1) e₀‖²`. -/
theorem IsCowenDouglas.cowenDouglasScalarCurvature_eq_neg_norm_rightInverse_sq
    {T : H →L[ℂ] H} {w : ℂ} {e₀ : H} (he₀ : ‖e₀‖ = 1)
    (hker : LinearMap.ker ((T - w • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ℂ ∙ e₀) :
    T.cowenDouglasScalarCurvature w =
      -‖canonicalRightInverse (T - w • (1 : H →L[ℂ] H)) e₀‖ ^ 2 := by
  let A : H →L[ℂ] H := T - w • (1 : H →L[ℂ] H)
  let K : Submodule ℂ H := LinearMap.ker (A : H →ₗ[ℂ] H)
  have hK : K = ℂ ∙ e₀ := hker
  let _ : CompleteSpace ↥K := A.isClosed_ker.completeSpace_coe
  rw [cowenDouglasScalarCurvature_def]
  suffices hnorm : ‖canonicalRightInverse A ∘L K.starProjection‖ =
      ‖canonicalRightInverse A e₀‖ by
    change -‖canonicalRightInverse A ∘L K.starProjection‖ ^ 2 = _
    rw [hnorm]
  have hP : K.starProjection = InnerProductSpace.rankOne ℂ e₀ e₀ := by
    have hEq : K.starProjection = (ℂ ∙ e₀).starProjection := by
      congr 1
    rw [hEq, starProjection_span_singleton_eq_rankOne he₀]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [comp_apply, hP, InnerProductSpace.rankOne_apply, map_smul, norm_smul]
    calc ‖⟪e₀, x⟫_ℂ‖ * ‖canonicalRightInverse A e₀‖
        ≤ (‖e₀‖ * ‖x‖) * ‖canonicalRightInverse A e₀‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm e₀ x) (norm_nonneg _)
      _ = ‖canonicalRightInverse A e₀‖ * ‖x‖ := by rw [he₀, one_mul, mul_comm]
  · have he₀K : e₀ ∈ K := hK ▸ Submodule.mem_span_singleton_self e₀
    have happ : (canonicalRightInverse A ∘L K.starProjection) e₀ = canonicalRightInverse A e₀ := by
      rw [comp_apply, Submodule.starProjection_eq_self_iff.mpr he₀K]
    have hle := (canonicalRightInverse A ∘L K.starProjection).le_opNorm e₀
    rwa [happ, he₀, mul_one] at hle

/-- **Section agreement for `cowenDouglasScalarCurvature`.** For `T ∈ B_1(Ω)` and any holomorphic
spanning section `γ` of `T` on an open subset `U ⊆ Ω`, `cowenDouglasScalarCurvature T w` agrees
with `sectionCurvature γ w` at every `w ∈ U`. -/
theorem IsHolomorphicSpanningSection.cowenDouglasScalarCurvature_eq {Ω U : Set ℂ} {T : H →L[ℂ] H}
    {γ : ℂ → H} (hγ : T.IsHolomorphicSpanningSection U γ) (hT : IsCowenDouglas 1 Ω T)
    (hU_open : IsOpen U) (hU_sub : U ⊆ Ω) {w : ℂ} (hw : w ∈ U) :
    T.cowenDouglasScalarCurvature w = sectionCurvature γ w := by
  obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.mp hU_open w hw
  have hwΩ : w ∈ Ω := hU_sub hw
  have hrank : Module.rank ℂ (LinearMap.ker ((T - w • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) = 1 := by
    simpa using hT.rank_ker_eq hwΩ
  obtain ⟨e₀, he₀, hker₀⟩ := exists_unit_span_of_rank_eq_one hrank
  obtain ⟨r, hr, hrδ, hγ₀, hγ₀_w, hγ₀_deriv⟩ :=
    IsCowenDouglas.exists_canonical_holomorphicSpanningSection_ball hT hδ
      (hballU.trans hU_sub) he₀ hker₀
  set γ₀ : ℂ → H := fun z ↦
    ∑' n : ℕ, (z - w) ^ n • ((canonicalRightInverse (T - w • (1 : H →L[ℂ] H)) ^ n) e₀)
  have hball_subU : Metric.ball w r ⊆ U := (Metric.ball_subset_ball hrδ).trans hballU
  obtain ⟨φ, hφ_diff, hφ_ne, hφ_eq⟩ :=
    IsHolomorphicSpanningSection.exists_differentiableOn_smul_eq Metric.isOpen_ball
      hγ₀ (hγ.mono hball_subU)
  have hw_ball : w ∈ Metric.ball w r := Metric.mem_ball_self hr
  have hev : γ =ᶠ[𝓝 w] fun z ↦ φ z • γ₀ z :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds w hr) fun z hz ↦ hφ_eq z hz
  have hsmul : sectionCurvature γ w = sectionCurvature γ₀ w := by
    rw [sectionCurvature_congr_nhds hev]
    exact sectionCurvature_smul_congr
      (hφ_diff.differentiableAt (Metric.ball_mem_nhds w hr))
      (hγ₀.differentiableAt (Metric.ball_mem_nhds w hr))
      (hφ_ne w hw_ball)
  let A : H →L[ℂ] H := T - w • (1 : H →L[ℂ] H)
  have hstd : IsStandardRightInverse A (canonicalRightInverse A) :=
    (isStandardRightInverse_iff_eq_canonicalRightInverse (hT.range_sub_smul_eq_top hwΩ)).mpr rfl
  have horth : ⟪e₀, canonicalRightInverse A e₀⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp ((isStandardRightInverse_iff.mp hstd).2 e₀) e₀
      (hker₀ ▸ Submodule.mem_span_singleton_self e₀)
  have hγ₀_w' : γ₀ w = e₀ := hγ₀_w
  have hγ₀_deriv' : deriv γ₀ w = canonicalRightInverse A e₀ := hγ₀_deriv
  have hcurv₀ : sectionCurvature γ₀ w = -‖canonicalRightInverse A e₀‖ ^ 2 := by
    rw [sectionCurvature_def, hγ₀_w', hγ₀_deriv', he₀, horth, norm_zero]
    ring
  rw [hsmul, hcurv₀,
    IsCowenDouglas.cowenDouglasScalarCurvature_eq_neg_norm_rightInverse_sq he₀ hker₀]

/-- **Strict negativity of `cowenDouglasScalarCurvature`.** For `T ∈ B_1(Ω)` and every `w ∈ Ω`,
`T.cowenDouglasScalarCurvature w < 0`. -/
theorem IsCowenDouglas.cowenDouglasScalarCurvature_neg {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas 1 Ω T) {w : ℂ} (hw : w ∈ Ω) :
    T.cowenDouglasScalarCurvature w < 0 := by
  have hrank : Module.rank ℂ (LinearMap.ker ((T - w • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) = 1 := by
    simpa using hT.rank_ker_eq hw
  obtain ⟨e₀, he₀, hker₀⟩ := exists_unit_span_of_rank_eq_one hrank
  rw [IsCowenDouglas.cowenDouglasScalarCurvature_eq_neg_norm_rightInverse_sq he₀ hker₀]
  let A : H →L[ℂ] H := T - w • (1 : H →L[ℂ] H)
  have hstd : IsStandardRightInverse A (canonicalRightInverse A) :=
    (isStandardRightInverse_iff_eq_canonicalRightInverse (hT.range_sub_smul_eq_top hw)).mpr rfl
  have hR_ne : canonicalRightInverse A e₀ ≠ 0 := by
    intro h0
    have heq : A (canonicalRightInverse A e₀) = e₀ := by
      simpa [comp_apply] using DFunLike.congr_fun (isStandardRightInverse_iff.mp hstd).1 e₀
    rw [h0, map_zero] at heq
    rw [← heq, norm_zero] at he₀
    exact zero_ne_one he₀
  exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hR_ne))

end CowenDouglasCurvature

end ContinuousLinearMap

