module

public import PaperLib.Analysis.Contour.MellinBarnes
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.StarConvex

/-!
# Mellin--Barnes Contour Deformation and Residue Series

Cauchy strip invariance, star-convex ray-angle and quarter-plane contour deformations for
Banach-space-valued Mellin--Barnes contour integrals, together with finite vertical-strip residue
shifts and infinite rectangular exhaustion residue theorems for `Complex.mellinBarnesLeftLoop` and
`Complex.mellinBarnesRightLoop`.

## Main declarations

- `Complex.mellinBarnesVertical_eq_of_differentiableOn_uIcc_seq`,
  `Complex.mellinBarnesVertical_eq_of_differentiableOn_strip`,
  `Complex.mellinBarnesVertical_eq_of_differentiableOn_strip_of_bound`
- `Complex.mellinBarnesIntegrable_vertical_heights`,
  `Complex.mellinBarnesRayIntegral_eq_of_starConvex`,
  `Complex.mellinBarnesRayIntegral_eq_of_starConvex_bound`,
  `Complex.mellinBarnesContourIntegral_eq_of_ray_deform`,
  `Complex.mellinBarnesContourIntegral_eq_vertical_of_starConvex`,
  `Complex.mellinBarnesVertical_eq_leftLoop_of_quarterPlanes`,
  `Complex.mellinBarnesVertical_eq_neg_rightLoop_of_quarterPlanes`,
  `Complex.mellinBarnesRightLoop_eq_neg_vertical_of_quarterPlanes`
- `Complex.integral_rectBoundary_eq_two_pi_I_mul_sum_residue`,
  `Complex.mellinBarnesVertical_sub_eq_two_pi_I_mul_sum_residue_seq`,
  `Complex.mellinBarnesVertical_sub_eq_two_pi_I_mul_sum_residue`,
  `Complex.mellinBarnesVertical_sub_eq_two_pi_I_mul_residue`
- `Complex.tendsto_sum_residue_mellinBarnesLeftLoop`,
  `Complex.tendsto_sum_range_residue_mellinBarnesLeftLoop`,
  `Complex.hasSum_residue_mellinBarnesLeftLoop`,
  `Complex.mellinBarnesLeftLoop_eq_two_pi_I_mul_tsum_residue`
- `Complex.tendsto_sum_residue_mellinBarnesRightLoop`,
  `Complex.tendsto_sum_range_residue_mellinBarnesRightLoop`,
  `Complex.hasSum_residue_mellinBarnesRightLoop`,
  `Complex.mellinBarnesRightLoop_eq_two_pi_I_mul_tsum_residue`
- `Complex.residue_cexp_sq_div_zero`, `Complex.mellinBarnesVertical_cexp_sq_div_sub`,
  `Complex.mellinBarnesVertical_one_cexp_sq_div`, `Complex.mellinBarnesVertical_pos_cexp_sq_div`,
  `Complex.mellinBarnesLeftLoop_cexp_div`
-/

public section

open MeasureTheory Set Filter Metric
open scoped Interval Real Topology

namespace Complex

/-! ### Vertical Cauchy strip invariance -/

section StripInvariance

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Sequential vertical Cauchy strip invariance: if `F` is holomorphic on the closed strip
`{s : ℂ | s.re ∈ uIcc c₁ c₂}`, vertically integrable along `Re s = c₁` and `Re s = c₂`, and its
horizontal cross-integrals vanish along sequences `T₁ n → -∞` and `T₂ n → +∞`, then
`mellinBarnesVertical c₁ F = mellinBarnesVertical c₂ F`. -/
theorem mellinBarnesVertical_eq_of_differentiableOn_uIcc_seq {c₁ c₂ : ℝ} {F : ℂ → H}
    (hdiff : DifferentiableOn ℂ F {s : ℂ | s.re ∈ uIcc c₁ c₂})
    (hint₁ : Integrable (fun t : ℝ ↦ F ((c₁ : ℂ) + (t : ℂ) * Complex.I)))
    (hint₂ : Integrable (fun t : ℝ ↦ F ((c₂ : ℂ) + (t : ℂ) * Complex.I)))
    {T₁ T₂ : ℕ → ℝ} (hT₁ : Tendsto T₁ atTop atBot) (hT₂ : Tendsto T₂ atTop atTop)
    (hbot : Tendsto (fun n ↦ ∫ x in c₁..c₂, F ((x : ℂ) + (T₁ n : ℂ) * Complex.I)) atTop (𝓝 0))
    (htop : Tendsto (fun n ↦ ∫ x in c₁..c₂, F ((x : ℂ) + (T₂ n : ℂ) * Complex.I)) atTop (𝓝 0)) :
    mellinBarnesVertical c₁ F = mellinBarnesVertical c₂ F := by
  have hrect : ∀ n : ℕ,
      (∫ x in c₁..c₂, F ((x : ℂ) + (T₁ n : ℂ) * Complex.I)) -
        (∫ x in c₁..c₂, F ((x : ℂ) + (T₂ n : ℂ) * Complex.I)) +
        Complex.I • (∫ y in T₁ n..T₂ n, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in T₁ n..T₂ n, F ((c₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro n
    let z : ℂ := (c₁ : ℂ) + (T₁ n : ℂ) * Complex.I
    let w : ℂ := (c₂ : ℂ) + (T₂ n : ℂ) * Complex.I
    have hzre : z.re = c₁ := by simp [z]
    have hzim : z.im = T₁ n := by simp [z]
    have hwre : w.re = c₂ := by simp [w]
    have hwim : w.im = T₂ n := by simp [w]
    have hsub : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ {s : ℂ | s.re ∈ uIcc c₁ c₂} := by
      intro s hs; simpa [hzre, hwre] using hs.1
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w (hdiff.mono hsub)
    simpa only [hzre, hzim, hwre, hwim] using h0
  have hv₁ : Tendsto (fun n ↦ Complex.I • ∫ y in T₁ n..T₂ n, F ((c₁ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (mellinBarnesVertical c₁ F)) := by
    rw [mellinBarnesVertical_eq_I_smul_integral hint₁]
    exact (MeasureTheory.intervalIntegral_tendsto_integral hint₁ hT₁ hT₂).const_smul Complex.I
  have hv₂ : Tendsto (fun n ↦ Complex.I • ∫ y in T₁ n..T₂ n, F ((c₂ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (mellinBarnesVertical c₂ F)) := by
    rw [mellinBarnesVertical_eq_I_smul_integral hint₂]
    exact (MeasureTheory.intervalIntegral_tendsto_integral hint₂ hT₁ hT₂).const_smul Complex.I
  have hlim := ((hbot.sub htop).add hv₂).sub hv₁
  simp only [sub_zero, zero_add, hrect] at hlim
  exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim).symm).symm

/-- Open-strip Cauchy invariance for `Complex.mellinBarnesVertical`: if `c₁, c₂ ∈ (a, b)`, `F` is
holomorphic on `{s : ℂ | a < s.re ∧ s.re < b}`, vertically integrable at `c₁` and `c₂`, and the
horizontal integrals over `c₁..c₂` vanish as `y → -∞` and `y → +∞`, then
`mellinBarnesVertical c₁ F = mellinBarnesVertical c₂ F`. -/
theorem mellinBarnesVertical_eq_of_differentiableOn_strip {a b c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Set.Ioo a b) (hc₂ : c₂ ∈ Set.Ioo a b) {F : ℂ → H}
    (hdiff : DifferentiableOn ℂ F {s : ℂ | a < s.re ∧ s.re < b})
    (hint₁ : Integrable (fun t : ℝ ↦ F ((c₁ : ℂ) + (t : ℂ) * Complex.I)))
    (hint₂ : Integrable (fun t : ℝ ↦ F ((c₂ : ℂ) + (t : ℂ) * Complex.I)))
    (hbot : Tendsto (fun y : ℝ ↦ ∫ x in c₁..c₂, F ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ ↦ ∫ x in c₁..c₂, F ((x : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0)) :
    mellinBarnesVertical c₁ F = mellinBarnesVertical c₂ F := by
  have hsub : {s : ℂ | s.re ∈ uIcc c₁ c₂} ⊆ {s : ℂ | a < s.re ∧ s.re < b} := by
    intro s hs
    have hmin : a < min c₁ c₂ := lt_min hc₁.1 hc₂.1
    have hmax : max c₁ c₂ < b := max_lt hc₁.2 hc₂.2
    exact ⟨hmin.trans_le hs.1, hs.2.trans_lt hmax⟩
  have hT₂ : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT₁ : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  exact mellinBarnesVertical_eq_of_differentiableOn_uIcc_seq (hdiff.mono hsub) hint₁ hint₂
    hT₁ hT₂ (hbot.comp hT₁) (htop.comp hT₂)

/-- Pointwise-bound vertical Cauchy strip invariance: if `‖F (x + y * I)‖ ≤ g y` uniformly for
`x ∈ uIcc c₁ c₂` eventually as `y → -∞` and `y → +∞`, with `g y → 0` in both limits, then
`mellinBarnesVertical c₁ F = mellinBarnesVertical c₂ F`. -/
theorem mellinBarnesVertical_eq_of_differentiableOn_strip_of_bound {a b c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Set.Ioo a b) (hc₂ : c₂ ∈ Set.Ioo a b) {F : ℂ → H}
    (hdiff : DifferentiableOn ℂ F {s : ℂ | a < s.re ∧ s.re < b})
    (hint₁ : Integrable (fun t : ℝ ↦ F ((c₁ : ℂ) + (t : ℂ) * Complex.I)))
    (hint₂ : Integrable (fun t : ℝ ↦ F ((c₂ : ℂ) + (t : ℂ) * Complex.I)))
    {g : ℝ → ℝ}
    (hbot : ∀ᶠ y : ℝ in atBot, ∀ x ∈ uIcc c₁ c₂, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y)
    (htop : ∀ᶠ y : ℝ in atTop, ∀ x ∈ uIcc c₁ c₂, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y)
    (hg_bot : Tendsto g atBot (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 0)) :
    mellinBarnesVertical c₁ F = mellinBarnesVertical c₂ F := by
  have hbound : ∀ {l : Filter ℝ},
      (∀ᶠ y : ℝ in l, ∀ x ∈ uIcc c₁ c₂, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y) →
      Tendsto g l (𝓝 0) →
      Tendsto (fun y : ℝ ↦ ∫ x in c₁..c₂, F ((x : ℂ) + (y : ℂ) * Complex.I)) l (𝓝 0) := by
    intro l hb hg
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ g y * |c₂ - c₁|) (hb.mono fun y hy ↦ ?_) ?_
    · exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
        hy x (uIoc_subset_uIcc hx)
    · simpa [zero_mul] using hg.mul_const |c₂ - c₁|
  exact mellinBarnesVertical_eq_of_differentiableOn_strip hc₁ hc₂ hdiff hint₁ hint₂
    (hbound hbot hg_bot) (hbound htop hg_top)

end StripInvariance

/-! ### Star-convex ray rotation and quarter-plane deformations -/

section WedgeDeformation

private lemma integrableOn_vertical_lower {H : Type*} [NormedAddCommGroup H]
    {c : ℝ} (φ : ℝ) {F : ℂ → H}
    (hF : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I))) :
    IntegrableOn (fun r ↦
      F (mellinBarnesRayPoint ((c : ℂ) + (φ : ℂ) * Complex.I) (-Real.pi / 2) r))
      (Set.Ioi 0) := by
  have heq : (fun r : ℝ ↦
      F (mellinBarnesRayPoint ((c : ℂ) + (φ : ℂ) * Complex.I) (-Real.pi / 2) r)) =
      fun r : ℝ ↦ F ((c : ℂ) + ((φ - r : ℝ) : ℂ) * Complex.I) := by
    ext r
    rw [mellinBarnesRayPoint_apply, ← mellinBarnesRayTangent_apply,
      mellinBarnesRayTangent_neg_pi_div_two]; push_cast; ring_nf
  rw [heq]
  exact (hF.comp_sub_left φ).integrableOn

private lemma integrableOn_vertical_upper {H : Type*} [NormedAddCommGroup H]
    {c : ℝ} (φ : ℝ) {F : ℂ → H}
    (hF : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I))) :
    IntegrableOn (fun r ↦
      F (mellinBarnesRayPoint ((c : ℂ) + (φ : ℂ) * Complex.I) (Real.pi / 2) r))
      (Set.Ioi 0) := by
  have heq : (fun r : ℝ ↦
      F (mellinBarnesRayPoint ((c : ℂ) + (φ : ℂ) * Complex.I) (Real.pi / 2) r)) =
      fun r : ℝ ↦ F ((c : ℂ) + ((φ + r : ℝ) : ℂ) * Complex.I) := by
    ext r
    rw [mellinBarnesRayPoint_apply, ← mellinBarnesRayTangent_apply,
      mellinBarnesRayTangent_pi_div_two]; push_cast; ring_nf
  rw [heq]
  exact (hF.comp_add_left φ).integrableOn

/-- Whole-line vertical integrability implies branchwise Mellin--Barnes integrability at any
intermediate heights `(φ₁, φ₂)`. -/
theorem mellinBarnesIntegrable_vertical_heights {H : Type*} [NormedAddCommGroup H]
    {c : ℝ} (φ₁ φ₂ : ℝ) {F : ℂ → H}
    (hF : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I))) :
    mellinBarnesIntegrable c φ₁ φ₂ (-Real.pi / 2) (Real.pi / 2) F := by
  rw [mellinBarnesIntegrable_iff]
  exact ⟨integrableOn_vertical_lower φ₁ hF, hF.intervalIntegrable,
    integrableOn_vertical_upper φ₂ hF⟩

section TriangleCauchy

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Three-vertex triangular Cauchy relation on a star-convex open set `Ω` centered at `v₀`:
if `segment ℝ v₁ v₂ ⊆ Ω` and `F` is `ℂ`-differentiable on `Ω`, then the difference of the radial
line-segment integrals from `v₀` to `v₁` and `v₂` equals the negative chord integral from `v₁`
to `v₂`. -/
private theorem lineMap_integral_sub_eq_of_starConvex {Ω : Set ℂ} {v₀ v₁ v₂ : ℂ} {F : ℂ → H}
    (hΩ : IsOpen Ω) (hstar : StarConvex ℝ v₀ Ω) (hseg : segment ℝ v₁ v₂ ⊆ Ω)
    (hF : DifferentiableOn ℂ F Ω) :
    ((v₁ - v₀) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₀ v₁ t)) -
      ((v₂ - v₀) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₀ v₂ t)) =
      -((v₂ - v₁) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₁ v₂ t)) := by
  let poly : Polygon ℂ 3 := ⟨![v₀, v₁, v₂]⟩
  have hv₁ : v₁ ∈ Ω := hseg (left_mem_segment ℝ v₁ v₂)
  have hv₂ : v₂ ∈ Ω := hseg (right_mem_segment ℝ v₁ v₂)
  have hseg₀₁ : segment ℝ v₀ v₁ ⊆ Ω := hstar.segment_subset hv₁
  have hseg₂₀ : segment ℝ v₂ v₀ ⊆ Ω := by rw [segment_symm]; exact hstar.segment_subset hv₂
  have hbdry : poly.boundary ℝ ⊆ Ω := by
    intro z hz
    simp only [Polygon.boundary, Polygon.edgeSet, mem_iUnion] at hz
    rcases hz with ⟨i, hi⟩
    rw [affineSegment_eq_segment] at hi
    fin_cases i
    · exact hseg₀₁ hi
    · exact hseg hi
    · exact hseg₂₀ hi
  have hCU : TauCeti.Contour.Cycle.IsIn poly.contourCycle Ω := by
    rw [TauCeti.Contour.Cycle.isIn_iff, poly.trace_contourCycle]; exact hbdry
  have hnull := TauCeti.Contour.Cycle.isNullHomologous_of_starConvex hstar hCU
  have hzero := TauCeti.Contour.Cycle.homologyCauchyTheorem hΩ hCU hF hnull
  rw [poly.integral_contourCycle (hF.continuousOn.mono hbdry), Fin.sum_univ_three] at hzero
  have hr₀ : finRotate 3 0 = 1 := rfl
  have hr₁ : finRotate 3 1 = 2 := rfl
  have hr₂ : finRotate 3 2 = 0 := rfl
  simp only [hr₀, hr₁, hr₂, Polygon.edgePath] at hzero
  have hp₀ : poly 0 = v₀ := rfl
  have hp₁ : poly 1 = v₁ := rfl
  have hp₂ : poly 2 = v₂ := rfl
  simp only [hp₀, hp₁, hp₂] at hzero
  have hrev : (∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₂ v₀ t)) =
      ∫ u in (0 : ℝ)..1, F (AffineMap.lineMap v₀ v₂ u) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ F (AffineMap.lineMap v₀ v₂ u)) (a := 0) (b := 1) 1
    simp only [sub_self, sub_zero] at hsub
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hsub
    congr 1; simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; ring
  rw [hrev, show v₀ - v₂ = -(v₂ - v₀) by ring, neg_smul] at hzero
  calc ((v₁ - v₀) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₀ v₁ t)) -
        ((v₂ - v₀) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₀ v₂ t))
      = (((v₁ - v₀) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₀ v₁ t)) +
          ((v₂ - v₁) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₁ v₂ t)) +
          -((v₂ - v₀) • ∫ u in (0 : ℝ)..1, F (AffineMap.lineMap v₀ v₂ u))) -
          ((v₂ - v₁) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₁ v₂ t)) := by abel
    _ = -((v₂ - v₁) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₁ v₂ t)) := by
        rw [hzero, zero_sub]

private lemma lineMap_rayPoint_integral_eq (z₀ : ℂ) (θ : ℝ) (R : ℝ) (F : ℂ → H) :
    (mellinBarnesRayPoint z₀ θ R - z₀) •
        (∫ t in (0 : ℝ)..1, F (AffineMap.lineMap z₀ (mellinBarnesRayPoint z₀ θ R) t)) =
      ∫ r in (0 : ℝ)..R, mellinBarnesRayTangent θ • F (mellinBarnesRayPoint z₀ θ r) := by
  have hdiff : mellinBarnesRayPoint z₀ θ R - z₀ = (R : ℂ) * mellinBarnesRayTangent θ := by
    rw [mellinBarnesRayPoint_apply, ← mellinBarnesRayTangent_apply, add_sub_cancel_left]
  have hmap : ∀ t : ℝ, AffineMap.lineMap z₀ (mellinBarnesRayPoint z₀ θ R) t =
      mellinBarnesRayPoint z₀ θ (R * t) := by
    intro t
    simp only [AffineMap.lineMap_apply, mellinBarnesRayPoint_apply, Complex.real_smul,
      vsub_eq_sub, vadd_eq_add]
    push_cast; ring
  simp_rw [hdiff, hmap]
  rw [mul_smul, ← intervalIntegral.integral_smul, Complex.coe_smul,
    intervalIntegral.smul_integral_comp_mul_left
      (f := fun r : ℝ ↦ mellinBarnesRayTangent θ • F (mellinBarnesRayPoint z₀ θ r)) R]
  simp only [mul_zero, mul_one]

/-- Star-convex Cauchy ray rotation along a countably generated filter `l` where `R i → +∞` and
the straight-chord integral between `mellinBarnesRayPoint z₀ θ (R i)` and
`mellinBarnesRayPoint z₀ θ' (R i)` tends to `0`. -/
theorem mellinBarnesRayIntegral_eq_of_starConvex {Ω : Set ℂ} {z₀ : ℂ} {θ θ' : ℝ} {F : ℂ → H}
    (hΩ : IsOpen Ω) (hstar : StarConvex ℝ z₀ Ω) (hF : DifferentiableOn ℂ F Ω)
    (hint : IntegrableOn (fun r ↦ F (mellinBarnesRayPoint z₀ θ r)) (Set.Ioi 0))
    (hint' : IntegrableOn (fun r ↦ F (mellinBarnesRayPoint z₀ θ' r)) (Set.Ioi 0))
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hseg : ∀ᶠ i in l,
      segment ℝ (mellinBarnesRayPoint z₀ θ (R i)) (mellinBarnesRayPoint z₀ θ' (R i)) ⊆ Ω)
    (hchord : Tendsto (fun i ↦
      (mellinBarnesRayPoint z₀ θ' (R i) - mellinBarnesRayPoint z₀ θ (R i)) •
        ∫ t in (0 : ℝ)..1,
          F (AffineMap.lineMap (mellinBarnesRayPoint z₀ θ (R i))
            (mellinBarnesRayPoint z₀ θ' (R i)) t)) l (𝓝 0)) :
    (∫ r in Set.Ioi (0 : ℝ), mellinBarnesRayTangent θ • F (mellinBarnesRayPoint z₀ θ r)) =
      ∫ r in Set.Ioi (0 : ℝ), mellinBarnesRayTangent θ' • F (mellinBarnesRayPoint z₀ θ' r) := by
  have hev : (fun i ↦
      (∫ r in (0 : ℝ)..R i, mellinBarnesRayTangent θ • F (mellinBarnesRayPoint z₀ θ r)) -
        ∫ r in (0 : ℝ)..R i, mellinBarnesRayTangent θ' • F (mellinBarnesRayPoint z₀ θ' r)) =ᶠ[l]
      fun i ↦ -((mellinBarnesRayPoint z₀ θ' (R i) - mellinBarnesRayPoint z₀ θ (R i)) •
        ∫ t in (0 : ℝ)..1,
          F (AffineMap.lineMap (mellinBarnesRayPoint z₀ θ (R i))
            (mellinBarnesRayPoint z₀ θ' (R i)) t)) := by
    filter_upwards [hseg] with i hsi
    rw [← lineMap_rayPoint_integral_eq z₀ θ (R i) F, ← lineMap_rayPoint_integral_eq z₀ θ' (R i) F]
    exact lineMap_integral_sub_eq_of_starConvex hΩ hstar hsi hF
  have hl₁ := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (hint.smul (mellinBarnesRayTangent θ)) hR
  have hl₂ := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (hint'.smul (mellinBarnesRayTangent θ')) hR
  have hlim₁ := (hl₁.sub hl₂).congr' hev
  have hlim₂ : Tendsto (fun i ↦
      -((mellinBarnesRayPoint z₀ θ' (R i) - mellinBarnesRayPoint z₀ θ (R i)) •
        ∫ t in (0 : ℝ)..1,
          F (AffineMap.lineMap (mellinBarnesRayPoint z₀ θ (R i))
            (mellinBarnesRayPoint z₀ θ' (R i)) t))) l (𝓝 0) := by
    simpa only [neg_zero] using hchord.neg
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim₁ hlim₂)

/-- Pointwise-bound star-convex Cauchy ray rotation: if `‖F s‖ ≤ g R` on the chord between the two
rays at radius `R` for large `R`, and `R * g R → 0` as `R → +∞`, then the oriented ray integrals
coincide. -/
theorem mellinBarnesRayIntegral_eq_of_starConvex_bound {Ω : Set ℂ} {z₀ : ℂ} {θ θ' : ℝ} {F : ℂ → H}
    (hΩ : IsOpen Ω) (hstar : StarConvex ℝ z₀ Ω) (hF : DifferentiableOn ℂ F Ω)
    (hint : IntegrableOn (fun r ↦ F (mellinBarnesRayPoint z₀ θ r)) (Set.Ioi 0))
    (hint' : IntegrableOn (fun r ↦ F (mellinBarnesRayPoint z₀ θ' r)) (Set.Ioi 0))
    {g : ℝ → ℝ} (hg : Tendsto (fun R : ℝ ↦ R * g R) atTop (𝓝 0))
    (hseg : ∀ᶠ R : ℝ in atTop,
      segment ℝ (mellinBarnesRayPoint z₀ θ R) (mellinBarnesRayPoint z₀ θ' R) ⊆ Ω)
    (hbound : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint z₀ θ R) (mellinBarnesRayPoint z₀ θ' R), ‖F s‖ ≤ g R) :
    (∫ r in Set.Ioi (0 : ℝ), mellinBarnesRayTangent θ • F (mellinBarnesRayPoint z₀ θ r)) =
      ∫ r in Set.Ioi (0 : ℝ), mellinBarnesRayTangent θ' • F (mellinBarnesRayPoint z₀ θ' r) := by
  refine mellinBarnesRayIntegral_eq_of_starConvex hΩ hstar hF hint hint' tendsto_id hseg ?_
  have hpos : ∀ᶠ R : ℝ in atTop, 0 < R := eventually_gt_atTop 0
  refine squeeze_zero_norm' (a := fun R : ℝ ↦ 2 * (R * g R))
    ((hpos.and hbound).mono fun R ⟨hR, hb⟩ ↦ ?_) ?_
  · dsimp only [id_eq]
    let v₁ := mellinBarnesRayPoint z₀ θ R
    let v₂ := mellinBarnesRayPoint z₀ θ' R
    have hlen : ‖v₂ - v₁‖ ≤ 2 * R := by
      calc ‖v₂ - v₁‖ = ‖(v₂ - z₀) - (v₁ - z₀)‖ := by ring_nf
        _ ≤ ‖v₂ - z₀‖ + ‖v₁ - z₀‖ := norm_sub_le _ _
        _ = R + R := by
            rw [norm_mellinBarnesRayPoint_sub z₀ θ' hR.le, norm_mellinBarnesRayPoint_sub z₀ θ hR.le]
        _ = 2 * R := by ring
    have hint_le : ‖∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₁ v₂ t)‖ ≤ g R := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := g R) (f := fun t : ℝ ↦ F (AffineMap.lineMap v₁ v₂ t)) fun t ht ↦ by
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
            rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
          apply hb
          rw [segment_eq_image_lineMap]
          exact ⟨t, ht', rfl⟩
      simpa using h
    calc ‖(v₂ - v₁) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₁ v₂ t)‖
        = ‖v₂ - v₁‖ * ‖∫ t in (0 : ℝ)..1, F (AffineMap.lineMap v₁ v₂ t)‖ := norm_smul _ _
      _ ≤ (2 * R) * g R := mul_le_mul hlen hint_le (norm_nonneg _) (by positivity)
      _ = 2 * (R * g R) := by ring
  · simpa [mul_zero] using hg.const_mul 2

/-- Ray-angle deformation for `Complex.mellinBarnesContourIntegral` on star-convex open sectors
`Ω₁` (at `c + φ₁ * I`) and `Ω₂` (at `c + φ₂ * I`). -/
theorem mellinBarnesContourIntegral_eq_of_ray_deform {c φ₁ φ₂ θ₁ θ₂ θ₁' θ₂' : ℝ}
    {Ω₁ Ω₂ : Set ℂ} {F : ℂ → H}
    (hΩ₁ : IsOpen Ω₁) (hstar₁ : StarConvex ℝ ((c : ℂ) + (φ₁ : ℂ) * Complex.I) Ω₁)
    (hF₁ : DifferentiableOn ℂ F Ω₁)
    (hΩ₂ : IsOpen Ω₂) (hstar₂ : StarConvex ℝ ((c : ℂ) + (φ₂ : ℂ) * Complex.I) Ω₂)
    (hF₂ : DifferentiableOn ℂ F Ω₂)
    (hint : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F)
    (hint' : mellinBarnesIntegrable c φ₁ φ₂ θ₁' θ₂' F)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Tendsto (fun R : ℝ ↦ R * g₁ R) atTop (𝓝 0))
    (hseg₁ : ∀ᶠ R : ℝ in atTop,
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁' R) ⊆ Ω₁)
    (hb₁ : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁' R), ‖F s‖ ≤ g₁ R)
    (hg₂ : Tendsto (fun R : ℝ ↦ R * g₂ R) atTop (𝓝 0))
    (hseg₂ : ∀ᶠ R : ℝ in atTop,
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂' R) ⊆ Ω₂)
    (hb₂ : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂' R), ‖F s‖ ≤ g₂ R) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F =
      mellinBarnesContourIntegral c φ₁ φ₂ θ₁' θ₂' F := by
  rw [mellinBarnesIntegrable_iff] at hint hint'
  have hlo := mellinBarnesRayIntegral_eq_of_starConvex_bound hΩ₁ hstar₁ hF₁ hint.1 hint'.1
    hg₁ hseg₁ hb₁
  have hhi := mellinBarnesRayIntegral_eq_of_starConvex_bound hΩ₂ hstar₂ hF₂ hint.2.2 hint'.2.2
    hg₂ hseg₂ hb₂
  rw [mellinBarnesContourIntegral_apply, mellinBarnesContourIntegral_apply]
  simp_rw [neg_smul, integral_neg]
  rw [hlo, hhi]

/-- Deforming a three-piece Mellin--Barnes contour `(c, φ₁, φ₂, θ₁, θ₂)` to the vertical contour
`mellinBarnesVertical c F` across star-convex sectors between `θ₁` and `-π / 2` and between `θ₂`
and `π / 2`. -/
theorem mellinBarnesContourIntegral_eq_vertical_of_starConvex {c φ₁ φ₂ θ₁ θ₂ : ℝ}
    {Ω₁ Ω₂ : Set ℂ} {F : ℂ → H}
    (hΩ₁ : IsOpen Ω₁) (hstar₁ : StarConvex ℝ ((c : ℂ) + (φ₁ : ℂ) * Complex.I) Ω₁)
    (hF₁ : DifferentiableOn ℂ F Ω₁)
    (hΩ₂ : IsOpen Ω₂) (hstar₂ : StarConvex ℝ ((c : ℂ) + (φ₂ : ℂ) * Complex.I) Ω₂)
    (hF₂ : DifferentiableOn ℂ F Ω₂)
    (hint : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F)
    (hvert : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I)))
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Tendsto (fun R : ℝ ↦ R * g₁ R) atTop (𝓝 0))
    (hseg₁ : ∀ᶠ R : ℝ in atTop,
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) (-Real.pi / 2) R) ⊆ Ω₁)
    (hb₁ : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) (-Real.pi / 2) R), ‖F s‖ ≤ g₁ R)
    (hg₂ : Tendsto (fun R : ℝ ↦ R * g₂ R) atTop (𝓝 0))
    (hseg₂ : ∀ᶠ R : ℝ in atTop,
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) (Real.pi / 2) R) ⊆ Ω₂)
    (hb₂ : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) (Real.pi / 2) R), ‖F s‖ ≤ g₂ R) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F = mellinBarnesVertical c F := by
  rw [mellinBarnesContourIntegral_eq_of_ray_deform hΩ₁ hstar₁ hF₁ hΩ₂ hstar₂ hF₂ hint
      (mellinBarnesIntegrable_vertical_heights φ₁ φ₂ hvert) hg₁ hseg₁ hb₁ hg₂ hseg₂ hb₂,
    mellinBarnesContourIntegral_vertical_of_integrable φ₁ φ₂ hvert,
    ← mellinBarnesVertical_eq_integral hvert]

private lemma isOpen_quarter (P Q : ℝ → Prop) (hP : IsOpen {x : ℝ | P x})
    (hQ : IsOpen {y : ℝ | Q y}) : IsOpen {s : ℂ | P s.re ∧ Q s.im} :=
  (hP.preimage Complex.continuous_re).inter (hQ.preimage Complex.continuous_im)

private lemma convex_quarter (P Q : Set ℝ) (hP : Convex ℝ P) (hQ : Convex ℝ Q) :
    Convex ℝ {s : ℂ | s.re ∈ P ∧ s.im ∈ Q} :=
  (hP.linear_preimage Complex.reLm).inter (hQ.linear_preimage Complex.imLm)

/-- Quarter-plane Cauchy deformation from `mellinBarnesVertical c F` to
`mellinBarnesLeftLoop c φ₁ φ₂ F`: if `F` is holomorphic on open neighborhoods
`{s | s.re < c + δ ∧ s.im < φ₁ + δ}` and `{s | s.re < c + δ ∧ φ₂ - δ < s.im}` (`0 < δ`) of the
lower-left and upper-left quarter-planes, integrable on both contours, and satisfies `R * gᵢ R → 0`
along the two right-triangle hypotenuses, then the vertical and left-loop integrals coincide. -/
theorem mellinBarnesVertical_eq_leftLoop_of_quarterPlanes {c φ₁ φ₂ δ : ℝ} (hδ : 0 < δ) {F : ℂ → H}
    (hF₁ : DifferentiableOn ℂ F {s : ℂ | s.re < c + δ ∧ s.im < φ₁ + δ})
    (hF₂ : DifferentiableOn ℂ F {s : ℂ | s.re < c + δ ∧ φ₂ - δ < s.im})
    (hvert : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I)))
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ (-Real.pi) Real.pi F)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Tendsto (fun R : ℝ ↦ R * g₁ R) atTop (𝓝 0))
    (hb₁ : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) (-Real.pi) R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) (-Real.pi / 2) R), ‖F s‖ ≤ g₁ R)
    (hg₂ : Tendsto (fun R : ℝ ↦ R * g₂ R) atTop (𝓝 0))
    (hb₂ : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) Real.pi R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) (Real.pi / 2) R), ‖F s‖ ≤ g₂ R) :
    mellinBarnesVertical c F = mellinBarnesLeftLoop c φ₁ φ₂ F := by
  let z₁ : ℂ := (c : ℂ) + (φ₁ : ℂ) * Complex.I
  let z₂ : ℂ := (c : ℂ) + (φ₂ : ℂ) * Complex.I
  have hconv₁ : Convex ℝ {s : ℂ | s.re < c + δ ∧ s.im < φ₁ + δ} :=
    convex_quarter (Set.Iio (c + δ)) (Set.Iio (φ₁ + δ)) (convex_Iio _) (convex_Iio _)
  have hconv₂ : Convex ℝ {s : ℂ | s.re < c + δ ∧ φ₂ - δ < s.im} :=
    convex_quarter (Set.Iio (c + δ)) (Set.Ioi (φ₂ - δ)) (convex_Iio _) (convex_Ioi _)
  have hz₁ : z₁ ∈ {s : ℂ | s.re < c + δ ∧ s.im < φ₁ + δ} := by simp [z₁, hδ]
  have hz₂ : z₂ ∈ {s : ℂ | s.re < c + δ ∧ φ₂ - δ < s.im} := by simp [z₂, hδ]
  have hseg₁ : ∀ᶠ R : ℝ in atTop,
      segment ℝ (mellinBarnesRayPoint z₁ (-Real.pi) R)
        (mellinBarnesRayPoint z₁ (-Real.pi / 2) R) ⊆ {s : ℂ | s.re < c + δ ∧ s.im < φ₁ + δ} := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine hconv₁.segment_subset ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [mellinBarnesRayPoint_re]; simp [z₁]; linarith
    · rw [mellinBarnesRayPoint_im]; simp [z₁, hδ]
    · rw [mellinBarnesRayPoint_re, show -Real.pi / 2 = -(Real.pi / 2) by ring]; simp [z₁, hδ]
    · rw [mellinBarnesRayPoint_im, show -Real.pi / 2 = -(Real.pi / 2) by ring]; simp [z₁]; linarith
  have hseg₂ : ∀ᶠ R : ℝ in atTop,
      segment ℝ (mellinBarnesRayPoint z₂ Real.pi R)
        (mellinBarnesRayPoint z₂ (Real.pi / 2) R) ⊆ {s : ℂ | s.re < c + δ ∧ φ₂ - δ < s.im} := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine hconv₂.segment_subset ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [mellinBarnesRayPoint_re]; simp [z₂]; linarith
    · rw [mellinBarnesRayPoint_im]; simp [z₂, hδ]
    · rw [mellinBarnesRayPoint_re]; simp [z₂, hδ]
    · rw [mellinBarnesRayPoint_im]; simp [z₂]; linarith
  rw [mellinBarnesLeftLoop_apply]
  exact (mellinBarnesContourIntegral_eq_vertical_of_starConvex
    (isOpen_quarter _ _ isOpen_Iio isOpen_Iio) (hconv₁.starConvex hz₁) hF₁
    (isOpen_quarter _ _ isOpen_Iio isOpen_Ioi) (hconv₂.starConvex hz₂) hF₂
    hloop hvert hg₁ hseg₁ hb₁ hg₂ hseg₂ hb₂).symm

/-- Quarter-plane Cauchy deformation from `mellinBarnesVertical c F` to
`-mellinBarnesRightLoop c φ₁ φ₂ F` on open neighborhoods `{s | c - δ < s.re ∧ s.im < φ₁ + δ}` and
`{s | c - δ < s.re ∧ φ₂ - δ < s.im}` (`0 < δ`) of the lower-right and upper-right quarter-planes. -/
theorem mellinBarnesVertical_eq_neg_rightLoop_of_quarterPlanes {c φ₁ φ₂ δ : ℝ} (hδ : 0 < δ)
    {F : ℂ → H}
    (hF₁ : DifferentiableOn ℂ F {s : ℂ | c - δ < s.re ∧ s.im < φ₁ + δ})
    (hF₂ : DifferentiableOn ℂ F {s : ℂ | c - δ < s.re ∧ φ₂ - δ < s.im})
    (hvert : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I)))
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ 0 0 F)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Tendsto (fun R : ℝ ↦ R * g₁ R) atTop (𝓝 0))
    (hb₁ : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) 0 R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) (-Real.pi / 2) R), ‖F s‖ ≤ g₁ R)
    (hg₂ : Tendsto (fun R : ℝ ↦ R * g₂ R) atTop (𝓝 0))
    (hb₂ : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) 0 R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) (Real.pi / 2) R), ‖F s‖ ≤ g₂ R) :
    mellinBarnesVertical c F = -mellinBarnesRightLoop c φ₁ φ₂ F := by
  let z₁ : ℂ := (c : ℂ) + (φ₁ : ℂ) * Complex.I
  let z₂ : ℂ := (c : ℂ) + (φ₂ : ℂ) * Complex.I
  have hconv₁ : Convex ℝ {s : ℂ | c - δ < s.re ∧ s.im < φ₁ + δ} :=
    convex_quarter (Set.Ioi (c - δ)) (Set.Iio (φ₁ + δ)) (convex_Ioi _) (convex_Iio _)
  have hconv₂ : Convex ℝ {s : ℂ | c - δ < s.re ∧ φ₂ - δ < s.im} :=
    convex_quarter (Set.Ioi (c - δ)) (Set.Ioi (φ₂ - δ)) (convex_Ioi _) (convex_Ioi _)
  have hz₁ : z₁ ∈ {s : ℂ | c - δ < s.re ∧ s.im < φ₁ + δ} := by simp [z₁, hδ]
  have hz₂ : z₂ ∈ {s : ℂ | c - δ < s.re ∧ φ₂ - δ < s.im} := by simp [z₂, hδ]
  have hseg₁ : ∀ᶠ R : ℝ in atTop,
      segment ℝ (mellinBarnesRayPoint z₁ 0 R)
        (mellinBarnesRayPoint z₁ (-Real.pi / 2) R) ⊆ {s : ℂ | c - δ < s.re ∧ s.im < φ₁ + δ} := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine hconv₁.segment_subset ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [mellinBarnesRayPoint_re]; simp [z₁]; linarith
    · rw [mellinBarnesRayPoint_im]; simp [z₁, hδ]
    · rw [mellinBarnesRayPoint_re, show -Real.pi / 2 = -(Real.pi / 2) by ring]; simp [z₁, hδ]
    · rw [mellinBarnesRayPoint_im, show -Real.pi / 2 = -(Real.pi / 2) by ring]; simp [z₁]; linarith
  have hseg₂ : ∀ᶠ R : ℝ in atTop,
      segment ℝ (mellinBarnesRayPoint z₂ 0 R)
        (mellinBarnesRayPoint z₂ (Real.pi / 2) R) ⊆ {s : ℂ | c - δ < s.re ∧ φ₂ - δ < s.im} := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine hconv₂.segment_subset ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [mellinBarnesRayPoint_re]; simp [z₂]; linarith
    · rw [mellinBarnesRayPoint_im]; simp [z₂, hδ]
    · rw [mellinBarnesRayPoint_re]; simp [z₂, hδ]
    · rw [mellinBarnesRayPoint_im]; simp [z₂]; linarith
  rw [mellinBarnesRightLoop_apply, neg_neg]
  exact (mellinBarnesContourIntegral_eq_vertical_of_starConvex
    (isOpen_quarter _ _ isOpen_Ioi isOpen_Iio) (hconv₁.starConvex hz₁) hF₁
    (isOpen_quarter _ _ isOpen_Ioi isOpen_Ioi) (hconv₂.starConvex hz₂) hF₂
    hloop hvert hg₁ hseg₁ hb₁ hg₂ hseg₂ hb₂).symm

/-- Negated form `mellinBarnesRightLoop c φ₁ φ₂ F = -mellinBarnesVertical c F` of right
quarter-plane Cauchy deformation. -/
theorem mellinBarnesRightLoop_eq_neg_vertical_of_quarterPlanes {c φ₁ φ₂ δ : ℝ} (hδ : 0 < δ)
    {F : ℂ → H}
    (hF₁ : DifferentiableOn ℂ F {s : ℂ | c - δ < s.re ∧ s.im < φ₁ + δ})
    (hF₂ : DifferentiableOn ℂ F {s : ℂ | c - δ < s.re ∧ φ₂ - δ < s.im})
    (hvert : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I)))
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ 0 0 F)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Tendsto (fun R : ℝ ↦ R * g₁ R) atTop (𝓝 0))
    (hb₁ : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) 0 R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) (-Real.pi / 2) R), ‖F s‖ ≤ g₁ R)
    (hg₂ : Tendsto (fun R : ℝ ↦ R * g₂ R) atTop (𝓝 0))
    (hb₂ : ∀ᶠ R : ℝ in atTop, ∀ s ∈
      segment ℝ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) 0 R)
        (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) (Real.pi / 2) R), ‖F s‖ ≤ g₂ R) :
    mellinBarnesRightLoop c φ₁ φ₂ F = -mellinBarnesVertical c F := by
  rw [mellinBarnesVertical_eq_neg_rightLoop_of_quarterPlanes hδ hF₁ hF₂ hvert hloop
    hg₁ hb₁ hg₂ hb₂, neg_neg]

end TriangleCauchy
end WedgeDeformation

/-! ### Rectangular residue theorem, vertical shifts, and loop residue series -/

section ResidueTheorems

private lemma two_pi_I_ne_zero' : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Residue evaluation for the four-edge boundary integral around `[a, b] ×ℂ [φ₁, φ₂]` (`a < b`,
`φ₁ < φ₂`) when `S` consists of the poles of `F` inside `(a, b) ×ℂ (φ₁, φ₂)`. -/
theorem integral_rectBoundary_eq_two_pi_I_mul_sum_residue {a b φ₁ φ₂ : ℝ}
    (_hab : a < b) (_hφ : φ₁ < φ₂) {U : Set ℂ} (hU : IsOpen U) {S : Finset ℂ} {F : ℂ → ℂ}
    (hrectU : Rectangle ((a : ℂ) + (φ₁ : ℂ) * Complex.I) ((b : ℂ) + (φ₂ : ℂ) * Complex.I) ⊆ U)
    (hS : ∀ s ∈ S, s ∈ Set.Ioo a b ×ℂ Set.Ioo φ₁ φ₂)
    (hdiff : DifferentiableOn ℂ F (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, MeromorphicAt F s) :
    (∫ x in a..b, F ((x : ℂ) + (φ₁ : ℂ) * Complex.I)) -
      (∫ x in a..b, F ((x : ℂ) + (φ₂ : ℂ) * Complex.I)) +
      Complex.I • (∫ y in φ₁..φ₂, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y in φ₁..φ₂, F ((a : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, TauCeti.Contour.residue F s := by
  let z : ℂ := (a : ℂ) + (φ₁ : ℂ) * Complex.I
  let w : ℂ := (b : ℂ) + (φ₂ : ℂ) * Complex.I
  have hzre : z.re = a := by simp [z]
  have hzim : z.im = φ₁ := by simp [z]
  have hwre : w.re = b := by simp [w]
  have hwim : w.im = φ₂ := by simp [w]
  have hfr : frontier (Rectangle z w) ⊆ U \ (S : Set ℂ) := by
    intro p hp
    refine ⟨hrectU ((isClosed_rectangle z w).frontier_subset hp), fun hpS ↦ ?_⟩
    have hpioo := hS p (Finset.mem_coe.mp hpS)
    rw [frontier_rectangle, hzre, hzim, hwre, hwim] at hp
    rcases hp with ⟨_, hpim | hpim⟩ | ⟨hpre | hpre, _⟩
    · exact absurd hpim (ne_of_gt hpioo.2.1)
    · exact absurd hpim (ne_of_lt hpioo.2.2)
    · exact absurd hpre (ne_of_gt hpioo.1.1)
    · exact absurd hpre (ne_of_lt hpioo.1.2)
  have hcont : ContinuousOn F (frontier (Rectangle z w)) := hdiff.continuousOn.mono hfr
  have hrect := Complex.integral_rectBoundary (z := z) (w := w) hcont
  simp only [hzre, hzim, hwre, hwim] at hrect
  rw [← hrect, TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hdiff
    (fun s hs _ ↦ hmero s hs) (isPiecewiseC1On_rectBoundary z w)
    (fun t _ ↦ hrectU (rectBoundary_mem_rectangle t))
    ((rectBoundary_zero z w).trans (rectBoundary_four z w).symm)
    (fun t _ htS ↦ (hfr (rectBoundary_mem_frontier t)).2 htS)
    (TauCeti.Contour.isNullHomologous_rectBoundary hrectU)]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' : s ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im := by
    simpa only [hzre, hzim, hwre, hwim] using hS s hs
  rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hs', one_mul]

/-- Sequential vertical Mellin--Barnes residue shift across finitely many poles `S` in
`{s : ℂ | c₁ < s.re ∧ s.re < c₂}`. -/
theorem mellinBarnesVertical_sub_eq_two_pi_I_mul_sum_residue_seq {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    {U : Set ℂ} (hU : IsOpen U) {S : Finset ℂ} {F : ℂ → ℂ}
    (hstrip : {s : ℂ | s.re ∈ Set.Icc c₁ c₂} ⊆ U)
    (hS : ∀ s ∈ S, s.re ∈ Set.Ioo c₁ c₂)
    (hdiff : DifferentiableOn ℂ F (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, MeromorphicAt F s)
    (hint₁ : Integrable (fun t : ℝ ↦ F ((c₁ : ℂ) + (t : ℂ) * Complex.I)))
    (hint₂ : Integrable (fun t : ℝ ↦ F ((c₂ : ℂ) + (t : ℂ) * Complex.I)))
    {T₁ T₂ : ℕ → ℝ} (hT₁ : Tendsto T₁ atTop atBot) (hT₂ : Tendsto T₂ atTop atTop)
    (hbot : Tendsto (fun n ↦ ∫ x in c₁..c₂, F ((x : ℂ) + (T₁ n : ℂ) * Complex.I)) atTop (𝓝 0))
    (htop : Tendsto (fun n ↦ ∫ x in c₁..c₂, F ((x : ℂ) + (T₂ n : ℂ) * Complex.I)) atTop (𝓝 0)) :
    mellinBarnesVertical c₂ F - mellinBarnesVertical c₁ F =
      2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, TauCeti.Contour.residue F s := by
  have hevS : ∀ᶠ n in atTop, ∀ s ∈ S, T₁ n < s.im ∧ s.im < T₂ n :=
    (Filter.eventually_all_finset S).mpr fun s _ ↦
      (hT₁.eventually_lt_atBot s.im).and (hT₂.eventually_gt_atTop s.im)
  have hevT : ∀ᶠ n in atTop, T₁ n < T₂ n := by
    filter_upwards [hT₁.eventually_lt_atBot 0, hT₂.eventually_gt_atTop 0] with n h₁ h₂
    linarith
  have hev : (fun n ↦
      (∫ x in c₁..c₂, F ((x : ℂ) + (T₁ n : ℂ) * Complex.I)) -
        (∫ x in c₁..c₂, F ((x : ℂ) + (T₂ n : ℂ) * Complex.I)) +
        Complex.I • (∫ y in T₁ n..T₂ n, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in T₁ n..T₂ n, F ((c₁ : ℂ) + (y : ℂ) * Complex.I))) =ᶠ[atTop]
      fun _ ↦ 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, TauCeti.Contour.residue F s := by
    filter_upwards [hevT, hevS] with n hnT hnS
    refine integral_rectBoundary_eq_two_pi_I_mul_sum_residue hc hnT hU ?_ ?_ hdiff hmero
    · intro p hp
      apply hstrip
      have hpre : p.re ∈ uIcc c₁ c₂ := by simpa [Rectangle] using hp.1
      rwa [uIcc_of_le hc.le] at hpre
    · exact fun s hs ↦ ⟨hS s hs, hnS s hs⟩
  have hv₁ : Tendsto (fun n ↦ Complex.I • ∫ y in T₁ n..T₂ n, F ((c₁ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (mellinBarnesVertical c₁ F)) := by
    rw [mellinBarnesVertical_eq_I_smul_integral hint₁]
    exact (MeasureTheory.intervalIntegral_tendsto_integral hint₁ hT₁ hT₂).const_smul Complex.I
  have hv₂ : Tendsto (fun n ↦ Complex.I • ∫ y in T₁ n..T₂ n, F ((c₂ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (mellinBarnesVertical c₂ F)) := by
    rw [mellinBarnesVertical_eq_I_smul_integral hint₂]
    exact (MeasureTheory.intervalIntegral_tendsto_integral hint₂ hT₁ hT₂).const_smul Complex.I
  have hlim := (((hbot.sub htop).add hv₂).sub hv₁).congr' hev
  simp only [sub_zero, zero_add] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Pointwise-bound vertical Mellin--Barnes residue shift across finitely many poles `S` in
`{s : ℂ | c₁ < s.re ∧ s.re < c₂}`. -/
theorem mellinBarnesVertical_sub_eq_two_pi_I_mul_sum_residue {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    {U : Set ℂ} (hU : IsOpen U) {S : Finset ℂ} {F : ℂ → ℂ}
    (hstrip : {s : ℂ | s.re ∈ Set.Icc c₁ c₂} ⊆ U)
    (hS : ∀ s ∈ S, s.re ∈ Set.Ioo c₁ c₂)
    (hdiff : DifferentiableOn ℂ F (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, MeromorphicAt F s)
    (hint₁ : Integrable (fun t : ℝ ↦ F ((c₁ : ℂ) + (t : ℂ) * Complex.I)))
    (hint₂ : Integrable (fun t : ℝ ↦ F ((c₂ : ℂ) + (t : ℂ) * Complex.I)))
    {g : ℝ → ℝ}
    (hbot : ∀ᶠ y : ℝ in atBot, ∀ x ∈ Set.Icc c₁ c₂, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y)
    (htop : ∀ᶠ y : ℝ in atTop, ∀ x ∈ Set.Icc c₁ c₂, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y)
    (hg_bot : Tendsto g atBot (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 0)) :
    mellinBarnesVertical c₂ F - mellinBarnesVertical c₁ F =
      2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, TauCeti.Contour.residue F s := by
  have hbound : ∀ {l : Filter ℝ},
      (∀ᶠ y : ℝ in l, ∀ x ∈ Set.Icc c₁ c₂, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y) →
      Tendsto g l (𝓝 0) →
      Tendsto (fun y : ℝ ↦ ∫ x in c₁..c₂, F ((x : ℂ) + (y : ℂ) * Complex.I)) l (𝓝 0) := by
    intro l hb hg
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ g y * |c₂ - c₁|) (hb.mono fun y hy ↦ ?_) ?_
    · refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ hy x ?_
      rw [← uIcc_of_le hc.le]; exact uIoc_subset_uIcc hx
    · simpa [zero_mul] using hg.mul_const |c₂ - c₁|
  have hT₂ : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT₁ : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  exact mellinBarnesVertical_sub_eq_two_pi_I_mul_sum_residue_seq hc hU hstrip hS hdiff hmero
    hint₁ hint₂ hT₁ hT₂ ((hbound hbot hg_bot).comp hT₁) ((hbound htop hg_top).comp hT₂)

/-- Single-pole vertical Mellin--Barnes residue shift across `p` with `c₁ < p.re < c₂`. -/
theorem mellinBarnesVertical_sub_eq_two_pi_I_mul_residue {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    {U : Set ℂ} (hU : IsOpen U) {p : ℂ} {F : ℂ → ℂ}
    (hstrip : {s : ℂ | s.re ∈ Set.Icc c₁ c₂} ⊆ U)
    (hp : p.re ∈ Set.Ioo c₁ c₂)
    (hdiff : DifferentiableOn ℂ F (U \ {p}))
    (hmero : MeromorphicAt F p)
    (hint₁ : Integrable (fun t : ℝ ↦ F ((c₁ : ℂ) + (t : ℂ) * Complex.I)))
    (hint₂ : Integrable (fun t : ℝ ↦ F ((c₂ : ℂ) + (t : ℂ) * Complex.I)))
    {g : ℝ → ℝ}
    (hbot : ∀ᶠ y : ℝ in atBot, ∀ x ∈ Set.Icc c₁ c₂, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y)
    (htop : ∀ᶠ y : ℝ in atTop, ∀ x ∈ Set.Icc c₁ c₂, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y)
    (hg_bot : Tendsto g atBot (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 0)) :
    mellinBarnesVertical c₂ F - mellinBarnesVertical c₁ F =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue F p := by
  simpa using mellinBarnesVertical_sub_eq_two_pi_I_mul_sum_residue hc hU (S := {p}) hstrip
    (by simpa using hp) (by simpa using hdiff) (by simpa using hmero) hint₁ hint₂
    hbot htop hg_bot hg_top

private lemma leftLoop_lower_trunc_eq (c x φ₁ : ℝ) (F : ℂ → ℂ) :
    (∫ u in x..c, F ((u : ℂ) + (φ₁ : ℂ) * Complex.I)) =
      ∫ r in (0 : ℝ)..(c - x), (-mellinBarnesRayTangent (-Real.pi)) •
        F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) (-Real.pi) r) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ F ((u : ℂ) + (φ₁ : ℂ) * Complex.I)) (a := 0) (b := c - x) c
  simp only [sub_sub_cancel, sub_zero] at hsub
  refine hsub.symm.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
  rw [mellinBarnesRayTangent_neg_pi, neg_neg, one_smul, mellinBarnesRayPoint_apply,
    ← mellinBarnesRayTangent_apply, mellinBarnesRayTangent_neg_pi]
  congr 1; push_cast; ring

private lemma leftLoop_upper_trunc_eq (c x φ₂ : ℝ) (F : ℂ → ℂ) :
    -(∫ u in x..c, F ((u : ℂ) + (φ₂ : ℂ) * Complex.I)) =
      ∫ r in (0 : ℝ)..(c - x), mellinBarnesRayTangent Real.pi •
        F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) Real.pi r) := by
  rw [← intervalIntegral.integral_neg]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ -F ((u : ℂ) + (φ₂ : ℂ) * Complex.I)) (a := 0) (b := c - x) c
  simp only [sub_sub_cancel, sub_zero] at hsub
  refine hsub.symm.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
  rw [mellinBarnesRayTangent_pi, neg_one_smul, mellinBarnesRayPoint_apply,
    ← mellinBarnesRayTangent_apply, mellinBarnesRayTangent_pi]
  congr 2; push_cast; ring

/-- General rectangular exhaustion theorem for `Complex.mellinBarnesLeftLoop`: as `x N → -∞`
(`x N < c`) with vanishing vertical cross-integrals over `[φ₁, φ₂]`, the residue sums over the
poles `S N` inside `(x N, c) ×ℂ (φ₁, φ₂)` converge to
`(2 * π * I)⁻¹ * mellinBarnesLeftLoop c φ₁ φ₂ F`. -/
theorem tendsto_sum_residue_mellinBarnesLeftLoop {c φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂) {F : ℂ → ℂ}
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ (-Real.pi) Real.pi F)
    {x : ℕ → ℝ} (hx_bot : Tendsto x atTop atBot) (hxc : ∀ N, x N < c)
    {U : ℕ → Set ℂ} {S : ℕ → Finset ℂ}
    (hU : ∀ N, IsOpen (U N))
    (hrectU : ∀ N, Rectangle ((x N : ℂ) + (φ₁ : ℂ) * Complex.I)
      ((c : ℂ) + (φ₂ : ℂ) * Complex.I) ⊆ U N)
    (hS : ∀ N, ∀ s ∈ S N, s ∈ Set.Ioo (x N) c ×ℂ Set.Ioo φ₁ φ₂)
    (hdiff : ∀ N, DifferentiableOn ℂ F (U N \ (S N : Set ℂ)))
    (hmero : ∀ N, ∀ s ∈ S N, MeromorphicAt F s)
    (hcross : Tendsto (fun N ↦ ∫ y in φ₁..φ₂, F ((x N : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ s ∈ S N, TauCeti.Contour.residue F s) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * mellinBarnesLeftLoop c φ₁ φ₂ F)) := by
  rw [mellinBarnesIntegrable_iff] at hloop
  have hR : Tendsto (fun N ↦ c - x N) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hx_bot)
  have hlo := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (hloop.1.smul (-mellinBarnesRayTangent (-Real.pi))) hR
  have hhi := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (hloop.2.2.smul (mellinBarnesRayTangent Real.pi)) hR
  have hrect : ∀ N, 2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S N, TauCeti.Contour.residue F s) =
      (∫ r in (0 : ℝ)..(c - x N), (-mellinBarnesRayTangent (-Real.pi)) •
          F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) (-Real.pi) r)) +
        (∫ y in φ₁..φ₂, Complex.I • F ((c : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ r in (0 : ℝ)..(c - x N), mellinBarnesRayTangent Real.pi •
          F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) Real.pi r)) -
        Complex.I • (∫ y in φ₁..φ₂, F ((x N : ℂ) + (y : ℂ) * Complex.I)) := by
    intro N
    rw [← integral_rectBoundary_eq_two_pi_I_mul_sum_residue (hxc N) hφ (hU N) (hrectU N)
      (hS N) (hdiff N) (hmero N), leftLoop_lower_trunc_eq, sub_eq_add_neg _ (∫ u in x N..c, _),
      leftLoop_upper_trunc_eq]
    simp only [smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  have hlim2pi : Tendsto
      (fun N ↦ 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S N, TauCeti.Contour.residue F s)
      atTop (𝓝 (mellinBarnesLeftLoop c φ₁ φ₂ F)) := by
    simp_rw [hrect]
    rw [mellinBarnesLeftLoop_apply, mellinBarnesContourIntegral_apply,
      ← sub_zero (_ + _ + _)]
    exact ((hlo.add tendsto_const_nhds).add hhi).sub
      (by simpa only [smul_zero] using hcross.const_smul Complex.I)
  have hmul := hlim2pi.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  simpa only [inv_mul_cancel_left₀ two_pi_I_ne_zero'] using hmul

/-- Ordered partial-sum residue limit for `Complex.mellinBarnesLeftLoop` along a sequence of poles
`p : ℕ → ℂ` with antitone real parts in `(-∞, c)` separated by abscissae `x N → -∞`. -/
theorem tendsto_sum_range_residue_mellinBarnesLeftLoop {c φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂)
    {U : Set ℂ} (hU : IsOpen U)
    (hsubU : {s : ℂ | s.re ≤ c ∧ s.im ∈ Set.Icc φ₁ φ₂} ⊆ U)
    {p : ℕ → ℂ} (hinj : Function.Injective p) (hanti : Antitone (fun n ↦ (p n).re))
    (hp₀ : (p 0).re < c) (hpim : ∀ n, (p n).im ∈ Set.Ioo φ₁ φ₂)
    {F : ℂ → ℂ} (hdiff : DifferentiableOn ℂ F (U \ Set.range p))
    (hmero : ∀ n, MeromorphicAt F (p n))
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ (-Real.pi) Real.pi F)
    {x : ℕ → ℝ} (hx_bot : Tendsto x atTop atBot)
    (hx_sep : ∀ N, (p (N + 1)).re < x N ∧ x N < (p N).re)
    (hcross : Tendsto (fun N ↦ ∫ y in φ₁..φ₂, F ((x N : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, TauCeti.Contour.residue F (p k)) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * mellinBarnesLeftLoop c φ₁ φ₂ F)) := by
  let S : ℕ → Finset ℂ := fun N ↦ (Finset.range (N + 1)).image p
  let UN : ℕ → Set ℂ := fun N ↦ U ∩ {s : ℂ | (p (N + 1)).re < s.re}
  have hxc : ∀ N, x N < c := fun N ↦
    (hx_sep N).2.trans_le ((hanti (Nat.zero_le N)).trans hp₀.le)
  have ht := tendsto_sum_residue_mellinBarnesLeftLoop hφ hloop hx_bot hxc
    (U := UN) (S := S)
    (fun N ↦ hU.inter (isOpen_lt continuous_const Complex.continuous_re))
    (fun N s hs ↦ by
      have hre : s.re ∈ Set.Icc (x N) c := by
        simpa [Rectangle, uIcc_of_le (hxc N).le] using hs.1
      have him : s.im ∈ Set.Icc φ₁ φ₂ := by
        simpa [Rectangle, uIcc_of_le hφ.le] using hs.2
      exact ⟨hsubU ⟨hre.2, him⟩, (hx_sep N).1.trans_le hre.1⟩)
    (fun N s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ⟨⟨(hx_sep N).2.trans_le (hanti hkN),
        (hanti (Nat.zero_le k)).trans_lt hp₀⟩, hpim k⟩)
    (fun N ↦ hdiff.mono fun s ⟨⟨hsU, hsgt⟩, hsnotS⟩ ↦ ⟨hsU, by
      rintro ⟨k, rfl⟩
      apply hsnotS
      rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      by_contra hge
      exact not_le_of_gt hsgt (hanti (Nat.not_lt.mp hge))⟩)
    (fun N s hs ↦ by rcases Finset.mem_image.mp hs with ⟨k, _, rfl⟩; exact hmero k)
    hcross
  have hsum_eq : ∀ N, (∑ s ∈ S N, TauCeti.Contour.residue F s) =
      ∑ k ∈ Finset.range (N + 1), TauCeti.Contour.residue F (p k) :=
    fun N ↦ Finset.sum_image fun _ _ _ _ h ↦ hinj h
  simp_rw [hsum_eq] at ht
  exact (tendsto_add_atTop_iff_nat 1).mp ht

/-- `HasSum` residue evaluation for `Complex.mellinBarnesLeftLoop` when the residue series over
`p : ℕ → ℂ` is summable. -/
theorem hasSum_residue_mellinBarnesLeftLoop {c φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂)
    {U : Set ℂ} (hU : IsOpen U)
    (hsubU : {s : ℂ | s.re ≤ c ∧ s.im ∈ Set.Icc φ₁ φ₂} ⊆ U)
    {p : ℕ → ℂ} (hinj : Function.Injective p) (hanti : Antitone (fun n ↦ (p n).re))
    (hp₀ : (p 0).re < c) (hpim : ∀ n, (p n).im ∈ Set.Ioo φ₁ φ₂)
    {F : ℂ → ℂ} (hdiff : DifferentiableOn ℂ F (U \ Set.range p))
    (hmero : ∀ n, MeromorphicAt F (p n))
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ (-Real.pi) Real.pi F)
    {x : ℕ → ℝ} (hx_bot : Tendsto x atTop atBot)
    (hx_sep : ∀ N, (p (N + 1)).re < x N ∧ x N < (p N).re)
    (hcross : Tendsto (fun N ↦ ∫ y in φ₁..φ₂, F ((x N : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0))
    (hsum : Summable (fun n ↦ TauCeti.Contour.residue F (p n))) :
    HasSum (fun n ↦ TauCeti.Contour.residue F (p n))
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * mellinBarnesLeftLoop c φ₁ φ₂ F) := by
  have ht := tendsto_sum_range_residue_mellinBarnesLeftLoop hφ hU hsubU hinj hanti hp₀ hpim
    hdiff hmero hloop hx_bot hx_sep hcross
  rw [← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ht]
  exact hsum.hasSum

/-- Residue `tsum` formula `mellinBarnesLeftLoop c φ₁ φ₂ F = 2πi * ∑' n, residue F (p n)`. -/
theorem mellinBarnesLeftLoop_eq_two_pi_I_mul_tsum_residue {c φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂)
    {U : Set ℂ} (hU : IsOpen U)
    (hsubU : {s : ℂ | s.re ≤ c ∧ s.im ∈ Set.Icc φ₁ φ₂} ⊆ U)
    {p : ℕ → ℂ} (hinj : Function.Injective p) (hanti : Antitone (fun n ↦ (p n).re))
    (hp₀ : (p 0).re < c) (hpim : ∀ n, (p n).im ∈ Set.Ioo φ₁ φ₂)
    {F : ℂ → ℂ} (hdiff : DifferentiableOn ℂ F (U \ Set.range p))
    (hmero : ∀ n, MeromorphicAt F (p n))
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ (-Real.pi) Real.pi F)
    {x : ℕ → ℝ} (hx_bot : Tendsto x atTop atBot)
    (hx_sep : ∀ N, (p (N + 1)).re < x N ∧ x N < (p N).re)
    (hcross : Tendsto (fun N ↦ ∫ y in φ₁..φ₂, F ((x N : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0))
    (hsum : Summable (fun n ↦ TauCeti.Contour.residue F (p n))) :
    mellinBarnesLeftLoop c φ₁ φ₂ F =
      2 * (Real.pi : ℂ) * Complex.I * ∑' n : ℕ, TauCeti.Contour.residue F (p n) := by
  rw [(hasSum_residue_mellinBarnesLeftLoop hφ hU hsubU hinj hanti hp₀ hpim hdiff hmero
    hloop hx_bot hx_sep hcross hsum).tsum_eq, mul_inv_cancel_left₀ two_pi_I_ne_zero']

private lemma rightLoop_lower_trunc_eq (c x φ₁ : ℝ) (F : ℂ → ℂ) :
    (∫ u in c..x, F ((u : ℂ) + (φ₁ : ℂ) * Complex.I)) =
      -(∫ r in (0 : ℝ)..(x - c), (-mellinBarnesRayTangent 0) •
        F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) 0 r)) := by
  have hsub := intervalIntegral.integral_comp_add_left
    (fun u : ℝ ↦ F ((u : ℂ) + (φ₁ : ℂ) * Complex.I)) (a := 0) (b := x - c) c
  simp only [add_zero, add_sub_cancel] at hsub
  rw [← intervalIntegral.integral_neg]
  refine hsub.symm.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
  rw [mellinBarnesRayTangent_zero, neg_one_smul, neg_neg, mellinBarnesRayPoint_apply,
    ← mellinBarnesRayTangent_apply, mellinBarnesRayTangent_zero]
  congr 1; push_cast; ring

private lemma rightLoop_upper_trunc_eq (c x φ₂ : ℝ) (F : ℂ → ℂ) :
    -(∫ u in c..x, F ((u : ℂ) + (φ₂ : ℂ) * Complex.I)) =
      -(∫ r in (0 : ℝ)..(x - c), mellinBarnesRayTangent 0 •
        F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) 0 r)) := by
  congr 1
  have hsub := intervalIntegral.integral_comp_add_left
    (fun u : ℝ ↦ F ((u : ℂ) + (φ₂ : ℂ) * Complex.I)) (a := 0) (b := x - c) c
  simp only [add_zero, add_sub_cancel] at hsub
  refine hsub.symm.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
  rw [mellinBarnesRayTangent_zero, one_smul, mellinBarnesRayPoint_apply,
    ← mellinBarnesRayTangent_apply, mellinBarnesRayTangent_zero]
  congr 1; push_cast; ring

/-- General rectangular exhaustion theorem for `Complex.mellinBarnesRightLoop`: as `x N → +∞`
(`c < x N`) with vanishing vertical cross-integrals over `[φ₁, φ₂]`, the residue sums over the
poles `S N` inside `(c, x N) ×ℂ (φ₁, φ₂)` converge to
`(2 * π * I)⁻¹ * mellinBarnesRightLoop c φ₁ φ₂ F`. -/
theorem tendsto_sum_residue_mellinBarnesRightLoop {c φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂) {F : ℂ → ℂ}
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ 0 0 F)
    {x : ℕ → ℝ} (hx_top : Tendsto x atTop atTop) (hcx : ∀ N, c < x N)
    {U : ℕ → Set ℂ} {S : ℕ → Finset ℂ}
    (hU : ∀ N, IsOpen (U N))
    (hrectU : ∀ N, Rectangle ((c : ℂ) + (φ₁ : ℂ) * Complex.I)
      ((x N : ℂ) + (φ₂ : ℂ) * Complex.I) ⊆ U N)
    (hS : ∀ N, ∀ s ∈ S N, s ∈ Set.Ioo c (x N) ×ℂ Set.Ioo φ₁ φ₂)
    (hdiff : ∀ N, DifferentiableOn ℂ F (U N \ (S N : Set ℂ)))
    (hmero : ∀ N, ∀ s ∈ S N, MeromorphicAt F s)
    (hcross : Tendsto (fun N ↦ ∫ y in φ₁..φ₂, F ((x N : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ s ∈ S N, TauCeti.Contour.residue F s) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * mellinBarnesRightLoop c φ₁ φ₂ F)) := by
  rw [mellinBarnesIntegrable_iff] at hloop
  have hR : Tendsto (fun N ↦ x N - c) atTop atTop :=
    hx_top.atTop_add tendsto_const_nhds
  have hlo := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (hloop.1.smul (-mellinBarnesRayTangent 0)) hR
  have hhi := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (hloop.2.2.smul (mellinBarnesRayTangent 0)) hR
  have hrect : ∀ N, 2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S N, TauCeti.Contour.residue F s) =
      -((∫ r in (0 : ℝ)..(x N - c), (-mellinBarnesRayTangent 0) •
          F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) 0 r)) +
        (∫ y in φ₁..φ₂, Complex.I • F ((c : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ r in (0 : ℝ)..(x N - c), mellinBarnesRayTangent 0 •
          F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) 0 r))) +
        Complex.I • (∫ y in φ₁..φ₂, F ((x N : ℂ) + (y : ℂ) * Complex.I)) := by
    intro N
    rw [← integral_rectBoundary_eq_two_pi_I_mul_sum_residue (hcx N) hφ (hU N) (hrectU N)
      (hS N) (hdiff N) (hmero N), rightLoop_lower_trunc_eq, sub_eq_add_neg _ (∫ u in c..x N, _),
      rightLoop_upper_trunc_eq]
    simp only [smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  have hlim2pi : Tendsto
      (fun N ↦ 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S N, TauCeti.Contour.residue F s)
      atTop (𝓝 (mellinBarnesRightLoop c φ₁ φ₂ F)) := by
    simp_rw [hrect]
    rw [mellinBarnesRightLoop_apply, mellinBarnesContourIntegral_apply, ← add_zero (-((_ + _) + _))]
    exact ((hlo.add tendsto_const_nhds).add hhi).neg.add
      (by simpa only [smul_zero] using hcross.const_smul Complex.I)
  have hmul := hlim2pi.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  simpa only [inv_mul_cancel_left₀ two_pi_I_ne_zero'] using hmul

/-- Ordered partial-sum residue limit for `Complex.mellinBarnesRightLoop` along a sequence of poles
`q : ℕ → ℂ` with monotone real parts in `(c, +∞)` separated by abscissae `x N → +∞`. -/
theorem tendsto_sum_range_residue_mellinBarnesRightLoop {c φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂)
    {U : Set ℂ} (hU : IsOpen U)
    (hsubU : {s : ℂ | c ≤ s.re ∧ s.im ∈ Set.Icc φ₁ φ₂} ⊆ U)
    {q : ℕ → ℂ} (hinj : Function.Injective q) (hmono : Monotone (fun n ↦ (q n).re))
    (hq₀ : c < (q 0).re) (hqim : ∀ n, (q n).im ∈ Set.Ioo φ₁ φ₂)
    {F : ℂ → ℂ} (hdiff : DifferentiableOn ℂ F (U \ Set.range q))
    (hmero : ∀ n, MeromorphicAt F (q n))
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ 0 0 F)
    {x : ℕ → ℝ} (hx_top : Tendsto x atTop atTop)
    (hx_sep : ∀ N, (q N).re < x N ∧ x N < (q (N + 1)).re)
    (hcross : Tendsto (fun N ↦ ∫ y in φ₁..φ₂, F ((x N : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, TauCeti.Contour.residue F (q k)) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * mellinBarnesRightLoop c φ₁ φ₂ F)) := by
  let S : ℕ → Finset ℂ := fun N ↦ (Finset.range (N + 1)).image q
  let UN : ℕ → Set ℂ := fun N ↦ U ∩ {s : ℂ | s.re < (q (N + 1)).re}
  have hcx : ∀ N, c < x N := fun N ↦
    (hq₀.trans_le (hmono (Nat.zero_le N))).trans (hx_sep N).1
  have ht := tendsto_sum_residue_mellinBarnesRightLoop hφ hloop hx_top hcx
    (U := UN) (S := S)
    (fun N ↦ hU.inter (isOpen_lt Complex.continuous_re continuous_const))
    (fun N s hs ↦ by
      have hre : s.re ∈ Set.Icc c (x N) := by
        simpa [Rectangle, uIcc_of_le (hcx N).le] using hs.1
      have him : s.im ∈ Set.Icc φ₁ φ₂ := by
        simpa [Rectangle, uIcc_of_le hφ.le] using hs.2
      exact ⟨hsubU ⟨hre.1, him⟩, hre.2.trans_lt (hx_sep N).2⟩)
    (fun N s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ⟨⟨hq₀.trans_le (hmono (Nat.zero_le k)),
        (hmono hkN).trans_lt (hx_sep N).1⟩, hqim k⟩)
    (fun N ↦ hdiff.mono fun s ⟨⟨hsU, hslt⟩, hsnotS⟩ ↦ ⟨hsU, by
      rintro ⟨k, rfl⟩
      apply hsnotS
      rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      by_contra hge
      exact not_le_of_gt hslt (hmono (Nat.not_lt.mp hge))⟩)
    (fun N s hs ↦ by rcases Finset.mem_image.mp hs with ⟨k, _, rfl⟩; exact hmero k)
    hcross
  have hsum_eq : ∀ N, (∑ s ∈ S N, TauCeti.Contour.residue F s) =
      ∑ k ∈ Finset.range (N + 1), TauCeti.Contour.residue F (q k) :=
    fun N ↦ Finset.sum_image fun _ _ _ _ h ↦ hinj h
  simp_rw [hsum_eq] at ht
  exact (tendsto_add_atTop_iff_nat 1).mp ht

/-- `HasSum` residue evaluation for `Complex.mellinBarnesRightLoop` when the residue series over
`q : ℕ → ℂ` is summable. -/
theorem hasSum_residue_mellinBarnesRightLoop {c φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂)
    {U : Set ℂ} (hU : IsOpen U)
    (hsubU : {s : ℂ | c ≤ s.re ∧ s.im ∈ Set.Icc φ₁ φ₂} ⊆ U)
    {q : ℕ → ℂ} (hinj : Function.Injective q) (hmono : Monotone (fun n ↦ (q n).re))
    (hq₀ : c < (q 0).re) (hqim : ∀ n, (q n).im ∈ Set.Ioo φ₁ φ₂)
    {F : ℂ → ℂ} (hdiff : DifferentiableOn ℂ F (U \ Set.range q))
    (hmero : ∀ n, MeromorphicAt F (q n))
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ 0 0 F)
    {x : ℕ → ℝ} (hx_top : Tendsto x atTop atTop)
    (hx_sep : ∀ N, (q N).re < x N ∧ x N < (q (N + 1)).re)
    (hcross : Tendsto (fun N ↦ ∫ y in φ₁..φ₂, F ((x N : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0))
    (hsum : Summable (fun n ↦ TauCeti.Contour.residue F (q n))) :
    HasSum (fun n ↦ TauCeti.Contour.residue F (q n))
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * mellinBarnesRightLoop c φ₁ φ₂ F) := by
  have ht := tendsto_sum_range_residue_mellinBarnesRightLoop hφ hU hsubU hinj hmono hq₀ hqim
    hdiff hmero hloop hx_top hx_sep hcross
  rw [← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ht]
  exact hsum.hasSum

/-- Residue `tsum` formula `mellinBarnesRightLoop c φ₁ φ₂ F = 2πi * ∑' n, residue F (q n)`. -/
theorem mellinBarnesRightLoop_eq_two_pi_I_mul_tsum_residue {c φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂)
    {U : Set ℂ} (hU : IsOpen U)
    (hsubU : {s : ℂ | c ≤ s.re ∧ s.im ∈ Set.Icc φ₁ φ₂} ⊆ U)
    {q : ℕ → ℂ} (hinj : Function.Injective q) (hmono : Monotone (fun n ↦ (q n).re))
    (hq₀ : c < (q 0).re) (hqim : ∀ n, (q n).im ∈ Set.Ioo φ₁ φ₂)
    {F : ℂ → ℂ} (hdiff : DifferentiableOn ℂ F (U \ Set.range q))
    (hmero : ∀ n, MeromorphicAt F (q n))
    (hloop : mellinBarnesIntegrable c φ₁ φ₂ 0 0 F)
    {x : ℕ → ℝ} (hx_top : Tendsto x atTop atTop)
    (hx_sep : ∀ N, (q N).re < x N ∧ x N < (q (N + 1)).re)
    (hcross : Tendsto (fun N ↦ ∫ y in φ₁..φ₂, F ((x N : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0))
    (hsum : Summable (fun n ↦ TauCeti.Contour.residue F (q n))) :
    mellinBarnesRightLoop c φ₁ φ₂ F =
      2 * (Real.pi : ℂ) * Complex.I * ∑' n : ℕ, TauCeti.Contour.residue F (q n) := by
  rw [(hasSum_residue_mellinBarnesRightLoop hφ hU hsubU hinj hmono hq₀ hqim hdiff hmero
    hloop hx_top hx_sep hcross hsum).tsum_eq, mul_inv_cancel_left₀ two_pi_I_ne_zero']

end ResidueTheorems

/-! ### Non-vacuity and concrete evaluation witnesses -/

section Witnesses

private lemma integrable_vertical_cexp_sq_div {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun t : ℝ ↦
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  have hexp :=
    (mellinBarnesIntegrable_vertical_iff c _).mp (mellinBarnesIntegrable_vertical_exp_sq c)
  refine (hexp.norm.const_mul |c|⁻¹).mono' ?_ (.of_forall fun t ↦ ?_)
  · refine Continuous.aestronglyMeasurable
        (Continuous.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_)
    have hre : ((c : ℂ) + (t : ℂ) * Complex.I).re = (0 : ℂ).re := congrArg Complex.re ht
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, Complex.zero_re] at hre
    have hc0 : c = 0 := by linarith
    exact hc hc0
  · have hre : |c| ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * Complex.I)
    rw [norm_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (abs_pos.mpr hc) hre) (norm_nonneg _)

/-- Residue witness `residue (fun s ↦ exp (s ^ 2) / s) 0 = 1`. -/
theorem residue_cexp_sq_div_zero :
    TauCeti.Contour.residue (fun s : ℂ ↦ Complex.exp (s ^ 2) / s) 0 = 1 := by
  have hmero : MeromorphicAt (fun s : ℂ ↦ Complex.exp (s ^ 2) / s) 0 :=
    ((Complex.differentiable_exp.comp (differentiable_id.pow 2)).analyticAt 0).meromorphicAt.div
      analyticAt_id.meromorphicAt
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero ?_
  have hcont : ContinuousAt (fun s : ℂ ↦ Complex.exp (s ^ 2)) 0 := by fun_prop
  have heq : (fun s : ℂ ↦ (s - 0) * (Complex.exp (s ^ 2) / s)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun s : ℂ ↦ Complex.exp (s ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    rw [sub_zero, mul_div_cancel₀ _ hs]
  simpa using (hcont.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- Vertical Mellin--Barnes residue jump witness across `s = 0` for `s ↦ exp (s ^ 2) / s`. -/
theorem mellinBarnesVertical_cexp_sq_div_sub :
    mellinBarnesVertical 1 (fun s : ℂ ↦ Complex.exp (s ^ 2) / s) -
      mellinBarnesVertical (-1) (fun s : ℂ ↦ Complex.exp (s ^ 2) / s) =
      2 * (Real.pi : ℂ) * Complex.I := by
  let F : ℂ → ℂ := fun s ↦ Complex.exp (s ^ 2) / s
  have hdiff : DifferentiableOn ℂ F (Set.univ \ {(0 : ℂ)}) :=
    (Differentiable.cexp (differentiable_id.pow 2)).differentiableOn.div
      differentiableOn_id fun _ hs ↦ hs.2
  have hmero : MeromorphicAt F 0 :=
    ((Complex.differentiable_exp.comp (differentiable_id.pow 2)).analyticAt 0).meromorphicAt.div
      analyticAt_id.meromorphicAt
  let g : ℝ → ℝ := fun y ↦ Real.exp 1 * Real.exp (-1 * y ^ 2)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have hpow : Tendsto (fun y : ℝ ↦ -1 * y ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        |>.congr fun y ↦ by dsimp; ring
    simpa [g, mul_zero] using (Real.tendsto_exp_atBot.comp hpow).const_mul (Real.exp 1)
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    have heven : g = fun y ↦ g (-y) := by ext y; simp [g]
    rw [heven]; exact hg_top.comp tendsto_neg_atBot_atTop
  have hbound_abs : ∀ y : ℝ, 1 ≤ |y| → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y := by
    intro y hy x hx
    have hnorm : 1 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ :=
      hy.trans (by simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I))
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hre : (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2).re = x ^ 2 + (-1 * y ^ 2) := by
      simp [sq]; ring
    calc ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖
        = Real.exp (x ^ 2 + (-1 * y ^ 2)) / ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
            simp only [F, norm_div, Complex.norm_exp, hre]
      _ ≤ Real.exp (x ^ 2 + (-1 * y ^ 2)) / 1 :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one hnorm
      _ ≤ g y := by
          rw [div_one, Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx2) (Real.exp_nonneg _)
  have hbot : ∀ᶠ y : ℝ in atBot, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y := by
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
    exact hbound_abs y (by rw [abs_of_neg (by linarith)]; linarith)
  have htop : ∀ᶠ y : ℝ in atTop, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact hbound_abs y (by rw [abs_of_nonneg (by linarith)]; exact hy)
  have hshift := mellinBarnesVertical_sub_eq_two_pi_I_mul_residue (by norm_num : (-1 : ℝ) < 1)
    isOpen_univ (subset_univ _) (by simp : (0 : ℂ).re ∈ Set.Ioo (-1 : ℝ) 1) hdiff hmero
    (integrable_vertical_cexp_sq_div (by norm_num))
    (integrable_vertical_cexp_sq_div (by norm_num)) hbot htop hg_bot hg_top
  simpa [F, residue_cexp_sq_div_zero] using hshift

/-- Exact evaluation `mellinBarnesVertical 1 (fun s ↦ exp (s ^ 2) / s) = π * I` combining the
vertical residue jump across `0` with odd reflection symmetry. -/
theorem mellinBarnesVertical_one_cexp_sq_div :
    mellinBarnesVertical 1 (fun s : ℂ ↦ Complex.exp (s ^ 2) / s) =
      (Real.pi : ℂ) * Complex.I := by
  let F : ℂ → ℂ := fun s ↦ Complex.exp (s ^ 2) / s
  have hodd : mellinBarnesVertical (-1) F = -mellinBarnesVertical 1 F := by
    have hneg := mellinBarnesVertical_comp_neg 1 F
    have hfun : (fun s : ℂ ↦ F (-s)) = fun s : ℂ ↦ -F s := by
      ext s; simp only [F, neg_sq, div_neg]
    rw [hfun, mellinBarnesVertical_neg] at hneg
    exact hneg.symm
  have hjump : mellinBarnesVertical 1 F - mellinBarnesVertical (-1) F =
      2 * (Real.pi : ℂ) * Complex.I := mellinBarnesVertical_cexp_sq_div_sub
  rw [hodd, sub_neg_eq_add, ← two_mul] at hjump
  exact mul_left_cancel₀ two_ne_zero (by linear_combination hjump)

/-- Strip-invariance witness: `mellinBarnesVertical c (fun s ↦ exp (s ^ 2) / s) = π * I` for all
`0 < c`. -/
theorem mellinBarnesVertical_pos_cexp_sq_div {c : ℝ} (hc : 0 < c) :
    mellinBarnesVertical c (fun s : ℂ ↦ Complex.exp (s ^ 2) / s) =
      (Real.pi : ℂ) * Complex.I := by
  let F : ℂ → ℂ := fun s ↦ Complex.exp (s ^ 2) / s
  let b : ℝ := max c 1 + 1
  have hc_mem : c ∈ Set.Ioo 0 b := ⟨hc, by dsimp [b]; linarith [le_max_left c 1]⟩
  have h1_mem : (1 : ℝ) ∈ Set.Ioo 0 b := ⟨zero_lt_one, by dsimp [b]; linarith [le_max_right c 1]⟩
  have hdiff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re ∧ s.re < b} :=
    (Differentiable.cexp (differentiable_id.pow 2)).differentiableOn.div differentiableOn_id
      fun s hs hs0 ↦ absurd (hs0 ▸ hs.1) (lt_irrefl 0)
  let g : ℝ → ℝ := fun y ↦ Real.exp (b ^ 2) * Real.exp (-1 * y ^ 2)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have hpow : Tendsto (fun y : ℝ ↦ -1 * y ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        |>.congr fun y ↦ by dsimp; ring
    simpa [g, mul_zero] using (Real.tendsto_exp_atBot.comp hpow).const_mul (Real.exp (b ^ 2))
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    have heven : g = fun y ↦ g (-y) := by ext y; simp [g]
    rw [heven]; exact hg_top.comp tendsto_neg_atBot_atTop
  have hbound_abs : ∀ y : ℝ, 1 ≤ |y| → ∀ x ∈ uIcc c 1,
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y := by
    intro y hy x hx
    have hnorm : 1 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ :=
      hy.trans (by simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I))
    have hpos_x : 0 < x := (lt_min hc zero_lt_one).trans_le hx.1
    have hlt_x : x < b := hx.2.trans_lt (by dsimp [b]; linarith [le_max_left c 1, le_max_right c 1])
    have hx2 : x ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hlt_x.le
    have hre : (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2).re = x ^ 2 + (-1 * y ^ 2) := by
      simp [sq]; ring
    calc ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖
        = Real.exp (x ^ 2 + (-1 * y ^ 2)) / ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
            simp only [F, norm_div, Complex.norm_exp, hre]
      _ ≤ Real.exp (x ^ 2 + (-1 * y ^ 2)) / 1 :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one hnorm
      _ ≤ g y := by
          rw [div_one, Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx2) (Real.exp_nonneg _)
  have hbot : ∀ᶠ y : ℝ in atBot, ∀ x ∈ uIcc c 1, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y := by
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
    exact hbound_abs y (by rw [abs_of_neg (by linarith)]; linarith)
  have htop : ∀ᶠ y : ℝ in atTop, ∀ x ∈ uIcc c 1, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact hbound_abs y (by rw [abs_of_nonneg (by linarith)]; exact hy)
  rw [mellinBarnesVertical_eq_of_differentiableOn_strip_of_bound hc_mem h1_mem hdiff
    (integrable_vertical_cexp_sq_div hc.ne') (integrable_vertical_cexp_sq_div one_ne_zero)
    hbot htop hg_bot hg_top]
  exact mellinBarnesVertical_one_cexp_sq_div

/-- Hankel-type left-loop witness `mellinBarnesLeftLoop 1 (-1) 1 (fun s ↦ exp s / s) = 2πi`. -/
theorem mellinBarnesLeftLoop_cexp_div :
    mellinBarnesLeftLoop 1 (-1) 1 (fun s : ℂ ↦ Complex.exp s / s) =
      2 * (Real.pi : ℂ) * Complex.I := by
  let F : ℂ → ℂ := fun s ↦ Complex.exp s / s
  have hmero : MeromorphicAt F 0 :=
    (Complex.differentiable_exp.analyticAt 0).meromorphicAt.div analyticAt_id.meromorphicAt
  have hres0 : TauCeti.Contour.residue F 0 = 1 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero ?_
    have heq : (fun s : ℂ ↦ (s - 0) * F s) =ᶠ[𝓝[≠] (0 : ℂ)] Complex.exp := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
      simp only [F, sub_zero, mul_div_cancel₀ _ hs]
    simpa using (Complex.continuous_exp.continuousAt.mono_left nhdsWithin_le_nhds).congr' heq.symm
  have hray_int : ∀ φ : ℝ, φ ≠ 0 →
      IntegrableOn (fun r : ℝ ↦ F (((1 - r : ℝ) : ℂ) + (φ : ℂ) * Complex.I)) (Set.Ioi 0) := by
    intro φ hφ
    refine (((integrableOn_exp_neg_Ioi 0).const_mul (Real.exp 1 / |φ|)).mono' ?_ ?_)
    · refine (Continuous.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_).aestronglyMeasurable
      have him : φ = 0 := by simpa using congrArg Complex.im hr
      exact hφ him
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      have hnorm : |φ| ≤ ‖((1 - r : ℝ) : ℂ) + (φ : ℂ) * Complex.I‖ := by
        simpa using Complex.abs_im_le_norm (((1 - r : ℝ) : ℂ) + (φ : ℂ) * Complex.I)
      dsimp only [F]
      rw [norm_div, Complex.norm_exp]
      have hre : (((1 - r : ℝ) : ℂ) + (φ : ℂ) * Complex.I).re = 1 + -r := by simp; ring
      rw [hre, Real.exp_add]
      calc Real.exp 1 * Real.exp (-r) / ‖((1 - r : ℝ) : ℂ) + (φ : ℂ) * Complex.I‖
          ≤ Real.exp 1 * Real.exp (-r) / |φ| :=
            div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hφ) hnorm
        _ = Real.exp 1 / |φ| * Real.exp (-r) := by ring
  have hloop : mellinBarnesIntegrable 1 (-1) 1 (-Real.pi) Real.pi F := by
    rw [mellinBarnesIntegrable_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine (hray_int (-1) (by norm_num)).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
      dsimp only
      congr 1
      rw [mellinBarnesRayPoint_apply, ← mellinBarnesRayTangent_apply, mellinBarnesRayTangent_neg_pi]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg, mul_neg, mul_one,
        neg_mul]
      ring
    · refine (Continuous.intervalIntegrable
        (Continuous.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_) (-1) 1)
      have hre := congrArg Complex.re hy; simp at hre
    · refine (hray_int 1 one_ne_zero).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
      dsimp only
      congr 1
      rw [mellinBarnesRayPoint_apply, ← mellinBarnesRayTangent_apply, mellinBarnesRayTangent_pi]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, mul_neg, mul_one]
      ring
  let x : ℕ → ℝ := fun N ↦ -((N : ℝ) + 1)
  have hx_bot : Tendsto x atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcross : Tendsto (fun N ↦ ∫ y in (-1 : ℝ)..1, F ((x N : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N ↦ Real.exp (x N) * |(1 : ℝ) - (-1)|) (fun N ↦ ?_) ?_
    · refine intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (x N)) fun y _ ↦ ?_
      have hnorm : 1 ≤ ‖(x N : ℂ) + (y : ℂ) * Complex.I‖ := by
        have hxN : 1 ≤ |x N| := by
          dsimp [x]
          rw [abs_neg, abs_of_nonneg (by positivity)]
          linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        exact hxN.trans (by simpa using Complex.abs_re_le_norm ((x N : ℂ) + (y : ℂ) * Complex.I))
      rw [norm_div, Complex.norm_exp, show ((x N : ℂ) + (y : ℂ) * Complex.I).re = x N by simp]
      exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one hnorm).trans_eq (div_one _)
    · simpa [zero_mul] using (Real.tendsto_exp_atBot.comp hx_bot).mul_const (|(1 : ℝ) - (-1)|)
  have ht := tendsto_sum_residue_mellinBarnesLeftLoop (by norm_num : (-1 : ℝ) < 1) hloop hx_bot
    (fun N ↦ by dsimp [x]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    (U := fun _ ↦ Set.univ) (S := fun _ ↦ {(0 : ℂ)})
    (fun _ ↦ isOpen_univ) (fun _ ↦ subset_univ _)
    (fun N s hs ↦ by
      rw [Finset.mem_singleton.mp hs]
      have hxN : x N < 0 := by dsimp [x]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      exact ⟨⟨by simpa using hxN, by simp⟩, by simp⟩)
    (fun _ ↦ Complex.differentiable_exp.differentiableOn.div differentiableOn_id
      fun s hs ↦ by simpa using hs.2)
    (fun _ s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact hmero)
    hcross
  simp only [Finset.sum_singleton, hres0] at ht
  have heq := tendsto_nhds_unique tendsto_const_nhds ht
  calc mellinBarnesLeftLoop 1 (-1) 1 F
      = 2 * (Real.pi : ℂ) * Complex.I *
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * mellinBarnesLeftLoop 1 (-1) 1 F) := by
          rw [mul_inv_cancel_left₀ two_pi_I_ne_zero']
    _ = 2 * (Real.pi : ℂ) * Complex.I := by rw [← heq, mul_one]

end Witnesses

end Complex
