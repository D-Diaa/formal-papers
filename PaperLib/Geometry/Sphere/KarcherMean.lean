module

public import PaperLib.Geometry.Sphere.KarcherVariation

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Convergence
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Existence and Uniqueness of Weighted Spherical Karcher Means

Proof of Buss and Fillmore (2001) Theorem 1 on origin-centered spheres `Metric.sphere (0 : E) r`
for finite-dimensional real inner product spaces `E`, assuming all data points `q i` lie in the
closed hemisphere `0 ≤ ⟪q i, h⟫` and at least one positively weighted point lies in the open
hemisphere `0 < ⟪q i₀, h⟫`.

## Main declarations

* `Metric.isSphericalKarcherMean_mem_openHemisphere`,
  `Metric.inner_pos_of_isSphericalKarcherMean`: Part (a), every global minimizer lies in the
  open hemisphere.
* `Metric.pos_secondVariation_of_isSphericalKarcherCritical`,
  `Metric.isLocalMin_sphericalKarcherObj_of_isSphericalKarcherCritical`: Part (b), strict positive
  definiteness of the second variation and strict local minimality at every tangential critical
  point in the open hemisphere.
* `Metric.existsUnique_isSphericalKarcherCritical_openHemisphere`,
  `Metric.existsUnique_isSphericalKarcherMean`,
  `Metric.isSphericalKarcherMean_iff_isSphericalKarcherCritical_of_inner_pos`: Part (c),
  existence and uniqueness of the critical point in the open hemisphere and of the global spherical
  Karcher mean via a cutoff negative gradient flow on a forward-invariant closed ball in `(ℝ ∙ h)ᗮ`.
* `Metric.euclideanFinTwo_karcherMean_symmetric_pair`: concrete `EuclideanSpace ℝ (Fin 2)` witness
  confirming that `(1, 0)` is the unique Karcher mean of `(cos (π / 4), ±sin (π / 4))` with equal
  weights `1 / 2`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace Metric

/-! ### Gnomonic Chart and Unit-Sphere Karcher Mean -/

section UnitSphereBussFillmore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma ne_neg_of_inner_pos_of_inner_nonneg {x q h : E}
    (hxh : 0 < ⟪x, h⟫) (hqh : 0 ≤ ⟪q, h⟫) : q ≠ -x := by
  rintro rfl; rw [inner_neg_left] at hqh; linarith

/-- Part (a) of Buss–Fillmore Theorem 1 at radius `r = 1`: every global minimizer of the
weighted spherical Karcher objective lies in `openHemisphere (h : E)`. -/
theorem isSphericalKarcherMean_mem_openHemisphere (h : sphere (0 : E) 1) {ι : Type*} [Fintype ι]
    {q : ι → sphere (0 : E) 1} {w : ι → ℝ} (hq : ∀ i, q i ∈ closedHemisphere (h : E))
    (hw : ∀ i, 0 ≤ w i) (hq₀ : ∃ i₀, q i₀ ∈ openHemisphere (h : E) ∧ 0 < w i₀)
    {x : sphere (0 : E) 1} (hx : IsSphericalKarcherMean 1 q w x) :
    x ∈ openHemisphere (h : E) := by
  rw [mem_openHemisphere]; by_contra hle; push Not at hle
  obtain ⟨i₀, hi₀_mem, hi₀_w⟩ := hq₀; rw [mem_openHemisphere] at hi₀_mem
  rcases hle.lt_or_eq with hlt | heq
  · let xtildeVec : E := (x : E) - (2 * ⟪(x : E), (h : E)⟫) • (h : E)
    have hxtilde_norm : ‖xtildeVec‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere h, real_inner_smul_right, mul_one, sq_abs]; ring
    let xtilde : sphere (0 : E) 1 := ⟨xtildeVec, mem_sphere_zero_iff_norm.2 hxtilde_norm⟩
    have hinner_diff : ∀ i, ⟪(xtilde : E), (q i : E)⟫ - ⟪(x : E), (q i : E)⟫ =
        -(2 * ⟪(x : E), (h : E)⟫) * ⟪(h : E), (q i : E)⟫ := fun i ↦ by
      change ⟪xtildeVec, (q i : E)⟫ - ⟪(x : E), (q i : E)⟫ = _
      rw [inner_sub_left, real_inner_smul_left]; ring
    have hdist_le : ∀ i,
        sphericalDist 1 xtilde (q i) ^ 2 ≤ sphericalDist 1 x (q i) ^ 2 := fun i ↦ by
      have hle' : ⟪(x : E), (q i : E)⟫ ≤ ⟪(xtilde : E), (q i : E)⟫ := by
        have hqi : 0 ≤ ⟪(h : E), (q i : E)⟫ := by
          rw [real_inner_comm]; exact mem_closedHemisphere.1 (hq i)
        nlinarith [hinner_diff i]
      rw [sphericalDist_one, sphericalDist_one, InnerProductGeometry.angle,
        InnerProductGeometry.angle, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
        norm_eq_of_mem_sphere, mul_one, div_one, div_one]
      exact pow_le_pow_left₀ (Real.arccos_nonneg _) (Real.arccos_le_arccos hle') 2
    have hdist_lt : sphericalDist 1 xtilde (q i₀) ^ 2 < sphericalDist 1 x (q i₀) ^ 2 := by
      have hbd1 : -1 ≤ ⟪(x : E), (q i₀ : E)⟫ := by
        simpa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere (q i₀)] using
          (abs_le.1 (abs_real_inner_le_norm (x : E) (q i₀ : E))).1
      have hbd2 : ⟪(xtilde : E), (q i₀ : E)⟫ ≤ 1 := by
        simpa [norm_eq_of_mem_sphere xtilde, norm_eq_of_mem_sphere (q i₀)] using
          real_inner_le_norm (xtilde : E) (q i₀ : E)
      have hlt' : ⟪(x : E), (q i₀ : E)⟫ < ⟪(xtilde : E), (q i₀ : E)⟫ := by
        have hi0' : 0 < ⟪(h : E), (q i₀ : E)⟫ := by rw [real_inner_comm]; exact hi₀_mem
        nlinarith [hinner_diff i₀]
      rw [sphericalDist_one, sphericalDist_one, InnerProductGeometry.angle,
        InnerProductGeometry.angle, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
        norm_eq_of_mem_sphere, mul_one, div_one, div_one]
      exact pow_lt_pow_left₀ (Real.arccos_lt_arccos hbd1 hlt' hbd2)
        (Real.arccos_nonneg _) (by norm_num)
    have hobj_lt : sphericalKarcherObj 1 q w xtilde < sphericalKarcherObj 1 q w x := by
      simp only [sphericalKarcherObj_apply]
      exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
        (hdist_le i) (hw i)) ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hdist_lt hi₀_w⟩)
        (by norm_num)
    exact hobj_lt.not_ge ((isSphericalKarcherMean_iff 1 q w x).1 hx xtilde)
  · classical
    let γ : ℝ → sphere (0 : E) 1 := TauCeti.greatCircle x h heq
    let S₁ : Finset ι := Finset.univ.filter fun i ↦ (q i : E) = -(x : E)
    let S₂ : Finset ι := Finset.univ.filter fun i ↦ (q i : E) ≠ -(x : E)
    have hi₀_mem_S2 : i₀ ∈ S₂ := Finset.mem_filter.2 ⟨Finset.mem_univ i₀, fun hneg ↦ by
      rw [hneg, inner_neg_left, heq, neg_zero] at hi₀_mem; exact lt_irrefl 0 hi₀_mem⟩
    have hS1_anti : ∀ i ∈ S₁, ∀ t ∈ Icc (0 : ℝ) Real.pi,
        sphericalDist 1 (γ t) (q i) ^ 2 ≤ sphericalDist 1 x (q i) ^ 2 := fun i hi t ht ↦ by
      have hqi : (q i : E) = -(x : E) := (Finset.mem_filter.1 hi).2
      have hinner : ⟪(γ t : E), (q i : E)⟫ = Real.cos (Real.pi - t) := by
        rw [TauCeti.coe_greatCircle_apply, hqi, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere x, one_pow, real_inner_comm (x : E) (h : E), heq, Real.cos_pi_sub]
        ring
      rw [sphericalDist_one, sphericalDist_one, InnerProductGeometry.angle, norm_eq_of_mem_sphere,
        norm_eq_of_mem_sphere, mul_one, div_one, hinner,
        Real.arccos_cos (sub_nonneg.2 ht.2) (sub_le_self _ ht.1),
        hqi, InnerProductGeometry.angle_self_neg_of_ne_zero (ne_zero_of_mem_unit_sphere x)]
      exact pow_le_pow_left₀ (sub_nonneg.2 ht.2) (sub_le_self _ ht.1) 2
    let g₂ : ℝ → ℝ := fun t ↦ ∑ i ∈ S₂, w i * ((1 / 2 : ℝ) * sphericalDist 1 (γ t) (q i) ^ 2)
    have hg₂_deriv : HasDerivAt g₂
        (∑ i ∈ S₂, w i * (-⟪sphericalLogVec (x : E) (q i : E), (h : E)⟫)) 0 :=
      HasDerivAt.fun_sum fun i hi ↦ (hasDerivAt_half_sphericalDist_sq_greatCircle x h (q i) heq
        (Finset.mem_filter.1 hi).2).const_mul (w i)
    have hg₂_pos : 0 < ∑ i ∈ S₂, w i * ⟪sphericalLogVec (x : E) (q i : E), (h : E)⟫ := by
      refine Finset.sum_pos' (fun i hi ↦ mul_nonneg (hw i) ?_) ⟨i₀, hi₀_mem_S2, mul_pos hi₀_w ?_⟩
      · by_cases hqx : (q i : E) = (x : E)
        · simp [hqx]
        · rw [sphericalLogVec_of_ne hqx, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
            heq, mul_zero, sub_zero]
          have hθ := angle_mem_Ioo_of_norm_one (norm_eq_of_mem_sphere x)
            (norm_eq_of_mem_sphere (q i)) hqx (Finset.mem_filter.1 hi).2
          exact mul_nonneg (div_pos hθ.1 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).le
            (mem_closedHemisphere.1 (hq i))
      · have hne : (q i₀ : E) ≠ (x : E) := fun h' ↦ by
          rw [h', heq] at hi₀_mem; exact lt_irrefl 0 hi₀_mem
        rw [sphericalLogVec_of_ne hne, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
          heq, mul_zero, sub_zero]
        have hθ := angle_mem_Ioo_of_norm_one (norm_eq_of_mem_sphere x)
          (norm_eq_of_mem_sphere (q i₀)) hne (Finset.mem_filter.1 hi₀_mem_S2).2
        exact mul_pos (div_pos hθ.1 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)) hi₀_mem
    have hg₂_neg : ∑ i ∈ S₂, w i * (-⟪sphericalLogVec (x : E) (q i : E), (h : E)⟫) < 0 := by
      simpa [mul_neg, Finset.sum_neg_distrib] using hg₂_pos
    have htend : Tendsto (fun t ↦ (g₂ t - g₂ 0) / t) (𝓝[>] 0)
        (𝓝 (∑ i ∈ S₂, w i * (-⟪sphericalLogVec (x : E) (q i : E), (h : E)⟫))) := by
      have hsub : Ioi (0 : ℝ) ⊆ univ \ {0} := fun y (hy : 0 < y) ↦ ⟨mem_univ y, hy.ne'⟩
      have ht : Tendsto (fun t ↦ slope g₂ 0 t) (𝓝[>] 0)
          (𝓝 (∑ i ∈ S₂, w i * (-⟪sphericalLogVec (x : E) (q i : E), (h : E)⟫))) :=
        (hasDerivWithinAt_iff_tendsto_slope.1 hg₂_deriv.hasDerivWithinAt).mono_left
          (nhdsWithin_mono (0 : ℝ) hsub)
      simpa only [slope_def_field, sub_zero] using ht
    have hev_lt : ∀ᶠ t in 𝓝[>] 0, g₂ t < g₂ 0 := by
      filter_upwards [htend.eventually (gt_mem_nhds hg₂_neg), self_mem_nhdsWithin] with t hlt ht0
      have hgt : 0 < t := mem_Ioi.1 ht0
      have hmul : g₂ t - g₂ 0 = ((g₂ t - g₂ 0) / t) * t := by field_simp [hgt.ne']
      nlinarith
    obtain ⟨t, ht_lt, ht_Ioc⟩ := (hev_lt.and (Ioc_mem_nhdsGT Real.pi_pos)).exists
    have hsplit : ∀ y : sphere (0 : E) 1, sphericalKarcherObj 1 q w y =
        (1 / 2 : ℝ) * (∑ i ∈ S₁, w i * sphericalDist 1 y (q i) ^ 2) +
          ∑ i ∈ S₂, w i * ((1 / 2 : ℝ) * sphericalDist 1 y (q i) ^ 2) := fun y ↦ by
      rw [sphericalKarcherObj_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i ↦ (q i : E) = -(x : E)), mul_add, Finset.mul_sum]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum1 : ∑ i ∈ S₁, w i * sphericalDist 1 (γ t) (q i) ^ 2 ≤
        ∑ i ∈ S₁, w i * sphericalDist 1 x (q i) ^ 2 :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (hS1_anti i hi t ⟨ht_Ioc.1.le, ht_Ioc.2⟩) (hw i)
    have hobj_lt : sphericalKarcherObj 1 q w (γ t) < sphericalKarcherObj 1 q w x := by
      rw [hsplit (γ t), hsplit x]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hsum1 (by norm_num))
        (by simpa [g₂, γ] using ht_lt)
    exact hobj_lt.not_ge ((isSphericalKarcherMean_iff 1 q w x).1 hx (γ t))

/-! #### Gnomonic Chart and Pulled-Back Smooth Objective -/

private noncomputable def gnomonicScale (h : sphere (0 : E) 1) (y : (ℝ ∙ (h : E))ᗮ) : ℝ :=
  (√(1 + ‖y‖ ^ 2))⁻¹

private noncomputable def gnomonicChart (h : sphere (0 : E) 1) (y : (ℝ ∙ (h : E))ᗮ) : E :=
  gnomonicScale h y • ((h : E) + (y : E))

private lemma gnomonicScale_pos (h : sphere (0 : E) 1) (y : (ℝ ∙ (h : E))ᗮ) :
    0 < gnomonicScale h y := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

private lemma norm_gnomonicChart (h : sphere (0 : E) 1) (y : (ℝ ∙ (h : E))ᗮ) :
    ‖gnomonicChart h y‖ = 1 := by
  have hyh : ⟪(h : E), (y : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  have hsq : ‖(h : E) + (y : E)‖ ^ 2 = 1 + ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere h, hyh]; simp [Submodule.norm_coe]
  rw [gnomonicChart, norm_smul, Real.norm_of_nonneg (gnomonicScale_pos h y).le, gnomonicScale,
    ← Real.sqrt_sq (norm_nonneg ((h : E) + (y : E))), hsq,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne']

private noncomputable def gnomonicChartSphere (h : sphere (0 : E) 1) (y : (ℝ ∙ (h : E))ᗮ) :
    sphere (0 : E) 1 := ⟨gnomonicChart h y, mem_sphere_zero_iff_norm.2 (norm_gnomonicChart h y)⟩

private lemma inner_gnomonicChart_pole (h : sphere (0 : E) 1) (y : (ℝ ∙ (h : E))ᗮ) :
    ⟪gnomonicChart h y, (h : E)⟫ = gnomonicScale h y := by
  have hyh : ⟪(y : E), (h : E)⟫ = 0 := by
    rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  rw [gnomonicChart, real_inner_smul_left, inner_add_left, hyh, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere h, one_pow, add_zero, mul_one]

private lemma gnomonicChartSphere_mem_openHemisphere (h : sphere (0 : E) 1)
    (y : (ℝ ∙ (h : E))ᗮ) : gnomonicChartSphere h y ∈ openHemisphere (h : E) := by
  rw [mem_openHemisphere]; change 0 < ⟪gnomonicChart h y, (h : E)⟫
  rw [inner_gnomonicChart_pole]; exact gnomonicScale_pos h y

private noncomputable def gnomonicInvVec (h : sphere (0 : E) 1) (x : E) : E :=
  ⟪x, (h : E)⟫⁻¹ • x - (h : E)

private lemma gnomonicChart_gnomonicInv (h : sphere (0 : E) 1) {x : sphere (0 : E) 1}
    (hx : x ∈ openHemisphere (h : E)) :
    ∃ y : (ℝ ∙ (h : E))ᗮ, (y : E) = gnomonicInvVec h (x : E) ∧ gnomonicChartSphere h y = x := by
  have hxh : 0 < ⟪(x : E), (h : E)⟫ := mem_openHemisphere.1 hx
  have hy_mem : gnomonicInvVec h (x : E) ∈ (ℝ ∙ (h : E))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 <| by
      rw [real_inner_comm, gnomonicInvVec, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere h, one_pow,
        inv_mul_cancel₀ hxh.ne', sub_self]
  let y : (ℝ ∙ (h : E))ᗮ := ⟨gnomonicInvVec h (x : E), hy_mem⟩
  refine ⟨y, rfl, Subtype.ext ?_⟩
  change gnomonicChart h y = (x : E)
  have hsum : (h : E) + (y : E) = ⟪(x : E), (h : E)⟫⁻¹ • (x : E) := by
    change (h : E) + (⟪(x : E), (h : E)⟫⁻¹ • (x : E) - (h : E)) = _; abel
  have hyh : ⟪(h : E), (y : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  have hnorm_sq : 1 + ‖y‖ ^ 2 = (⟪(x : E), (h : E)⟫)⁻¹ ^ 2 := by
    have hsq := norm_add_sq_real (h : E) (y : E)
    rw [hsum, norm_smul, Real.norm_of_nonneg (inv_pos.2 hxh).le, norm_eq_of_mem_sphere x, mul_one,
      norm_eq_of_mem_sphere h, one_pow, hyh, Submodule.norm_coe] at hsq
    linarith
  rw [gnomonicChart, gnomonicScale, hnorm_sq, Real.sqrt_sq (inv_pos.2 hxh).le, inv_inv, hsum,
    smul_smul, mul_inv_cancel₀ hxh.ne', one_smul]

private lemma contDiff_gnomonicChart (h : sphere (0 : E) 1) : ContDiff ℝ ∞ (gnomonicChart h) :=
  (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ ↦ by positivity).inv
    fun _ ↦ (Real.sqrt_pos.2 (by positivity)).ne').smul
    (contDiff_const.add (ℝ ∙ (h : E))ᗮ.subtypeL.contDiff)

private noncomputable def dGnomonic (h : sphere (0 : E) 1) (y : (ℝ ∙ (h : E))ᗮ) :
    (ℝ ∙ (h : E))ᗮ →L[ℝ] E :=
  gnomonicScale h y • (ℝ ∙ (h : E))ᗮ.subtypeL -
    (gnomonicScale h y ^ 2 • innerSL ℝ y).smulRight (gnomonicChart h y)

private lemma hasFDerivAt_gnomonicChart (h : sphere (0 : E) 1) (y : (ℝ ∙ (h : E))ᗮ) :
    HasFDerivAt (gnomonicChart h) (dGnomonic h y) y := by
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + ‖y‖ ^ 2) := Real.sqrt_pos.2 hpos
  have hsqrt : HasFDerivAt (fun z : (ℝ ∙ (h : E))ᗮ ↦ √(1 + ‖z‖ ^ 2))
      ((1 / (2 * √(1 + ‖y‖ ^ 2))) • (2 • (innerSL ℝ y).comp (ContinuousLinearMap.id ℝ _))) y :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt y
      ((hasFDerivAt_id y).norm_sq.const_add (1 : ℝ))).congr_fderiv (by simp [one_div])
  have hscale : HasFDerivAt (gnomonicScale h) (-(gnomonicScale h y ^ 3) • innerSL ℝ y) y := by
    refine ((hasDerivAt_inv hsqrt_pos.ne').comp_hasFDerivAt y hsqrt).congr_fderiv ?_
    ext v; have hsq : √(1 + ‖y‖ ^ 2) ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt hpos.le
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, gnomonicScale]
    field_simp [hsqrt_pos.ne']
  have hvec : HasFDerivAt (fun z : (ℝ ∙ (h : E))ᗮ ↦ (h : E) + (z : E))
      (ℝ ∙ (h : E))ᗮ.subtypeL y := (ℝ ∙ (h : E))ᗮ.subtypeL.hasFDerivAt.const_add (h : E)
  refine (hscale.smul hvec).congr_fderiv ?_
  ext v
  simp only [dGnomonic, gnomonicChart, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, innerSL_apply_apply, smul_eq_mul, neg_smul,
    smul_smul]
  rw [show gnomonicScale h y ^ 2 * ⟪y, v⟫ * gnomonicScale h y =
    gnomonicScale h y ^ 3 * ⟪y, v⟫ by ring]; abel

private lemma inner_dGnomonic_self (h : sphere (0 : E) 1) (y v : (ℝ ∙ (h : E))ᗮ) :
    ⟪dGnomonic h y v, gnomonicChart h y⟫ = 0 := by
  have hvh : ⟪(v : E), (h : E)⟫ = 0 := by
    rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2
  have hvy : ⟪(v : E), gnomonicChart h y⟫ = gnomonicScale h y * ⟪y, v⟫ := by
    rw [gnomonicChart, real_inner_smul_right, inner_add_right, hvh, zero_add]
    exact congrArg (gnomonicScale h y * ·) (real_inner_comm (y : E) (v : E))
  simp only [dGnomonic, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, smul_eq_mul, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_gnomonicChart h y, one_pow, mul_one, hvy]
  ring

private lemma dGnomonic_ne_zero (h : sphere (0 : E) 1) (y : (ℝ ∙ (h : E))ᗮ) {v : (ℝ ∙ (h : E))ᗮ}
    (hv : v ≠ 0) : dGnomonic h y v ≠ 0 := by
  intro heq; have hs0 : gnomonicScale h y ≠ 0 := (gnomonicScale_pos h y).ne'
  have h1 : gnomonicScale h y • (v : E) = (gnomonicScale h y ^ 2 * ⟪y, v⟫) • gnomonicChart h y := by
    simpa [dGnomonic, sub_eq_zero] using heq
  have h2 := congrArg (fun z : E ↦ ⟪z, (h : E)⟫) h1
  have hvh : ⟪(v : E), (h : E)⟫ = 0 := by
    rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2
  rw [real_inner_smul_left, hvh, mul_zero, real_inner_smul_left, inner_gnomonicChart_pole] at h2
  have hy0 : ⟪y, v⟫ = 0 := by
    rcases mul_eq_zero.1 h2.symm with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd (sq_eq_zero_iff.1 h'') hs0
      · exact h''
    · exact absurd h' hs0
  rw [hy0, mul_zero, zero_smul] at h1
  exact hv (Subtype.ext ((smul_eq_zero_iff_right hs0).1 h1))

private noncomputable def karcherPullback {ι : Type*} [Fintype ι] (h : sphere (0 : E) 1)
    (q : ι → sphere (0 : E) 1) (w : ι → ℝ) (y : (ℝ ∙ (h : E))ᗮ) : ℝ :=
  ∑ i, w i * sphericalHalfDistSqSmooth ⟪gnomonicChart h y, (q i : E)⟫

private lemma karcherPullback_eq_obj {ι : Type*} [Fintype ι] (h : sphere (0 : E) 1)
    (q : ι → sphere (0 : E) 1) (w : ι → ℝ) (hq : ∀ i, q i ∈ closedHemisphere (h : E))
    (y : (ℝ ∙ (h : E))ᗮ) :
    karcherPullback h q w y = sphericalKarcherObj 1 q w (gnomonicChartSphere h y) := by
  rw [karcherPullback, sphericalKarcherObj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hqnx : (q i : E) ≠ -(gnomonicChart h y) := ne_neg_of_inner_pos_of_inner_nonneg
    (mem_openHemisphere.1 (gnomonicChartSphere_mem_openHemisphere h y))
    (mem_closedHemisphere.1 (hq i))
  have hmem := inner_sphere_mem_Ioc_of_ne_neg (norm_gnomonicChart h y)
    (norm_eq_of_mem_sphere (q i)) hqnx
  rw [sphericalDist_one]
  change w i * sphericalHalfDistSqSmooth ⟪gnomonicChart h y, (q i : E)⟫ =
    (1 / 2 : ℝ) * (w i * InnerProductGeometry.angle (gnomonicChart h y) (q i : E) ^ 2)
  rw [InnerProductGeometry.angle, norm_gnomonicChart h y, norm_eq_of_mem_sphere (q i),
    mul_one, div_one, sphericalHalfDistSqSmooth_eq_half_arccos_sq hmem]; ring

private lemma contDiff_karcherPullback {ι : Type*} [Fintype ι] (h : sphere (0 : E) 1)
    (q : ι → sphere (0 : E) 1) (w : ι → ℝ) (hq : ∀ i, q i ∈ closedHemisphere (h : E)) :
    ContDiff ℝ 2 (karcherPullback h q w) := by
  refine ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_iff_contDiffAt.2 fun y ↦ ?_)
  have hqnx : (q i : E) ≠ -(gnomonicChart h y) := ne_neg_of_inner_pos_of_inner_nonneg
    (mem_openHemisphere.1 (gnomonicChartSphere_mem_openHemisphere h y))
    (mem_closedHemisphere.1 (hq i))
  exact (contDiffAt_sphericalHalfDistSqSmooth_inner (norm_gnomonicChart h y)
    (norm_eq_of_mem_sphere (q i)) hqnx).comp y
    (((contDiff_gnomonicChart h).of_le (by simp)).contDiffAt.inner ℝ
      (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : (ℝ ∙ (h : E))ᗮ ↦ (q i : E)) y))

private lemma fderiv_karcherPullback {ι : Type*} [Fintype ι] (h : sphere (0 : E) 1)
    (q : ι → sphere (0 : E) 1) (w : ι → ℝ) (hq : ∀ i, q i ∈ closedHemisphere (h : E))
    (y v : (ℝ ∙ (h : E))ᗮ) :
    fderiv ℝ (karcherPullback h q w) y v =
      -gnomonicScale h y * ⟪∑ i, w i • sphericalLogVec (gnomonicChart h y) (q i : E), (v : E)⟫ := by
  have hterm : ∀ i, HasFDerivAt
      (fun z : (ℝ ∙ (h : E))ᗮ ↦ w i * sphericalHalfDistSqSmooth ⟪gnomonicChart h z, (q i : E)⟫)
      (w i • (deriv sphericalHalfDistSqSmooth ⟪gnomonicChart h y, (q i : E)⟫ •
        ((innerSL ℝ (q i : E)).comp (dGnomonic h y)))) y := fun i ↦ by
    have hqnx : (q i : E) ≠ -(gnomonicChart h y) := ne_neg_of_inner_pos_of_inner_nonneg
      (mem_openHemisphere.1 (gnomonicChartSphere_mem_openHemisphere h y))
      (mem_closedHemisphere.1 (hq i))
    have hψd := (contDiffAt_sphericalHalfDistSqSmooth_inner (norm_gnomonicChart h y)
      (norm_eq_of_mem_sphere (q i)) hqnx).differentiableAt two_ne_zero
    have hc : HasFDerivAt (fun z : (ℝ ∙ (h : E))ᗮ ↦ ⟪gnomonicChart h z, (q i : E)⟫)
        ((innerSL ℝ (q i : E)).comp (dGnomonic h y)) y := by
      have h' := (hasFDerivAt_gnomonicChart h y).inner ℝ (hasFDerivAt_const (q i : E) y)
      refine h'.congr_fderiv ?_; ext z; simp [real_inner_comm]
    exact (hψd.hasDerivAt.comp_hasFDerivAt y hc).const_mul (w i)
  have hf : fderiv ℝ (karcherPullback h q w) y = _ :=
    (HasFDerivAt.fun_sum fun i _ ↦ hterm i).fderiv
  rw [hf]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, sum_inner, real_inner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hqnx : (q i : E) ≠ -(gnomonicChart h y) := ne_neg_of_inner_pos_of_inner_nonneg
    (mem_openHemisphere.1 (gnomonicChartSphere_mem_openHemisphere h y))
    (mem_closedHemisphere.1 (hq i))
  have horth_g : ⟪gnomonicChart h y, dGnomonic h y v⟫ = 0 := by
    rw [real_inner_comm]; exact inner_dGnomonic_self h y v
  rw [real_inner_comm (dGnomonic h y v) (q i : E),
    deriv_sphericalHalfDistSqSmooth_inner_unit (norm_gnomonicChart h y)
      (norm_eq_of_mem_sphere (q i)) hqnx horth_g]
  have horth := inner_sphericalLogVec_right (norm_gnomonicChart h y) (q i : E)
  have hd_inner : ⟪sphericalLogVec (gnomonicChart h y) (q i : E), dGnomonic h y v⟫ =
      gnomonicScale h y * ⟪sphericalLogVec (gnomonicChart h y) (q i : E), (v : E)⟫ := by
    simp [dGnomonic, inner_sub_right, real_inner_smul_right, horth]
  rw [hd_inner]; ring

private lemma iteratedDeriv_two_sum_half_dist_sq {ι : Type*} [Fintype ι]
    {σ : ℝ → sphere (0 : E) 1} (hσ : ContDiffAt ℝ 2 (fun t ↦ (σ t : E)) 0)
    (q : ι → sphere (0 : E) 1) (w : ι → ℝ) (hqnx : ∀ i, (q i : E) ≠ -(σ 0 : E)) :
    iteratedDeriv 2 (fun t ↦ ∑ i, w i * ((1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2)) 0 =
      ∑ i, w i * iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2) 0 := by
  have hc2 : ∀ i, ContDiffAt ℝ 2
      (fun t ↦ w i * ((1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2)) 0 := fun i ↦
    contDiffAt_const.mul (contDiffAt_half_sphericalDist_sq_comp hσ (hqnx i))
  have hd1 : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ
      (fun s ↦ w i * ((1 / 2 : ℝ) * sphericalDist 1 (σ s) (q i) ^ 2)) t := fun i ↦
    ((hc2 i).of_le one_le_two).eventually (by simp) |>.mono fun _ ht ↦
      ht.differentiableAt one_ne_zero
  have hd2 : ∀ i, DifferentiableAt ℝ
      (deriv fun t ↦ w i * ((1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2)) 0 := fun i ↦
    ((hc2 i).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsum_d1 : deriv (fun t ↦ ∑ i, w i * ((1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2)) =ᶠ[𝓝 0]
      fun t ↦ ∑ i, deriv (fun s ↦ w i * ((1 / 2 : ℝ) * sphericalDist 1 (σ s) (q i) ^ 2)) t :=
    (eventually_all.2 hd1).mono fun t ht ↦ (HasDerivAt.fun_sum fun i _ ↦ (ht i).hasDerivAt).deriv
  have hd2_sum : deriv (fun t ↦
      ∑ i, deriv (fun s ↦ w i * ((1 / 2 : ℝ) * sphericalDist 1 (σ s) (q i) ^ 2)) t) 0 =
      ∑ i, deriv (deriv fun t ↦ w i * ((1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2)) 0 :=
    (HasDerivAt.fun_sum fun i _ ↦ (hd2 i).hasDerivAt).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hsum_d1.deriv_eq, hd2_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_succ, iteratedDeriv_one]; simp_rw [deriv_const_mul_field']

section FiniteDim

variable [FiniteDimensional ℝ E]

private lemma inner_gradient_karcherPullback_eq {ι : Type*} [Fintype ι] (h : sphere (0 : E) 1)
    (q : ι → sphere (0 : E) 1) (w : ι → ℝ) (hq : ∀ i, q i ∈ closedHemisphere (h : E))
    (y v : (ℝ ∙ (h : E))ᗮ) :
    ⟪∇ (karcherPullback h q w) y, v⟫ =
      -gnomonicScale h y * ⟪∑ i, w i • sphericalLogVec (gnomonicChart h y) (q i : E), (v : E)⟫ := by
  rw [inner_gradient_left, fderiv_karcherPullback h q w hq]

private lemma gradient_karcherPullback_eq_zero_iff {ι : Type*} [Fintype ι]
    (h : sphere (0 : E) 1) (q : ι → sphere (0 : E) 1) (w : ι → ℝ)
    (hq : ∀ i, q i ∈ closedHemisphere (h : E)) (y : (ℝ ∙ (h : E))ᗮ) :
    ∇ (karcherPullback h q w) y = 0 ↔
      IsSphericalKarcherCritical 1 q w (gnomonicChartSphere h y) := by
  rw [isSphericalKarcherCritical_one_iff]
  change ∇ (karcherPullback h q w) y = 0 ↔
    ∑ i, w i • sphericalLogVec (gnomonicChart h y) (q i : E) = 0
  set gvec : E := ∑ i, w i • sphericalLogVec (gnomonicChart h y) (q i : E)
  have hs_ne : gnomonicScale h y ≠ 0 := (gnomonicScale_pos h y).ne'
  refine ⟨fun hgrad ↦ ?_, fun hg0 ↦ ext_inner_right ℝ fun v ↦ by
    rw [inner_gradient_karcherPullback_eq h q w hq y v,
      show (∑ i, w i • sphericalLogVec (gnomonicChart h y) (q i : E)) = gvec from rfl, hg0,
      inner_zero_left, mul_zero, inner_zero_left]⟩
  have hW : ∀ v : (ℝ ∙ (h : E))ᗮ, ⟪gvec, (v : E)⟫ = 0 := fun v ↦ by
    have h0 := inner_gradient_karcherPullback_eq h q w hq y v
    rw [hgrad, inner_zero_left] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (neg_ne_zero.2 hs_ne)
  let p : E := gvec - ⟪gvec, (h : E)⟫ • (h : E)
  have hpW : p ∈ (ℝ ∙ (h : E))ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 <| by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere h, one_pow, mul_one, real_inner_comm, sub_self]
  have hp0 : ‖p‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, real_inner_smul_right,
      show ⟪p, (h : E)⟫ = 0 by
        rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hpW,
      mul_zero, sub_zero, real_inner_comm, hW ⟨p, hpW⟩]
  have hg_eq : gvec = ⟪gvec, (h : E)⟫ • (h : E) :=
    sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hp0))
  have hgx : ⟪gvec, gnomonicChart h y⟫ = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [real_inner_smul_left, inner_sphericalLogVec_right (norm_gnomonicChart h y), mul_zero]
  rw [hg_eq, real_inner_smul_left, real_inner_comm (gnomonicChart h y) (h : E),
    inner_gnomonicChart_pole] at hgx
  rw [hg_eq, (mul_eq_zero.1 hgx).resolve_right hs_ne, zero_smul]

private lemma inner_gradient_karcherPullback_self_ge {ι : Type*} [Fintype ι]
    (h : sphere (0 : E) 1) (q : ι → sphere (0 : E) 1) (w : ι → ℝ)
    (hq : ∀ i, q i ∈ closedHemisphere (h : E)) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (y : (ℝ ∙ (h : E))ᗮ) :
    let s := gnomonicScale h y; let δ := ∑ i, w i * ⟪(q i : E), (h : E)⟫
    s * (δ - s) ≤ ⟪∇ (karcherPullback h q w) y, y⟫ := by
  intro s δ
  have hgx : ⟪∑ i, w i • sphericalLogVec (gnomonicChart h y) (q i : E), gnomonicChart h y⟫ = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [real_inner_smul_left, inner_sphericalLogVec_right (norm_gnomonicChart h y), mul_zero]
  have hy_eq : (y : E) = s⁻¹ • gnomonicChart h y - (h : E) := by
    change (y : E) = (gnomonicScale h y)⁻¹ • (gnomonicScale h y • ((h : E) + (y : E))) - (h : E)
    rw [smul_smul, inv_mul_cancel₀ (gnomonicScale_pos h y).ne', one_smul, add_sub_cancel_left]
  rw [inner_gradient_karcherPullback_eq h q w hq y y, hy_eq, inner_sub_right,
    real_inner_smul_right, hgx, mul_zero, zero_sub, mul_neg, neg_mul, neg_neg, sum_inner]
  refine mul_le_mul_of_nonneg_left ?_ (gnomonicScale_pos h y).le
  simp only [real_inner_smul_left]
  calc δ - s = ∑ i, w i * (⟪(q i : E), (h : E)⟫ - s) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, δ]
    _ ≤ ∑ i, w i * ⟪sphericalLogVec (gnomonicChart h y) (q i : E), (h : E)⟫ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
        change ⟪(q i : E), (h : E)⟫ - gnomonicScale h y ≤ _; rw [← inner_gnomonicChart_pole h y]
        exact inner_sphericalLogVec_ge_sub (norm_gnomonicChart h y) (norm_eq_of_mem_sphere (q i))
          (mem_openHemisphere.1 (gnomonicChartSphere_mem_openHemisphere h y))
          (mem_closedHemisphere.1 (hq i))

private lemma hessian_karcherPullback_pos {ι : Type*} [Fintype ι] (h : sphere (0 : E) 1)
    (q : ι → sphere (0 : E) 1) (w : ι → ℝ) (hq : ∀ i, q i ∈ closedHemisphere (h : E))
    (hw : ∀ i, 0 ≤ w i) (hq₀ : ∃ i₀, q i₀ ∈ openHemisphere (h : E) ∧ 0 < w i₀)
    {y₀ : (ℝ ∙ (h : E))ᗮ} (hy₀ : ∇ (karcherPullback h q w) y₀ = 0)
    {u : (ℝ ∙ (h : E))ᗮ} (hu : u ≠ 0) :
    0 < ⟪fderiv ℝ (∇ (karcherPullback h q w)) y₀ u, u⟫ := by
  classical
  have hF_c2 : ContDiff ℝ 2 (karcherPullback h q w) := contDiff_karcherPullback h q w hq
  have hgrad_c1 : ContDiff ℝ 1 (∇ (karcherPullback h q w)) := hF_c2.gradient_right (by norm_num)
  have hderiv1 : ∀ t : ℝ, HasDerivAt (fun s ↦ karcherPullback h q w (y₀ + s • u))
      ⟪∇ (karcherPullback h q w) (y₀ + t • u), u⟫ t := fun t ↦ by
    have hdiff := (hF_c2.differentiable (by norm_num)) (y₀ + t • u)
    have hc := hdiff.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const u).const_add y₀)
    simpa [Function.comp_def, ← inner_gradient_left] using hc
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ ⟪∇ (karcherPullback h q w) (y₀ + t • u), u⟫)
      ⟪fderiv ℝ (∇ (karcherPullback h q w)) y₀ u, u⟫ 0 := by
    have hg_diff := (hgrad_c1.differentiable one_ne_zero) y₀
    have hfd : HasFDerivAt (∇ (karcherPullback h q w))
        (fderiv ℝ (∇ (karcherPullback h q w)) y₀) (y₀ + (0 : ℝ) • u) := by
      simpa using hg_diff.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ y₀ + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀
    have hcurve : HasDerivAt (fun t : ℝ ↦ ∇ (karcherPullback h q w) (y₀ + t • u))
        (fderiv ℝ (∇ (karcherPullback h q w)) y₀ u) 0 := by
      simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hline
    simpa using hcurve.inner ℝ (hasDerivAt_const (0 : ℝ) u)
  have hline_2 : iteratedDeriv 2 (fun t : ℝ ↦ karcherPullback h q w (y₀ + t • u)) 0 =
      ⟪fderiv ℝ (∇ (karcherPullback h q w)) y₀ u, u⟫ := by
    have hdf : deriv (fun t : ℝ ↦ karcherPullback h q w (y₀ + t • u)) =
        fun t : ℝ ↦ ⟪∇ (karcherPullback h q w) (y₀ + t • u), u⟫ :=
      funext fun t ↦ (hderiv1 t).deriv
    have h2 : deriv (deriv (fun t : ℝ ↦ karcherPullback h q w (y₀ + t • u))) 0 =
        deriv (fun t : ℝ ↦ ⟪∇ (karcherPullback h q w) (y₀ + t • u), u⟫) 0 :=
      congrArg (fun f : ℝ → ℝ ↦ deriv f (0 : ℝ)) hdf
    rw [iteratedDeriv_succ, iteratedDeriv_one, h2]; exact hderiv2.deriv
  let σ : ℝ → sphere (0 : E) 1 := fun t ↦ gnomonicChartSphere h (y₀ + t • u)
  have hσ_c2 : ContDiffAt ℝ 2 (fun t ↦ (σ t : E)) 0 :=
    (((contDiff_gnomonicChart h).of_le (by simp)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
  have hσ_deriv0 : deriv (fun t ↦ (σ t : E)) 0 = dGnomonic h y₀ u := by
    have hfd : HasFDerivAt (gnomonicChart h) (dGnomonic h y₀) (y₀ + (0 : ℝ) • u) := by
      simpa using hasFDerivAt_gnomonicChart h y₀
    have hline : HasDerivAt (fun t : ℝ ↦ y₀ + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀
    simpa [σ, gnomonicChartSphere, Function.comp_def] using (hfd.comp_hasDerivAt 0 hline).deriv
  have hvel_ne : deriv (fun t ↦ (σ t : E)) 0 ≠ 0 := hσ_deriv0 ▸ dGnomonic_ne_zero h y₀ hu
  have hσ0 : σ 0 = gnomonicChartSphere h y₀ := by simp [σ]
  have hxh : 0 < ⟪(σ 0 : E), (h : E)⟫ :=
    mem_openHemisphere.1 (hσ0 ▸ gnomonicChartSphere_mem_openHemisphere h y₀)
  have hqnx : ∀ i, (q i : E) ≠ -(σ 0 : E) := fun i ↦
    ne_neg_of_inner_pos_of_inner_nonneg hxh (mem_closedHemisphere.1 (hq i))
  have hline_sum : (fun t ↦ karcherPullback h q w (y₀ + t • u)) =
      fun t ↦ ∑ i, w i * ((1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2) := funext fun t ↦ by
    rw [karcherPullback_eq_obj h q w hq, sphericalKarcherObj_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let a : ℝ := ‖deriv (fun t ↦ (σ t : E)) 0‖
  have ha_pos : 0 < a := norm_pos_iff.2 hvel_ne
  let v : sphere (0 : E) 1 := ⟨a⁻¹ • deriv (fun t ↦ (σ t : E)) 0, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ ha_pos.ne']⟩
  have hxv : ⟪(σ 0 : E), (v : E)⟫ = 0 := by
    simp only [v, hσ0, hσ_deriv0, real_inner_smul_right, gnomonicChartSphere]
    rw [real_inner_comm, inner_dGnomonic_self, mul_zero]
  let τ : E := iteratedDeriv 2 (fun t ↦ (σ t : E)) 0 + a ^ 2 • (σ 0 : E)
  have hcrit : ∑ i, w i • sphericalLogVec (σ 0 : E) (q i : E) = 0 := by
    rw [hσ0]
    exact (isSphericalKarcherCritical_one_iff (q := q) (w := w)
      (x := gnomonicChartSphere h y₀)).1 ((gradient_karcherPullback_eq_zero_iff h q w hq y₀).1 hy₀)
  have hτ_zero : ∑ i, w i * ⟪sphericalLogVec (σ 0 : E) (q i : E), τ⟫ = 0 := by
    have h0 := congrArg (fun z : E ↦ ⟪z, τ⟫) hcrit
    simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using h0
  have hh_zero : ∑ i, w i *
      (⟪sphericalLogVec (σ 0 : E) (q i : E), (h : E)⟫ / ⟪(σ 0 : E), (h : E)⟫) = 0 := by
    have h0 := congrArg (fun z : E ↦ ⟪z, (h : E)⟫ / ⟪(σ 0 : E), (h : E)⟫) hcrit
    simpa only [sum_inner, real_inner_smul_left, Finset.sum_div, mul_div_assoc, inner_zero_left,
      zero_div] using h0
  have hσ_gc : ∀ i, iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2) 0 =
      a ^ 2 * iteratedDeriv 2
        (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle (σ 0) v hxv t) (q i) ^ 2) 0 -
        ⟪sphericalLogVec (σ 0 : E) (q i : E), τ⟫ := fun i ↦ by
    rw [iteratedDeriv_two_half_sphericalDist_sq_comp_zero hσ_c2 (hqnx i) hvel_ne]
    by_cases hqi : q i = σ 0
    · simp only [hqi, ite_true, sphericalLogVec_self, inner_zero_left, sub_zero]
      rw [iteratedDeriv_two_half_sphericalDist_sq_greatCircle_self, mul_one]
    · simp only [ite_eq_right_iff.2 fun h' ↦ absurd h' hqi]
      rw [iteratedDeriv_two_half_sphericalDist_sq_greatCircle_of_ne (σ 0) v (q i) hxv hqi (hqnx i)]
  have hrewrite :
      ∑ i, w i * iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2) 0 =
      a ^ 2 * ∑ i, w i * (iteratedDeriv 2
        (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle (σ 0) v hxv t) (q i) ^ 2) 0 +
          ⟪sphericalLogVec (σ 0 : E) (q i : E), (h : E)⟫ / ⟪(σ 0 : E), (h : E)⟫) := by
    calc ∑ i, w i * iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2) 0
        = ∑ i, (w i * (a ^ 2 * iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1
            (TauCeti.greatCircle (σ 0) v hxv t) (q i) ^ 2) 0) -
              w i * ⟪sphericalLogVec (σ 0 : E) (q i : E), τ⟫) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hσ_gc i, mul_sub]
      _ = a ^ 2 * ∑ i, w i * iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1
            (TauCeti.greatCircle (σ 0) v hxv t) (q i) ^ 2) 0 := by
          rw [Finset.sum_sub_distrib, hτ_zero, sub_zero, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = a ^ 2 * (∑ i, w i * iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1
            (TauCeti.greatCircle (σ 0) v hxv t) (q i) ^ 2) 0 +
            ∑ i, w i *
              (⟪sphericalLogVec (σ 0 : E) (q i : E), (h : E)⟫ / ⟪(σ 0 : E), (h : E)⟫)) := by
          rw [hh_zero, add_zero]
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨i₀, hi₀_mem, hi₀_w⟩ := hq₀
  have hpos_val : 0 < iteratedDeriv 2
      (fun t ↦ ∑ i, w i * ((1 / 2 : ℝ) * sphericalDist 1 (σ t) (q i) ^ 2)) 0 := by
    rw [iteratedDeriv_two_sum_half_dist_sq hσ_c2 q w hqnx, hrewrite]
    exact mul_pos (pow_pos ha_pos 2) (Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i)
      (hemisphere_cancellation_nonneg (σ 0) v (q i) hxv hxh (mem_closedHemisphere.1 (hq i))))
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀_w (hemisphere_cancellation_pos (σ 0) v (q i₀) hxv hxh
        (mem_openHemisphere.1 hi₀_mem))⟩)
  rw [← hline_2]
  exact congrArg (fun f ↦ iteratedDeriv 2 f 0) hline_sum ▸ hpos_val

private lemma exists_pos_inner_gradient_of_hessian_pos {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {G : W → ℝ} (hG : ContDiff ℝ 2 G)
    {y₀ : W} (h0 : ∇ G y₀ = 0) (hpos : ∀ u : W, u ≠ 0 → 0 < ⟪fderiv ℝ (∇ G) y₀ u, u⟫) :
    ∃ ρ > 0, (∀ y ∈ closedBall y₀ ρ, y ≠ y₀ → ∇ G y ≠ 0 ∧ G y₀ < G y) := by
  by_cases hsub : Subsingleton W
  · exact ⟨1, zero_lt_one, fun y _ hne ↦ absurd (Subsingleton.elim y y₀) hne⟩
  rw [not_subsingleton_iff_nontrivial] at hsub
  obtain ⟨w₀, w₁, hne⟩ := Nontrivial.exists_pair_ne (α := W)
  have hsphere_ne : (sphere (0 : W) 1).Nonempty :=
    ⟨‖w₀ - w₁‖⁻¹ • (w₀ - w₁), mem_sphere_zero_iff_norm.2 <| by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))]⟩
  let L : W →L[ℝ] W := fderiv ℝ (∇ G) y₀
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn hsphere_ne
    (continuous_inner (𝕜 := ℝ).comp (L.continuous.prodMk continuous_id)).continuousOn
  set m : ℝ := ⟪L u₀, u₀⟫
  have hm_pos : 0 < m := hpos u₀ (ne_zero_of_mem_unit_sphere ⟨u₀, hu₀_mem⟩)
  have hm_le : ∀ u : W, m * ‖u‖ ^ 2 ≤ ⟪L u, u⟫ := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have hmin : m ≤ ⟪L (‖u‖⁻¹ • u), ‖u‖⁻¹ • u⟫ := hu₀_min (mem_sphere_zero_iff_norm.2 <| by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)])
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hmin
      have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu)
      calc m * ‖u‖ ^ 2 ≤ (‖u‖⁻¹ * (‖u‖⁻¹ * ⟪L u, u⟫)) * ‖u‖ ^ 2 := by gcongr
        _ = ⟪L u, u⟫ := by field_simp [(norm_pos_iff.2 hu).ne']
  have hGrad : HasFDerivAt (∇ G) L y₀ :=
    ((hG.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero y₀).hasFDerivAt
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff_ball.1
    (Asymptotics.isLittleO_iff.1 hGrad.isLittleO (half_pos hm_pos))
  refine ⟨r₀ / 2, half_pos hr₀_pos, fun y hy hy_ne ↦ ?_⟩
  have hcoerc : ∀ z ∈ closedBall y₀ (r₀ / 2), (m / 2) * ‖z - y₀‖ ^ 2 ≤ ⟪∇ G z, z - y₀⟫ :=
    fun z hz ↦ by
    have hrem := hr₀ z (closedBall_subset_ball (half_lt_self hr₀_pos) hz)
    rw [h0, sub_zero] at hrem
    have hcs : ‖∇ G z - L (z - y₀)‖ * ‖z - y₀‖ ≤ (m / 2) * ‖z - y₀‖ ^ 2 := by
      calc ‖∇ G z - L (z - y₀)‖ * ‖z - y₀‖ ≤ (m / 2 * ‖z - y₀‖) * ‖z - y₀‖ :=
            mul_le_mul_of_nonneg_right hrem (norm_nonneg _)
        _ = (m / 2) * ‖z - y₀‖ ^ 2 := by ring
    have habs : |⟪∇ G z - L (z - y₀), z - y₀⟫| ≤ (m / 2) * ‖z - y₀‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans hcs
    have hdiff : ⟪L (z - y₀), z - y₀⟫ - ⟪∇ G z, z - y₀⟫ = -⟪∇ G z - L (z - y₀), z - y₀⟫ := by
      rw [inner_sub_left]; ring
    linarith [hm_le (z - y₀), (abs_le.1 habs).1]
  refine ⟨fun hg0 ↦ by
    have h1 := hcoerc y hy; rw [hg0, inner_zero_left] at h1
    linarith [mul_pos (half_pos hm_pos) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hy_ne)))], ?_⟩
  let γ : ℝ → ℝ := fun t ↦ G (y₀ + t • (y - y₀))
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ ⟪∇ G (y₀ + t • (y - y₀)), y - y₀⟫ t := fun t ↦ by
    have hd := (hG.differentiable (by norm_num)) (y₀ + t • (y - y₀))
    have hline : HasDerivAt (fun s : ℝ ↦ y₀ + s • (y - y₀)) (y - y₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - y₀)).const_add y₀
    simpa [γ, Function.comp_def, ← inner_gradient_left] using hd.hasFDerivAt.comp_hasDerivAt t hline
  have hmono : StrictMonoOn γ (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun t _ ↦ (hγ_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hγ_deriv t).deriv]
      have hz_mem : y₀ + t • (y - y₀) ∈ closedBall y₀ (r₀ / 2) := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
        calc t * ‖y - y₀‖ ≤ 1 * (r₀ / 2) :=
              mul_le_mul ht.2.le (mem_closedBall_iff_norm.1 hy) (norm_nonneg _) zero_le_one
          _ = r₀ / 2 := one_mul _
      have h1 := hcoerc _ hz_mem
      have h2 : t * ⟪∇ G (y₀ + t • (y - y₀)), y - y₀⟫ =
          ⟪∇ G (y₀ + t • (y - y₀)), (y₀ + t • (y - y₀)) - y₀⟫ := by
        rw [add_sub_cancel_left, real_inner_smul_right]
      have h3 : 0 < t * ⟪∇ G (y₀ + t • (y - y₀)), y - y₀⟫ := by
        rw [h2]; refine lt_of_lt_of_le ?_ h1
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
        exact mul_pos (half_pos hm_pos)
          (sq_pos_of_pos (mul_pos ht.1 (norm_pos_iff.2 (sub_ne_zero.2 hy_ne))))
      exact pos_of_mul_pos_right h3 ht.1.le
  simpa [γ] using hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

private lemma isSphericalKarcherCritical_of_isSphericalKarcherMean_one {ι : Type*} [Fintype ι]
    (h : sphere (0 : E) 1) {q : ι → sphere (0 : E) 1} {w : ι → ℝ}
    (hq : ∀ i, q i ∈ closedHemisphere (h : E)) {x : sphere (0 : E) 1}
    (hx_open : x ∈ openHemisphere (h : E)) (hx : IsSphericalKarcherMean 1 q w x) :
    IsSphericalKarcherCritical 1 q w x := by
  obtain ⟨y, _, hy_eq⟩ := gnomonicChart_gnomonicInv h hx_open
  have hy_min : IsLocalMin (karcherPullback h q w) y := by
    filter_upwards with z
    rw [karcherPullback_eq_obj h q w hq z, karcherPullback_eq_obj h q w hq y, hy_eq]
    exact (isSphericalKarcherMean_iff 1 q w x).1 hx _
  have hy_grad : ∇ (karcherPullback h q w) y = 0 := ext_inner_right ℝ fun v ↦ by
    rw [inner_gradient_left, hy_min.fderiv_eq_zero]; simp
  simpa only [← hy_eq] using (gradient_karcherPullback_eq_zero_iff h q w hq y).1 hy_grad

private lemma karcherPullback_cutoff_flow_invar {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] {F : W → ℝ} {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hrad_pos : ∀ z : W, R₀ ≤ ‖z‖ → 0 < ⟪∇ F z, z⟫)
    {χ : W → ℝ} (hχ_range : range χ ⊆ Icc 0 1)
    {V : W → W} (hV_def : V = fun z ↦ -(χ z • ∇ F z)) {KV : NNReal}
    (hLip : LipschitzWith KV V) {y : W} (hy : y ∈ closedBall (0 : W) R₀)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.flowOfLipschitz V hLip t y ∈ closedBall (0 : W) R₀ := by
  let φ : _root_.Flow ℝ W := TauCeti.flowOfLipschitz V hLip
  by_contra hnot
  change φ t y ∉ closedBall (0 : W) R₀ at hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  have ht_gt : R₀ < ‖φ t y‖ := hnot
  let A : Set ℝ := {τ ∈ Icc 0 t | ‖φ τ y‖ ≤ R₀}
  have hA_cl : IsClosed A := isClosed_Icc.inter (isClosed_le
    (φ.continuous continuous_id continuous_const).norm continuous_const)
  have hsA := hA_cl.csSup_mem ⟨0, ⟨le_rfl, ht⟩, by simpa [mem_closedBall_zero_iff] using hy⟩
    ⟨t, fun _ hτ ↦ hτ.1.2⟩
  let s : ℝ := sSup A
  have hst : s < t := lt_of_le_of_ne hsA.1.2 fun hEq ↦ by linarith [hsA.2, hEq ▸ ht_gt]
  have hg_deriv : ∀ τ : ℝ, HasDerivAt (fun τ ↦ ‖φ τ y‖ ^ 2) (2 * ⟪φ τ y, V (φ τ y)⟫) τ :=
    fun τ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hLip y τ).norm_sq
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
    (fun τ _ ↦ (hg_deriv τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hg_deriv τ).hasDerivWithinAt) fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      have hgt : R₀ < ‖φ τ y‖ := by
        by_contra! hle
        exact hτ.1.not_ge
          (le_csSup ⟨t, fun _ h' ↦ h'.1.2⟩ ⟨⟨hsA.1.1.trans hτ.1.le, hτ.2.le⟩, hle⟩)
      have hrad := hrad_pos (φ τ y) hgt.le; rw [real_inner_comm] at hrad
      rw [hV_def]; dsimp only
      rw [inner_neg_right, real_inner_smul_right]
      have hnonneg : 0 ≤ χ (φ τ y) * ⟪φ τ y, ∇ F (φ τ y)⟫ :=
        mul_nonneg (hχ_range (mem_range_self _)).1 hrad.le
      linarith
  have hle_sq := hanti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
  have hsq_lt : R₀ ^ 2 < ‖φ t y‖ ^ 2 := pow_lt_pow_left₀ ht_gt hR₀_pos.le (by norm_num)
  have hsq_le : ‖φ s y‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsA.2 2
  linarith

private lemma karcherPullback_basin_open {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] {F : W → ℝ} (hF_c2 : ContDiff ℝ 2 F) {R₀ : ℝ}
    (hrad_pos : ∀ z : W, R₀ ≤ ‖z‖ → 0 < ⟪∇ F z, z⟫) {V : W → W} {KV : NNReal}
    (hLip : LipschitzWith KV V) (hV_eq_on_K : ∀ z ∈ closedBall (0 : W) R₀, V z = -∇ F z)
    (hK_invar : ∀ y ∈ closedBall (0 : W) R₀, ∀ t : ℝ, 0 ≤ t →
      TauCeti.flowOfLipschitz V hLip t y ∈ closedBall (0 : W) R₀)
    (hconv : ∀ y ∈ closedBall (0 : W) R₀, ∃ p ∈ closedBall (0 : W) R₀,
      ∇ F p = 0 ∧ Tendsto (fun t ↦ TauCeti.flowOfLipschitz V hLip t y) atTop (𝓝 p))
    (hhess_pos : ∀ {y₀ : W}, ∇ F y₀ = 0 → ∀ u : W, u ≠ 0 → 0 < ⟪fderiv ℝ (∇ F) y₀ u, u⟫)
    {p : W} (hp0 : ∇ F p = 0) :
    ∃ O : Set W, IsOpen O ∧ closedBall (0 : W) R₀ ∩ O =
      {y ∈ closedBall (0 : W) R₀ |
        Tendsto (fun t ↦ TauCeti.flowOfLipschitz V hLip t y) atTop (𝓝 p)} := by
  let K : Set W := closedBall (0 : W) R₀
  let φ : _root_.Flow ℝ W := TauCeti.flowOfLipschitz V hLip
  let B : Set W := {y ∈ K | Tendsto (fun t ↦ φ t y) atTop (𝓝 p)}
  have hF_diff : Differentiable ℝ F := hF_c2.differentiable (by norm_num)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := exists_pos_inner_gradient_of_hessian_pos hF_c2 hp0
    (hhess_pos hp0)
  have hp_ball : ‖p‖ < R₀ := by
    by_contra! hle
    have h0 := hrad_pos p hle; rw [hp0, inner_zero_left] at h0; exact lt_irrefl 0 h0
  set ρ : ℝ := min ρ₁ ((R₀ - ‖p‖) / 2)
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos (half_pos (sub_pos.2 hp_ball))
  have hcb_sub : closedBall p ρ ⊆ K := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    have hmin : ρ ≤ (R₀ - ‖p‖) / 2 := min_le_right _ _
    have hz' : ‖z - p‖ ≤ ρ := mem_closedBall_iff_norm.1 hz
    have htr : ‖z‖ ≤ ‖z - p‖ + ‖p‖ := by
      calc ‖z‖ = ‖(z - p) + p‖ := by abel_nf
        _ ≤ ‖z - p‖ + ‖p‖ := norm_add_le _ _
    linarith
  have hcb_min : ∀ z ∈ closedBall p ρ, z ≠ p → ∇ F z ≠ 0 ∧ F p < F z := fun z hz hzp ↦
    hρ₁ z (closedBall_subset_closedBall (min_le_left _ _) hz) hzp
  obtain ⟨w₀, w₁, hne⟩ := Nontrivial.exists_pair_ne (α := W)
  have hsph_ne : (sphere p ρ).Nonempty :=
    ⟨p + (ρ / ‖w₀ - w₁‖) • (w₀ - w₁), mem_sphere_iff_norm.2 <| by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_pos hρ_pos
        (norm_pos_iff.2 (sub_ne_zero.2 hne))).le,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))]⟩
  obtain ⟨z_min, hz_min_sph, hz_min⟩ := (isCompact_sphere p ρ).exists_isMinOn hsph_ne
    hF_c2.continuous.continuousOn
  set c_min : ℝ := F z_min
  have hFp_lt : F p < c_min := (hcb_min z_min (sphere_subset_closedBall hz_min_sph) fun hEq ↦ by
    rw [mem_sphere_iff_norm, hEq, sub_self, norm_zero] at hz_min_sph
    exact hρ_pos.ne hz_min_sph).2
  let U : Set W := ball p ρ ∩ {z : W | F z < c_min}
  have hU_open : IsOpen U := isOpen_ball.inter (isOpen_lt hF_c2.continuous continuous_const)
  have hU_sub_B : U ⊆ B := fun z hz ↦ by
    have hzK : z ∈ K := hcb_sub (ball_subset_closedBall hz.1)
    have hzF : F z < c_min := hz.2
    have hF_anti : AntitoneOn (fun t ↦ F (φ t z)) (Ici 0) := by
      have hγ : IsIntegralCurveOn (fun t ↦ φ t z) (fun _ x ↦ -∇ F x) (Ici 0) := fun t ht ↦ by
        change HasDerivWithinAt (fun t ↦ φ t z) (-∇ F (φ t z)) (Ici 0) t
        rw [← hV_eq_on_K (φ t z) (hK_invar z hzK t (mem_Ici.1 ht))]
        exact (TauCeti.hasDerivAt_flowOfLipschitz hLip z t).hasDerivWithinAt
      exact hγ.antitoneOn_comp_neg_gradient (convex_Ici 0) fun _ _ ↦ hF_diff _
    have hz_traj_ball : ∀ t : ℝ, 0 ≤ t → φ t z ∈ ball p ρ := fun t ht ↦ by
      by_contra hnot; rw [mem_ball, not_lt] at hnot
      obtain ⟨τ, hτ_Icc, hτ_eq⟩ := intermediate_value_Icc ht
        ((φ.continuous continuous_id continuous_const).dist continuous_const).continuousOn
        ⟨by simpa using (mem_ball.1 hz.1).le, hnot⟩
      have hle_min : c_min ≤ F (φ τ z) := hz_min (mem_sphere.2 hτ_eq)
      have hle_z : F (φ τ z) ≤ F (φ 0 z) :=
        hF_anti (mem_Ici.2 le_rfl) (mem_Ici.2 hτ_Icc.1) hτ_Icc.1
      have h0 : φ 0 z = z := φ.map_zero_apply z
      change F (φ τ z) ≤ F (φ 0 z) at hle_z; rw [h0] at hle_z; linarith
    obtain ⟨q_lim, _, hq_crit, hq_lim⟩ := hconv z hzK
    have hq_cb : q_lim ∈ closedBall p ρ := isClosed_closedBall.mem_of_tendsto hq_lim
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ball_subset_closedBall (hz_traj_ball t ht))
    have hq_eq : q_lim = p := by_contra fun hne ↦ (hcb_min q_lim hq_cb hne).1 hq_crit
    exact ⟨hzK, hq_eq ▸ hq_lim⟩
  refine ⟨⋃ T ∈ Ici (0 : ℝ), (φ T) ⁻¹' U, isOpen_biUnion fun T _ ↦
    hU_open.preimage (φ.continuous_toFun T), ?_⟩
  ext y; simp only [mem_inter_iff, mem_iUnion, mem_preimage, exists_prop, mem_ofPred_eq]
  refine ⟨fun ⟨hyK, T, _, hTU⟩ ↦ ⟨hyK, ?_⟩, fun ⟨hyK, hy_lim⟩ ↦ ⟨hyK, ?_⟩⟩
  · have hlim_shift := ((hU_sub_B hTU).2).comp (tendsto_atTop_add_const_right _ (-T) tendsto_id)
    have hcomp : (fun t ↦ φ (t + -T) (φ T y)) = fun t ↦ φ t y := funext fun t ↦ by
      rw [← φ.map_add]; simp
    exact hcomp ▸ hlim_shift
  · obtain ⟨T, hT⟩ := mem_atTop_sets.1
      (hy_lim.eventually (hU_open.mem_nhds ⟨mem_ball_self hρ_pos, hFp_lt⟩))
    exact ⟨max T 0, le_max_right T 0, hT _ (le_max_left T 0)⟩

private lemma existsUnique_gradient_karcherPullback_eq_zero {ι : Type*} [Fintype ι]
    (h : sphere (0 : E) 1) (q : ι → sphere (0 : E) 1) (w : ι → ℝ)
    (hq : ∀ i, q i ∈ closedHemisphere (h : E)) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hq₀ : ∃ i₀, q i₀ ∈ openHemisphere (h : E) ∧ 0 < w i₀) :
    ∃! y : (ℝ ∙ (h : E))ᗮ, ∇ (karcherPullback h q w) y = 0 := by
  let W := (ℝ ∙ (h : E))ᗮ; let F : W → ℝ := karcherPullback h q w
  have hF_c2 : ContDiff ℝ 2 F := contDiff_karcherPullback h q w hq
  have hF_diff : Differentiable ℝ F := hF_c2.differentiable (by norm_num)
  have hgrad_cont : Continuous (∇ F) := hF_c2.continuous_gradient (by norm_num)
  have hex : ∃ y₀ : W, ∇ F y₀ = 0 := by
    have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn
      ⟨h, mem_univ h⟩ (continuous_sphericalKarcherObj 1 q w).continuousOn
    have hx₀_mean : IsSphericalKarcherMean 1 q w x₀ :=
      (isSphericalKarcherMean_iff 1 q w x₀).2 fun y ↦ hx₀ (mem_univ y)
    have hx₀_open := isSphericalKarcherMean_mem_openHemisphere h hq hw hq₀ hx₀_mean
    obtain ⟨y₀, _, hy₀_eq⟩ := gnomonicChart_gnomonicInv h hx₀_open
    refine ⟨y₀, (gradient_karcherPullback_eq_zero_iff h q w hq y₀).2 ?_⟩
    rw [hy₀_eq]
    exact isSphericalKarcherCritical_of_isSphericalKarcherMean_one h hq hx₀_open hx₀_mean
  obtain ⟨y_ex, hy_ex⟩ := hex
  refine ⟨y_ex, hy_ex, fun y_oth hy_oth ↦ ?_⟩
  by_cases hsub : Subsingleton W
  · exact Subsingleton.elim y_oth y_ex
  rw [not_subsingleton_iff_nontrivial] at hsub
  obtain ⟨i₀, hi₀_mem, hi₀_w⟩ := hq₀
  let δ : ℝ := ∑ i, w i * ⟪(q i : E), (h : E)⟫
  have hδ_pos : 0 < δ := Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i)
      (mem_closedHemisphere.1 (hq i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀_w (mem_openHemisphere.1 hi₀_mem)⟩
  let R₀ : ℝ := 2 / δ; have hR₀_pos : 0 < R₀ := div_pos two_pos hδ_pos
  have hrad_pos : ∀ z : W, R₀ ≤ ‖z‖ → 0 < ⟪∇ F z, z⟫ := fun z hz ↦ by
    have hsqrt_gt : 2 / δ < √(1 + ‖z‖ ^ 2) := (Real.lt_sqrt (div_nonneg zero_le_two hδ_pos.le)).2
      (by have : R₀ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hR₀_pos.le hz 2; linarith)
    have hs_lt : gnomonicScale h z < δ / 2 := by
      rw [gnomonicScale, inv_lt_comm₀ (Real.sqrt_pos.2 (by positivity)) (half_pos hδ_pos), inv_div]
      exact hsqrt_gt
    exact lt_of_lt_of_le (mul_pos (gnomonicScale_pos h z) (by linarith))
      (inner_gradient_karcherPullback_self_ge h q w hq hw hw_sum z)
  let K : Set W := closedBall (0 : W) R₀
  have hK_cpt : IsCompact K := isCompact_closedBall (0 : W) R₀
  have hcrit_ball : ∀ p : W, ∇ F p = 0 → p ∈ ball (0 : W) R₀ := fun p hp ↦ by
    rw [mem_ball_zero_iff]; by_contra! hle
    have h0 := hrad_pos p hle; rw [hp, inner_zero_left] at h0; exact lt_irrefl 0 h0
  have hfin : {p ∈ K | ∇ F p = 0}.Finite := by
    have hcl : IsClosed {p ∈ K | ∇ F p = 0} :=
      hK_cpt.isClosed.inter (isClosed_eq hgrad_cont continuous_const)
    have hdisc : IsDiscrete {p ∈ K | ∇ F p = 0} := by
      rw [isDiscrete_iff_nhdsNE]; rintro p ⟨_, hp0⟩; rw [inf_principal_eq_bot]
      obtain ⟨ρ, hρ_pos, hρ⟩ := exists_pos_inner_gradient_of_hessian_pos hF_c2 hp0
        fun u hu ↦ hessian_karcherPullback_pos h q w hq hw ⟨i₀, hi₀_mem, hi₀_w⟩ hp0 hu
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p hρ_pos), self_mem_nhdsWithin] with
        z hz hzp
      exact fun ⟨_, hz0⟩ ↦ (hρ z (ball_subset_closedBall hz) (mem_compl_singleton_iff.1 hzp)).1 hz0
    exact (hK_cpt.of_isClosed_subset hcl fun _ hx ↦ hx.1).finite hdisc
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_cpt, _⟩ :=
    hK_cpt.exists_contDiff_cutoff isOpen_ball (closedBall_subset_ball (lt_add_one R₀))
  let V : W → W := fun z ↦ -(χ z • ∇ F z)
  have hV_c1 : ContDiff ℝ 1 V :=
    ((hχ_smooth.of_le (by simp)).smul (hF_c2.gradient_right (by norm_num))).neg
  have hV_cpt : HasCompactSupport V :=
    hχ_cpt.mono' fun z hz ↦ subset_tsupport χ (mt (fun h0 ↦ by simp [V, h0]) (mem_support.1 hz))
  obtain ⟨KV, hLip⟩ := hV_c1.lipschitzWith_of_hasCompactSupport hV_cpt one_ne_zero
  let φ : _root_.Flow ℝ W := TauCeti.flowOfLipschitz V hLip
  have hV_eq_on_K : ∀ z ∈ K, V z = -∇ F z := fun z hz ↦ by
    have hχz : χ z = 1 := interior_subset (hχ_one hz)
    change -(χ z • ∇ F z) = -∇ F z; rw [hχz, one_smul]
  have hK_invar : ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → φ t y ∈ K := fun y hy t ht ↦
    karcherPullback_cutoff_flow_invar hR₀_pos hrad_pos hχ_range rfl hLip hy ht
  have hconv : ∀ y ∈ K, ∃ p ∈ K, ∇ F p = 0 ∧ Tendsto (fun t ↦ φ t y) atTop (𝓝 p) := fun y hy ↦ by
    have hγ : IsIntegralCurveOn (fun t ↦ φ t y) (fun _ z ↦ -∇ F z) (Ici 0) := fun t ht ↦ by
      change HasDerivWithinAt (fun t ↦ φ t y) (-∇ F (φ t y)) (Ici 0) t
      rw [← hV_eq_on_K (φ t y) (hK_invar y hy t (mem_Ici.1 ht))]
      exact (TauCeti.hasDerivAt_flowOfLipschitz hLip y t).hasDerivWithinAt
    exact hγ.exists_tendsto_atTop hK_cpt (fun t ht ↦ hK_invar y hy t (mem_Ici.1 ht))
      (fun _ _ ↦ hF_diff _) hgrad_cont.continuousOn hfin
  let B : W → Set W := fun p ↦ {y ∈ K | Tendsto (fun t ↦ φ t y) atTop (𝓝 p)}
  have hB_open : ∀ p ∈ K, ∇ F p = 0 → ∃ O : Set W, IsOpen O ∧ K ∩ O = B p := fun p _ hp0 ↦
    karcherPullback_basin_open hF_c2 hrad_pos hLip hV_eq_on_K hK_invar hconv
      (fun {y₀} hy₀ u hu ↦ hessian_karcherPullback_pos h q w hq hw ⟨i₀, hi₀_mem, hi₀_w⟩ hy₀ hu) hp0
  let O : W → Set W := fun p ↦ ⋃ (V : Set W) (_ : IsOpen V ∧ K ∩ V ⊆ B p), V
  have hO_open : ∀ p, IsOpen (O p) := fun p ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun hV ↦ hV.1
  have hO_sub : ∀ p, K ∩ O p ⊆ B p := fun p y ⟨hyK, hyO⟩ ↦ by
    simp only [O, mem_iUnion, exists_prop] at hyO
    obtain ⟨V, ⟨_, hVB⟩, hyV⟩ := hyO; exact hVB ⟨hyK, hyV⟩
  have hB_sub_O : ∀ p ∈ K, ∇ F p = 0 → B p = K ∩ O p := fun p hpK hp0 ↦ by
    obtain ⟨V, hV_open, hV_eq⟩ := hB_open p hpK hp0
    refine subset_antisymm (fun y hy ↦ ⟨hy.1, ?_⟩) (hO_sub p)
    simp only [O, mem_iUnion, exists_prop]; exact ⟨V, ⟨hV_open, hV_eq.subset⟩, (hV_eq.symm ▸ hy).2⟩
  have hrest_B : ∀ p ∈ K, ∇ F p = 0 → p ∈ B p := fun p hpK hp0 ↦ ⟨hpK, by
    have hfix := (TauCeti.forall_flowOfLipschitz_eq_self_iff hLip p).2
      (by rw [hV_eq_on_K p hpK, hp0, neg_zero])
    have hfix' : (fun t ↦ φ.toFun t p) = fun _ ↦ p := funext hfix
    rw [hfix']; exact tendsto_const_nhds⟩
  have hy_ex_K : y_ex ∈ K := ball_subset_closedBall (hcrit_ball y_ex hy_ex)
  have hy_oth_K : y_oth ∈ K := ball_subset_closedBall (hcrit_ball y_oth hy_oth)
  let O₂ : Set W := ⋃ p ∈ ({p ∈ K | ∇ F p = 0} \ {y_ex}), O p
  have hK_cov : K ⊆ O y_ex ∪ O₂ := fun y hyK ↦ by
    obtain ⟨p, hpK, hp0, hp_lim⟩ := hconv y hyK
    have hyBp : y ∈ B p := ⟨hyK, hp_lim⟩; rw [hB_sub_O p hpK hp0] at hyBp
    by_cases hpeq : p = y_ex
    · exact Or.inl (hpeq ▸ hyBp.2)
    · exact Or.inr (mem_biUnion ⟨⟨hpK, hp0⟩, hpeq⟩ hyBp.2)
  have hdisj : K ∩ (O y_ex ∩ O₂) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro y ⟨hyK, hyO₁, hyO₂⟩
    simp only [O₂, mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, exists_prop] at hyO₂
    obtain ⟨p, ⟨_, hne⟩, hyOp⟩ := hyO₂
    exact hne (tendsto_nhds_unique (hO_sub p ⟨hyK, hyOp⟩).2 (hO_sub y_ex ⟨hyK, hyO₁⟩).2)
  have hsplit := (isPreconnected_iff_subset_of_disjoint.1
    (isConnected_closedBall hR₀_pos.le).isPreconnected) (O y_ex) O₂ (hO_open y_ex)
    (isOpen_biUnion fun p _ ↦ hO_open p) hK_cov hdisj
  have hy_ex_O₁ : y_ex ∈ O y_ex := by
    have h := hB_sub_O y_ex hy_ex_K hy_ex; rw [Set.ext_iff] at h
    exact ((h y_ex).1 (hrest_B y_ex hy_ex_K hy_ex)).2
  have hK_sub_O₁ : K ⊆ O y_ex := hsplit.resolve_right fun hsub ↦ by
    have hmem : y_ex ∈ K ∩ (O y_ex ∩ O₂) := ⟨hy_ex_K, hy_ex_O₁, hsub hy_ex_K⟩
    rw [hdisj] at hmem; exact hmem
  exact tendsto_nhds_unique (hrest_B y_oth hy_oth_K hy_oth).2
    (hO_sub y_ex ⟨hy_oth_K, hK_sub_O₁ hy_oth_K⟩).2

end FiniteDim

/-- Strict positive definiteness of the second variation along any unit tangent vector `v` at a
critical point `x ∈ openHemisphere (h : E)` (radius `r = 1`). -/
theorem pos_secondVariation_of_isSphericalKarcherCritical (h : sphere (0 : E) 1)
    {ι : Type*} [Fintype ι] {q : ι → sphere (0 : E) 1} {w : ι → ℝ}
    (hq : ∀ i, q i ∈ closedHemisphere (h : E)) (hw : ∀ i, 0 ≤ w i)
    (hq₀ : ∃ i₀, q i₀ ∈ openHemisphere (h : E) ∧ 0 < w i₀) {x v : sphere (0 : E) 1}
    (hx : x ∈ openHemisphere (h : E)) (hcrit : IsSphericalKarcherCritical 1 q w x)
    (hxv : ⟪(x : E), (v : E)⟫ = 0) :
    0 < iteratedDeriv 2 (fun t ↦ sphericalKarcherObj 1 q w (TauCeti.greatCircle x v hxv t)) 0 := by
  have hxh : 0 < ⟪(x : E), (h : E)⟫ := mem_openHemisphere.1 hx
  have hqnx : ∀ i, (q i : E) ≠ -(x : E) := fun i ↦
    ne_neg_of_inner_pos_of_inner_nonneg hxh (mem_closedHemisphere.1 (hq i))
  have hqnx0 : ∀ i, (q i : E) ≠ -(TauCeti.greatCircle x v hxv 0 : E) := fun i ↦ by
    rw [TauCeti.greatCircle_zero]; exact hqnx i
  have h2_eq : iteratedDeriv 2
      (fun t ↦ sphericalKarcherObj 1 q w (TauCeti.greatCircle x v hxv t)) 0 =
      ∑ i, w i * iteratedDeriv 2
        (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) (q i) ^ 2) 0 := by
    rw [show (fun t ↦ sphericalKarcherObj 1 q w (TauCeti.greatCircle x v hxv t)) =
      fun t ↦ ∑ i, w i * ((1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) (q i) ^ 2)
      from funext fun s ↦ by
        rw [sphericalKarcherObj_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact iteratedDeriv_two_sum_half_dist_sq (contDiffAt_coe_greatCircle x v hxv) q w hqnx0
  have hcrit_h : ∑ i, w i *
      (⟪sphericalLogVec (x : E) (q i : E), (h : E)⟫ / ⟪(x : E), (h : E)⟫) = 0 := by
    have h0 := congrArg (fun z : E ↦ ⟪z, (h : E)⟫ / ⟪(x : E), (h : E)⟫)
      ((isSphericalKarcherCritical_one_iff (q := q) (w := w) (x := x)).1 hcrit)
    simpa only [sum_inner, real_inner_smul_left, Finset.sum_div, mul_div_assoc, inner_zero_left,
      zero_div] using h0
  obtain ⟨i₀, hi₀_mem, hi₀_w⟩ := hq₀
  have hsum_pos : 0 < ∑ i, w i * (iteratedDeriv 2
      (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) (q i) ^ 2) 0 +
      ⟪sphericalLogVec (x : E) (q i : E), (h : E)⟫ / ⟪(x : E), (h : E)⟫) :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i) (hemisphere_cancellation_nonneg x v (q i) hxv hxh
      (mem_closedHemisphere.1 (hq i))))
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀_w (hemisphere_cancellation_pos x v (q i₀) hxv hxh
        (mem_openHemisphere.1 hi₀_mem))⟩
  simpa only [mul_add, Finset.sum_add_distrib, hcrit_h, add_zero, ← h2_eq] using hsum_pos

end UnitSphereBussFillmore

/-! ### Buss–Fillmore Theorem at Arbitrary Positive Radius -/

section GeneralRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma rescale_closedHemisphere {r : ℝ} (hr : 0 < r) (h : sphere (0 : E) 1)
    {x : sphere (0 : E) r} (hx : 0 ≤ ⟪(x : E), (h : E)⟫) :
    (Homeomorph.unitSphereRadial E hr).symm x ∈ closedHemisphere (h : E) := by
  rw [mem_closedHemisphere, Homeomorph.coe_unitSphereRadial_symm_apply, real_inner_smul_left]
  exact mul_nonneg (inv_pos.2 hr).le hx

private lemma rescale_openHemisphere_iff {r : ℝ} (hr : 0 < r) (h : sphere (0 : E) 1)
    (x : sphere (0 : E) r) :
    (Homeomorph.unitSphereRadial E hr).symm x ∈ openHemisphere (h : E) ↔
      0 < ⟪(x : E), (h : E)⟫ := by
  rw [mem_openHemisphere, Homeomorph.coe_unitSphereRadial_symm_apply, real_inner_smul_left]
  exact ⟨fun hm ↦ pos_of_mul_pos_right hm (inv_pos.2 hr).le, fun hm ↦ mul_pos (inv_pos.2 hr) hm⟩

/-- Part (a) of Buss–Fillmore Theorem 1 at arbitrary positive radius `r > 0`: every global
minimizer of `Metric.sphericalKarcherObj r q w` on `sphere (0 : E) r` lies in `0 < ⟪x, h⟫`. -/
theorem inner_pos_of_isSphericalKarcherMean {r : ℝ} (hr : 0 < r) (h : sphere (0 : E) 1)
    {ι : Type*} [Fintype ι] {q : ι → sphere (0 : E) r} {w : ι → ℝ}
    (hq : ∀ i, 0 ≤ ⟪(q i : E), (h : E)⟫) (hw : ∀ i, 0 ≤ w i)
    (hq₀ : ∃ i₀, 0 < ⟪(q i₀ : E), (h : E)⟫ ∧ 0 < w i₀) {x : sphere (0 : E) r}
    (hx : IsSphericalKarcherMean r q w x) :
    0 < ⟪(x : E), (h : E)⟫ := by
  obtain ⟨i₀, hi₀_h, hi₀_w⟩ := hq₀
  exact (rescale_openHemisphere_iff hr h x).1 <|
    isSphericalKarcherMean_mem_openHemisphere h (fun i ↦ rescale_closedHemisphere hr h (hq i)) hw
      ⟨i₀, (rescale_openHemisphere_iff hr h (q i₀)).2 hi₀_h, hi₀_w⟩
      ((isSphericalKarcherMean_unitSphereRadial_iff hr q w x).1 hx)

variable [FiniteDimensional ℝ E]

private lemma isSphericalKarcherCritical_of_isSphericalKarcherMean {r : ℝ} (hr : 0 < r)
    (h : sphere (0 : E) 1) {ι : Type*} [Fintype ι] {q : ι → sphere (0 : E) r} {w : ι → ℝ}
    (hq : ∀ i, 0 ≤ ⟪(q i : E), (h : E)⟫) (hw : ∀ i, 0 ≤ w i)
    (hq₀ : ∃ i₀, 0 < ⟪(q i₀ : E), (h : E)⟫ ∧ 0 < w i₀) {x : sphere (0 : E) r}
    (hx : IsSphericalKarcherMean r q w x) :
    0 < ⟪(x : E), (h : E)⟫ ∧ IsSphericalKarcherCritical r q w x := by
  have hx_pos := inner_pos_of_isSphericalKarcherMean hr h hq hw hq₀ hx
  refine ⟨hx_pos, (isSphericalKarcherCritical_unitSphereRadial_iff hr q w x).2 ?_⟩
  exact isSphericalKarcherCritical_of_isSphericalKarcherMean_one h
    (fun i ↦ rescale_closedHemisphere hr h (hq i))
    ((rescale_openHemisphere_iff hr h x).2 hx_pos)
    ((isSphericalKarcherMean_unitSphereRadial_iff hr q w x).1 hx)

/-- Part (b) of Buss–Fillmore Theorem 1 at arbitrary positive radius `r > 0`: every tangential
critical point in the open hemisphere is a strict local minimizer of
`Metric.sphericalKarcherObj r q w`. -/
theorem isLocalMin_sphericalKarcherObj_of_isSphericalKarcherCritical {r : ℝ} (hr : 0 < r)
    (h : sphere (0 : E) 1) {ι : Type*} [Fintype ι] {q : ι → sphere (0 : E) r} {w : ι → ℝ}
    (hq : ∀ i, 0 ≤ ⟪(q i : E), (h : E)⟫) (hw : ∀ i, 0 ≤ w i)
    (hq₀ : ∃ i₀, 0 < ⟪(q i₀ : E), (h : E)⟫ ∧ 0 < w i₀) {x : sphere (0 : E) r}
    (hx_open : 0 < ⟪(x : E), (h : E)⟫) (hcrit : IsSphericalKarcherCritical r q w x) :
    ∃ ρ > 0, ∀ z ∈ ball x ρ, z ≠ x →
      sphericalKarcherObj r q w x < sphericalKarcherObj r q w z := by
  let q₁ : ι → sphere (0 : E) 1 := fun i ↦ (Homeomorph.unitSphereRadial E hr).symm (q i)
  let x₁ : sphere (0 : E) 1 := (Homeomorph.unitSphereRadial E hr).symm x
  have hq₁ := fun i ↦ rescale_closedHemisphere hr h (hq i)
  obtain ⟨i₀, hi₀_h, hi₀_w⟩ := hq₀
  have hq₀₁ : ∃ i₀, q₁ i₀ ∈ openHemisphere (h : E) ∧ 0 < w i₀ :=
    ⟨i₀, (rescale_openHemisphere_iff hr h (q i₀)).2 hi₀_h, hi₀_w⟩
  have hx₁_open : x₁ ∈ openHemisphere (h : E) := (rescale_openHemisphere_iff hr h x).2 hx_open
  obtain ⟨y₀, hy₀_vec, hy₀_eq⟩ := gnomonicChart_gnomonicInv h hx₁_open
  have hgrad0 : ∇ (karcherPullback h q₁ w) y₀ = 0 :=
    (gradient_karcherPullback_eq_zero_iff h q₁ w hq₁ y₀).2
      (hy₀_eq ▸ (isSphericalKarcherCritical_unitSphereRadial_iff hr q w x).1 hcrit)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := exists_pos_inner_gradient_of_hessian_pos
    (contDiff_karcherPullback h q₁ w hq₁) hgrad0 fun u hu ↦
    hessian_karcherPullback_pos h q₁ w hq₁ hw hq₀₁ hgrad0 hu
  have hinv_cont : ContinuousAt (fun z : sphere (0 : E) 1 ↦ gnomonicInvVec h (z : E)) x₁ :=
    (((continuous_subtype_val.inner continuous_const).continuousAt.inv₀
      (mem_openHemisphere.1 hx₁_open).ne').smul continuous_subtype_val.continuousAt).sub
      continuousAt_const
  have hmem_nhds : {z : sphere (0 : E) 1 | z ∈ openHemisphere (h : E) ∧
      dist (gnomonicInvVec h (z : E)) (y₀ : E) ≤ ρ₀} ∈ 𝓝 x₁ :=
    Filter.inter_mem ((isOpen_openHemisphere (h : E)).mem_nhds hx₁_open)
      (hy₀_vec ▸ hinv_cont.preimage_mem_nhds (closedBall_mem_nhds _ hρ₀_pos))
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.mem_nhds_iff.1 hmem_nhds
  refine ⟨r * ρ₁, mul_pos hr hρ₁_pos, fun z hz hzx ↦ ?_⟩
  let z₁ : sphere (0 : E) 1 := (Homeomorph.unitSphereRadial E hr).symm z
  have hz₁_ball : z₁ ∈ ball x₁ ρ₁ := by
    rw [mem_ball, Homeomorph.dist_unitSphereRadial_symm]
    calc r⁻¹ * dist z x < r⁻¹ * (r * ρ₁) := mul_lt_mul_of_pos_left (mem_ball.1 hz) (inv_pos.2 hr)
      _ = ρ₁ := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  obtain ⟨hz₁_open, hz₁_dist⟩ := hρ₁ hz₁_ball
  obtain ⟨y, hy_vec, hy_eq⟩ := gnomonicChart_gnomonicInv h hz₁_open
  have hne : y ≠ y₀ := fun heq ↦ hzx <| (Homeomorph.unitSphereRadial E hr).symm.injective <| by
    change z₁ = x₁; rw [← hy_eq, heq, hy₀_eq]
  have hF_lt := (hρ₀ y (by rw [mem_closedBall, Subtype.dist_eq, hy_vec]; exact hz₁_dist) hne).2
  rw [karcherPullback_eq_obj h q₁ w hq₁ y₀, karcherPullback_eq_obj h q₁ w hq₁ y,
    hy₀_eq, hy_eq] at hF_lt
  rw [sphericalKarcherObj_eq_mul_symm hr q w x, sphericalKarcherObj_eq_mul_symm hr q w z]
  exact mul_lt_mul_of_pos_left hF_lt (pow_pos hr 2)

/-- Part (c) of Buss–Fillmore Theorem 1 (critical-point existence and uniqueness): there exists a
unique tangential critical point in `0 < ⟪(x : E), (h : E)⟫`. -/
theorem existsUnique_isSphericalKarcherCritical_openHemisphere {r : ℝ} (hr : 0 < r)
    (h : sphere (0 : E) 1) {ι : Type*} [Fintype ι] {q : ι → sphere (0 : E) r} {w : ι → ℝ}
    (hq : ∀ i, 0 ≤ ⟪(q i : E), (h : E)⟫) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hq₀ : ∃ i₀, 0 < ⟪(q i₀ : E), (h : E)⟫ ∧ 0 < w i₀) :
    ∃! x : sphere (0 : E) r, 0 < ⟪(x : E), (h : E)⟫ ∧ IsSphericalKarcherCritical r q w x := by
  let q₁ : ι → sphere (0 : E) 1 := fun i ↦ (Homeomorph.unitSphereRadial E hr).symm (q i)
  have hq₁ := fun i ↦ rescale_closedHemisphere hr h (hq i)
  obtain ⟨i₀, hi₀_h, hi₀_w⟩ := hq₀
  obtain ⟨y₀, hy₀_grad, hy₀_uniq⟩ :=
    existsUnique_gradient_karcherPullback_eq_zero h q₁ w hq₁ hw hw_sum
      ⟨i₀, (rescale_openHemisphere_iff hr h (q i₀)).2 hi₀_h, hi₀_w⟩
  let x : sphere (0 : E) r := Homeomorph.unitSphereRadial E hr (gnomonicChartSphere h y₀)
  refine ⟨x, ⟨(rescale_openHemisphere_iff hr h x).1 (by
      simpa [x] using gnomonicChartSphere_mem_openHemisphere h y₀), ?_⟩,
    fun z ⟨hz_open, hz_crit⟩ ↦ ?_⟩
  · rw [isSphericalKarcherCritical_unitSphereRadial_iff hr]
    simpa only [x, Homeomorph.symm_apply_apply] using
      (gradient_karcherPullback_eq_zero_iff h q₁ w hq₁ y₀).1 hy₀_grad
  · obtain ⟨y, _, hy_eq⟩ :=
      gnomonicChart_gnomonicInv h ((rescale_openHemisphere_iff hr h z).2 hz_open)
    have hy_eq_y₀ := hy₀_uniq y <| (gradient_karcherPullback_eq_zero_iff h q₁ w hq₁ y).2 <| by
      rw [hy_eq]; exact (isSphericalKarcherCritical_unitSphereRadial_iff hr q w z).1 hz_crit
    apply (Homeomorph.unitSphereRadial E hr).symm.injective
    simp only [x, Homeomorph.symm_apply_apply, ← hy_eq, hy_eq_y₀]

/-- Part (c) of Buss–Fillmore Theorem 1 (global minimizer existence and uniqueness): there exists
a unique weighted spherical Karcher mean of `(q, w)` on `sphere (0 : E) r`. -/
theorem existsUnique_isSphericalKarcherMean {r : ℝ} (hr : 0 < r) (h : sphere (0 : E) 1)
    {ι : Type*} [Fintype ι] {q : ι → sphere (0 : E) r} {w : ι → ℝ}
    (hq : ∀ i, 0 ≤ ⟪(q i : E), (h : E)⟫) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hq₀ : ∃ i₀, 0 < ⟪(q i₀ : E), (h : E)⟫ ∧ 0 < w i₀) :
    ∃! x : sphere (0 : E) r, IsSphericalKarcherMean r q w x := by
  obtain ⟨i₀, hi₀_h, hi₀_w⟩ := hq₀
  have : CompactSpace (sphere (0 : E) r) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 r)
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn ⟨q i₀, mem_univ _⟩
    (continuous_sphericalKarcherObj r q w).continuousOn
  have hx₀_mean : IsSphericalKarcherMean r q w x₀ :=
    (isSphericalKarcherMean_iff r q w x₀).2 fun y ↦ hx₀ (mem_univ y)
  obtain ⟨x_crit, _, hx_uniq⟩ :=
    existsUnique_isSphericalKarcherCritical_openHemisphere hr h hq hw hw_sum ⟨i₀, hi₀_h, hi₀_w⟩
  refine ⟨x₀, hx₀_mean, fun x hx ↦ ?_⟩
  have h1 := hx_uniq x
    (isSphericalKarcherCritical_of_isSphericalKarcherMean hr h hq hw ⟨i₀, hi₀_h, hi₀_w⟩ hx)
  have h2 := hx_uniq x₀
    (isSphericalKarcherCritical_of_isSphericalKarcherMean hr h hq hw ⟨i₀, hi₀_h, hi₀_w⟩ hx₀_mean)
  exact h1.trans h2.symm

/-- Inside `0 < ⟪(x : E), (h : E)⟫`, a point is a global spherical Karcher mean iff it is a
tangential critical point. -/
theorem isSphericalKarcherMean_iff_isSphericalKarcherCritical_of_inner_pos {r : ℝ} (hr : 0 < r)
    (h : sphere (0 : E) 1) {ι : Type*} [Fintype ι] {q : ι → sphere (0 : E) r} {w : ι → ℝ}
    (hq : ∀ i, 0 ≤ ⟪(q i : E), (h : E)⟫) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hq₀ : ∃ i₀, 0 < ⟪(q i₀ : E), (h : E)⟫ ∧ 0 < w i₀) {x : sphere (0 : E) r}
    (hx_open : 0 < ⟪(x : E), (h : E)⟫) :
    IsSphericalKarcherMean r q w x ↔ IsSphericalKarcherCritical r q w x := by
  obtain ⟨x_mean, hx_mean, _⟩ := existsUnique_isSphericalKarcherMean hr h hq hw hw_sum hq₀
  obtain ⟨x_crit, _, hx_uniq⟩ :=
    existsUnique_isSphericalKarcherCritical_openHemisphere hr h hq hw hw_sum hq₀
  refine ⟨fun hx ↦ (isSphericalKarcherCritical_of_isSphericalKarcherMean hr h hq hw hq₀ hx).2,
    fun hcrit ↦ ?_⟩
  have h1 := hx_uniq x ⟨hx_open, hcrit⟩
  have h2 := hx_uniq x_mean
    (isSphericalKarcherCritical_of_isSphericalKarcherMean hr h hq hw hq₀ hx_mean)
  rwa [h1, ← h2]

end GeneralRadius

/-! ### Concrete Non-Vacuity Witness on `ℝ²` -/

section Witness

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`: the unique weighted spherical Karcher mean
of `(cos (π / 4), ±sin (π / 4))` with equal weights `1 / 2` is `(1, 0)`. -/
theorem euclideanFinTwo_karcherMean_symmetric_pair :
    let q : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ![⟨Real.cos (Real.pi / 4) • EuclideanSpace.single 0 1 +
            Real.sin (Real.pi / 4) • EuclideanSpace.single 1 1, mem_sphere_zero_iff_norm.2 <|
          norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one (by simp) (by simp)
            (by simp [EuclideanSpace.inner_single_right]) (Real.pi / 4)⟩,
        ⟨Real.cos (Real.pi / 4) • EuclideanSpace.single 0 1 -
            Real.sin (Real.pi / 4) • EuclideanSpace.single 1 1, by
          rw [mem_sphere_zero_iff_norm, sub_eq_add_neg, ← neg_smul, ← Real.sin_neg]
          simpa [Real.cos_neg] using norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one
            (u := EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
            (v := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp) (by simp)
            (by simp [EuclideanSpace.inner_single_right]) (-(Real.pi / 4))⟩]
    let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let xStar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    IsSphericalKarcherMean 1 q w xStar ∧
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        IsSphericalKarcherMean 1 q w y → y = xStar := by
  intro q w xStar
  have hq_mem : ∀ i : Fin 2,
      0 ≤ ⟪(q i : EuclideanSpace ℝ (Fin 2)), (xStar : EuclideanSpace ℝ (Fin 2))⟫ := fun i ↦ by
    fin_cases i <;>
    · simp only [q, xStar, EuclideanSpace.inner_single_right]; norm_num; positivity
  have hq0 : ∃ i₀ : Fin 2,
      0 < ⟪(q i₀ : EuclideanSpace ℝ (Fin 2)), (xStar : EuclideanSpace ℝ (Fin 2))⟫ ∧ 0 < w i₀ :=
    ⟨0, by simp only [q, xStar, Matrix.cons_val_zero, inner_add_left,
      EuclideanSpace.inner_single_right]; norm_num, by norm_num⟩
  have hw : ∀ i : Fin 2, 0 ≤ w i := fun _ ↦ by norm_num
  have hw_sum : ∑ i : Fin 2, w i = 1 := by simp [w]
  have hx_open : 0 < ⟪(xStar : EuclideanSpace ℝ (Fin 2)), (xStar : EuclideanSpace ℝ (Fin 2))⟫ := by
    simp [xStar]
  have hcrit : IsSphericalKarcherCritical 1 q w xStar := by
    rw [isSphericalKarcherCritical_one_iff, Fin.sum_univ_two]
    have h0_ne : (q 0 : EuclideanSpace ℝ (Fin 2)) ≠ (xStar : EuclideanSpace ℝ (Fin 2)) :=
      fun heq ↦ by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
        simp [q, xStar] at h1
    have h1_ne : (q 1 : EuclideanSpace ℝ (Fin 2)) ≠ (xStar : EuclideanSpace ℝ (Fin 2)) :=
      fun heq ↦ by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
        simp [q, xStar] at h1
    have hi0 : ⟪(xStar : EuclideanSpace ℝ (Fin 2)), (q 0 : EuclideanSpace ℝ (Fin 2))⟫ =
        Real.cos (Real.pi / 4) := by
      simp [q, xStar, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
    have hi1 : ⟪(xStar : EuclideanSpace ℝ (Fin 2)), (q 1 : EuclideanSpace ℝ (Fin 2))⟫ =
        Real.cos (Real.pi / 4) := by
      simp [q, xStar, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
    have hang_eq : InnerProductGeometry.angle (xStar : EuclideanSpace ℝ (Fin 2))
        (q 0 : EuclideanSpace ℝ (Fin 2)) =
        InnerProductGeometry.angle (xStar : EuclideanSpace ℝ (Fin 2))
        (q 1 : EuclideanSpace ℝ (Fin 2)) := by
      rw [InnerProductGeometry.angle, InnerProductGeometry.angle, norm_eq_of_mem_sphere xStar,
        norm_eq_of_mem_sphere (q 0), norm_eq_of_mem_sphere (q 1), hi0, hi1]
    rw [sphericalLogVec_of_ne h0_ne, sphericalLogVec_of_ne h1_ne, ← hang_eq, hi0, hi1]
    simp only [w, q, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]; module
  have hmean : IsSphericalKarcherMean 1 q w xStar :=
    (isSphericalKarcherMean_iff_isSphericalKarcherCritical_of_inner_pos one_pos xStar
      hq_mem hw hw_sum hq0 hx_open).2 hcrit
  obtain ⟨x_u, _, hx_uniq⟩ := existsUnique_isSphericalKarcherMean one_pos xStar hq_mem hw hw_sum hq0
  exact ⟨hmean, fun y hy ↦ (hx_uniq y hy).trans (hx_uniq xStar hmean).symm⟩

end Witness

end Metric
