module

public import PaperLib.Analysis.Quasiconformal.SphericalRing
public import PaperLib.Geometry.Sphere.CapVolume

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact $p$-Moduli of Concentric Spherical Rings, Ball Condensers, and Punctures

This module establishes the variational $p$-modulus formulas ($p > 1$) for concentric spherical
rings, ball condensers, and isolated punctures in $\mathbb{R}^n$ ($n \ge 1$), extending the
conformal ($p = n$) case of `PaperLib.Analysis.Quasiconformal.SphericalRing` following
J. Väisälä (*Lectures on $n$-Dimensional Quasiconformal Mappings*, §7.5) and F. W. Gehring
(*Lipschitz mappings and the $p$-capacity of ring in $n$-space*, Ann. of Math. Studies 66, 1971,
eq. (2)): unit-sphere surface area identifications via `Real.Gamma_add_one` and
`Metric.volume_real_unitBall_euclideanSpace`; the exact $p$-modulus of concentric spherical rings
and closed-form power laws for $p > n$ and $1 < p < n$; ball condenser $p$-moduli via Kuratowski
entrance minorization; and vanishing $p$-modulus of punctured balls for $1 < p \le n$.

## Main declarations

- `MeasureTheory.unitSphereArea_eq_metric`,
  `MeasureTheory.unitSphereArea_eq_mul_volume_real_unitBall`: surface area identifications.
- `MeasureTheory.conformalPModulusExt_sphericalRing`,
  `MeasureTheory.conformalPModulus_sphericalRing`,
  `MeasureTheory.conformalPModulusExt_sphericalRing_of_gt`,
  `MeasureTheory.conformalPModulus_sphericalRing_of_gt`,
  `MeasureTheory.conformalPModulusExt_sphericalRing_of_lt`,
  `MeasureTheory.conformalPModulus_sphericalRing_of_lt`: exact spherical ring $p$-moduli.
- `MeasureTheory.conformalPModulusExt_ballCondenser`,
  `MeasureTheory.conformalPModulus_ballCondenser`,
  `MeasureTheory.conformalPModulusExt_ballCondenser_of_gt`,
  `MeasureTheory.conformalPModulus_ballCondenser_of_gt`,
  `MeasureTheory.conformalPModulusExt_ballCondenser_of_lt`,
  `MeasureTheory.conformalPModulus_ballCondenser_of_lt`: ball condenser $p$-moduli.
- `MeasureTheory.conformalPModulusExt_puncturedBall_of_le`,
  `MeasureTheory.conformalPModulus_puncturedBall_of_le`: vanishing punctured-ball $p$-modulus.
-/

@[expose] public section

open Set Filter
open PaperLib.MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

/-- The polar surface-area constant `MeasureTheory.unitSphereArea n` agrees with
`Metric.unitSphereArea n` for every dimension $n \in \mathbb{N}$. -/
theorem unitSphereArea_eq_metric (n : ℕ) :
    MeasureTheory.unitSphereArea n = Metric.unitSphereArea n := by
  cases n with
  | zero => rw [unitSphereArea_zero, Metric.unitSphereArea_zero]
  | succ m =>
    have hx : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / 2 := by positivity
    have hG : Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    rw [unitSphereArea_def, Metric.unitSphereArea_def, Metric.unitBallVolume_def,
      Real.Gamma_add_one hx.ne']
    field_simp [hG]

/-- For every positive dimension $n \ge 1$, `MeasureTheory.unitSphereArea n` equals
$n \cdot \mathrm{vol}(\mathbb{B}^n)$. -/
theorem unitSphereArea_eq_mul_volume_real_unitBall {n : ℕ} (hn : 0 < n) :
    unitSphereArea n = (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    rw [unitSphereArea_eq_metric, Metric.unitSphereArea_def,
      Metric.volume_real_unitBall_euclideanSpace]

private lemma radialPowIntegral_pos {n : ℕ} {p r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    0 < ∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1))) := by
  refine intervalIntegral.integral_pos hr ?_ ?_ ⟨(r₁ + r₂) / 2, ?_, ?_⟩
  · exact continuousOn_id.rpow_const fun r hr' ↦ Or.inl (hr₁.trans_le hr'.1).ne'
  · exact fun r hr' ↦ Real.rpow_nonneg (hr₁.trans hr'.1).le _
  · constructor <;> linarith
  · exact Real.rpow_pos_of_pos (by linarith) _

private lemma lintegral_rpow_Ioo {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (-α)) = ENNReal.ofReal (∫ r in r₁..r₂, r ^ (-α)) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (-α)) (Ioo r₁ r₂) :=
    (continuousOn_id.rpow_const fun r (hr' : r ∈ Icc r₁ r₂) ↦
      Or.inl (hr₁.trans_le hr'.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo r₁ r₂)] fun r : ℝ ↦ r ^ (-α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr' using
      Real.rpow_nonneg (hr₁.trans hr'.1).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le]

private lemma hasDerivAt_radialPrimitive {α r₁ r : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r) :
    HasDerivAt (fun x ↦ ∫ t in r₁..x, t ^ (-α)) (r ^ (-α)) r :=
  intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hr
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hr₁.trans_le ht.1).ne'))
    (measurable_id.pow_const (-α)).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_id.rpow_const (Or.inl (hr₁.trans_le hr).ne'))

private lemma radialPrimitive_lipschitzOn {α r₁ : ℝ} (hα : 0 ≤ α) (hr₁ : 0 < r₁) :
    LipschitzOnWith (Real.toNNReal (r₁ ^ (-α))) (fun x ↦ ∫ t in r₁..x, t ^ (-α)) (Ici r₁) := by
  refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
    (fun x hx ↦ (hasDerivAt_radialPrimitive hr₁ hx).differentiableAt)
    (fun x hx ↦ ?_) (convex_Ici r₁)
  rw [(hasDerivAt_radialPrimitive hr₁ hx).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.coe_toNNReal _ (Real.rpow_nonneg hr₁.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (hr₁.trans_le hx).le _)]
  exact Real.rpow_le_rpow_of_nonpos hr₁ hx (neg_nonpos.mpr hα)

private lemma sphericalRing_pAdmissible_upper {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    (Metric.sphericalRing r₁ r₂ x₀).indicator
        (fun x ↦ ENNReal.ofReal (((∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1)))) *
          ‖x - x₀‖ ^ ((n - 1 : ℝ) / (p - 1)))⁻¹)) ∈
      admissibleDensities (Metric.connectingCurves (Metric.sphere x₀ r₁) (Metric.sphere x₀ r₂)
        (Metric.sphericalRing r₁ r₂ x₀)) := by
  rw [mem_admissibleDensities_iff]
  set α : ℝ := (n - 1 : ℝ) / (p - 1)
  set I : ℝ := ∫ r in r₁..r₂, r ^ (-α)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (sub_pos.mpr hp).le
  have hI_pos : 0 < I := radialPowIntegral_pos hr₁ hr
  have hmeas_dens : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((I * ‖x - x₀‖ ^ α)⁻¹)) :=
    ((measurable_const.mul
      ((continuous_id.sub continuous_const).norm.measurable.pow_const α)).inv).ennreal_ofReal
  refine ⟨hmeas_dens.indicator (Metric.isOpen_sphericalRing r₁ r₂ x₀).measurableSet,
    fun γ hγ hrect ↦ ?_⟩
  rw [Metric.mem_connectingCurves_iff] at hγ; rcases hγ with ⟨_, hγ0, hγ1, hγint⟩
  set L := (eVariationOn γ (Icc 0 1)).toReal
  set β := naturalParameterization γ (Icc 0 1) 0
  have hβ0 : β 0 = γ 0 := by
    simpa [variationOnFromTo.self] using
      hrect.naturalParameterization_variationOnFromTo (left_mem_Icc.mpr zero_le_one)
  have hβL : β L = γ 1 := by
    have h1 : variationOnFromTo γ (Icc 0 1) 0 1 = L := by
      rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
    simpa [h1] using
      hrect.naturalParameterization_variationOnFromTo (right_mem_Icc.mpr zero_le_one)
  let u : ℝ → ℝ := fun s ↦ ‖β s - x₀‖
  have hu0 : u 0 = r₁ := by simpa [u, hβ0, dist_eq_norm] using Metric.mem_sphere.mp hγ0
  have huL : u L = r₂ := by simpa [u, hβL, dist_eq_norm] using Metric.mem_sphere.mp hγ1
  have hL_pos : 0 < L := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦
    hr.ne (hu0.symm.trans ((congrArg u h0).trans huL))
  have hu_int : ∀ s ∈ Ioo 0 L, β s ∈ Metric.sphericalRing r₁ r₂ x₀ := fun s hs ↦ by
    obtain ⟨t, ht, _, hβs⟩ := hrect.exists_mem_Ioo_naturalParameterization_eq hs
    change naturalParameterization γ (Icc 0 1) 0 s ∈ _; rw [hβs]; exact hγint t ht
  have hu_mem : ∀ s ∈ Icc 0 L, r₁ ≤ u s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact hu0.ge
    · rcases eq_or_lt_of_le hs.2 with rfl | hsL
      · exact hr.le.trans huL.ge
      · exact ((Metric.mem_sphericalRing_iff_norm.mp (hu_int s ⟨hs0, hsL⟩)).1).le
  have hu_lip : LipschitzOnWith 1 u (Icc 0 L) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans (by
      simpa [dist_eq_norm, sub_sub_sub_cancel_right] using
        hrect.lipschitzOnWith_naturalParameterization.dist_le_mul s₁ hs₁ s₂ hs₂)
  let Φ : ℝ → ℝ := fun r ↦ ∫ t in r₁..r, t ^ (-α)
  let g : ℝ → ℝ := fun s ↦ Φ (u s)
  have hu_ac : AbsolutelyContinuousOnInterval u 0 L :=
    (uIcc_of_le hL_pos.le ▸ hu_lip).absolutelyContinuousOnInterval
  have hg_ac : AbsolutelyContinuousOnInterval g 0 L :=
    (uIcc_of_le hL_pos.le ▸
      ((radialPrimitive_lipschitzOn hα hr₁).comp hu_lip hu_mem)).absolutelyContinuousOnInterval
  have hu_pow_int : IntervalIntegrable (fun s ↦ (u s) ^ (-α)) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc hL_pos.le
      (hu_lip.continuousOn.rpow_const fun s hs ↦ Or.inl (hr₁.trans_le (hu_mem s hs)).ne')
  have hae_le : deriv g ≤ᵐ[volume.restrict (Icc 0 L)] fun s ↦ (u s) ^ (-α) := by
    rw [← restrict_Ioo_eq_restrict_Icc, EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hu_ac.ae_differentiableAt] with s hdu hs_oo
    have hs_cc : s ∈ Icc 0 L := ⟨hs_oo.1.le, hs_oo.2.le⟩
    have hdg : HasDerivAt g ((u s) ^ (-α) * deriv u s) s :=
      (hasDerivAt_radialPrimitive hr₁ (hu_mem s hs_cc)).comp s
        (hdu (uIcc_of_le hL_pos.le ▸ hs_cc)).hasDerivAt
    have hdu_norm : ‖deriv u s‖ ≤ 1 := by
      simpa using norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs_oo.1 hs_oo.2) hu_lip
    have hdu_le : deriv u s ≤ 1 := (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hdu_norm)
    rw [hdg.deriv]
    exact (mul_le_mul_of_nonneg_left hdu_le
      (Real.rpow_nonneg (hr₁.trans_le (hu_mem s hs_cc)).le _)).trans_eq (mul_one _)
  have hint_le : I ≤ ∫ s in (0 : ℝ)..L, (u s) ^ (-α) := by
    have hsub : g L - g 0 = I := by
      dsimp [g, Φ]; rw [huL, hu0, intervalIntegral.integral_same, sub_zero]
    rw [← hsub, ← hg_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict hL_pos.le
      hg_ac.intervalIntegrable_deriv hu_pow_int hae_le
  rw [curveELIntegral_of_isRectifiableCurve hrect, ← restrict_Ioo_eq_restrict_Icc]
  have hcongr : ∫⁻ s in Ioo 0 L, (Metric.sphericalRing r₁ r₂ x₀).indicator
        (fun x ↦ ENNReal.ofReal ((I * ‖x - x₀‖ ^ α)⁻¹)) (β s) =
      ENNReal.ofReal I⁻¹ * ∫⁻ s in Ioo 0 L, ENNReal.ofReal ((u s) ^ (-α)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hus_pos : 0 < u s := hr₁.trans_le (hu_mem s ⟨hs.1.le, hs.2.le⟩)
    rw [indicator_of_mem (hu_int s hs), mul_inv, ← Real.rpow_neg hus_pos.le,
      ENNReal.ofReal_mul (inv_nonneg.mpr hI_pos.le)]
  have hu_int_on : IntegrableOn (fun s ↦ (u s) ^ (-α)) (Ioo 0 L) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL_pos.le).mp hu_pow_int).mono_set
      Ioo_subset_Ioc_self
  have hu_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 L)] fun s ↦ (u s) ^ (-α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using
      Real.rpow_nonneg (hr₁.trans_le (hu_mem s ⟨hs.1.le, hs.2.le⟩)).le _
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hu_int_on hu_nn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL_pos.le,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hI_pos.le), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hI_pos).mpr (by linarith))

private lemma radialRay_props {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Metric.IsRectifiableCurve
        (Metric.affineSubcurve (fun r : ℝ ↦ x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) r₁ r₂) ∧
      Metric.affineSubcurve (fun r : ℝ ↦ x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) r₁ r₂ ∈
        Metric.connectingCurves (Metric.sphere x₀ r₁) (Metric.sphere x₀ r₂)
          (Metric.sphericalRing r₁ r₂ x₀) ∧
      curveELIntegral ρ
        (Metric.affineSubcurve (fun r : ℝ ↦ x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) r₁ r₂) =
        ∫⁻ r in Ioo r₁ r₂, ρ (x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ x₀ + r • (ω : EuclideanSpace ℝ (Fin n))
  have hω : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hderiv : ∀ r : ℝ, HasDerivAt ψ (ω : EuclideanSpace ℝ (Fin n)) r := fun r ↦ by
    simpa [ψ, one_smul] using
      ((hasDerivAt_id r).smul_const (ω : EuclideanSpace ℝ (Fin n))).const_add x₀
  have hcont : ContinuousOn ψ (uIcc r₁ r₂) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hdiff : ∀ r ∈ uIoo r₁ r₂, DifferentiableAt ℝ ψ r := fun r _ ↦ (hderiv r).differentiableAt
  have hnorm : ∀ r : ℝ, ‖deriv ψ r‖ = 1 := fun r ↦ by rw [(hderiv r).deriv, hω]
  have hlen : (∫⁻ r in uIcc r₁ r₂, ENNReal.ofReal ‖deriv ψ r‖) < ⊤ := by
    simp [hnorm, uIcc_of_le hr.le, Real.volume_Icc]
  have hrect := isRectifiableCurve_affineSubcurve_of_differentiableOn hcont hdiff hlen
  refine ⟨hrect, ?_, ?_⟩
  · rw [Metric.mem_connectingCurves_iff]
    refine ⟨(Metric.isRectifiableCurve_iff.mp hrect).1,
      by simp [Metric.affineSubcurve_apply, mem_sphere_iff_norm, norm_smul, hω, abs_of_pos hr₁],
      by simp [Metric.affineSubcurve_apply, mem_sphere_iff_norm, norm_smul, hω,
        abs_of_pos (hr₁.trans hr)], fun t ht ↦ ?_⟩
    have hl1 : r₁ < AffineMap.lineMap r₁ r₂ t := by
      rw [AffineMap.lineMap_apply_ring']; nlinarith [ht.1]
    have hl2 : AffineMap.lineMap r₁ r₂ t < r₂ := by
      rw [AffineMap.lineMap_apply_ring']; nlinarith [ht.2]
    rw [Metric.mem_sphericalRing_iff_norm, Metric.affineSubcurve_apply, add_sub_cancel_left,
      norm_smul, hω, mul_one, Real.norm_of_nonneg (hr₁.trans hl1).le]
    exact ⟨hl1, hl2⟩
  · rw [curveELIntegral_affineSubcurve_eq_of_differentiableOn hcont hdiff hlen ρ,
      uIcc_of_le hr.le, ← restrict_Ioo_eq_restrict_Icc]
    exact setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
      rw [hnorm, ENNReal.ofReal_one, mul_one]

private lemma sphericalRing_radial_holder_p {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r in Ioo r₁ r₂, g r) ^ p ≤
      (∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (n - 1)) * g r ^ p) *
        ENNReal.ofReal ((∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1)))) ^ (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨hp, by dsimp [q]; field_simp [hp0.ne', hp1_pos.ne']; ring⟩
  let μ := (volume : Measure ℝ).restrict (Ioo r₁ r₂)
  let F : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (((n : ℝ) - 1) / p)) * g r
  let G : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (-(((n : ℝ) - 1) / p)))
  have hint_eq : ∫⁻ r in Ioo r₁ r₂, g r = ∫⁻ r, (F * G) r ∂μ :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ by
      have hr_pos : 0 < r := hr₁.trans hr_mem.1; dsimp [F, G]
      rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _),
        ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hF_meas : Measurable F := ((measurable_id.pow_const _).ennreal_ofReal).mul hg
  have hG_meas : Measurable G := (measurable_id.pow_const _).ennreal_ofReal
  have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF_meas.aemeasurable hG_meas.aemeasurable
  have hpow := ENNReal.rpow_le_rpow (le_of_eq_of_le hint_eq hmul) hp0.le
  have hexp : 1 / q * p = p - 1 := by dsimp [q]; field_simp [hp0.ne', hp1_pos.ne']
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hexp] at hpow
  have hF_int : ∫⁻ r, F r ^ p ∂μ =
      ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (n - 1)) * g r ^ p :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ by
      have hr_pos : 0 < r := hr₁.trans hr_mem.1; dsimp [F]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr_pos _),
        ← Real.rpow_mul hr_pos.le, div_mul_cancel₀ _ hp0.ne', ← hcast, Real.rpow_natCast]
  have hG_int : ∫⁻ r, G r ^ q ∂μ =
      ENNReal.ofReal (∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1)))) := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_).trans
      (lintegral_rpow_Ioo hr₁ hr)
    have hr_pos : 0 < r := hr₁.trans hr_mem.1; dsimp [G]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr_pos _), ← Real.rpow_mul hr_pos.le,
      show -(((n : ℝ) - 1) / p) * q = -((n - 1 : ℝ) / (p - 1)) by
        dsimp [q]; field_simp [hp0.ne', hp1_pos.ne']]
  rw [hF_int, hG_int, ENNReal.ofReal_rpow_of_pos (radialPowIntegral_pos hr₁ hr)] at hpow
  exact hpow

/-- Extended-real $p$-modulus of a concentric spherical ring in $\mathbb{R}^n$ ($n \ge 1$,
$p > 1$, $0 < r_1 < r_2$):
$M_p(\Gamma(S(x_0, r_1), S(x_0, r_2), R(r_1, r_2, x_0))) =
\omega_{n - 1} \left(\int_{r_1}^{r_2} r^{-(n - 1)/(p - 1)} \, dr\right)^{1 - p}$. -/
theorem conformalPModulusExt_sphericalRing {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulusExt n p (Metric.connectingCurves (Metric.sphere x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.sphericalRing r₁ r₂ x₀)) =
      ENNReal.ofReal
        (unitSphereArea n / (∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1)))) ^ (p - 1)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  set α : ℝ := (n - 1 : ℝ) / (p - 1)
  set I : ℝ := ∫ r in r₁..r₂, r ^ (-α)
  have hI_pos : 0 < I := radialPowIntegral_pos hr₁ hr
  have hIp_pos : 0 < I ^ (p - 1) := Real.rpow_pos_of_pos hI_pos _
  rw [conformalPModulusExt_def, curvePModulus_def]
  refine le_antisymm ?_ (le_sInf ?_)
  · let ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      (Metric.sphericalRing r₁ r₂ x₀).indicator (fun x ↦ ENNReal.ofReal ((I * ‖x - x₀‖ ^ α)⁻¹))
    refine (sInf_le (mem_image_of_mem _
      (sphericalRing_pAdmissible_upper hn hp x₀ hr₁ hr))).trans_eq ?_
    have hpow_ind : (fun x ↦ ρ₀ x ^ p) = (Metric.sphericalRing r₁ r₂ x₀).indicator
        (fun x ↦ ENNReal.ofReal (((I * ‖x - x₀‖ ^ α)⁻¹) ^ p)) := by
      ext x; by_cases hx : x ∈ Metric.sphericalRing r₁ r₂ x₀
      · have hx_pos : 0 < ‖x - x₀‖ := hr₁.trans (Metric.mem_sphericalRing_iff_norm.mp hx).1
        have hpos : 0 < I * ‖x - x₀‖ ^ α := mul_pos hI_pos (Real.rpow_pos_of_pos hx_pos _)
        dsimp [ρ₀]
        rw [indicator_of_mem hx, indicator_of_mem hx,
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos)]
      · dsimp [ρ₀]
        rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp_pos]
    have hΦ_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (((I * r ^ α)⁻¹) ^ p)) :=
      (((measurable_const.mul (measurable_id.pow_const α)).inv).pow_const p).ennreal_ofReal
    rw [hpow_ind, lintegral_indicator (Metric.isOpen_sphericalRing r₁ r₂ x₀).measurableSet,
      setLIntegral_sphericalRing_radial hn_pos x₀ hr₁.le r₂ hΦ_meas]
    have hrad_congr : (∫⁻ r in Ioo r₁ r₂,
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (((I * r ^ α)⁻¹) ^ p)) =
        ENNReal.ofReal ((I ^ p)⁻¹) * ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (-α)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
      have hr_pos : 0 < r := hr₁.trans hr_mem.1
      rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hI_pos.le p))]
      congr 1
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      have hexp_eq : ((n : ℝ) - 1) + -(α * p) = -α := by
        dsimp [α]; field_simp [hp1_pos.ne']; ring
      rw [Real.inv_rpow (mul_nonneg hI_pos.le (Real.rpow_nonneg hr_pos.le α)),
        Real.mul_rpow hI_pos.le (Real.rpow_nonneg hr_pos.le α), mul_inv,
        ← Real.rpow_mul hr_pos.le, ← Real.rpow_neg hr_pos.le, ← Real.rpow_natCast r (n - 1),
        hcast, mul_left_comm, ← Real.rpow_add hr_pos, hexp_eq]
    rw [hrad_congr, lintegral_rpow_Ioo hr₁ hr, ← mul_assoc,
      ← ENNReal.ofReal_mul (unitSphereArea_nonneg n),
      ← ENNReal.ofReal_mul (mul_nonneg (unitSphereArea_nonneg n)
        (inv_nonneg.mpr (Real.rpow_nonneg hI_pos.le p)))]
    congr 1
    have hIp_split : I ^ p = I ^ (p - 1) * I := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add hI_pos, Real.rpow_one]
    rw [hIp_split, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hI_pos.ne', mul_one,
      div_eq_mul_inv]
  · rintro _ ⟨ρ, hρ, rfl⟩
    rw [mem_admissibleDensities_iff] at hρ; rcases hρ with ⟨hρ_meas, hρ_adm⟩
    have hω_bound : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        1 ≤ (∫⁻ r in Ioo r₁ r₂,
            ENNReal.ofReal (r ^ (n - 1)) * ρ (x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) ^ p) *
          ENNReal.ofReal (I ^ (p - 1)) := fun ω ↦ by
      obtain ⟨hrect, hmem, hint⟩ := radialRay_props x₀ ω hr₁ hr ρ
      have hg_meas : Measurable (fun r : ℝ ↦ ρ (x₀ + r • (ω : EuclideanSpace ℝ (Fin n)))) :=
        hρ_meas.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
      exact (ENNReal.one_rpow p ▸ ENNReal.rpow_le_rpow (hint ▸ hρ_adm _ hmem hrect)
        hp_pos.le).trans (sphericalRing_radial_holder_p hn hp hr₁ hr hg_meas)
    let μS := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    have hS_int : ENNReal.ofReal (unitSphereArea n) ≤
        (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (n - 1)) *
            ρ (x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) ^ p) ∂μS) *
          ENNReal.ofReal (I ^ (p - 1)) := by
      have hu : ENNReal.ofReal (unitSphereArea n) =
          ∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (1 : ℝ≥0∞) ∂μS := by
        rw [lintegral_const, one_mul, toSphere_volume_univ_eq_unitSphereArea]
      rw [hu, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono hω_bound
    have hswap : (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (n - 1)) *
          ρ (x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) ^ p) ∂μS) =
        ∫⁻ x in Metric.sphericalRing r₁ r₂ x₀, ρ x ^ p := by
      have hjoint : Measurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
          ENNReal.ofReal (q.2 ^ (n - 1)) *
            ρ (x₀ + q.2 • (q.1 : EuclideanSpace ℝ (Fin n))) ^ p) :=
        ((measurable_snd.pow_const (n - 1)).ennreal_ofReal).mul
          ((hρ_meas.comp (continuous_const.add
            (continuous_snd.smul
              (continuous_subtype_val.comp continuous_fst))).measurable).pow_const _)
      rw [lintegral_lintegral_swap hjoint.aemeasurable,
        setLIntegral_sphericalRing_eq_lintegral_sphericalSurfaceLIntegral hn_pos x₀ hr₁.le r₂
          (hρ_meas.pow_const _)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
      rw [sphericalSurfaceLIntegral_of_pos _ x₀ (hr₁.trans hr_mem.1),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmul_le : ENNReal.ofReal (unitSphereArea n) ≤
        (∫⁻ x, ρ x ^ p) * ENNReal.ofReal (I ^ (p - 1)) :=
      (hswap ▸ hS_int).trans (mul_le_mul_left (setLIntegral_le_lintegral _ _) _)
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (unitSphereArea_nonneg n)]
    calc ENNReal.ofReal (unitSphereArea n) * ENNReal.ofReal ((I ^ (p - 1))⁻¹)
        ≤ ((∫⁻ x, ρ x ^ p) * ENNReal.ofReal (I ^ (p - 1))) *
            ENNReal.ofReal ((I ^ (p - 1))⁻¹) := mul_le_mul_left hmul_le _
      _ = ∫⁻ x, ρ x ^ p := by
          rw [mul_assoc, ← ENNReal.ofReal_mul hIp_pos.le, mul_inv_cancel₀ hIp_pos.ne',
            ENNReal.ofReal_one, mul_one]

/-- Real $p$-modulus of a concentric spherical ring in $\mathbb{R}^n$ ($n \ge 1$, $p > 1$,
$0 < r_1 < r_2$). -/
theorem conformalPModulus_sphericalRing {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulus n p (Metric.connectingCurves (Metric.sphere x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.sphericalRing r₁ r₂ x₀)) =
      unitSphereArea n / (∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1)))) ^ (p - 1) := by
  have hI_pos := radialPowIntegral_pos (n := n) (p := p) hr₁ hr
  rw [conformalPModulus_def, conformalPModulusExt_sphericalRing hn hp x₀ hr₁ hr,
    ENNReal.toReal_ofReal (div_nonneg (unitSphereArea_nonneg n) (Real.rpow_nonneg hI_pos.le _))]

private lemma one_le_of_lt {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < n) : 1 ≤ n := by
  by_contra h
  have hn0 : n = 0 := by omega
  subst hn0; simp at hpn; linarith

private lemma radialPowIntegral_of_gt {n : ℕ} (hn : 1 ≤ n) {p r₁ r₂ : ℝ} (hpn : (n : ℝ) < p)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    unitSphereArea n / (∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1)))) ^ (p - 1) =
      unitSphereArea n * ((p - n) / (p - 1)) ^ (p - 1) *
        (r₂ ^ ((p - n) / (p - 1)) - r₁ ^ ((p - n) / (p - 1))) ^ (1 - p) := by
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hpn
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  set δ : ℝ := (p - n) / (p - 1)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hpn) hp1_pos
  have hexp_add : -((n - 1 : ℝ) / (p - 1)) + 1 = δ := by
    dsimp [δ]; field_simp [hp1_pos.ne']; ring
  have hne : -((n - 1 : ℝ) / (p - 1)) ≠ -1 := fun h ↦
    hδ_pos.ne' (by rw [← hexp_add, h]; ring)
  have hint : ∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1))) = (r₂ ^ δ - r₁ ^ δ) / δ := by
    rw [integral_rpow (Or.inr ⟨hne, notMem_uIcc_of_lt hr₁ (hr₁.trans hr)⟩), hexp_add]
  have hD_pos : 0 < r₂ ^ δ - r₁ ^ δ := sub_pos.mpr (Real.rpow_lt_rpow hr₁.le hr hδ_pos)
  rw [hint, Real.div_rpow hD_pos.le hδ_pos.le, div_div_eq_mul_div, div_eq_mul_inv,
    ← Real.rpow_neg hD_pos.le, show -(p - 1) = 1 - p by ring]

private lemma radialPowIntegral_of_lt {n : ℕ} {p r₁ r₂ : ℝ} (hp1 : 1 < p) (hpn : p < n)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    unitSphereArea n / (∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1)))) ^ (p - 1) =
      unitSphereArea n * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
        (r₁ ^ (-(((n : ℝ) - p) / (p - 1))) - r₂ ^ (-(((n : ℝ) - p) / (p - 1)))) ^ (1 - p) := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  set β : ℝ := ((n : ℝ) - p) / (p - 1)
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) hp1_pos
  have hexp_add : -((n - 1 : ℝ) / (p - 1)) + 1 = -β := by
    dsimp [β]; field_simp [hp1_pos.ne']; ring
  have hne : -((n - 1 : ℝ) / (p - 1)) ≠ -1 := fun h ↦ by
    have : -β = 0 := by rw [← hexp_add, h]; ring
    linarith
  have hint : ∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1))) = (r₁ ^ (-β) - r₂ ^ (-β)) / β := by
    rw [integral_rpow (Or.inr ⟨hne, notMem_uIcc_of_lt hr₁ (hr₁.trans hr)⟩), hexp_add, div_neg,
      ← neg_div, neg_sub]
  have hD_pos : 0 < r₁ ^ (-β) - r₂ ^ (-β) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg hr₁ hr (neg_neg_iff_pos.mpr hβ_pos))
  rw [hint, Real.div_rpow hD_pos.le hβ_pos.le, div_div_eq_mul_div, div_eq_mul_inv,
    ← Real.rpow_neg hD_pos.le, show -(p - 1) = 1 - p by ring]

/-- Closed-form extended-real $p$-modulus of a concentric spherical ring for $p > n \ge 1$. -/
theorem conformalPModulusExt_sphericalRing_of_gt {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hpn : (n : ℝ) < p)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulusExt n p (Metric.connectingCurves (Metric.sphere x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.sphericalRing r₁ r₂ x₀)) =
      ENNReal.ofReal (unitSphereArea n * ((p - n) / (p - 1)) ^ (p - 1) *
        (r₂ ^ ((p - n) / (p - 1)) - r₁ ^ ((p - n) / (p - 1))) ^ (1 - p)) := by
  rw [conformalPModulusExt_sphericalRing hn (lt_of_le_of_lt (by exact_mod_cast hn) hpn) x₀ hr₁ hr,
    radialPowIntegral_of_gt hn hpn hr₁ hr]

/-- Closed-form real $p$-modulus of a concentric spherical ring for $p > n \ge 1$. -/
theorem conformalPModulus_sphericalRing_of_gt {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hpn : (n : ℝ) < p)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulus n p (Metric.connectingCurves (Metric.sphere x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.sphericalRing r₁ r₂ x₀)) =
      unitSphereArea n * ((p - n) / (p - 1)) ^ (p - 1) *
        (r₂ ^ ((p - n) / (p - 1)) - r₁ ^ ((p - n) / (p - 1))) ^ (1 - p) := by
  rw [conformalPModulus_sphericalRing hn (lt_of_le_of_lt (by exact_mod_cast hn) hpn) x₀ hr₁ hr,
    radialPowIntegral_of_gt hn hpn hr₁ hr]

/-- Closed-form extended-real $p$-modulus of a concentric spherical ring for $1 < p < n$. -/
theorem conformalPModulusExt_sphericalRing_of_lt {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulusExt n p (Metric.connectingCurves (Metric.sphere x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.sphericalRing r₁ r₂ x₀)) =
      ENNReal.ofReal (unitSphereArea n * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
        (r₁ ^ (-(((n : ℝ) - p) / (p - 1))) - r₂ ^ (-(((n : ℝ) - p) / (p - 1)))) ^ (1 - p)) := by
  rw [conformalPModulusExt_sphericalRing (one_le_of_lt hp1 hpn) hp1 x₀ hr₁ hr,
    radialPowIntegral_of_lt hp1 hpn hr₁ hr]

/-- Closed-form real $p$-modulus of a concentric spherical ring for $1 < p < n$. -/
theorem conformalPModulus_sphericalRing_of_lt {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulus n p (Metric.connectingCurves (Metric.sphere x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.sphericalRing r₁ r₂ x₀)) =
      unitSphereArea n * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
        (r₁ ^ (-(((n : ℝ) - p) / (p - 1))) - r₂ ^ (-(((n : ℝ) - p) / (p - 1)))) ^ (1 - p) := by
  rw [conformalPModulus_sphericalRing (one_le_of_lt hp1 hpn) hp1 x₀ hr₁ hr,
    radialPowIntegral_of_lt hp1 hpn hr₁ hr]

private lemma conformalPModulusExt_ballCondenser_eq_sphericalRing {n : ℕ} (hn : 1 ≤ n) (p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulusExt n p (Metric.connectingCurves (Metric.closedBall x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂)) =
      conformalPModulusExt n p (Metric.connectingCurves (Metric.sphere x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.sphericalRing r₁ r₂ x₀)) :=
  le_antisymm
    (conformalPModulusExt_le_of_minorized p
      (Metric.curveFamilyMinorized_sphericalRing_entrance hn x₀ hr₁ hr))
    (conformalPModulusExt_mono p (Metric.connectingCurves_mono Metric.sphere_subset_closedBall
      Subset.rfl (by rw [Metric.sphericalRing_eq_ball_diff_closedBall]; exact sdiff_subset)))

/-- Extended-real $p$-modulus of the ball condenser
$\Gamma(\overline{B(x_0, r_1)}, S(x_0, r_2), B(x_0, r_2))$ in $\mathbb{R}^n$ ($n \ge 1$,
$p > 1$, $0 < r_1 < r_2$). -/
theorem conformalPModulusExt_ballCondenser {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulusExt n p (Metric.connectingCurves (Metric.closedBall x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂)) =
      ENNReal.ofReal
        (unitSphereArea n / (∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1)))) ^ (p - 1)) := by
  rw [conformalPModulusExt_ballCondenser_eq_sphericalRing hn p x₀ hr₁ hr,
    conformalPModulusExt_sphericalRing hn hp x₀ hr₁ hr]

/-- Real $p$-modulus of the ball condenser ($n \ge 1$, $p > 1$, $0 < r_1 < r_2$). -/
theorem conformalPModulus_ballCondenser {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulus n p (Metric.connectingCurves (Metric.closedBall x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂)) =
      unitSphereArea n / (∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1)))) ^ (p - 1) := by
  rw [conformalPModulus_def, conformalPModulusExt_ballCondenser_eq_sphericalRing hn p x₀ hr₁ hr,
    ← conformalPModulus_def, conformalPModulus_sphericalRing hn hp x₀ hr₁ hr]

/-- Closed-form extended-real $p$-modulus of the ball condenser for $p > n \ge 1$. -/
theorem conformalPModulusExt_ballCondenser_of_gt {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hpn : (n : ℝ) < p)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulusExt n p (Metric.connectingCurves (Metric.closedBall x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂)) =
      ENNReal.ofReal (unitSphereArea n * ((p - n) / (p - 1)) ^ (p - 1) *
        (r₂ ^ ((p - n) / (p - 1)) - r₁ ^ ((p - n) / (p - 1))) ^ (1 - p)) := by
  rw [conformalPModulusExt_ballCondenser_eq_sphericalRing hn p x₀ hr₁ hr,
    conformalPModulusExt_sphericalRing_of_gt hn hpn x₀ hr₁ hr]

/-- Closed-form real $p$-modulus of the ball condenser for $p > n \ge 1$. -/
theorem conformalPModulus_ballCondenser_of_gt {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hpn : (n : ℝ) < p)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulus n p (Metric.connectingCurves (Metric.closedBall x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂)) =
      unitSphereArea n * ((p - n) / (p - 1)) ^ (p - 1) *
        (r₂ ^ ((p - n) / (p - 1)) - r₁ ^ ((p - n) / (p - 1))) ^ (1 - p) := by
  rw [conformalPModulus_def, conformalPModulusExt_ballCondenser_eq_sphericalRing hn p x₀ hr₁ hr,
    ← conformalPModulus_def, conformalPModulus_sphericalRing_of_gt hn hpn x₀ hr₁ hr]

/-- Closed-form extended-real $p$-modulus of the ball condenser for $1 < p < n$. -/
theorem conformalPModulusExt_ballCondenser_of_lt {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulusExt n p (Metric.connectingCurves (Metric.closedBall x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂)) =
      ENNReal.ofReal (unitSphereArea n * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
        (r₁ ^ (-(((n : ℝ) - p) / (p - 1))) - r₂ ^ (-(((n : ℝ) - p) / (p - 1)))) ^ (1 - p)) := by
  rw [conformalPModulusExt_ballCondenser_eq_sphericalRing (one_le_of_lt hp1 hpn) p x₀ hr₁ hr,
    conformalPModulusExt_sphericalRing_of_lt hp1 hpn x₀ hr₁ hr]

/-- Closed-form real $p$-modulus of the ball condenser for $1 < p < n$. -/
theorem conformalPModulus_ballCondenser_of_lt {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalPModulus n p (Metric.connectingCurves (Metric.closedBall x₀ r₁)
        (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂)) =
      unitSphereArea n * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
        (r₁ ^ (-(((n : ℝ) - p) / (p - 1))) - r₂ ^ (-(((n : ℝ) - p) / (p - 1)))) ^ (1 - p) := by
  rw [conformalPModulus_def,
    conformalPModulusExt_ballCondenser_eq_sphericalRing (one_le_of_lt hp1 hpn) p x₀ hr₁ hr,
    ← conformalPModulus_def, conformalPModulus_sphericalRing_of_lt hp1 hpn x₀ hr₁ hr]

/-- Extended-real $p$-modulus of the punctured ball curve family
$\Gamma(\{x_0\}, S(x_0, r_2), B(x_0, r_2))$ in $\mathbb{R}^n$ is zero whenever
$1 < p \le n$ and $r_2 > 0$. -/
theorem conformalPModulusExt_puncturedBall_of_le {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    conformalPModulusExt n p
        (Metric.connectingCurves {x₀} (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂)) = 0 := by
  have hn2 : 2 ≤ n := by
    have h1n : (1 : ℝ) < (n : ℝ) := hp1.trans_le hpn
    exact_mod_cast h1n
  rcases hpn.eq_or_lt with rfl | hlt
  · rw [← conformalModulusExt_def]
    exact conformalModulusExt_puncturedBall hn2 x₀ hr₂
  · rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    set β : ℝ := ((n : ℝ) - p) / (p - 1)
    have hβ_pos : 0 < β := div_pos (sub_pos.mpr hlt) hp1_pos
    set C : ℝ := unitSphereArea n * β ^ (p - 1)
    have hC_nn : 0 ≤ C := mul_nonneg (unitSphereArea_nonneg n) (Real.rpow_nonneg hβ_pos.le _)
    let M₀ : ℝ := max 1 ((C / (ε : ℝ)) ^ (p - 1)⁻¹)
    have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
    let A : ℝ := r₂ ^ (-β) + M₀
    have hr₂_pow_pos : 0 < r₂ ^ (-β) := Real.rpow_pos_of_pos hr₂ _
    have hA_gt : r₂ ^ (-β) < A := lt_add_of_pos_right _ hM₀_pos
    have hA_pos : 0 < A := hr₂_pow_pos.trans hA_gt
    let r₁ : ℝ := A ^ (-β⁻¹)
    have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos hA_pos _
    have hr₁_lt : r₁ < r₂ := by
      have hpow_lt := Real.rpow_lt_rpow_of_neg hr₂_pow_pos hA_gt
        (neg_neg_iff_pos.mpr (inv_pos.mpr hβ_pos))
      have hr₂_eq : (r₂ ^ (-β)) ^ (-β⁻¹) = r₂ := by
        rw [← Real.rpow_mul hr₂.le, neg_mul_neg, mul_inv_cancel₀ hβ_pos.ne', Real.rpow_one]
      simpa [r₁, hr₂_eq] using hpow_lt
    have hdiff_eq : r₁ ^ (-β) - r₂ ^ (-β) = M₀ := by
      have hr₁_eq : r₁ ^ (-β) = A := by
        dsimp [r₁]
        rw [← Real.rpow_mul hA_pos.le, neg_mul_neg, inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one]
      rw [hr₁_eq]; dsimp [A]; ring
    have hsub : Metric.connectingCurves {x₀} (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂) ⊆
        Metric.connectingCurves (Metric.closedBall x₀ r₁) (Metric.sphere x₀ r₂)
          (Metric.ball x₀ r₂) :=
      Metric.connectingCurves_mono
        (singleton_subset_iff.mpr (Metric.mem_closedBall_self hr₁_pos.le)) Subset.rfl Subset.rfl
    calc conformalPModulusExt n p
          (Metric.connectingCurves {x₀} (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂))
        ≤ conformalPModulusExt n p (Metric.connectingCurves (Metric.closedBall x₀ r₁)
            (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂)) := conformalPModulusExt_mono p hsub
      _ = ENNReal.ofReal (C * M₀ ^ (1 - p)) := by
          rw [conformalPModulusExt_ballCondenser_of_lt hp1 hlt x₀ hr₁_pos hr₁_lt, hdiff_eq]
      _ ≤ ε := by
          have hpow_ge : C / (ε : ℝ) ≤ M₀ ^ (p - 1) := by
            have hle := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hC_nn hε_pos.le) _)
              (le_max_right (1 : ℝ) ((C / (ε : ℝ)) ^ (p - 1)⁻¹)) hp1_pos.le
            rwa [← Real.rpow_mul (div_nonneg hC_nn hε_pos.le), inv_mul_cancel₀ hp1_pos.ne',
              Real.rpow_one] at hle
          have hmul_le : C * M₀ ^ (1 - p) ≤ (ε : ℝ) := by
            rw [show (1 : ℝ) - p = -(p - 1) by ring, Real.rpow_neg hM₀_pos.le, ← div_eq_mul_inv,
              div_le_iff₀ (Real.rpow_pos_of_pos hM₀_pos _)]
            linarith [(div_le_iff₀ hε_pos).mp hpow_ge]
          simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hmul_le

/-- Real $p$-modulus of the punctured ball curve family
$\Gamma(\{x_0\}, S(x_0, r_2), B(x_0, r_2))$ in $\mathbb{R}^n$ is zero whenever
$1 < p \le n$ and $r_2 > 0$. -/
theorem conformalPModulus_puncturedBall_of_le {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    conformalPModulus n p
        (Metric.connectingCurves {x₀} (Metric.sphere x₀ r₂) (Metric.ball x₀ r₂)) = 0 := by
  rw [conformalPModulus_def, conformalPModulusExt_puncturedBall_of_le hp1 hpn x₀ hr₂,
    ENNReal.toReal_zero]

end MeasureTheory
