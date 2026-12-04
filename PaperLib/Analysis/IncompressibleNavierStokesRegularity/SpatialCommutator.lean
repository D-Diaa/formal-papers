module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.VorticityCommutator

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.MollifiedPde
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Spatial Friedrichs Commutator Estimates on Open Domains in $\mathbb{R}^3$

Defines the domain-localized spatial mollifier `spatialMollifyOn` and spatial Friedrichs
commutator `spatialComm` on measurable/open sets `Ω ⊆ ℝ³`, proves rescaling and first-moment
identities for the radial mollifier kernel, establishes uniform $L^1$ commutator bounds for
$w \in W^{1,2}(\Omega)$ and $g \in L^2(\Omega)$ on compactly contained subsets (and interior
balls `euclidBall x₀ R ⊆ euclidBall x₀ R₀` with $0 < r < R_0 - R$), and proves $L^1$
commutator convergence as $r \to 0^+$ for smooth compactly supported functions.

## Main declarations

* `spatialMollifyOn`
* `spatialComm`
* `spatialKerGradBound`
* `spatialComm_eq_integral_of_closedBall_subset`
* `spatialComm_eq_integral_ball`
* `setIntegral_abs_spatialComm_le_of_compact`
* `setIntegral_abs_spatialComm_le`
* `tendsto_setIntegral_abs_spatialComm_smooth_of_compact`
* `tendsto_setIntegral_abs_spatialComm_smooth`
-/

public section

noncomputable section

namespace PaperLib.Analysis.IncompressibleNavierStokesRegularity

open IncompressibleNavierStokes
open EuclideanSpace MeasureTheory Metric Set Filter Topology ContinuousLinearMap Module
open scoped ContDiff Convolution Distributions Gradient RealInnerProductSpace Topology

/-! ### 1. Spatial kernel rescaling and first-moment identity -/

/-- Outer-to-inner radius ratio of `spatialBump`. -/
lemma spatialBump_ratio {r : ℝ} (hr : 0 < r) :
    (spatialBump hr).rOut / (spatialBump hr).rIn = 2 := by
  rw [spatialBump_rOut, spatialBump_rIn]
  field_simp [hr.ne']

/-- Scaling law relating `spatialBump hr` to the unit-scale bump `spatialBump zero_lt_one`. -/
lemma spatialBump_smul {r : ℝ} (hr : 0 < r) (u : Vec3) :
    spatialBump hr (r • u) = spatialBump zero_lt_one u := by
  rw [ContDiffBump.apply, ContDiffBump.apply, spatialBump_ratio hr,
    spatialBump_ratio zero_lt_one]
  simp only [spatialBump_rIn]
  congr 1
  simp only [sub_zero, smul_smul]
  congr 1
  field_simp [hr.ne']

/-- Integral scaling of `spatialBump hr` in dimension three. -/
lemma integral_spatialBump_eq {r : ℝ} (hr : 0 < r) :
    ∫ x : Vec3, spatialBump hr x = r ^ 3 * ∫ u : Vec3, spatialBump zero_lt_one u := by
  have heq : (fun u : Vec3 ↦ spatialBump hr (r • u)) = fun u ↦ spatialBump zero_lt_one u :=
    funext (spatialBump_smul hr)
  have hsc := Measure.integral_comp_smul (volume : Measure Vec3) (spatialBump hr) r
  rw [heq, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr 3)), smul_eq_mul] at hsc
  rw [hsc, ← mul_assoc, mul_inv_cancel₀ (pow_pos hr 3).ne', one_mul]

/-- Pointwise rescaling identity for the normalized kernel `spatialKer`. -/
lemma spatialKer_smul {r : ℝ} (hr : 0 < r) (u : Vec3) :
    spatialKer hr (r • u) = r⁻¹ ^ 3 * spatialKer zero_lt_one u := by
  change (spatialBump hr).normed (volume : Measure Vec3) (r • u) =
    r⁻¹ ^ 3 * (spatialBump zero_lt_one).normed (volume : Measure Vec3) u
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, spatialBump_smul hr,
    integral_spatialBump_eq hr, inv_pow]
  ring

/-- Derivative rescaling identity for `spatialKer`. -/
lemma fderiv_spatialKer_smul {r : ℝ} (hr : 0 < r) (u v : Vec3) :
    fderiv ℝ (spatialKer hr) (r • u) v =
      r⁻¹ ^ 4 * fderiv ℝ (spatialKer zero_lt_one) u v := by
  have heq : (fun x : Vec3 ↦ spatialKer zero_lt_one (r⁻¹ • x)) =
      fun x ↦ r ^ 3 * spatialKer hr x := by
    ext x
    have hx : x = r • (r⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    conv_rhs => rw [hx, spatialKer_smul hr (r⁻¹ • x), inv_pow]
    field_simp [hr.ne']
  have hL : HasFDerivAt (fun x : Vec3 ↦ spatialKer zero_lt_one (r⁻¹ • x))
      ((fderiv ℝ (spatialKer zero_lt_one) u).comp (r⁻¹ • ContinuousLinearMap.id ℝ Vec3))
      (r • u) := by
    have hru : r⁻¹ • (r • u) = u := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hd := ((contDiff_spatialKer zero_lt_one).differentiable (by simp)
      (r⁻¹ • (r • u))).hasFDerivAt
    have hsm : HasFDerivAt (fun x : Vec3 ↦ r⁻¹ • x)
        (r⁻¹ • ContinuousLinearMap.id ℝ Vec3) (r • u) :=
      (hasFDerivAt_id (r • u)).const_smul r⁻¹
    have hL' := hd.comp (r • u) hsm
    rw [hru] at hL'
    exact hL'
  have hR : HasFDerivAt (fun x : Vec3 ↦ r ^ 3 * spatialKer hr x)
      (r ^ 3 • fderiv ℝ (spatialKer hr) (r • u)) (r • u) :=
    ((contDiff_spatialKer hr).differentiable (by simp) (r • u)).hasFDerivAt.const_mul (r ^ 3)
  rw [heq] at hL
  have hfd := congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L v) (hL.unique hR)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_smul] at hfd
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
  calc fderiv ℝ (spatialKer hr) (r • u) v
      = r⁻¹ ^ 3 * (r ^ 3 * fderiv ℝ (spatialKer hr) (r • u) v) := by
          rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ hr3, one_mul]
    _ = r⁻¹ ^ 3 * (r⁻¹ * fderiv ℝ (spatialKer zero_lt_one) u v) := by rw [← hfd]
    _ = r⁻¹ ^ 4 * fderiv ℝ (spatialKer zero_lt_one) u v := by ring

/-- The derivative of `spatialKer hr` vanishes strictly outside the closed ball of radius `r`. -/
lemma fderiv_spatialKer_eq_zero_of_lt {r : ℝ} (hr : 0 < r) {v : Vec3} (hv : r < ‖v‖)
    (w : Vec3) :
    fderiv ℝ (spatialKer hr) v w = 0 := by
  have hopen : IsOpen (closedBall (0 : Vec3) r)ᶜ := isClosed_closedBall.isOpen_compl
  have hv_mem : v ∈ (closedBall (0 : Vec3) r)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hv
  have h0 : spatialKer hr =ᶠ[𝓝 v] 0 := by
    filter_upwards [hopen.mem_nhds hv_mem] with y hy
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
    exact spatialKer_eq_zero_of_le hr hy.le
  simp [h0.fderiv_eq]

/-- First-moment integration-by-parts identity for the unit spatial mollifier kernel:
`∫ u, ∂_j η₁(u) (-u_k) du = δ_{jk}`. -/
lemma integral_fderiv_spatialKer_mul_coord (j k : Fin 3) :
    ∫ u : Vec3, fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u k) =
      if j = k then 1 else 0 := by
  let g : Vec3 → ℝ := fun u ↦ spatialKer zero_lt_one u * (-u k)
  have hg_cd : ContDiff ℝ 1 g :=
    ((contDiff_spatialKer zero_lt_one).of_le (by simp)).mul
      (((proj k : Vec3 →L[ℝ] ℝ).contDiff).neg)
  have hg_cs : HasCompactSupport g := (hasCompactSupport_spatialKer zero_lt_one).mul_right
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (μ := volume) hg_cd hg_cs (single j 1)
  have hfd (u : Vec3) : fderiv ℝ g u (single j 1) =
      fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u k) -
        spatialKer zero_lt_one u * (if j = k then 1 else 0) := by
    have h1 := ((contDiff_spatialKer zero_lt_one).differentiable (by simp) u).hasFDerivAt
    have h2 : HasFDerivAt (fun x : Vec3 ↦ -x k) (-(proj k : Vec3 →L[ℝ] ℝ)) u :=
      (proj k : Vec3 →L[ℝ] ℝ).hasFDerivAt.neg
    change (fderiv ℝ ((spatialKer zero_lt_one) * (fun x : Vec3 ↦ -x k)) u) (single j 1) = _
    rw [(h1.mul h2).fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [mul_comm]; ring
    · simp [hjk, mul_comm]
  have hint1 : Integrable (fun u : Vec3 ↦
      fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u k)) volume := by
    have hc : Continuous (fun u : Vec3 ↦
        fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u k)) :=
      (((contDiff_spatialKer zero_lt_one).fderiv_right (m := 1) (by simp)).clm_apply
        contDiff_const).continuous.mul ((proj k : Vec3 →L[ℝ] ℝ).continuous.neg)
    exact hc.integrable_of_hasCompactSupport
      ((hasCompactSupport_fderiv_apply (hasCompactSupport_spatialKer zero_lt_one)
        (single j 1)).mul_right)
  have hint2 : Integrable (fun u : Vec3 ↦
      spatialKer zero_lt_one u * (if j = k then (1 : ℝ) else 0)) volume :=
    ((contDiff_spatialKer zero_lt_one).continuous.mul
      continuous_const).integrable_of_hasCompactSupport
      ((hasCompactSupport_spatialKer zero_lt_one).mul_right)
  simp_rw [hfd] at h0
  rw [integral_sub hint1 hint2, integral_mul_const, integral_spatialKer zero_lt_one, one_mul] at h0
  linarith

/-! ### 2. Domain spatial mollifier, Friedrichs commutator, and uniform `L¹` bound -/

/-- Spatial mollification on a subset `Ω ⊆ ℝ³` extended by zero outside `Ω`:
`η_r ⋆ (1_Ω f)`. -/
@[expose]
def spatialMollifyOn (Ω : Set Vec3) {r : ℝ} (hr : 0 < r) (f : Vec3 → ℝ) : Vec3 → ℝ :=
  spatialKer hr ⋆[lsmul ℝ ℝ, volume] (Ω.indicator f)

/-- Unfolding lemma for `spatialMollifyOn`. -/
lemma spatialMollifyOn_def (Ω : Set Vec3) {r : ℝ} (hr : 0 < r) (f : Vec3 → ℝ) :
    spatialMollifyOn Ω hr f = spatialKer hr ⋆[lsmul ℝ ℝ, volume] (Ω.indicator f) := rfl

/-- Integral representation of `spatialMollifyOn Ω hr f`. -/
lemma spatialMollifyOn_eq_integral {Ω : Set Vec3} (hΩ : MeasurableSet Ω) {r : ℝ} (hr : 0 < r)
    (f : Vec3 → ℝ) (x : Vec3) :
    spatialMollifyOn Ω hr f x = ∫ y in Ω, spatialKer hr (x - y) * f y := by
  rw [spatialMollifyOn_def, ← convolution_flip, convolution_def]
  simp_rw [ContinuousLinearMap.flip_apply, lsmul_apply, smul_eq_mul]
  rw [← integral_indicator hΩ]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Ω <;> simp [hy]

/-- `spatialMollifyOn Ω hr f` is `C^∞` whenever `1_Ω f` is locally integrable. -/
lemma contDiff_spatialMollifyOn {Ω : Set Vec3} {r : ℝ} (hr : 0 < r) {f : Vec3 → ℝ}
    (hf : LocallyIntegrable (Ω.indicator f) volume) :
    ContDiff ℝ ∞ (spatialMollifyOn Ω hr f) :=
  (hasCompactSupport_spatialKer hr).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_spatialKer hr) hf

/-- Directional derivative formula for `spatialMollifyOn Ω hr f`. -/
lemma fderiv_spatialMollifyOn_apply {Ω : Set Vec3} (hΩ : MeasurableSet Ω) {r : ℝ} (hr : 0 < r)
    {f : Vec3 → ℝ} (hf : LocallyIntegrable (Ω.indicator f) volume) (x v : Vec3) :
    fderiv ℝ (spatialMollifyOn Ω hr f) x v =
      ∫ y in Ω, -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y v * f y := by
  rw [spatialMollifyOn_def, ← convolution_flip,
    (hasCompactSupport_spatialKer hr).fderiv_convolution_right_apply
      (lsmul ℝ ℝ).flip hf ((contDiff_spatialKer hr).of_le (by simp)) x v, convolution_def]
  simp_rw [ContinuousLinearMap.flip_apply, lsmul_apply, smul_eq_mul]
  rw [← integral_indicator hΩ]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Ω
  · simp only [hy, indicator_of_mem]
    have h1 := ((contDiff_spatialKer hr).differentiable (by simp) (x - y)).hasFDerivAt
    have h2 : HasFDerivAt (fun y' : Vec3 ↦ x - y') (-ContinuousLinearMap.id ℝ Vec3) y :=
      (hasFDerivAt_id y).const_sub x
    rw [show (fun y' ↦ spatialKer hr (x - y')) = (spatialKer hr) ∘ (fun y' ↦ x - y') from rfl,
      (h1.comp y h2).fderiv]
    simp
  · simp [hy]

/-- Spatial Friedrichs commutator on `Ω ⊆ ℝ³`:
`∂_j (η_r ⋆ (1_Ω w g)) - w ∂_j (η_r ⋆ (1_Ω g))`. -/
@[expose]
def spatialComm (Ω : Set Vec3) {r : ℝ} (hr : 0 < r) (j : Fin 3) (w g : Vec3 → ℝ)
    (x : Vec3) : ℝ :=
  fderiv ℝ (spatialMollifyOn Ω hr (fun y ↦ w y * g y)) x (single j 1) -
    w x * fderiv ℝ (spatialMollifyOn Ω hr g) x (single j 1)

/-- Unfolding lemma for `spatialComm`. -/
lemma spatialComm_def (Ω : Set Vec3) {r : ℝ} (hr : 0 < r) (j : Fin 3) (w g : Vec3 → ℝ)
    (x : Vec3) :
    spatialComm Ω hr j w g x =
      fderiv ℝ (spatialMollifyOn Ω hr (fun y ↦ w y * g y)) x (single j 1) -
        w x * fderiv ℝ (spatialMollifyOn Ω hr g) x (single j 1) := rfl

@[simp]
lemma spatialComm_zero_left (Ω : Set Vec3) {r : ℝ} (hr : 0 < r) (j : Fin 3) (g : Vec3 → ℝ)
    (x : Vec3) :
    spatialComm Ω hr j 0 g x = 0 := by
  have h0 : spatialMollifyOn Ω hr (fun _ ↦ (0 : ℝ)) = 0 := by
    ext y
    rw [spatialMollifyOn_def, convolution_def]
    simp
  simp [spatialComm_def, h0]

private lemma spatialMollifyOn_congr_ae {Ω : Set Vec3} (hΩ : MeasurableSet Ω)
    {r : ℝ} (hr : 0 < r) {f₁ f₂ : Vec3 → ℝ} (hf : f₁ =ᵐ[volume.restrict Ω] f₂) :
    spatialMollifyOn Ω hr f₁ = spatialMollifyOn Ω hr f₂ := by
  ext x
  rw [spatialMollifyOn_eq_integral hΩ hr, spatialMollifyOn_eq_integral hΩ hr]
  exact integral_congr_ae (hf.mono fun y hy ↦ by simp [hy])

private lemma integrableOn_neg_fderiv_spatialKer_mul {Ω : Set Vec3} (hΩ : MeasurableSet Ω)
    {r : ℝ} (hr : 0 < r) (j : Fin 3) (x : Vec3)
    {h : Vec3 → ℝ} (hh : LocallyIntegrable (Ω.indicator h) volume) :
    IntegrableOn (fun y ↦ -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) * h y)
      Ω volume := by
  have hc_ker : Continuous (fun y ↦ fderiv ℝ (spatialKer hr) (x - y) (single j 1)) :=
    (((contDiff_spatialKer hr).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const).continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨C, hC⟩ := (hasCompactSupport_fderiv_apply (hasCompactSupport_spatialKer hr)
    (single j 1)).exists_bound_of_continuous
    (((contDiff_spatialKer hr).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const).continuous
  have hint_cb : IntegrableOn (Ω.indicator h) (closedBall x r) volume :=
    hh.integrableOn_isCompact (isCompact_closedBall x r)
  have hint_prod_cb : IntegrableOn
      (fun y ↦ fderiv ℝ (spatialKer hr) (x - y) (single j 1) * Ω.indicator h y)
      (closedBall x r) volume := by
    refine (hint_cb.norm.const_mul C).mono' ?_ ?_
    · exact (hc_ker.aestronglyMeasurable (μ := volume.restrict (closedBall x r))).mul
        hint_cb.aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC (x - y))
        (abs_nonneg _)
  have hint_all : Integrable
      (fun y ↦ fderiv ℝ (spatialKer hr) (x - y) (single j 1) * Ω.indicator h y) volume := by
    have heq_ind :
        (fun y ↦ fderiv ℝ (spatialKer hr) (x - y) (single j 1) * Ω.indicator h y) =
          (closedBall x r).indicator
            (fun y ↦ fderiv ℝ (spatialKer hr) (x - y) (single j 1) * Ω.indicator h y) := by
      ext y
      by_cases hy : y ∈ closedBall x r
      · simp [hy]
      · rw [indicator_of_notMem hy]
        rw [mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at hy
        rw [fderiv_spatialKer_eq_zero_of_lt hr hy (single j 1), zero_mul]
    rw [heq_ind, integrable_indicator_iff measurableSet_closedBall]
    exact hint_prod_cb
  refine hint_all.integrableOn.congr_fun (fun y hy ↦ ?_) hΩ
  dsimp only
  rw [indicator_of_mem hy, neg_fderiv_spatialKer_sub hr x y (single j 1)]

private lemma integral_fderiv_spatialKer_unit_eq_ball (j : Fin 3) (H : Vec3 → ℝ) :
    ∫ u : Vec3, fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * H u =
      ∫ u in ball (0 : Vec3) 1, fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * H u := by
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae ?_
  have hsphere : ∀ᵐ u ∂volume, u ∉ sphere (0 : Vec3) 1 := by
    rw [ae_iff]
    have hset : {a : Vec3 | ¬a ∉ sphere (0 : Vec3) 1} = sphere (0 : Vec3) 1 := by ext a; simp
    rw [hset]
    exact Measure.addHaar_sphere volume (0 : Vec3) 1
  filter_upwards [hsphere] with u hu
  by_cases hub : u ∈ ball (0 : Vec3) 1
  · rw [indicator_of_mem hub]
  · rw [indicator_of_notMem hub]
    have h1 : 1 < ‖u‖ := by
      have hge : 1 ≤ ‖u‖ := by simpa [mem_ball_zero_iff, not_lt] using hub
      have hne : ‖u‖ ≠ 1 := by simpa [mem_sphere_zero_iff_norm] using hu
      exact lt_of_le_of_ne hge hne.symm
    rw [fderiv_spatialKer_eq_zero_of_lt zero_lt_one h1 (single j 1), zero_mul]

/-- Rescaled integral formula for `spatialComm Ω hr j w g x` whenever `closedBall x r ⊆ Ω`. -/
lemma spatialComm_eq_integral_of_closedBall_subset {Ω : Set Vec3} (hΩ : MeasurableSet Ω)
    {r : ℝ} (hr : 0 < r) (j : Fin 3) {w g : Vec3 → ℝ}
    (hg : LocallyIntegrable (Ω.indicator g) volume)
    (hwg : LocallyIntegrable (Ω.indicator (fun y ↦ w y * g y)) volume)
    {x : Vec3} (hx : closedBall x r ⊆ Ω) :
    spatialComm Ω hr j w g x =
      ∫ u in ball (0 : Vec3) 1,
        fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
          (r⁻¹ * (w (x - r • u) - w x)) * g (x - r • u) := by
  rw [spatialComm_def, fderiv_spatialMollifyOn_apply hΩ hr hwg x (single j 1),
    fderiv_spatialMollifyOn_apply hΩ hr hg x (single j 1), ← integral_const_mul]
  have hint1 : IntegrableOn (fun y ↦
      -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) * (w y * g y)) Ω volume :=
    integrableOn_neg_fderiv_spatialKer_mul hΩ hr j x hwg
  have hint2 : IntegrableOn (fun y ↦ w x * (-fderiv ℝ (fun y' ↦ spatialKer hr (x - y'))
      y (single j 1) * g y)) Ω volume := by
    have hmul := (integrableOn_neg_fderiv_spatialKer_mul hΩ hr j x hg).const_mul (w x)
    exact IntegrableOn.congr_fun hmul (fun _ _ ↦ rfl) hΩ
  have hsub_ind :
      ∫ y in Ω,
        (-fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) * (w y * g y) -
          w x * (-fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) * g y)) =
      ∫ y : Vec3,
        fderiv ℝ (spatialKer hr) (x - y) (single j 1) * (w y - w x) * g y := by
    rw [← integral_indicator hΩ]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy, neg_fderiv_spatialKer_sub hr x y (single j 1)]
      ring
    · rw [indicator_of_notMem hy]
      have hxy : r < ‖x - y‖ := by
        have hy_not_cb : y ∉ closedBall x r := fun hyc ↦ hy (hx hyc)
        rw [mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at hy_not_cb
        exact hy_not_cb
      dsimp only
      rw [fderiv_spatialKer_eq_zero_of_lt hr hxy (single j 1), zero_mul, zero_mul]
  rw [← integral_sub hint1 hint2, hsub_ind]
  have hsub_var :
      (∫ y : Vec3, fderiv ℝ (spatialKer hr) (x - y) (single j 1) * (w y - w x) * g y) =
      ∫ v : Vec3, fderiv ℝ (spatialKer hr) v (single j 1) * (w (x - v) - w x) * g (x - v) := by
    have h := integral_sub_left_eq_self (fun v ↦
      fderiv ℝ (spatialKer hr) v (single j 1) * (w (x - v) - w x) * g (x - v)) volume x
    simpa only [sub_sub_cancel] using h
  have hsmul_var :
      (∫ v : Vec3, fderiv ℝ (spatialKer hr) v (single j 1) * (w (x - v) - w x) * g (x - v)) =
      r ^ 3 * ∫ u : Vec3, fderiv ℝ (spatialKer hr) (r • u) (single j 1) *
        (w (x - r • u) - w x) * g (x - r • u) := by
    have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure Vec3)
      (fun v ↦ fderiv ℝ (spatialKer hr) v (single j 1) * (w (x - v) - w x) * g (x - v)) r
      (hR := hr.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsc
    rw [hsc, ← mul_assoc, mul_inv_cancel₀ (pow_pos hr 3).ne', one_mul]
  have hrew :
      (r ^ 3 * ∫ u : Vec3, fderiv ℝ (spatialKer hr) (r • u) (single j 1) *
        (w (x - r • u) - w x) * g (x - r • u)) =
      ∫ u : Vec3, fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
        ((r⁻¹ * (w (x - r • u) - w x)) * g (x - r • u)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [fderiv_spatialKer_smul hr u (single j 1)]
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp [hr_ne]
  rw [hsub_var, hsmul_var, hrew]
  simpa only [mul_assoc] using
    integral_fderiv_spatialKer_unit_eq_ball j (fun u ↦ r⁻¹ * (w (x - r • u) - w x) * g (x - r • u))

/-- Rescaled integral representation of `spatialComm (euclidBall x₀ R₀) hr j w g x` on an
interior ball `euclidBall x₀ R` for `0 < r < R₀ - R`. -/
lemma spatialComm_eq_integral_ball {x₀ : Vec3} {R₀ R r : ℝ} (hr : 0 < r) (hrR : r < R₀ - R)
    (j : Fin 3) {w g : Vec3 → ℝ}
    (hg : IntegrableOn g (euclidBall x₀ R₀) volume)
    (hwg : IntegrableOn (fun y ↦ w y * g y) (euclidBall x₀ R₀) volume)
    {x : Vec3} (hx : x ∈ euclidBall x₀ R) :
    spatialComm (euclidBall x₀ R₀) hr j w g x =
      ∫ u in ball (0 : Vec3) 1,
        fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
          (r⁻¹ * (w (x - r • u) - w x)) * g (x - r • u) := by
  have hm : MeasurableSet (euclidBall x₀ R₀) := (isOpen_euclidBall x₀ R₀).measurableSet
  refine spatialComm_eq_integral_of_closedBall_subset hm hr j
    (hg.integrable_indicator hm).locallyIntegrable
    (hwg.integrable_indicator hm).locallyIntegrable ?_
  intro y hy
  rw [euclidBall_def, mem_ball] at hx ⊢
  rw [mem_closedBall] at hy
  linarith [dist_triangle y x x₀]

/-- Canonical supremum norm bound `sup_u ‖D η₁(u)‖` on the gradient of `spatialKer zero_lt_one`. -/
def spatialKerGradBound : ℝ :=
  ⨆ u : Vec3, ‖fderiv ℝ (spatialKer zero_lt_one) u‖

private lemma bddAbove_range_norm_fderiv_spatialKer_one :
    BddAbove (Set.range fun u : Vec3 ↦ ‖fderiv ℝ (spatialKer zero_lt_one) u‖) := by
  obtain ⟨C, hC⟩ :=
    (hasCompactSupport_spatialKer zero_lt_one).fderiv ℝ |>.exists_bound_of_continuous
      (((contDiff_spatialKer zero_lt_one).fderiv_right (m := 1) (by simp)).continuous)
  refine ⟨C, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hC u

/-- Nonnegativity of `spatialKerGradBound`. -/
lemma spatialKerGradBound_nonneg : 0 ≤ spatialKerGradBound :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Uniform pointwise bound on coordinate derivatives of `spatialKer zero_lt_one`. -/
lemma norm_fderiv_spatialKer_one_le (u : Vec3) (j : Fin 3) :
    |fderiv ℝ (spatialKer zero_lt_one) u (single j 1)| ≤ spatialKerGradBound := by
  have hs : ‖single j (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]
  have hle : ‖fderiv ℝ (spatialKer zero_lt_one) u‖ ≤ spatialKerGradBound :=
    le_ciSup bddAbove_range_norm_fderiv_spatialKer_one u
  calc |fderiv ℝ (spatialKer zero_lt_one) u (single j 1)|
      = ‖fderiv ℝ (spatialKer zero_lt_one) u (single j 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (spatialKer zero_lt_one) u‖ * ‖single j (1 : ℝ)‖ := le_opNorm _ _
    _ ≤ spatialKerGradBound * 1 :=
        mul_le_mul hle hs (norm_nonneg _) spatialKerGradBound_nonneg
    _ = spatialKerGradBound := mul_one _

/-- Uniform $L^1(U)$ Friedrichs commutator estimate on an open set `Ω` for $w \in W^{1,2}(\Omega)$
and $g \in L^2(\Omega)$ whenever `U ⊆ K` with `K` compact and `closedBall x r ⊆ Ω` for all
`x ∈ K`. -/
theorem setIntegral_abs_spatialComm_le_of_compact {Ω U K : Set Vec3}
    (hΩ : IsOpen Ω) (hU : MeasurableSet U) (hK : IsCompact K) (hUK : U ⊆ K)
    {r : ℝ} (hr : 0 < r) (hKΩ : ∀ x ∈ K, closedBall x r ⊆ Ω)
    (j : Fin 3) (w : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2)
    {g : Vec3 → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    ∫ x in U, |spatialComm Ω hr j (TauCeti.W1p.value w) g x| ≤
      volume.real (ball (0 : Vec3) 1) * spatialKerGradBound *
        ‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖ := by
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  have hU_sub_Ω : U ⊆ Ω := hUK.trans fun x hx ↦ hKΩ x hx (mem_closedBall_self hr.le)
  have hw_lp : MemLp (TauCeti.W1p.value w : Vec3 → ℝ) 2 (volume.restrict Ω) :=
    (Lp.memLp (TauCeti.W1p.value w)).mono_measure (by simp)
  have hwg_int : IntegrableOn (fun y ↦ TauCeti.W1p.value w y * g y) Ω volume :=
    hw_lp.integrable_mul hg
  let w' : Vec3 → ℝ := hw_lp.aestronglyMeasurable.mk (TauCeti.W1p.value w : Vec3 → ℝ)
  let g' : Vec3 → ℝ := hg.aestronglyMeasurable.mk g
  have hww' : (TauCeti.W1p.value w : Vec3 → ℝ) =ᵐ[volume.restrict Ω] w' :=
    hw_lp.aestronglyMeasurable.ae_eq_mk
  have hgg' : g =ᵐ[volume.restrict Ω] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hwm : StronglyMeasurable w' := hw_lp.aestronglyMeasurable.stronglyMeasurable_mk
  have hgm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hball_sub_Ω : ∀ u ∈ ball (0 : Vec3) 1, ∀ x ∈ U, x - r • u ∈ Ω :=
      fun u hu x hx ↦ by
    refine hKΩ x (hUK hx) ?_
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_ball_zero_iff.mp hu).le
  have hdiff_sub (u : Vec3) (hu : u ∈ ball (0 : Vec3) 1) :
      IntegrableOn (fun x ↦ |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)|) U volume ∧
      ∫ x in U, |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| ≤
        ‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖ := by
    have hmp : MeasurePreserving (fun x : Vec3 ↦ x - r • u) volume volume :=
      measurePreserving_sub_right volume (r • u)
    have hae_x : ∀ᵐ x ∂volume.restrict U, w' x = TauCeti.W1p.value w x :=
      ae_restrict_of_ae_restrict_of_subset hU_sub_Ω hww'.symm
    have hae_xu : ∀ᵐ x ∂volume.restrict U,
        w' (x - r • u) = TauCeti.W1p.value w (x - r • u) := by
      rw [ae_restrict_iff' hU]
      have h' := hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' hΩ_meas).mp hww'.symm)
      filter_upwards [h'] with x hx hxU
      exact hx (hball_sub_Ω u hu x hxU)
    have hshift_eq : (fun x ↦ |r⁻¹ * (w' (x - r • u) - w' x)|) =ᵐ[volume.restrict U]
        fun x ↦ |r⁻¹ * (TauCeti.W1p.value w (x + r • (-u)) - TauCeti.W1p.value w x)| := by
      filter_upwards [hae_x, hae_xu] with x hx1 hx2
      simp only [smul_neg, ← sub_eq_add_neg, hx1, hx2]
    have hg_shift_eq : (fun x ↦ |g' (x - r • u)|) =ᵐ[volume.restrict U]
        fun x ↦ |g (x - r • u)| := by
      have h' := hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' hΩ_meas).mp hgg'.symm)
      change ∀ᵐ x ∂volume.restrict U, |g' (x - r • u)| = |g (x - r • u)|
      rw [ae_restrict_iff' hU]
      filter_upwards [h'] with x hx hxU
      rw [hx (hball_sub_Ω u hu x hxU)]
    have hw_ind : MemLp (Ω.indicator (TauCeti.W1p.value w : Vec3 → ℝ)) 2 volume :=
      (memLp_indicator_iff_restrict hΩ_meas.nullMeasurableSet).mpr hw_lp
    have hw_sh : MemLp (fun x ↦ TauCeti.W1p.value w (x - r • u)) 2 (volume.restrict U) := by
      refine ((hw_ind.comp_measurePreserving hmp).restrict U).ae_eq ?_
      change ∀ᵐ x ∂volume.restrict U,
        Ω.indicator (TauCeti.W1p.value w : Vec3 → ℝ) (x - r • u) =
          TauCeti.W1p.value w (x - r • u)
      rw [ae_restrict_iff' hU]
      exact Eventually.of_forall fun x hxU ↦ indicator_of_mem (hball_sub_Ω u hu x hxU) _
    have hw_loc : MemLp (TauCeti.W1p.value w : Vec3 → ℝ) 2 (volume.restrict U) :=
      hw_lp.mono_measure (Measure.restrict_mono hU_sub_Ω le_rfl)
    have h1_mem : MemLp (fun x ↦ |r⁻¹ * (w' (x - r • u) - w' x)|) (ENNReal.ofReal 2)
        (volume.restrict U) := by
      have hm2 : MemLp (fun x ↦ |r⁻¹ * (TauCeti.W1p.value w (x + r • (-u)) -
          TauCeti.W1p.value w x)|) 2 (volume.restrict U) := by
        have hw_sh' : MemLp (fun x ↦ TauCeti.W1p.value w (x + r • (-u))) 2
            (volume.restrict U) :=
          hw_sh.ae_eq (Eventually.of_forall fun x ↦ by simp only [smul_neg, ← sub_eq_add_neg])
        have htmp := ((hw_sh'.sub hw_loc).const_mul r⁻¹).norm
        exact htmp.ae_eq (Eventually.of_forall fun x ↦ by
          simp only [Pi.sub_apply, Real.norm_eq_abs])
      simpa only [ENNReal.ofReal_ofNat] using hm2.ae_eq hshift_eq.symm
    have hg_ind : MemLp (Ω.indicator g) 2 volume :=
      (memLp_indicator_iff_restrict hΩ_meas.nullMeasurableSet).mpr hg
    have hg_sh : MemLp (fun x ↦ Ω.indicator g (x - r • u)) 2 (volume.restrict U) :=
      (hg_ind.comp_measurePreserving hmp).restrict U
    have hg_sh2 : MemLp (fun x ↦ |g (x - r • u)|) 2 (volume.restrict U) := by
      have hae : (fun x ↦ Ω.indicator g (x - r • u)) =ᵐ[volume.restrict U]
          fun x ↦ g (x - r • u) := by
        change ∀ᵐ x ∂volume.restrict U, Ω.indicator g (x - r • u) = g (x - r • u)
        rw [ae_restrict_iff' hU]
        exact Eventually.of_forall fun x hxU ↦ indicator_of_mem (hball_sub_Ω u hu x hxU) _
      simpa only [Real.norm_eq_abs] using (hg_sh.ae_eq hae).norm
    have h2_mem : MemLp (fun x ↦ |g' (x - r • u)|) (ENNReal.ofReal 2) (volume.restrict U) := by
      simpa only [ENNReal.ofReal_ofNat] using hg_sh2.ae_eq hg_shift_eq.symm
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict U)
      Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) h1_mem h2_mem
    have hdq : eLpNorm (fun x ↦ r⁻¹ * (TauCeti.W1p.value w (x + r • (-u)) -
        TauCeti.W1p.value w x)) 2 (volume.restrict K) ≤
        eLpNorm (fun x ↦ ⟪-u, TauCeti.W1p.gradient w x⟫) 2 (volume.restrict Ω) := by
      have hKT : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, x + s • r • (-u) ∈ Ω := fun x hx s hs ↦ by
        refine hKΩ x hx ?_
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, norm_neg,
          Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hr.le]
        have hu1 : ‖u‖ ≤ 1 := (mem_ball_zero_iff.mp hu).le
        calc s * (r * ‖u‖)
            ≤ 1 * (r * 1) := mul_le_mul hs.2 (mul_le_mul_of_nonneg_left hu1 hr.le)
              (mul_nonneg hr.le (norm_nonneg u)) zero_le_one
          _ = r := by ring
      exact TauCeti.W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le ENNReal.ofNat_ne_top w (-u) r
        hK (subset_refl Ω) hKT
    have hgrad_le :
        eLpNorm (fun x ↦ ⟪-u, TauCeti.W1p.gradient w x⟫) 2 (volume.restrict Ω) ≤
        eLpNorm (TauCeti.W1p.gradient w : Vec3 → Vec3) 2 (volume.restrict Ω) := by
      refine eLpNorm_mono_ae
        (aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable _)) ?_
      filter_upwards with x
      have hu1 : ‖-u‖ ≤ 1 := by
        rw [norm_neg]; exact (mem_ball_zero_iff.mp hu).le
      calc ‖⟪-u, TauCeti.W1p.gradient w x⟫‖
          ≤ ‖-u‖ * ‖TauCeti.W1p.gradient w x‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖TauCeti.W1p.gradient w x‖ :=
            mul_le_mul_of_nonneg_right hu1 (norm_nonneg _)
        _ = ‖TauCeti.W1p.gradient w x‖ := one_mul _
    have h1_eLp :
        eLpNorm (fun x ↦ |r⁻¹ * (w' (x - r • u) - w' x)|) 2 (volume.restrict U) ≤
        eLpNorm (TauCeti.W1p.gradient w : Vec3 → Vec3) 2 (volume.restrict Ω) := by
      have haes : AEStronglyMeasurable (fun x ↦ r⁻¹ * (TauCeti.W1p.value w (x + r • (-u)) -
          TauCeti.W1p.value w x)) (volume.restrict U) :=
        aestronglyMeasurable_const.mul
          ((hw_sh.aestronglyMeasurable.congr (Eventually.of_forall fun x ↦ by
            simp only [smul_neg, ← sub_eq_add_neg])).sub hw_loc.aestronglyMeasurable)
      have h_eq : eLpNorm (fun x ↦ |r⁻¹ * (w' (x - r • u) - w' x)|) 2 (volume.restrict U) =
          eLpNorm (fun x ↦ r⁻¹ * (TauCeti.W1p.value w (x + r • (-u)) -
            TauCeti.W1p.value w x)) 2 (volume.restrict U) := by
        rw [← eLpNorm_norm _ haes]
        refine eLpNorm_congr_ae ?_
        filter_upwards [hshift_eq] with x hx
        rw [hx, Real.norm_eq_abs]
      rw [h_eq]
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono hUK le_rfl)).trans
        (hdq.trans hgrad_le)
    have h1_rpow :
        (∫ x in U, |r⁻¹ * (w' (x - r • u) - w' x)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ‖TauCeti.W1p.gradient w‖ := by
      have hto : (eLpNorm (fun x ↦ |r⁻¹ * (w' (x - r • u) - w' x)|) 2
          (volume.restrict U)).toReal ≤ ‖TauCeti.W1p.gradient w‖ := by
        have h1' := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1_eLp
        have hgn : (eLpNorm (TauCeti.W1p.gradient w : Vec3 → Vec3) 2
            (volume.restrict Ω)).toReal = ‖TauCeti.W1p.gradient w‖ := by
          simp [Lp.norm_def]
        exact h1'.trans_eq hgn
      have heq_rpow :
          (∫ x in U, |r⁻¹ * (w' (x - r • u) - w' x)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
          (eLpNorm (fun x ↦ |r⁻¹ * (w' (x - r • u) - w' x)|) 2
            (volume.restrict U)).toReal := by
        have h1' :
            MemLp (fun x ↦ |r⁻¹ * (w' (x - r • u) - w' x)|) 2 (volume.restrict U) := by
          simpa using h1_mem
        rw [h1'.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by positivity)]
        simp [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      rwa [heq_rpow]
    have h2_eLp : eLpNorm (fun x ↦ |g' (x - r • u)|) 2 (volume.restrict U) ≤
        eLpNorm (Ω.indicator g) 2 volume := by
      have h_eq : eLpNorm (fun x ↦ |g' (x - r • u)|) 2 (volume.restrict U) =
          eLpNorm (fun x ↦ Ω.indicator g (x - r • u)) 2 (volume.restrict U) := by
        rw [← eLpNorm_norm _ hg_sh.aestronglyMeasurable]
        refine eLpNorm_congr_ae ?_
        filter_upwards [hg_shift_eq, ae_restrict_mem hU] with x hx hxU
        rw [hx, indicator_of_mem (hball_sub_Ω u hu x hxU), Real.norm_eq_abs]
      rw [h_eq]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_comp_measurePreserving hg_ind.aestronglyMeasurable hmp).le
    have h2_rpow :
        (∫ x in U, |g' (x - r • u)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ‖hg.toLp g‖ := by
      have hto : (eLpNorm (fun x ↦ |g' (x - r • u)|) 2 (volume.restrict U)).toReal ≤
          ‖hg.toLp g‖ := by
        have h2' := ENNReal.toReal_mono hg_ind.eLpNorm_ne_top h2_eLp
        have hgn : (eLpNorm (Ω.indicator g) 2 volume).toReal = ‖hg.toLp g‖ := by
          rw [Lp.norm_toLp, ← eLpNorm_indicator_eq_eLpNorm_restrict hΩ_meas.nullMeasurableSet]
        exact h2'.trans_eq hgn
      have heq_rpow : (∫ x in U, |g' (x - r • u)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
          (eLpNorm (fun x ↦ |g' (x - r • u)|) 2 (volume.restrict U)).toReal := by
        have h2' : MemLp (fun x ↦ |g' (x - r • u)|) 2 (volume.restrict U) := by
          simpa using h2_mem
        rw [h2'.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by positivity)]
        simp [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      rwa [heq_rpow]
    have hint_prod :
        IntegrableOn (fun x ↦ |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)|) U volume := by
      have h1'' : MemLp (fun x ↦ |r⁻¹ * (w' (x - r • u) - w' x)|) 2 (volume.restrict U) := by
        simpa using h1_mem
      have h2'' : MemLp (fun x ↦ |g' (x - r • u)|) 2 (volume.restrict U) := by
        simpa using h2_mem
      exact h1''.integrable_mul h2''
    have hle_mul : ∫ x in U, |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| ≤
        ‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖ :=
      hcs.trans (mul_le_mul h1_rpow h2_rpow
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        (norm_nonneg _))
    exact ⟨hint_prod, hle_mul⟩
  have hsub : Continuous (fun p : Vec3 × Vec3 ↦ p.1 - r • p.2) :=
    continuous_fst.sub (continuous_snd.const_smul r)
  have hsm_prod : StronglyMeasurable (fun p : Vec3 × Vec3 ↦
      |r⁻¹ * (w' (p.1 - r • p.2) - w' p.1)| * |g' (p.1 - r • p.2)|) :=
    (continuous_abs.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul
        ((hwm.comp_measurable hsub.measurable).sub
          (hwm.comp_measurable measurable_fst)))).mul
      (continuous_abs.comp_stronglyMeasurable (hgm.comp_measurable hsub.measurable))
  have hint_prod : Integrable (fun p : Vec3 × Vec3 ↦
      |r⁻¹ * (w' (p.1 - r • p.2) - w' p.1)| * |g' (p.1 - r • p.2)|)
      ((volume.restrict U).prod (volume.restrict (ball (0 : Vec3) 1))) := by
    refine (integrable_prod_iff' hsm_prod.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_ball]
      exact Eventually.of_forall fun u hu ↦ (hdiff_sub u hu).1
    · have : IsFiniteMeasure (volume.restrict (ball (0 : Vec3) 1)) :=
        ⟨by simp [measure_ball_lt_top]⟩
      have haes_int : AEStronglyMeasurable (fun u ↦ ∫ x in U,
          ‖|r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)|‖)
          (volume.restrict (ball (0 : Vec3) 1)) := by
        have heq_f : (fun u ↦ ∫ x in U,
            ‖|r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)|‖) =
            fun u ↦ ∫ x in U, |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| :=
          funext fun u ↦ setIntegral_congr_fun hU fun x _ ↦
            Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        rw [heq_f]
        exact (hsm_prod.integral_prod_left' (μ := volume.restrict U)).aestronglyMeasurable
      refine (integrable_const (‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖)).mono' haes_int ?_
      rw [ae_restrict_iff' measurableSet_ball]
      refine Eventually.of_forall fun u hu ↦ ?_
      have hnn :
          0 ≤ ∫ x in U, ‖|r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)|‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      calc ∫ x in U, ‖|r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)|‖
          = ∫ x in U, |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| := by
            refine setIntegral_congr_fun hU fun x _ ↦ ?_
            exact Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ ‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖ := (hdiff_sub u hu).2
  have hg'_loc : LocallyIntegrable (Ω.indicator g') volume :=
    ((memLp_indicator_iff_restrict hΩ_meas.nullMeasurableSet).mpr
      (hg.ae_eq hgg')).locallyIntegrable one_le_two
  have hwg'_int : IntegrableOn (fun y ↦ w' y * g' y) Ω volume :=
    hwg_int.congr_fun_ae ((hww'.and hgg').mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
  have hwg'_loc : LocallyIntegrable (Ω.indicator (fun y ↦ w' y * g' y)) volume :=
    (hwg'_int.integrable_indicator hΩ_meas).locallyIntegrable
  have hcomm_ae : (fun x ↦ |spatialComm Ω hr j (TauCeti.W1p.value w) g x|) =ᵐ[volume.restrict U]
      fun x ↦ |spatialComm Ω hr j w' g' x| := by
    have hae_x : ∀ᵐ x ∂volume.restrict U, w' x = TauCeti.W1p.value w x :=
      ae_restrict_of_ae_restrict_of_subset hU_sub_Ω hww'.symm
    have hwg_eq : spatialMollifyOn Ω hr (fun y ↦ TauCeti.W1p.value w y * g y) =
        spatialMollifyOn Ω hr (fun y ↦ w' y * g' y) :=
      spatialMollifyOn_congr_ae hΩ_meas hr
        ((hww'.and hgg').mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
    have hg_eq : spatialMollifyOn Ω hr g = spatialMollifyOn Ω hr g' :=
      spatialMollifyOn_congr_ae hΩ_meas hr hgg'
    filter_upwards [hae_x] with x hx
    simp only [spatialComm_def, hwg_eq, hg_eq, hx]
  have hcomm_le : ∫ x in U, |spatialComm Ω hr j w' g' x| ≤
      spatialKerGradBound *
        ∫ x in U, ∫ u in ball (0 : Vec3) 1,
          |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| := by
    rw [← integral_const_mul]
    have hint_rhs : IntegrableOn (fun x ↦ ∫ u in ball (0 : Vec3) 1,
        |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)|) U volume :=
      hint_prod.integral_prod_left
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hint_rhs.const_mul spatialKerGradBound) ?_
    filter_upwards [ae_restrict_mem hU,
      ((integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod).1] with x hx hint_u
    rw [spatialComm_eq_integral_of_closedBall_subset hΩ_meas hr j hg'_loc hwg'_loc
      (hKΩ x (hUK hx))]
    have hnorm : |∫ u in ball (0 : Vec3) 1,
        fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
          (r⁻¹ * (w' (x - r • u) - w' x)) * g' (x - r • u)| ≤
        ∫ u in ball (0 : Vec3) 1, |fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
          (r⁻¹ * (w' (x - r • u) - w' x)) * g' (x - r • u)| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun u ↦ fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
          (r⁻¹ * (w' (x - r • u) - w' x)) * g' (x - r • u))
    calc |∫ u in ball (0 : Vec3) 1,
          fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            (r⁻¹ * (w' (x - r • u) - w' x)) * g' (x - r • u)|
        ≤ ∫ u in ball (0 : Vec3) 1, |fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            (r⁻¹ * (w' (x - r • u) - w' x)) * g' (x - r • u)| := hnorm
      _ ≤ ∫ u in ball (0 : Vec3) 1, spatialKerGradBound *
            (|r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)|) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hint_u.const_mul spatialKerGradBound) (Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (norm_fderiv_spatialKer_one_le u j)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = spatialKerGradBound * ∫ u in ball (0 : Vec3) 1,
            |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| := integral_const_mul _ _
  have hswap : ∫ x in U, ∫ u in ball (0 : Vec3) 1,
        |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| =
      ∫ u in ball (0 : Vec3) 1, ∫ x in U,
        |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| :=
    (integral_prod _ hint_prod).symm.trans (integral_prod_symm _ hint_prod)
  have hball_le : ∫ u in ball (0 : Vec3) 1, ∫ x in U,
        |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| ≤
      volume.real (ball (0 : Vec3) 1) * (‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖) := by
    have hint_outer : IntegrableOn (fun u ↦ ∫ x in U,
        |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)|) (ball (0 : Vec3) 1) volume :=
      hint_prod.integral_prod_right
    have hint_c : IntegrableOn (fun _ : Vec3 ↦ ‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖)
        (ball (0 : Vec3) 1) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    calc ∫ u in ball (0 : Vec3) 1, ∫ x in U,
          |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)|
        ≤ ∫ _ in ball (0 : Vec3) 1, ‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖ :=
          setIntegral_mono_on hint_outer hint_c measurableSet_ball fun u hu ↦ (hdiff_sub u hu).2
      _ = volume.real (ball (0 : Vec3) 1) * (‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖) := by
          rw [setIntegral_const, smul_eq_mul]
  rw [integral_congr_ae hcomm_ae]
  calc ∫ x in U, |spatialComm Ω hr j w' g' x|
      ≤ spatialKerGradBound * ∫ x in U, ∫ u in ball (0 : Vec3) 1,
          |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| := hcomm_le
    _ = spatialKerGradBound * ∫ u in ball (0 : Vec3) 1, ∫ x in U,
          |r⁻¹ * (w' (x - r • u) - w' x)| * |g' (x - r • u)| := by rw [hswap]
    _ ≤ spatialKerGradBound *
          (volume.real (ball (0 : Vec3) 1) * (‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖)) :=
        mul_le_mul_of_nonneg_left hball_le spatialKerGradBound_nonneg
    _ = volume.real (ball (0 : Vec3) 1) * spatialKerGradBound *
          ‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖ := by ring

/-- Uniform $L^1(B(x_0, R))$ Friedrichs commutator estimate for $w \in W^{1,2}(B(x_0, R_0))$
and $g \in L^2(B(x_0, R_0))$ when $0 < r < R_0 - R$. -/
theorem setIntegral_abs_spatialComm_le {x₀ : Vec3} {R₀ R r : ℝ} (hr : 0 < r) (hrR : r < R₀ - R)
    (j : Fin 3) (w : TauCeti.W1p volume ⟨euclidBall x₀ R₀, isOpen_euclidBall x₀ R₀⟩ 2)
    {g : Vec3 → ℝ} (hg : MemLp g 2 (volume.restrict (euclidBall x₀ R₀))) :
    ∫ x in euclidBall x₀ R, |spatialComm (euclidBall x₀ R₀) hr j (TauCeti.W1p.value w) g x| ≤
      volume.real (ball (0 : Vec3) 1) * spatialKerGradBound *
        ‖TauCeti.W1p.gradient w‖ * ‖hg.toLp g‖ := by
  refine setIntegral_abs_spatialComm_le_of_compact (isOpen_euclidBall x₀ R₀)
    (isOpen_euclidBall x₀ R).measurableSet (isCompact_closedBall x₀ R)
    (by rw [euclidBall_def]; exact ball_subset_closedBall) hr ?_ j w hg
  intro x hx y hy
  rw [mem_closedBall] at hx hy
  rw [euclidBall_def, mem_ball]
  linarith [dist_triangle y x x₀]

/-! ### 3. Commutator algebraic identities and convergence for smooth functions -/

private lemma integral_ball_fderiv_spatialKer_mul_coord (j k : Fin 3) :
    ∫ u in ball (0 : Vec3) 1, fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u k) =
      if j = k then 1 else 0 := by
  rw [← integral_fderiv_spatialKer_mul_coord j k]
  exact (integral_fderiv_spatialKer_unit_eq_ball j (fun u ↦ -u k)).symm

/-- Cauchy--Schwarz $L^1(B)$ bound from $L^2(B)$ on any finite-measure set `B ⊆ ℝ³`. -/
lemma setIntegral_abs_le_sqrt_mul_norm {B : Set Vec3} (hBfin : volume B < ⊤)
    {f : Vec3 → ℝ} (hf : MemLp f 2 (volume.restrict B)) :
    ∫ x in B, |f x| ≤ (volume.real B) ^ (1 / 2 : ℝ) * ‖hf.toLp f‖ := by
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa only [Measure.restrict_apply_univ]⟩
  have h1 : MemLp (fun _ : Vec3 ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict B) := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_const (1 : ℝ)
  have h2 : MemLp (fun x : Vec3 ↦ |f x|) (ENNReal.ofReal 2) (volume.restrict B) := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hf.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict B)
    Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) h1 h2
  have hL :
      (∫ _ in B, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = (volume.real B) ^ (1 / 2 : ℝ) := by
    simp [smul_eq_mul]
  have hR : (∫ x in B, |f x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖hf.toLp f‖ := by
    have heq : (∫ x in B, |f x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        (eLpNorm (fun x ↦ |f x|) 2 (volume.restrict B)).toReal := by
      have hf2 : MemLp (fun x ↦ |f x|) 2 (volume.restrict B) := by simpa using h2
      rw [hf2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      simp [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have hnorm_eq : (fun x ↦ |f x|) = fun x ↦ ‖f x‖ :=
      funext fun x ↦ (Real.norm_eq_abs (f x)).symm
    rw [heq, hnorm_eq, eLpNorm_norm f hf.aestronglyMeasurable, Lp.norm_toLp]
  simpa only [one_mul, hL, hR] using hcs

/-- Almost-everywhere congruence in the first slot of `spatialComm`. -/
lemma spatialComm_ae_eq_of_ae_eq {Ω U : Set Vec3} (hΩ : MeasurableSet Ω)
    {r : ℝ} (hr : 0 < r) (j : Fin 3) {w₁ w₂ g : Vec3 → ℝ}
    (hw : w₁ =ᵐ[volume.restrict Ω] w₂) (hU : U ⊆ Ω) :
    spatialComm Ω hr j w₁ g =ᵐ[volume.restrict U] spatialComm Ω hr j w₂ g := by
  have hwg_eq : spatialMollifyOn Ω hr (fun y ↦ w₁ y * g y) =
      spatialMollifyOn Ω hr (fun y ↦ w₂ y * g y) :=
    spatialMollifyOn_congr_ae hΩ hr (hw.mono fun y hy ↦ by simp [hy])
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hU hw] with x hx
  simp only [spatialComm_def, hwg_eq, hx]

/-- Additivity of `spatialComm Ω hr j · g` in its first function argument. -/
lemma spatialComm_add {Ω : Set Vec3} (hΩ : MeasurableSet Ω) {r : ℝ} (hr : 0 < r)
    (j : Fin 3) {w₁ w₂ g : Vec3 → ℝ}
    (hw1g : LocallyIntegrable (Ω.indicator (fun y ↦ w₁ y * g y)) volume)
    (hw2g : LocallyIntegrable (Ω.indicator (fun y ↦ w₂ y * g y)) volume)
    (x : Vec3) :
    spatialComm Ω hr j (fun y ↦ w₁ y + w₂ y) g x =
      spatialComm Ω hr j w₁ g x + spatialComm Ω hr j w₂ g x := by
  have hadd_loc : LocallyIntegrable (Ω.indicator (fun y ↦ (w₁ y + w₂ y) * g y)) volume := by
    have heq_ind : Ω.indicator (fun y ↦ (w₁ y + w₂ y) * g y) =
        Ω.indicator (fun y ↦ w₁ y * g y) + Ω.indicator (fun y ↦ w₂ y * g y) := by
      ext y
      by_cases hy : y ∈ Ω <;> simp [hy, add_mul]
    rw [heq_ind]
    exact hw1g.add hw2g
  rw [spatialComm_def, spatialComm_def, spatialComm_def,
    fderiv_spatialMollifyOn_apply hΩ hr hadd_loc x (single j 1),
    fderiv_spatialMollifyOn_apply hΩ hr hw1g x (single j 1),
    fderiv_spatialMollifyOn_apply hΩ hr hw2g x (single j 1)]
  have hint (w : Vec3 → ℝ)
      (hwg : LocallyIntegrable (Ω.indicator (fun y ↦ w y * g y)) volume) :
      IntegrableOn (fun y ↦ -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) *
        (w y * g y)) Ω volume :=
    integrableOn_neg_fderiv_spatialKer_mul hΩ hr j x hwg
  have heq : (fun y ↦ -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) *
      ((w₁ y + w₂ y) * g y)) =
      (fun y ↦ -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) * (w₁ y * g y) +
        -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) * (w₂ y * g y)) := by
    ext y; ring
  rw [heq, integral_add (hint w₁ hw1g) (hint w₂ hw2g)]
  ring

/-- $L^1(U)$ convergence of the Friedrichs commutator `spatialComm Ω hr j φ g` to `(∂_j φ) g`
as `r → 0⁺` for any smooth compactly supported test function `φ` and `g ∈ L²(Ω)`, whenever
`U ⊆ K` with `K` compact and `closedBall x r₀ ⊆ Ω` for all `x ∈ K`. -/
theorem tendsto_setIntegral_abs_spatialComm_smooth_of_compact {Ω U K : Set Vec3}
    (hΩ : IsOpen Ω) (hU : MeasurableSet U) (hK : IsCompact K) (hUK : U ⊆ K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hKΩ : ∀ x ∈ K, closedBall x r₀ ⊆ Ω)
    (j : Fin 3) (φ : 𝓓((⊤ : TopologicalSpace.Opens Vec3), ℝ))
    {g : Vec3 → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    Tendsto (fun r : ℝ ↦ ∫ x in U,
        |(if hr : 0 < r then spatialComm Ω hr j (φ : Vec3 → ℝ) g x else 0) -
          fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x|)
      (𝓝[>] 0) (nhds 0) := by
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  have hU_fin : volume U < ⊤ := (measure_mono hUK).trans_lt hK.measure_lt_top
  have hU_sub_Ω : U ⊆ Ω := hUK.trans fun x hx ↦ hKΩ x hx (mem_closedBall_self hr₀.le)
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa only [Measure.restrict_apply_univ]⟩
  have hφ_cd : ContDiff ℝ ∞ (φ : Vec3 → ℝ) := φ.contDiff
  have hφ_cs : HasCompactSupport (φ : Vec3 → ℝ) := φ.hasCompactSupport
  obtain ⟨M₀, hM₀⟩ := hφ_cs.exists_bound_of_continuous hφ_cd.continuous
  obtain ⟨M₁, hM₁⟩ := (hφ_cs.fderiv ℝ).exists_bound_of_continuous
    ((hφ_cd.fderiv_right (m := ∞) (by simp)).continuous)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  obtain ⟨M₂, hM₂⟩ := ((hφ_cs.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
    (((hφ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have htaylor (r : ℝ) (hr : 0 < r) (x u : Vec3) (hu : u ∈ ball (0 : Vec3) 1) :
      |r⁻¹ * (φ (x - r • u) - φ x) - fderiv ℝ (φ : Vec3 → ℝ) x (-u)| ≤ M₂ * r := by
    let ψ : Vec3 → ℝ := fun y ↦ φ y - fderiv ℝ (φ : Vec3 → ℝ) x y
    have hψ_diff : Differentiable ℝ ψ :=
      (hφ_cd.differentiable (by simp)).sub (fderiv ℝ (φ : Vec3 → ℝ) x).differentiable
    have hψ_fd (y : Vec3) : fderiv ℝ ψ y =
        fderiv ℝ (φ : Vec3 → ℝ) y - fderiv ℝ (φ : Vec3 → ℝ) x := by
      have h1 := (hφ_cd.differentiable (by simp) y).hasFDerivAt
      have h2 := (fderiv ℝ (φ : Vec3 → ℝ) x).hasFDerivAt (x := y)
      exact (h1.sub h2).fderiv
    have hfd_lip (y : Vec3) (hy : y ∈ closedBall x r) : ‖fderiv ℝ ψ y‖ ≤ M₂ * r := by
      rw [hψ_fd y]
      have hdiff_fd : Differentiable ℝ (fderiv ℝ (φ : Vec3 → ℝ)) :=
        (hφ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun z _ ↦ hdiff_fd z)
        (fun z _ ↦ hM₂ z) convex_univ (mem_univ x) (mem_univ y)
      have hyx : ‖y - x‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hy
      exact hmv.trans (mul_le_mul_of_nonneg_left hyx hM₂_nn)
    have hmem_x : x ∈ closedBall x r := mem_closedBall_self hr.le
    have hmem_xu : x - r • u ∈ closedBall x r := by
      rw [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_ball_zero_iff.mp hu).le
    have hmv_ψ := Convex.norm_image_sub_le_of_norm_fderiv_le (s := closedBall x r)
      (fun z _ ↦ hψ_diff z) hfd_lip (convex_closedBall x r) hmem_x hmem_xu
    have hψ_sub : ψ (x - r • u) - ψ x =
        r * (r⁻¹ * (φ (x - r • u) - φ x) - fderiv ℝ (φ : Vec3 → ℝ) x (-u)) := by
      dsimp only [ψ]
      have hlin :
          fderiv ℝ (φ : Vec3 → ℝ) x (x - r • u) - fderiv ℝ (φ : Vec3 → ℝ) x x =
          r * fderiv ℝ (φ : Vec3 → ℝ) x (-u) := by
        rw [← map_sub, sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul, map_neg]; ring
      rw [sub_sub_sub_comm, hlin]
      field_simp [hr.ne']
    have hnxu : ‖(x - r • u) - x‖ ≤ r := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_ball_zero_iff.mp hu).le
    rw [hψ_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hr] at hmv_ψ
    have hle : r * |r⁻¹ * (φ (x - r • u) - φ x) - fderiv ℝ (φ : Vec3 → ℝ) x (-u)| ≤
        r * (M₂ * r) := by
      calc r * |r⁻¹ * (φ (x - r • u) - φ x) - fderiv ℝ (φ : Vec3 → ℝ) x (-u)|
          ≤ M₂ * r * ‖(x - r • u) - x‖ := hmv_ψ
        _ ≤ M₂ * r * r := mul_le_mul_of_nonneg_left hnxu (mul_nonneg hM₂_nn hr.le)
        _ = r * (M₂ * r) := by ring
    exact le_of_mul_le_mul_left hle hr
  let g_ind : Vec3 → ℝ := Ω.indicator g
  have hg_ind : MemLp g_ind 2 volume :=
    (memLp_indicator_iff_restrict hΩ_meas.nullMeasurableSet).mpr hg
  let G_lp : Lp ℝ 2 volume := hg_ind.toLp g_ind
  have htr_tendsto (u : Vec3) :
      Tendsto
        (fun r : ℝ ↦ ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖)
        (𝓝[>] 0) (nhds 0) := by
    have hcont : Continuous fun h : Vec3 ↦
        ‖MeasureTheory.Measure.translateLp volume 2 h G_lp - G_lp‖ :=
      ((MeasureTheory.Measure.continuous_translateLp (by norm_num) G_lp).sub
        continuous_const).norm
    have hc : Continuous fun r : ℝ ↦ -r • u := (continuous_id.neg).smul continuous_const
    have h0 : Tendsto (fun r : ℝ ↦ -r • u) (𝓝[>] 0) (nhds 0) := by
      simpa only [neg_zero, zero_smul] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h1 :
        Tendsto (fun r : ℝ ↦ ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp -
          G_lp‖) (𝓝[>] 0)
          (nhds ‖MeasureTheory.Measure.translateLp volume 2 (0 : Vec3) G_lp - G_lp‖) :=
      (hcont.tendsto (0 : Vec3)).comp h0
    rwa [MeasureTheory.Measure.translateLp_zero, sub_self, norm_zero] at h1
  have htr_ball_tendsto :
      Tendsto (fun r : ℝ ↦ ∫ u in ball (0 : Vec3) 1,
          ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖)
        (𝓝[>] 0) (nhds 0) := by
    have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (ball (0 : Vec3) 1))
      (l := 𝓝[>] (0 : ℝ))
      (F := fun (r : ℝ) (u : Vec3) ↦
        ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖)
      (f := fun _ ↦ (0 : ℝ))
      (fun _ ↦ 2 * ‖G_lp‖)
      (Eventually.of_forall fun (r : ℝ) ↦
        (((MeasureTheory.Measure.continuous_translateLp (by norm_num) G_lp).comp
          (continuous_const_smul (-r))).sub continuous_const).norm.aestronglyMeasurable)
      (Eventually.of_forall fun (r : ℝ) ↦ Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖
            ≤ ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp‖ + ‖G_lp‖ :=
              norm_sub_le _ _
          _ = ‖G_lp‖ + ‖G_lp‖ := by rw [LinearIsometryEquiv.norm_map]
          _ = 2 * ‖G_lp‖ := by ring)
      (integrableOn_const (hs := measure_ball_lt_top.ne))
      (Eventually.of_forall fun u ↦ htr_tendsto u)
    simpa only [integral_zero] using hdom
  have hlin_tendsto :
      Tendsto (fun r : ℝ ↦
          volume.real (ball (0 : Vec3) 1) * spatialKerGradBound * M₂ *
            (volume.real U) ^ (1 / 2 : ℝ) * ‖hg.toLp g‖ * r +
          spatialKerGradBound * M₁ * (volume.real U) ^ (1 / 2 : ℝ) *
            ∫ u in ball (0 : Vec3) 1,
              ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖)
        (𝓝[>] 0) (nhds 0) := by
    have ht1 : Tendsto (fun r : ℝ ↦
        volume.real (ball (0 : Vec3) 1) * spatialKerGradBound * M₂ *
          (volume.real U) ^ (1 / 2 : ℝ) * ‖hg.toLp g‖ * r) (𝓝[>] 0) (nhds 0) := by
      have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [mul_zero] using tendsto_const_nhds.mul hid
    have ht2 : Tendsto (fun r : ℝ ↦
        spatialKerGradBound * M₁ * (volume.real U) ^ (1 / 2 : ℝ) *
          ∫ u in ball (0 : Vec3) 1,
            ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖)
        (𝓝[>] 0) (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul htr_ball_tendsto
    simpa only [add_zero] using ht1.add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin_tendsto ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr, hrr₀⟩
    simp only [hr, ↓reduceDIte]
    have hcb_sub_Ω : ∀ x ∈ K, closedBall x r ⊆ Ω := fun x hx ↦
      (closedBall_subset_closedBall hrr₀.le).trans (hKΩ x hx)
    have hball_sub_Ω : ∀ u ∈ ball (0 : Vec3) 1, ∀ x ∈ U, x - r • u ∈ Ω :=
        fun u hu x hx ↦ by
      refine hcb_sub_Ω x (hUK hx) ?_
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_ball_zero_iff.mp hu).le
    let g' : Vec3 → ℝ := hg.aestronglyMeasurable.mk g
    have hgg' : g =ᵐ[volume.restrict Ω] g' := hg.aestronglyMeasurable.ae_eq_mk
    have hgm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
    have hg'_mem : MemLp g' 2 (volume.restrict Ω) := hg.ae_eq hgg'
    have hg'_loc : LocallyIntegrable (Ω.indicator g') volume :=
      ((memLp_indicator_iff_restrict hΩ_meas.nullMeasurableSet).mpr hg'_mem).locallyIntegrable
        one_le_two
    have hφg'_loc : LocallyIntegrable (Ω.indicator (fun y ↦ φ y * g' y)) volume := by
      have hφg'_mem : MemLp (fun y ↦ φ y * g' y) 2 (volume.restrict Ω) := by
        refine (hg'_mem.norm.const_mul M₀).mono' ?_ ?_
        · exact (hφ_cd.continuous.aestronglyMeasurable.mul hg'_mem.aestronglyMeasurable)
        · filter_upwards with y
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM₀ y) (abs_nonneg _)
      exact ((memLp_indicator_iff_restrict hΩ_meas.nullMeasurableSet).mpr
        hφg'_mem).locallyIntegrable one_le_two
    have hcomm_ae : (fun x ↦ |spatialComm Ω hr j (φ : Vec3 → ℝ) g x -
        fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x|) =ᵐ[volume.restrict U]
        fun x ↦ |spatialComm Ω hr j (φ : Vec3 → ℝ) g' x -
          fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g' x| := by
      have hφg_eq : spatialMollifyOn Ω hr (fun y ↦ φ y * g y) =
          spatialMollifyOn Ω hr (fun y ↦ φ y * g' y) :=
        spatialMollifyOn_congr_ae hΩ_meas hr (hgg'.mono fun y hy ↦ by simp [hy])
      have hg_eq : spatialMollifyOn Ω hr g = spatialMollifyOn Ω hr g' :=
        spatialMollifyOn_congr_ae hΩ_meas hr hgg'
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hU_sub_Ω hgg'] with x hx
      simp only [spatialComm_def, hφg_eq, hg_eq, hx]
    have hmoment_id (x : Vec3) :
        fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g' x =
        ∫ u in ball (0 : Vec3) 1,
          fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            fderiv ℝ (φ : Vec3 → ℝ) x (-u) * g' x := by
      have hexp (u : Vec3) :
          fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            fderiv ℝ (φ : Vec3 → ℝ) x (-u) * g' x =
          ∑ k : Fin 3, (fderiv ℝ (φ : Vec3 → ℝ) x (single k 1) * g' x) *
            (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u k)) := by
        have hvec : -u = ∑ k : Fin 3, (-u k) • single k (1 : ℝ) := by
          ext i; fin_cases i <;> simp [Fin.sum_univ_three]
        conv_lhs => rw [hvec, map_sum]
        simp only [map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hint_k (k : Fin 3) : IntegrableOn (fun u : Vec3 ↦
          (fderiv ℝ (φ : Vec3 → ℝ) x (single k 1) * g' x) *
            (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u k)))
          (ball (0 : Vec3) 1) volume := by
        have hc : Continuous (fun u : Vec3 ↦
            (fderiv ℝ (φ : Vec3 → ℝ) x (single k 1) * g' x) *
              (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u k))) :=
          continuous_const.mul
            ((((contDiff_spatialKer zero_lt_one).fderiv_right (m := 1) (by simp)).clm_apply
              contDiff_const).continuous.mul ((proj k : Vec3 →L[ℝ] ℝ).continuous.neg))
        exact (hc.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Vec3) 1)).mono_set ball_subset_closedBall
      symm
      simp_rw [hexp, Fin.sum_univ_three]
      calc ∫ u in ball (0 : Vec3) 1,
            ((fderiv ℝ (φ : Vec3 → ℝ) x (single 0 1) * g' x) *
                (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u 0)) +
              (fderiv ℝ (φ : Vec3 → ℝ) x (single 1 1) * g' x) *
                (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u 1))) +
            (fderiv ℝ (φ : Vec3 → ℝ) x (single 2 1) * g' x) *
              (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u 2))
          = (∫ u in ball (0 : Vec3) 1,
              (fderiv ℝ (φ : Vec3 → ℝ) x (single 0 1) * g' x) *
                  (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u 0)) +
                (fderiv ℝ (φ : Vec3 → ℝ) x (single 1 1) * g' x) *
                  (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u 1))) +
            ∫ u in ball (0 : Vec3) 1,
              (fderiv ℝ (φ : Vec3 → ℝ) x (single 2 1) * g' x) *
                (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u 2)) :=
            integral_add ((hint_k 0).add (hint_k 1)) (hint_k 2)
        _ = (∫ u in ball (0 : Vec3) 1,
              (fderiv ℝ (φ : Vec3 → ℝ) x (single 0 1) * g' x) *
                (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u 0))) +
            (∫ u in ball (0 : Vec3) 1,
              (fderiv ℝ (φ : Vec3 → ℝ) x (single 1 1) * g' x) *
                (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u 1))) +
            ∫ u in ball (0 : Vec3) 1,
              (fderiv ℝ (φ : Vec3 → ℝ) x (single 2 1) * g' x) *
                (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) * (-u 2)) := by
            rw [integral_add (hint_k 0) (hint_k 1)]
        _ = fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g' x := by
            simp_rw [integral_const_mul, integral_ball_fderiv_spatialKer_mul_coord]
            simp only [mul_ite, mul_one, mul_zero]
            fin_cases j <;> simp
    have hsub : Continuous (fun p : Vec3 × Vec3 ↦ p.1 - r • p.2) :=
      continuous_fst.sub (continuous_snd.const_smul r)
    have hsm1 : StronglyMeasurable (fun p : Vec3 × Vec3 ↦ |g' (p.1 - r • p.2)|) :=
      continuous_abs.comp_stronglyMeasurable (hgm.comp_measurable hsub.measurable)
    have hsm2 : StronglyMeasurable (fun p : Vec3 × Vec3 ↦ |g' (p.1 - r • p.2) - g' p.1|) :=
      continuous_abs.comp_stronglyMeasurable
        ((hgm.comp_measurable hsub.measurable).sub (hgm.comp_measurable measurable_fst))
    have hmp_u (u : Vec3) : MeasurePreserving (fun x : Vec3 ↦ x - r • u) volume volume :=
      measurePreserving_sub_right volume (r • u)
    have hslice1 (u : Vec3) (hu : u ∈ ball (0 : Vec3) 1) :
        MemLp (fun x ↦ g' (x - r • u)) 2 (volume.restrict U) ∧
        ‖(by
            have hm : MemLp (fun x ↦ g' (x - r • u)) 2 (volume.restrict U) := by
              have hg_sh :
                  MemLp (fun x ↦ Ω.indicator g (x - r • u)) 2 (volume.restrict U) :=
                (hg_ind.comp_measurePreserving (hmp_u u)).restrict U
              refine hg_sh.ae_eq ?_
              have h' := (hmp_u u).quasiMeasurePreserving.ae
                ((ae_restrict_iff' hΩ_meas).mp hgg')
              change ∀ᵐ x ∂volume.restrict U,
                Ω.indicator g (x - r • u) = g' (x - r • u)
              rw [ae_restrict_iff' hU]
              filter_upwards [h'] with x hx hxU
              rw [indicator_of_mem (hball_sub_Ω u hu x hxU), hx (hball_sub_Ω u hu x hxU)]
            exact hm : MemLp (fun x ↦ g' (x - r • u)) 2 (volume.restrict U)).toLp
          (fun x ↦ g' (x - r • u))‖ ≤ ‖hg.toLp g‖ := by
      have hg_sh : MemLp (fun x ↦ Ω.indicator g (x - r • u)) 2 (volume.restrict U) :=
        (hg_ind.comp_measurePreserving (hmp_u u)).restrict U
      have hm : MemLp (fun x ↦ g' (x - r • u)) 2 (volume.restrict U) := by
        refine hg_sh.ae_eq ?_
        have h' := (hmp_u u).quasiMeasurePreserving.ae ((ae_restrict_iff' hΩ_meas).mp hgg')
        change ∀ᵐ x ∂volume.restrict U, Ω.indicator g (x - r • u) = g' (x - r • u)
        rw [ae_restrict_iff' hU]
        filter_upwards [h'] with x hx hxU
        rw [indicator_of_mem (hball_sub_Ω u hu x hxU), hx (hball_sub_Ω u hu x hxU)]
      refine ⟨hm, ?_⟩
      have heLp : eLpNorm (fun x ↦ g' (x - r • u)) 2 (volume.restrict U) ≤
          eLpNorm g_ind 2 volume := by
        have haeq : eLpNorm (fun x ↦ g' (x - r • u)) 2 (volume.restrict U) =
            eLpNorm (fun x ↦ g_ind (x - r • u)) 2 (volume.restrict U) := by
          refine eLpNorm_congr_ae ?_
          have h' := (hmp_u u).quasiMeasurePreserving.ae ((ae_restrict_iff' hΩ_meas).mp hgg')
          change ∀ᵐ x ∂volume.restrict U, g' (x - r • u) = g_ind (x - r • u)
          rw [ae_restrict_iff' hU]
          filter_upwards [h'] with x hx hxU
          dsimp only [g_ind]
          rw [indicator_of_mem (hball_sub_Ω u hu x hxU), hx (hball_sub_Ω u hu x hxU)]
        rw [haeq]
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (eLpNorm_comp_measurePreserving hg_ind.aestronglyMeasurable (hmp_u u)).le
      have hto := ENNReal.toReal_mono hg_ind.eLpNorm_ne_top heLp
      rw [Lp.norm_toLp]
      have hgn : (eLpNorm g_ind 2 volume).toReal = ‖hg.toLp g‖ := by
        rw [Lp.norm_toLp, ← eLpNorm_indicator_eq_eLpNorm_restrict hΩ_meas.nullMeasurableSet]
      exact hto.trans_eq hgn
    have hslice2 (u : Vec3) (hu : u ∈ ball (0 : Vec3) 1) :
        IntegrableOn (fun x ↦ |g' (x - r • u) - g' x|) U volume ∧
        ∫ x in U, |g' (x - r • u) - g' x| ≤
          (volume.real U) ^ (1 / 2 : ℝ) *
            ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖ := by
      have hm1 : MemLp (fun x ↦ g' (x - r • u)) 2 (volume.restrict U) := (hslice1 u hu).1
      have hm2 : MemLp g' 2 (volume.restrict U) :=
        hg'_mem.mono_measure (Measure.restrict_mono hU_sub_Ω le_rfl)
      have hmd : MemLp (fun x ↦ g' (x - r • u) - g' x) 2 (volume.restrict U) := hm1.sub hm2
      have hcs := setIntegral_abs_le_sqrt_mul_norm hU_fin hmd
      have hle_lp : ‖hmd.toLp (fun x ↦ g' (x - r • u) - g' x)‖ ≤
          ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖ := by
        have hdiff_ae : (fun x ↦ g' (x - r • u) - g' x) =ᵐ[volume.restrict U]
            fun x ↦ ⇑(MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp) x := by
          have h1 := (hmp_u u).quasiMeasurePreserving.ae ((ae_restrict_iff' hΩ_meas).mp hgg')
          have htr := ae_restrict_of_ae_restrict_of_subset (subset_univ U) (by
            rw [Measure.restrict_univ]
            exact (MeasureTheory.Measure.coeFn_translateLp (mu := volume) (-r • u) G_lp).trans
              ((measurePreserving_add_right volume (-r • u)).quasiMeasurePreserving.ae_eq_comp
                hg_ind.coeFn_toLp))
          have htr2 := ae_restrict_of_ae_restrict_of_subset (subset_univ U) (by
            rw [Measure.restrict_univ]; exact hg_ind.coeFn_toLp)
          have hsub_lp := ae_restrict_of_ae_restrict_of_subset (subset_univ U) (by
            rw [Measure.restrict_univ]
            exact Lp.coeFn_sub (MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp) G_lp)
          have hgx := ae_restrict_of_ae_restrict_of_subset hU_sub_Ω hgg'
          change ∀ᵐ x ∂volume.restrict U, _
          rw [ae_restrict_iff' hU]
          filter_upwards [h1, (ae_restrict_iff' hU).mp hgx,
            (ae_restrict_iff' hU).mp htr, (ae_restrict_iff' hU).mp htr2,
            (ae_restrict_iff' hU).mp hsub_lp] with x hx1 hx2 hxtr1 hxtr2 hxs hxU
          rw [hxs hxU, Pi.sub_apply, hxtr1 hxU, hxtr2 hxU]
          dsimp only [Function.comp_apply, g_ind]
          have hmem_xu := hball_sub_Ω u hu x hxU
          have hmem_x := hU_sub_Ω hxU
          have hxu_eq : x + (-r) • u = x - r • u := by rw [neg_smul, ← sub_eq_add_neg]
          rw [hxu_eq, indicator_of_mem hmem_xu, indicator_of_mem hmem_x,
            hx1 hmem_xu, hx2 hxU]
        have heLp_le : eLpNorm (fun x ↦ g' (x - r • u) - g' x) 2 (volume.restrict U) ≤
            eLpNorm (⇑(MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp)) 2
              volume := by
          rw [eLpNorm_congr_ae hdiff_ae]
          exact eLpNorm_mono_measure _ Measure.restrict_le_self
        have hto := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp_le
        rw [← Lp.norm_toLp (f := fun x ↦ g' (x - r • u) - g' x) (hf := hmd),
          ← Lp.norm_def] at hto
        exact hto
      refine ⟨hmd.integrable one_le_two |>.norm.congr (Eventually.of_forall fun _ ↦ rfl), ?_⟩
      exact hcs.trans (mul_le_mul_of_nonneg_left hle_lp (by positivity))
    have hint1_prod : Integrable (fun p : Vec3 × Vec3 ↦ |g' (p.1 - r • p.2)|)
        ((volume.restrict U).prod (volume.restrict (ball (0 : Vec3) 1))) := by
      refine (integrable_prod_iff' hsm1.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · rw [ae_restrict_iff' measurableSet_ball]
        refine Eventually.of_forall fun u hu ↦ ?_
        exact ((hslice1 u hu).1.integrable one_le_two).norm.congr
          (Eventually.of_forall fun _ ↦ rfl)
      · have : IsFiniteMeasure (volume.restrict (ball (0 : Vec3) 1)) :=
          ⟨by simp [measure_ball_lt_top]⟩
        have haes_int : AEStronglyMeasurable (fun u ↦ ∫ x in U, ‖|g' (x - r • u)|‖)
            (volume.restrict (ball (0 : Vec3) 1)) := by
          have heq_f : (fun u ↦ ∫ x in U, ‖|g' (x - r • u)|‖) =
              fun u ↦ ∫ x in U, |g' (x - r • u)| :=
            funext fun u ↦ setIntegral_congr_fun hU fun x _ ↦
              Real.norm_of_nonneg (abs_nonneg _)
          rw [heq_f]
          exact (hsm1.integral_prod_left' (μ := volume.restrict U)).aestronglyMeasurable
        refine (integrable_const ((volume.real U) ^ (1 / 2 : ℝ) * ‖hg.toLp g‖)).mono'
          haes_int ?_
        rw [ae_restrict_iff' measurableSet_ball]
        refine Eventually.of_forall fun u hu ↦ ?_
        have hnn : 0 ≤ ∫ x in U, ‖|g' (x - r • u)|‖ :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnn]
        calc ∫ x in U, ‖|g' (x - r • u)|‖
            = ∫ x in U, |g' (x - r • u)| :=
              setIntegral_congr_fun hU fun x _ ↦ Real.norm_of_nonneg (abs_nonneg _)
          _ ≤ (volume.real U) ^ (1 / 2 : ℝ) * ‖(hslice1 u hu).1.toLp _‖ :=
              setIntegral_abs_le_sqrt_mul_norm hU_fin (hslice1 u hu).1
          _ ≤ (volume.real U) ^ (1 / 2 : ℝ) * ‖hg.toLp g‖ :=
              mul_le_mul_of_nonneg_left (hslice1 u hu).2 (by positivity)
    have hint2_prod : Integrable (fun p : Vec3 × Vec3 ↦ |g' (p.1 - r • p.2) - g' p.1|)
        ((volume.restrict U).prod (volume.restrict (ball (0 : Vec3) 1))) := by
      refine (integrable_prod_iff' hsm2.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · rw [ae_restrict_iff' measurableSet_ball]
        exact Eventually.of_forall fun u hu ↦ (hslice2 u hu).1
      · have : IsFiniteMeasure (volume.restrict (ball (0 : Vec3) 1)) :=
          ⟨by simp [measure_ball_lt_top]⟩
        have haes_int :
            AEStronglyMeasurable (fun u ↦ ∫ x in U, ‖|g' (x - r • u) - g' x|‖)
            (volume.restrict (ball (0 : Vec3) 1)) := by
          have heq_f : (fun u ↦ ∫ x in U, ‖|g' (x - r • u) - g' x|‖) =
              fun u ↦ ∫ x in U, |g' (x - r • u) - g' x| :=
            funext fun u ↦ setIntegral_congr_fun hU fun x _ ↦
              Real.norm_of_nonneg (abs_nonneg _)
          rw [heq_f]
          exact (hsm2.integral_prod_left' (μ := volume.restrict U)).aestronglyMeasurable
        refine (integrable_const ((volume.real U) ^ (1 / 2 : ℝ) * (2 * ‖G_lp‖))).mono'
          haes_int ?_
        rw [ae_restrict_iff' measurableSet_ball]
        refine Eventually.of_forall fun u hu ↦ ?_
        have hnn : 0 ≤ ∫ x in U, ‖|g' (x - r • u) - g' x|‖ :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnn]
        have htri : ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖ ≤
            2 * ‖G_lp‖ := by
          calc ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖
              ≤ ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp‖ + ‖G_lp‖ :=
                norm_sub_le _ _
            _ = ‖G_lp‖ + ‖G_lp‖ := by rw [LinearIsometryEquiv.norm_map]
            _ = 2 * ‖G_lp‖ := by ring
        calc ∫ x in U, ‖|g' (x - r • u) - g' x|‖
            = ∫ x in U, |g' (x - r • u) - g' x| :=
              setIntegral_congr_fun hU fun x _ ↦ Real.norm_of_nonneg (abs_nonneg _)
          _ ≤ (volume.real U) ^ (1 / 2 : ℝ) *
                ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖ :=
              (hslice2 u hu).2
          _ ≤ (volume.real U) ^ (1 / 2 : ℝ) * (2 * ‖G_lp‖) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
    have hpt_bound : ∀ᵐ x ∂volume.restrict U,
        |spatialComm Ω hr j (φ : Vec3 → ℝ) g' x -
          fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g' x| ≤
        (spatialKerGradBound * (M₂ * r)) *
          (∫ u in ball (0 : Vec3) 1, |g' (x - r • u)|) +
        (spatialKerGradBound * M₁) *
          (∫ u in ball (0 : Vec3) 1, |g' (x - r • u) - g' x|) := by
      have hint1_x := ((integrable_prod_iff hint1_prod.aestronglyMeasurable).mp hint1_prod).1
      have hint2_x := ((integrable_prod_iff hint2_prod.aestronglyMeasurable).mp hint2_prod).1
      filter_upwards [ae_restrict_mem hU, hint1_x, hint2_x] with x hx hix1 hix2
      rw [spatialComm_eq_integral_of_closedBall_subset hΩ_meas hr j hg'_loc hφg'_loc
        (hcb_sub_Ω x (hUK hx)), hmoment_id x]
      have hint_L : IntegrableOn (fun u ↦ fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
          (r⁻¹ * (φ (x - r • u) - φ x)) * g' (x - r • u)) (ball (0 : Vec3) 1) volume := by
        have hcb : ∀ u ∈ ball (0 : Vec3) 1,
            |r⁻¹ * (φ (x - r • u) - φ x)| ≤ M₂ * r + M₁ := fun u hu ↦ by
          have hlin := htaylor r hr x u hu
          have hfd1 : |fderiv ℝ (φ : Vec3 → ℝ) x (-u)| ≤ M₁ := by
            have hu1 : ‖-u‖ ≤ 1 := by rw [norm_neg]; exact (mem_ball_zero_iff.mp hu).le
            calc |fderiv ℝ (φ : Vec3 → ℝ) x (-u)|
                = ‖fderiv ℝ (φ : Vec3 → ℝ) x (-u)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ (φ : Vec3 → ℝ) x‖ * ‖-u‖ := le_opNorm _ _
              _ ≤ M₁ * 1 := mul_le_mul (hM₁ x) hu1 (norm_nonneg _) hM₁_nn
              _ = M₁ := mul_one _
          linarith [abs_sub_abs_le_abs_sub (r⁻¹ * (φ (x - r • u) - φ x))
            (fderiv ℝ (φ : Vec3 → ℝ) x (-u))]
        refine ((hix1.norm.const_mul (spatialKerGradBound * (M₂ * r + M₁)))).mono' ?_ ?_
        · have hc1 : Continuous (fun u ↦ fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
              (r⁻¹ * (φ (x - r • u) - φ x))) :=
            ((((contDiff_spatialKer zero_lt_one).fderiv_right (m := 1) (by simp)).clm_apply
              contDiff_const).continuous).mul (continuous_const.mul
              ((hφ_cd.continuous.comp (continuous_const.sub (continuous_id.const_smul r))).sub
                continuous_const))
          exact (hc1.aestronglyMeasurable.mul
            ((hgm.comp_measurable (continuous_const.sub
              (continuous_id.const_smul r)).measurable).aestronglyMeasurable))
        · rw [ae_restrict_iff' measurableSet_ball]
          filter_upwards with u hu
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          calc |fderiv ℝ (spatialKer zero_lt_one) u (single j 1)| *
                |r⁻¹ * (φ (x - r • u) - φ x)| * |g' (x - r • u)|
              ≤ (spatialKerGradBound * (M₂ * r + M₁)) * |g' (x - r • u)| := by
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                exact mul_le_mul (norm_fderiv_spatialKer_one_le u j) (hcb u hu) (abs_nonneg _)
                  spatialKerGradBound_nonneg
            _ = spatialKerGradBound * (M₂ * r + M₁) * |g' (x - r • u)| := rfl
      have hint_R : IntegrableOn (fun u ↦ fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
          fderiv ℝ (φ : Vec3 → ℝ) x (-u) * g' x) (ball (0 : Vec3) 1) volume := by
        have hc : Continuous (fun u ↦ fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            fderiv ℝ (φ : Vec3 → ℝ) x (-u) * g' x) :=
          (((((contDiff_spatialKer zero_lt_one).fderiv_right (m := 1) (by simp)).clm_apply
            contDiff_const).continuous).mul
            ((fderiv ℝ (φ : Vec3 → ℝ) x).continuous.comp continuous_neg)).mul
            continuous_const
        exact (hc.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Vec3) 1)).mono_set ball_subset_closedBall
      rw [← integral_sub hint_L hint_R]
      have hnorm : |∫ u in ball (0 : Vec3) 1,
          (fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            (r⁻¹ * (φ (x - r • u) - φ x)) * g' (x - r • u) -
          fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            fderiv ℝ (φ : Vec3 → ℝ) x (-u) * g' x)| ≤
          ∫ u in ball (0 : Vec3) 1, |fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            (r⁻¹ * (φ (x - r • u) - φ x)) * g' (x - r • u) -
          fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            fderiv ℝ (φ : Vec3 → ℝ) x (-u) * g' x| := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans_eq
          (setIntegral_congr_fun measurableSet_ball fun _ _ ↦ Real.norm_eq_abs _)
      have hm_dom : ∫ u in ball (0 : Vec3) 1,
          |fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            (r⁻¹ * (φ (x - r • u) - φ x)) * g' (x - r • u) -
          fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
            fderiv ℝ (φ : Vec3 → ℝ) x (-u) * g' x| ≤
          ∫ u in ball (0 : Vec3) 1,
            ((spatialKerGradBound * (M₂ * r)) * |g' (x - r • u)| +
              (spatialKerGradBound * M₁) * |g' (x - r • u) - g' x|) := by
        refine setIntegral_mono_on (hint_L.sub hint_R).norm
          ((hix1.const_mul _).add (hix2.const_mul _)) measurableSet_ball fun u hu ↦ ?_
        have hsplit : fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
              (r⁻¹ * (φ (x - r • u) - φ x)) * g' (x - r • u) -
            fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
              fderiv ℝ (φ : Vec3 → ℝ) x (-u) * g' x =
            fderiv ℝ (spatialKer zero_lt_one) u (single j 1) *
              ((r⁻¹ * (φ (x - r • u) - φ x) - fderiv ℝ (φ : Vec3 → ℝ) x (-u)) *
                g' (x - r • u) +
              fderiv ℝ (φ : Vec3 → ℝ) x (-u) * (g' (x - r • u) - g' x)) := by ring
        have hfd1 : |fderiv ℝ (φ : Vec3 → ℝ) x (-u)| ≤ M₁ := by
          have hu1 : ‖-u‖ ≤ 1 := by rw [norm_neg]; exact (mem_ball_zero_iff.mp hu).le
          calc |fderiv ℝ (φ : Vec3 → ℝ) x (-u)|
              = ‖fderiv ℝ (φ : Vec3 → ℝ) x (-u)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ (φ : Vec3 → ℝ) x‖ * ‖-u‖ := le_opNorm _ _
            _ ≤ M₁ * 1 := mul_le_mul (hM₁ x) hu1 (norm_nonneg _) hM₁_nn
            _ = M₁ := mul_one _
        rw [hsplit, abs_mul]
        calc |fderiv ℝ (spatialKer zero_lt_one) u (single j 1)| *
              |(r⁻¹ * (φ (x - r • u) - φ x) - fderiv ℝ (φ : Vec3 → ℝ) x (-u)) *
                g' (x - r • u) +
              fderiv ℝ (φ : Vec3 → ℝ) x (-u) * (g' (x - r • u) - g' x)|
            ≤ spatialKerGradBound *
                (|(r⁻¹ * (φ (x - r • u) - φ x) - fderiv ℝ (φ : Vec3 → ℝ) x (-u)) *
                  g' (x - r • u)| +
                |fderiv ℝ (φ : Vec3 → ℝ) x (-u) * (g' (x - r • u) - g' x)|) := by
              refine mul_le_mul (norm_fderiv_spatialKer_one_le u j) (abs_add_le _ _)
                (abs_nonneg _) spatialKerGradBound_nonneg
          _ ≤ spatialKerGradBound *
                ((M₂ * r) * |g' (x - r • u)| + M₁ * |g' (x - r • u) - g' x|) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) spatialKerGradBound_nonneg
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (htaylor r hr x u hu) (abs_nonneg _)
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_right hfd1 (abs_nonneg _)
          _ = (spatialKerGradBound * (M₂ * r)) * |g' (x - r • u)| +
                (spatialKerGradBound * M₁) * |g' (x - r • u) - g' x| := by ring
      refine hnorm.trans (hm_dom.trans_eq ?_)
      rw [integral_add (hix1.const_mul _) (hix2.const_mul _),
        integral_const_mul, integral_const_mul]
    have hint_rhs1 :
        IntegrableOn (fun x ↦ ∫ u in ball (0 : Vec3) 1, |g' (x - r • u)|) U volume :=
      hint1_prod.integral_prod_left
    have hint_rhs2 : IntegrableOn (fun x ↦ ∫ u in ball (0 : Vec3) 1, |g' (x - r • u) - g' x|)
        U volume := hint2_prod.integral_prod_left
    rw [integral_congr_ae hcomm_ae]
    have hstep1 : ∫ x in U, |spatialComm Ω hr j (φ : Vec3 → ℝ) g' x -
          fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g' x| ≤
        (spatialKerGradBound * (M₂ * r)) *
          (∫ x in U, ∫ u in ball (0 : Vec3) 1, |g' (x - r • u)|) +
        (spatialKerGradBound * M₁) *
          (∫ x in U, ∫ u in ball (0 : Vec3) 1, |g' (x - r • u) - g' x|) := by
      have hmono := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        ((hint_rhs1.const_mul _).add (hint_rhs2.const_mul _)) hpt_bound
      dsimp only [Pi.add_apply] at hmono
      rwa [integral_add (hint_rhs1.const_mul _) (hint_rhs2.const_mul _),
        integral_const_mul, integral_const_mul] at hmono
    have hswap1 : ∫ x in U, ∫ u in ball (0 : Vec3) 1, |g' (x - r • u)| =
        ∫ u in ball (0 : Vec3) 1, ∫ x in U, |g' (x - r • u)| :=
      (integral_prod _ hint1_prod).symm.trans (integral_prod_symm _ hint1_prod)
    have hswap2 : ∫ x in U, ∫ u in ball (0 : Vec3) 1, |g' (x - r • u) - g' x| =
        ∫ u in ball (0 : Vec3) 1, ∫ x in U, |g' (x - r • u) - g' x| :=
      (integral_prod _ hint2_prod).symm.trans (integral_prod_symm _ hint2_prod)
    have hb1 : ∫ u in ball (0 : Vec3) 1, ∫ x in U, |g' (x - r • u)| ≤
        volume.real (ball (0 : Vec3) 1) *
          ((volume.real U) ^ (1 / 2 : ℝ) * ‖hg.toLp g‖) := by
      have hint_o := hint1_prod.integral_prod_right
      have hint_c :
          IntegrableOn (fun _ : Vec3 ↦ (volume.real U) ^ (1 / 2 : ℝ) * ‖hg.toLp g‖)
            (ball (0 : Vec3) 1) volume := integrableOn_const (hs := measure_ball_lt_top.ne)
      calc ∫ u in ball (0 : Vec3) 1, ∫ x in U, |g' (x - r • u)|
          ≤ ∫ _ in ball (0 : Vec3) 1, (volume.real U) ^ (1 / 2 : ℝ) * ‖hg.toLp g‖ :=
            setIntegral_mono_on hint_o hint_c measurableSet_ball fun u hu ↦
              (setIntegral_abs_le_sqrt_mul_norm hU_fin (hslice1 u hu).1).trans
                (mul_le_mul_of_nonneg_left (hslice1 u hu).2 (by positivity))
        _ = volume.real (ball (0 : Vec3) 1) *
              ((volume.real U) ^ (1 / 2 : ℝ) * ‖hg.toLp g‖) := by
            rw [setIntegral_const, smul_eq_mul]
    have hb2 : ∫ u in ball (0 : Vec3) 1, ∫ x in U, |g' (x - r • u) - g' x| ≤
        (volume.real U) ^ (1 / 2 : ℝ) * ∫ u in ball (0 : Vec3) 1,
          ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖ := by
      have hint_o := hint2_prod.integral_prod_right
      have hint_c : IntegrableOn (fun u ↦ (volume.real U) ^ (1 / 2 : ℝ) *
          ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖)
          (ball (0 : Vec3) 1) volume := by
        have hc : Continuous fun u ↦ (volume.real U) ^ (1 / 2 : ℝ) *
            ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖ :=
          continuous_const.mul
            (((MeasureTheory.Measure.continuous_translateLp (by norm_num) G_lp).comp
              (continuous_const_smul (-r))).sub continuous_const).norm
        exact (hc.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Vec3) 1)).mono_set ball_subset_closedBall
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_o hint_c measurableSet_ball fun u hu ↦ (hslice2 u hu).2
    calc ∫ x in U, |spatialComm Ω hr j (φ : Vec3 → ℝ) g' x -
            fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g' x|
        ≤ (spatialKerGradBound * (M₂ * r)) *
            (∫ x in U, ∫ u in ball (0 : Vec3) 1, |g' (x - r • u)|) +
          (spatialKerGradBound * M₁) *
            (∫ x in U, ∫ u in ball (0 : Vec3) 1, |g' (x - r • u) - g' x|) := hstep1
      _ = (spatialKerGradBound * (M₂ * r)) *
            (∫ u in ball (0 : Vec3) 1, ∫ x in U, |g' (x - r • u)|) +
          (spatialKerGradBound * M₁) *
            (∫ u in ball (0 : Vec3) 1, ∫ x in U, |g' (x - r • u) - g' x|) := by
          rw [hswap1, hswap2]
      _ ≤ (spatialKerGradBound * (M₂ * r)) *
            (volume.real (ball (0 : Vec3) 1) *
              ((volume.real U) ^ (1 / 2 : ℝ) * ‖hg.toLp g‖)) +
          (spatialKerGradBound * M₁) *
            ((volume.real U) ^ (1 / 2 : ℝ) * ∫ u in ball (0 : Vec3) 1,
              ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hb1
              (mul_nonneg spatialKerGradBound_nonneg (mul_nonneg hM₂_nn hr.le))
          · exact mul_le_mul_of_nonneg_left hb2 (mul_nonneg spatialKerGradBound_nonneg hM₁_nn)
      _ = volume.real (ball (0 : Vec3) 1) * spatialKerGradBound * M₂ *
            (volume.real U) ^ (1 / 2 : ℝ) * ‖hg.toLp g‖ * r +
          spatialKerGradBound * M₁ * (volume.real U) ^ (1 / 2 : ℝ) *
            ∫ u in ball (0 : Vec3) 1,
              ‖MeasureTheory.Measure.translateLp volume 2 (-r • u) G_lp - G_lp‖ := by ring

/-- $L^1(B(x_0, R))$ convergence of `spatialComm (euclidBall x₀ R₀) hr j φ g` to `(∂_j φ) g`
as `r → 0⁺` for `R < R₀`, `φ ∈ 𝓓(ℝ³)`, and `g ∈ L²(B(x_0, R_0))`. -/
theorem tendsto_setIntegral_abs_spatialComm_smooth {x₀ : Vec3} {R₀ R : ℝ} (hRR₀ : R < R₀)
    (j : Fin 3) (φ : 𝓓((⊤ : TopologicalSpace.Opens Vec3), ℝ))
    {g : Vec3 → ℝ} (hg : MemLp g 2 (volume.restrict (euclidBall x₀ R₀))) :
    Tendsto (fun r : ℝ ↦ ∫ x in euclidBall x₀ R,
        |(if hr : 0 < r then spatialComm (euclidBall x₀ R₀) hr j (φ : Vec3 → ℝ) g x else 0) -
          fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x|)
      (𝓝[>] 0) (nhds 0) := by
  refine tendsto_setIntegral_abs_spatialComm_smooth_of_compact (isOpen_euclidBall x₀ R₀)
    (isOpen_euclidBall x₀ R).measurableSet (isCompact_closedBall x₀ R)
    (by rw [euclidBall_def]; exact ball_subset_closedBall)
    (half_pos (sub_pos.mpr hRR₀)) ?_ j φ hg
  intro x hx y hy
  rw [mem_closedBall] at hx hy
  rw [euclidBall_def, mem_ball]
  linarith [dist_triangle y x x₀]

end PaperLib.Analysis.IncompressibleNavierStokesRegularity

end
