module

public import PaperLib.Analysis.FrequencyEnvelope.SmoothComposition

import PaperLib.Analysis.FractionalSobolev.Gagliardo
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Local Lipschitz Continuity, Spatial Chain Rule, and Tame Bounds for `compSmooth`

Building on `PaperLib.Analysis.FrequencyEnvelope.SmoothComposition`, this module establishes the
quantitative stability, differentiation, and higher-regularity propagation laws for smooth
real-differentiable composition `BesselPotentialSpace.compSmooth` (`u ↦ F ∘ u`) on `H^{s}(ℝ)`:

1. **`exists_norm_inclusion_compSmooth_sub_le`**: local `L²(ℝ)` Lipschitz continuity under uniform
   `L^∞` bounds (`s > 1/2`).
2. **`exists_norm_compSmooth_sub_le`**: local `H^{s}(ℝ)` Lipschitz continuity on bounded `H^{s}(ℝ)`
   balls (`s > 1/2`), proved via Fourier–Gagliardo second-difference contraction (`1/2 < s < 1`) and
   step-`1/4` weak-chain-rule induction (`s ≥ 1`).
3. **`derivCLM_compSmooth`**: classical spatial chain rule on `H^{s}(ℝ)` (`s > 3/2`).
4. **`exists_norm_compSmooth_tame_le`**: tame higher-regularity bound
   `‖compSmooth hσ F hF hF0 u‖ ≤ C * ‖u‖` on `{u ∈ H^{σ}(ℝ) : ‖inclusion hsσ u‖ ≤ M}`
   (`σ ≥ s > 3/2`), proved via Moser–Bony tame products and 1D derivative lifting.

## Main declarations

* `BesselPotentialSpace.exists_norm_inclusion_compSmooth_sub_le`: local `L²(ℝ)` Lipschitz bound for
  `compSmooth` (`s > 1/2`).
* `BesselPotentialSpace.exists_norm_compSmooth_sub_le`: local `H^{s}(ℝ)` Lipschitz bound for
  `compSmooth` (`s > 1/2`).
* `BesselPotentialSpace.derivCLM_compSmooth`: spatial chain rule for `compSmooth` (`s > 3/2`).
* `BesselPotentialSpace.exists_norm_compSmooth_tame_le`: tame `H^{σ}(ℝ)` bound for `compSmooth`
  (`σ ≥ s > 3/2`).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology ContinuousLinearMap Metric
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexInnerProductSpace ZeroAtInfty
  LineDeriv RealInnerProductSpace Real ContDiff

namespace BesselPotentialSpace

/-! ### Local Lipschitz Continuity, Chain Rule, and Tame Bounds for `compSmooth` -/

section SmoothCompositionLipschitzAndTame

private theorem ennreal_le_of_mul_le_mul_left'' {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul] at h1

private theorem realFracSobolev_of_isRealValued' {s : ℝ} (hs0 : 0 ≤ s) {u : H^{s}(ℝ)}
    (hu : u.IsRealValued) :
    ∃ ur : PaperLib.RealFracSobolev ℝ s, ur.toBessel = u ∧
      (ur.toLp : ℝ → ℝ) =ᵐ[volume] fun x ↦ (inclusion hs0 u).toLp x |>.re := by
  set u_re : Lp ℝ 2 (volume : Measure ℝ) := Complex.reCLM.compLp (inclusion hs0 u).toLp
  have him := (isRealValued_iff_im_inclusion_ae_eq_zero hs0 u).1 hu
  have hEq : Complex.ofRealCLM.compLp u_re = (inclusion hs0 u).toLp := Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp u_re,
      Complex.reCLM.coeFn_compLp (inclusion hs0 u).toLp, him] with x h₁ h₂ h₃
    rw [h₁, h₂, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    exact Complex.ext rfl ((Complex.ofReal_im _).trans h₃.symm)
  have hsob : MemSobolev s 2 (Complex.ofRealCLM.compLp u_re : 𝓢'(ℝ, ℂ)) := by
    rw [hEq, toDistr_toLp_inclusion hs0 u]
    exact u.memSobolev_toDistr
  refine ⟨⟨u_re, hsob⟩, ?_, Complex.reCLM.coeFn_compLp (inclusion hs0 u).toLp⟩
  exact BesselPotentialSpace.ext (by
    rw [PaperLib.RealFracSobolev.toDistr_toBessel, hEq, toDistr_toLp_inclusion hs0 u])

private theorem inclusion_mulOfAbsLtCLM_toLp_ae' {s r : ℝ}
    (h : (Module.finrank ℝ ℝ : ℝ) + 2 * |r| < 2 * s) (hr0 : 0 ≤ r) (u : H^{s}(ℝ)) (v : H^{r}(ℝ)) :
    ((inclusion hr0 (mulOfAbsLtCLM h u v)).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ toZeroAtInftyCLM (by linarith [abs_nonneg r]) u x *
        (inclusion hr0 v).toLp x := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by linarith [abs_nonneg r]
  have hrs : r ≤ s := by
    rw [Module.finrank_self, Nat.cast_one, abs_of_nonneg hr0] at h; linarith
  have htoLp_cont : Continuous (fun w : H^{0}(ℝ) ↦ w.toLp) := by
    have heq : (fun w : H^{0}(ℝ) ↦ w.toLp) = ⇑(toLpₗᵢ ℝ ℂ 0 2) :=
      funext fun w ↦ (toLpₗᵢ_apply w).symm
    rw [heq]; exact (toLpₗᵢ ℝ ℂ 0 2).continuous
  have hL_cont : Continuous (fun w : H^{r}(ℝ) ↦ (inclusion hr0 (mulOfAbsLtCLM h u w)).toLp) :=
    (htoLp_cont.comp (inclusion hr0).continuous).comp (mulOfAbsLtCLM h u).continuous
  set u_inf : Lp ℂ ∞ (volume : Measure ℝ) := toLinftyCLM hs' u
  let R_map : H^{r}(ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun w ↦
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 u_inf (inclusion hr0 w).toLp
  have hR_cont : Continuous R_map :=
    ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 u_inf).continuous.comp
      (htoLp_cont.comp (inclusion hr0).continuous)
  have heq : (inclusion hr0 (mulOfAbsLtCLM h u v)).toLp = R_map v := by
    refine congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) (p := 2) r
      ENNReal.ofNat_ne_top).equalizer hL_cont hR_cont (funext fun ψ ↦ ?_)) v
    set ws : H^{s}(ℝ) := SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ
    have hinc : SchwartzMap.toBesselPotentialSpaceCLM r 2 ψ = inclusion hrs ws :=
      (inclusion_toBesselPotentialSpaceCLM hrs ψ).symm
    change (inclusion hr0 (mulOfAbsLtCLM h u (SchwartzMap.toBesselPotentialSpaceCLM r 2 ψ))).toLp =
      R_map (SchwartzMap.toBesselPotentialSpaceCLM r 2 ψ)
    rw [hinc, mulOfAbsLtCLM_inclusion h hrs u ws, inclusion_inclusion]
    refine Lp.ext ?_
    have hws_ae : ((inclusion hr0 (inclusion hrs ws)).toLp : ℝ → ℂ) =ᵐ[volume]
        (toZeroAtInftyCLM hs' ws : ℝ → ℂ) := by
      rw [inclusion_inclusion]
      exact inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' (by linarith : (0 : ℝ) ≤ s) ws
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' (by linarith : (0 : ℝ) ≤ s)
        (mulCLM hs' u ws),
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2) u_inf
        (inclusion hr0 (inclusion hrs ws)).toLp,
      coeFn_toLinftyCLM hs' u, hws_ae] with x h1 h2 h3 h4
    simp only [mul_apply'] at h2
    rw [h1, toZeroAtInftyCLM_mulCLM]
    change _ = ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 u_inf
      (inclusion hr0 (inclusion hrs ws)).toLp : ℝ → ℂ) x
    rw [holderL_apply_apply, h2, h3, h4]
  rw [heq]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2) u_inf
      (inclusion hr0 v).toLp, coeFn_toLinftyCLM hs' u] with x h1 h2
  simp only [mul_apply'] at h1
  change ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 u_inf (inclusion hr0 v).toLp : ℝ → ℂ)
    x = _
  rw [holderL_apply_apply, h1, h2]

private def smoothCutoffComp' (F : ℂ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  let r₀ : ℝ := max R 0
  let χ : ContDiffBump (0 : ℂ) := ⟨r₀ + 1, r₀ + 2, by positivity, by linarith⟩
  (χ z : ℂ) * F z

private theorem smoothCutoffComp'_eq_of_norm_le (F : ℂ → ℂ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R + 1) :
    smoothCutoffComp' F R z = F z := by
  dsimp only [smoothCutoffComp']
  set r₀ : ℝ := max R 0
  set χ : ContDiffBump (0 : ℂ) := ⟨r₀ + 1, r₀ + 2, by positivity, by linarith⟩
  have hz' : z ∈ closedBall (0 : ℂ) χ.rIn := by
    rw [mem_closedBall_zero_iff]
    exact hz.trans (by dsimp [χ, r₀]; linarith [le_max_left R 0])
  rw [χ.one_of_mem_closedBall hz', Complex.ofReal_one, one_mul]

private theorem contDiff_smoothCutoffComp' {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (R : ℝ) :
    ContDiff ℝ ∞ (smoothCutoffComp' F R) := by
  unfold smoothCutoffComp'
  set r₀ : ℝ := max R 0
  set χ : ContDiffBump (0 : ℂ) := ⟨r₀ + 1, r₀ + 2, by positivity, by linarith⟩
  exact (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hF

/-- Global derivative and Lipschitz bounds for `smoothCutoffComp' F R`. -/
private theorem exists_lipschitz_and_fderiv_lipschitz_smoothCutoffComp' {F : ℂ → ℂ}
    (hF : ContDiff ℝ ∞ F) (R : ℝ) :
    ∃ (L K : ℝ), 0 ≤ L ∧ 0 ≤ K ∧
      (∀ z : ℂ, ‖fderiv ℝ (smoothCutoffComp' F R) z‖ ≤ L) ∧
      (∀ z w : ℂ, ‖smoothCutoffComp' F R z - smoothCutoffComp' F R w‖ ≤ L * ‖z - w‖) ∧
      (∀ z w : ℂ, ‖fderiv ℝ (smoothCutoffComp' F R) z - fderiv ℝ (smoothCutoffComp' F R) w‖ ≤
        K * ‖z - w‖) := by
  set FR := smoothCutoffComp' F R
  have hFR : ContDiff ℝ ∞ FR := contDiff_smoothCutoffComp' hF R
  set r₀ : ℝ := max R 0
  have hsupp : ∀ z : ℂ, r₀ + 2 ≤ ‖z‖ → FR z = 0 := fun z hz ↦ by
    dsimp only [FR, smoothCutoffComp']
    set χ : ContDiffBump (0 : ℂ) := ⟨r₀ + 1, r₀ + 2, by positivity, by linarith⟩
    have h0 : χ z = 0 := χ.zero_of_le_dist (by simpa [χ] using hz)
    simp [h0]
  have hDF : ContDiff ℝ ∞ (fun z : ℂ ↦ fderiv ℝ FR z) := hFR.fderiv_right (m := ∞) (by simp)
  have hD2F_cont : Continuous (fun z : ℂ ↦ fderiv ℝ (fun y ↦ fderiv ℝ FR y) z) :=
    (hDF.fderiv_right (m := 0) (by simp)).continuous
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) (r₀ + 3)).exists_bound_of_continuousOn
    hDF.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : ℂ) (r₀ + 3)).exists_bound_of_continuousOn
    hD2F_cont.continuousOn
  set L : ℝ := max B₁ 0
  set K : ℝ := max B₂ 0
  have hL0 : 0 ≤ L := le_max_right B₁ 0
  have hK0 : 0 ≤ K := le_max_right B₂ 0
  have hFR_zero_ev : ∀ z : ℂ, z ∉ closedBall (0 : ℂ) (r₀ + 3) →
      FR =ᶠ[𝓝 z] (fun _ : ℂ ↦ (0 : ℂ)) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, not_le] at hz
    have hball : (closedBall (0 : ℂ) (r₀ + 2))ᶜ ∈ 𝓝 z :=
      isClosed_closedBall.isOpen_compl.mem_nhds (by
        rw [Set.mem_compl_iff, mem_closedBall_zero_iff]; linarith)
    filter_upwards [hball] with w hw
    rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
    exact hsupp w hw.le
  have hbd₁ : ∀ z : ℂ, ‖fderiv ℝ FR z‖ ≤ L := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) (r₀ + 3)
    · exact (hB₁ z hz).trans (le_max_left B₁ 0)
    · have hfd0 : fderiv ℝ FR z = 0 := by
        rw [(hFR_zero_ev z hz).fderiv_eq, fderiv_const_apply]
      rw [hfd0, norm_zero]; exact hL0
  have hbd₂ : ∀ z : ℂ, ‖fderiv ℝ (fun y ↦ fderiv ℝ FR y) z‖ ≤ K := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) (r₀ + 3)
    · exact (hB₂ z hz).trans (le_max_left B₂ 0)
    · rw [mem_closedBall_zero_iff, not_le] at hz
      have hball : (closedBall (0 : ℂ) (r₀ + 5 / 2))ᶜ ∈ 𝓝 z :=
        isClosed_closedBall.isOpen_compl.mem_nhds (by
          rw [Set.mem_compl_iff, mem_closedBall_zero_iff]; linarith)
      have hDF_zero_ev : (fun y : ℂ ↦ fderiv ℝ FR y) =ᶠ[𝓝 z] (fun _ : ℂ ↦ 0) := by
        filter_upwards [hball] with w hw
        rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
        have hw_ev : FR =ᶠ[𝓝 w] (fun _ : ℂ ↦ (0 : ℂ)) := by
          have hb2 : (closedBall (0 : ℂ) (r₀ + 2))ᶜ ∈ 𝓝 w :=
            isClosed_closedBall.isOpen_compl.mem_nhds (by
              rw [Set.mem_compl_iff, mem_closedBall_zero_iff]; linarith)
          filter_upwards [hb2] with y hy
          rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
          exact hsupp y hy.le
        rw [hw_ev.fderiv_eq, fderiv_const_apply]
      have hfd20 : fderiv ℝ (fun y ↦ fderiv ℝ FR y) z = 0 := by
        rw [hDF_zero_ev.fderiv_eq, fderiv_const_apply]
      rw [hfd20, norm_zero]; exact hK0
  refine ⟨L, K, hL0, hK0, hbd₁, fun z w ↦ ?_, fun z w ↦ ?_⟩
  · simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hFR.differentiable (by simp)) y) (fun y _ ↦ hbd₁ y) (Set.mem_univ w)
      (Set.mem_univ z)
  · simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hDF.differentiable (by simp)) y) (fun y _ ↦ hbd₂ y) (Set.mem_univ w)
      (Set.mem_univ z)

private theorem realPartRCLM_apply_eq' (s : ℝ) (u : H^{s}(ℝ)) :
    realPartRCLM s u = ((2⁻¹ : ℝ) : ℂ) • (u + complexConjRCLM s u) := by
  have hsum : u = realPartRCLM s u + Complex.I • imagPartRCLM s u :=
    (realPartRCLM_add_I_smul_imagPartRCLM s u).symm
  have hext : ∀ {a b : H^{s}(ℝ)},
      (𝓕 a.toLp : Lp ℂ 2 (volume : Measure ℝ)) = (𝓕 b.toLp : Lp ℂ 2 (volume : Measure ℝ)) →
      a = b := fun h ↦ injective_toLp ℝ ℂ s 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective h)
  have hconj_real : ∀ v : H^{s}(ℝ), v.IsRealValued → complexConjRCLM s v = v := fun v hv ↦
    hext <| Lp.ext <| by
      filter_upwards [fourier_toLp_complexConjRCLM s v, isRealValued_iff.1 hv] with ξ h1 h2
      rw [h1, ← h2, star_star]
  have hconj_r : complexConjRCLM s (realPartRCLM s u) = realPartRCLM s u :=
    hconj_real _ (IsRealValued.realPartRCLM u)
  have hconj_i : complexConjRCLM s (imagPartRCLM s u) = imagPartRCLM s u :=
    hconj_real _ (IsRealValued.imagPartRCLM u)
  have hconj_I : complexConjRCLM s (Complex.I • imagPartRCLM s u) =
      -(Complex.I • imagPartRCLM s u) :=
    hext <| Lp.ext <| by
      rw [toLp_neg, FourierTransform.fourier_neg, toLp_smul, FourierTransform.fourier_smul]
      have hsmul_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)
        ).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_smul Complex.I (𝓕 (imagPartRCLM s u).toLp))
      have h2' : (𝓕 (Complex.I • imagPartRCLM s u).toLp : Lp ℂ 2 (volume : Measure ℝ)) =
          Complex.I • 𝓕 (imagPartRCLM s u).toLp := by
        rw [toLp_smul, FourierTransform.fourier_smul]
      filter_upwards [fourier_toLp_complexConjRCLM s (Complex.I • imagPartRCLM s u),
        hsmul_neg, fourier_toLp_complexConjRCLM s (imagPartRCLM s u),
        Lp.coeFn_neg (Complex.I • 𝓕 (imagPartRCLM s u).toLp),
        Lp.coeFn_smul Complex.I (𝓕 (imagPartRCLM s u).toLp)] with ξ h1 h2 h3 h4 h5
      dsimp only [Function.comp_apply] at h2
      rw [h1, h2', h2, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I]
      change -Complex.I * star ((𝓕 (imagPartRCLM s u).toLp : Lp ℂ 2 volume) (-ξ)) = _
      rw [← h3, hconj_i, h4, Pi.neg_apply, h5, Pi.smul_apply, smul_eq_mul]; ring
  have hcu : complexConjRCLM s u = realPartRCLM s u - Complex.I • imagPartRCLM s u := by
    conv_lhs => rw [hsum]
    rw [map_add, hconj_r, hconj_I, sub_eq_add_neg]
  have h2 : u + complexConjRCLM s u = (2 : ℂ) • realPartRCLM s u := by
    rw [hcu]
    conv_lhs => enter [1]; rw [hsum]
    rw [two_smul]; abel
  rw [h2, smul_smul]; norm_num

private theorem imagPartRCLM_apply_eq' (s : ℝ) (u : H^{s}(ℝ)) :
    imagPartRCLM s u = ((-(2⁻¹ : ℝ) : ℝ) : ℂ) • (Complex.I • (u - complexConjRCLM s u)) := by
  have hsum : u = realPartRCLM s u + Complex.I • imagPartRCLM s u :=
    (realPartRCLM_add_I_smul_imagPartRCLM s u).symm
  have hsub1 : u - realPartRCLM s u = Complex.I • imagPartRCLM s u :=
    sub_eq_of_eq_add' hsum
  have h2 : (2 : ℂ) • realPartRCLM s u = u + complexConjRCLM s u := by
    rw [realPartRCLM_apply_eq', smul_smul]; norm_num
  have hsub2 : u - complexConjRCLM s u = (2 : ℂ) • (u - realPartRCLM s u) := by
    rw [smul_sub, h2, two_smul]; abel
  rw [hsub2, hsub1, smul_smul, smul_smul, smul_smul]
  have hc : ((-(2⁻¹ : ℝ) : ℝ) : ℂ) * Complex.I * 2 * Complex.I = 1 := by
    calc ((-(2⁻¹ : ℝ) : ℝ) : ℂ) * Complex.I * 2 * Complex.I
        = -(Complex.I * Complex.I) * ((2⁻¹ : ℝ) * 2) := by push_cast; ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  rw [hc, one_smul]

private theorem inclusion_realPartRCLM' {r s : ℝ} (hrs : r ≤ s) (u : H^{s}(ℝ)) :
    inclusion hrs (realPartRCLM s u) = realPartRCLM r (inclusion hrs u) := by
  rw [realPartRCLM_apply_eq', realPartRCLM_apply_eq', map_smul, map_add,
    inclusion_complexConjRCLM]

private theorem inclusion_imagPartRCLM' {r s : ℝ} (hrs : r ≤ s) (u : H^{s}(ℝ)) :
    inclusion hrs (imagPartRCLM s u) = imagPartRCLM r (inclusion hrs u) := by
  rw [imagPartRCLM_apply_eq', imagPartRCLM_apply_eq', map_smul, map_smul, map_sub,
    inclusion_complexConjRCLM]

/-- Four-point second-difference bound for a `C¹` map `G : ℂ → ℂ` with `‖DG‖ ≤ L` and
`Lip(DG) ≤ K`:
`‖(G z' - G w') - (G z - G w)‖ ≤ L * ‖(z' - w') - (z - w)‖ + K * ‖z' - z‖ * ‖z - w‖`. -/
private theorem norm_sub_sub_le_of_fderiv_lipschitz {G : ℂ → ℂ} (hG : Differentiable ℝ G)
    {L K : ℝ} (hDG_bd : ∀ y : ℂ, ‖fderiv ℝ G y‖ ≤ L)
    (hDG_lip : ∀ y₁ y₂ : ℂ, ‖fderiv ℝ G y₁ - fderiv ℝ G y₂‖ ≤ K * ‖y₁ - y₂‖)
    (z' w' z w : ℂ) :
    ‖(G z' - G w') - (G z - G w)‖ ≤
      L * ‖(z' - w') - (z - w)‖ + K * ‖z' - z‖ * ‖z - w‖ := by
  have h1 : ‖G (w + (z' - z)) - G w'‖ ≤ L * ‖(z' - w') - (z - w)‖ := by
    have heq : (w + (z' - z)) - w' = (z' - w') - (z - w) := by abel
    rw [← heq]
    simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hG y) (fun y _ ↦ hDG_bd y) (Set.mem_univ w') (Set.mem_univ (w + (z' - z)))
  set H : ℂ → ℂ := fun y ↦ G (y + (z' - z)) - G y
  have hH_diff : ∀ y : ℂ, HasFDerivAt H (fderiv ℝ G (y + (z' - z)) - fderiv ℝ G y) y := fun y ↦ by
    have hshift : HasFDerivAt (fun x : ℂ ↦ x + (z' - z)) (ContinuousLinearMap.id ℝ ℂ) y :=
      (hasFDerivAt_id y).add_const (z' - z)
    have hcomp : HasFDerivAt (fun x : ℂ ↦ G (x + (z' - z))) (fderiv ℝ G (y + (z' - z))) y := by
      simpa [Function.comp_def, ContinuousLinearMap.comp_id] using
        (hG (y + (z' - z))).hasFDerivAt.comp y hshift
    exact hcomp.sub (hG y).hasFDerivAt
  have hH_bd : ∀ y : ℂ, ‖fderiv ℝ H y‖ ≤ K * ‖z' - z‖ := fun y ↦ by
    rw [(hH_diff y).fderiv]
    simpa [add_sub_cancel_left] using hDG_lip (y + (z' - z)) y
  have h2 : ‖H z - H w‖ ≤ (K * ‖z' - z‖) * ‖z - w‖ := by
    simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hH_diff y).differentiableAt) (fun y _ ↦ hH_bd y) (Set.mem_univ w)
      (Set.mem_univ z)
  have hHz_sub : H z - H w = (G z' - G z) - (G (w + (z' - z)) - G w) := by
    dsimp only [H]
    rw [show z + (z' - z) = z' by abel]
  have hident : (G z' - G w') - (G z - G w) =
      (H z - H w) + (G (w + (z' - z)) - G w') := by
    rw [hHz_sub]; abel
  rw [hident]
  calc ‖(H z - H w) + (G (w + (z' - z)) - G w')‖
      ≤ ‖H z - H w‖ + ‖G (w + (z' - z)) - G w'‖ := norm_add_le _ _
    _ ≤ L * ‖(z' - w') - (z - w)‖ + K * ‖z' - z‖ * ‖z - w‖ := by linarith [h1, h2]

/-- **Local `L²(ℝ)` Lipschitz bound for `compSmooth`** (`s > 1/2`):
on sets where `‖toZeroAtInftyCLM hs' u‖ ≤ R` and `‖toZeroAtInftyCLM hs' v‖ ≤ R`,
`‖inclusion hs0 (compSmooth hs F hF hF0 u - compSmooth hs F hF hF0 v)‖ ≤
L * ‖inclusion hs0 (u - v)‖`. -/
theorem exists_norm_inclusion_compSmooth_sub_le {s : ℝ} (hs : 1 < 2 * s)
    (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : H^{s}(ℝ),
      ‖toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) u‖ ≤ R →
      ‖toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) v‖ ≤ R →
      ‖inclusion (by linarith : (0 : ℝ) ≤ s)
          (compSmooth hs F hF hF0 u - compSmooth hs F hF hF0 v)‖ ≤
        L * ‖inclusion (by linarith : (0 : ℝ) ≤ s) (u - v)‖ := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  have hs0 : (0 : ℝ) ≤ s := by linarith
  obtain ⟨L, _, hL0, _, _, hLip, _⟩ := exists_lipschitz_and_fderiv_lipschitz_smoothCutoffComp' hF R
  refine ⟨L, hL0, fun u v huR hvR ↦ ?_⟩
  set w := compSmooth hs F hF hF0 u - compSmooth hs F hF hF0 v
  have hw_ae : ((inclusion hs0 w).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ smoothCutoffComp' F R (toZeroAtInftyCLM hs' u x) -
        smoothCutoffComp' F R (toZeroAtInftyCLM hs' v x) := by
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 w] with x hx
    rw [hx, map_sub, FunLike.coe_sub, Pi.sub_apply,
      toZeroAtInftyCLM_compSmooth, toZeroAtInftyCLM_compSmooth]
    have hux : ‖toZeroAtInftyCLM hs' u x‖ ≤ R + 1 := by
      have hle : ‖toZeroAtInftyCLM hs' u x‖ ≤ ‖toZeroAtInftyCLM hs' u‖ := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs' u).toBCF x
      linarith [huR]
    have hvx : ‖toZeroAtInftyCLM hs' v x‖ ≤ R + 1 := by
      have hle : ‖toZeroAtInftyCLM hs' v x‖ ≤ ‖toZeroAtInftyCLM hs' v‖ := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs' v).toBCF x
      linarith [hvR]
    rw [smoothCutoffComp'_eq_of_norm_le F hux, smoothCutoffComp'_eq_of_norm_le F hvx]
  have huv_ae := inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 (u - v)
  rw [← norm_toLp_eq (inclusion hs0 w), ← norm_toLp_eq (inclusion hs0 (u - v)), Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc eLpNorm (inclusion hs0 w).toLp 2 volume
      ≤ eLpNorm (fun x : ℝ ↦ L * ‖(inclusion hs0 (u - v)).toLp x‖) 2 volume :=
        eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _)
          ((hw_ae.and huv_ae).mono fun x ⟨hx1, hx2⟩ ↦ by
            rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity), hx1]
            have hsub : toZeroAtInftyCLM hs' u x - toZeroAtInftyCLM hs' v x =
                (inclusion hs0 (u - v)).toLp x := by
              rw [hx2, map_sub, FunLike.coe_sub, Pi.sub_apply]
            exact ENNReal.ofReal_le_ofReal (by rw [← hsub]; exact hLip _ _))
    _ = ENNReal.ofReal L * eLpNorm (fun x : ℝ ↦ ‖(inclusion hs0 (u - v)).toLp x‖) 2 volume := by
        have hc := eLpNorm_const_smul L (fun x : ℝ ↦ ‖(inclusion hs0 (u - v)).toLp x‖)
          (p := 2) (μ := (volume : Measure ℝ))
        simpa [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal hL0] using hc
    _ = ENNReal.ofReal (L * ‖(inclusion hs0 (u - v)).toLp‖) := by
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _), ENNReal.ofReal_mul hL0,
          ofReal_norm, ← Lp.eNorm_def]

private theorem ennreal_sq_bound {a b c d₁ d₂ u₁ u₂ L K : ℝ}
    (hproj : |a| ≤ L * b + K * c)
    (hb : b ^ 2 = d₁ ^ 2 + d₂ ^ 2) (hc : c ^ 2 = u₁ ^ 2 + u₂ ^ 2) :
    ‖a‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * L ^ 2) * (‖d₁‖ₑ ^ 2 + ‖d₂‖ₑ ^ 2) +
      ENNReal.ofReal (2 * K ^ 2) * (‖u₁‖ₑ ^ 2 + ‖u₂‖ₑ ^ 2) := by
  have hsq : a ^ 2 ≤ 2 * L ^ 2 * (d₁ ^ 2 + d₂ ^ 2) + 2 * K ^ 2 * (u₁ ^ 2 + u₂ ^ 2) := by
    have h1 : |a| ^ 2 ≤ (L * b + K * c) ^ 2 := pow_le_pow_left₀ (abs_nonneg a) hproj 2
    rw [sq_abs] at h1
    have h2 : (L * b + K * c) ^ 2 ≤ 2 * (L * b) ^ 2 + 2 * (K * c) ^ 2 := by
      nlinarith [sq_nonneg (L * b - K * c)]
    calc a ^ 2 ≤ 2 * (L * b) ^ 2 + 2 * (K * c) ^ 2 := h1.trans h2
      _ = 2 * L ^ 2 * b ^ 2 + 2 * K ^ 2 * c ^ 2 := by ring
      _ = 2 * L ^ 2 * (d₁ ^ 2 + d₂ ^ 2) + 2 * K ^ 2 * (u₁ ^ 2 + u₂ ^ 2) := by rw [hb, hc]
  have he : ∀ r : ℝ, ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := fun r ↦ by
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]
  rw [he, he, he, he, he,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hsq

/-- Base range `1/2 < s < 1` local `H^{s}(ℝ)` Lipschitz bound for `compSmooth` via Fourier–Gagliardo
and `norm_sub_sub_le_of_fderiv_lipschitz`. -/
private theorem exists_norm_compSmooth_sub_le_of_lt_one {s : ℝ} (hs : 1 < 2 * s) (hs1 : s < 1)
    {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H^{s}(ℝ), ‖u‖ ≤ M → ‖v‖ ≤ M →
      ‖compSmooth hs F hF hF0 u - compSmooth hs F hF hF0 v‖ ≤ C * ‖u - v‖ := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  have hs0_pos : 0 < s := by linarith
  have hs0 : (0 : ℝ) ≤ s := hs0_pos.le
  let C_inf : ℝ := ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs'‖
  let R : ℝ := C_inf * M
  have hR0 : 0 ≤ R := by dsimp only [R, C_inf]; positivity
  let FR := smoothCutoffComp' F R
  have hFR : ContDiff ℝ ∞ FR := contDiff_smoothCutoffComp' hF R
  obtain ⟨L, K, hL0, hK0, hDF_bd, _, hDLip⟩ :=
    exists_lipschitz_and_fderiv_lipschitz_smoothCutoffComp' hF R
  obtain ⟨L₂, hL₂0, hL₂⟩ := exists_norm_inclusion_compSmooth_sub_le hs F hF hF0 R
  let S_pi : ℝ := Real.sqrt (1 + (2 * Real.pi) ^ (2 * s))
  have hSpi_pos : 0 < S_pi := Real.sqrt_pos.2 (by positivity)
  let C_tot : ℝ := 12 * S_pi * (L + L₂ + K * C_inf * M)
  have hCtot_nn : 0 ≤ C_tot := by
    dsimp only [C_tot]
    have : 0 ≤ C_inf := norm_nonneg _
    positivity
  refine ⟨C_tot, hCtot_nn, fun u v huM hvM ↦ ?_⟩
  have huR : ‖toZeroAtInftyCLM hs' u‖ ≤ R :=
    ((toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs').le_opNorm u).trans
      (mul_le_mul_of_nonneg_left huM (norm_nonneg _))
  have hvR : ‖toZeroAtInftyCLM hs' v‖ ≤ R :=
    ((toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs').le_opNorm v).trans
      (mul_le_mul_of_nonneg_left hvM (norm_nonneg _))
  let w := compSmooth hs F hF hF0 u - compSmooth hs F hF hF0 v
  let d := u - v
  obtain ⟨dr, hdr_b, hdr_ae⟩ := realFracSobolev_of_isRealValued' hs0 (IsRealValued.realPartRCLM d)
  obtain ⟨di, hdi_b, hdi_ae⟩ := realFracSobolev_of_isRealValued' hs0 (IsRealValued.imagPartRCLM d)
  obtain ⟨ur, hur_b, hur_ae⟩ := realFracSobolev_of_isRealValued' hs0 (IsRealValued.realPartRCLM u)
  obtain ⟨ui, hui_b, hui_ae⟩ := realFracSobolev_of_isRealValued' hs0 (IsRealValued.imagPartRCLM u)
  obtain ⟨wr, hwr_b, hwr_ae⟩ := realFracSobolev_of_isRealValued' hs0 (IsRealValued.realPartRCLM w)
  obtain ⟨wi, hwi_b, hwi_ae⟩ := realFracSobolev_of_isRealValued' hs0 (IsRealValued.imagPartRCLM w)
  let u_c := toZeroAtInftyCLM hs' u
  let v_c := toZeroAtInftyCLM hs' v
  have hdc_norm : ∀ x : ℝ, ‖u_c x - v_c x‖ ≤ C_inf * ‖d‖ := fun x ↦ by
    have hsub : u_c x - v_c x = toZeroAtInftyCLM hs' d x := by simp [u_c, v_c, d]
    rw [hsub]
    calc ‖toZeroAtInftyCLM hs' d x‖ ≤ ‖toZeroAtInftyCLM hs' d‖ := by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs' d).toBCF x
      _ ≤ C_inf * ‖d‖ := (toZeroAtInftyCLM hs').le_opNorm d
  have h_re_im_ae : ∀ (z : H^{s}(ℝ)) (zr zi : PaperLib.RealFracSobolev ℝ s),
      (zr.toLp : ℝ → ℝ) =ᵐ[volume] (fun x ↦ ((inclusion hs0 (realPartRCLM s z)).toLp x).re) →
      (zi.toLp : ℝ → ℝ) =ᵐ[volume] (fun x ↦ ((inclusion hs0 (imagPartRCLM s z)).toLp x).re) →
      ∀ᵐ x ∂(volume : Measure ℝ),
        (toZeroAtInftyCLM hs' z x).re = zr.toLp x ∧ (toZeroAtInftyCLM hs' z x).im = zi.toLp x := by
    intro z zr zi hzr_ae hzi_ae
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 (realPartRCLM s z),
      inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 (imagPartRCLM s z),
      hzr_ae, hzi_ae] with x h1 h2 h3 h4
    rw [h3, h1, toZeroAtInftyCLM_realPartRCLM, Complex.ofReal_re,
      h4, h2, toZeroAtInftyCLM_imagPartRCLM, Complex.ofReal_re]
    exact ⟨rfl, rfl⟩
  have hu_decomp := h_re_im_ae u ur ui hur_ae hui_ae
  have hd_decomp := h_re_im_ae d dr di hdr_ae hdi_ae
  have hw_decomp := h_re_im_ae w wr wi hwr_ae hwi_ae
  have hw_c_eq : ∀ x : ℝ, toZeroAtInftyCLM hs' w x = FR (u_c x) - FR (v_c x) := fun x ↦ by
    have hux : ‖u_c x‖ ≤ R + 1 := by
      have hle : ‖u_c x‖ ≤ ‖u_c‖ := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm u_c.toBCF x
      linarith [huR, hR0]
    have hvx : ‖v_c x‖ ≤ R + 1 := by
      have hle : ‖v_c x‖ ≤ ‖v_c‖ := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm v_c.toBCF x
      linarith [hvR, hR0]
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply,
      toZeroAtInftyCLM_compSmooth, toZeroAtInftyCLM_compSmooth]
    exact congrArg₂ Sub.sub (smoothCutoffComp'_eq_of_norm_le F hux).symm
      (smoothCutoffComp'_eq_of_norm_le F hvx).symm
  have hw_L2 : ‖(inclusion hs0 w).toLp‖ ≤ L₂ * ‖d‖ := by
    rw [norm_toLp_eq]
    calc ‖inclusion hs0 w‖ ≤ L₂ * ‖inclusion hs0 d‖ := hL₂ u v huR hvR
      _ ≤ L₂ * ‖d‖ := by gcongr; exact norm_inclusion_apply_le hs0 d
  have hcomp_bound : ∀ (wz : PaperLib.RealFracSobolev ℝ s) (proj : ℂ →L[ℝ] ℝ),
      ‖proj‖ ≤ 1 →
      (wz.toLp : ℝ → ℝ) =ᵐ[volume] (fun x ↦ proj (FR (u_c x) - FR (v_c x))) →
      ‖wz.toLp‖ ≤ ‖(inclusion hs0 w).toLp‖ →
      ‖wz.toBessel‖ ≤ 6 * S_pi * (L + L₂ + K * C_inf * M) * ‖d‖ := by
    intro wz proj hproj_n hwz_ae hwz_L2
    have hsemi_le : wz.fracSeminormSq ≤
        2 * L ^ 2 * (dr.fracSeminormSq + di.fracSeminormSq) +
          2 * (K * C_inf * ‖d‖) ^ 2 * (ur.fracSeminormSq + ui.fracSeminormSq) := by
      have hgag_le : TauCeti.RealFracSobolev.gagliardoLIntegral s wz.toLp ≤
          ENNReal.ofReal (2 * L ^ 2) *
            (TauCeti.RealFracSobolev.gagliardoLIntegral s dr.toLp +
              TauCeti.RealFracSobolev.gagliardoLIntegral s di.toLp) +
          ENNReal.ofReal (2 * (K * C_inf * ‖d‖) ^ 2) *
            (TauCeti.RealFracSobolev.gagliardoLIntegral s ur.toLp +
              TauCeti.RealFracSobolev.gagliardoLIntegral s ui.toLp) := by
        simp only [TauCeti.RealFracSobolev.gagliardoLIntegral_def]
        have hm_sq : ∀ (f : Lp ℝ 2 volume) (h : ℝ),
            AEMeasurable (fun x : ℝ ↦ ‖f (x + h) - f x‖ₑ ^ 2) volume := fun f h ↦ by
          have hcomp_m : AEStronglyMeasurable (fun x : ℝ ↦ f (x + h)) volume :=
            (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
              (measurePreserving_add_right volume h).quasiMeasurePreserving
          exact (hcomp_m.sub (Lp.aestronglyMeasurable f)).eNorm.pow_const 2
        have hm_wh : ∀ (f : Lp ℝ 2 volume), Measurable fun h : ℝ ↦
            ‖h‖ₑ ^ (-((Module.finrank ℝ ℝ : ℝ) + 2 * s)) *
              ∫⁻ x : ℝ, ‖f (x + h) - f x‖ₑ ^ 2 := fun f ↦ by fun_prop
        have hm_wh_d : AEMeasurable
            (fun h : ℝ ↦ ENNReal.ofReal (2 * L ^ 2) *
              ((‖h‖ₑ ^ (-((Module.finrank ℝ ℝ : ℝ) + 2 * s)) *
                  ∫⁻ x : ℝ, ‖dr.toLp (x + h) - dr.toLp x‖ₑ ^ 2) +
                (‖h‖ₑ ^ (-((Module.finrank ℝ ℝ : ℝ) + 2 * s)) *
                  ∫⁻ x : ℝ, ‖di.toLp (x + h) - di.toLp x‖ₑ ^ 2))) volume :=
          AEMeasurable.const_mul
            (AEMeasurable.add (hm_wh dr.toLp).aemeasurable (hm_wh di.toLp).aemeasurable) _
        rw [← lintegral_add_left' (hm_wh dr.toLp).aemeasurable,
          ← lintegral_add_left' (hm_wh ur.toLp).aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_add_left' hm_wh_d]
        refine lintegral_mono fun h ↦ ?_
        have hinner : (∫⁻ x : ℝ, ‖wz.toLp (x + h) - wz.toLp x‖ₑ ^ 2) ≤
            ENNReal.ofReal (2 * L ^ 2) *
              ((∫⁻ x : ℝ, ‖dr.toLp (x + h) - dr.toLp x‖ₑ ^ 2) +
                (∫⁻ x : ℝ, ‖di.toLp (x + h) - di.toLp x‖ₑ ^ 2)) +
            ENNReal.ofReal (2 * (K * C_inf * ‖d‖) ^ 2) *
              ((∫⁻ x : ℝ, ‖ur.toLp (x + h) - ur.toLp x‖ₑ ^ 2) +
                (∫⁻ x : ℝ, ‖ui.toLp (x + h) - ui.toLp x‖ₑ ^ 2)) := by
          have hm_add_d : AEMeasurable
              (fun x : ℝ ↦ ENNReal.ofReal (2 * L ^ 2) *
                (‖dr.toLp (x + h) - dr.toLp x‖ₑ ^ 2 + ‖di.toLp (x + h) - di.toLp x‖ₑ ^ 2))
              volume :=
            AEMeasurable.const_mul (AEMeasurable.add (hm_sq dr.toLp h) (hm_sq di.toLp h)) _
          rw [← lintegral_add_left' (hm_sq dr.toLp h),
            ← lintegral_add_left' (hm_sq ur.toLp h),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_add_left' hm_add_d]
          refine lintegral_mono_ae ?_
          filter_upwards [hwz_ae,
            (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hwz_ae,
            hd_decomp,
            (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hd_decomp,
            hu_decomp,
            (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hu_decomp] with x
              hx1 hx2 ⟨hdr1, hdi1⟩ ⟨hdr2, hdi2⟩ ⟨hur1, hui1⟩ ⟨hur2, hui2⟩
          simp only [Function.comp_apply] at hx2
          rw [hx1, hx2, ← map_sub proj]
          have h4pt := norm_sub_sub_le_of_fderiv_lipschitz (hFR.differentiable (by simp))
            hDF_bd hDLip (u_c (x + h)) (v_c (x + h)) (u_c x) (v_c x)
          have hproj_sub : |proj ((FR (u_c (x + h)) - FR (v_c (x + h))) -
              (FR (u_c x) - FR (v_c x)))| ≤
              L * ‖(u_c (x + h) - v_c (x + h)) - (u_c x - v_c x)‖ +
                (K * C_inf * ‖d‖) * ‖u_c (x + h) - u_c x‖ := by
            have hp1 : |proj ((FR (u_c (x + h)) - FR (v_c (x + h))) -
                (FR (u_c x) - FR (v_c x)))| ≤
                ‖(FR (u_c (x + h)) - FR (v_c (x + h))) - (FR (u_c x) - FR (v_c x))‖ := by
              rw [← Real.norm_eq_abs]
              exact (proj.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hproj_n)
            have hp2 : K * ‖u_c (x + h) - u_c x‖ * ‖u_c x - v_c x‖ ≤
                (K * C_inf * ‖d‖) * ‖u_c (x + h) - u_c x‖ :=
              (mul_le_mul_of_nonneg_left (hdc_norm x) (mul_nonneg hK0 (norm_nonneg _))).trans_eq
                (by ring)
            exact hp1.trans (h4pt.trans (add_le_add le_rfl hp2))
          have hd_sq : ‖(u_c (x + h) - v_c (x + h)) - (u_c x - v_c x)‖ ^ 2 =
              (dr.toLp (x + h) - dr.toLp x) ^ 2 + (di.toLp (x + h) - di.toLp x) ^ 2 := by
            have h1 : u_c (x + h) - v_c (x + h) = toZeroAtInftyCLM hs' d (x + h) := by
              simp [u_c, v_c, d]
            have h2 : u_c x - v_c x = toZeroAtInftyCLM hs' d x := by simp [u_c, v_c, d]
            rw [h1, h2, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              hdr1, hdr2, hdi1, hdi2, ← sq, ← sq]
          have hu_sq : ‖u_c (x + h) - u_c x‖ ^ 2 =
              (ur.toLp (x + h) - ur.toLp x) ^ 2 + (ui.toLp (x + h) - ui.toLp x) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              hur1, hur2, hui1, hui2, ← sq, ← sq]
          exact ennreal_sq_bound hproj_sub hd_sq hu_sq
        let wh : ℝ≥0∞ := ‖h‖ₑ ^ (-((Module.finrank ℝ ℝ : ℝ) + 2 * s))
        have hmul_wh := mul_le_mul_of_nonneg_left hinner (bot_le : 0 ≤ wh)
        simpa only [wh, mul_add, mul_left_comm wh] using hmul_wh
      rw [TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs0_pos hs1 wz,
        TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs0_pos hs1 dr,
        TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs0_pos hs1 di,
        TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs0_pos hs1 ur,
        TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs0_pos hs1 ui] at hgag_le
      let gc := TauCeti.RealFracSobolev.gagliardoConst ℝ s
      have hrhs_eq :
          ENNReal.ofReal (2 * L ^ 2) *
              (gc * ENNReal.ofReal dr.fracSeminormSq + gc * ENNReal.ofReal di.fracSeminormSq) +
            ENNReal.ofReal (2 * (K * C_inf * ‖d‖) ^ 2) *
              (gc * ENNReal.ofReal ur.fracSeminormSq + gc * ENNReal.ofReal ui.fracSeminormSq) =
          gc * ENNReal.ofReal
            (2 * L ^ 2 * (dr.fracSeminormSq + di.fracSeminormSq) +
              2 * (K * C_inf * ‖d‖) ^ 2 * (ur.fracSeminormSq + ui.fracSeminormSq)) := by
        have hc1 : 0 ≤ 2 * L ^ 2 := by positivity
        have hc2 : 0 ≤ 2 * (K * C_inf * ‖d‖) ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
        rw [← mul_add gc, ← mul_add gc, ← mul_assoc, mul_comm (ENNReal.ofReal (2 * L ^ 2)) gc,
          mul_assoc, ← mul_assoc (ENNReal.ofReal (2 * (K * C_inf * ‖d‖) ^ 2)),
          mul_comm (ENNReal.ofReal (2 * (K * C_inf * ‖d‖) ^ 2)) gc, mul_assoc, ← mul_add gc,
          ← ENNReal.ofReal_add dr.fracSeminormSq_nonneg di.fracSeminormSq_nonneg,
          ← ENNReal.ofReal_add ur.fracSeminormSq_nonneg ui.fracSeminormSq_nonneg,
          ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2,
          ← ENNReal.ofReal_add (mul_nonneg hc1 (add_nonneg dr.fracSeminormSq_nonneg
            di.fracSeminormSq_nonneg)) (mul_nonneg hc2
            (add_nonneg ur.fracSeminormSq_nonneg ui.fracSeminormSq_nonneg))]
      rw [hrhs_eq] at hgag_le
      have hle_ofR := ennreal_le_of_mul_le_mul_left''
        (TauCeti.RealFracSobolev.gagliardoConst_pos (E := ℝ) s).ne'
        (TauCeti.RealFracSobolev.gagliardoConst_ne_top hs0_pos hs1) hgag_le
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
        (mul_nonneg (by positivity) (add_nonneg dr.fracSeminormSq_nonneg di.fracSeminormSq_nonneg))
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
          (add_nonneg ur.fracSeminormSq_nonneg ui.fracSeminormSq_nonneg)))).1 hle_ofR
    have hsemi_part : ∀ (z : H^{s}(ℝ)) (zr zi : PaperLib.RealFracSobolev ℝ s),
        zr.toBessel = realPartRCLM s z → zi.toBessel = imagPartRCLM s z →
        zr.fracSeminormSq + zi.fracSeminormSq ≤ 2 * S_pi ^ 2 * ‖z‖ ^ 2 := by
      intro z zr zi hzr_b hzi_b
      have h1 : zr.fracSeminormSq ≤ S_pi ^ 2 * ‖z‖ ^ 2 := by
        have hnr : ‖zr‖ ≤ S_pi * ‖z‖ :=
          (zr.norm_le_norm_toBessel hs0).trans
            (mul_le_mul_of_nonneg_left (hzr_b ▸ norm_realPartRCLM_apply_le s z) hSpi_pos.le)
        exact zr.fracSeminormSq_le_norm_sq.trans
          ((pow_le_pow_left₀ (norm_nonneg _) hnr 2).trans_eq (mul_pow S_pi ‖z‖ 2))
      have h2 : zi.fracSeminormSq ≤ S_pi ^ 2 * ‖z‖ ^ 2 := by
        have hni : ‖zi‖ ≤ S_pi * ‖z‖ :=
          (zi.norm_le_norm_toBessel hs0).trans
            (mul_le_mul_of_nonneg_left (hzi_b ▸ norm_imagPartRCLM_apply_le s z) hSpi_pos.le)
        exact zi.fracSeminormSq_le_norm_sq.trans
          ((pow_le_pow_left₀ (norm_nonneg _) hni 2).trans_eq (mul_pow S_pi ‖z‖ 2))
      linarith
    have hd_semi := hsemi_part d dr di hdr_b hdi_b
    have hu_semi := hsemi_part u ur ui hur_b hui_b
    have hu_sq_M : ‖u‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg u) huM 2
    have hSpi_ge1 : 1 ≤ S_pi ^ 2 := by
      dsimp only [S_pi]; rw [Real.sq_sqrt (by positivity)]
      linarith [show (0 : ℝ) ≤ (2 * Real.pi) ^ (2 * s) by positivity]
    have hwz_L2_sq : ‖wz.toLp‖ ^ 2 ≤ S_pi ^ 2 * L₂ ^ 2 * ‖d‖ ^ 2 := by
      have h1 : ‖wz.toLp‖ ≤ L₂ * ‖d‖ := hwz_L2.trans hw_L2
      calc ‖wz.toLp‖ ^ 2 ≤ (L₂ * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 1 * (L₂ ^ 2 * ‖d‖ ^ 2) := by ring
        _ ≤ S_pi ^ 2 * (L₂ ^ 2 * ‖d‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hSpi_ge1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = S_pi ^ 2 * L₂ ^ 2 * ‖d‖ ^ 2 := by ring
    let KM : ℝ := K * C_inf * M
    have hKM0 : 0 ≤ KM := mul_nonneg (mul_nonneg hK0 (norm_nonneg _)) hM
    have hwz_norm_sq : ‖wz‖ ^ 2 ≤ (3 * S_pi * (L + L₂ + KM) * ‖d‖) ^ 2 := by
      have h1 : 2 * L ^ 2 * (dr.fracSeminormSq + di.fracSeminormSq) ≤
          4 * S_pi ^ 2 * L ^ 2 * ‖d‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hd_semi (mul_nonneg zero_le_two (sq_nonneg _))).trans_eq
          (by ring)
      have h2 : 2 * (K * C_inf * ‖d‖) ^ 2 * (ur.fracSeminormSq + ui.fracSeminormSq) ≤
          4 * S_pi ^ 2 * KM ^ 2 * ‖d‖ ^ 2 := by
        have h2a := mul_le_mul_of_nonneg_left hu_semi
          (mul_nonneg zero_le_two (sq_nonneg (K * C_inf * ‖d‖)))
        have h2b : 2 * (K * C_inf * ‖d‖) ^ 2 * (2 * S_pi ^ 2 * ‖u‖ ^ 2) ≤
            2 * (K * C_inf * ‖d‖) ^ 2 * (2 * S_pi ^ 2 * M ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu_sq_M (mul_nonneg zero_le_two (sq_nonneg S_pi)))
            (mul_nonneg zero_le_two (sq_nonneg (K * C_inf * ‖d‖)))
        exact (h2a.trans h2b).trans_eq (by dsimp only [KM]; ring)
      have hcross : L₂ ^ 2 + 4 * L ^ 2 + 4 * KM ^ 2 ≤ 9 * (L + L₂ + KM) ^ 2 := by
        nlinarith [mul_nonneg hL0 hL₂0, mul_nonneg hL0 hKM0, mul_nonneg hL₂0 hKM0,
          sq_nonneg L, sq_nonneg L₂, sq_nonneg KM]
      rw [wz.norm_sq_eq]
      calc wz.fracSeminormSq + ‖wz.toLp‖ ^ 2
          ≤ (4 * S_pi ^ 2 * L ^ 2 * ‖d‖ ^ 2 + 4 * S_pi ^ 2 * KM ^ 2 * ‖d‖ ^ 2) +
            S_pi ^ 2 * L₂ ^ 2 * ‖d‖ ^ 2 := add_le_add (hsemi_le.trans (add_le_add h1 h2)) hwz_L2_sq
        _ = S_pi ^ 2 * ‖d‖ ^ 2 * (L₂ ^ 2 + 4 * L ^ 2 + 4 * KM ^ 2) := by ring
        _ ≤ S_pi ^ 2 * ‖d‖ ^ 2 * (9 * (L + L₂ + KM) ^ 2) :=
            mul_le_mul_of_nonneg_left hcross (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = (3 * S_pi * (L + L₂ + KM) * ‖d‖) ^ 2 := by ring
    have hwz_norm : ‖wz‖ ≤ 3 * S_pi * (L + L₂ + KM) * ‖d‖ :=
      le_of_sq_le_sq hwz_norm_sq
        (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (norm_nonneg _))
    have hbessel_le : ‖wz.toBessel‖ ≤ 2 * ‖wz‖ := by
      have h := wz.norm_toBessel_le hs0
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ (s / 2))
      rw [← mul_assoc, ← Real.rpow_add two_pos, show s / 2 + -s / 2 = 0 by ring,
        Real.rpow_zero, one_mul] at hmul
      have h2le : (2 : ℝ) ^ (s / 2) ≤ 2 := by
        calc (2 : ℝ) ^ (s / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 2 := Real.rpow_one 2
      exact hmul.trans (mul_le_mul_of_nonneg_right h2le (norm_nonneg wz))
    calc ‖wz.toBessel‖ ≤ 2 * ‖wz‖ := hbessel_le
      _ ≤ 2 * (3 * S_pi * (L + L₂ + KM) * ‖d‖) := mul_le_mul_of_nonneg_left hwz_norm zero_le_two
      _ = 6 * S_pi * (L + L₂ + K * C_inf * M) * ‖d‖ := by dsimp only [KM]; ring
  have hwr_L2 : ‖wr.toLp‖ ≤ ‖(inclusion hs0 w).toLp‖ := by
    have hEq : wr.toLp = Complex.reCLM.compLp (inclusion hs0 (realPartRCLM s w)).toLp :=
      Lp.ext (hwr_ae.trans (Filter.EventuallyEq.symm (Complex.reCLM.coeFn_compLp _)))
    rw [hEq]
    calc ‖Complex.reCLM.compLp (inclusion hs0 (realPartRCLM s w)).toLp‖
        ≤ ‖Complex.reCLM‖ * ‖(inclusion hs0 (realPartRCLM s w)).toLp‖ :=
          ContinuousLinearMap.norm_compLp_le _ _
      _ ≤ 1 * ‖(inclusion hs0 (realPartRCLM s w)).toLp‖ := by
          gcongr; exact Complex.reCLM_norm.le
      _ = ‖inclusion hs0 (realPartRCLM s w)‖ := by rw [one_mul, norm_toLp_eq]
      _ = ‖realPartRCLM 0 (inclusion hs0 w)‖ := by rw [inclusion_realPartRCLM']
      _ ≤ ‖inclusion hs0 w‖ := norm_realPartRCLM_apply_le 0 _
      _ = ‖(inclusion hs0 w).toLp‖ := (norm_toLp_eq _).symm
  have hwi_L2 : ‖wi.toLp‖ ≤ ‖(inclusion hs0 w).toLp‖ := by
    have hEq : wi.toLp = Complex.reCLM.compLp (inclusion hs0 (imagPartRCLM s w)).toLp :=
      Lp.ext (hwi_ae.trans (Filter.EventuallyEq.symm (Complex.reCLM.coeFn_compLp _)))
    rw [hEq]
    calc ‖Complex.reCLM.compLp (inclusion hs0 (imagPartRCLM s w)).toLp‖
        ≤ ‖Complex.reCLM‖ * ‖(inclusion hs0 (imagPartRCLM s w)).toLp‖ :=
          ContinuousLinearMap.norm_compLp_le _ _
      _ ≤ 1 * ‖(inclusion hs0 (imagPartRCLM s w)).toLp‖ := by
          gcongr; exact Complex.reCLM_norm.le
      _ = ‖inclusion hs0 (imagPartRCLM s w)‖ := by rw [one_mul, norm_toLp_eq]
      _ = ‖imagPartRCLM 0 (inclusion hs0 w)‖ := by rw [inclusion_imagPartRCLM']
      _ ≤ ‖inclusion hs0 w‖ := norm_imagPartRCLM_apply_le 0 _
      _ = ‖(inclusion hs0 w).toLp‖ := (norm_toLp_eq _).symm
  have hwr_b_bound := hcomp_bound wr Complex.reCLM Complex.reCLM_norm.le
    (hw_decomp.mono fun x ⟨hr, _⟩ ↦ by
      rw [← hr, hw_c_eq x]; exact (Complex.reCLM_apply _).symm) hwr_L2
  have hwi_b_bound := hcomp_bound wi Complex.imCLM Complex.imCLM_norm.le
    (hw_decomp.mono fun x ⟨_, hi⟩ ↦ by
      rw [← hi, hw_c_eq x]; exact (Complex.imCLM_apply _).symm) hwi_L2
  have hw_decomp_H : w = wr.toBessel + Complex.I • wi.toBessel := by
    rw [hwr_b, hwi_b, realPartRCLM_add_I_smul_imagPartRCLM]
  calc ‖w‖ = ‖wr.toBessel + Complex.I • wi.toBessel‖ := by rw [← hw_decomp_H]
    _ ≤ ‖wr.toBessel‖ + ‖Complex.I • wi.toBessel‖ := norm_add_le _ _
    _ = ‖wr.toBessel‖ + ‖wi.toBessel‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ 12 * S_pi * (L + L₂ + K * C_inf * M) * ‖d‖ := by linarith

/-- Weak derivative identity for `compSmooth hs F hF hF0 u` when `s ≥ 1`. -/
private theorem hasWeakLineDerivOn_compSmooth {s : ℝ} (hs1 : 1 ≤ s)
    {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (u : H^{s}(ℝ)) :
    let hs : 1 < 2 * s := by linarith
    let r : ℝ := s - 1 / 4
    let hr : 1 < 2 * r := by dsimp [r]; linarith
    let hrs : r ≤ s := by dsimp [r]; linarith
    let hs0 : (0 : ℝ) ≤ s := by linarith
    let hs10 : (0 : ℝ) ≤ s - 1 := by linarith
    let hmul : (Module.finrank ℝ ℝ : ℝ) + 2 * |s - 1| < 2 * r := by
      rw [Module.finrank_self, Nat.cast_one, abs_of_nonneg hs10]; dsimp [r]; linarith
    let c₁₀ : ℂ := fderiv ℝ F 0 1
    let c₂₀ : ℂ := fderiv ℝ F 0 Complex.I
    let G₁ : ℂ → ℂ := fun z ↦ fderiv ℝ F z 1 - c₁₀
    let G₂ : ℂ → ℂ := fun z ↦ fderiv ℝ F z Complex.I - c₂₀
    let hG₁ : ContDiff ℝ ∞ G₁ :=
      ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
    let hG₂ : ContDiff ℝ ∞ G₂ :=
      ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
    let ux_re : H^{s - 1}(ℝ) := realPartRCLM (s - 1) (derivCLM s u)
    let ux_im : H^{s - 1}(ℝ) := imagPartRCLM (s - 1) (derivCLM s u)
    let w : H^{s - 1}(ℝ) :=
      c₁₀ • ux_re + mulOfAbsLtCLM hmul (compSmooth hr G₁ hG₁ (sub_self _) (inclusion hrs u)) ux_re +
        c₂₀ • ux_im + mulOfAbsLtCLM hmul (compSmooth hr G₂ hG₂ (sub_self _) (inclusion hrs u)) ux_im
    TauCeti.HasWeakLineDerivOn volume ⊤
      (inclusion hs0 (compSmooth hs F hF hF0 u)).toLp
      (inclusion hs10 w).toLp (1 : ℝ) ∧
    derivCLM s (compSmooth hs F hF hF0 u) = w := by
  intro hs r hr hrs hs0 hs10 hmul c₁₀ c₂₀ G₁ G₂ hG₁ hG₂ ux_re ux_im w
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  have hr' : (Module.finrank ℝ ℝ : ℝ) < 2 * r := by rw [Module.finrank_self, Nat.cast_one]; exact hr
  set u_c : ℝ → ℂ := ⇑(toZeroAtInftyCLM hs' u)
  have hw_u : TauCeti.HasWeakFDerivOn volume ⊤ u_c
      fun x : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
        ((inclusion hs10 (derivCLM s u)).toLp x) := by
    have hline : ∂_{(1 : ℝ)} ((inclusion hs0 u).toLp : 𝓢'(ℝ, ℂ)) =
        ((inclusion hs10 (derivCLM s u)).toLp : 𝓢'(ℝ, ℂ)) := by
      rw [toDistr_toLp_inclusion hs0 u, toDistr_toLp_inclusion hs10 (derivCLM s u),
        toDistr_derivCLM]
    have hw1 : TauCeti.HasWeakLineDerivOn volume ⊤ (inclusion hs0 u).toLp
        (inclusion hs10 (derivCLM s u)).toLp (1 : ℝ) :=
      TauCeti.hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq hline
    have hw1' : TauCeti.HasWeakLineDerivOn volume ⊤ u_c
        (inclusion hs10 (derivCLM s u)).toLp (1 : ℝ) :=
      hw1.congr_ae (by
        rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
        exact inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 u)
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hv := hw1'.smul_direction v
    convert hv using 1
    · funext x; simp [ContinuousLinearMap.smulRight_apply]
    · simp [smul_eq_mul]
  have hw_uc := hw_u.contDiff_comp (toZeroAtInftyCLM hs' u).continuous.continuousOn
    (hF.of_le (by simp))
  have hw_line1 := hw_uc.hasWeakLineDerivOn (1 : ℝ)
  have hre_ux_ae : ((inclusion hs10 ux_re).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((inclusion hs10 (derivCLM s u)).toLp x).re : ℂ) := by
    dsimp only [ux_re]
    rw [realPartRCLM_apply_eq', map_smul, map_add, toLp_smul, toLp_add,
      toLp_inclusion_complexConjRCLM hs10]
    set d0 := (inclusion hs10 (derivCLM s u)).toLp
    filter_upwards [Lp.coeFn_smul ((2⁻¹ : ℝ) : ℂ) (d0 + star d0),
      Lp.coeFn_add d0 (star d0), Lp.coeFn_star d0] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.star_apply, smul_eq_mul, Complex.star_def]
    apply Complex.ext <;> simp; ring
  have him_ux_ae : ((inclusion hs10 ux_im).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((inclusion hs10 (derivCLM s u)).toLp x).im : ℂ) := by
    dsimp only [ux_im]
    rw [imagPartRCLM_apply_eq', map_smul, map_smul, map_sub, toLp_smul, toLp_smul, toLp_sub,
      toLp_inclusion_complexConjRCLM hs10]
    set d0 := (inclusion hs10 (derivCLM s u)).toLp
    filter_upwards [Lp.coeFn_smul ((-(2⁻¹ : ℝ) : ℝ) : ℂ) (Complex.I • (d0 - star d0)),
      Lp.coeFn_smul Complex.I (d0 - star d0),
      Lp.coeFn_sub d0 (star d0), Lp.coeFn_star d0] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, Pi.star_apply,
      smul_eq_mul, smul_eq_mul, Complex.star_def]
    apply Complex.ext <;> simp; ring
  set g₁ := compSmooth hr G₁ hG₁ (sub_self _) (inclusion hrs u)
  set g₂ := compSmooth hr G₂ hG₂ (sub_self _) (inclusion hrs u)
  have hw_ae_eq : (fun x : ℝ ↦
      ((fderiv ℝ F (u_c x)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight
        ((inclusion hs10 (derivCLM s u)).toLp x))) 1) =ᵐ[volume]
      ((inclusion hs10 w).toLp : ℝ → ℂ) := by
    have h_w_lp : (inclusion hs10 w).toLp =
        c₁₀ • (inclusion hs10 ux_re).toLp +
          (inclusion hs10 (mulOfAbsLtCLM hmul g₁ ux_re)).toLp +
          c₂₀ • (inclusion hs10 ux_im).toLp +
          (inclusion hs10 (mulOfAbsLtCLM hmul g₂ ux_im)).toLp := by
      dsimp only [w, g₁, g₂]; simp only [map_add, map_smul, toLp_add, toLp_smul]
    rw [h_w_lp]
    set A1 := c₁₀ • (inclusion hs10 ux_re).toLp
    set A2 := (inclusion hs10 (mulOfAbsLtCLM hmul g₁ ux_re)).toLp
    set A3 := c₂₀ • (inclusion hs10 ux_im).toLp
    set A4 := (inclusion hs10 (mulOfAbsLtCLM hmul g₂ ux_im)).toLp
    filter_upwards [Lp.coeFn_add (A1 + A2 + A3) A4, Lp.coeFn_add (A1 + A2) A3,
      Lp.coeFn_add A1 A2, Lp.coeFn_smul c₁₀ (inclusion hs10 ux_re).toLp,
      Lp.coeFn_smul c₂₀ (inclusion hs10 ux_im).toLp,
      inclusion_mulOfAbsLtCLM_toLp_ae' hmul hs10 g₁ ux_re,
      inclusion_mulOfAbsLtCLM_toLp_ae' hmul hs10 g₂ ux_im,
      hre_ux_ae, him_ux_ae] with x ha1 ha2 ha3 hs_1 hs_2 hm1 hm2 hre him
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hs_1, Pi.smul_apply,
      hs_2, Pi.smul_apply, hm1, hm2, hre, him, smul_eq_mul, smul_eq_mul]
    have hg₁_x : toZeroAtInftyCLM hr' g₁ x = G₁ (u_c x) := by
      dsimp only [g₁, u_c]
      rw [toZeroAtInftyCLM_compSmooth, toZeroAtInftyCLM_inclusion hr' hrs u]
    have hg₂_x : toZeroAtInftyCLM hr' g₂ x = G₂ (u_c x) := by
      dsimp only [g₂, u_c]
      rw [toZeroAtInftyCLM_compSmooth, toZeroAtInftyCLM_inclusion hr' hrs u]
    rw [hg₁_x, hg₂_x]
    set dz : ℂ := (inclusion hs10 (derivCLM s u)).toLp x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul]
    have hdz_decomp : dz = dz.re • (1 : ℂ) + dz.im • Complex.I := by
      simp [Complex.real_smul]
    conv_lhs => rw [hdz_decomp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    dsimp only [G₁, G₂, c₁₀, c₂₀]
    ring
  have hf_ae : (fun x : ℝ ↦ F (u_c x)) =ᵐ[volume]
      ((inclusion hs0 (compSmooth hs F hF hF0 u)).toLp : ℝ → ℂ) := by
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0
      (compSmooth hs F hF hF0 u)] with x hx
    rw [hx, toZeroAtInftyCLM_compSmooth]
  have hweak_f : TauCeti.HasWeakLineDerivOn volume ⊤
      (inclusion hs0 (compSmooth hs F hF hF0 u)).toLp (inclusion hs10 w).toLp (1 : ℝ) :=
    (hw_line1.congr_ae (by
      rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]; exact hf_ae)).congr_ae_deriv
      (by rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]; exact hw_ae_eq)
  obtain ⟨v, hv_d, hv_deriv, _⟩ := exists_bessel_of_hasWeakLineDerivOn hs1 hweak_f
  have hv_eq : compSmooth hs F hF hF0 u = v := BesselPotentialSpace.ext <| by
    rw [← toDistr_toLp_inclusion hs0 (compSmooth hs F hF hF0 u), hv_d]
  exact ⟨hweak_f, by rwa [hv_eq]⟩

/-- Step-`1/4` strong induction proving local `H^{s}(ℝ)` Lipschitz continuity for `compSmooth`. -/
private theorem exists_norm_compSmooth_sub_le_aux :
    ∀ (n : ℕ) {s : ℝ} (hs : 1 < 2 * s), s ≤ 1 / 2 + ((n : ℝ) + 1) / 4 →
      ∀ {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (M : ℝ), 0 ≤ M →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H^{s}(ℝ), ‖u‖ ≤ M → ‖v‖ ≤ M →
        ‖compSmooth hs F hF hF0 u - compSmooth hs F hF hF0 v‖ ≤ C * ‖u - v‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs hsn F hF hF0 M hM
    have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
      rw [Module.finrank_self, Nat.cast_one]; exact hs
    by_cases hs1 : s < 1
    · exact exists_norm_compSmooth_sub_le_of_lt_one hs hs1 hF hF0 M hM
    · push Not at hs1
      have hn_pos : 1 ≤ n := by
        by_contra hn0; push Not at hn0
        have hn_eq : n = 0 := Nat.lt_one_iff.1 hn0
        subst hn_eq; norm_num at hsn; linarith
      let r : ℝ := s - 1 / 4
      have hr : 1 < 2 * r := by dsimp only [r]; linarith
      have hrs : r ≤ s := by dsimp only [r]; linarith
      have hrn : r ≤ 1 / 2 + (((n - 1 : ℕ) : ℝ) + 1) / 4 := by
        rw [Nat.cast_sub hn_pos]; dsimp only [r]; push_cast; linarith
      have hs0 : (0 : ℝ) ≤ s := by linarith
      have hs10 : (0 : ℝ) ≤ s - 1 := by linarith
      have hmul : (Module.finrank ℝ ℝ : ℝ) + 2 * |s - 1| < 2 * r := by
        rw [Module.finrank_self, Nat.cast_one, abs_of_nonneg hs10]; dsimp only [r]; linarith
      set C_inf : ℝ := ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs'‖
      set R : ℝ := C_inf * M
      obtain ⟨L₂, hL₂0, hL₂⟩ := exists_norm_inclusion_compSmooth_sub_le hs F hF hF0 R
      set c₁₀ : ℂ := fderiv ℝ F 0 1
      set c₂₀ : ℂ := fderiv ℝ F 0 Complex.I
      set G₁ : ℂ → ℂ := fun z ↦ fderiv ℝ F z 1 - c₁₀
      set G₂ : ℂ → ℂ := fun z ↦ fderiv ℝ F z Complex.I - c₂₀
      have hG₁ : ContDiff ℝ ∞ G₁ :=
        ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
      have hG₂ : ContDiff ℝ ∞ G₂ :=
        ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
      obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_compSmooth_le hr G₁ hG₁ (sub_self _) M hM
      obtain ⟨B₂, hB₂0, hB₂⟩ := exists_norm_compSmooth_le hr G₂ hG₂ (sub_self _) M hM
      obtain ⟨D₁, hD₁0, hD₁⟩ := ih (n - 1) (Nat.sub_lt hn_pos zero_lt_one) hr hrn hG₁
        (sub_self _) M hM
      obtain ⟨D₂, hD₂0, hD₂⟩ := ih (n - 1) (Nat.sub_lt hn_pos zero_lt_one) hr hrn hG₂
        (sub_self _) M hM
      set C_m : ℝ := ‖mulOfAbsLtCLM (E := ℝ) hmul‖
      set C_d : ℝ := ‖derivCLM (F := ℂ) s‖
      set C_w : ℝ := (‖c₁₀‖ + ‖c₂₀‖ + C_m * (B₁ + B₂) * M) * C_d +
        C_m * (D₁ + D₂) * (C_d * M)
      set C_tot : ℝ := 2 ^ (s / 2) * (L₂ + C_w)
      refine ⟨C_tot, by positivity, fun u v huM hvM ↦ ?_⟩
      have hu_r : ‖inclusion hrs u‖ ≤ M := (norm_inclusion_apply_le hrs u).trans huM
      have hv_r : ‖inclusion hrs v‖ ≤ M := (norm_inclusion_apply_le hrs v).trans hvM
      have huR : ‖toZeroAtInftyCLM hs' u‖ ≤ R :=
        ((toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs').le_opNorm u).trans
          (mul_le_mul_of_nonneg_left huM (norm_nonneg _))
      have hvR : ‖toZeroAtInftyCLM hs' v‖ ≤ R :=
        ((toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs').le_opNorm v).trans
          (mul_le_mul_of_nonneg_left hvM (norm_nonneg _))
      obtain ⟨hw_u, hd_u⟩ := hasWeakLineDerivOn_compSmooth hs1 hF hF0 u
      obtain ⟨hw_v, hd_v⟩ := hasWeakLineDerivOn_compSmooth hs1 hF hF0 v
      set diff := compSmooth hs F hF hF0 u - compSmooth hs F hF hF0 v
      have hweak_diff : TauCeti.HasWeakLineDerivOn volume ⊤
          (inclusion hs0 diff).toLp (inclusion hs10 (derivCLM s diff)).toLp (1 : ℝ) := by
        have hsub := hw_u.sub hw_v
        have hf_sub : ((inclusion hs0 diff).toLp : ℝ → ℂ) =ᵐ[volume]
            ⇑(inclusion hs0 (compSmooth hs F hF hF0 u)).toLp -
              ⇑(inclusion hs0 (compSmooth hs F hF hF0 v)).toLp := by
          dsimp only [diff]
          rw [map_sub, toLp_sub]
          exact Lp.coeFn_sub _ _
        have hd_sub : ((inclusion hs10 (derivCLM s diff)).toLp : ℝ → ℂ) =ᵐ[volume]
            ⇑(inclusion hs10 (derivCLM s (compSmooth hs F hF hF0 u))).toLp -
              ⇑(inclusion hs10 (derivCLM s (compSmooth hs F hF hF0 v))).toLp := by
          dsimp only [diff]
          rw [map_sub, map_sub, toLp_sub]
          exact Lp.coeFn_sub _ _
        rw [← hd_u] at hsub
        rw [← hd_v] at hsub
        exact (hsub.congr_ae
          (by rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]; exact hf_sub.symm)
          ).congr_ae_deriv
          (by rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]; exact hd_sub.symm)
      obtain ⟨z, hz_d, _, hz_n⟩ := exists_bessel_of_hasWeakLineDerivOn hs1 hweak_diff
      have hz_eq : diff = z := BesselPotentialSpace.ext <| by
        rw [← toDistr_toLp_inclusion hs0 diff, hz_d]
      have hL2_diff : ‖(inclusion hs0 diff).toLp‖ ≤ L₂ * ‖u - v‖ := by
        rw [norm_toLp_eq]
        calc ‖inclusion hs0 diff‖ ≤ L₂ * ‖inclusion hs0 (u - v)‖ := hL₂ u v huR hvR
          _ ≤ L₂ * ‖u - v‖ := by gcongr; exact norm_inclusion_apply_le hs0 (u - v)
      have hderiv_diff : ‖derivCLM s diff‖ ≤ C_w * ‖u - v‖ := by
        rw [map_sub, hd_u, hd_v]
        set gu₁ := compSmooth hr G₁ hG₁ (sub_self _) (inclusion hrs u)
        set gv₁ := compSmooth hr G₁ hG₁ (sub_self _) (inclusion hrs v)
        set gu₂ := compSmooth hr G₂ hG₂ (sub_self _) (inclusion hrs u)
        set gv₂ := compSmooth hr G₂ hG₂ (sub_self _) (inclusion hrs v)
        set ur_x := realPartRCLM (s - 1) (derivCLM s u)
        set vr_x := realPartRCLM (s - 1) (derivCLM s v)
        set ui_x := imagPartRCLM (s - 1) (derivCLM s u)
        set vi_x := imagPartRCLM (s - 1) (derivCLM s v)
        set mulOp : H^{r}(ℝ) →L[ℂ] H^{s - 1}(ℝ) →L[ℂ] H^{s - 1}(ℝ) := mulOfAbsLtCLM hmul
        have h_id : (c₁₀ • ur_x + mulOp gu₁ ur_x + c₂₀ • ui_x + mulOp gu₂ ui_x) -
            (c₁₀ • vr_x + mulOp gv₁ vr_x + c₂₀ • vi_x + mulOp gv₂ vi_x) =
          c₁₀ • (ur_x - vr_x) + c₂₀ • (ui_x - vi_x) +
            mulOp gu₁ (ur_x - vr_x) + mulOp (gu₁ - gv₁) vr_x +
            mulOp gu₂ (ui_x - vi_x) + mulOp (gu₂ - gv₂) vi_x := by
          rw [smul_sub, smul_sub, map_sub (mulOp gu₁), map_sub mulOp gu₁ gv₁, sub_apply,
            map_sub (mulOp gu₂), map_sub mulOp gu₂ gv₂, sub_apply]
          abel
        rw [h_id]
        have h_ur_sub : ‖ur_x - vr_x‖ ≤ C_d * ‖u - v‖ := by
          have heq : ur_x - vr_x = realPartRCLM (s - 1) (derivCLM s (u - v)) := by
            simp [ur_x, vr_x]
          rw [heq]
          exact (norm_realPartRCLM_apply_le _ _).trans ((derivCLM s).le_opNorm (u - v))
        have h_ui_sub : ‖ui_x - vi_x‖ ≤ C_d * ‖u - v‖ := by
          have heq : ui_x - vi_x = imagPartRCLM (s - 1) (derivCLM s (u - v)) := by
            simp [ui_x, vi_x]
          rw [heq]
          exact (norm_imagPartRCLM_apply_le _ _).trans ((derivCLM s).le_opNorm (u - v))
        have h_vr : ‖vr_x‖ ≤ C_d * M :=
          (norm_realPartRCLM_apply_le _ _).trans
            (((derivCLM (F := ℂ) s).le_opNorm v).trans
              (mul_le_mul_of_nonneg_left hvM (norm_nonneg _)))
        have h_vi : ‖vi_x‖ ≤ C_d * M :=
          (norm_imagPartRCLM_apply_le _ _).trans
            (((derivCLM (F := ℂ) s).le_opNorm v).trans
              (mul_le_mul_of_nonneg_left hvM (norm_nonneg _)))
        have h_gu₁ : ‖gu₁‖ ≤ B₁ * M :=
          (hB₁ _ hu_r).trans (mul_le_mul_of_nonneg_left hu_r hB₁0)
        have h_gu₂ : ‖gu₂‖ ≤ B₂ * M :=
          (hB₂ _ hu_r).trans (mul_le_mul_of_nonneg_left hu_r hB₂0)
        have h_dgu₁ : ‖gu₁ - gv₁‖ ≤ D₁ * ‖u - v‖ := by
          calc ‖gu₁ - gv₁‖ ≤ D₁ * ‖inclusion hrs u - inclusion hrs v‖ := hD₁ _ _ hu_r hv_r
            _ = D₁ * ‖inclusion hrs (u - v)‖ := by rw [← map_sub]
            _ ≤ D₁ * ‖u - v‖ := by gcongr; exact norm_inclusion_apply_le hrs (u - v)
        have h_dgu₂ : ‖gu₂ - gv₂‖ ≤ D₂ * ‖u - v‖ := by
          calc ‖gu₂ - gv₂‖ ≤ D₂ * ‖inclusion hrs u - inclusion hrs v‖ := hD₂ _ _ hu_r hv_r
            _ = D₂ * ‖inclusion hrs (u - v)‖ := by rw [← map_sub]
            _ ≤ D₂ * ‖u - v‖ := by gcongr; exact norm_inclusion_apply_le hrs (u - v)
        have hm1 : ‖mulOfAbsLtCLM hmul gu₁ (ur_x - vr_x)‖ ≤ C_m * (B₁ * M) * (C_d * ‖u - v‖) :=
          ((mulOfAbsLtCLM (E := ℝ) hmul).le_opNorm₂ _ _).trans (by gcongr)
        have hm2 : ‖mulOfAbsLtCLM hmul (gu₁ - gv₁) vr_x‖ ≤ C_m * (D₁ * ‖u - v‖) * (C_d * M) :=
          ((mulOfAbsLtCLM (E := ℝ) hmul).le_opNorm₂ _ _).trans (by gcongr)
        have hm3 : ‖mulOfAbsLtCLM hmul gu₂ (ui_x - vi_x)‖ ≤ C_m * (B₂ * M) * (C_d * ‖u - v‖) :=
          ((mulOfAbsLtCLM (E := ℝ) hmul).le_opNorm₂ _ _).trans (by gcongr)
        have hm4 : ‖mulOfAbsLtCLM hmul (gu₂ - gv₂) vi_x‖ ≤ C_m * (D₂ * ‖u - v‖) * (C_d * M) :=
          ((mulOfAbsLtCLM (E := ℝ) hmul).le_opNorm₂ _ _).trans (by gcongr)
        have hs_1 : ‖c₁₀ • (ur_x - vr_x)‖ ≤ ‖c₁₀‖ * (C_d * ‖u - v‖) := by
          rw [norm_smul]; gcongr
        have hs_2 : ‖c₂₀ • (ui_x - vi_x)‖ ≤ ‖c₂₀‖ * (C_d * ‖u - v‖) := by
          rw [norm_smul]; gcongr
        have hsum_norm : ∀ (a₁ a₂ a₃ a₄ a₅ a₆ : H^{s - 1}(ℝ)),
            ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆‖ ≤
              ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := fun a₁ a₂ a₃ a₄ a₅ a₆ ↦ by
          have n1 := norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅) a₆
          have n2 := norm_add_le (a₁ + a₂ + a₃ + a₄) a₅
          have n3 := norm_add_le (a₁ + a₂ + a₃) a₄
          have n4 := norm_add_le (a₁ + a₂) a₃
          have n5 := norm_add_le a₁ a₂
          linarith
        calc ‖c₁₀ • (ur_x - vr_x) + c₂₀ • (ui_x - vi_x) +
                mulOfAbsLtCLM hmul gu₁ (ur_x - vr_x) + mulOfAbsLtCLM hmul (gu₁ - gv₁) vr_x +
                mulOfAbsLtCLM hmul gu₂ (ui_x - vi_x) + mulOfAbsLtCLM hmul (gu₂ - gv₂) vi_x‖
            ≤ ‖c₁₀ • (ur_x - vr_x)‖ + ‖c₂₀ • (ui_x - vi_x)‖ +
                ‖mulOfAbsLtCLM hmul gu₁ (ur_x - vr_x)‖ +
                ‖mulOfAbsLtCLM hmul (gu₁ - gv₁) vr_x‖ +
                ‖mulOfAbsLtCLM hmul gu₂ (ui_x - vi_x)‖ +
                ‖mulOfAbsLtCLM hmul (gu₂ - gv₂) vi_x‖ := hsum_norm _ _ _ _ _ _
          _ ≤ ‖c₁₀‖ * (C_d * ‖u - v‖) + ‖c₂₀‖ * (C_d * ‖u - v‖) +
                C_m * (B₁ * M) * (C_d * ‖u - v‖) + C_m * (D₁ * ‖u - v‖) * (C_d * M) +
                C_m * (B₂ * M) * (C_d * ‖u - v‖) + C_m * (D₂ * ‖u - v‖) * (C_d * M) := by
              linarith [hs_1, hs_2, hm1, hm2, hm3, hm4]
          _ = C_w * ‖u - v‖ := by dsimp only [C_w]; ring
      rw [hz_eq]
      have hsum_z : ‖(inclusion hs0 diff).toLp‖ + ‖derivCLM s diff‖ ≤
          L₂ * ‖u - v‖ + C_w * ‖u - v‖ := add_le_add hL2_diff hderiv_diff
      calc ‖z‖ ≤ 2 ^ (s / 2) * (‖(inclusion hs0 diff).toLp‖ + ‖derivCLM s diff‖) := hz_n
        _ ≤ 2 ^ (s / 2) * (L₂ * ‖u - v‖ + C_w * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left hsum_z (by positivity)
        _ = C_tot * ‖u - v‖ := by dsimp only [C_tot]; ring

/-- **Local `H^{s}(ℝ)` Lipschitz bound for `compSmooth`** (`s > 1/2`):
for every `M ≥ 0`, there exists `C ≥ 0` such that
`‖compSmooth hs F hF hF0 u - compSmooth hs F hF hF0 v‖ ≤ C * ‖u - v‖` whenever `‖u‖ ≤ M` and
`‖v‖ ≤ M`. -/
theorem exists_norm_compSmooth_sub_le {s : ℝ} (hs : 1 < 2 * s)
    (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H^{s}(ℝ), ‖u‖ ≤ M → ‖v‖ ≤ M →
      ‖compSmooth hs F hF hF0 u - compSmooth hs F hF hF0 v‖ ≤ C * ‖u - v‖ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (4 * s)
  exact exists_norm_compSmooth_sub_le_aux n hs (by linarith) hF hF0 M hM

/-- **Spatial chain rule for `compSmooth`** (`s > 3/2`):
`∂_x (F ∘ u) = ∂₁F(0) (Re u)_x + (∂₁F(u) - ∂₁F(0)) (Re u)_x + ∂₂F(0) (Im u)_x +
(∂₂F(u) - ∂₂F(0)) (Im u)_x` in `H^{s - 1}(ℝ)`. -/
theorem derivCLM_compSmooth {s : ℝ} (hs : 3 < 2 * s)
    (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (u : H^{s}(ℝ)) :
    derivCLM s (compSmooth (by linarith) F hF hF0 u) =
      (fderiv ℝ F 0 1) • realPartRCLM (s - 1) (derivCLM s u) +
        mulCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith)
          (compSmooth (by linarith) (fun z ↦ fderiv ℝ F z 1 - fderiv ℝ F 0 1)
            (((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const)
            (sub_self _) (inclusion (by linarith) u))
          (realPartRCLM (s - 1) (derivCLM s u)) +
        (fderiv ℝ F 0 Complex.I) • imagPartRCLM (s - 1) (derivCLM s u) +
        mulCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith)
          (compSmooth (by linarith) (fun z ↦ fderiv ℝ F z Complex.I - fderiv ℝ F 0 Complex.I)
            (((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const)
            (sub_self _) (inclusion (by linarith) u))
          (imagPartRCLM (s - 1) (derivCLM s u)) := by
  have hs_half : 1 < 2 * s := by linarith
  have hs1_half : 1 < 2 * (s - 1) := by linarith
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
    rw [Module.finrank_self, Nat.cast_one]; exact hs_half
  have hs1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) := by
    rw [Module.finrank_self, Nat.cast_one]; exact hs1_half
  apply toZeroAtInftyCLM_injective hs1'
  ext x
  have hd_u : HasDerivAt (toZeroAtInftyCLM hs' u)
      (toZeroAtInftyCLM hs1' (derivCLM s u) x) x :=
    hasDerivAt_toZeroAtInftyCLM hs' hs1' u x
  have hd_comp : HasDerivAt (fun y : ℝ ↦ F (toZeroAtInftyCLM hs' u y))
      (fderiv ℝ F (toZeroAtInftyCLM hs' u x) (toZeroAtInftyCLM hs1' (derivCLM s u) x)) x :=
    (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hd_u
  have hd_lhs : HasDerivAt (fun y : ℝ ↦ F (toZeroAtInftyCLM hs' u y))
      (toZeroAtInftyCLM hs1' (derivCLM s (compSmooth hs_half F hF hF0 u)) x) x :=
    (hasDerivAt_toZeroAtInftyCLM hs' hs1' (compSmooth hs_half F hF hF0 u) x).congr_of_eventuallyEq
      (.of_forall fun y ↦ (toZeroAtInftyCLM_compSmooth hs_half hs' F hF hF0 u y).symm)
  rw [hd_lhs.unique hd_comp]
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, toZeroAtInftyCLM_mulCLM,
    toZeroAtInftyCLM_compSmooth, toZeroAtInftyCLM_inclusion, toZeroAtInftyCLM_realPartRCLM,
    toZeroAtInftyCLM_imagPartRCLM]
  set dz : ℂ := toZeroAtInftyCLM hs1' (derivCLM s u) x
  have hdz : dz = dz.re • (1 : ℂ) + dz.im • Complex.I := by simp [Complex.real_smul]
  conv_lhs => rw [hdz]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  ring

/-- Tame product bound for `mulCLM` in `H^{τ}(ℝ)` (`τ > 1/2`) controlled by `H^{r₁}(ℝ)` and
`H^{r₂}(ℝ)` lower norms (`r₁ > 1/2`, `r₁ ≤ τ`, `r₂ > 1/2`, `r₂ ≤ τ`). -/
private theorem exists_norm_mulCLM_tame_le {τ r₁ r₂ : ℝ} (hτ : 1 < 2 * τ)
    (hr₁ : 1 < 2 * r₁) (hr₁τ : r₁ ≤ τ) (hr₂ : 1 < 2 * r₂) (hr₂τ : r₂ ≤ τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : H^{τ}(ℝ)),
      ‖mulCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hτ) f g‖ ≤
        C * (‖inclusion hr₁τ f‖ * ‖g‖ + ‖f‖ * ‖inclusion hr₂τ g‖) := by
  have hτ0 : (0 : ℝ) ≤ τ := by linarith
  have hτ' : (Module.finrank ℝ ℝ : ℝ) < 2 * τ := by
    rw [Module.finrank_self, Nat.cast_one]; exact hτ
  have hr₁' : (Module.finrank ℝ ℝ : ℝ) < 2 * r₁ := by
    rw [Module.finrank_self, Nat.cast_one]; exact hr₁
  have hr₂' : (Module.finrank ℝ ℝ : ℝ) < 2 * r₂ := by
    rw [Module.finrank_self, Nat.cast_one]; exact hr₂
  obtain ⟨C_t, hCt0, htame⟩ := exists_norm_mul_tame_le (E := ℝ) hτ0
  set C₁ : ℝ := ‖toLinftyCLM (E := ℝ) (F := ℂ) hr₁'‖
  set C₂ : ℝ := ‖toLinftyCLM (E := ℝ) (F := ℂ) hr₂'‖
  set C_tot : ℝ := C_t * max C₁ C₂
  refine ⟨C_tot, by positivity, fun f g ↦ ?_⟩
  set f_inf := toLinftyCLM hr₁' (inclusion hr₁τ f)
  set g_inf := toLinftyCLM hr₂' (inclusion hr₂τ g)
  have hf_d : (f_inf : 𝓢'(ℝ, ℂ)) = f.toDistr := by
    rw [toTemperedDistribution_toLinftyCLM hr₁' (inclusion hr₁τ f), toDistr_inclusion]
  have hg_d : (g_inf : 𝓢'(ℝ, ℂ)) = g.toDistr := by
    rw [toTemperedDistribution_toLinftyCLM hr₂' (inclusion hr₂τ g), toDistr_inclusion]
  obtain ⟨p, hp_d, hp_n⟩ := htame hf_d hg_d
  have hp_eq : mulCLM hτ' f g = p := BesselPotentialSpace.ext <| by
    rw [← toDistr_toLp_inclusion hτ0 (mulCLM hτ' f g), hp_d]
    ext ψ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hτ' hτ0 (mulCLM hτ' f g),
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := ∞) (r := ∞) f_inf g_inf,
      coeFn_toLinftyCLM hr₁' (inclusion hr₁τ f),
      coeFn_toLinftyCLM hr₂' (inclusion hr₂τ g)] with x h1 h2 h3 h4
    simp only [mul_apply'] at h2
    refine congrArg (ψ x • ·) ?_
    rw [h1, toZeroAtInftyCLM_mulCLM, holderL_apply_apply, h2, h3, h4,
      toZeroAtInftyCLM_inclusion hr₁' hr₁τ f, toZeroAtInftyCLM_inclusion hr₂' hr₂τ g]
  rw [hp_eq]
  have hf_le : ‖f_inf‖ ≤ max C₁ C₂ * ‖inclusion hr₁τ f‖ :=
    ((toLinftyCLM (E := ℝ) (F := ℂ) hr₁').le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hg_le : ‖g_inf‖ ≤ max C₁ C₂ * ‖inclusion hr₂τ g‖ :=
    ((toLinftyCLM (E := ℝ) (F := ℂ) hr₂').le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  calc ‖p‖ ≤ C_t * (‖f_inf‖ * ‖g‖ + ‖f‖ * ‖g_inf‖) := hp_n
    _ ≤ C_t * (max C₁ C₂ * ‖inclusion hr₁τ f‖ * ‖g‖ +
          ‖f‖ * (max C₁ C₂ * ‖inclusion hr₂τ g‖)) := by gcongr
    _ = C_tot * (‖inclusion hr₁τ f‖ * ‖g‖ + ‖f‖ * ‖inclusion hr₂τ g‖) := by
        dsimp only [C_tot]; ring

/-- Induction on `n` (`σ ≤ s + n`) proving the tame composition bound for `s > 3/2`, `σ ≥ s`. -/
private theorem exists_norm_compSmooth_tame_le_aux :
    ∀ (n : ℕ) {s σ : ℝ} (hs : 3 < 2 * s) (hsσ : s ≤ σ), σ ≤ s + (n : ℝ) →
      ∀ {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (M : ℝ), 0 ≤ M →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{σ}(ℝ), ‖inclusion hsσ u‖ ≤ M →
        ‖compSmooth (by linarith) F hF hF0 u‖ ≤ C * ‖u‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s σ hs hsσ hσn F hF hF0 M hM
    have hs_half : 1 < 2 * s := by linarith
    have hσ_half : 1 < 2 * σ := by linarith
    have hσ_gt3 : 3 < 2 * σ := by linarith
    have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
      rw [Module.finrank_self, Nat.cast_one]; exact hs_half
    have hσ' : (Module.finrank ℝ ℝ : ℝ) < 2 * σ := by
      rw [Module.finrank_self, Nat.cast_one]; exact hσ_half
    by_cases hσ_eq : σ ≤ s
    · have h_eq : σ = s := le_antisymm hσ_eq hsσ
      subst h_eq
      obtain ⟨C, hC0, hC⟩ := exists_norm_compSmooth_le hs_half F hF hF0 M hM
      refine ⟨C, hC0, fun u huM ↦ hC u ?_⟩
      simpa [inclusion_self] using huM
    · push Not at hσ_eq
      have hn_pos : 1 ≤ n := by
        by_contra hn0; push Not at hn0
        have hn_eq : n = 0 := Nat.lt_one_iff.1 hn0
        subst hn_eq; norm_num at hσn; linarith
      let r : ℝ := max s (σ - 1)
      have hsr : s ≤ r := le_max_left _ _
      have hσ1_le_r : σ - 1 ≤ r := le_max_right _ _
      have hrσ : r ≤ σ := max_le hsσ (by linarith)
      have hr_n : r ≤ s + ((n - 1 : ℕ) : ℝ) := by
        have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        rw [Nat.cast_sub hn_pos, Nat.cast_one]
        exact max_le (by linarith) (by linarith)
      have hσ0 : (0 : ℝ) ≤ σ := by linarith
      have hσ1_ge1 : 1 ≤ σ := by linarith
      have hσ10 : (0 : ℝ) ≤ σ - 1 := by linarith
      have hr_half : 1 < 2 * r := by linarith
      have hs1_half : 1 < 2 * (s - 1) := by linarith
      have hσ1_half : 1 < 2 * (σ - 1) := by linarith
      have hs1_σ1 : s - 1 ≤ σ - 1 := by linarith
      have hσ1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (σ - 1) := by
        rw [Module.finrank_self, Nat.cast_one]; exact hσ1_half
      set R : ℝ := ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs'‖ * M
      obtain ⟨L₂, hL₂0, hL₂⟩ := exists_norm_inclusion_compSmooth_sub_le hσ_half F hF hF0 R
      set c₁₀ : ℂ := fderiv ℝ F 0 1
      set c₂₀ : ℂ := fderiv ℝ F 0 Complex.I
      set G₁ : ℂ → ℂ := fun z ↦ fderiv ℝ F z 1 - c₁₀
      set G₂ : ℂ → ℂ := fun z ↦ fderiv ℝ F z Complex.I - c₂₀
      have hG₁ : ContDiff ℝ ∞ G₁ :=
        ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
      have hG₂ : ContDiff ℝ ∞ G₂ :=
        ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
      obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_compSmooth_le hs1_half G₁ hG₁ (sub_self _) M hM
      obtain ⟨B₂, hB₂0, hB₂⟩ := exists_norm_compSmooth_le hs1_half G₂ hG₂ (sub_self _) M hM
      obtain ⟨T₁, hT₁0, hT₁⟩ := ih (n - 1) (Nat.sub_lt hn_pos zero_lt_one) hs hsr hr_n hG₁
        (sub_self _) M hM
      obtain ⟨T₂, hT₂0, hT₂⟩ := ih (n - 1) (Nat.sub_lt hn_pos zero_lt_one) hs hsr hr_n hG₂
        (sub_self _) M hM
      obtain ⟨C_p, hCp0, hp_tame⟩ :=
        exists_norm_mulCLM_tame_le hσ1_half hs1_half hs1_σ1 hs1_half hs1_σ1
      set C_dσ : ℝ := ‖derivCLM (F := ℂ) σ‖
      set C_ds : ℝ := ‖derivCLM (F := ℂ) s‖
      set C_w : ℝ := (‖c₁₀‖ + ‖c₂₀‖ + C_p * (B₁ + B₂) * M) * C_dσ +
        C_p * (T₁ + T₂) * (C_ds * M)
      set C_tot : ℝ := 2 ^ (σ / 2) * (L₂ + C_w)
      refine ⟨C_tot, by positivity, fun u huM ↦ ?_⟩
      have huR : ‖toZeroAtInftyCLM hσ' u‖ ≤ R := by
        have heq : toZeroAtInftyCLM hσ' u = toZeroAtInftyCLM hs' (inclusion hsσ u) :=
          (toZeroAtInftyCLM_inclusion hs' hsσ u).symm
        rw [heq]
        exact ((toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs').le_opNorm _).trans
          (mul_le_mul_of_nonneg_left huM (norm_nonneg _))
      set v := compSmooth hσ_half F hF hF0 u
      have hv_L2 : ‖(inclusion hσ0 v).toLp‖ ≤ L₂ * ‖u‖ := by
        have h0 := hL₂ u 0 huR (by rw [map_zero, norm_zero]; positivity)
        simp only [compSmooth_zero, sub_zero] at h0
        rw [norm_toLp_eq]
        exact h0.trans (mul_le_mul_of_nonneg_left (norm_inclusion_apply_le hσ0 u) hL₂0)
      have hv_deriv : ‖derivCLM σ v‖ ≤ C_w * ‖u‖ := by
        rw [derivCLM_compSmooth hσ_gt3 F hF hF0 u]
        set g₁ := compSmooth hσ1_half G₁ hG₁ (sub_self _) (inclusion (by linarith) u)
        set g₂ := compSmooth hσ1_half G₂ hG₂ (sub_self _) (inclusion (by linarith) u)
        set ux_re := realPartRCLM (σ - 1) (derivCLM σ u)
        set ux_im := imagPartRCLM (σ - 1) (derivCLM σ u)
        have h_ux_re : ‖ux_re‖ ≤ C_dσ * ‖u‖ :=
          (norm_realPartRCLM_apply_le _ _).trans ((derivCLM σ).le_opNorm u)
        have h_ux_im : ‖ux_im‖ ≤ C_dσ * ‖u‖ :=
          (norm_imagPartRCLM_apply_le _ _).trans ((derivCLM σ).le_opNorm u)
        have h_ux_re_low : ‖inclusion hs1_σ1 ux_re‖ ≤ C_ds * M := by
          have heq : inclusion hs1_σ1 ux_re =
              realPartRCLM (s - 1) (derivCLM s (inclusion hsσ u)) := by
            dsimp only [ux_re]
            rw [inclusion_realPartRCLM', inclusion_derivCLM]
          rw [heq]
          exact (norm_realPartRCLM_apply_le _ _).trans
            (((derivCLM (F := ℂ) s).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left huM (norm_nonneg _)))
        have h_ux_im_low : ‖inclusion hs1_σ1 ux_im‖ ≤ C_ds * M := by
          have heq : inclusion hs1_σ1 ux_im =
              imagPartRCLM (s - 1) (derivCLM s (inclusion hsσ u)) := by
            dsimp only [ux_im]
            rw [inclusion_imagPartRCLM', inclusion_derivCLM]
          rw [heq]
          exact (norm_imagPartRCLM_apply_le _ _).trans
            (((derivCLM (F := ℂ) s).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left huM (norm_nonneg _)))
        have hu_s1 : ‖inclusion (by linarith : s - 1 ≤ σ) u‖ ≤ M := by
          have heq : inclusion (by linarith : s - 1 ≤ σ) u =
              inclusion (by linarith : s - 1 ≤ s) (inclusion hsσ u) := by
            rw [inclusion_inclusion]
          rw [heq]
          exact (norm_inclusion_apply_le _ _).trans huM
        have hg₁_low : ‖inclusion hs1_σ1 g₁‖ ≤ B₁ * M := by
          dsimp only [g₁]
          rw [inclusion_compSmooth hs1_half hs1_σ1, inclusion_inclusion]
          exact (hB₁ _ hu_s1).trans (mul_le_mul_of_nonneg_left hu_s1 hB₁0)
        have hg₂_low : ‖inclusion hs1_σ1 g₂‖ ≤ B₂ * M := by
          dsimp only [g₂]
          rw [inclusion_compSmooth hs1_half hs1_σ1, inclusion_inclusion]
          exact (hB₂ _ hu_s1).trans (mul_le_mul_of_nonneg_left hu_s1 hB₂0)
        have hu_sr : ‖inclusion hsr (inclusion hrσ u)‖ ≤ M := by
          rw [inclusion_inclusion]; exact huM
        have hg₁_hi : ‖g₁‖ ≤ T₁ * ‖u‖ := by
          have heq : g₁ = inclusion hσ1_le_r
              (compSmooth hr_half G₁ hG₁ (sub_self _) (inclusion hrσ u)) := by
            rw [inclusion_compSmooth hσ1_half hσ1_le_r, inclusion_inclusion]
          rw [heq]
          calc ‖inclusion hσ1_le_r (compSmooth hr_half G₁ hG₁ (sub_self _) (inclusion hrσ u))‖
              ≤ ‖compSmooth hr_half G₁ hG₁ (sub_self _) (inclusion hrσ u)‖ :=
                norm_inclusion_apply_le _ _
            _ ≤ T₁ * ‖inclusion hrσ u‖ := hT₁ _ hu_sr
            _ ≤ T₁ * ‖u‖ := by gcongr; exact norm_inclusion_apply_le hrσ u
        have hg₂_hi : ‖g₂‖ ≤ T₂ * ‖u‖ := by
          have heq : g₂ = inclusion hσ1_le_r
              (compSmooth hr_half G₂ hG₂ (sub_self _) (inclusion hrσ u)) := by
            rw [inclusion_compSmooth hσ1_half hσ1_le_r, inclusion_inclusion]
          rw [heq]
          calc ‖inclusion hσ1_le_r (compSmooth hr_half G₂ hG₂ (sub_self _) (inclusion hrσ u))‖
              ≤ ‖compSmooth hr_half G₂ hG₂ (sub_self _) (inclusion hrσ u)‖ :=
                norm_inclusion_apply_le _ _
            _ ≤ T₂ * ‖inclusion hrσ u‖ := hT₂ _ hu_sr
            _ ≤ T₂ * ‖u‖ := by gcongr; exact norm_inclusion_apply_le hrσ u
        have hp1 : ‖mulCLM hσ1' g₁ ux_re‖ ≤
            C_p * (B₁ * M * (C_dσ * ‖u‖) + T₁ * ‖u‖ * (C_ds * M)) :=
          (hp_tame g₁ ux_re).trans (by gcongr)
        have hp2 : ‖mulCLM hσ1' g₂ ux_im‖ ≤
            C_p * (B₂ * M * (C_dσ * ‖u‖) + T₂ * ‖u‖ * (C_ds * M)) :=
          (hp_tame g₂ ux_im).trans (by gcongr)
        have hc1 : ‖c₁₀ • ux_re‖ ≤ ‖c₁₀‖ * (C_dσ * ‖u‖) := by rw [norm_smul]; gcongr
        have hc2 : ‖c₂₀ • ux_im‖ ≤ ‖c₂₀‖ * (C_dσ * ‖u‖) := by rw [norm_smul]; gcongr
        have hsum4 : ∀ (a₁ a₂ a₃ a₄ : H^{σ - 1}(ℝ)),
            ‖a₁ + a₂ + a₃ + a₄‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ := fun a₁ a₂ a₃ a₄ ↦ by
          linarith [norm_add_le (a₁ + a₂ + a₃) a₄, norm_add_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
        calc ‖c₁₀ • ux_re + mulCLM hσ1' g₁ ux_re + c₂₀ • ux_im + mulCLM hσ1' g₂ ux_im‖
            ≤ ‖c₁₀ • ux_re‖ + ‖mulCLM hσ1' g₁ ux_re‖ + ‖c₂₀ • ux_im‖ +
                ‖mulCLM hσ1' g₂ ux_im‖ := hsum4 _ _ _ _
          _ ≤ ‖c₁₀‖ * (C_dσ * ‖u‖) +
                C_p * (B₁ * M * (C_dσ * ‖u‖) + T₁ * ‖u‖ * (C_ds * M)) +
                ‖c₂₀‖ * (C_dσ * ‖u‖) +
                C_p * (B₂ * M * (C_dσ * ‖u‖) + T₂ * ‖u‖ * (C_ds * M)) := by
              linarith [hc1, hc2, hp1, hp2]
          _ = C_w * ‖u‖ := by dsimp only [C_w]; ring
      have hline : ∂_{(1 : ℝ)} ((inclusion hσ0 v).toLp : 𝓢'(ℝ, ℂ)) =
          ((inclusion hσ10 (derivCLM σ v)).toLp : 𝓢'(ℝ, ℂ)) := by
        rw [toDistr_toLp_inclusion hσ0 v, toDistr_toLp_inclusion hσ10 (derivCLM σ v),
          toDistr_derivCLM]
      obtain ⟨z, hz_d, _, hz_n⟩ := exists_bessel_of_hasWeakLineDerivOn hσ1_ge1
        (TauCeti.hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq hline)
      have hz_eq : v = z := BesselPotentialSpace.ext <| by
        rw [← toDistr_toLp_inclusion hσ0 v, hz_d]
      rw [hz_eq]
      have hsum_v : ‖(inclusion hσ0 v).toLp‖ + ‖derivCLM σ v‖ ≤
          L₂ * ‖u‖ + C_w * ‖u‖ := add_le_add hv_L2 hv_deriv
      calc ‖z‖ ≤ 2 ^ (σ / 2) * (‖(inclusion hσ0 v).toLp‖ + ‖derivCLM σ v‖) := hz_n
        _ ≤ 2 ^ (σ / 2) * (L₂ * ‖u‖ + C_w * ‖u‖) :=
            mul_le_mul_of_nonneg_left hsum_v (by positivity)
        _ = C_tot * ‖u‖ := by dsimp only [C_tot]; ring

/-- **Tame `H^{σ}(ℝ)` bound for `compSmooth`** (`σ ≥ s > 3/2`):
for every `M ≥ 0`, there exists `C ≥ 0` depending only on `(s, σ, F, M)` such that whenever
`u ∈ H^{σ}(ℝ)` satisfies `‖inclusion hsσ u‖ ≤ M`,
`‖compSmooth hσ F hF hF0 u‖ ≤ C * ‖u‖`. -/
theorem exists_norm_compSmooth_tame_le {s σ : ℝ} (hs : 3 < 2 * s) (hsσ : s ≤ σ)
    (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{σ}(ℝ), ‖inclusion hsσ u‖ ≤ M →
      ‖compSmooth (by linarith) F hF hF0 u‖ ≤ C * ‖u‖ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (σ - s)
  exact exists_norm_compSmooth_tame_le_aux n hs hsσ (by linarith) hF hF0 M hM

end SmoothCompositionLipschitzAndTame

end BesselPotentialSpace
