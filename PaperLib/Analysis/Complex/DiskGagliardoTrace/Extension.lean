/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskGagliardoTrace.RealExtension

/-!
# Gagliardo's Trace Extension Theorem on the Planar Unit Disk

Complex Poisson trace extension theorem for continuous boundary maps `φ : ∂𝔻 → ℂ` with finite
`p`-Douglas integral (`1 < p < ∞`), together with Lipschitz inclusion and non-vacuity witnesses via
`φ₀(z) = z` on `𝔻 = Metric.ball (0 : ℂ) 1`.

## Main results

* `PaperLib.Complex.continuousOn_complexDiskPoissonIntegral`,
  `PaperLib.Complex.harmonicOnNhd_complexDiskPoissonIntegral`,
  `PaperLib.Complex.contDiffOn_complexDiskPoissonIntegral`,
  `PaperLib.Complex.complexDiskPoissonIntegral_eqOn_sphere`: boundary trace and interior
  harmonicity / smoothness of `complexDiskPoissonIntegral φ`.
* `PaperLib.Complex.complexDiskPoissonIntegral_memDiskW1p`,
  `PaperLib.Complex.hasWeakFDerivOn_complexDiskPoissonIntegral`: `W^{1,p}(𝔻; ℂ)` membership and
  weak Fréchet derivative of `complexDiskPoissonIntegral φ`.
* `PaperLib.Complex.integral_norm_rpow_complexDiskPoissonIntegral_le_split`,
  `PaperLib.Complex.integral_norm_rpow_complexDiskPoissonIntegral_le_sup`,
  `PaperLib.Complex.integral_opNorm_fderiv_rpow_complexDiskPoissonIntegral_le`,
  `PaperLib.Complex.gagliardo_trace_extension`: Gagliardo's trace extension theorem (`1 < p < ∞`).
* `PaperLib.Complex.douglasIntegral_le_of_lipschitzOn`,
  `PaperLib.Complex.douglasIntegral_id_eq`,
  `PaperLib.Complex.complexDiskPoissonIntegral_id_eqOn`,
  `PaperLib.Complex.opNorm_fderiv_complexDiskPoissonIntegral_id`: Lipschitz inclusion and
  non-vacuity witness.

## References

* E. Gagliardo, "Caratterizzazioni delle tracce sulla frontiera relative ad alcune classi di
  funzioni in $n$ variabili", *Rend. Sem. Mat. Univ. Padova* **27** (1957), 284–305.
* E. Di Nezza, G. Palatucci, and E. Valdinoci, "Hitchhiker's guide to the fractional Sobolev
  spaces", *Bull. Sci. Math.* **136** (2012), no. 5, 521–573,
  DOI `10.1016/j.bulsci.2011.12.004`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  Chapter 2 & Chapter 5, ISBN 978-0-8218-4974-3.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003,
  ISBN 978-0-12-044143-3.
-/

public section

open MeasureTheory InnerProductSpace Metric _root_.AddCircle Topology
open scoped ENNReal NNReal Real

namespace PaperLib.Complex

local instance instFactTwoPiPosDGTCplx : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

/-! ### Part 7: Gagliardo's Trace Extension Theorem on the Planar Unit Disk -/

section ComplexExtension

/-- Real part of `complexDiskPoissonIntegral φ z`. -/
@[simp] theorem complexDiskPoissonIntegral_re (φ : ℂ → ℂ) (z : ℂ) :
    (complexDiskPoissonIntegral φ z).re =
      diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z := by
  rw [complexDiskPoissonIntegral_def]; simp

/-- Imaginary part of `complexDiskPoissonIntegral φ z`. -/
@[simp] theorem complexDiskPoissonIntegral_im (φ : ℂ → ℂ) (z : ℂ) :
    (complexDiskPoissonIntegral φ z).im =
      diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z := by
  rw [complexDiskPoissonIntegral_def]; simp

private lemma harmonicOnNhd_comp_clm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : ℝ →L[ℝ] F) {u : ℂ → ℝ} {s : Set ℂ} (hu : HarmonicOnNhd u s) :
    HarmonicOnNhd (L ∘ u) s := by
  intro z hz
  obtain ⟨hc, hlap⟩ := hu z hz
  refine ⟨(L.contDiff (n := 2)).contDiffAt.comp z hc, ?_⟩
  have hc_nhds : ∀ᶠ y in nhds z, ContDiffAt ℝ 2 u y := hc.eventually (by simp)
  filter_upwards [hlap, hc_nhds] with y hy_lap hy_c
  let b := stdOrthonormalBasis ℝ ℂ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (L ∘ u) b, Pi.zero_apply]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b, Pi.zero_apply] at hy_lap
  have hcomp : ∀ i, iteratedFDeriv ℝ 2 (L ∘ u) y ![b i, b i] =
      L (iteratedFDeriv ℝ 2 u y ![b i, b i]) := fun i ↦ by
    have h_eq := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂ) F ↦
      M ![b i, b i]) (L.iteratedFDeriv_comp_left hy_c le_rfl)
    simpa using h_eq
  dsimp only at hy_lap ⊢
  simp_rw [hcomp, ← map_sum]
  rw [hy_lap, map_zero]

private lemma harmonicOnNhd_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v : ℂ → F} {s : Set ℂ} (hu : HarmonicOnNhd u s) (hv : HarmonicOnNhd v s) :
    HarmonicOnNhd (u + v) s := by
  intro z hz
  exact (hu z hz).add (hv z hz)

private lemma complexDiskPoissonIntegral_eq_clm (φ : ℂ → ℂ) :
    complexDiskPoissonIntegral φ =
      (_root_.Complex.ofRealCLM ∘ diskPoissonIntegral
          (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re)) +
        ((_root_.Complex.ofRealCLM.smulRight _root_.Complex.I) ∘ diskPoissonIntegral
          (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im)) := by
  funext z
  apply _root_.Complex.ext
  · rw [complexDiskPoissonIntegral_re]; simp
  · rw [complexDiskPoissonIntegral_im]; simp

/-- For `φ` continuous on `∂𝔻`, `complexDiskPoissonIntegral φ` is continuous on `𝔻̄`. -/
theorem continuousOn_complexDiskPoissonIntegral {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (complexDiskPoissonIntegral φ) (Metric.closedBall (0 : ℂ) 1) := by
  have hc1 := continuousOn_diskPoissonIntegral (continuous_re_comp_toCircle hφ)
  have hc2 := continuousOn_diskPoissonIntegral (continuous_im_comp_toCircle hφ)
  rw [complexDiskPoissonIntegral_eq_clm]
  exact (_root_.Complex.ofRealCLM.continuous.comp_continuousOn hc1).add
    ((_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).continuous.comp_continuousOn hc2)

/-- For `φ` continuous on `∂𝔻`, `complexDiskPoissonIntegral φ` is harmonic on `𝔻`. -/
theorem harmonicOnNhd_complexDiskPoissonIntegral {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) :
    HarmonicOnNhd (complexDiskPoissonIntegral φ) (Metric.ball (0 : ℂ) 1) := by
  have hh1 := harmonicOnNhd_comp_clm _root_.Complex.ofRealCLM
    (harmonicOnNhd_diskPoissonIntegral (continuous_re_comp_toCircle hφ))
  have hh2 := harmonicOnNhd_comp_clm (_root_.Complex.ofRealCLM.smulRight _root_.Complex.I)
    (harmonicOnNhd_diskPoissonIntegral (continuous_im_comp_toCircle hφ))
  rw [complexDiskPoissonIntegral_eq_clm]
  exact harmonicOnNhd_add hh1 hh2

/-- For `φ` continuous on `∂𝔻`, `complexDiskPoissonIntegral φ` is `C^∞` on `𝔻`. -/
theorem contDiffOn_complexDiskPoissonIntegral {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (complexDiskPoissonIntegral φ) (Metric.ball (0 : ℂ) 1) := by
  have hc1 := contDiffOn_diskPoissonIntegral (continuous_re_comp_toCircle hφ) n
  have hc2 := contDiffOn_diskPoissonIntegral (continuous_im_comp_toCircle hφ) n
  rw [complexDiskPoissonIntegral_eq_clm]
  exact ((_root_.Complex.ofRealCLM.contDiff (n := n)).comp_contDiffOn hc1).add
    (((_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).contDiff
      (n := n)).comp_contDiffOn hc2)

/-- On `∂𝔻`, `complexDiskPoissonIntegral φ` agrees pointwise with `φ`. -/
theorem complexDiskPoissonIntegral_eqOn_sphere (φ : ℂ → ℂ) :
    Set.EqOn (complexDiskPoissonIntegral φ) φ (Metric.sphere (0 : ℂ) 1) := by
  intro z hz
  have hz_exp : _root_.Complex.exp (((_root_.Complex.arg z : ℝ) : ℂ) * _root_.Complex.I) = z :=
    congrArg Subtype.val (Circle.exp_arg ⟨z, hz⟩)
  have htoCircle : (AddCircle.toCircle (_root_.Complex.arg z : AddCircle (2 * Real.pi)) : ℂ) =
      z := by
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp,
      hz_exp]
  apply _root_.Complex.ext
  · rw [complexDiskPoissonIntegral_re, ← hz_exp, diskPoissonIntegral_exp, htoCircle, hz_exp]
  · rw [complexDiskPoissonIntegral_im, ← hz_exp, diskPoissonIntegral_exp, htoCircle, hz_exp]

private lemma add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hconv
  have hmul : (1 / 2 : ℝ) * (a + b) = (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b := by ring
  rw [← hmul, Real.mul_rpow (by norm_num) (add_nonneg ha hb)] at hconv
  have h1 : (1 / 2 : ℝ) ^ p = (2 ^ p)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num)]
  have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) _
  have hle : (a + b) ^ p ≤ 2 ^ p * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) := by
    rw [h1] at hconv
    calc (a + b) ^ p = 2 ^ p * ((2 ^ p)⁻¹ * (a + b) ^ p) := by field_simp
      _ ≤ 2 ^ p * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) :=
          mul_le_mul_of_nonneg_left hconv h2p.le
  refine hle.trans_eq ?_
  rw [show (1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p = 2⁻¹ * (a ^ p + b ^ p) by ring,
    ← mul_assoc, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, div_eq_mul_inv]

/-- Weak Fréchet derivative of `complexDiskPoissonIntegral φ` on `𝔻` equals its classical
Fréchet derivative `fderiv ℝ (complexDiskPoissonIntegral φ)`, both belonging to `L^p(𝔻)`. -/
theorem hasWeakFDerivOn_complexDiskPoissonIntegral {p : ℝ} (hp : 1 < p) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) (hfin : douglasIntegral p φ < ⊤) :
    MemLp (complexDiskPoissonIntegral φ) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
    MemLp (fderiv ℝ (complexDiskPoissonIntegral φ)) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
    TauCeti.HasWeakFDerivOn volume unitDisk (complexDiskPoissonIntegral φ)
        (fderiv ℝ (complexDiskPoissonIntegral φ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hf1 := continuous_re_comp_toCircle hφ
  have hf2 := continuous_im_comp_toCircle hφ
  have hu_mem : MemLp (complexDiskPoissonIntegral φ) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    rw [complexDiskPoissonIntegral_eq_clm]
    exact (_root_.Complex.ofRealCLM.comp_memLp' (memLp_diskPoissonIntegral_ball hp.le hf1)).add
      ((_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).comp_memLp'
        (memLp_diskPoissonIntegral_ball hp.le hf2))
  have hc_fd : ContinuousOn (fderiv ℝ (complexDiskPoissonIntegral φ)) (unitDisk : Set ℂ) :=
    (contDiffOn_complexDiskPoissonIntegral hφ ⊤).continuousOn_fderiv_of_isOpen
      isOpen_ball (by simp)
  have hloc : LocallyIntegrableOn (fderiv ℝ (complexDiskPoissonIntegral φ))
      (unitDisk : Set ℂ) volume :=
    hc_fd.locallyIntegrableOn isOpen_ball.measurableSet
  have hdiff : ∀ z ∈ (unitDisk : Set ℂ), DifferentiableAt ℝ (complexDiskPoissonIntegral φ) z :=
    fun z hz ↦ ((contDiffOn_complexDiskPoissonIntegral hφ ⊤).differentiableOn
      (by simp) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hw_cl := TauCeti.hasWeakFDerivOn_of_differentiableOn hloc hdiff
  let Lre : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.compL ℝ ℂ ℝ ℂ _root_.Complex.ofRealCLM
  let Lim : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.compL ℝ ℂ ℝ ℂ (_root_.Complex.ofRealCLM.smulRight _root_.Complex.I)
  have h_eq_on : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      fderiv ℝ (complexDiskPoissonIntegral φ) z =
        Lre (innerSL ℝ (diskPoissonGrad (fun θ : AddCircle (2 * Real.pi) ↦
            (φ (AddCircle.toCircle θ)).re) z)) +
          Lim (innerSL ℝ (diskPoissonGrad (fun θ : AddCircle (2 * Real.pi) ↦
            (φ (AddCircle.toCircle θ)).im) z)) := fun z hz ↦ by
    have h1 := (_root_.Complex.ofRealCLM.hasFDerivAt.comp z
      (hasFDerivAt_diskPoissonIntegral hf1 hz))
    have h2 := ((_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).hasFDerivAt.comp z
      (hasFDerivAt_diskPoissonIntegral hf2 hz))
    have hsum := h1.add h2
    rw [← complexDiskPoissonIntegral_eq_clm] at hsum
    exact hsum.fderiv
  have hφ_meas : AEStronglyMeasurable φ
      ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1)) :=
    hφ.aestronglyMeasurable isClosed_sphere.measurableSet
  have hfin1 : _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p
      (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) < ⊤ :=
    (gagliardoCircleESeminorm_re_le_douglasIntegral hp0 hφ_meas).trans_lt hfin
  have hfin2 : _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p
      (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) < ⊤ :=
    (gagliardoCircleESeminorm_im_le_douglasIntegral hp0 hφ_meas).trans_lt hfin
  have hmem_rhs : MemLp (fun z : ℂ ↦
        Lre (innerSL ℝ (diskPoissonGrad (fun θ : AddCircle (2 * Real.pi) ↦
            (φ (AddCircle.toCircle θ)).re) z)) +
          Lim (innerSL ℝ (diskPoissonGrad (fun θ : AddCircle (2 * Real.pi) ↦
            (φ (AddCircle.toCircle θ)).im) z)))
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    (Lre.comp_memLp' ((innerSL ℝ (E := ℂ)).comp_memLp'
      (memLp_diskPoissonGrad_ball hp hf1 hfin1))).add
      (Lim.comp_memLp' ((innerSL ℝ (E := ℂ)).comp_memLp'
        (memLp_diskPoissonGrad_ball hp hf2 hfin2)))
  have hmem_fd : MemLp (fderiv ℝ (complexDiskPoissonIntegral φ)) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    refine hmem_rhs.ae_eq (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ ?_)
    exact (h_eq_on z hz).symm
  exact ⟨hu_mem, hmem_fd, hw_cl⟩

/-- `complexDiskPoissonIntegral φ` belongs to `MemDiskW1p p` whenever `1 < p < ∞`,
`φ ∈ C(∂𝔻; ℂ)`, and `douglasIntegral p φ < ⊤`. -/
theorem complexDiskPoissonIntegral_memDiskW1p {p : ℝ} (hp : 1 < p) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) (hfin : douglasIntegral p φ < ⊤) :
    MemDiskW1p p (complexDiskPoissonIntegral φ) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨hu, hfd, hw⟩ := hasWeakFDerivOn_complexDiskPoissonIntegral hp hφ hfin
  exact (memDiskW1p_iff_hasWeakFDerivOn hp1 _).mpr ⟨hu, _, hfd, hw⟩

/-- Quantitative split `L^p(𝔻)` norm bound for `complexDiskPoissonIntegral φ` (`1 < p < ∞`):
`∫_𝔻 ‖P_ℂ[φ](z)‖^p dA(z) ≤ 2^(p-2) ∫_{∂𝔻} (|Re φ|^p + |Im φ|^p) dℋ¹`. -/
theorem integral_norm_rpow_complexDiskPoissonIntegral_le_split {p : ℝ} (hp : 1 < p)
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) :
    ∫ z in Metric.ball (0 : ℂ) 1, ‖complexDiskPoissonIntegral φ z‖ ^ p ≤
      2 ^ (p - 2) * ∫ x in Metric.sphere (0 : ℂ) 1,
        (|(φ x).re| ^ p + |(φ x).im| ^ p) ∂(μH[1] : Measure ℂ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hf1 := continuous_re_comp_toCircle hφ
  have hf2 := continuous_im_comp_toCircle hφ
  have h1 := integral_norm_rpow_diskPoissonIntegral_le hp hf1
  have h2 := integral_norm_rpow_diskPoissonIntegral_le hp hf2
  have hmem1 := memLp_diskPoissonIntegral_ball hp.le hf1
  have hmem2 := memLp_diskPoissonIntegral_ball hp.le hf2
  have hint1 : Integrable (fun z : ℂ ↦
      |diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z| ^ p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hmem1.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hint2 : Integrable (fun z : ℂ ↦
      |diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z| ^ p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hmem2.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hc_h : ContinuousOn (complexDiskPoissonIntegral φ) (Metric.ball (0 : ℂ) 1) :=
    (continuousOn_complexDiskPoissonIntegral hφ).mono Metric.ball_subset_closedBall
  have hint_lhs : Integrable (fun z : ℂ ↦ ‖complexDiskPoissonIntegral φ z‖ ^ p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    refine Integrable.mono ((hint1.add hint2).const_mul (2 ^ (p - 1))) ?_ ?_
    · exact ((hc_h.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).aestronglyMeasurable
        isOpen_ball.measurableSet)
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      have h_pt : ‖complexDiskPoissonIntegral φ z‖ ^ p ≤
          2 ^ (p - 1) *
            (|diskPoissonIntegral
                (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z| ^ p +
              |diskPoissonIntegral
                (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z| ^ p) := by
        have htri : ‖complexDiskPoissonIntegral φ z‖ ≤
            |diskPoissonIntegral
                (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z| +
              |diskPoissonIntegral
                (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z| := by
          have heq := congrArg norm (_root_.Complex.re_add_im (complexDiskPoissonIntegral φ z)).symm
          have hle := norm_add_le
            ((complexDiskPoissonIntegral φ z).re : ℂ)
            ((complexDiskPoissonIntegral φ z).im * _root_.Complex.I)
          rw [← heq] at hle
          simpa [complexDiskPoissonIntegral_re, complexDiskPoissonIntegral_im,
            _root_.Complex.norm_real, Real.norm_eq_abs] using hle
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
          (add_rpow_le_two_rpow_mul hp.le (abs_nonneg _) (abs_nonneg _))
      have hr_nn : 0 ≤ ‖complexDiskPoissonIntegral φ z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
      have hr2_nn : 0 ≤ 2 ^ (p - 1) *
          (|diskPoissonIntegral
              (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z| ^ p +
            |diskPoissonIntegral
              (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z| ^ p) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      calc ‖‖complexDiskPoissonIntegral φ z‖ ^ p‖
          = ‖complexDiskPoissonIntegral φ z‖ ^ p := Real.norm_of_nonneg hr_nn
        _ ≤ 2 ^ (p - 1) *
              (|diskPoissonIntegral
                  (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z| ^ p +
                |diskPoissonIntegral
                  (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z| ^ p) :=
            h_pt
        _ = ‖(2 ^ (p - 1) * ((fun z : ℂ ↦ |diskPoissonIntegral
                (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z| ^ p) +
              (fun z : ℂ ↦ |diskPoissonIntegral
                (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z| ^ p))) z‖ :=
            (Real.norm_of_nonneg hr2_nn).symm
  have h_mono :
      ∫ z in Metric.ball (0 : ℂ) 1, ‖complexDiskPoissonIntegral φ z‖ ^ p ≤
        ∫ z in Metric.ball (0 : ℂ) 1, 2 ^ (p - 1) *
          (|diskPoissonIntegral
              (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z| ^ p +
            |diskPoissonIntegral
              (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z| ^ p) := by
    refine integral_mono hint_lhs ((hint1.add hint2).const_mul (2 ^ (p - 1))) fun z ↦ ?_
    have htri : ‖complexDiskPoissonIntegral φ z‖ ≤
        |diskPoissonIntegral
            (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z| +
          |diskPoissonIntegral
            (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z| := by
      have heq := congrArg norm (_root_.Complex.re_add_im (complexDiskPoissonIntegral φ z)).symm
      have hle := norm_add_le
        ((complexDiskPoissonIntegral φ z).re : ℂ)
        ((complexDiskPoissonIntegral φ z).im * _root_.Complex.I)
      rw [← heq] at hle
      simpa [complexDiskPoissonIntegral_re, complexDiskPoissonIntegral_im,
        _root_.Complex.norm_real, Real.norm_eq_abs] using hle
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
      (add_rpow_le_two_rpow_mul hp.le (abs_nonneg _) (abs_nonneg _))
  have h_sp_re : ∫ x in Metric.sphere (0 : ℂ) 1, |(φ x).re| ^ p ∂(μH[1] : Measure ℂ) =
      ∫ θ : AddCircle (2 * Real.pi), |(φ (AddCircle.toCircle θ)).re| ^ p :=
    integral_sphere_re_rpow_eq_addCircle (hφ.aestronglyMeasurable isClosed_sphere.measurableSet)
  have h_sp_im : ∫ x in Metric.sphere (0 : ℂ) 1, |(φ x).im| ^ p ∂(μH[1] : Measure ℂ) =
      ∫ θ : AddCircle (2 * Real.pi), |(φ (AddCircle.toCircle θ)).im| ^ p :=
    integral_sphere_im_rpow_eq_addCircle (hφ.aestronglyMeasurable isClosed_sphere.measurableSet)
  have hint_circ1 : Integrable
      (fun θ : AddCircle (2 * Real.pi) ↦ |(φ (AddCircle.toCircle θ)).re| ^ p) volume :=
    (hf1.abs.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_circ2 : Integrable
      (fun θ : AddCircle (2 * Real.pi) ↦ |(φ (AddCircle.toCircle θ)).im| ^ p) volume :=
    (hf2.abs.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_sp_sum :
      ∫ x in Metric.sphere (0 : ℂ) 1, (|(φ x).re| ^ p + |(φ x).im| ^ p) ∂(μH[1] : Measure ℂ) =
        (∫ θ : AddCircle (2 * Real.pi), |(φ (AddCircle.toCircle θ)).re| ^ p) +
          ∫ θ : AddCircle (2 * Real.pi), |(φ (AddCircle.toCircle θ)).im| ^ p := by
    have hcont_sum : ContinuousOn (fun x : ℂ ↦ |(φ x).re| ^ p + |(φ x).im| ^ p)
        (Metric.sphere (0 : ℂ) 1) :=
      ((_root_.Complex.continuous_re.comp_continuousOn hφ).abs.rpow_const
          fun _ _ ↦ Or.inr hp0.le).add
        ((_root_.Complex.continuous_im.comp_continuousOn hφ).abs.rpow_const
          fun _ _ ↦ Or.inr hp0.le)
    rw [integral_sphere_eq_integral_addCircle
        (hcont_sum.aestronglyMeasurable isClosed_sphere.measurableSet),
      integral_add hint_circ1 hint_circ2]
  rw [integral_const_mul, integral_add hint1 hint2] at h_mono
  refine h_mono.trans ?_
  have hsum_le :
      (∫ z in Metric.ball (0 : ℂ) 1,
          |diskPoissonIntegral
              (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z| ^ p) +
        ∫ z in Metric.ball (0 : ℂ) 1,
          |diskPoissonIntegral
              (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z| ^ p ≤
        (1 / 2 : ℝ) *
          ((∫ θ : AddCircle (2 * Real.pi), |(φ (AddCircle.toCircle θ)).re| ^ p) +
            ∫ θ : AddCircle (2 * Real.pi), |(φ (AddCircle.toCircle θ)).im| ^ p) := by
    linarith [h1.1, h2.1]
  refine (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
  rw [h_sp_sum, ← mul_assoc,
    show (2 : ℝ) ^ (p - 1) * (1 / 2 : ℝ) = 2 ^ (p - 2) by
      rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring]

/-- Quantitative uniform `L^p(𝔻)` norm bound for `complexDiskPoissonIntegral φ` (`1 < p < ∞`):
`∫_𝔻 ‖P_ℂ[φ](z)‖^p dA(z) ≤ π (sup_{x ∈ ∂𝔻} ‖φ x‖)^p`. -/
theorem integral_norm_rpow_complexDiskPoissonIntegral_le_sup {p : ℝ} (hp : 1 < p)
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) :
    ∫ z in Metric.ball (0 : ℂ) 1, ‖complexDiskPoissonIntegral φ z‖ ^ p ≤
      Real.pi * (sSup ((fun x : ℂ ↦ ‖φ x‖) '' Metric.sphere (0 : ℂ) 1)) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let M : ℝ := sSup ((fun x : ℂ ↦ ‖φ x‖) '' Metric.sphere (0 : ℂ) 1)
  have hbdd : BddAbove ((fun x : ℂ ↦ ‖φ x‖) '' Metric.sphere (0 : ℂ) 1) :=
    ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn hφ.norm).bddAbove
  have hM_nn : 0 ≤ M := by
    have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    exact (norm_nonneg _).trans (le_csSup hbdd ⟨1, h1, rfl⟩)
  have h_pt_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖complexDiskPoissonIntegral φ z‖ ≤ M := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h_ker_cont : Continuous fun τ : ℝ ↦
        cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) := by
      have hc_exp : Continuous fun τ : ℝ ↦ _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) :=
        _root_.Complex.continuous_exp.comp (_root_.Complex.continuous_ofReal.mul continuous_const)
      simp_rw [cartesianPoissonKernel_def]
      refine continuous_const.div ((hc_exp.sub continuous_const).norm.pow 2) fun τ ↦ ?_
      apply pow_ne_zero 2
      have h1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
      have h2 := norm_sub_norm_le (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) z
      rw [_root_.Complex.norm_exp_ofReal_mul_I] at h2
      exact (h1.trans_le h2).ne'
    have h_toCircle : ∀ τ : ℝ,
        (AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : ℂ) =
          _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) := fun τ ↦ by
      rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp,
        mul_comm]
    have h_phi_cont : Continuous fun τ : ℝ ↦
        φ (AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : ℂ) := by
      refine hφ.comp_continuous ?_ fun τ ↦ by simp [Circle.norm_coe]
      exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
        (QuotientAddGroup.continuous_mk))
    have h_int_re := diskPoissonIntegral_eq_cartesian_intervalIntegral
      (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) hz
    have h_int_im := diskPoissonIntegral_eq_cartesian_intervalIntegral
      (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) hz
    have h_cm_int : Continuous (fun τ : ℝ ↦
        cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) •
          φ (AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : ℂ)) :=
      h_ker_cont.smul h_phi_cont
    have h_ii : IntervalIntegrable (fun τ : ℝ ↦
        cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) •
          φ (AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : ℂ))
        volume (-Real.pi) Real.pi :=
      h_cm_int.intervalIntegrable (-Real.pi) Real.pi
    have h_rep : complexDiskPoissonIntegral φ z =
        (2 * Real.pi)⁻¹ • ∫ τ in -Real.pi..Real.pi,
          cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) •
            φ (AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : ℂ) := by
      have hre_comm := _root_.Complex.reCLM.intervalIntegral_comp_comm h_ii
      have him_comm := _root_.Complex.imCLM.intervalIntegral_comp_comm h_ii
      apply _root_.Complex.ext
      · rw [complexDiskPoissonIntegral_re, h_int_re, _root_.Complex.smul_re, smul_eq_mul,
          ← _root_.Complex.reCLM_apply, ← hre_comm]
        congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_; simp
      · rw [complexDiskPoissonIntegral_im, h_int_im, _root_.Complex.smul_im, smul_eq_mul,
          ← _root_.Complex.imCLM_apply, ← him_comm]
        congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_; simp
    have h_k_nn : ∀ τ : ℝ,
        0 ≤ cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) :=
      fun τ ↦ by
      rw [cartesianPoissonKernel_def]
      exact div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
    have h_norm_le := intervalIntegral.norm_integral_le_integral_norm
      (μ := (volume : Measure ℝ)) (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_pos])
      (f := fun τ : ℝ ↦
        cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) •
          φ (AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : ℂ))
    have h_int_ker_M : ∫ τ in -Real.pi..Real.pi,
        ‖cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) •
            φ (AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : ℂ)‖ ≤
        (∫ τ in -Real.pi..Real.pi,
          cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))) * M := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (h_cm_int.norm.intervalIntegrable _ _)
        ((h_ker_cont.mul continuous_const).intervalIntegrable _ _) fun τ _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (h_k_nn τ)]
      exact mul_le_mul_of_nonneg_left
        (le_csSup hbdd ⟨_, by simp [Circle.norm_coe], rfl⟩) (h_k_nn τ)
    have h_one : (2 * Real.pi)⁻¹ * ∫ τ in -Real.pi..Real.pi,
        cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) = 1 := by
      have h_eq := diskPoissonIntegral_eq_cartesian_intervalIntegral
        (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ)) hz
      have h_one_val := diskPoissonIntegral_const_one (ball_subset_closedBall hz)
      simpa [h_one_val] using h_eq.symm
    calc ‖complexDiskPoissonIntegral φ z‖
        = (2 * Real.pi)⁻¹ * ‖∫ τ in -Real.pi..Real.pi,
            cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) •
              φ (AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : ℂ)‖ := by
          rw [h_rep, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
      _ ≤ (2 * Real.pi)⁻¹ * ((∫ τ in -Real.pi..Real.pi,
            cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))) * M) :=
          mul_le_mul_of_nonneg_left (h_norm_le.trans h_int_ker_M)
            (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = ((2 * Real.pi)⁻¹ * ∫ τ in -Real.pi..Real.pi,
            cartesianPoissonKernel z
              (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))) * M := by ring
      _ = M := by rw [h_one, one_mul]
  have hc_u : ContinuousOn (fun z : ℂ ↦ ‖complexDiskPoissonIntegral φ z‖ ^ p)
      (Metric.closedBall (0 : ℂ) 1) :=
    (continuousOn_complexDiskPoissonIntegral hφ).norm.rpow_const fun _ _ ↦ Or.inr hp0.le
  have h_int_u : IntegrableOn (fun z : ℂ ↦ ‖complexDiskPoissonIntegral φ z‖ ^ p)
      (Metric.ball (0 : ℂ) 1) volume :=
    (hc_u.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
      Metric.ball_subset_closedBall
  have h_mono :
      ∫ z in Metric.ball (0 : ℂ) 1, ‖complexDiskPoissonIntegral φ z‖ ^ p ≤
        ∫ _ in Metric.ball (0 : ℂ) 1, M ^ p :=
    setIntegral_mono_on h_int_u
      (integrableOn_const (hs := measure_ball_lt_top.ne))
      isOpen_ball.measurableSet fun z hz ↦
        Real.rpow_le_rpow (norm_nonneg _) (h_pt_ball z hz) hp0.le
  have h_one_bd := integral_norm_rpow_diskPoissonIntegral_le hp
    (continuous_const : Continuous fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ))
  have h_ball_area : (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) ≤ Real.pi := by
    have h_eq1 : ∫ z in Metric.ball (0 : ℂ) 1,
        |diskPoissonIntegral (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ)) z| ^ p =
        (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) := by
      have h_congr : ∫ z in Metric.ball (0 : ℂ) 1,
          |diskPoissonIntegral (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ)) z| ^ p =
          ∫ _ in Metric.ball (0 : ℂ) 1, (1 : ℝ) := by
        refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
        rw [diskPoissonIntegral_const_one (ball_subset_closedBall hz)]
        simp
      rw [h_congr, setIntegral_const, smul_eq_mul, mul_one]
    have h_norm1 : ‖ContinuousMap.mk (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ))
        continuous_const‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro _; simp
    have h_le_pi : Real.pi * ‖ContinuousMap.mk (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ))
        continuous_const‖ ^ p ≤ Real.pi := by
      calc Real.pi * ‖ContinuousMap.mk (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ))
              continuous_const‖ ^ p
          ≤ Real.pi * 1 ^ p :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h_norm1 hp0.le)
              Real.pi_pos.le
        _ = Real.pi := by simp
    linarith [h_one_bd.1, h_one_bd.2, h_eq1, h_le_pi]
  refine h_mono.trans ?_
  rw [setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right h_ball_area (Real.rpow_nonneg hM_nn _)

/-- Quantitative `L^p(𝔻)` Fréchet-derivative operator-norm bounds for `complexDiskPoissonIntegral φ`
(`1 < p < ∞`):
`∫_𝔻 ‖Df(z)‖^p ≤ 2^(p-1) C_p (ℐ_p(Re φ) + ℐ_p(Im φ)) ≤ 2^p C_p ℐ_p(φ)`. -/
theorem integral_opNorm_fderiv_rpow_complexDiskPoissonIntegral_le {p : ℝ} (hp : 1 < p)
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1))
    (hfin : douglasIntegral p φ < ⊤) :
    ∫ z in Metric.ball (0 : ℂ) 1, ‖fderiv ℝ (complexDiskPoissonIntegral φ) z‖ ^ p ≤
      2 ^ (p - 1) * dgtGradConst p *
        ((douglasIntegral p (fun x : ℂ ↦ (φ x).re)).toReal +
          (douglasIntegral p (fun x : ℂ ↦ (φ x).im)).toReal) ∧
    2 ^ (p - 1) * dgtGradConst p *
        ((douglasIntegral p (fun x : ℂ ↦ (φ x).re)).toReal +
          (douglasIntegral p (fun x : ℂ ↦ (φ x).im)).toReal) ≤
      2 ^ p * dgtGradConst p * (douglasIntegral p φ).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hφ_meas : AEStronglyMeasurable φ
      ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1)) :=
    hφ.aestronglyMeasurable isClosed_sphere.measurableSet
  have hφ_re_meas : AEStronglyMeasurable (fun x : ℂ ↦ (φ x).re)
      ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1)) :=
    (_root_.Complex.continuous_re.comp_continuousOn hφ).aestronglyMeasurable
      isClosed_sphere.measurableSet
  have hφ_im_meas : AEStronglyMeasurable (fun x : ℂ ↦ (φ x).im)
      ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1)) :=
    (_root_.Complex.continuous_im.comp_continuousOn hφ).aestronglyMeasurable
      isClosed_sphere.measurableSet
  have h_split_re : douglasIntegral p (fun x : ℂ ↦ (φ x).re) =
      _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p
        (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) :=
    douglasIntegral_eq_gagliardoCircleESeminorm hp0.ne' hφ_re_meas
  have h_split_im : douglasIntegral p (fun x : ℂ ↦ (φ x).im) =
      _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p
        (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) :=
    douglasIntegral_eq_gagliardoCircleESeminorm hp0.ne' hφ_im_meas
  have hfin1 : _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p
      (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) < ⊤ :=
    (gagliardoCircleESeminorm_re_le_douglasIntegral hp0 hφ_meas).trans_lt hfin
  have hfin2 : _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p
      (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) < ⊤ :=
    (gagliardoCircleESeminorm_im_le_douglasIntegral hp0 hφ_meas).trans_lt hfin
  have hf1 := continuous_re_comp_toCircle hφ
  have hf2 := continuous_im_comp_toCircle hφ
  have h_bd1 := integral_opNorm_fderiv_rpow_diskPoissonIntegral_le hp hf1 hfin1
  have h_bd2 := integral_opNorm_fderiv_rpow_diskPoissonIntegral_le hp hf2 hfin2
  have h_mem_fd := (hasWeakFDerivOn_complexDiskPoissonIntegral hp hφ hfin).2.1
  have hint_fd : Integrable (fun z : ℂ ↦ ‖fderiv ℝ (complexDiskPoissonIntegral φ) z‖ ^ p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using h_mem_fd.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have h_fd1_cont : ContinuousOn
      (fderiv ℝ (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
        (φ (AddCircle.toCircle θ)).re))) (Metric.ball (0 : ℂ) 1) :=
    (contDiffOn_diskPoissonIntegral hf1 ⊤).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have h_fd2_cont : ContinuousOn
      (fderiv ℝ (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
        (φ (AddCircle.toCircle θ)).im))) (Metric.ball (0 : ℂ) 1) :=
    (contDiffOn_diskPoissonIntegral hf2 ⊤).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have h_mem_g1 := memLp_diskPoissonGrad_ball hp hf1 hfin1
  have h_mem_g2 := memLp_diskPoissonGrad_ball hp hf2 hfin2
  have hint_g1 : Integrable (fun z : ℂ ↦ ‖diskPoissonGrad (fun θ : AddCircle (2 * Real.pi) ↦
        (φ (AddCircle.toCircle θ)).re) z‖ ^ p) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using h_mem_g1.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hint_g2 : Integrable (fun z : ℂ ↦ ‖diskPoissonGrad (fun θ : AddCircle (2 * Real.pi) ↦
        (φ (AddCircle.toCircle θ)).im) z‖ ^ p) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using h_mem_g2.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hint_fd1 : Integrable (fun z : ℂ ↦ ‖fderiv ℝ (diskPoissonIntegral
      (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re)) z‖ ^ p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    refine hint_g1.congr (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ ?_)
    dsimp only; rw [norm_fderiv_diskPoissonIntegral hf1 hz]
  have hint_fd2 : Integrable (fun z : ℂ ↦ ‖fderiv ℝ (diskPoissonIntegral
      (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im)) z‖ ^ p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    refine hint_g2.congr (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ ?_)
    dsimp only; rw [norm_fderiv_diskPoissonIntegral hf2 hz]
  have h_pt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖fderiv ℝ (complexDiskPoissonIntegral φ) z‖ ^ p ≤
        2 ^ (p - 1) *
          (‖fderiv ℝ (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
              (φ (AddCircle.toCircle θ)).re)) z‖ ^ p +
            ‖fderiv ℝ (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
              (φ (AddCircle.toCircle θ)).im)) z‖ ^ p) := fun z hz ↦ by
    have h1 :=
      _root_.Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_diskPoissonIntegral hf1 hz)
    have h2 := ((_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).hasFDerivAt.comp z
      (hasFDerivAt_diskPoissonIntegral hf2 hz))
    have hsum := h1.add h2
    rw [← complexDiskPoissonIntegral_eq_clm] at hsum
    have hfd_eq : fderiv ℝ (complexDiskPoissonIntegral φ) z =
        _root_.Complex.ofRealCLM.comp (fderiv ℝ (diskPoissonIntegral
          (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re)) z) +
          (_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).comp
            (fderiv ℝ (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
              (φ (AddCircle.toCircle θ)).im)) z) := by
      rw [hsum.fderiv, fderiv_diskPoissonIntegral hf1 hz, fderiv_diskPoissonIntegral hf2 hz]
    have h_op1 : ‖_root_.Complex.ofRealCLM‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simp [_root_.Complex.norm_real]
    have h_op2 : ‖_root_.Complex.ofRealCLM.smulRight _root_.Complex.I‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simp [_root_.Complex.norm_real]
    have htri : ‖fderiv ℝ (complexDiskPoissonIntegral φ) z‖ ≤
        ‖fderiv ℝ (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
            (φ (AddCircle.toCircle θ)).re)) z‖ +
          ‖fderiv ℝ (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
            (φ (AddCircle.toCircle θ)).im)) z‖ := by
      rw [hfd_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
          h_op1)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
          h_op2)
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
      (add_rpow_le_two_rpow_mul hp.le (norm_nonneg _) (norm_nonneg _))
  have hfirst :
      ∫ z in Metric.ball (0 : ℂ) 1, ‖fderiv ℝ (complexDiskPoissonIntegral φ) z‖ ^ p ≤
        2 ^ (p - 1) * dgtGradConst p *
          ((douglasIntegral p (fun x : ℂ ↦ (φ x).re)).toReal +
            (douglasIntegral p (fun x : ℂ ↦ (φ x).im)).toReal) := by
    have h_mono :
        ∫ z in Metric.ball (0 : ℂ) 1, ‖fderiv ℝ (complexDiskPoissonIntegral φ) z‖ ^ p ≤
          ∫ z in Metric.ball (0 : ℂ) 1, 2 ^ (p - 1) *
            (‖fderiv ℝ (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
                (φ (AddCircle.toCircle θ)).re)) z‖ ^ p +
              ‖fderiv ℝ (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
                (φ (AddCircle.toCircle θ)).im)) z‖ ^ p) :=
      setIntegral_mono_on hint_fd ((hint_fd1.add hint_fd2).const_mul (2 ^ (p - 1)))
        isOpen_ball.measurableSet h_pt
    rw [integral_const_mul, integral_add hint_fd1 hint_fd2] at h_mono
    refine h_mono.trans ?_
    rw [h_split_re, h_split_im, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
    linarith [h_bd1, h_bd2]
  have hsecond :
      2 ^ (p - 1) * dgtGradConst p *
          ((douglasIntegral p (fun x : ℂ ↦ (φ x).re)).toReal +
            (douglasIntegral p (fun x : ℂ ↦ (φ x).im)).toReal) ≤
        2 ^ p * dgtGradConst p * (douglasIntegral p φ).toReal := by
    have hle1 : (douglasIntegral p (fun x : ℂ ↦ (φ x).re)).toReal ≤
        (douglasIntegral p φ).toReal := by
      refine ENNReal.toReal_mono hfin.ne ?_
      rw [h_split_re]
      exact gagliardoCircleESeminorm_re_le_douglasIntegral hp0 hφ_meas
    have hle2 : (douglasIntegral p (fun x : ℂ ↦ (φ x).im)).toReal ≤
        (douglasIntegral p φ).toReal := by
      refine ENNReal.toReal_mono hfin.ne ?_
      rw [h_split_im]
      exact gagliardoCircleESeminorm_im_le_douglasIntegral hp0 hφ_meas
    have hsum : (douglasIntegral p (fun x : ℂ ↦ (φ x).re)).toReal +
        (douglasIntegral p (fun x : ℂ ↦ (φ x).im)).toReal ≤ 2 * (douglasIntegral p φ).toReal := by
      linarith
    have h_mul := mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - 1)) (dgtGradConst_pos hp).le)
    refine h_mul.trans_eq ?_
    rw [show 2 ^ (p - 1) * dgtGradConst p * (2 * (douglasIntegral p φ).toReal) =
        (2 ^ (p - 1) * 2) * dgtGradConst p * (douglasIntegral p φ).toReal by ring,
      ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) (p - 1), sub_add_cancel]
  exact ⟨hfirst, hsecond⟩

/-- **Gagliardo's Trace Extension Theorem on the Planar Unit Disk**: for every `1 < p < ∞` and
continuous boundary map `φ : ∂𝔻 → ℂ` with finite `p`-Douglas integral `ℐ_p(φ) < ∞`, the
complex Poisson extension `h = complexDiskPoissonIntegral φ` extends `φ` continuously to `𝔻̄`,
is harmonic and `C^∞` on `𝔻`, belongs to `W^{1,p}(𝔻; ℂ)` with weak Fréchet derivative equal
to its classical Fréchet derivative, and satisfies the quantitative `L^p(𝔻)` and gradient bounds. -/
theorem gagliardo_trace_extension {p : ℝ} (hp : 1 < p) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) (hfin : douglasIntegral p φ < ⊤) :
    ContinuousOn (complexDiskPoissonIntegral φ) (Metric.closedBall (0 : ℂ) 1) ∧
    HarmonicOnNhd (complexDiskPoissonIntegral φ) (Metric.ball (0 : ℂ) 1) ∧
    ContDiffOn ℝ ⊤ (complexDiskPoissonIntegral φ) (Metric.ball (0 : ℂ) 1) ∧
    Set.EqOn (complexDiskPoissonIntegral φ) φ (Metric.sphere (0 : ℂ) 1) ∧
    MemDiskW1p p (complexDiskPoissonIntegral φ) ∧
    (MemLp (fderiv ℝ (complexDiskPoissonIntegral φ)) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
      TauCeti.HasWeakFDerivOn volume unitDisk (complexDiskPoissonIntegral φ)
        (fderiv ℝ (complexDiskPoissonIntegral φ))) ∧
    ((∫ z in Metric.ball (0 : ℂ) 1, ‖complexDiskPoissonIntegral φ z‖ ^ p ≤
        2 ^ (p - 2) * ∫ x in Metric.sphere (0 : ℂ) 1,
          (|(φ x).re| ^ p + |(φ x).im| ^ p) ∂(μH[1] : Measure ℂ) ∧
      ∫ z in Metric.ball (0 : ℂ) 1, ‖complexDiskPoissonIntegral φ z‖ ^ p ≤
        Real.pi * (sSup ((fun x : ℂ ↦ ‖φ x‖) '' Metric.sphere (0 : ℂ) 1)) ^ p) ∧
      (∫ z in Metric.ball (0 : ℂ) 1, ‖fderiv ℝ (complexDiskPoissonIntegral φ) z‖ ^ p ≤
          2 ^ (p - 1) * dgtGradConst p *
            ((douglasIntegral p (fun x : ℂ ↦ (φ x).re)).toReal +
              (douglasIntegral p (fun x : ℂ ↦ (φ x).im)).toReal) ∧
        2 ^ (p - 1) * dgtGradConst p *
            ((douglasIntegral p (fun x : ℂ ↦ (φ x).re)).toReal +
              (douglasIntegral p (fun x : ℂ ↦ (φ x).im)).toReal) ≤
          2 ^ p * dgtGradConst p * (douglasIntegral p φ).toReal)) := by
  have hw := hasWeakFDerivOn_complexDiskPoissonIntegral hp hφ hfin
  exact ⟨continuousOn_complexDiskPoissonIntegral hφ,
    harmonicOnNhd_complexDiskPoissonIntegral hφ,
    contDiffOn_complexDiskPoissonIntegral hφ ⊤,
    complexDiskPoissonIntegral_eqOn_sphere φ,
    complexDiskPoissonIntegral_memDiskW1p hp hφ hfin,
    ⟨hw.2.1, hw.2.2⟩,
    ⟨⟨integral_norm_rpow_complexDiskPoissonIntegral_le_split hp hφ,
        integral_norm_rpow_complexDiskPoissonIntegral_le_sup hp hφ⟩,
      integral_opNorm_fderiv_rpow_complexDiskPoissonIntegral_le hp hφ hfin⟩⟩

end ComplexExtension

/-! ### Part 8: Lipschitz Inclusion and Non-Vacuity Witness -/

section Witnesses

private lemma measure_sphere_one_eq :
    (μH[1] : Measure ℂ) (Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  have h1 := lintegral_sphere_eq_lintegral_addCircle
    (g := fun _ : ℂ ↦ (1 : ℝ≥0∞)) aemeasurable_const
  simpa [setLIntegral_one, AddCircle.measure_univ] using h1

/-- Any `L`-Lipschitz map `φ : ∂𝔻 → ℂ` (`L ≥ 0`) is continuous on `∂𝔻` and has finite
`p`-Douglas integral `ℐ_p(φ) ≤ 4π² L^p < ∞` for `1 < p < ∞`. -/
theorem douglasIntegral_le_of_lipschitzOn {p L : ℝ} (hp : 1 < p) (hL : 0 ≤ L) {φ : ℂ → ℂ}
    (hLip : ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
      ‖φ x - φ y‖ ≤ L * ‖x - y‖) :
    ContinuousOn φ (Metric.sphere (0 : ℂ) 1) ∧
    douglasIntegral p φ ≤ ENNReal.ofReal (4 * Real.pi ^ 2 * L ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont : ContinuousOn φ (Metric.sphere (0 : ℂ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    calc ‖φ y - φ x‖ ≤ L * ‖y - x‖ := hLip y hy x hx
      _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith : L + 1 ≠ 0)
  refine ⟨hcont, ?_⟩
  rw [douglasIntegral_def]
  have h_pt : ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
      ‖φ x - φ y‖ₑ ^ p / ‖x - y‖ₑ ^ p ≤ ENNReal.ofReal (L ^ p) := fun x hx y hy ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [ENNReal.zero_rpow_of_pos hp0]
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hne0 : ‖x - y‖ₑ ^ p ≠ 0 := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)).ne'
      have hnet : ‖x - y‖ₑ ^ p ≠ ⊤ := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]; exact ENNReal.ofReal_ne_top
      rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnet),
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
        ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hL _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.mul_rpow hL hpos.le]
      exact Real.rpow_le_rpow (norm_nonneg _) (hLip x hx y hy) hp0.le
  calc ∫⁻ x in Metric.sphere (0 : ℂ) 1, ∫⁻ y in Metric.sphere (0 : ℂ) 1,
          ‖φ x - φ y‖ₑ ^ p / ‖x - y‖ₑ ^ p ∂(μH[1] : Measure ℂ) ∂(μH[1] : Measure ℂ)
      ≤ ∫⁻ x in Metric.sphere (0 : ℂ) 1, ∫⁻ _ in Metric.sphere (0 : ℂ) 1,
          ENNReal.ofReal (L ^ p) ∂(μH[1] : Measure ℂ) ∂(μH[1] : Measure ℂ) := by
        refine setLIntegral_mono' isClosed_sphere.measurableSet fun x hx ↦ ?_
        exact setLIntegral_mono' isClosed_sphere.measurableSet fun y hy ↦ h_pt x hx y hy
    _ = ENNReal.ofReal (4 * Real.pi ^ 2 * L ^ p) := by
        simp_rw [setLIntegral_const, measure_sphere_one_eq]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Exact `p`-Douglas integral of the boundary identity map `φ₀(z) = z`:
`ℐ_p(id) = 4π²` for every `1 < p < ∞`. -/
theorem douglasIntegral_id_eq {p : ℝ} (hp : 1 < p) :
    douglasIntegral p (fun z : ℂ ↦ z) = ENNReal.ofReal (4 * Real.pi ^ 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [douglasIntegral_def]
  have h_inner : ∀ x : ℂ, x ∈ Metric.sphere (0 : ℂ) 1 →
      ∫⁻ y in Metric.sphere (0 : ℂ) 1,
          ‖x - y‖ₑ ^ p / ‖x - y‖ₑ ^ p ∂(μH[1] : Measure ℂ) =
        ENNReal.ofReal (2 * Real.pi) := fun x _ ↦ by
    have h_ae : ∀ᵐ y ∂((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1)),
        ‖x - y‖ₑ ^ p / ‖x - y‖ₑ ^ p = 1 := by
      have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
      have hsing : (μH[1] : Measure ℂ) {x} = 0 := measure_singleton x
      have hsing_r : ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1)) {x} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hsing) (by positivity)
      filter_upwards [compl_mem_ae_iff.mpr hsing_r] with y hy
      have hne : x ≠ y := fun heq ↦ hy (by simp [heq])
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hne0 : ‖x - y‖ₑ ^ p ≠ 0 := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)).ne'
      have hnet : ‖x - y‖ₑ ^ p ≠ ⊤ := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]; exact ENNReal.ofReal_ne_top
      exact ENNReal.div_self hne0 hnet
    rw [lintegral_congr_ae h_ae, lintegral_one, Measure.restrict_apply_univ, measure_sphere_one_eq]
  rw [setLIntegral_congr_fun isClosed_sphere.measurableSet h_inner, setLIntegral_const,
    measure_sphere_one_eq, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  congr 1; ring

private lemma harmonicOnNhd_clm (L : ℂ →L[ℝ] ℝ) (s : Set ℂ) : HarmonicOnNhd L s := by
  intro z _
  refine ⟨(L.contDiff (n := 2)).contDiffAt, Filter.Eventually.of_forall fun y ↦ ?_⟩
  let b := stdOrthonormalBasis ℝ ℂ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (L : ℂ → ℝ) b, Pi.zero_apply]
  have hfd : fderiv ℝ (L : ℂ → ℝ) = fun _ ↦ L := by ext w; simp
  have hzero : iteratedFDeriv ℝ 2 (L : ℂ → ℝ) y = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedFDeriv_succ_eq_comp_right, hfd,
      iteratedFDeriv_const_of_ne one_ne_zero, Function.comp_apply, Pi.zero_apply, map_zero]
  simp [hzero]

/-- Exact Poisson extension of the boundary identity map `φ₀(z) = z` equals `z` on `𝔻̄`. -/
theorem complexDiskPoissonIntegral_id_eqOn :
    Set.EqOn (complexDiskPoissonIntegral (fun z : ℂ ↦ z)) id (Metric.closedBall (0 : ℂ) 1) := by
  have hre : Set.EqOn _root_.Complex.reCLM
      (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
        (AddCircle.toCircle θ : ℂ).re))
      (Metric.closedBall (0 : ℂ) 1) := by
    refine eqOn_diskPoissonIntegral_of_harmonicOnNhd
      (harmonicOnNhd_clm _root_.Complex.reCLM _)
      _root_.Complex.continuous_re.continuousOn fun θ ↦ ?_
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]
    rfl
  have him : Set.EqOn _root_.Complex.imCLM
      (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦
        (AddCircle.toCircle θ : ℂ).im))
      (Metric.closedBall (0 : ℂ) 1) := by
    refine eqOn_diskPoissonIntegral_of_harmonicOnNhd
      (harmonicOnNhd_clm _root_.Complex.imCLM _)
      _root_.Complex.continuous_im.continuousOn fun θ ↦ ?_
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]
    rfl
  intro z hz
  apply _root_.Complex.ext
  · rw [complexDiskPoissonIntegral_re, ← hre hz]; rfl
  · rw [complexDiskPoissonIntegral_im, ← him hz]; rfl

/-- Everywhere on `𝔻`, the real Fréchet derivative of `P_ℂ[id]` has operator norm `1`. -/
theorem opNorm_fderiv_complexDiskPoissonIntegral_id {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖fderiv ℝ (complexDiskPoissonIntegral (fun w : ℂ ↦ w)) z‖ = 1 := by
  have hev : complexDiskPoissonIntegral (fun w : ℂ ↦ w) =ᶠ[nhds z] id :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
      complexDiskPoissonIntegral_id_eqOn (ball_subset_closedBall hw)
  rw [hev.fderiv_eq]
  change ‖fderiv ℝ (fun w : ℂ ↦ w) z‖ = 1
  rw [fderiv_fun_id]
  exact ContinuousLinearMap.norm_id

/-- Non-vacuity witness for `PaperLib.Complex.gagliardo_trace_extension`: the identity map
`φ₀(z) = z` satisfies all hypotheses unconditionally for any `1 < p < ∞`, yielding a nonconstant
`W^{1,p}(𝔻; ℂ)` extension with unit derivative operator norm. -/
example {p : ℝ} (hp : 1 < p) :
    ContinuousOn (complexDiskPoissonIntegral (fun z : ℂ ↦ z)) (Metric.closedBall (0 : ℂ) 1) ∧
    HarmonicOnNhd (complexDiskPoissonIntegral (fun z : ℂ ↦ z)) (Metric.ball (0 : ℂ) 1) ∧
    MemDiskW1p p (complexDiskPoissonIntegral (fun z : ℂ ↦ z)) ∧
    douglasIntegral p (fun z : ℂ ↦ z) = ENNReal.ofReal (4 * Real.pi ^ 2) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖fderiv ℝ (complexDiskPoissonIntegral (fun w : ℂ ↦ w)) z‖ = 1) := by
  have hfin : douglasIntegral p (fun z : ℂ ↦ z) < ⊤ := by
    rw [douglasIntegral_id_eq hp]; exact ENNReal.ofReal_lt_top
  have hg := gagliardo_trace_extension hp continuousOn_id hfin
  exact ⟨hg.1, hg.2.1, hg.2.2.2.2.1, douglasIntegral_id_eq hp,
    fun z hz ↦ opNorm_fderiv_complexDiskPoissonIntegral_id hz⟩

end Witnesses

end

end PaperLib.Complex

