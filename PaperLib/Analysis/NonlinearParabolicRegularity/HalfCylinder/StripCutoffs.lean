module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.BoundaryReflection
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Smooth Strip Cutoffs and Reflection Integration Helpers

Establishes:
1. Smooth 1D strip cutoffs (`cut1D`) and quantitative Dirichlet and Neumann strip-vanishing lemmas
   as `ε → 0⁺`.
2. Hyperplane integral splitting, reflection change-of-variables, gradient calculus, and
   continuity helpers for pulled-back elliptic coefficients, drifts, and densities.

## Main declarations

* `TauCeti.PDE.cut1D`: smooth 1D cutoff equal to `0` on `(-∞, 1 / 2]` and `1` on `[1, ∞)`.
* `TauCeti.PDE.volume_ball_inter_strip_le`, `TauCeti.PDE.volume_coord_hyperplane_eq_zero`:
  ball-strip volume bound and null measure of coordinate hyperplanes.
* `TauCeti.PDE.tendsto_dirichletStrip_zero`, `TauCeti.PDE.tendsto_neumannStrip_zero`:
  Dirichlet and Neumann strip-vanishing lemmas as `ε → 0⁺`.
* `TauCeti.PDE.reflectCoordAtHomeomorph`, `TauCeti.PDE.setIntegral_split_hyperplane`,
  `TauCeti.PDE.setIntegral_comp_reflectCoordAt`, `TauCeti.PDE.tendsto_setIntegral_mul_cutoff`:
  reflection homeomorphism, hyperplane splitting, change of variables, and cutoff DCT.
* `TauCeti.PDE.continuousOn_matrixBilinearForm_cylA`, `TauCeti.PDE.continuousOn_pullbackDrift`,
  `TauCeti.PDE.continuousOn_pullbackDensity`: continuity of pulled-back coefficients on
  cylindrical Fermi charts.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

open PaperLib.Analysis.PDE PaperLib.Analysis.PDE.CrossFermiChart

/-! ### Section 1: 1D smooth strip cutoffs and strip-vanishing lemmas -/

section StripCutoffs

/-- Smooth 1D cutoff equal to `0` for `r ≤ 1 / 2` and `1` for `r ≥ 1`, with values in `[0, 1]`. -/
def cut1D (r : ℝ) : ℝ := Real.smoothTransition (2 * r - 1)

/-- Unfolding equation for `cut1D` in terms of `Real.smoothTransition`. -/
theorem cut1D_def (r : ℝ) : cut1D r = Real.smoothTransition (2 * r - 1) := by rfl

/-- The smooth 1D strip cutoff `cut1D` is `C^∞` on `ℝ`. -/
theorem contDiff_cut1D : ContDiff ℝ ∞ cut1D :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- `cut1D r` vanishes whenever `r ≤ 1 / 2`. -/
theorem cut1D_zero_of_le {r : ℝ} (hr : r ≤ 1 / 2) : cut1D r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `cut1D r` equals `1` whenever `1 ≤ r`. -/
theorem cut1D_one_of_ge {r : ℝ} (hr : 1 ≤ r) : cut1D r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `cut1D` is nonnegative everywhere on `ℝ`. -/
theorem cut1D_nonneg (r : ℝ) : 0 ≤ cut1D r :=
  Real.smoothTransition.nonneg _

/-- `cut1D` is bounded above by `1` everywhere on `ℝ`. -/
theorem cut1D_le_one (r : ℝ) : cut1D r ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The absolute value of `cut1D` is bounded by `1` everywhere on `ℝ`. -/
theorem abs_cut1D_le_one (r : ℝ) : |cut1D r| ≤ 1 :=
  abs_le.2 ⟨by linarith [cut1D_nonneg r], cut1D_le_one r⟩

/-- The derivative of `cut1D` vanishes on `(-∞, 1 / 2)`. -/
theorem deriv_cut1D_eq_zero_of_lt {r : ℝ} (hr : r < 1 / 2) : deriv cut1D r = 0 := by
  have hev : cut1D =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hr] with t ht
    exact cut1D_zero_of_le (show t < 1 / 2 from ht).le
  rw [hev.deriv_eq, deriv_const]

/-- The derivative of `cut1D` vanishes on `(1, ∞)`. -/
theorem deriv_cut1D_eq_zero_of_gt {r : ℝ} (hr : 1 < r) : deriv cut1D r = 0 := by
  have hev : cut1D =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact cut1D_one_of_ge (show 1 < t from ht).le
  rw [hev.deriv_eq, deriv_const]

/-- The derivative of `cut1D` is globally bounded on `ℝ` by some nonnegative constant. -/
theorem exists_bound_deriv_cut1D : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |deriv cut1D r| ≤ C := by
  have hcont : Continuous (deriv cut1D) :=
    (contDiff_cut1D.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun r ↦ ?_⟩
  by_cases hr : r ∈ Icc (0 : ℝ) 2
  · exact (show |deriv cut1D r| ≤ M by simpa [Real.norm_eq_abs] using hM r hr).trans
      (le_max_left M 0)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hr
    rcases hr with hlt | hgt
    · rw [deriv_cut1D_eq_zero_of_lt (by linarith), abs_zero]; exact le_max_right M 0
    · rw [deriv_cut1D_eq_zero_of_gt (by linarith), abs_zero]; exact le_max_right M 0

private lemma measurableSet_ball_inter_strip {k : ℕ} (y₀ : EuclideanSpace ℝ (Fin k))
    (R : ℝ) (i : Fin k) (c₁ c₂ : ℝ) :
    MeasurableSet (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin k) | c₁ ≤ y i ∧ y i ≤ c₂}) :=
  measurableSet_ball.inter
    ((measurableSet_le measurable_const
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous.measurable).inter
     (measurableSet_le
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous.measurable
      measurable_const))

/-- Volume bound for a ball intersected with a coordinate strip `{c₁ ≤ y i ≤ c₂}`. -/
theorem volume_ball_inter_strip_le {k : ℕ} (y₀ : EuclideanSpace ℝ (Fin k)) {R : ℝ} (hR : 0 ≤ R)
    (i : Fin k) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    volume (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin k) | c₁ ≤ y i ∧ y i ≤ c₂}) ≤
      ENNReal.ofReal ((2 * R) ^ (k - 1) * (c₂ - c₁)) := by
  let S : Set (Fin k → ℝ) :=
    Set.univ.pi fun j ↦ if j = i then Icc c₁ c₂ else Icc (y₀ j - R) (y₀ j + R)
  have hmeas_strip : MeasurableSet
      (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin k) | c₁ ≤ y i ∧ y i ≤ c₂}) :=
    measurableSet_ball_inter_strip y₀ R i c₁ c₂
  have hsub : (WithLp.toLp 2) ⁻¹'
      (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin k) | c₁ ≤ y i ∧ y i ≤ c₂}) ⊆ S := by
    intro x ⟨hxB, hxc⟩ j _
    by_cases hji : j = i
    · subst hji; simpa [S] using hxc
    · simp only [hji, ↓reduceIte, mem_Icc]
      have hdist : ‖WithLp.toLp 2 x - y₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hxB
      have hcoord : |x j - y₀ j| ≤ ‖WithLp.toLp 2 x - y₀‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x - y₀) j
      have hle : |x j - y₀ j| ≤ R := hcoord.trans hdist.le
      rw [abs_le] at hle
      exact ⟨by linarith, by linarith⟩
  calc volume (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin k) | c₁ ≤ y i ∧ y i ≤ c₂})
      = volume ((WithLp.toLp 2) ⁻¹'
          (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin k) | c₁ ≤ y i ∧ y i ≤ c₂})) :=
        ((PiLp.volume_preserving_toLp (Fin k)).measure_preimage
          hmeas_strip.nullMeasurableSet).symm
    _ ≤ volume S := measure_mono hsub
    _ = ∏ j : Fin k, volume (if j = i then Icc c₁ c₂ else Icc (y₀ j - R) (y₀ j + R)) := by
        exact volume_pi_pi _
    _ = volume (Icc c₁ c₂) *
          ∏ j ∈ Finset.univ.erase i, volume (Icc (y₀ j - R) (y₀ j + R)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.1 hj).1]
    _ = ENNReal.ofReal (c₂ - c₁) * (ENNReal.ofReal (2 * R)) ^ (k - 1) := by
        rw [Real.volume_Icc]
        have hconst : ∀ j ∈ Finset.univ.erase i,
            volume (Icc (y₀ j - R) (y₀ j + R)) = ENNReal.ofReal (2 * R) := fun j _ ↦ by
          rw [Real.volume_Icc]; congr 1; ring
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem
          (Finset.mem_univ i), Finset.card_fin]
    _ = ENNReal.ofReal ((2 * R) ^ (k - 1) * (c₂ - c₁)) := by
        rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- A coordinate hyperplane `{y i = c}` has zero Lebesgue measure in `ℝᵏ`. -/
theorem volume_coord_hyperplane_eq_zero {k : ℕ} (i : Fin k) (c : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin k) | y i = c} = 0 := by
  have hcov : {y : EuclideanSpace ℝ (Fin k) | y i = c} =
      ⋃ m : ℕ, ball (0 : EuclideanSpace ℝ (Fin k)) (m : ℝ) ∩
        {y : EuclideanSpace ℝ (Fin k) | c ≤ y i ∧ y i ≤ c} := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_ball, dist_zero_right]
    change y i = c ↔ ∃ m : ℕ, ‖y‖ < (m : ℝ) ∧ (c ≤ y i ∧ y i ≤ c)
    constructor
    · intro hy; obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖; exact ⟨m, hm, hy.ge, hy.le⟩
    · rintro ⟨_, _, h1, h2⟩; exact le_antisymm h2 h1
  rw [hcov]
  refine measure_iUnion_null fun m ↦ ?_
  have hle := volume_ball_inter_strip_le (0 : EuclideanSpace ℝ (Fin k)) (Nat.cast_nonneg m) i
    (c₁ := c) (c₂ := c) le_rfl
  have h0 : volume (ball (0 : EuclideanSpace ℝ (Fin k)) ↑m ∩ {y | c ≤ y i ∧ y i ≤ c}) ≤ 0 := by
    simpa using hle
  exact le_antisymm h0 bot_le

/-- Dirichlet strip vanishing lemma: when `ψ` has compact support in `ball y₀ R` and vanishes on
`{y i = c}`, and `H_ε` is uniformly bounded on `s ∩ tsupport ψ` for `s ⊆ ball y₀ R`,
`∫_s ψ y * (ε⁻¹ * deriv cut1D ((c - y i) / ε)) * H_ε y → 0` as `ε → 0⁺`. -/
theorem tendsto_dirichletStrip_zero {k : ℕ} {y₀ : EuclideanSpace ℝ (Fin k)} {R : ℝ} (hR : 0 < R)
    (i : Fin k) (c : ℝ) {s : Set (EuclideanSpace ℝ (Fin k))}
    (hs_meas : MeasurableSet s) (hs_sub : s ⊆ ball y₀ R)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ ball y₀ R) (hψ0 : ∀ y ∈ ball y₀ R, y i = c → ψ y = 0)
    {H : ℝ → EuclideanSpace ℝ (Fin k) → ℝ} {M_H : ℝ} (hM_H : 0 ≤ M_H)
    (hH_bdd : ∀ ε > 0, ∀ y ∈ s ∩ tsupport ψ, |H ε y| ≤ M_H) :
    Tendsto (fun ε : ℝ ↦
      ∫ y in s, ψ y * (ε⁻¹ * deriv cut1D ((c - y i) / ε)) * H ε y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M_ψ, hM_ψ⟩ := hψc.isCompact.exists_bound_of_continuousOn
    (hψ.continuous_fderiv one_ne_zero).continuousOn
  let L_ψ : ℝ := max M_ψ 0
  have hL_ψ0 : 0 ≤ L_ψ := le_max_right M_ψ 0
  have hfd_bdd : ∀ z : EuclideanSpace ℝ (Fin k), ‖fderiv ℝ ψ z‖ ≤ L_ψ := fun z ↦ by
    by_cases hz : z ∈ tsupport ψ
    · exact (hM_ψ z hz).trans (le_max_left M_ψ 0)
    · rw [fderiv_of_notMem_tsupport ℝ hz, norm_zero]; exact hL_ψ0
  obtain ⟨C_cut, hC_cut0, hcut_bdd⟩ := exists_bound_deriv_cut1D
  have hψ_lip : ∀ y : EuclideanSpace ℝ (Fin k), |ψ y| ≤ L_ψ * |c - y i| := fun y ↦ by
    let y' : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ if j = i then c else y j)
    have hy'i : y' i = c := by simp [y']
    have hψy' : ψ y' = 0 := by
      by_cases hy'B : y' ∈ ball y₀ R
      · exact hψ0 y' hy'B hy'i
      · exact image_eq_zero_of_notMem_tsupport fun h ↦ hy'B (hψs h)
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hψ.differentiable one_ne_zero z) (fun z _ ↦ hfd_bdd z) (mem_univ y') (mem_univ y)
    rw [hψy', sub_zero, Real.norm_eq_abs] at hmv
    have hsub : ‖y - y'‖ = |c - y i| := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin k, ‖(y - y') j‖ ^ 2 = (c - y i) ^ 2 := by
        rw [Finset.sum_eq_single i]
        · simp [y', Real.norm_eq_abs, sq_abs]; ring
        · intro j _ hji; simp [y', hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, Real.sqrt_sq_eq_abs]
    rwa [hsub] at hmv
  let C₀ : ℝ := L_ψ * C_cut * M_H
  have hC₀ : 0 ≤ C₀ := by positivity
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖∫ y in s, ψ y * (ε⁻¹ * deriv cut1D ((c - y i) / ε)) * H ε y‖ ≤
        C₀ * ((2 * R) ^ (k - 1) * ε) := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
    let strip : Set (EuclideanSpace ℝ (Fin k)) :=
      ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin k) | c - ε ≤ y i ∧ y i ≤ c}
    have hmeas_strip : MeasurableSet strip :=
      measurableSet_ball_inter_strip y₀ R i (c - ε) c
    have hvol : volume strip ≤ ENNReal.ofReal ((2 * R) ^ (k - 1) * ε) := by
      have h := volume_ball_inter_strip_le y₀ hR.le i (show c - ε ≤ c by linarith)
      have heq : c - (c - ε) = ε := by ring
      rwa [heq] at h
    have hfin : volume strip ≠ ⊤ := (hvol.trans_lt ENNReal.ofReal_lt_top).ne
    have hg_int : Integrable (strip.indicator fun _ ↦ C₀) volume :=
      (integrableOn_const (hs := hfin) (C := C₀)).integrable_indicator hmeas_strip
    have hpt : ∀ᵐ y ∂(volume.restrict s),
        ‖ψ y * (ε⁻¹ * deriv cut1D ((c - y i) / ε)) * H ε y‖ ≤
          strip.indicator (fun _ ↦ C₀) y := by
      refine ae_restrict_of_forall_mem hs_meas fun y hy ↦ ?_
      by_cases hst : y ∈ strip
      · rw [indicator_of_mem hst]
        by_cases hyψ : y ∈ tsupport ψ
        · have hband : c - ε ≤ y i ∧ y i ≤ c := hst.2
          have habs : |c - y i| ≤ ε := by rw [abs_of_nonneg (by linarith)]; linarith
          have hψy : |ψ y| ≤ L_ψ * ε := (hψ_lip y).trans (mul_le_mul_of_nonneg_left habs hL_ψ0)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hε)]
          calc |ψ y| * (ε⁻¹ * |deriv cut1D ((c - y i) / ε)|) * |H ε y|
              ≤ (L_ψ * ε) * (ε⁻¹ * C_cut) * M_H := by
                gcongr
                · exact hcut_bdd _
                · exact hH_bdd ε hε y ⟨hy, hyψ⟩
            _ = C₀ := by
                dsimp only [C₀]
                have hinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
                calc (L_ψ * ε) * (ε⁻¹ * C_cut) * M_H
                    = L_ψ * (ε * ε⁻¹) * C_cut * M_H := by ring
                  _ = L_ψ * C_cut * M_H := by rw [hinv]; ring
        · simp [image_eq_zero_of_notMem_tsupport hyψ, hC₀]
      · rw [indicator_of_notMem hst]
        have hnotband : ¬(c - ε ≤ y i ∧ y i ≤ c) := fun h ↦ hst ⟨hs_sub hy, h⟩
        rw [not_and_or, not_le, not_le] at hnotband
        have hd0 : deriv cut1D ((c - y i) / ε) = 0 := by
          rcases hnotband with hlt | hgt
          · exact deriv_cut1D_eq_zero_of_gt ((one_lt_div hε).2 (by linarith))
          · exact deriv_cut1D_eq_zero_of_lt ((div_neg_of_neg_of_pos (by linarith) hε).trans
              (by norm_num))
        simp [hd0]
    calc ‖∫ y in s, ψ y * (ε⁻¹ * deriv cut1D ((c - y i) / ε)) * H ε y‖
        ≤ ∫ y in s, strip.indicator (fun _ ↦ C₀) y :=
          norm_integral_le_of_norm_le hg_int.integrableOn hpt
      _ ≤ ∫ y, strip.indicator (fun _ ↦ C₀) y :=
          setIntegral_le_integral hg_int (.of_forall fun y ↦ indicator_nonneg (fun _ _ ↦ hC₀) y)
      _ = C₀ * (volume strip).toReal := by
          rw [integral_indicator_const _ hmeas_strip, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ C₀ * ((2 * R) ^ (k - 1) * ε) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₀
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
          rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hlim : Tendsto (fun ε : ℝ ↦ C₀ * ((2 * R) ^ (k - 1) * ε)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ ↦ C₀ * ((2 * R) ^ (k - 1) * ε)) (𝓝 (0 : ℝ))
        (𝓝 (C₀ * ((2 * R) ^ (k - 1) * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul tendsto_id)
    simpa using h.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hlim

/-- Neumann strip vanishing lemma: when `y₀ i = 0`, `ψ` has compact support in `ball y₀ R`,
`G` is continuous on `closure s ∩ ball y₀ R` and vanishes on `{y i = 0}`, and `H_ε` is uniformly
bounded on `s ∩ tsupport ψ` for `s ⊆ ball y₀ R`,
`∫_s ψ y * (ε⁻¹ * deriv cut1D (y i / ε)) * G y * H_ε y → 0` as `ε → 0⁺`. -/
theorem tendsto_neumannStrip_zero {k : ℕ} {y₀ : EuclideanSpace ℝ (Fin k)} {R : ℝ} (hR : 0 < R)
    (i : Fin k) (hy₀ : y₀ i = 0)
    {s : Set (EuclideanSpace ℝ (Fin k))} (hs_meas : MeasurableSet s) (hs_sub : s ⊆ ball y₀ R)
    (hs_proj : ∀ y ∈ s, WithLp.toLp 2 (fun j ↦ if j = i then (0 : ℝ) else y j) ∈ closure s)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ ball y₀ R)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG_cont : ContinuousOn G (closure s ∩ ball y₀ R))
    (hG0 : ∀ y ∈ closure s ∩ ball y₀ R, y i = 0 → G y = 0)
    {H : ℝ → EuclideanSpace ℝ (Fin k) → ℝ} {M_H : ℝ} (hM_H : 0 ≤ M_H)
    (hH_bdd : ∀ ε > 0, ∀ y ∈ s ∩ tsupport ψ, |H ε y| ≤ M_H) :
    Tendsto (fun ε : ℝ ↦
      ∫ y in s, ψ y * (ε⁻¹ * deriv cut1D (y i / ε)) * G y * H ε y) (𝓝[>] 0) (𝓝 0) := by
  have hr'_ex : ∃ r' : ℝ, r' < R ∧ tsupport ψ ⊆ closedBall y₀ r' := by
    by_cases hne : (tsupport ψ).Nonempty
    · obtain ⟨z_max, hz_max, hmax⟩ := hψc.isCompact.exists_isMaxOn hne
        (continuous_id.dist continuous_const).continuousOn
      have hlt : dist z_max y₀ < R := mem_ball.1 (hψs hz_max)
      refine ⟨(dist z_max y₀ + R) / 2, by linarith, fun z hz ↦ ?_⟩
      have hle : dist z y₀ ≤ dist z_max y₀ := hmax hz
      exact mem_closedBall.2 (by linarith)
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨R / 2, by linarith, by simp [hne]⟩
  obtain ⟨r', hr'_lt, hψ_cb⟩ := hr'_ex
  let K : Set (EuclideanSpace ℝ (Fin k)) := closure s ∩ closedBall y₀ r'
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall y₀ r').of_isClosed_subset
      (isClosed_closure.inter isClosed_closedBall) inter_subset_right
  have hK_sub : K ⊆ closure s ∩ ball y₀ R :=
    inter_subset_inter_right _ (closedBall_subset_ball hr'_lt)
  have hG_uc : UniformContinuousOn G K :=
    hK_cpt.uniformContinuousOn_of_continuous (hG_cont.mono hK_sub)
  obtain ⟨M_ψ0, hM_ψ0⟩ := hψc.isCompact.exists_bound_of_continuousOn hψ.continuous.continuousOn
  let M_ψ : ℝ := max M_ψ0 0
  have hM_ψ_nn : 0 ≤ M_ψ := le_max_right M_ψ0 0
  have hψ_bdd : ∀ y, |ψ y| ≤ M_ψ := fun y ↦ by
    by_cases hy : y ∈ tsupport ψ
    · have hle : |ψ y| ≤ M_ψ0 := by simpa [Real.norm_eq_abs] using hM_ψ0 y hy
      exact hle.trans (le_max_left M_ψ0 0)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact hM_ψ_nn
  obtain ⟨C_cut, hC_cut0, hcut_bdd⟩ := exists_bound_deriv_cut1D
  rw [Metric.tendsto_nhds]
  intro η hη
  let V₀ : ℝ := (2 * R) ^ (k - 1)
  have hV₀ : 0 ≤ V₀ := by positivity
  let D : ℝ := M_ψ * C_cut * M_H * V₀ + 1
  have hD_pos : 0 < D := by positivity
  let δ_G : ℝ := η / (2 * D)
  have hδ_G_pos : 0 < δ_G := by positivity
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.1 hG_uc δ_G hδ_G_pos
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun ε ⟨hε0, hεδ⟩ ↦ ?_
  rw [dist_zero_right]
  let strip : Set (EuclideanSpace ℝ (Fin k)) :=
    ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin k) | 0 ≤ y i ∧ y i ≤ ε}
  have hmeas_strip : MeasurableSet strip :=
    measurableSet_ball_inter_strip y₀ R i 0 ε
  have hvol : volume strip ≤ ENNReal.ofReal (V₀ * ε) := by
    simpa [V₀] using volume_ball_inter_strip_le y₀ hR.le i hε0.le
  have hfin : volume strip ≠ ⊤ := (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  let C₁ : ℝ := M_ψ * (ε⁻¹ * C_cut) * δ_G * M_H
  have hC₁ : 0 ≤ C₁ := by positivity
  have hg_int : Integrable (strip.indicator fun _ ↦ C₁) volume :=
    (integrableOn_const (hs := hfin) (C := C₁)).integrable_indicator hmeas_strip
  have hpt : ∀ᵐ y ∂(volume.restrict s),
      ‖ψ y * (ε⁻¹ * deriv cut1D (y i / ε)) * G y * H ε y‖ ≤
        strip.indicator (fun _ ↦ C₁) y := by
    refine ae_restrict_of_forall_mem hs_meas fun y hy ↦ ?_
    by_cases hst : y ∈ strip
    · rw [indicator_of_mem hst]
      by_cases hyψ : y ∈ tsupport ψ
      · have hyK : y ∈ K := ⟨subset_closure hy, hψ_cb hyψ⟩
        let y' : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ if j = i then (0 : ℝ) else y j)
        have hy'K : y' ∈ K := by
          refine ⟨hs_proj y hy, mem_closedBall.2 ?_⟩
          have hdist_le : dist y' y₀ ≤ dist y y₀ := by
            rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
            by_cases hji : j = i
            · subst hji; simp [y', hy₀, sq_nonneg]
            · simp [y', hji]
          exact hdist_le.trans (mem_closedBall.1 (hψ_cb hyψ))
        have hGy' : G y' = 0 := hG0 y' (hK_sub hy'K) (by simp [y'])
        have hdist_yy' : dist y y' < δ := by
          have heq : dist y y' = |y i| := by
            rw [dist_eq_norm, EuclideanSpace.norm_eq]
            have hsum : ∑ j : Fin k, ‖(y - y') j‖ ^ 2 = (y i) ^ 2 := by
              rw [Finset.sum_eq_single i]
              · simp [y', Real.norm_eq_abs, sq_abs]
              · intro j _ hji; simp [y', hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            rw [hsum, Real.sqrt_sq_eq_abs]
          rw [heq, abs_of_nonneg hst.2.1]
          exact hst.2.2.trans_lt hεδ
        have hGy : |G y| ≤ δ_G := by
          have h := huc y hyK y' hy'K hdist_yy'
          rw [hGy', Real.dist_eq, sub_zero] at h
          exact h.le
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hε0)]
        dsimp only [C₁]
        gcongr
        · exact hψ_bdd y
        · exact hcut_bdd _
        · exact hH_bdd ε hε0 y ⟨hy, hyψ⟩
      · simp [image_eq_zero_of_notMem_tsupport hyψ, hC₁]
    · rw [indicator_of_notMem hst]
      have hnotband : ¬(0 ≤ y i ∧ y i ≤ ε) := fun h ↦ hst ⟨hs_sub hy, h⟩
      rw [not_and_or, not_le, not_le] at hnotband
      have hd0 : deriv cut1D (y i / ε) = 0 := by
        rcases hnotband with hlt | hgt
        · exact deriv_cut1D_eq_zero_of_lt ((div_neg_of_neg_of_pos hlt hε0).trans (by norm_num))
        · exact deriv_cut1D_eq_zero_of_gt ((one_lt_div hε0).2 hgt)
      simp [hd0]
  have hle : ‖∫ y in s, ψ y * (ε⁻¹ * deriv cut1D (y i / ε)) * G y * H ε y‖ ≤
      C₁ * (V₀ * ε) := by
    calc ‖∫ y in s, ψ y * (ε⁻¹ * deriv cut1D (y i / ε)) * G y * H ε y‖
        ≤ ∫ y in s, strip.indicator (fun _ ↦ C₁) y :=
          norm_integral_le_of_norm_le hg_int.integrableOn hpt
      _ ≤ ∫ y, strip.indicator (fun _ ↦ C₁) y :=
          setIntegral_le_integral hg_int (.of_forall fun y ↦ indicator_nonneg (fun _ _ ↦ hC₁) y)
      _ = C₁ * (volume strip).toReal := by
          rw [integral_indicator_const _ hmeas_strip, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ C₁ * (V₀ * ε) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₁
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
          rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hcancel : C₁ * (V₀ * ε) = (M_ψ * C_cut * M_H * V₀) * δ_G := by
    dsimp only [C₁]
    have hinv : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε0.ne'
    calc M_ψ * (ε⁻¹ * C_cut) * δ_G * M_H * (V₀ * ε)
        = (M_ψ * C_cut * M_H * V₀) * δ_G * (ε⁻¹ * ε) := by ring
      _ = (M_ψ * C_cut * M_H * V₀) * δ_G := by rw [hinv, mul_one]
  calc ‖∫ y in s, ψ y * (ε⁻¹ * deriv cut1D (y i / ε)) * G y * H ε y‖
      ≤ (M_ψ * C_cut * M_H * V₀) * δ_G := hcancel ▸ hle
    _ < D * δ_G := by
        refine mul_lt_mul_of_pos_right ?_ hδ_G_pos
        dsimp only [D]; linarith
    _ = η / 2 := by
        dsimp only [δ_G]; field_simp [hD_pos.ne']
    _ < η := by linarith

end StripCutoffs

/-! ### Section 2: Reflection integration and DCT helpers -/

section ReflectionHelpers

/-- Coordinate reflection `reflectCoordAt i c` as a homeomorphism of `ℝ^k`. -/
@[expose] def reflectCoordAtHomeomorph {k : ℕ} (i : Fin k) (c : ℝ) :
    EuclideanSpace ℝ (Fin k) ≃ₜ EuclideanSpace ℝ (Fin k) where
  toFun := reflectCoordAt i c
  invFun := reflectCoordAt i c
  left_inv := reflectCoordAt_involutive i c
  right_inv := reflectCoordAt_involutive i c
  continuous_toFun := (contDiff_reflectCoordAt i c).continuous
  continuous_invFun := (contDiff_reflectCoordAt i c).continuous

/-- Evaluation of `reflectCoordAtHomeomorph i c` agrees with `reflectCoordAt i c`. -/
@[simp] theorem reflectCoordAtHomeomorph_apply {k : ℕ} (i : Fin k) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    reflectCoordAtHomeomorph i c y = reflectCoordAt i c y := rfl

/-- The coordinate reflection homeomorphism `reflectCoordAtHomeomorph i c` is self-inverse. -/
@[simp] theorem reflectCoordAtHomeomorph_symm {k : ℕ} (i : Fin k) (c : ℝ) :
    (reflectCoordAtHomeomorph i c).symm = reflectCoordAtHomeomorph i c := rfl

private lemma reflectCoordLinear_toCLM_apply' {k : ℕ} (i : Fin k)
    (w : EuclideanSpace ℝ (Fin k)) :
    (reflectCoordLinear i).toContinuousLinearMap w = reflectCoordLinear i w := rfl

/-- Chain rule for the gradient of a differentiable scalar function composed with the affine
coordinate reflection `reflectCoordAt i c`. -/
theorem gradient_comp_reflectCoordAt {k : ℕ} (i : Fin k) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : Differentiable ℝ φ)
    (y : EuclideanSpace ℝ (Fin k)) :
    ∇ (φ ∘ reflectCoordAt i c) y = reflectCoordLinear i (∇ φ (reflectCoordAt i c y)) := by
  have hfd : fderiv ℝ (φ ∘ reflectCoordAt i c) y =
      (fderiv ℝ φ (reflectCoordAt i c y)).comp (reflectCoordLinear i).toContinuousLinearMap :=
    ((hφ _).hasFDerivAt.comp y (hasFDerivAt_reflectCoordAt i c y)).fderiv
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd, ContinuousLinearMap.comp_apply,
    reflectCoordLinear_toCLM_apply', ← inner_gradient_left,
    real_inner_comm, inner_reflectCoordLinear_left, real_inner_comm]

/-- The scaled coordinate strip cutoff `y ↦ cut1D (y i / ε)` is `C¹` on `ℝ^k`. -/
theorem contDiff_cut1D_pos {k : ℕ} (i : Fin k) {ε : ℝ} :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin k) ↦ cut1D (y i / ε)) :=
  (contDiff_cut1D.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.div_const ε)

/-- Gradient formula for the scaled coordinate strip cutoff `z ↦ cut1D (z i / ε)`. -/
theorem gradient_cut1D_pos {k : ℕ} (i : Fin k) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin k) ↦ cut1D (z i / ε)) y =
      (ε⁻¹ * deriv cut1D (y i / ε)) • EuclideanSpace.single i (1 : ℝ) := by
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    ε⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
  have harg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) ↦ z i / ε) L y := by
    have heq : (fun z : EuclideanSpace ℝ (Fin k) ↦ z i / ε) = L := by
      ext z; simp [L, div_eq_inv_mul]
    rw [heq]; exact L.hasFDerivAt
  have hc : HasDerivAt cut1D (deriv cut1D (y i / ε)) (y i / ε) :=
    ((contDiff_cut1D.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
      one_ne_zero _).hasDerivAt
  have hcomp := hc.comp_hasFDerivAt y harg
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin k) ↦ cut1D (z i / ε)) y =
      deriv cut1D (y i / ε) • L := by
    simpa [Function.comp_def] using hcomp.fderiv
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd, smul_apply,
    inner_smul_left, EuclideanSpace.inner_single_left]
  change deriv cut1D (y i / ε) • (ε⁻¹ * w i) =
    starRingEnd ℝ (ε⁻¹ * deriv cut1D (y i / ε)) * (1 * w i)
  simp only [smul_eq_mul, starRingEnd_apply, star_trivial, one_mul]
  ring

/-- The reflected coordinate strip cutoff `y ↦ cut1D ((c - y i) / ε)` is `C¹` on `ℝ^k`. -/
theorem contDiff_cut1D_neg {k : ℕ} (i : Fin k) (c : ℝ) {ε : ℝ} :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin k) ↦ cut1D ((c - y i) / ε)) :=
  (contDiff_cut1D.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
    ((contDiff_const.sub
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff).div_const ε)

/-- Gradient formula for the reflected coordinate strip cutoff `z ↦ cut1D ((c - z i) / ε)`. -/
theorem gradient_cut1D_neg {k : ℕ} (i : Fin k) (c ε : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin k) ↦ cut1D ((c - z i) / ε)) y =
      (-(ε⁻¹ * deriv cut1D ((c - y i) / ε))) • EuclideanSpace.single i (1 : ℝ) := by
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    (-ε⁻¹) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
  have harg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) ↦ (c - z i) / ε) L y := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) ↦ c - z i)
        (-(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)) y := by
      have hsub := (hasFDerivAt_const c y).sub
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).hasFDerivAt
      rwa [zero_sub] at hsub
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) ↦ ε⁻¹ * (c - z i)) L y := by
      have hmul := h1.const_mul ε⁻¹
      have hL : ε⁻¹ • (-(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)) = L := by
        ext w; simp [L]
      rwa [hL] at hmul
    have hfun : (fun z : EuclideanSpace ℝ (Fin k) ↦ (c - z i) / ε) =
        (fun z : EuclideanSpace ℝ (Fin k) ↦ ε⁻¹ * (c - z i)) := by
      funext z; exact div_eq_inv_mul _ _
    rw [hfun]; exact h2
  have hc : HasDerivAt cut1D (deriv cut1D ((c - y i) / ε)) ((c - y i) / ε) :=
    ((contDiff_cut1D.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
      one_ne_zero _).hasDerivAt
  have hcomp := hc.comp_hasFDerivAt y harg
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin k) ↦ cut1D ((c - z i) / ε)) y =
      deriv cut1D ((c - y i) / ε) • L := by
    simpa [Function.comp_def] using hcomp.fderiv
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd, smul_apply,
    inner_smul_left, EuclideanSpace.inner_single_left]
  change deriv cut1D ((c - y i) / ε) • ((-ε⁻¹) * w i) =
    starRingEnd ℝ (-(ε⁻¹ * deriv cut1D ((c - y i) / ε))) * (1 * w i)
  simp only [smul_eq_mul, starRingEnd_apply, star_trivial, one_mul]
  ring

/-- Product rule for the gradient of two scalar functions differentiable at `y`. -/
theorem gradient_mul_eq {k : ℕ} {f g : EuclideanSpace ℝ (Fin k) → ℝ}
    {y : EuclideanSpace ℝ (Fin k)} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    ∇ (fun z ↦ f z * g z) y = g y • ∇ f y + f y • ∇ g y := by
  have hfd : fderiv ℝ (fun z ↦ f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd,
    add_apply, smul_apply, smul_apply, inner_add_left, inner_smul_left, inner_smul_left,
    inner_gradient_left, inner_gradient_left]
  simp only [smul_eq_mul, starRingEnd_apply, star_trivial]
  ring

/-- Splits an integral over a measurable set `s ⊆ ℝ^k` across the null coordinate hyperplane
`{y i = c}` into the two strict half-spaces `{y i < c}` and `{c < y i}`. -/
theorem setIntegral_split_hyperplane {k : ℕ} {s : Set (EuclideanSpace ℝ (Fin k))}
    (hs : MeasurableSet s) (i : Fin k) (c : ℝ)
    {F : EuclideanSpace ℝ (Fin k) → ℝ} (hF : IntegrableOn F s volume) :
    ∫ y in s, F y =
      (∫ y in s ∩ {y : EuclideanSpace ℝ (Fin k) | y i < c}, F y) +
      (∫ y in s ∩ {y : EuclideanSpace ℝ (Fin k) | c < y i}, F y) := by
  let s_lt := s ∩ {y : EuclideanSpace ℝ (Fin k) | y i < c}
  let s_gt := s ∩ {y : EuclideanSpace ℝ (Fin k) | c < y i}
  have hlt_m : MeasurableSet s_lt :=
    hs.inter (isOpen_lt (EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous continuous_const).measurableSet
  have hgt_m : MeasurableSet s_gt :=
    hs.inter (isOpen_lt continuous_const (EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous).measurableSet
  have hdisj : Disjoint s_lt s_gt := disjoint_left.2 fun y h1 h2 ↦
    lt_asymm (show y i < c from h1.2) (show c < y i from h2.2)
  have hae : (s : Set (EuclideanSpace ℝ (Fin k))) =ᵐ[volume] (s_lt ∪ s_gt : Set _) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (fun y hy ↦ ?_) (volume_coord_hyperplane_eq_zero i c)
      rcases lt_trichotomy (y i) c with h | h | h
      · exact absurd (Or.inl ⟨hy.1, h⟩) hy.2
      · exact h
      · exact absurd (Or.inr ⟨hy.1, h⟩) hy.2
    · refine measure_mono_null (fun y hy ↦ ?_) (measure_empty (μ := volume))
      rcases hy.1 with h | h
      · exact absurd h.1 hy.2
      · exact absurd h.1 hy.2
  rw [setIntegral_congr_set hae,
    setIntegral_union hdisj hgt_m (hF.mono_set inter_subset_left) (hF.mono_set inter_subset_left)]

/-- Change of variables for the set integral under the measure-preserving coordinate reflection
`reflectCoordAt i c`. -/
theorem setIntegral_comp_reflectCoordAt {k : ℕ} (i : Fin k) (c : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin k))} (_hs : MeasurableSet s)
    (F : EuclideanSpace ℝ (Fin k) → ℝ) :
    ∫ y in reflectCoordAt i c ⁻¹' s, F (reflectCoordAt i c y) = ∫ z in s, F z :=
  (measurePreserving_reflectCoordAt i c).setIntegral_preimage_emb
    (reflectCoordAtHomeomorph i c).measurableEmbedding F s

/-- A function continuous on `K ∩ closure s` for a compact set `K` and vanishing on `s \ K` is
integrable on the measurable set `s`. -/
theorem integrableOn_of_continuousOn_inter_compact {k : ℕ}
    {s K : Set (EuclideanSpace ℝ (Fin k))} (hs : MeasurableSet s) (hK : IsCompact K)
    {F : EuclideanSpace ℝ (Fin k) → ℝ} (hF : ContinuousOn F (K ∩ closure s))
    (hF0 : ∀ y ∈ s, y ∉ K → F y = 0) :
    IntegrableOn F s volume := by
  have hKc : IsCompact (K ∩ closure s) := hK.inter_right isClosed_closure
  have hint : IntegrableOn F (K ∩ closure s) volume := hF.integrableOn_compact hKc
  refine (integrableOn_congr_fun (fun y hy ↦ ?_) hs).2
    (hint.integrable_indicator hKc.measurableSet).integrableOn
  by_cases hyK : y ∈ K
  · simp [indicator_of_mem (show y ∈ K ∩ closure s from ⟨hyK, subset_closure hy⟩)]
  · simp [indicator_of_notMem (show y ∉ K ∩ closure s from fun h ↦ hyK h.1), hF0 y hy hyK]

/-- Dominated convergence for multiplying an integrable function `F` on a measurable set `s` by a
family of continuous cutoffs `η ε` bounded by `1` on `s` that converge pointwise to `1` on `s` as
`ε → 0⁺`. -/
theorem tendsto_setIntegral_mul_cutoff {k : ℕ} {s : Set (EuclideanSpace ℝ (Fin k))}
    (hs : MeasurableSet s) {F : EuclideanSpace ℝ (Fin k) → ℝ}
    (hF : IntegrableOn F s volume)
    {η : ℝ → EuclideanSpace ℝ (Fin k) → ℝ}
    (hη_cont : ∀ ε > 0, Continuous (η ε))
    (hη_bdd : ∀ ε > 0, ∀ y ∈ s, |η ε y| ≤ 1)
    (hη_lim : ∀ y ∈ s, Tendsto (fun ε : ℝ ↦ η ε y) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun ε : ℝ ↦ ∫ y in s, F y * η ε y) (𝓝[>] 0) (𝓝 (∫ y in s, F y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖F y‖) ?_ ?_ hF.norm ?_
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
    exact hF.aestronglyMeasurable.mul (hη_cont ε hε).aestronglyMeasurable
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
    refine ae_restrict_of_forall_mem hs fun y hy ↦ ?_
    rw [norm_mul, Real.norm_eq_abs]
    calc ‖F y‖ * |η ε y| ≤ ‖F y‖ * 1 := mul_le_mul_of_nonneg_left (hη_bdd ε hε y hy) (norm_nonneg _)
      _ = ‖F y‖ := mul_one _
  · refine ae_restrict_of_forall_mem hs fun y hy ↦ ?_
    simpa [mul_one] using tendsto_const_nhds.mul (hη_lim y hy)

/-- For `r > 0`, `cut1D (r / ε)` tends to `1` as `ε → 0⁺`. -/
theorem tendsto_cut1D_div_one {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ cut1D (r / ε)) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) fun ε ⟨hε0, hεr⟩ ↦ ?_
  exact (cut1D_one_of_ge ((one_le_div hε0).2 hεr.le)).symm

/-- The bilinear-form map `y ↦ matrixBilinearForm (C.cylA y)` of the pulled-back principal matrix
is continuous on `C.cylTubeBig`. -/
theorem continuousOn_matrixBilinearForm_cylA {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {y₀ : EuclideanSpace ℝ (Fin (d + 1))}
    (C : CrossFermiChart Ω y₀) :
    ContinuousOn (fun y ↦ matrixBilinearForm (cylA C y)) (cylTubeBig C) := by
  let E := EuclideanSpace ℝ (Fin (d + 2))
  have hDF_c : ContinuousOn (fun y ↦ fderiv ℝ (cylΦ C) y) (cylTubeBig C) :=
    ((contDiffOn_cylΦ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
      (isOpen_cylTubeBig C) le_rfl
  have hDΨ_c : ContinuousOn (fun y ↦ fderiv ℝ (cylΨ C) (cylΦ C y)) (cylTubeBig C) :=
    (((contDiffOn_cylΨ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
      (isOpen_cylImageBig C) le_rfl).comp (contDiffOn_cylΦ C).continuousOn (cylΦ_mapsTo C)
  have hJ_c : ContinuousOn (fun y ↦ |(fderiv ℝ (cylΦ C) y).det|) (cylTubeBig C) :=
    continuous_abs.comp_continuousOn
      ((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp_continuousOn hDF_c)
  let adj : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.adjoint
  let toD : E →L[ℝ] (E →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  let T : E → (E →L[ℝ] E) := fun y ↦ (fderiv ℝ (cylΨ C) (cylΦ C y)).adjoint
  have hT_c : ContinuousOn T (cylTubeBig C) := adj.continuous.comp_continuousOn hDΨ_c
  let F₁ : E → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    fun y ↦ (ContinuousLinearMap.compL ℝ E E ℝ).flip (T y)
  let F₂ : E → E →L[ℝ] (E →L[ℝ] ℝ) :=
    fun y ↦ (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) toD (T y)
  have hF₁_c : ContinuousOn F₁ (cylTubeBig C) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip.continuous.comp_continuousOn hT_c
  have hF₂_c : ContinuousOn F₂ (cylTubeBig C) :=
    ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) toD).continuous.comp_continuousOn hT_c
  have hquad_c : ContinuousOn (fun y ↦ |(fderiv ℝ (cylΦ C) y).det| • (F₁ y).comp (F₂ y))
      (cylTubeBig C) := hJ_c.smul (hF₁_c.clm_comp hF₂_c)
  refine hquad_c.congr fun y hy ↦ ?_
  have hdet := det_fderiv_cylΦ_ne_zero C hy
  have hcomp := fderiv_cylΨ_comp_fderiv_cylΦ C hy
  have hadj : ∀ v : E, (fderiv ℝ (cylΦ C) y).adjoint (T y v) = v := fun v ↦ by
    have h1 : (fderiv ℝ (cylΦ C) y).adjoint.comp (T y) = ContinuousLinearMap.id ℝ E := by
      dsimp only [T]
      rw [← ContinuousLinearMap.adjoint_comp, hcomp, ContinuousLinearMap.adjoint_id]
    exact congrArg (fun L ↦ L v) h1
  ext η ξ
  calc matrixBilinearForm (cylA C y) η ξ
      = matrixBilinearForm (pullbackPrincipal (cylΦ C) (fun _ ↦ 1) y)
          ((fderiv ℝ (cylΦ C) y).adjoint (T y η))
          ((fderiv ℝ (cylΦ C) y).adjoint (T y ξ)) := by
        rw [cylA_eq C, hadj η, hadj ξ]
    _ = |(fderiv ℝ (cylΦ C) y).det| * ⟪T y η, T y ξ⟫_ℝ := by
        rw [matrixBilinearForm_pullbackPrincipal _ hdet, matrixBilinearForm_one_eq_inner]
    _ = (|(fderiv ℝ (cylΦ C) y).det| • (F₁ y).comp (F₂ y)) η ξ := by
        simp only [smul_apply, ContinuousLinearMap.comp_apply, F₁, F₂, toD,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, smul_eq_mul]
        rfl

/-- Pulling back a drift field `k` that is continuous on `C.cylΦ '' s` along `C.cylΦ` yields a
continuous drift field on `s ⊆ C.cylTubeBig`. -/
theorem continuousOn_pullbackDrift {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {y₀ : EuclideanSpace ℝ (Fin (d + 1))}
    (C : CrossFermiChart Ω y₀) {s : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hs : s ⊆ cylTubeBig C)
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hk : ContinuousOn k (cylΦ C '' s)) :
    ContinuousOn (pullbackDrift (cylΦ C) k) s := by
  have hDF_c : ContinuousOn (fun y ↦ fderiv ℝ (cylΦ C) y) s :=
    (((contDiffOn_cylΦ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
      (isOpen_cylTubeBig C) le_rfl).mono hs
  have hDΨ_c : ContinuousOn (fun y ↦ fderiv ℝ (cylΨ C) (cylΦ C y)) s :=
    ((((contDiffOn_cylΨ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
      (isOpen_cylImageBig C) le_rfl).comp (contDiffOn_cylΦ C).continuousOn
      (cylΦ_mapsTo C)).mono hs
  have hJ_c : ContinuousOn (fun y ↦ |(fderiv ℝ (cylΦ C) y).det|) s :=
    continuous_abs.comp_continuousOn
      ((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp_continuousOn hDF_c)
  have hkΦ : ContinuousOn (fun y ↦ k (cylΦ C y)) s :=
    hk.comp ((contDiffOn_cylΦ C).continuousOn.mono hs) (mapsTo_image (cylΦ C) s)
  have hform : ContinuousOn
      (fun y ↦ |(fderiv ℝ (cylΦ C) y).det| •
        (fderiv ℝ (cylΨ C) (cylΦ C y) (k (cylΦ C y)))) s :=
    hJ_c.smul (hDΨ_c.clm_apply hkΦ)
  refine hform.congr fun y hy ↦ ?_
  have hyT : y ∈ cylTubeBig C := hs hy
  have hdet := det_fderiv_cylΦ_ne_zero C hyT
  have hcomp := fderiv_cylΨ_comp_fderiv_cylΦ C hyT
  refine ext_inner_right ℝ fun v ↦ ?_
  have hv : v = (fderiv ℝ (cylΦ C) y).adjoint ((fderiv ℝ (cylΨ C) (cylΦ C y)).adjoint v) := by
    have h1 : (fderiv ℝ (cylΦ C) y).adjoint.comp (fderiv ℝ (cylΨ C) (cylΦ C y)).adjoint =
        ContinuousLinearMap.id ℝ _ := by
      rw [← ContinuousLinearMap.adjoint_comp, hcomp, ContinuousLinearMap.adjoint_id]
    exact (congrArg (fun L ↦ L v) h1).symm
  conv_lhs => rw [hv]
  rw [inner_pullbackDrift_adjoint _ hdet, inner_smul_left, starRingEnd_apply, star_trivial,
    ContinuousLinearMap.adjoint_inner_right]

/-- Pulling back a scalar density `g` that is continuous on `C.cylΦ '' s` along `C.cylΦ` yields a
continuous density on `s ⊆ C.cylTubeBig`. -/
theorem continuousOn_pullbackDensity {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {y₀ : EuclideanSpace ℝ (Fin (d + 1))}
    (C : CrossFermiChart Ω y₀) {s : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hs : s ⊆ cylTubeBig C)
    {g : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hg : ContinuousOn g (cylΦ C '' s)) :
    ContinuousOn (pullbackDensity (cylΦ C) g) s := by
  have hDF_c : ContinuousOn (fun y ↦ fderiv ℝ (cylΦ C) y) s :=
    (((contDiffOn_cylΦ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
      (isOpen_cylTubeBig C) le_rfl).mono hs
  have hJ_c : ContinuousOn (fun y ↦ |(fderiv ℝ (cylΦ C) y).det|) s :=
    continuous_abs.comp_continuousOn
      ((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp_continuousOn hDF_c)
  have hgΦ : ContinuousOn (fun y ↦ g (cylΦ C y)) s :=
    hg.comp ((contDiffOn_cylΦ C).continuousOn.mono hs) (mapsTo_image (cylΦ C) s)
  exact (hJ_c.mul hgΦ).congr fun y _ ↦ pullbackDensity_apply (cylΦ C) g y

end ReflectionHelpers

end TauCeti.PDE
