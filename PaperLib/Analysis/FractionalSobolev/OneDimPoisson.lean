module

public import PaperLib.Analysis.FractionalSobolev.PointwiseC11
public import PaperLib.Analysis.FractionalSobolev.Torsion

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The 1D Interval Fractional Poisson Pole Kernel

For `0 < s < 1` and exterior pole `t > 1`, this module computes the exact pointwise fractional
Laplacian `(-Δ)^s` on `(-1, 1)` of the one-dimensional interval boundary pole profile
`P_{s, t}(y) = (1 - y^2)_+^s / (t - y)` under standard Lean axioms. Via the involutive Möbius
diffeomorphism `M(w) = (1 - t w) / (t - w)` of `(-1, 1)`, Cauchy principal-value sliver bounds of
order `O(ε^{2 - 2s})`, and explicit antiderivative evaluation canceling the exterior integral on
`ℝ \ (-1, 1)`, `fracLaplacianPointwise s P_{s, t} x` reduces to
`fracLaplacianPointwise_oneDimTorsion`
at `ξ = M(x)` and equals `c_{1, 2s} (sin (π s) / π)⁻¹ (t^2 - 1)^s / (t - x)^{1 + 2s}`.

## Main declarations

* `TauCeti.RealFracSobolev.oneDimPoissonConst`
* `TauCeti.RealFracSobolev.oneDimPoissonPole`
* `TauCeti.RealFracSobolev.fracLaplacianPointwise_oneDimPoissonPole`
* `TauCeti.RealFracSobolev.fracLaplacianPointwise_oneDimPoissonPole_neg`
* `TauCeti.RealFracSobolev.not_fracLaplacianPointwise_oneDimPoissonPole_const`
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

section OneDimPoissonAndStepHarmonic

/-- Normalization constant `a_s = sin (π s) / π` of the 1D interval fractional Poisson kernel. -/
@[expose] def oneDimPoissonConst (s : ℝ) : ℝ := Real.sin (Real.pi * s) / Real.pi

theorem oneDimPoissonConst_def (s : ℝ) :
    oneDimPoissonConst s = Real.sin (Real.pi * s) / Real.pi := rfl

theorem oneDimPoissonConst_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < oneDimPoissonConst s :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])) Real.pi_pos

/-- Boundary pole profile `P_{s, t}(y) = (1 - y^2)_+^s / (t - y)` (`t > 1`, `y ∈ ℝ`). -/
@[expose] def oneDimPoissonPole (s t y : ℝ) : ℝ := MeasureTheory.oneDimTorsion s y / (t - y)

theorem oneDimPoissonPole_def (s t y : ℝ) :
    oneDimPoissonPole s t y = MeasureTheory.oneDimTorsion s y / (t - y) := rfl

theorem oneDimPoissonPole_eq_zero_of_one_le_abs {s t y : ℝ} (hs₀ : 0 < s) (hy : 1 ≤ |y|) :
    oneDimPoissonPole s t y = 0 := by
  rw [oneDimPoissonPole_def, MeasureTheory.oneDimTorsion_eq_zero_of_one_le_abs hs₀ hy, zero_div]

theorem continuous_oneDimPoissonPole {s t : ℝ} (hs₀ : 0 < s) (ht : 1 < t) :
    Continuous (oneDimPoissonPole s t) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y < (1 + t) / 2
  · have hcont : ContinuousOn (fun z : ℝ ↦ MeasureTheory.oneDimTorsion s z / (t - z))
        (Iio ((1 + t) / 2)) :=
      (MeasureTheory.continuous_oneDimTorsion hs₀.le).continuousOn.div
        (continuous_const.sub continuous_id).continuousOn fun z hz ↦ by
          rw [mem_Iio] at hz
          exact (by linarith : 0 < t - z).ne'
    exact hcont.continuousAt (isOpen_Iio.mem_nhds hy)
  · have hy1 : 1 < y := by linarith
    have hev : oneDimPoissonPole s t =ᶠ[𝓝 y] 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hy1] with z hz
      exact oneDimPoissonPole_eq_zero_of_one_le_abs hs₀
        ((le_abs_self z).trans' (le_of_lt hz))
    exact continuousAt_const.congr hev.symm

theorem hasCompactSupport_oneDimPoissonPole {s t : ℝ} (hs₀ : 0 < s) :
    HasCompactSupport (oneDimPoissonPole s t) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun y hy ↦ by
    rw [mem_Icc, ← abs_le]
    by_contra! hgt
    exact hy (oneDimPoissonPole_eq_zero_of_one_le_abs hs₀ hgt.le)

theorem memWeightedLs_oneDimPoissonPole {s t : ℝ} (hs₀ : 0 < s) (ht : 1 < t) :
    MemWeightedLs s (oneDimPoissonPole s t) :=
  memWeightedLs_of_memLp hs₀ one_le_two
    ((continuous_oneDimPoissonPole hs₀ ht).memLp_of_hasCompactSupport
      (hasCompactSupport_oneDimPoissonPole hs₀) (μ := (volume : Measure ℝ)) (p := 2))

theorem contDiffOn_oneDimPoissonPole {s t : ℝ} (ht : 1 < t) (k : ℕ∞) :
    ContDiffOn ℝ k (oneDimPoissonPole s t) (Ioo (-1 : ℝ) 1) := by
  have heq : EqOn (oneDimPoissonPole s t) (fun y : ℝ ↦ (1 - y ^ 2) ^ s / (t - y))
      (Ioo (-1 : ℝ) 1) := fun y hy ↦ by
    rw [oneDimPoissonPole_def, MeasureTheory.oneDimTorsion_def,
      max_eq_left (by nlinarith [hy.1, hy.2])]
  refine (ContDiffOn.div ?_ (contDiffOn_const.sub contDiffOn_id)
    fun y hy ↦ by simp only [id_eq]; exact (by linarith [hy.2] : 0 < t - y).ne').congr heq
  exact (contDiffOn_const.sub (contDiffOn_id.pow 2)).rpow_const_of_ne fun y hy ↦ by
    simp only [id_eq]
    exact (by nlinarith [hy.1, hy.2] : 0 < 1 - y ^ 2).ne'

theorem isLocC11On_oneDimPoissonPole {s t : ℝ} (ht : 1 < t) :
    MeasureTheory.IsLocC11On (oneDimPoissonPole s t) (Ioo (-1 : ℝ) 1) :=
  MeasureTheory.IsLocC11On.of_contDiffOn_two isOpen_Ioo (contDiffOn_oneDimPoissonPole ht 2)

private lemma integral_exterior_inv_rpow {s x : ℝ} (hs₀ : 0 < s) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn (fun y : ℝ ↦ (|x - y| ^ (1 + 2 * s))⁻¹) (Iic (-1 : ℝ) ∪ Ici (1 : ℝ)) volume ∧
      (∫ y in (Iic (-1 : ℝ) ∪ Ici (1 : ℝ)), (|x - y| ^ (1 + 2 * s))⁻¹) =
        (1 / (2 * s)) * ((1 - x) ^ (-2 * s) + (1 + x) ^ (-2 * s)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have hr_int : ∀ a : ℝ, 0 < a →
      IntegrableOn (fun u : ℝ ↦ u ^ (-(1 + 2 * s))) (Ioi a) volume ∧
        (∫ u in Ioi a, u ^ (-(1 + 2 * s))) = (1 / (2 * s)) * a ^ (-2 * s) := fun a ha ↦ by
    refine ⟨integrableOn_Ioi_rpow_of_lt (by linarith) ha, ?_⟩
    rw [integral_Ioi_rpow_of_lt (by linarith) ha]
    have hexp : -(1 + 2 * s) + 1 = -2 * s := by ring
    rw [hexp]
    field_simp [hs₀.ne']
  have hright_pre : (fun y : ℝ ↦ y - x) ⁻¹' Ioi (1 - x) = Ioi (1 : ℝ) := by
    ext y; simp
  have hright_int : IntegrableOn (fun y : ℝ ↦ (|x - y| ^ (1 + 2 * s))⁻¹) (Ici 1) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have h1 := ((measurePreserving_sub_right (volume : Measure ℝ) x).integrableOn_comp_preimage
      (MeasurableEquiv.subRight x).measurableEmbedding).mpr (hr_int (1 - x) h1x).1
    rw [hright_pre] at h1
    refine h1.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    dsimp only [Function.comp_apply]
    rw [abs_sub_comm, abs_of_pos (by linarith [mem_Ioi.mp hy, hx.2]),
      Real.rpow_neg (by linarith [mem_Ioi.mp hy, hx.2])]
  have hright_val : (∫ y in Ici (1 : ℝ), (|x - y| ^ (1 + 2 * s))⁻¹) =
      (1 / (2 * s)) * (1 - x) ^ (-2 * s) := by
    rw [integral_Ici_eq_integral_Ioi, ← (hr_int (1 - x) h1x).2, ← hright_pre]
    have heq := (measurePreserving_sub_right (volume : Measure ℝ) x).setIntegral_preimage_emb
      (MeasurableEquiv.subRight x).measurableEmbedding
      (fun u : ℝ ↦ u ^ (-(1 + 2 * s))) (Ioi (1 - x))
    rw [← heq, hright_pre]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [abs_sub_comm, abs_of_pos (by linarith [mem_Ioi.mp hy, hx.2]),
      Real.rpow_neg (by linarith [mem_Ioi.mp hy, hx.2])]
  have hmp_left : MeasurePreserving (fun y : ℝ ↦ x - y) volume volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) x).comp
        (Measure.measurePreserving_neg volume)
  have hleft_pre : (fun y : ℝ ↦ x - y) ⁻¹' Ioi (1 + x) = Iio (-1 : ℝ) := by
    ext y; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  have hleft_int : IntegrableOn (fun y : ℝ ↦ (|x - y| ^ (1 + 2 * s))⁻¹) (Iic (-1)) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h1 := (hmp_left.integrableOn_comp_preimage
      (MeasurableEquiv.subLeft x).measurableEmbedding).mpr (hr_int (1 + x) h1px).1
    rw [hleft_pre] at h1
    refine h1.congr_fun (fun y hy ↦ ?_) measurableSet_Iio
    dsimp only [Function.comp_apply]
    rw [abs_of_pos (by linarith [mem_Iio.mp hy, hx.1]),
      Real.rpow_neg (by linarith [mem_Iio.mp hy, hx.1])]
  have hleft_val : (∫ y in Iic (-1 : ℝ), (|x - y| ^ (1 + 2 * s))⁻¹) =
      (1 / (2 * s)) * (1 + x) ^ (-2 * s) := by
    rw [integral_Iic_eq_integral_Iio, ← (hr_int (1 + x) h1px).2]
    have heq := hmp_left.setIntegral_preimage_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding
      (fun u : ℝ ↦ u ^ (-(1 + 2 * s))) (Ioi (1 + x))
    rw [← heq, hleft_pre]
    refine setIntegral_congr_fun measurableSet_Iio fun y hy ↦ ?_
    rw [abs_of_pos (by linarith [mem_Iio.mp hy, hx.1]),
      Real.rpow_neg (by linarith [mem_Iio.mp hy, hx.1])]
  have hdisj : Disjoint (Iic (-1 : ℝ)) (Ici (1 : ℝ)) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [mem_Iic.mp hy1, mem_Ici.mp hy2]
  refine ⟨hleft_int.union hright_int, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ici hleft_int hright_int, hleft_val, hright_val]
  ring

private lemma tendsto_mobius_aux_symm {s t ξ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hξ : ξ ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦
        ∫ w in (Ioo (-1 : ℝ) (ξ - δ) ∪ Ioo (ξ + δ) 1),
          ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / |ξ - w| ^ (1 + 2 * s))
      (𝓝[>] 0)
      (𝓝 ((1 / (2 * s)) * ((1 - ξ) ^ (-2 * s) + (1 + ξ) ^ (-2 * s) -
        (t - ξ) ^ (-2 * s) *
          (((t - 1) / (1 - ξ)) ^ (2 * s) + ((t + 1) / (1 + ξ)) ^ (2 * s))))) := by
  have htξ : 0 < t - ξ := by linarith [hξ.2]
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2
  have h1pξ : 0 < 1 + ξ := by linarith [hξ.1]
  set r₀ : ℝ := min (min (1 - ξ) (1 + ξ)) ((t - ξ) / 2)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min h1ξ h1pξ) (half_pos htξ)
  let F_right : ℝ → ℝ := fun w ↦
    -(1 / (2 * s)) * ((t - ξ) ^ (-2 * s) * ((t - w) / (w - ξ)) ^ (2 * s) - (w - ξ) ^ (-2 * s))
  let F_left : ℝ → ℝ := fun w ↦
    (1 / (2 * s)) * ((t - ξ) ^ (-2 * s) * ((t - w) / (ξ - w)) ^ (2 * s) - (ξ - w) ^ (-2 * s))
  have hd_right : ∀ w ∈ Ioo ξ t,
      HasDerivAt F_right
        (((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / (w - ξ) ^ (1 + 2 * s)) w := by
    intro w hw
    have hwξ : 0 < w - ξ := sub_pos.mpr hw.1
    have htw : 0 < t - w := sub_pos.mpr hw.2
    have hq_pos : 0 < (t - w) / (w - ξ) := div_pos htw hwξ
    have hd_q : HasDerivAt (fun z : ℝ ↦ (t - z) / (z - ξ)) (-(t - ξ) / (w - ξ) ^ 2) w := by
      have h1 : HasDerivAt (fun z : ℝ ↦ t - z) (-1) w := by
        simpa using (hasDerivAt_id w).const_sub t
      have h2 : HasDerivAt (fun z : ℝ ↦ z - ξ) 1 w := by
        simpa using (hasDerivAt_id w).sub_const ξ
      exact (h1.div h2 hwξ.ne').congr_deriv (by ring)
    have hd1 : HasDerivAt (fun z : ℝ ↦ ((t - z) / (z - ξ)) ^ (2 * s))
        (-(t - ξ) / (w - ξ) ^ 2 * (2 * s) * ((t - w) / (w - ξ)) ^ (2 * s - 1)) w :=
      hd_q.rpow_const (p := 2 * s) (Or.inl hq_pos.ne')
    have hd2 : HasDerivAt (fun z : ℝ ↦ (z - ξ) ^ (-2 * s))
        (1 * (-2 * s) * (w - ξ) ^ (-2 * s - 1)) w :=
      ((hasDerivAt_id w).sub_const ξ).rpow_const (p := -2 * s) (Or.inl hwξ.ne')
    refine (((hd1.const_mul ((t - ξ) ^ (-2 * s))).sub hd2).const_mul
      (-(1 / (2 * s)))).congr_deriv ?_
    rw [Real.div_rpow htw.le hwξ.le, one_mul]
    have hp1 : (t - ξ) ^ (-2 * s) * (t - ξ) = (t - ξ) ^ (1 - 2 * s) := by
      rw [← Real.rpow_add_one htξ.ne']; congr 1; ring
    have hp2 : (w - ξ) ^ (2 * s - 1) * (w - ξ) ^ 2 = (w - ξ) ^ (1 + 2 * s) := by
      rw [← Real.rpow_two, ← Real.rpow_add hwξ]; congr 1; ring
    have hp3 : (w - ξ) ^ (-2 * s - 1) = ((w - ξ) ^ (1 + 2 * s))⁻¹ := by
      rw [← Real.rpow_neg hwξ.le]; congr 1; ring
    rw [hp3]
    calc -(1 / (2 * s)) * ((t - ξ) ^ (-2 * s) *
          (-(t - ξ) / (w - ξ) ^ 2 * (2 * s) * ((t - w) ^ (2 * s - 1) / (w - ξ) ^ (2 * s - 1))) -
          (-2 * s) * ((w - ξ) ^ (1 + 2 * s))⁻¹)
        = ((t - ξ) ^ (-2 * s) * (t - ξ)) * (t - w) ^ (2 * s - 1) /
            ((w - ξ) ^ (2 * s - 1) * (w - ξ) ^ 2) - ((w - ξ) ^ (1 + 2 * s))⁻¹ := by
            field_simp [hs₀.ne', hwξ.ne', (Real.rpow_pos_of_pos hwξ (2 * s - 1)).ne']
            ring
      _ = ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / (w - ξ) ^ (1 + 2 * s) := by
            rw [hp1, hp2, sub_div, one_div]
  have hd_left : ∀ w ∈ Iio ξ,
      HasDerivAt F_left
        (((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / (ξ - w) ^ (1 + 2 * s)) w := by
    intro w hw
    have hξw : 0 < ξ - w := sub_pos.mpr hw
    have htw : 0 < t - w := by linarith [htξ, hξw]
    have hq_pos : 0 < (t - w) / (ξ - w) := div_pos htw hξw
    have hd_q : HasDerivAt (fun z : ℝ ↦ (t - z) / (ξ - z)) ((t - ξ) / (ξ - w) ^ 2) w := by
      have h1 : HasDerivAt (fun z : ℝ ↦ t - z) (-1) w := by
        simpa using (hasDerivAt_id w).const_sub t
      have h2 : HasDerivAt (fun z : ℝ ↦ ξ - z) (-1) w := by
        simpa using (hasDerivAt_id w).const_sub ξ
      exact (h1.div h2 hξw.ne').congr_deriv (by ring)
    have hd1 : HasDerivAt (fun z : ℝ ↦ ((t - z) / (ξ - z)) ^ (2 * s))
        ((t - ξ) / (ξ - w) ^ 2 * (2 * s) * ((t - w) / (ξ - w)) ^ (2 * s - 1)) w :=
      hd_q.rpow_const (p := 2 * s) (Or.inl hq_pos.ne')
    have hd2 : HasDerivAt (fun z : ℝ ↦ (ξ - z) ^ (-2 * s))
        ((2 * s) * (ξ - w) ^ (-2 * s - 1)) w := by
      have hsub : HasDerivAt (fun z : ℝ ↦ ξ - z) (-1) w := by
        simpa using (hasDerivAt_id w).const_sub ξ
      exact (hsub.rpow_const (p := -2 * s) (Or.inl hξw.ne')).congr_deriv (by ring)
    refine (((hd1.const_mul ((t - ξ) ^ (-2 * s))).sub hd2).const_mul (1 / (2 * s))).congr_deriv ?_
    rw [Real.div_rpow htw.le hξw.le]
    have hp1 : (t - ξ) ^ (-2 * s) * (t - ξ) = (t - ξ) ^ (1 - 2 * s) := by
      rw [← Real.rpow_add_one htξ.ne']; congr 1; ring
    have hp2 : (ξ - w) ^ (2 * s - 1) * (ξ - w) ^ 2 = (ξ - w) ^ (1 + 2 * s) := by
      rw [← Real.rpow_two, ← Real.rpow_add hξw]; congr 1; ring
    have hp3 : (ξ - w) ^ (-2 * s - 1) = ((ξ - w) ^ (1 + 2 * s))⁻¹ := by
      rw [← Real.rpow_neg hξw.le]; congr 1; ring
    rw [hp3]
    calc (1 / (2 * s)) * ((t - ξ) ^ (-2 * s) *
          ((t - ξ) / (ξ - w) ^ 2 * (2 * s) * ((t - w) ^ (2 * s - 1) / (ξ - w) ^ (2 * s - 1))) -
          (2 * s) * ((ξ - w) ^ (1 + 2 * s))⁻¹)
        = ((t - ξ) ^ (-2 * s) * (t - ξ)) * (t - w) ^ (2 * s - 1) /
            ((ξ - w) ^ (2 * s - 1) * (ξ - w) ^ 2) - ((ξ - w) ^ (1 + 2 * s))⁻¹ := by
            field_simp [hs₀.ne', hξw.ne']
      _ = ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / (ξ - w) ^ (1 + 2 * s) := by
            rw [hp1, hp2, sub_div, one_div]
  have hmid_lim : Tendsto (fun δ : ℝ ↦ F_left (ξ - δ) - F_right (ξ + δ)) (𝓝[>] 0) (𝓝 0) := by
    let ψ : ℝ → ℝ := fun z ↦ z ^ (2 * s)
    have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Icc ((t - ξ) / 2) (t - ξ + r₀)) :=
      contDiffOn_id.rpow_const_of_ne fun z hz ↦ (lt_of_lt_of_le (half_pos htξ) hz.1).ne'
    have hψ_ud : UniqueDiffOn ℝ (Icc ((t - ξ) / 2) (t - ξ + r₀)) :=
      uniqueDiffOn_Icc (by linarith)
    have hc2 : ContinuousOn (fun z ↦ ‖iteratedFDerivWithin ℝ 2 ψ
        (Icc ((t - ξ) / 2) (t - ξ + r₀)) z‖) (Icc ((t - ξ) / 2) (t - ξ + r₀)) :=
      (hψ_cd.continuousOn_iteratedFDerivWithin (by simp) hψ_ud).norm
    obtain ⟨zₘ, _, hzₘ⟩ := isCompact_Icc.exists_isMaxOn
      ⟨t - ξ, ⟨by linarith, by linarith⟩⟩ hc2
    set M₂ : ℝ := ‖iteratedFDerivWithin ℝ 2 ψ (Icc ((t - ξ) / 2) (t - ξ + r₀)) zₘ‖
    have hM₂_nn : 0 ≤ M₂ := norm_nonneg _
    have hupper : Tendsto (fun δ : ℝ ↦
        (1 / s) * (t - ξ) ^ (-2 * s) * M₂ * δ ^ (2 - 2 * s)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (2 - 2 * s) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at hc
      simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul
        ((1 / s) * (t - ξ) ^ (-2 * s) * M₂)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with δ ⟨hδ_pos, hδ_lt⟩
    have hδ_half : δ < (t - ξ) / 2 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    have hsec : |(t - ξ + δ) ^ (2 * s) + (t - ξ - δ) ^ (2 * s) - 2 * (t - ξ) ^ (2 * s)| ≤
        2 * M₂ * δ ^ 2 := by
      let g : ℝ → ℝ := fun u ↦ (t - ξ + u * δ) ^ (2 * s) + (t - ξ - u * δ) ^ (2 * s) -
        2 * (t - ξ) ^ (2 * s)
      let g' : ℝ → ℝ := fun u ↦ 2 * s * δ *
        ((t - ξ + u * δ) ^ (2 * s - 1) - (t - ξ - u * δ) ^ (2 * s - 1))
      have hgd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' u) u := fun u hu ↦ by
        have hp1 : 0 < t - ξ + u * δ := by nlinarith [hu.1, hu.2]
        have hp2 : 0 < t - ξ - u * δ := by nlinarith [hu.1, hu.2]
        have h1 := (((hasDerivAt_id u).mul_const δ).const_add (t - ξ)).rpow_const
          (p := 2 * s) (Or.inl hp1.ne')
        have h2 := (((hasDerivAt_id u).mul_const δ).const_sub (t - ξ)).rpow_const
          (p := 2 * s) (Or.inl hp2.ne')
        exact ((h1.add h2).sub_const _).congr_deriv (by dsimp [g']; ring)
      have hM₂' : ∀ z ∈ Ioo ((t - ξ) / 2) (t - ξ + r₀),
          |2 * s * (2 * s - 1) * z ^ (2 * s - 2)| ≤ M₂ := fun z hz ↦ by
        have hz_pos : 0 < z := lt_trans (half_pos htξ) hz.1
        have hd1 : ∀ w ∈ Ioo ((t - ξ) / 2) (t - ξ + r₀),
            HasDerivAt ψ (2 * s * w ^ (2 * s - 1)) w := fun w hw ↦ by
          simpa [ψ] using Real.hasDerivAt_rpow_const (p := 2 * s)
            (Or.inl (lt_trans (half_pos htξ) hw.1).ne')
        have hd2 : HasDerivAt (deriv ψ) (2 * s * (2 * s - 1) * z ^ (2 * s - 2)) z := by
          have hev : deriv ψ =ᶠ[𝓝 z] fun w ↦ 2 * s * w ^ (2 * s - 1) := by
            filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
            exact (hd1 w hw).deriv
          refine HasDerivAt.congr_of_eventuallyEq ?_ hev
          exact ((Real.hasDerivAt_rpow_const (p := 2 * s - 1) (Or.inl hz_pos.ne')).const_mul
            (2 * s)).congr_deriv (by ring_nf)
        have hit2 : ‖iteratedDeriv 2 ψ z‖ = |2 * s * (2 * s - 1) * z ^ (2 * s - 2)| := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv, Real.norm_eq_abs]
        have hfw : ‖iteratedFDerivWithin ℝ 2 ψ (Icc ((t - ξ) / 2) (t - ξ + r₀)) z‖ =
            ‖iteratedDeriv 2 ψ z‖ := by
          rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          congr 1
          exact (iteratedFDerivWithin_subset Ioo_subset_Icc_self isOpen_Ioo.uniqueDiffOn hψ_ud
            (hψ_cd.of_le (by simp)) hz).symm.trans (iteratedFDerivWithin_of_isOpen 2 isOpen_Ioo hz)
        rw [← hit2, ← hfw]
        exact hzₘ (Ioo_subset_Icc_self hz)
      have hg'_bd : ∀ u ∈ Icc (0 : ℝ) 1, ‖g' u‖ ≤ 2 * M₂ * δ ^ 2 := fun u hu ↦ by
        have ha : (t - ξ) / 2 < t - ξ - u * δ := by nlinarith [hu.1, hu.2]
        have hb : t - ξ + u * δ < t - ξ + r₀ := by nlinarith [hu.1, hu.2]
        have hab : t - ξ - u * δ ≤ t - ξ + u * δ := by nlinarith [hu.1]
        have hmvt2 :=
          (convex_Icc (t - ξ - u * δ) (t - ξ + u * δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun z : ℝ ↦ 2 * s * z ^ (2 * s - 1))
          (f' := fun z : ℝ ↦ 2 * s * (2 * s - 1) * z ^ (2 * s - 2))
          (C := M₂)
          (fun z (hz : z ∈ Icc (t - ξ - u * δ) (t - ξ + u * δ)) ↦
            ((Real.hasDerivAt_rpow_const (p := 2 * s - 1)
              (Or.inl (lt_of_lt_of_le (lt_trans (half_pos htξ) ha) hz.1).ne')).const_mul
              (2 * s)).congr_deriv (by ring_nf) |>.hasDerivWithinAt)
          (fun z (hz : z ∈ Icc (t - ξ - u * δ) (t - ξ + u * δ)) ↦ by
            rw [Real.norm_eq_abs]
            exact hM₂' z ⟨lt_of_lt_of_le ha hz.1, lt_of_le_of_lt hz.2 hb⟩)
          (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
        rw [Real.norm_eq_abs, show (t - ξ + u * δ) - (t - ξ - u * δ) = 2 * u * δ by ring,
          Real.norm_of_nonneg (by nlinarith [hu.1])] at hmvt2
        dsimp only [g']
        have hstep : |2 * s * (t - ξ + u * δ) ^ (2 * s - 1) -
            2 * s * (t - ξ - u * δ) ^ (2 * s - 1)| ≤ M₂ * (2 * u * δ) := by
          simpa [mul_sub] using hmvt2
        have hfactor : |2 * s * δ * ((t - ξ + u * δ) ^ (2 * s - 1) -
            (t - ξ - u * δ) ^ (2 * s - 1))| =
            δ * |2 * s * (t - ξ + u * δ) ^ (2 * s - 1) -
              2 * s * (t - ξ - u * δ) ^ (2 * s - 1)| := by
          rw [show 2 * s * δ * ((t - ξ + u * δ) ^ (2 * s - 1) - (t - ξ - u * δ) ^ (2 * s - 1)) =
            δ * (2 * s * (t - ξ + u * δ) ^ (2 * s - 1) - 2 * s * (t - ξ - u * δ) ^ (2 * s - 1))
            by ring, abs_mul, abs_of_pos hδ_pos]
        rw [Real.norm_eq_abs]
        calc |2 * s * δ * ((t - ξ + u * δ) ^ (2 * s - 1) - (t - ξ - u * δ) ^ (2 * s - 1))|
            = δ * |2 * s * (t - ξ + u * δ) ^ (2 * s - 1) -
                2 * s * (t - ξ - u * δ) ^ (2 * s - 1)| := hfactor
          _ ≤ δ * (M₂ * (2 * u * δ)) := mul_le_mul_of_nonneg_left hstep hδ_pos.le
          _ ≤ δ * (M₂ * (2 * 1 * δ)) := by gcongr; exact hu.2
          _ = 2 * M₂ * δ ^ 2 := by ring
      have hmvt1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ (hgd u hu).hasDerivWithinAt) hg'_bd
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hg0 : g 0 = 0 := by simp [g]; ring
      have hg1 : g 1 = (t - ξ + δ) ^ (2 * s) + (t - ξ - δ) ^ (2 * s) - 2 * (t - ξ) ^ (2 * s) := by
        simp [g]
      rw [hg1, hg0, sub_zero, Real.norm_eq_abs] at hmvt1
      simpa using hmvt1
    have hmid_eq : F_left (ξ - δ) - F_right (ξ + δ) =
        (1 / (2 * s)) * (t - ξ) ^ (-2 * s) * δ ^ (-2 * s) *
          ((t - ξ + δ) ^ (2 * s) + (t - ξ - δ) ^ (2 * s) - 2 * (t - ξ) ^ (2 * s)) := by
      dsimp only [F_left, F_right]
      have h1 : ξ - (ξ - δ) = δ := by ring
      have h2 : ξ + δ - ξ = δ := by ring
      have h3 : t - (ξ - δ) = t - ξ + δ := by ring
      have h4 : t - (ξ + δ) = t - ξ - δ := by ring
      rw [h1, h2, h3, h4, Real.div_rpow (by linarith) hδ_pos.le,
        Real.div_rpow (by linarith) hδ_pos.le]
      have hinv1 : (t - ξ) ^ (-2 * s) * (t - ξ) ^ (2 * s) = 1 := by
        rw [← Real.rpow_add htξ, show -2 * s + 2 * s = 0 by ring, Real.rpow_zero]
      have hinv2 : ((δ ^ (2 * s))⁻¹) = δ ^ (-2 * s) := by
        rw [← Real.rpow_neg hδ_pos.le, neg_mul]
      rw [show (t - ξ + δ) ^ (2 * s) / δ ^ (2 * s) = (t - ξ + δ) ^ (2 * s) * δ ^ (-2 * s) by
          rw [div_eq_mul_inv, hinv2],
        show (t - ξ - δ) ^ (2 * s) / δ ^ (2 * s) = (t - ξ - δ) ^ (2 * s) * δ ^ (-2 * s) by
          rw [div_eq_mul_inv, hinv2]]
      calc (1 / (2 * s)) * ((t - ξ) ^ (-2 * s) * ((t - ξ + δ) ^ (2 * s) * δ ^ (-2 * s)) -
              δ ^ (-2 * s)) -
            -(1 / (2 * s)) * ((t - ξ) ^ (-2 * s) * ((t - ξ - δ) ^ (2 * s) * δ ^ (-2 * s)) -
              δ ^ (-2 * s))
          = (1 / (2 * s)) * δ ^ (-2 * s) * ((t - ξ) ^ (-2 * s) *
              ((t - ξ + δ) ^ (2 * s) + (t - ξ - δ) ^ (2 * s)) - 2 * 1) := by ring
        _ = (1 / (2 * s)) * (t - ξ) ^ (-2 * s) * δ ^ (-2 * s) *
              ((t - ξ + δ) ^ (2 * s) + (t - ξ - δ) ^ (2 * s) - 2 * (t - ξ) ^ (2 * s)) := by
            rw [← hinv1]; ring
    rw [hmid_eq, Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos htξ _))
        (Real.rpow_pos_of_pos hδ_pos _))]
    calc (1 / (2 * s)) * (t - ξ) ^ (-2 * s) * δ ^ (-2 * s) *
          |(t - ξ + δ) ^ (2 * s) + (t - ξ - δ) ^ (2 * s) - 2 * (t - ξ) ^ (2 * s)|
        ≤ (1 / (2 * s)) * (t - ξ) ^ (-2 * s) * δ ^ (-2 * s) * (2 * M₂ * δ ^ 2) :=
          mul_le_mul_of_nonneg_left hsec (by positivity)
      _ = (1 / s) * (t - ξ) ^ (-2 * s) * M₂ * (δ ^ (-2 * s) * δ ^ (2 : ℝ)) := by
          rw [Real.rpow_two]; ring
      _ = (1 / s) * (t - ξ) ^ (-2 * s) * M₂ * δ ^ (2 - 2 * s) := by
          rw [← Real.rpow_add hδ_pos]; congr 2; ring
  have hsum := hmid_lim.add_const (F_right 1 - F_left (-1))
  rw [zero_add] at hsum
  have hend_eq : F_right 1 - F_left (-1) =
      (1 / (2 * s)) * ((1 - ξ) ^ (-2 * s) + (1 + ξ) ^ (-2 * s) -
        (t - ξ) ^ (-2 * s) * (((t - 1) / (1 - ξ)) ^ (2 * s) + ((t + 1) / (1 + ξ)) ^ (2 * s))) := by
    dsimp only [F_right, F_left]
    rw [show t - (-1 : ℝ) = t + 1 by ring, show ξ - (-1 : ℝ) = 1 + ξ by ring]
    ring
  rw [hend_eq] at hsum
  refine hsum.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hr₀_pos) fun δ ⟨hδ_pos, hδ_lt⟩ ↦ ?_)
  have hδ_1ξ : δ < 1 - ξ := lt_of_lt_of_le hδ_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_1pξ : δ < 1 + ξ := lt_of_lt_of_le hδ_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hle_left : -1 ≤ ξ - δ := by linarith
  have hle_right : ξ + δ ≤ 1 := by linarith
  have hint_l : IntervalIntegrable
      (fun w : ℝ ↦ ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / (ξ - w) ^ (1 + 2 * s))
      volume (-1) (ξ - δ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle_left]
    refine ContinuousOn.div ?_ ?_ fun w hw ↦ (Real.rpow_pos_of_pos (by linarith [hw.2]) _).ne'
    · exact ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun w hw ↦ Or.inl (by linarith [hw.2] : 0 < t - w).ne')).sub
        continuousOn_const)
    · exact (continuousOn_const.sub continuousOn_id).rpow_const
        fun w hw ↦ Or.inl (by linarith [hw.2] : 0 < ξ - w).ne'
  have hint_r : IntervalIntegrable
      (fun w : ℝ ↦ ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / (w - ξ) ^ (1 + 2 * s))
      volume (ξ + δ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle_right]
    refine ContinuousOn.div ?_ ?_ fun w hw ↦ (Real.rpow_pos_of_pos (by linarith [hw.1]) _).ne'
    · exact ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun w hw ↦ Or.inl (by linarith [hw.2] : 0 < t - w).ne')).sub
        continuousOn_const)
    · exact (continuousOn_id.sub continuousOn_const).rpow_const
        fun w hw ↦ Or.inl (by linarith [hw.1] : 0 < w - ξ).ne'
  have hftc_l := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w hw ↦ hd_left w (by
      rw [uIcc_of_le hle_left] at hw
      exact show w < ξ by linarith [hw.2])) hint_l
  have hftc_r := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w hw ↦ hd_right w (by
      rw [uIcc_of_le hle_right] at hw
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩))
    hint_r
  rw [intervalIntegral.integral_of_le hle_left, integral_Ioc_eq_integral_Ioo] at hftc_l
  rw [intervalIntegral.integral_of_le hle_right, integral_Ioc_eq_integral_Ioo] at hftc_r
  have hdisj : Disjoint (Ioo (-1 : ℝ) (ξ - δ)) (Ioo (ξ + δ) 1) :=
    Set.disjoint_left.mpr fun w hw1 hw2 ↦ by linarith [hw1.2, hw2.1]
  have hint_on_l : IntegrableOn
      (fun w : ℝ ↦ ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / |ξ - w| ^ (1 + 2 * s))
      (Ioo (-1) (ξ - δ)) volume := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle_left] at hint_l
    exact hint_l.congr_fun (fun w hw ↦ by rw [abs_of_pos (by linarith [hw.2])]) measurableSet_Ioo
  have hint_on_r : IntegrableOn
      (fun w : ℝ ↦ ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / |ξ - w| ^ (1 + 2 * s))
      (Ioo (ξ + δ) 1) volume := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle_right] at hint_r
    exact hint_r.congr_fun (fun w hw ↦ by
      rw [abs_sub_comm, abs_of_pos (by linarith [hw.1])]) measurableSet_Ioo
  have heq_l : (∫ w in Ioo (-1 : ℝ) (ξ - δ),
      ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / |ξ - w| ^ (1 + 2 * s)) =
      F_left (ξ - δ) - F_left (-1) := by
    rw [← hftc_l]
    exact setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by
      rw [abs_of_pos (by linarith [hw.2])]
  have heq_r : (∫ w in Ioo (ξ + δ) 1,
      ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / |ξ - w| ^ (1 + 2 * s)) =
      F_right 1 - F_right (ξ + δ) := by
    rw [← hftc_r]
    exact setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by
      rw [abs_sub_comm, abs_of_pos (by linarith [hw.1])]
  dsimp only
  rw [setIntegral_union hdisj measurableSet_Ioo hint_on_l hint_on_r, heq_l, heq_r, ← hend_eq]
  ring

private lemma mobius_pointwise_kernel_id {s t x w : ℝ} (_hs₀ : 0 < s) (ht : 1 < t)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hw : w ∈ Ioo (-1 : ℝ) 1)
    (hne : w ≠ (1 - t * x) / (t - x)) :
    let P := oneDimPoissonPole s t
    let T := MeasureTheory.oneDimTorsion s
    let M : ℝ → ℝ := fun z ↦ (1 - t * z) / (t - z)
    let ξ := M x
    ((P x - P (M w)) / |x - M w| ^ (1 + 2 * s)) * |-(t ^ 2 - 1) / (t - w) ^ 2| =
      ((t ^ 2 - 1) ^ s / (t - x) ^ (1 + 2 * s)) *
        (((T ξ - T w) + T ξ * ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1)) /
          |ξ - w| ^ (1 + 2 * s)) := by
  intro P T M ξ
  have htx : 0 < t - x := by linarith [hx.2]
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  have hξ_mem : ξ ∈ Ioo (-1 : ℝ) 1 := by
    dsimp only [ξ, M]
    rw [mem_Ioo, lt_div_iff₀ htx, div_lt_iff₀ htx]
    constructor <;> nlinarith [hx.1, hx.2]
  have htξ_pos : 0 < t - ξ := by
    have htξ : t - ξ = (t ^ 2 - 1) / (t - x) := by dsimp only [ξ, M]; field_simp [htx.ne']; ring
    rw [htξ]; positivity
  have hMξ : M ξ = x := by
    have htw : t - x ≠ 0 := htx.ne'
    have hden : t - (1 - t * x) / (t - x) = (t ^ 2 - 1) / (t - x) := by field_simp [htw]; ring
    dsimp only [ξ, M]; rw [hden]; field_simp [htw, ht2.ne']; ring
  have htξ : t - ξ = (t ^ 2 - 1) / (t - x) := by dsimp only [ξ, M]; field_simp [htx.ne']; ring
  have htw : 0 < t - w := by linarith [hw.2]
  have hMw_mem : M w ∈ Ioo (-1 : ℝ) 1 := by
    dsimp only [M]
    rw [mem_Ioo, lt_div_iff₀ htw, div_lt_iff₀ htw]
    constructor <;> nlinarith [hw.1, hw.2]
  have h1Mw2 : 1 - (M w) ^ 2 = (t ^ 2 - 1) * (1 - w ^ 2) / (t - w) ^ 2 := by
    dsimp only [M]; field_simp [htw.ne']; ring
  have htMw : t - M w = (t ^ 2 - 1) / (t - w) := by
    dsimp only [M]; field_simp [htw.ne']; ring
  have hPMw : P (M w) = (t ^ 2 - 1) ^ (s - 1) * (t - w) ^ (1 - 2 * s) * T w := by
    dsimp only [P, T]
    rw [oneDimPoissonPole_def, MeasureTheory.oneDimTorsion_def, MeasureTheory.oneDimTorsion_def,
      max_eq_left (by nlinarith [hMw_mem.1, hMw_mem.2]),
      max_eq_left (by nlinarith [hw.1, hw.2]), h1Mw2, htMw,
      Real.div_rpow (mul_nonneg ht2.le (by nlinarith [hw.1, hw.2])) (sq_nonneg _),
      Real.mul_rpow ht2.le (by nlinarith [hw.1, hw.2]),
      ← Real.rpow_two (t - w), ← Real.rpow_mul htw.le, show (2 : ℝ) * s = 2 * s by ring]
    have hp_t2 : (t ^ 2 - 1) ^ s / (t ^ 2 - 1) = (t ^ 2 - 1) ^ (s - 1) := by
      simpa using (Real.rpow_sub_one ht2.ne' s).symm
    have hp_tw : (t - w) / (t - w) ^ (2 * s) = (t - w) ^ (1 - 2 * s) := by
      simpa [Real.rpow_one] using (Real.rpow_sub htw 1 (2 * s)).symm
    calc (t ^ 2 - 1) ^ s * (1 - w ^ 2) ^ s / (t - w) ^ (2 * s) / ((t ^ 2 - 1) / (t - w))
        = ((t ^ 2 - 1) ^ s / (t ^ 2 - 1)) * ((t - w) / (t - w) ^ (2 * s)) *
            (1 - w ^ 2) ^ s := by field_simp [ht2.ne', htw.ne']
      _ = (t ^ 2 - 1) ^ (s - 1) * (t - w) ^ (1 - 2 * s) * (1 - w ^ 2) ^ s := by
          rw [hp_t2, hp_tw]
  have hPx : P x = (t ^ 2 - 1) ^ (s - 1) * (t - ξ) ^ (1 - 2 * s) * T ξ := by
    rw [← hMξ]
    have h1ξ2 : 1 - (M ξ) ^ 2 = (t ^ 2 - 1) * (1 - ξ ^ 2) / (t - ξ) ^ 2 := by
      dsimp only [M]; field_simp [htξ_pos.ne']; ring
    have htMξ : t - M ξ = (t ^ 2 - 1) / (t - ξ) := by
      dsimp only [M]; field_simp [htξ_pos.ne']; ring
    dsimp only [P, T]
    rw [oneDimPoissonPole_def, MeasureTheory.oneDimTorsion_def, MeasureTheory.oneDimTorsion_def,
      hMξ, max_eq_left (by nlinarith [hx.1, hx.2]),
      max_eq_left (by nlinarith [hξ_mem.1, hξ_mem.2]),
      ← hMξ, h1ξ2, htMξ,
      Real.div_rpow (mul_nonneg ht2.le (by nlinarith [hξ_mem.1, hξ_mem.2])) (sq_nonneg _),
      Real.mul_rpow ht2.le (by nlinarith [hξ_mem.1, hξ_mem.2]),
      ← Real.rpow_two (t - ξ), ← Real.rpow_mul htξ_pos.le, show (2 : ℝ) * s = 2 * s by ring]
    have hp_t2 : (t ^ 2 - 1) ^ s / (t ^ 2 - 1) = (t ^ 2 - 1) ^ (s - 1) := by
      simpa using (Real.rpow_sub_one ht2.ne' s).symm
    have hp_tξ : (t - ξ) / (t - ξ) ^ (2 * s) = (t - ξ) ^ (1 - 2 * s) := by
      simpa [Real.rpow_one] using (Real.rpow_sub htξ_pos 1 (2 * s)).symm
    calc (t ^ 2 - 1) ^ s * (1 - ξ ^ 2) ^ s / (t - ξ) ^ (2 * s) / ((t ^ 2 - 1) / (t - ξ))
        = ((t ^ 2 - 1) ^ s / (t ^ 2 - 1)) * ((t - ξ) / (t - ξ) ^ (2 * s)) *
            (1 - ξ ^ 2) ^ s := by field_simp [ht2.ne', htξ_pos.ne']
      _ = (t ^ 2 - 1) ^ (s - 1) * (t - ξ) ^ (1 - 2 * s) * (1 - ξ ^ 2) ^ s := by
          rw [hp_t2, hp_tξ]
  have hxMw : |x - M w| = (t ^ 2 - 1) * |ξ - w| / ((t - ξ) * (t - w)) := by
    have hdiff : x - M w = (t ^ 2 - 1) * (w - ξ) / ((t - ξ) * (t - w)) := by
      rw [← hMξ]; dsimp only [M]; field_simp [htξ_pos.ne', htw.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos ht2, abs_of_pos (mul_pos htξ_pos htw), abs_sub_comm]
  have habs_jac : |-(t ^ 2 - 1) / (t - w) ^ 2| = (t ^ 2 - 1) / (t - w) ^ 2 := by
    rw [neg_div, abs_neg, abs_of_pos (div_pos ht2 (sq_pos_of_pos htw))]
  have hξw_pos : 0 < |ξ - w| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  rw [hPx, hPMw, hxMw, habs_jac,
    Real.div_rpow (mul_nonneg ht2.le hξw_pos.le) (mul_nonneg htξ_pos.le htw.le),
    Real.mul_rpow ht2.le hξw_pos.le, Real.mul_rpow htξ_pos.le htw.le]
  have htξ_pow : (t - ξ) ^ (1 + 2 * s) = (t ^ 2 - 1) ^ (1 + 2 * s) / (t - x) ^ (1 + 2 * s) := by
    rw [htξ, Real.div_rpow ht2.le htx.le]
  have htw_cancel : (t - w) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) = 1 := by
    rw [← Real.rpow_add htw]; norm_num
  have htw_quot : (t - w) ^ (1 + 2 * s) / (t - w) ^ 2 = (t - w) ^ (2 * s - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_sub htw]; congr 1; ring
  have ht2_comb : (t ^ 2 - 1) ^ (s - 1) * (t ^ 2 - 1) * (t ^ 2 - 1) ^ (1 + 2 * s) /
      (t ^ 2 - 1) ^ (1 + 2 * s) = (t ^ 2 - 1) ^ s := by
    have h1 : (t ^ 2 - 1) ^ (s - 1) * (t ^ 2 - 1) = (t ^ 2 - 1) ^ s := by
      rw [← Real.rpow_add_one ht2.ne', sub_add_cancel]
    rw [h1, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht2 _).ne']
  have hnum_alg : ((t - ξ) ^ (1 - 2 * s) * T ξ - (t - w) ^ (1 - 2 * s) * T w) *
      (t - w) ^ (2 * s - 1) =
      (T ξ - T w) + T ξ * ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) := by
    calc ((t - ξ) ^ (1 - 2 * s) * T ξ - (t - w) ^ (1 - 2 * s) * T w) * (t - w) ^ (2 * s - 1)
        = (t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) * T ξ -
            ((t - w) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1)) * T w := by ring
      _ = (t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) * T ξ - 1 * T w := by rw [htw_cancel]
      _ = (T ξ - T w) + T ξ * ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) := by ring
  calc ((t ^ 2 - 1) ^ (s - 1) * (t - ξ) ^ (1 - 2 * s) * T ξ -
          (t ^ 2 - 1) ^ (s - 1) * (t - w) ^ (1 - 2 * s) * T w) /
          ((t ^ 2 - 1) ^ (1 + 2 * s) * |ξ - w| ^ (1 + 2 * s) /
            ((t - ξ) ^ (1 + 2 * s) * (t - w) ^ (1 + 2 * s))) *
          ((t ^ 2 - 1) / (t - w) ^ 2)
      = ((t ^ 2 - 1) ^ (s - 1) * (t ^ 2 - 1) * (t - ξ) ^ (1 + 2 * s) /
          (t ^ 2 - 1) ^ (1 + 2 * s)) *
          ((((t - ξ) ^ (1 - 2 * s) * T ξ - (t - w) ^ (1 - 2 * s) * T w) *
            ((t - w) ^ (1 + 2 * s) / (t - w) ^ 2)) / |ξ - w| ^ (1 + 2 * s)) := by
          field_simp [(Real.rpow_pos_of_pos ht2 _).ne', (Real.rpow_pos_of_pos hξw_pos _).ne',
            (Real.rpow_pos_of_pos htξ_pos _).ne', (Real.rpow_pos_of_pos htw _).ne', htw.ne']
    _ = ((t ^ 2 - 1) ^ s / (t - x) ^ (1 + 2 * s)) *
          (((T ξ - T w) + T ξ * ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1)) /
            |ξ - w| ^ (1 + 2 * s)) := by
          rw [htw_quot, hnum_alg, htξ_pow]
          have hp_ne : (t - x) ^ (1 + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos htx _).ne'
          have ht2_ne : (t ^ 2 - 1) ^ (1 + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos ht2 _).ne'
          rw [show (t ^ 2 - 1) ^ (s - 1) * (t ^ 2 - 1) *
              ((t ^ 2 - 1) ^ (1 + 2 * s) / (t - x) ^ (1 + 2 * s)) / (t ^ 2 - 1) ^ (1 + 2 * s) =
              ((t ^ 2 - 1) ^ (s - 1) * (t ^ 2 - 1) * (t ^ 2 - 1) ^ (1 + 2 * s) /
                (t ^ 2 - 1) ^ (1 + 2 * s)) / (t - x) ^ (1 + 2 * s) by
              field_simp [hp_ne, ht2_ne], ht2_comb]

private lemma tendsto_mobius_sliver_zero {s t x ξ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ht : 1 < t) (hx : x ∈ Ioo (-1 : ℝ) 1) (hξ_mem : ξ ∈ Ioo (-1 : ℝ) 1)
    {N : ℝ → ℝ} (hN_cc : ContinuousOn N (Icc (-1) 1))
    {L_N : ℝ≥0}
    (hN_bound : ∀ w ∈ closedBall ξ (min (1 - ξ) (1 + ξ) / 2), |N w| ≤ (L_N : ℝ) * |ξ - w|) :
    let δ₀ : ℝ → ℝ := fun ε ↦ (t ^ 2 - 1) * ε / (t - x) ^ 2
    let δ_p : ℝ → ℝ := fun ε ↦ (t ^ 2 - 1) * ε / ((t - x) * (t - x - ε))
    let δ_m : ℝ → ℝ := fun ε ↦ (t ^ 2 - 1) * ε / ((t - x) * (t - x + ε))
    Tendsto (fun ε : ℝ ↦
      (∫ w in (Ioo (-1 : ℝ) (ξ - δ_p ε) ∪ Ioo (ξ + δ_m ε) 1), N w / |ξ - w| ^ (1 + 2 * s)) -
      (∫ w in (Ioo (-1 : ℝ) (ξ - δ₀ ε) ∪ Ioo (ξ + δ₀ ε) 1), N w / |ξ - w| ^ (1 + 2 * s)))
      (𝓝[>] 0) (𝓝 0) := by
  intro δ₀ δ_p δ_m
  have htx : 0 < t - x := by linarith [hx.2]
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  set r_ξ : ℝ := min (1 - ξ) (1 + ξ) / 2
  have hr_ξ_pos : 0 < r_ξ := half_pos (lt_min (sub_pos.mpr hξ_mem.2) (by linarith [hξ_mem.1]))
  set ε_max : ℝ := min (min ((1 - x) / 2) ((1 + x) / 2))
    (min ((t - x) / 2) (r_ξ * (t - x) * ((t - x) / 2) / (t ^ 2 - 1)))
  have hε_max_pos : 0 < ε_max := lt_min
    (lt_min (half_pos (sub_pos.mpr hx.2)) (half_pos (by linarith [hx.1])))
    (lt_min (half_pos htx) (by positivity))
  set C_sliv : ℝ := 2 * (L_N : ℝ) * ((t ^ 2 - 1) / ((t - x) ^ 2 * ((t - x) / 2))) *
    ((t ^ 2 - 1) / ((t - x) * (t - x + 1))) ^ (-2 * s)
  have hup : Tendsto (fun ε : ℝ ↦ C_sliv * ε ^ (2 - 2 * s)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (2 - 2 * s) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at hc
    simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul C_sliv
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ioo_mem_nhdsGT hε_max_pos] with ε ⟨hε_pos, hε_lt⟩
  have hε_tx2 : ε < (t - x) / 2 :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hε_1 : ε < 1 := by
    have hsub2 : ε < (1 - x) / 2 :=
      lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_left _ _))
    linarith only [hsub2, hx.1]
  have hε_rξ : ε < r_ξ * (t - x) * ((t - x) / 2) / (t ^ 2 - 1) :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
  have htx_sub : (t - x) / 2 < t - x - ε := by linarith only [hε_tx2]
  have hδp_rξ : δ_p ε < r_ξ := by
    dsimp only [δ_p]
    rw [div_lt_iff₀ (mul_pos htx (lt_trans (half_pos htx) htx_sub))]
    have h1 : ε * (t ^ 2 - 1) < r_ξ * (t - x) * ((t - x) / 2) := (lt_div_iff₀ ht2).mp hε_rξ
    have h2 : r_ξ * (t - x) * ((t - x) / 2) < r_ξ * (t - x) * (t - x - ε) :=
      mul_lt_mul_of_pos_left htx_sub (mul_pos hr_ξ_pos htx)
    linarith only [h1, h2]
  have hδm_lt_δ0 : δ_m ε < δ₀ ε := by
    dsimp only [δ_m, δ₀]
    exact div_lt_div_of_pos_left (mul_pos ht2 hε_pos) (sq_pos_of_pos htx)
      (by nlinarith only [htx, hε_pos])
  have hδ0_lt_δp : δ₀ ε < δ_p ε := by
    dsimp only [δ_p, δ₀]
    exact div_lt_div_of_pos_left (mul_pos ht2 hε_pos)
      (mul_pos htx (lt_trans (half_pos htx) htx_sub)) (by nlinarith only [htx, hε_pos])
  have hδm_pos : 0 < δ_m ε := by dsimp [δ_m]; positivity
  have h1ξ_gt : δ_p ε < 1 - ξ := lt_of_lt_of_le hδp_rξ
    ((half_le_self (le_min (sub_pos.mpr hξ_mem.2).le (by linarith only [hξ_mem.1]))).trans
      (min_le_left _ _))
  have h1pξ_gt : δ_p ε < 1 + ξ := lt_of_lt_of_le hδp_rξ
    ((half_le_self (le_min (sub_pos.mpr hξ_mem.2).le (by linarith only [hξ_mem.1]))).trans
      (min_le_right _ _))
  have hcont_N : ContinuousOn (fun w : ℝ ↦ N w / |ξ - w| ^ (1 + 2 * s))
      (Icc (-1) (ξ - δ_m ε) ∪ Icc (ξ + δ_m ε) 1) := by
    refine ContinuousOn.div (hN_cc.mono fun w hw ↦ ?_) ?_ fun w hw ↦ ?_
    · rcases hw with h | h
      · exact ⟨h.1, by linarith only [h.2, hξ_mem.2, hδm_pos]⟩
      · exact ⟨by linarith only [h.1, hξ_mem.1, hδm_pos], h.2⟩
    · exact ((continuousOn_const.sub continuousOn_id).abs).rpow_const fun w hw ↦ Or.inl (by
        simp only [Pi.sub_apply, id_eq]
        rcases hw with h | h <;> [exact abs_ne_zero.mpr (by linarith only [h.2, hδm_pos]);
          exact abs_ne_zero.mpr (by linarith only [h.1, hδm_pos])])
    · refine (Real.rpow_pos_of_pos ?_ _).ne'
      rcases hw with h | h
      · exact abs_pos.mpr (by linarith only [h.2, hδm_pos])
      · exact abs_pos.mpr (by linarith only [h.1, hδm_pos])
  have hint_sub : ∀ S : Set ℝ, S ⊆ Icc (-1) (ξ - δ_m ε) ∪ Icc (ξ + δ_m ε) 1 →
      IntegrableOn (fun w : ℝ ↦ N w / |ξ - w| ^ (1 + 2 * s)) S volume := fun S hS ↦
    (hcont_N.integrableOn_compact (isCompact_Icc.union isCompact_Icc)).mono_set hS
  have hsplit_l : (∫ w in Ioo (-1 : ℝ) (ξ - δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)) =
      (∫ w in Ioo (-1 : ℝ) (ξ - δ_p ε), N w / |ξ - w| ^ (1 + 2 * s)) +
      (∫ w in Ioo (ξ - δ_p ε) (ξ - δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_sub _ fun w hw ↦ Or.inl ⟨hw.1.le, by linarith only [hw.2, hδm_lt_δ0, hδ0_lt_δp]⟩)
        (hint_sub _ fun w hw ↦ Or.inl ⟨by linarith only [hw.1, h1pξ_gt],
          by linarith only [hw.2, hδm_lt_δ0]⟩),
      Ioc_union_Ioc_eq_Ioc (by linarith only [h1pξ_gt]) (by linarith only [hδ0_lt_δp])]
  have hsplit_r : (∫ w in Ioo (ξ + δ_m ε) 1, N w / |ξ - w| ^ (1 + 2 * s)) =
      (∫ w in Ioo (ξ + δ_m ε) (ξ + δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)) +
      (∫ w in Ioo (ξ + δ₀ ε) 1, N w / |ξ - w| ^ (1 + 2 * s)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_sub _ fun w hw ↦ Or.inr ⟨hw.1.le, by linarith only [hw.2, hδ0_lt_δp, h1ξ_gt]⟩)
        (hint_sub _ fun w hw ↦ Or.inr ⟨by linarith only [hw.1, hδm_lt_δ0], hw.2⟩),
      Ioc_union_Ioc_eq_Ioc (by linarith only [hδm_lt_δ0])
        (by linarith only [hδ0_lt_δp, h1ξ_gt])]
  have hd1 : Disjoint (Ioo (-1 : ℝ) (ξ - δ_p ε)) (Ioo (ξ + δ_m ε) 1) :=
    Set.disjoint_left.mpr fun w a b ↦ by linarith only [a.2, b.1, hδm_pos, hδm_lt_δ0, hδ0_lt_δp]
  have hd2 : Disjoint (Ioo (-1 : ℝ) (ξ - δ₀ ε)) (Ioo (ξ + δ₀ ε) 1) :=
    Set.disjoint_left.mpr fun w a b ↦ by linarith only [a.2, b.1, hδm_pos, hδm_lt_δ0]
  rw [setIntegral_union hd1 measurableSet_Ioo
        (hint_sub _ fun w hw ↦ Or.inl ⟨hw.1.le, by linarith only [hw.2, hδm_lt_δ0, hδ0_lt_δp]⟩)
        (hint_sub _ fun w hw ↦ Or.inr ⟨hw.1.le, hw.2.le⟩),
      setIntegral_union hd2 measurableSet_Ioo
        (hint_sub _ fun w hw ↦ Or.inl ⟨hw.1.le, by linarith only [hw.2, hδm_lt_δ0]⟩)
        (hint_sub _ fun w hw ↦ Or.inr ⟨by linarith only [hw.1, hδm_lt_δ0], hw.2.le⟩),
      hsplit_l, hsplit_r]
  have hdiff_eq :
      ((∫ w in Ioo (-1 : ℝ) (ξ - δ_p ε), N w / |ξ - w| ^ (1 + 2 * s)) +
        ((∫ w in Ioo (ξ + δ_m ε) (ξ + δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)) +
          (∫ w in Ioo (ξ + δ₀ ε) 1, N w / |ξ - w| ^ (1 + 2 * s)))) -
      (((∫ w in Ioo (-1 : ℝ) (ξ - δ_p ε), N w / |ξ - w| ^ (1 + 2 * s)) +
          (∫ w in Ioo (ξ - δ_p ε) (ξ - δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s))) +
        (∫ w in Ioo (ξ + δ₀ ε) 1, N w / |ξ - w| ^ (1 + 2 * s))) =
      (∫ w in Ioo (ξ + δ_m ε) (ξ + δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)) -
        (∫ w in Ioo (ξ - δ_p ε) (ξ - δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)) := by ring
  rw [hdiff_eq]
  have hpt_bd : ∀ w : ℝ, δ_m ε ≤ |ξ - w| → |ξ - w| ≤ δ_p ε →
      ‖N w / |ξ - w| ^ (1 + 2 * s)‖ ≤ (L_N : ℝ) * (δ_m ε) ^ (-2 * s) := fun w hlo hhi ↦ by
    have hw_cb : w ∈ closedBall ξ r_ξ := by
      rw [mem_closedBall, Real.dist_eq, abs_sub_comm]
      exact hhi.trans hδp_rξ.le
    have hpos : 0 < |ξ - w| := lt_of_lt_of_le hδm_pos hlo
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    calc |N w| / |ξ - w| ^ (1 + 2 * s)
        ≤ ((L_N : ℝ) * |ξ - w|) / |ξ - w| ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right (hN_bound w hw_cb) (Real.rpow_nonneg hpos.le _)
      _ = (L_N : ℝ) * |ξ - w| ^ (-2 * s) := by
          rw [mul_div_assoc, ← Real.rpow_one_sub' hpos.le (by linarith only [hs₀]),
            show 1 - (1 + 2 * s) = -2 * s by ring]
      _ ≤ (L_N : ℝ) * (δ_m ε) ^ (-2 * s) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hδm_pos hlo (by linarith only [hs₀])) L_N.coe_nonneg
  have hb_r : ‖∫ w in Ioo (ξ + δ_m ε) (ξ + δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)‖ ≤
      (L_N : ℝ) * (δ_m ε) ^ (-2 * s) * (δ₀ ε - δ_m ε) := by
    refine (norm_setIntegral_le_of_norm_le_const
      (C := (L_N : ℝ) * (δ_m ε) ^ (-2 * s)) measure_Ioo_lt_top fun w hw ↦ ?_).trans_eq ?_
    · have habs_w : |ξ - w| = w - ξ := by
        rw [abs_sub_comm, abs_of_pos (by linarith only [hw.1, hδm_pos])]
      exact hpt_bd w (by rw [habs_w]; linarith only [hw.1])
        (by rw [habs_w]; linarith only [hw.2, hδ0_lt_δp])
    · rw [Measure.real, Real.volume_Ioo, show (ξ + δ₀ ε) - (ξ + δ_m ε) = δ₀ ε - δ_m ε by ring,
        ENNReal.toReal_ofReal (by linarith only [hδm_lt_δ0])]
  have hb_l : ‖∫ w in Ioo (ξ - δ_p ε) (ξ - δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)‖ ≤
      (L_N : ℝ) * (δ_m ε) ^ (-2 * s) * (δ_p ε - δ₀ ε) := by
    refine (norm_setIntegral_le_of_norm_le_const
      (C := (L_N : ℝ) * (δ_m ε) ^ (-2 * s)) measure_Ioo_lt_top fun w hw ↦ ?_).trans_eq ?_
    · have habs_w : |ξ - w| = ξ - w :=
        abs_of_pos (by linarith only [hw.2, hδm_pos, hδm_lt_δ0])
      exact hpt_bd w (by rw [habs_w]; linarith only [hw.2, hδm_lt_δ0])
        (by rw [habs_w]; linarith only [hw.1])
    · rw [Measure.real, Real.volume_Ioo, show (ξ - δ₀ ε) - (ξ - δ_p ε) = δ_p ε - δ₀ ε by ring,
        ENNReal.toReal_ofReal (by linarith only [hδ0_lt_δp])]
  have hlen_r : δ₀ ε - δ_m ε ≤ ((t ^ 2 - 1) / ((t - x) ^ 2 * ((t - x) / 2))) * ε ^ 2 := by
    have heq : δ₀ ε - δ_m ε = ((t ^ 2 - 1) / ((t - x) ^ 2 * (t - x + ε))) * ε ^ 2 := by
      dsimp only [δ₀, δ_m]
      field_simp [htx.ne', (by linarith only [htx, hε_pos] : t - x + ε ≠ 0)]
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ht2.le
      (mul_pos (sq_pos_of_pos htx) (half_pos htx))
      (mul_le_mul_of_nonneg_left (by linarith only [htx, hε_pos]) (sq_nonneg _))) (sq_nonneg ε)
  have hlen_l : δ_p ε - δ₀ ε ≤ ((t ^ 2 - 1) / ((t - x) ^ 2 * ((t - x) / 2))) * ε ^ 2 := by
    have heq : δ_p ε - δ₀ ε = ((t ^ 2 - 1) / ((t - x) ^ 2 * (t - x - ε))) * ε ^ 2 := by
      dsimp only [δ_p, δ₀]
      field_simp [htx.ne', (lt_trans (half_pos htx) htx_sub).ne']
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ht2.le
      (mul_pos (sq_pos_of_pos htx) (half_pos htx))
      (mul_le_mul_of_nonneg_left htx_sub.le (sq_nonneg _))) (sq_nonneg ε)
  have hδm_rpow : (δ_m ε) ^ (-2 * s) ≤
      ((t ^ 2 - 1) / ((t - x) * (t - x + 1))) ^ (-2 * s) * ε ^ (-2 * s) := by
    have htx1_pos : 0 < t - x + 1 := by linarith only [htx]
    have hcoef_pos : 0 < (t ^ 2 - 1) / ((t - x) * (t - x + 1)) :=
      div_pos ht2 (mul_pos htx htx1_pos)
    have hlo_m : ((t ^ 2 - 1) / ((t - x) * (t - x + 1))) * ε ≤ δ_m ε := by
      dsimp only [δ_m]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_pos ht2 hε_pos).le
        (mul_pos htx (by linarith only [htx, hε_pos]))
        (mul_le_mul_of_nonneg_left (by linarith only [hε_1]) htx.le)
    calc (δ_m ε) ^ (-2 * s)
        ≤ (((t ^ 2 - 1) / ((t - x) * (t - x + 1))) * ε) ^ (-2 * s) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hcoef_pos hε_pos) hlo_m (by linarith only [hs₀])
      _ = ((t ^ 2 - 1) / ((t - x) * (t - x + 1))) ^ (-2 * s) * ε ^ (-2 * s) :=
          Real.mul_rpow hcoef_pos.le hε_pos.le
  calc ‖(∫ w in Ioo (ξ + δ_m ε) (ξ + δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)) -
          (∫ w in Ioo (ξ - δ_p ε) (ξ - δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s))‖
      ≤ ‖∫ w in Ioo (ξ + δ_m ε) (ξ + δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)‖ +
          ‖∫ w in Ioo (ξ - δ_p ε) (ξ - δ₀ ε), N w / |ξ - w| ^ (1 + 2 * s)‖ := norm_sub_le _ _
    _ ≤ (L_N : ℝ) * (δ_m ε) ^ (-2 * s) * ((δ₀ ε - δ_m ε) + (δ_p ε - δ₀ ε)) := by
        linarith only [hb_r, hb_l]
    _ ≤ (L_N : ℝ) * (((t ^ 2 - 1) / ((t - x) * (t - x + 1))) ^ (-2 * s) * ε ^ (-2 * s)) *
          (2 * (((t ^ 2 - 1) / ((t - x) ^ 2 * ((t - x) / 2))) * ε ^ 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hδm_rpow L_N.coe_nonneg)
          (by linarith only [hlen_r, hlen_l]) (by linarith only [hδm_lt_δ0, hδ0_lt_δp])
          (mul_nonneg L_N.coe_nonneg (mul_nonneg
            (Real.rpow_nonneg (div_nonneg ht2.le
              (mul_nonneg htx.le (by linarith only [htx]))) _)
            (Real.rpow_nonneg hε_pos.le _)))
    _ = C_sliv * (ε ^ (2 : ℝ) * ε ^ (-2 * s)) := by rw [Real.rpow_two]; dsimp [C_sliv]; ring
    _ = C_sliv * ε ^ (2 - 2 * s) := by rw [← Real.rpow_add hε_pos]; congr 2; ring

private lemma cauchyPV_mobius_pointwise_eq {s t x ε : ℝ} (hs₀ : 0 < s) (ht : 1 < t)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hε_pos : 0 < ε) (hε_1x : ε < 1 - x) (hε_1px : ε < 1 + x)
    (hε_tx2 : ε < (t - x) / 2)
    (hε_rξ : ε < (min (1 - (1 - t * x) / (t - x)) (1 + (1 - t * x) / (t - x)) / 2) *
      (t - x) * ((t - x) / 2) / (t ^ 2 - 1)) :
    let P := oneDimPoissonPole s t
    let T := MeasureTheory.oneDimTorsion s
    let ξ := (1 - t * x) / (t - x)
    let pref := (t ^ 2 - 1) ^ s / (t - x) ^ (1 + 2 * s)
    let N : ℝ → ℝ := fun w ↦
      (T ξ - T w) + T ξ * ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1)
    let δ₀ := (t ^ 2 - 1) * ε / (t - x) ^ 2
    let δ_p := (t ^ 2 - 1) * ε / ((t - x) * (t - x - ε))
    let δ_m := (t ^ 2 - 1) * ε / ((t - x) * (t - x + ε))
    (∫ y in (closedBall x ε)ᶜ, (P x - P y) / |x - y| ^ (1 + 2 * s)) =
      pref * ((∫ w in (closedBall ξ δ₀)ᶜ, (T ξ - T w) / |ξ - w| ^ (1 + 2 * s)) +
        ((∫ w in (Ioo (-1 : ℝ) (ξ - δ_p) ∪ Ioo (ξ + δ_m) 1), N w / |ξ - w| ^ (1 + 2 * s)) -
          (∫ w in (Ioo (-1 : ℝ) (ξ - δ₀) ∪ Ioo (ξ + δ₀) 1), N w / |ξ - w| ^ (1 + 2 * s))) +
        ((∫ w in (Ioo (-1 : ℝ) (ξ - δ₀) ∪ Ioo (ξ + δ₀) 1),
            T ξ * (((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / |ξ - w| ^ (1 + 2 * s))) -
          T ξ * ((1 / (2 * s)) * ((1 - ξ) ^ (-2 * s) + (1 + ξ) ^ (-2 * s))))) +
        P x * ((1 / (2 * s)) * ((1 - x) ^ (-2 * s) + (1 + x) ^ (-2 * s))) := by
  intro P T ξ pref N δ₀ δ_p δ_m
  let M : ℝ → ℝ := fun w ↦ (1 - t * w) / (t - w)
  have htx : 0 < t - x := by linarith only [hx.2, ht]
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith only [ht]
  have hξ_mem : ξ ∈ Ioo (-1 : ℝ) 1 := by
    dsimp only [ξ]
    rw [mem_Ioo, lt_div_iff₀ htx, div_lt_iff₀ htx]
    constructor <;> nlinarith only [hx.1, hx.2, ht]
  have hM_inv : ∀ w : ℝ, w ≠ t → M (M w) = w := fun w hw ↦ by
    have htw : t - w ≠ 0 := sub_ne_zero.mpr hw.symm
    have hden : t - (1 - t * w) / (t - w) = (t ^ 2 - 1) / (t - w) := by field_simp [htw]; ring
    dsimp only [M]; rw [hden]; field_simp [htw, ht2.ne']; ring
  have hM_inj : ∀ {w₁ w₂ : ℝ}, w₁ ≠ t → w₂ ≠ t → M w₁ = M w₂ → w₁ = w₂ :=
    fun hw1 hw2 heq ↦ by rw [← hM_inv _ hw1, heq, hM_inv _ hw2]
  have hM_deriv : ∀ w : ℝ, w ≠ t → HasDerivAt M (-(t ^ 2 - 1) / (t - w) ^ 2) w := fun w hw ↦ by
    have htw : t - w ≠ 0 := sub_ne_zero.mpr hw.symm
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 - t * z) (-t) w := by
      simpa using ((hasDerivAt_id w).const_mul t).const_sub 1
    have h2 : HasDerivAt (fun z : ℝ ↦ t - z) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub t
    exact (h1.div h2 htw).congr_deriv (by ring)
  have hM_anti : StrictAntiOn M (Iic 1) := fun w₁ hw₁ w₂ hw₂ hlt ↦ by
    dsimp only [M]
    have h1 : 0 < t - w₁ := by linarith [mem_Iic.mp hw₁]
    have h2 : 0 < t - w₂ := by linarith [mem_Iic.mp hw₂]
    rw [div_lt_div_iff₀ h2 h1]; nlinarith
  set r_ξ : ℝ := min (1 - ξ) (1 + ξ) / 2
  have hr_ξ_pos : 0 < r_ξ := half_pos (lt_min (sub_pos.mpr hξ_mem.2) (by linarith only [hξ_mem.1]))
  have htx_sub : (t - x) / 2 < t - x - ε := by linarith only [hε_tx2]
  have hδp_rξ : δ_p < r_ξ := by
    dsimp only [δ_p]
    rw [div_lt_iff₀ (mul_pos htx (lt_trans (half_pos htx) htx_sub))]
    have h1 : ε * (t ^ 2 - 1) < r_ξ * (t - x) * ((t - x) / 2) := (lt_div_iff₀ ht2).mp hε_rξ
    have h2 : r_ξ * (t - x) * ((t - x) / 2) < r_ξ * (t - x) * (t - x - ε) :=
      mul_lt_mul_of_pos_left htx_sub (mul_pos hr_ξ_pos htx)
    linarith only [h1, h2]
  have hδ0_lt_δp : δ₀ < δ_p := by
    dsimp only [δ_p, δ₀]
    exact div_lt_div_of_pos_left (mul_pos ht2 hε_pos)
      (mul_pos htx (lt_trans (half_pos htx) htx_sub)) (by nlinarith only [htx, hε_pos])
  have hδm_lt_δ0 : δ_m < δ₀ := by
    dsimp only [δ_m, δ₀]
    exact div_lt_div_of_pos_left (mul_pos ht2 hε_pos) (sq_pos_of_pos htx)
      (by nlinarith only [htx, hε_pos])
  have hδ0_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδm_pos : 0 < δ_m := by dsimp [δ_m]; positivity
  have h1ξ_gt : δ_p < 1 - ξ := lt_of_lt_of_le hδp_rξ
    ((half_le_self (le_min (sub_pos.mpr hξ_mem.2).le (by linarith only [hξ_mem.1]))).trans
      (min_le_left _ _))
  have h1pξ_gt : δ_p < 1 + ξ := lt_of_lt_of_le hδp_rξ
    ((half_le_self (le_min (sub_pos.mpr hξ_mem.2).le (by linarith only [hξ_mem.1]))).trans
      (min_le_right _ _))
  have hP_int := MeasureTheory.integrableOn_diff_compl_closedBall hs₀
    (memWeightedLs_oneDimPoissonPole hs₀ ht) x hε_pos
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] at hP_int
  have hset_x : (closedBall x ε)ᶜ =
      (Iic (-1 : ℝ) ∪ Ici (1 : ℝ)) ∪ (Ioo (-1 : ℝ) (x - ε) ∪ Ioo (x + ε) 1) := by
    ext y
    rw [Real.closedBall_eq_Icc, mem_compl_iff, mem_Icc, not_and_or, not_le, not_le]
    simp only [mem_union, mem_Iic, mem_Ici, mem_Ioo]
    constructor
    · rintro (h | h)
      · rcases le_or_gt y (-1) with hy | hy
        · exact Or.inl (Or.inl hy)
        · exact Or.inr (Or.inl ⟨hy, h⟩)
      · rcases lt_or_ge y 1 with hy | hy
        · exact Or.inr (Or.inr ⟨h, hy⟩)
        · exact Or.inl (Or.inr hy)
    · rintro ((h | h) | (h | h))
      · exact Or.inl (by linarith only [h, hε_1px])
      · exact Or.inr (by linarith only [h, hε_1x])
      · exact Or.inl h.2
      · exact Or.inr h.1
  have hdisj_x : Disjoint (Iic (-1 : ℝ) ∪ Ici (1 : ℝ))
      (Ioo (-1 : ℝ) (x - ε) ∪ Ioo (x + ε) 1) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
      simp only [mem_union, mem_Iic, mem_Ici, mem_Ioo] at hy1 hy2
      rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> linarith
  have hint_P_split : ∫ y in (closedBall x ε)ᶜ, (P x - P y) / |x - y| ^ (1 + 2 * s) =
      P x * ((1 / (2 * s)) * ((1 - x) ^ (-2 * s) + (1 + x) ^ (-2 * s))) +
      ∫ y in (Ioo (-1 : ℝ) (x - ε) ∪ Ioo (x + ε) 1), (P x - P y) / |x - y| ^ (1 + 2 * s) := by
    have h1 := hP_int.mono_set (fun _ hy ↦ hset_x.symm ▸ Or.inl hy)
    have h2 := hP_int.mono_set (fun _ hy ↦ hset_x.symm ▸ Or.inr hy)
    rw [hset_x, setIntegral_union hdisj_x (measurableSet_Ioo.union measurableSet_Ioo) h1 h2]
    congr 1
    have hext_eq : ∫ y in (Iic (-1 : ℝ) ∪ Ici (1 : ℝ)), (P x - P y) / |x - y| ^ (1 + 2 * s) =
        ∫ y in (Iic (-1 : ℝ) ∪ Ici (1 : ℝ)), P x * (|x - y| ^ (1 + 2 * s))⁻¹ :=
      setIntegral_congr_fun (measurableSet_Iic.union measurableSet_Ici) fun y hy ↦ by
        have hy_abs : 1 ≤ |y| := by
          rcases hy with h | h <;> [exact (le_neg_of_le_neg h).trans (neg_le_abs y);
            exact h.trans (le_abs_self y)]
        dsimp only [P]
        rw [oneDimPoissonPole_eq_zero_of_one_le_abs hs₀ hy_abs, sub_zero, div_eq_mul_inv]
    rw [hext_eq, integral_const_mul, (integral_exterior_inv_rpow hs₀ hx).2]
  have hT_int := MeasureTheory.integrableOn_diff_compl_closedBall hs₀
    (MeasureTheory.memWeightedLs_oneDimTorsion hs₀) ξ hδ0_pos
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] at hT_int
  have hset_ξ : (closedBall ξ δ₀)ᶜ =
      (Iic (-1 : ℝ) ∪ Ici (1 : ℝ)) ∪ (Ioo (-1 : ℝ) (ξ - δ₀) ∪ Ioo (ξ + δ₀) 1) := by
    ext w
    rw [Real.closedBall_eq_Icc, mem_compl_iff, mem_Icc, not_and_or, not_le, not_le]
    simp only [mem_union, mem_Iic, mem_Ici, mem_Ioo]
    constructor
    · rintro (h | h)
      · rcases le_or_gt w (-1) with hw | hw
        · exact Or.inl (Or.inl hw)
        · exact Or.inr (Or.inl ⟨hw, h⟩)
      · rcases lt_or_ge w 1 with hw | hw
        · exact Or.inr (Or.inr ⟨h, hw⟩)
        · exact Or.inl (Or.inr hw)
    · rintro ((h | h) | (h | h))
      · exact Or.inl (by linarith only [h, hδ0_lt_δp, h1pξ_gt])
      · exact Or.inr (by linarith only [h, hδ0_lt_δp, h1ξ_gt])
      · exact Or.inl h.2
      · exact Or.inr h.1
  have hdisj_ξ : Disjoint (Iic (-1 : ℝ) ∪ Ici (1 : ℝ))
      (Ioo (-1 : ℝ) (ξ - δ₀) ∪ Ioo (ξ + δ₀) 1) :=
    Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
      simp only [mem_union, mem_Iic, mem_Ici, mem_Ioo] at hw1 hw2
      rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2 <;> linarith
  have hint_T_split : ∫ w in (closedBall ξ δ₀)ᶜ, (T ξ - T w) / |ξ - w| ^ (1 + 2 * s) =
      T ξ * ((1 / (2 * s)) * ((1 - ξ) ^ (-2 * s) + (1 + ξ) ^ (-2 * s))) +
      ∫ w in (Ioo (-1 : ℝ) (ξ - δ₀) ∪ Ioo (ξ + δ₀) 1),
        (T ξ - T w) / |ξ - w| ^ (1 + 2 * s) := by
    have h1 := hT_int.mono_set (fun _ hw ↦ hset_ξ.symm ▸ Or.inl hw)
    have h2 := hT_int.mono_set (fun _ hw ↦ hset_ξ.symm ▸ Or.inr hw)
    rw [hset_ξ, setIntegral_union hdisj_ξ (measurableSet_Ioo.union measurableSet_Ioo) h1 h2]
    congr 1
    have hext_eq : ∫ w in (Iic (-1 : ℝ) ∪ Ici (1 : ℝ)), (T ξ - T w) / |ξ - w| ^ (1 + 2 * s) =
        ∫ w in (Iic (-1 : ℝ) ∪ Ici (1 : ℝ)), T ξ * (|ξ - w| ^ (1 + 2 * s))⁻¹ :=
      setIntegral_congr_fun (measurableSet_Iic.union measurableSet_Ici) fun w hw ↦ by
        have hw_abs : 1 ≤ |w| := by
          rcases hw with h | h <;> [exact (le_neg_of_le_neg h).trans (neg_le_abs w);
            exact h.trans (le_abs_self w)]
        dsimp only [T]
        rw [MeasureTheory.oneDimTorsion_eq_zero_of_one_le_abs hs₀ hw_abs, sub_zero,
          div_eq_mul_inv]
    rw [hext_eq, integral_const_mul, (integral_exterior_inv_rpow hs₀ hξ_mem).2]
  have hM_xm : M (x - ε) = ξ + δ_m := by
    dsimp only [ξ, δ_m, M]
    field_simp [htx.ne', (by linarith only [htx, hε_pos] : t - (x - ε) ≠ 0),
      (by linarith only [htx, hε_pos] : t - x + ε ≠ 0)]
    ring
  have hM_xp : M (x + ε) = ξ - δ_p := by
    dsimp only [ξ, δ_p, M]
    field_simp [htx.ne', (lt_trans (half_pos htx) htx_sub).ne',
      (by linarith only [htx, htx_sub] : t - (x + ε) ≠ 0)]
    ring
  have himg_l : M '' Ioo (ξ + δ_m) 1 = Ioo (-1 : ℝ) (x - ε) := by
    have hm1 : M 1 = -1 := by dsimp [M]; field_simp [(by linarith only [ht] : t - 1 ≠ 0)]; ring
    have hm_neg1 : M (-1) = 1 := by
      dsimp [M]; rw [sub_neg_eq_add]; field_simp [(by linarith only [ht] : t + 1 ≠ 0)]; ring
    have hm2 : M (ξ + δ_m) = x - ε := by
      rw [← hM_xm]; exact hM_inv (x - ε) (by linarith only [htx, hε_pos])
    ext y; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hm1]; exact hM_anti (mem_Iic.mpr hw2.le) (mem_Iic.mpr le_rfl) hw2
      · rw [← hm2]
        exact hM_anti (mem_Iic.mpr (by linarith only [hw1, hw2])) (mem_Iic.mpr hw2.le) hw1
    · rintro ⟨hy1, hy2⟩
      refine ⟨M y, ⟨?_, ?_⟩, hM_inv y (by linarith only [hy2, hε_pos, htx])⟩
      · rw [← hM_xm]
        exact hM_anti (mem_Iic.mpr (by linarith only [hy2, hx.2, hε_pos]))
          (mem_Iic.mpr (by linarith only [hx.2, hε_pos])) hy2
      · rw [← hm_neg1]
        exact hM_anti (mem_Iic.mpr (by norm_num))
          (mem_Iic.mpr (by linarith only [hy2, hx.2, hε_pos])) hy1
  have himg_r : M '' Ioo (-1 : ℝ) (ξ - δ_p) = Ioo (x + ε) 1 := by
    have hm1 : M 1 = -1 := by dsimp [M]; field_simp [(by linarith only [ht] : t - 1 ≠ 0)]; ring
    have hm_neg1 : M (-1) = 1 := by
      dsimp [M]; rw [sub_neg_eq_add]; field_simp [(by linarith only [ht] : t + 1 ≠ 0)]; ring
    have hm2 : M (ξ - δ_p) = x + ε := by
      rw [← hM_xp]; exact hM_inv (x + ε) (by linarith only [htx, htx_sub])
    ext y; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hm2]
        exact hM_anti (mem_Iic.mpr (by linarith only [hw2, hδm_pos, hδm_lt_δ0, hδ0_lt_δp,
          hξ_mem.2])) (mem_Iic.mpr (by linarith only [hδm_pos, hδm_lt_δ0, hδ0_lt_δp, hξ_mem.2]))
          hw2
      · rw [← hm_neg1]
        exact hM_anti (mem_Iic.mpr (by norm_num))
          (mem_Iic.mpr (by linarith only [hw2, hδm_pos, hδm_lt_δ0, hδ0_lt_δp, hξ_mem.2])) hw1
    · rintro ⟨hy1, hy2⟩
      refine ⟨M y, ⟨?_, ?_⟩, hM_inv y (by linarith only [hy2, ht])⟩
      · rw [← hm1]; exact hM_anti (mem_Iic.mpr hy2.le) (mem_Iic.mpr le_rfl) hy2
      · rw [← hM_xp]
        exact hM_anti (mem_Iic.mpr (by linarith only [hε_1x])) (mem_Iic.mpr hy2.le) hy1
  have hcov_l : ∫ y in Ioo (-1 : ℝ) (x - ε), (P x - P y) / |x - y| ^ (1 + 2 * s) =
      pref * ∫ w in Ioo (ξ + δ_m) 1, N w / |ξ - w| ^ (1 + 2 * s) := by
    rw [← himg_l, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun w hw ↦ (hM_deriv w (by linarith only [hw.2, ht])).hasDerivWithinAt)
      (fun w₁ hw₁ w₂ hw₂ heq ↦
        hM_inj (by linarith only [hw₁.2, ht]) (by linarith only [hw₂.2, ht]) heq),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    rw [smul_eq_mul, mul_comm]
    exact mobius_pointwise_kernel_id hs₀ ht hx ⟨by linarith only [hξ_mem.1, hw.1, hδm_pos], hw.2⟩
      (by linarith only [hw.1, hδm_pos])
  have hcov_r : ∫ y in Ioo (x + ε) 1, (P x - P y) / |x - y| ^ (1 + 2 * s) =
      pref * ∫ w in Ioo (-1 : ℝ) (ξ - δ_p), N w / |ξ - w| ^ (1 + 2 * s) := by
    rw [← himg_r, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun w hw ↦ (hM_deriv w
        (by linarith only [hw.2, hξ_mem.2, ht, hδm_pos, hδm_lt_δ0, hδ0_lt_δp])).hasDerivWithinAt)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ hM_inj
        (by linarith only [hw₁.2, hξ_mem.2, ht, hδm_pos, hδm_lt_δ0, hδ0_lt_δp])
        (by linarith only [hw₂.2, hξ_mem.2, ht, hδm_pos, hδm_lt_δ0, hδ0_lt_δp]) heq),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    rw [smul_eq_mul, mul_comm]
    exact mobius_pointwise_kernel_id hs₀ ht hx
      ⟨hw.1, by linarith only [hw.2, hξ_mem.2, hδm_pos, hδm_lt_δ0, hδ0_lt_δp]⟩
      (by linarith only [hw.2, hδm_pos, hδm_lt_δ0, hδ0_lt_δp])
  have hd_x_oo : Disjoint (Ioo (-1 : ℝ) (x - ε)) (Ioo (x + ε) 1) :=
    Set.disjoint_left.mpr fun y a b ↦ by linarith only [a.2, b.1, hε_pos]
  have hd_ξ_p : Disjoint (Ioo (-1 : ℝ) (ξ - δ_p)) (Ioo (ξ + δ_m) 1) :=
    Set.disjoint_left.mpr fun w a b ↦ by linarith only [a.2, b.1, hδm_pos, hδm_lt_δ0, hδ0_lt_δp]
  have hN_int_on : ∀ S : Set ℝ, S ⊆ Icc (-1) (ξ - δ_m) ∪ Icc (ξ + δ_m) 1 →
      IntegrableOn (fun w : ℝ ↦ N w / |ξ - w| ^ (1 + 2 * s)) S volume := by
    have hN_cc : ContinuousOn (fun w : ℝ ↦ N w / |ξ - w| ^ (1 + 2 * s))
        (Icc (-1) (ξ - δ_m) ∪ Icc (ξ + δ_m) 1) := by
      have hcN : ContinuousOn N (Icc (-1) 1) :=
        ContinuousOn.add (continuousOn_const.sub
          (MeasureTheory.continuous_oneDimTorsion hs₀.le).continuousOn)
          (continuousOn_const.mul ((continuousOn_const.mul
            ((continuousOn_const.sub continuousOn_id).rpow_const
              fun w hw ↦ Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith only [hw.2, ht]))).sub
            continuousOn_const))
      refine ContinuousOn.div (hcN.mono fun w hw ↦ ?_) ?_ fun w hw ↦ ?_
      · rcases hw with h | h <;> [exact ⟨h.1, by linarith only [h.2, hξ_mem.2, hδm_pos]⟩;
          exact ⟨by linarith only [h.1, hξ_mem.1, hδm_pos], h.2⟩]
      · exact ((continuousOn_const.sub continuousOn_id).abs).rpow_const fun w hw ↦ Or.inl (by
          simp only [Pi.sub_apply, id_eq]
          rcases hw with h | h <;> [exact abs_ne_zero.mpr (by linarith only [h.2, hδm_pos]);
            exact abs_ne_zero.mpr (by linarith only [h.1, hδm_pos])])
      · refine (Real.rpow_pos_of_pos ?_ _).ne'
        rcases hw with h | h <;> [exact abs_pos.mpr (by linarith only [h.2, hδm_pos]);
          exact abs_pos.mpr (by linarith only [h.1, hδm_pos])]
    exact fun S hS ↦ (hN_cc.integrableOn_compact (isCompact_Icc.union isCompact_Icc)).mono_set hS
  have hN_split_symm : (∫ w in (Ioo (-1 : ℝ) (ξ - δ₀) ∪ Ioo (ξ + δ₀) 1),
      N w / |ξ - w| ^ (1 + 2 * s)) =
      (∫ w in (Ioo (-1 : ℝ) (ξ - δ₀) ∪ Ioo (ξ + δ₀) 1),
        (T ξ - T w) / |ξ - w| ^ (1 + 2 * s)) +
      (∫ w in (Ioo (-1 : ℝ) (ξ - δ₀) ∪ Ioo (ξ + δ₀) 1),
        T ξ * (((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) /
          |ξ - w| ^ (1 + 2 * s))) := by
    have hiT := hT_int.mono_set (fun _ hw ↦ hset_ξ.symm ▸ Or.inr hw)
    have hiN := hN_int_on (Ioo (-1 : ℝ) (ξ - δ₀) ∪ Ioo (ξ + δ₀) 1) fun w hw ↦ by
      rcases hw with h | h <;> [exact Or.inl ⟨h.1.le, by linarith only [h.2, hδm_lt_δ0]⟩;
        exact Or.inr ⟨by linarith only [h.1, hδm_lt_δ0], h.2.le⟩]
    have hiAux : IntegrableOn
        (fun w : ℝ ↦ T ξ * (((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) /
          |ξ - w| ^ (1 + 2 * s)))
        (Ioo (-1 : ℝ) (ξ - δ₀) ∪ Ioo (ξ + δ₀) 1) volume := by
      refine (hiN.sub hiT).congr_fun (fun w _ ↦ ?_) (measurableSet_Ioo.union measurableSet_Ioo)
      dsimp only [Pi.sub_apply, N, T]; ring
    rw [← integral_add hiT hiAux]
    refine setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioo) fun w _ ↦ ?_
    dsimp only [N]; ring
  have hint_P_oo : ∫ y in (Ioo (-1 : ℝ) (x - ε) ∪ Ioo (x + ε) 1),
      (P x - P y) / |x - y| ^ (1 + 2 * s) =
      pref * ∫ w in (Ioo (-1 : ℝ) (ξ - δ_p) ∪ Ioo (ξ + δ_m) 1),
        N w / |ξ - w| ^ (1 + 2 * s) := by
    rw [setIntegral_union hd_x_oo measurableSet_Ioo
          (hP_int.mono_set (fun _ hy ↦ hset_x.symm ▸ Or.inr (Or.inl hy)))
          (hP_int.mono_set (fun _ hy ↦ hset_x.symm ▸ Or.inr (Or.inr hy))),
        hcov_l, hcov_r,
        setIntegral_union hd_ξ_p measurableSet_Ioo
          (hN_int_on _ fun w hw ↦ Or.inl ⟨hw.1.le, by linarith only [hw.2, hδm_lt_δ0, hδ0_lt_δp]⟩)
          (hN_int_on _ fun w hw ↦ Or.inr ⟨hw.1.le, hw.2.le⟩)]
    ring
  rw [hint_T_split, hN_split_symm, hint_P_split, hint_P_oo]
  ring

/-- **Exact 1D fractional Laplacian of the boundary pole `(1 - y^2)_+^s / (t - y)`** (`t > 1`):
for `0 < s < 1`, `1 < t`, and `x ∈ (-1, 1)`,
`fracLaplacianPointwise s (oneDimPoissonPole s t) x` equals
`fractionalKernelConst 1 (2 * s) * (oneDimPoissonConst s)⁻¹ * (t ^ 2 - 1) ^ s /`
`(t - x) ^ (1 + 2 * s)`. -/
theorem fracLaplacianPointwise_oneDimPoissonPole {s t x : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ht : 1 < t) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    fracLaplacianPointwise s (oneDimPoissonPole s t) x =
      MeasureTheory.fractionalKernelConst 1 (2 * s) * (oneDimPoissonConst s)⁻¹ *
        (t ^ 2 - 1) ^ s / (t - x) ^ (1 + 2 * s) := by
  set P := oneDimPoissonPole s t
  set T := MeasureTheory.oneDimTorsion s
  let M : ℝ → ℝ := fun w ↦ (1 - t * w) / (t - w)
  have htx : 0 < t - x := by linarith [hx.2]
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  set ξ : ℝ := M x
  have hξ_mem : ξ ∈ Ioo (-1 : ℝ) 1 := by
    dsimp only [ξ, M]
    rw [mem_Ioo, lt_div_iff₀ htx, div_lt_iff₀ htx]
    constructor <;> nlinarith [hx.1, hx.2]
  have htξ : t - ξ = (t ^ 2 - 1) / (t - x) := by
    dsimp only [ξ, M]; field_simp [htx.ne']; ring
  have htξ_pos : 0 < t - ξ := by rw [htξ]; positivity
  set pref : ℝ := (t ^ 2 - 1) ^ s / (t - x) ^ (1 + 2 * s)
  let N : ℝ → ℝ := fun w ↦
    (T ξ - T w) + T ξ * ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1)
  set r_ξ : ℝ := min (1 - ξ) (1 + ξ) / 2
  have hr_ξ_pos : 0 < r_ξ := half_pos (lt_min (sub_pos.mpr hξ_mem.2) (by linarith [hξ_mem.1]))
  have hcb_sub : closedBall ξ r_ξ ⊆ Ioo (-1 : ℝ) 1 := fun w hw ↦ by
    rw [Real.closedBall_eq_Icc] at hw
    have h1 : r_ξ ≤ (1 - ξ) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h2 : r_ξ ≤ (1 + ξ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hN_cd : ContDiffOn ℝ 1 N (closedBall ξ r_ξ) := by
    have hN_eq : EqOn N (fun w ↦
        (T ξ - (1 - w ^ 2) ^ s) + T ξ * ((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1))
        (closedBall ξ r_ξ) := fun w hw ↦ by
      obtain ⟨hw1, hw2⟩ := hcb_sub hw
      have hTw : T w = (1 - w ^ 2) ^ s := by
        dsimp only [T]
        rw [MeasureTheory.oneDimTorsion_def, max_eq_left (by nlinarith only [hw1, hw2])]
      dsimp only [N]; rw [hTw]
    refine (ContDiffOn.add (contDiffOn_const.sub ?_)
      (contDiffOn_const.mul ((contDiffOn_const.mul ?_).sub contDiffOn_const))).congr hN_eq
    · exact (contDiffOn_const.sub (contDiffOn_id.pow 2)).rpow_const_of_ne fun w hw ↦ by
        obtain ⟨hw1, hw2⟩ := hcb_sub hw
        exact (by nlinarith only [hw1, hw2] : 0 < 1 - w ^ 2).ne'
    · exact (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun w hw ↦ by
        obtain ⟨_, hw2⟩ := hcb_sub hw
        exact (by linarith only [ht, hw2] : 0 < t - w).ne'
  obtain ⟨L_N, hN_lip⟩ : ∃ L_N : ℝ≥0, LipschitzOnWith L_N N (closedBall ξ r_ξ) := by
    have hcb_ud_ξ : UniqueDiffOn ℝ (closedBall ξ r_ξ) :=
      uniqueDiffOn_convex (convex_closedBall ξ r_ξ)
        ⟨ξ, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hr_ξ_pos)⟩
    obtain ⟨w_max, _, hw_max⟩ := (isCompact_closedBall ξ r_ξ).exists_isMaxOn
      ⟨ξ, mem_closedBall_self hr_ξ_pos.le⟩
      (hN_cd.continuousOn_fderivWithin hcb_ud_ξ le_rfl).nnNorm
    exact ⟨‖fderivWithin ℝ N (closedBall ξ r_ξ) w_max‖₊,
      (convex_closedBall ξ r_ξ).lipschitzOnWith_of_nnNorm_fderivWithin_le
        (fun w hw ↦ (hN_cd w hw).differentiableWithinAt one_ne_zero)
        (fun w hw ↦ hw_max hw)⟩
  have hN_ξ : N ξ = 0 := by
    dsimp only [N]
    rw [sub_self, zero_add, ← Real.rpow_add htξ_pos, show 1 - 2 * s + (2 * s - 1) = 0 by ring,
      Real.rpow_zero, sub_self, mul_zero]
  have hN_bound : ∀ w ∈ closedBall ξ r_ξ, |N w| ≤ (L_N : ℝ) * |ξ - w| := fun w hw ↦ by
    have hd := hN_lip.dist_le_mul w hw ξ (mem_closedBall_self hr_ξ_pos.le)
    rwa [hN_ξ, Real.dist_eq, sub_zero, Real.dist_eq, abs_sub_comm] at hd
  let δ₀ : ℝ → ℝ := fun ε ↦ (t ^ 2 - 1) * ε / (t - x) ^ 2
  let δ_p : ℝ → ℝ := fun ε ↦ (t ^ 2 - 1) * ε / ((t - x) * (t - x - ε))
  let δ_m : ℝ → ℝ := fun ε ↦ (t ^ 2 - 1) * ε / ((t - x) * (t - x + ε))
  have hδ₀_lim : Tendsto δ₀ (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ by
      dsimp [δ₀]; exact div_pos (mul_pos ht2 hε) (sq_pos_of_pos htx)⟩
    have hc : Continuous δ₀ := by dsimp [δ₀]; fun_prop
    simpa [δ₀] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  set ε_max : ℝ := min (min ((1 - x) / 2) ((1 + x) / 2))
    (min ((t - x) / 2) (r_ξ * (t - x) * ((t - x) / 2) / (t ^ 2 - 1)))
  have hε_max_pos : 0 < ε_max := lt_min
    (lt_min (half_pos (sub_pos.mpr hx.2)) (half_pos (by linarith [hx.1])))
    (lt_min (half_pos htx) (by positivity))
  have hN_cc : ContinuousOn N (Icc (-1) 1) :=
    ContinuousOn.add (continuousOn_const.sub
      (MeasureTheory.continuous_oneDimTorsion hs₀.le).continuousOn)
      (continuousOn_const.mul ((continuousOn_const.mul
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun w hw ↦ Or.inl (by linarith only [ht, hw.2] : 0 < t - w).ne')).sub
        continuousOn_const))
  have hsliver_lim := tendsto_mobius_sliver_zero hs₀ hs₁ ht hx hξ_mem hN_cc hN_bound
  have hpv_P := MeasureTheory.tendsto_cauchyPV_fracLaplacianPointwise hs₀ hs₁
    (isLocC11On_oneDimPoissonPole ht) (memWeightedLs_oneDimPoissonPole hs₀ ht) hx
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] at hpv_P
  have hT_c11 : MeasureTheory.IsLocC11On T (Ioo (-1 : ℝ) 1) := by
    refine MeasureTheory.IsLocC11On.of_contDiffOn_two isOpen_Ioo ?_
    exact ((contDiffOn_const.sub (contDiffOn_id.pow 2)).rpow_const_of_ne (p := s) fun w hw ↦
      (by nlinarith [(mem_Ioo.mp hw).1, (mem_Ioo.mp hw).2] : 0 < 1 - w ^ 2).ne').congr
      fun w hw ↦ by
      dsimp only [T]
      have hw' : 0 ≤ 1 - w ^ 2 := by nlinarith [(mem_Ioo.mp hw).1, (mem_Ioo.mp hw).2]
      simp only [id_eq, MeasureTheory.oneDimTorsion_def, max_eq_left hw']
  have hpv_T := MeasureTheory.tendsto_cauchyPV_fracLaplacianPointwise hs₀ hs₁
    hT_c11 (MeasureTheory.memWeightedLs_oneDimTorsion hs₀) hξ_mem
  dsimp only [T] at hpv_T
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs,
    MeasureTheory.fracLaplacianPointwise_oneDimTorsion hs₀ hs₁ hξ_mem] at hpv_T
  set c₁ : ℝ := MeasureTheory.fractionalKernelConst 1 (2 * s)
  have hc₁_pos : 0 < c₁ := MeasureTheory.fractionalKernelConst_pos 1 (α := 2 * s)
    (by linarith) (by linarith)
  have hT_pv : Tendsto (fun ε : ℝ ↦
      ∫ w in (closedBall ξ (δ₀ ε))ᶜ, (T ξ - T w) / |ξ - w| ^ (1 + 2 * s))
      (𝓝[>] 0) (𝓝 (Real.pi / Real.sin (Real.pi * s))) := by
    have h1 := (hpv_T.comp hδ₀_lim).const_mul c₁⁻¹
    rw [inv_mul_cancel_left₀ hc₁_pos.ne'] at h1
    exact h1.congr fun ε ↦ by
      dsimp only [Function.comp_apply, T, c₁]
      exact inv_mul_cancel_left₀ hc₁_pos.ne' _
  have haux_pv := (tendsto_mobius_aux_symm hs₀ hs₁ ht hξ_mem).comp hδ₀_lim
  have hext_cancel :
      P x * ((1 / (2 * s)) * ((1 - x) ^ (-2 * s) + (1 + x) ^ (-2 * s))) -
      pref * (T ξ * ((1 / (2 * s)) * ((t - ξ) ^ (-2 * s) *
        (((t - 1) / (1 - ξ)) ^ (2 * s) + ((t + 1) / (1 + ξ)) ^ (2 * s))))) = 0 := by
    have h1ξ_eq : 1 - ξ = (t - 1) * (1 + x) / (t - x) := by
      dsimp only [ξ, M]; field_simp [htx.ne']; ring
    have h1pξ_eq : 1 + ξ = (t + 1) * (1 - x) / (t - x) := by
      dsimp only [ξ, M]; field_simp [htx.ne']; ring
    have hq1 : (t - 1) / ((t - ξ) * (1 - ξ)) = (t - x) ^ 2 / ((t ^ 2 - 1) * (1 + x)) := by
      rw [htξ, h1ξ_eq]
      field_simp [htx.ne', (by linarith : t - 1 ≠ 0), ht2.ne', (by linarith [hx.1] : 1 + x ≠ 0)]
    have hq2 : (t + 1) / ((t - ξ) * (1 + ξ)) = (t - x) ^ 2 / ((t ^ 2 - 1) * (1 - x)) := by
      rw [htξ, h1pξ_eq]
      field_simp [htx.ne', (by linarith : t + 1 ≠ 0), ht2.ne', (by linarith [hx.2] : 1 - x ≠ 0)]
    have hTξ_eq : T ξ = (t ^ 2 - 1) ^ s * (1 - x ^ 2) ^ s / (t - x) ^ (2 * s) := by
      dsimp only [T]
      have h1ξ2 : 1 - ξ ^ 2 = (t ^ 2 - 1) * (1 - x ^ 2) / (t - x) ^ 2 := by
        dsimp only [ξ, M]; field_simp [htx.ne']; ring
      rw [MeasureTheory.oneDimTorsion_def, max_eq_left (by nlinarith [hξ_mem.1, hξ_mem.2]),
        h1ξ2, Real.div_rpow (mul_nonneg ht2.le (by nlinarith [hx.1, hx.2])) (sq_nonneg _),
        Real.mul_rpow ht2.le (by nlinarith [hx.1, hx.2]),
        ← Real.rpow_two (t - x), ← Real.rpow_mul htx.le, show (2 : ℝ) * s = 2 * s by ring]
    have hPx_eq : P x = (1 - x ^ 2) ^ s / (t - x) := by
      dsimp only [P]
      rw [oneDimPoissonPole_def, MeasureTheory.oneDimTorsion_def,
        max_eq_left (by nlinarith [hx.1, hx.2])]
    have hneg2 : -(2 * s) = -2 * s := by ring
    have hr1 : (t - ξ) ^ (-2 * s) * ((t - 1) / (1 - ξ)) ^ (2 * s) =
        (t - x) ^ (4 * s) * (t ^ 2 - 1) ^ (-2 * s) * (1 + x) ^ (-2 * s) := by
      have hp : (t - ξ) ^ (-2 * s) = ((t - ξ)⁻¹) ^ (2 * s) := by
        rw [Real.inv_rpow htξ_pos.le, ← Real.rpow_neg htξ_pos.le, hneg2]
      rw [hp, ← Real.mul_rpow (inv_nonneg.mpr htξ_pos.le)
        (div_nonneg (by linarith) (sub_pos.mpr hξ_mem.2).le),
        show (t - ξ)⁻¹ * ((t - 1) / (1 - ξ)) = (t - 1) / ((t - ξ) * (1 - ξ)) by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring, hq1,
        Real.div_rpow (sq_nonneg _) (mul_nonneg ht2.le (by linarith [hx.1])),
        Real.mul_rpow ht2.le (by linarith [hx.1]), ← Real.rpow_two (t - x),
        ← Real.rpow_mul htx.le, show (2 : ℝ) * (2 * s) = 4 * s by ring, div_eq_mul_inv,
        mul_inv, ← Real.rpow_neg ht2.le, ← Real.rpow_neg (by linarith [hx.1]), hneg2, ← mul_assoc]
    have hr2 : (t - ξ) ^ (-2 * s) * ((t + 1) / (1 + ξ)) ^ (2 * s) =
        (t - x) ^ (4 * s) * (t ^ 2 - 1) ^ (-2 * s) * (1 - x) ^ (-2 * s) := by
      have hp : (t - ξ) ^ (-2 * s) = ((t - ξ)⁻¹) ^ (2 * s) := by
        rw [Real.inv_rpow htξ_pos.le, ← Real.rpow_neg htξ_pos.le, hneg2]
      rw [hp, ← Real.mul_rpow (inv_nonneg.mpr htξ_pos.le)
        (div_nonneg (by linarith) (by linarith [hξ_mem.1])),
        show (t - ξ)⁻¹ * ((t + 1) / (1 + ξ)) = (t + 1) / ((t - ξ) * (1 + ξ)) by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring, hq2,
        Real.div_rpow (sq_nonneg _) (mul_nonneg ht2.le (sub_pos.mpr hx.2).le),
        Real.mul_rpow ht2.le (sub_pos.mpr hx.2).le, ← Real.rpow_two (t - x),
        ← Real.rpow_mul htx.le, show (2 : ℝ) * (2 * s) = 4 * s by ring, div_eq_mul_inv,
        mul_inv, ← Real.rpow_neg ht2.le, ← Real.rpow_neg (sub_pos.mpr hx.2).le, hneg2, ← mul_assoc]
    dsimp only [pref]
    rw [hPx_eq, hTξ_eq, mul_add ((t - ξ) ^ (-2 * s)), hr1, hr2]
    have ht2_prod : (t ^ 2 - 1) ^ s * (t ^ 2 - 1) ^ s * (t ^ 2 - 1) ^ (-2 * s) = 1 := by
      rw [← Real.rpow_add ht2, ← Real.rpow_add ht2, show s + s + -2 * s = 0 by ring, Real.rpow_zero]
    have htx_prod : (t - x) ^ (4 * s) / ((t - x) ^ (1 + 2 * s) * (t - x) ^ (2 * s)) =
        (t - x)⁻¹ := by
      rw [← Real.rpow_add htx, ← Real.rpow_sub htx,
        show 4 * s - (1 + 2 * s + 2 * s) = -1 by ring, Real.rpow_neg_one]
    calc (1 - x ^ 2) ^ s / (t - x) * (1 / (2 * s) * ((1 - x) ^ (-2 * s) + (1 + x) ^ (-2 * s))) -
          (t ^ 2 - 1) ^ s / (t - x) ^ (1 + 2 * s) *
            ((t ^ 2 - 1) ^ s * (1 - x ^ 2) ^ s / (t - x) ^ (2 * s) *
              (1 / (2 * s) *
                ((t - x) ^ (4 * s) * (t ^ 2 - 1) ^ (-2 * s) * (1 + x) ^ (-2 * s) +
                  (t - x) ^ (4 * s) * (t ^ 2 - 1) ^ (-2 * s) * (1 - x) ^ (-2 * s))))
        = (1 - x ^ 2) ^ s * (1 / (2 * s)) * ((1 - x) ^ (-2 * s) + (1 + x) ^ (-2 * s)) *
            ((t - x)⁻¹ - ((t ^ 2 - 1) ^ s * (t ^ 2 - 1) ^ s * (t ^ 2 - 1) ^ (-2 * s)) *
              ((t - x) ^ (4 * s) / ((t - x) ^ (1 + 2 * s) * (t - x) ^ (2 * s)))) := by
            rw [div_eq_mul_inv ((1 - x ^ 2) ^ s) (t - x)]
            field_simp [(Real.rpow_pos_of_pos htx _).ne']
            ring
      _ = 0 := by rw [ht2_prod, one_mul, htx_prod, sub_self, mul_zero]
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      c₁ * (pref * ((∫ w in (closedBall ξ (δ₀ ε))ᶜ, (T ξ - T w) / |ξ - w| ^ (1 + 2 * s)) +
        ((∫ w in (Ioo (-1 : ℝ) (ξ - δ_p ε) ∪ Ioo (ξ + δ_m ε) 1), N w / |ξ - w| ^ (1 + 2 * s)) -
          (∫ w in (Ioo (-1 : ℝ) (ξ - δ₀ ε) ∪ Ioo (ξ + δ₀ ε) 1), N w / |ξ - w| ^ (1 + 2 * s))) +
        ((∫ w in (Ioo (-1 : ℝ) (ξ - δ₀ ε) ∪ Ioo (ξ + δ₀ ε) 1),
            T ξ * (((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / |ξ - w| ^ (1 + 2 * s))) -
          T ξ * ((1 / (2 * s)) * ((1 - ξ) ^ (-2 * s) + (1 + ξ) ^ (-2 * s))))) +
        P x * ((1 / (2 * s)) * ((1 - x) ^ (-2 * s) + (1 + x) ^ (-2 * s)))))
      (𝓝[>] 0)
      (𝓝 (c₁ * (oneDimPoissonConst s)⁻¹ * (t ^ 2 - 1) ^ s / (t - x) ^ (1 + 2 * s))) := by
    have haux_mul : Tendsto (fun ε : ℝ ↦
        (∫ w in (Ioo (-1 : ℝ) (ξ - δ₀ ε) ∪ Ioo (ξ + δ₀ ε) 1),
            T ξ * (((t - ξ) ^ (1 - 2 * s) * (t - w) ^ (2 * s - 1) - 1) / |ξ - w| ^ (1 + 2 * s))) -
          T ξ * ((1 / (2 * s)) * ((1 - ξ) ^ (-2 * s) + (1 + ξ) ^ (-2 * s))))
        (𝓝[>] 0)
        (𝓝 (-(T ξ * ((1 / (2 * s)) * ((t - ξ) ^ (-2 * s) *
          (((t - 1) / (1 - ξ)) ^ (2 * s) + ((t + 1) / (1 + ξ)) ^ (2 * s))))))) := by
      have hm := (haux_pv.const_mul (T ξ)).sub_const
        (T ξ * ((1 / (2 * s)) * ((1 - ξ) ^ (-2 * s) + (1 + ξ) ^ (-2 * s))))
      have h_alg : T ξ * ((1 / (2 * s)) * ((1 - ξ) ^ (-2 * s) + (1 + ξ) ^ (-2 * s) -
          (t - ξ) ^ (-2 * s) * (((t - 1) / (1 - ξ)) ^ (2 * s) + ((t + 1) / (1 + ξ)) ^ (2 * s)))) -
          T ξ * ((1 / (2 * s)) * ((1 - ξ) ^ (-2 * s) + (1 + ξ) ^ (-2 * s))) =
          -(T ξ * ((1 / (2 * s)) * ((t - ξ) ^ (-2 * s) *
            (((t - 1) / (1 - ξ)) ^ (2 * s) + ((t + 1) / (1 + ξ)) ^ (2 * s))))) := by ring
      rw [h_alg] at hm
      exact hm.congr fun ε ↦ by dsimp only [Function.comp_apply]; rw [integral_const_mul]
    have hcomb := (((hT_pv.add hsliver_lim).add haux_mul).const_mul pref).add_const
      (P x * ((1 / (2 * s)) * ((1 - x) ^ (-2 * s) + (1 + x) ^ (-2 * s)))) |>.const_mul c₁
    have htarget_eq :
        c₁ * (pref * (Real.pi / Real.sin (Real.pi * s) + 0 +
          -(T ξ * ((1 / (2 * s)) * ((t - ξ) ^ (-2 * s) *
            (((t - 1) / (1 - ξ)) ^ (2 * s) + ((t + 1) / (1 + ξ)) ^ (2 * s)))))) +
          P x * ((1 / (2 * s)) * ((1 - x) ^ (-2 * s) + (1 + x) ^ (-2 * s)))) =
        c₁ * (oneDimPoissonConst s)⁻¹ * (t ^ 2 - 1) ^ s / (t - x) ^ (1 + 2 * s) := by
      have hpi_sin : Real.pi / Real.sin (Real.pi * s) = (oneDimPoissonConst s)⁻¹ := by
        rw [oneDimPoissonConst_def, inv_div]
      rw [hpi_sin]
      have hsub : P x * ((1 / (2 * s)) * ((1 - x) ^ (-2 * s) + (1 + x) ^ (-2 * s))) =
          pref * (T ξ * ((1 / (2 * s)) * ((t - ξ) ^ (-2 * s) *
            (((t - 1) / (1 - ξ)) ^ (2 * s) + ((t + 1) / (1 + ξ)) ^ (2 * s))))) :=
        sub_eq_zero.mp hext_cancel
      rw [hsub]; dsimp only [pref]; ring
    rwa [htarget_eq] at hcomb
  have hpv_P2 : Tendsto (fun ε : ℝ ↦
      c₁ * ∫ y in (closedBall x ε)ᶜ, (P x - P y) / |x - y| ^ (1 + 2 * s))
      (𝓝[>] 0)
      (𝓝 (c₁ * (oneDimPoissonConst s)⁻¹ * (t ^ 2 - 1) ^ s / (t - x) ^ (1 + 2 * s))) := by
    refine hlim_rhs.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hε_max_pos)
      fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_)
    have hε_1x : ε < 1 - x := lt_of_lt_of_le hε_lt
      (((min_le_left _ _).trans (min_le_left _ _)).trans (half_le_self (sub_pos.mpr hx.2).le))
    have hε_1px : ε < 1 + x := lt_of_lt_of_le hε_lt
      (((min_le_left _ _).trans (min_le_right _ _)).trans (half_le_self (by linarith [hx.1])))
    have hε_tx2 : ε < (t - x) / 2 :=
      lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hε_rξ : ε < r_ξ * (t - x) * ((t - x) / 2) / (t ^ 2 - 1) :=
      lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
    dsimp only
    rw [cauchyPV_mobius_pointwise_eq hs₀ ht hx hε_pos hε_1x hε_1px hε_tx2 hε_rξ]
  exact tendsto_nhds_unique hpv_P hpv_P2

/-- Reflection corollary: fractional Laplacian of `y ↦ oneDimPoissonPole s t (-y)` on `(-1, 1)`. -/
theorem fracLaplacianPointwise_oneDimPoissonPole_neg {s t x : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ht : 1 < t) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    fracLaplacianPointwise s (fun y : ℝ ↦ oneDimPoissonPole s t (-y)) x =
      MeasureTheory.fractionalKernelConst 1 (2 * s) * (oneDimPoissonConst s)⁻¹ *
        (t ^ 2 - 1) ^ s / (t + x) ^ (1 + 2 * s) := by
  let Q : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  have hcomp : (fun y : ℝ ↦ oneDimPoissonPole s t (-y)) = oneDimPoissonPole s t ∘ Q := rfl
  rw [hcomp, MeasureTheory.fracLaplacianPointwise_comp_linearIsometryEquiv Q s
    (oneDimPoissonPole s t) x]
  have hQx : Q x = -x := rfl
  rw [hQx, fracLaplacianPointwise_oneDimPoissonPole hs₀ hs₁ ht
    ⟨by linarith [hx.2], by linarith [hx.1]⟩, sub_neg_eq_add]

/-- Non-constancy sharpness witness: unlike `oneDimTorsion s`, `fracLaplacianPointwise s
(oneDimPoissonPole s t)` is strictly non-constant on `(-1, 1)` for every `t > 1`. -/
theorem not_fracLaplacianPointwise_oneDimPoissonPole_const {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ht : 1 < t) :
    ¬ ∃ C : ℝ, ∀ x ∈ Ioo (-1 : ℝ) 1, fracLaplacianPointwise s (oneDimPoissonPole s t) x = C := by
  rintro ⟨C, hC⟩
  have h0 := hC 0 ⟨by norm_num, by norm_num⟩
  have hhalf := hC (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [fracLaplacianPointwise_oneDimPoissonPole hs₀ hs₁ ht ⟨by norm_num, by norm_num⟩, sub_zero]
    at h0
  rw [fracLaplacianPointwise_oneDimPoissonPole hs₀ hs₁ ht ⟨by norm_num, by norm_num⟩] at hhalf
  have hc_pos : 0 < MeasureTheory.fractionalKernelConst 1 (2 * s) * (oneDimPoissonConst s)⁻¹ *
      (t ^ 2 - 1) ^ s :=
    mul_pos (mul_pos (MeasureTheory.fractionalKernelConst_pos 1 (α := 2 * s)
      (by linarith) (by linarith)) (inv_pos.mpr (oneDimPoissonConst_pos hs₀ hs₁)))
      (Real.rpow_pos_of_pos (by nlinarith) _)
  have hlt_pow : (t - 1 / 2) ^ (1 + 2 * s) < t ^ (1 + 2 * s) :=
    Real.rpow_lt_rpow (by linarith) (by linarith) (by linarith)
  have hlt_val : MeasureTheory.fractionalKernelConst 1 (2 * s) * (oneDimPoissonConst s)⁻¹ *
      (t ^ 2 - 1) ^ s / t ^ (1 + 2 * s) <
      MeasureTheory.fractionalKernelConst 1 (2 * s) * (oneDimPoissonConst s)⁻¹ *
        (t ^ 2 - 1) ^ s / (t - 1 / 2) ^ (1 + 2 * s) :=
    div_lt_div_of_pos_left hc_pos (Real.rpow_pos_of_pos (by linarith) _) hlt_pow
  linarith

end OneDimPoissonAndStepHarmonic

end TauCeti.RealFracSobolev
