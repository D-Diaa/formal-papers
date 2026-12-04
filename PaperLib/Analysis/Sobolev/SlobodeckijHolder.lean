/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# One-Dimensional Fractional Sobolev--Morrey--Slobodeckij Hölder Embedding

For a real Banach space `E` and exponent `s > 1 / 2`, functions in the fractional Sobolev space
`W^{s, 2}([a, b]; E)` on a bounded closed interval `[a, b]` (`a < b`) admit a continuous
representative that is `(s - 1 / 2)`-Hölder continuous on `[a, b]`, with an explicit constant
`MeasureTheory.slobodeckijHolderConst s` independent of `f`, `a`, `b`, and `E`.

The embedding is proved directly by dyadic interval averaging on
`J(x, r) = [a, b] ∩ [x - r, x + r]` (`0 < r`), Cauchy--Schwarz oscillation control over nested
subintervals using the Gagliardo--Slobodeckij energy `MeasureTheory.slobodeckijEnergyOn`, geometric
convergence in `E` to define the canonical continuous representative, bridging across `[a, b]` via
`J(x, 2 |x - y|)`, and Lebesgue differentiation (`IsUnifLocDoublingMeasure.ae_tendsto_average`)
for almost-everywhere identification.

## Main declarations

* `MeasureTheory.slobodeckijEnergyOn`, `MeasureTheory.slobodeckijNormSqOn`,
  `MeasureTheory.slobodeckijNorm`, `MeasureTheory.MemSlobodeckijOn`,
  `MeasureTheory.slobodeckijSubmodule`: fractional Gagliardo--Slobodeckij energy, Hilbert norm,
  membership predicate, and submodule structure for `W^{s, 2}([a, b]; E)`.
* `MeasureTheory.norm_sq_l2_le_slobodeckijNorm_sq`,
  `MeasureTheory.setIntegral_norm_sq_le_slobodeckijNorm_sq`,
  `MeasureTheory.slobodeckijEnergyOn_toReal_le_slobodeckijNorm_sq`: component bounds against
  `slobodeckijNorm`.
* `MeasureTheory.slobodeckijHolderConst`: explicit embedding constant depending only on `s > 1 / 2`.
* `MeasureTheory.exists_continuousOn_ae_eq_and_holder_of_memSlobodeckijOn`,
  `MeasureTheory.exists_continuousOn_ae_eq_and_holder_norm_of_memSlobodeckijOn`,
  `MeasureTheory.exists_continuousOn_ae_eq_and_holderOnWith_of_memSlobodeckijOn`: Morrey--
  Slobodeckij Hölder embedding `W^{s, 2}([a, b]; E) ↪ C^{0, s - 1/2}([a, b]; E)`.
* `MeasureTheory.norm_sub_le_slobodeckijHolderConst_of_continuousOn`,
  `MeasureTheory.norm_sub_le_slobodeckijNorm_of_continuousOn`: pointwise Hölder bounds for
  functions already known to be continuous on `[a, b]`, together with `[0, 1]` specializations.
* `MeasureTheory.memSlobodeckijOn_linear_unit`, `MeasureTheory.memSlobodeckijOn_step_unit`,
  `MeasureTheory.not_exists_continuousOn_ae_eq_step_unit`,
  `MeasureTheory.exists_memSlobodeckijOn_and_not_exists_continuousOn_ae_eq_of_lt_half`:
  positive non-vacuity witness for `s ∈ (1 / 2, 1)` and sharpness counterexample for
  `0 < s < 1 / 2`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Private Helpers -/

section Helpers

private lemma isFiniteMeasure_Icc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private lemma exists_sm_ae_eq_Icc {E : Type*} [TopologicalSpace E] [Zero E] {a b : ℝ}
    {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Icc a b))) :
    ∃ f₀ : ℝ → E, StronglyMeasurable f₀ ∧ f =ᵐ[volume.restrict (Icc a b)] f₀ := by
  refine ⟨(Icc a b).indicator (hf.mk f), hf.stronglyMeasurable_mk.indicator measurableSet_Icc, ?_⟩
  filter_upwards [hf.ae_eq_mk, ae_restrict_mem measurableSet_Icc] with t ht hm
  simp [ht, hm]

private lemma enorm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  refine (pow_le_pow_left' (eNorm_add_le x y) 2).trans ?_
  rcases eq_or_ne ‖x‖ₑ ⊤ with hx | hx; · simp [hx]
  rcases eq_or_ne ‖y‖ₑ ⊤ with hy | hy; · simp [hy]
  lift ‖x‖ₑ to ℝ≥0 using hx with px
  lift ‖y‖ₑ to ℝ≥0 using hy with py
  norm_cast
  exact_mod_cast (by push_cast; nlinarith [sq_nonneg ((px : ℝ) - py)] :
    ((px + py : ℝ≥0) : ℝ) ^ 2 ≤ 2 * (px : ℝ) ^ 2 + 2 * (py : ℝ) ^ 2)

private lemma measurable_slobodeckijKernel {E : Type*} [SeminormedAddCommGroup E] (s : ℝ)
    {f : ℝ → E} (hf : StronglyMeasurable f) :
    Measurable fun p : ℝ × ℝ ↦ ‖f p.1 - f p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ (1 + 2 * s) :=
  (((hf.comp_measurable measurable_fst).sub (hf.comp_measurable measurable_snd)).eNorm.pow_const
    2).div (((measurable_fst.sub measurable_snd).eNorm).pow_const (1 + 2 * s))

private lemma measurable_slobodeckijHalfKernel {E : Type*} [SeminormedAddCommGroup E] (s : ℝ)
    {f : ℝ → E} (hf : StronglyMeasurable f) :
    Measurable fun p : ℝ × ℝ ↦ ‖f p.1 - f p.2‖ₑ / ‖p.1 - p.2‖ₑ ^ ((1 + 2 * s) / 2) :=
  ((hf.comp_measurable measurable_fst).sub (hf.comp_measurable measurable_snd)).eNorm.div
    (((measurable_fst.sub measurable_snd).eNorm).pow_const ((1 + 2 * s) / 2))

private lemma halfKernel_sq_eq {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) (f : ℝ → E)
    (m m' : ℝ) :
    (‖f m - f m'‖ₑ / ‖m - m'‖ₑ ^ ((1 + 2 * s) / 2)) ^ (2 : ℝ) =
      ‖f m - f m'‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s) := by
  by_cases hne : ‖f m - f m'‖ₑ = 0
  · simp [hne]
  rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two, ← ENNReal.rpow_mul,
    div_mul_cancel₀ _ (by norm_num)]

end Helpers

/-! ### Slobodeckij Energy, Hilbert Norm, and Membership Space -/

section Basic

variable {E : Type*} [NormedAddCommGroup E]

/-- The squared `W^{s, 2}([a, b]; E)` Gagliardo--Slobodeckij energy of `f : ℝ → E` on `[a, b]`:
`∫⁻ m in Icc a b, ∫⁻ m' in Icc a b, ‖f m - f m'‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s)`. -/
def slobodeckijEnergyOn (s a b : ℝ) (f : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ m in Icc a b, ∫⁻ m' in Icc a b, ‖f m - f m'‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s)

/-- Unfolding identity for `MeasureTheory.slobodeckijEnergyOn`. -/
theorem slobodeckijEnergyOn_def (s a b : ℝ) (f : ℝ → E) :
    slobodeckijEnergyOn s a b f =
      ∫⁻ m in Icc a b, ∫⁻ m' in Icc a b, ‖f m - f m'‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s) :=
  rfl

/-- Almost-everywhere congruence on `[a, b]` for `MeasureTheory.slobodeckijEnergyOn`. -/
theorem slobodeckijEnergyOn_congr_ae {s a b : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Icc a b)] g) :
    slobodeckijEnergyOn s a b f = slobodeckijEnergyOn s a b g := by
  simp only [slobodeckijEnergyOn_def]
  exact lintegral_congr_ae (h.mono fun _ hm ↦
    lintegral_congr_ae (h.mono fun _ hm' ↦ by dsimp only; rw [hm, hm']))

/-- The Slobodeckij energy of any constant function vanishes. -/
@[simp]
theorem slobodeckijEnergyOn_const (s a b : ℝ) (c : E) :
    slobodeckijEnergyOn s a b (fun _ ↦ c) = 0 := by
  simp [slobodeckijEnergyOn_def]

/-- The Slobodeckij energy of the zero function vanishes. -/
@[simp]
theorem slobodeckijEnergyOn_zero (s a b : ℝ) :
    slobodeckijEnergyOn s a b (0 : ℝ → E) = 0 := by
  simp [slobodeckijEnergyOn_def]

/-- Negation invariance of `MeasureTheory.slobodeckijEnergyOn`. -/
@[simp]
theorem slobodeckijEnergyOn_neg (s a b : ℝ) (f : ℝ → E) :
    slobodeckijEnergyOn s a b (-f) = slobodeckijEnergyOn s a b f := by
  simp only [slobodeckijEnergyOn_def, Pi.neg_apply]
  congr 1; ext m; congr 1; ext m'
  rw [show -f m - -f m' = -(f m - f m') by abel, eNorm_neg]

/-- Domain monotonicity of `MeasureTheory.slobodeckijEnergyOn`. -/
theorem slobodeckijEnergyOn_mono {s a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (f : ℝ → E) :
    slobodeckijEnergyOn s a₁ b₁ f ≤ slobodeckijEnergyOn s a₂ b₂ f := by
  have hsub : Icc a₁ b₁ ⊆ Icc a₂ b₂ := Icc_subset_Icc ha hb
  simp only [slobodeckijEnergyOn_def]
  exact (lintegral_mono_set hsub).trans (setLIntegral_mono' measurableSet_Icc fun _ _ ↦
    lintegral_mono_set hsub)

/-- Scalar homogeneity of `MeasureTheory.slobodeckijEnergyOn` over any normed field `𝕜`. -/
@[simp]
theorem slobodeckijEnergyOn_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (s a b : ℝ) (c : 𝕜) (f : ℝ → E) :
    slobodeckijEnergyOn s a b (c • f) = ‖c‖ₑ ^ 2 * slobodeckijEnergyOn s a b f := by
  simp only [slobodeckijEnergyOn_def, Pi.smul_apply, ← smul_sub, eNorm_smul, mul_pow,
    div_eq_mul_inv, mul_assoc, lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]

/-- Quadratic subadditivity of `MeasureTheory.slobodeckijEnergyOn`. -/
theorem slobodeckijEnergyOn_add_le {s a b : ℝ} {f g : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc a b))) :
    slobodeckijEnergyOn s a b (f + g) ≤
      2 * slobodeckijEnergyOn s a b f + 2 * slobodeckijEnergyOn s a b g := by
  rcases exists_sm_ae_eq_Icc hf with ⟨f₀, hf₀, hf_ae⟩
  rcases exists_sm_ae_eq_Icc hg with ⟨g₀, _, hg_ae⟩
  rw [slobodeckijEnergyOn_congr_ae (hf_ae.add hg_ae), slobodeckijEnergyOn_congr_ae hf_ae,
    slobodeckijEnergyOn_congr_ae hg_ae, slobodeckijEnergyOn_def, slobodeckijEnergyOn_def,
    slobodeckijEnergyOn_def]
  have hm : Measurable fun p : ℝ × ℝ ↦
      2 * (‖f₀ p.1 - f₀ p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ (1 + 2 * s)) :=
    (measurable_slobodeckijKernel s hf₀).const_mul 2
  have hpull : ∀ h : ℝ → ℝ → ℝ≥0∞,
      (∫⁻ m in Icc a b, 2 * ∫⁻ m' in Icc a b, h m m') =
        ∫⁻ m in Icc a b, ∫⁻ m' in Icc a b, 2 * h m m' :=
    fun _ ↦ lintegral_congr fun _ ↦ (lintegral_const_mul' _ _ (by simp)).symm
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp), hpull, hpull,
    ← lintegral_add_left hm.lintegral_prod_right']
  refine lintegral_mono fun m ↦ ?_
  have hm_m : Measurable fun m' : ℝ ↦
      (2 : ℝ≥0∞) * (‖f₀ m - f₀ m'‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s)) :=
    (((stronglyMeasurable_const.sub hf₀).eNorm.pow_const 2).div
      ((measurable_const.sub measurable_id).eNorm.pow_const (1 + 2 * s))).const_mul 2
  rw [← lintegral_add_left hm_m]
  refine lintegral_mono fun m' ↦ ?_
  rw [show (f₀ + g₀) m - (f₀ + g₀) m' = (f₀ m - f₀ m') + (g₀ m - g₀ m') by
      simp only [Pi.add_apply]; abel,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← add_mul]
  gcongr
  exact enorm_add_sq_le _ _

/-- Minkowski triangle inequality for the square-root Gagliardo seminorm on `[a, b]`. -/
theorem sqrt_slobodeckijEnergyOn_add_le {s a b : ℝ} {f g : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hf_fin : slobodeckijEnergyOn s a b f < ⊤) (hg_fin : slobodeckijEnergyOn s a b g < ⊤) :
    (slobodeckijEnergyOn s a b (f + g)).toReal.sqrt ≤
      (slobodeckijEnergyOn s a b f).toReal.sqrt + (slobodeckijEnergyOn s a b g).toReal.sqrt := by
  rcases exists_sm_ae_eq_Icc hf with ⟨f₀, hf₀, hf_ae⟩
  rcases exists_sm_ae_eq_Icc hg with ⟨g₀, hg₀, hg_ae⟩
  rw [slobodeckijEnergyOn_congr_ae hf_ae] at hf_fin
  rw [slobodeckijEnergyOn_congr_ae hg_ae] at hg_fin
  rw [slobodeckijEnergyOn_congr_ae (hf_ae.add hg_ae), slobodeckijEnergyOn_congr_ae hf_ae,
    slobodeckijEnergyOn_congr_ae hg_ae]
  let μ := volume.restrict (Icc a b)
  let ν := μ.prod μ
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖f₀ p.1 - f₀ p.2‖ₑ / ‖p.1 - p.2‖ₑ ^ ((1 + 2 * s) / 2)
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖g₀ p.1 - g₀ p.2‖ₑ / ‖p.1 - p.2‖ₑ ^ ((1 + 2 * s) / 2)
  have hFm : Measurable F := measurable_slobodeckijHalfKernel s hf₀
  have hGm : Measurable G := measurable_slobodeckijHalfKernel s hg₀
  have h_eq : ∀ {h : ℝ → E}, StronglyMeasurable h →
      slobodeckijEnergyOn s a b h =
        ∫⁻ p : ℝ × ℝ, (‖h p.1 - h p.2‖ₑ / ‖p.1 - p.2‖ₑ ^ ((1 + 2 * s) / 2)) ^ (2 : ℝ) ∂ν :=
    fun hh ↦ by
      rw [slobodeckijEnergyOn_def, lintegral_prod _
        ((measurable_slobodeckijHalfKernel s hh).pow_const 2).aemeasurable]
      exact lintegral_congr fun m ↦ lintegral_congr fun m' ↦ (halfKernel_sq_eq s _ m m').symm
  have h_fg : slobodeckijEnergyOn s a b (f₀ + g₀) ≤ ∫⁻ p : ℝ × ℝ, (F p + G p) ^ (2 : ℝ) ∂ν := by
    rw [h_eq (hf₀.add hg₀)]
    refine lintegral_mono fun p ↦ ENNReal.rpow_le_rpow ?_ zero_le_two
    rw [← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    simpa only [Pi.add_apply, show f₀ p.1 + g₀ p.1 - (f₀ p.2 + g₀ p.2) =
      (f₀ p.1 - f₀ p.2) + (g₀ p.1 - g₀ p.2) by abel] using
      eNorm_add_le (f₀ p.1 - f₀ p.2) (g₀ p.1 - g₀ p.2)
  have hmink : (slobodeckijEnergyOn s a b (f₀ + g₀)) ^ (1 / 2 : ℝ) ≤
      (slobodeckijEnergyOn s a b f₀) ^ (1 / 2 : ℝ) +
        (slobodeckijEnergyOn s a b g₀) ^ (1 / 2 : ℝ) := by
    calc (slobodeckijEnergyOn s a b (f₀ + g₀)) ^ (1 / 2 : ℝ)
        ≤ (∫⁻ p : ℝ × ℝ, (F p + G p) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h_fg (by norm_num)
      _ ≤ (∫⁻ p : ℝ × ℝ, F p ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
            (∫⁻ p : ℝ × ℝ, G p ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_Lp_add_le hFm.aemeasurable hGm.aemeasurable one_le_two
      _ = (slobodeckijEnergyOn s a b f₀) ^ (1 / 2 : ℝ) +
            (slobodeckijEnergyOn s a b g₀) ^ (1 / 2 : ℝ) := by
          rw [← h_eq hf₀, ← h_eq hg₀]
  have hfin_sum : (slobodeckijEnergyOn s a b f₀) ^ (1 / 2 : ℝ) +
      (slobodeckijEnergyOn s a b g₀) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf_fin.ne,
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg_fin.ne⟩
  have htoReal := ENNReal.toReal_mono hfin_sum hmink
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf_fin.ne)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg_fin.ne),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal
  simpa only [Real.sqrt_eq_rpow] using htoReal

/-- The squared Hilbert `W^{s, 2}([a, b]; E)` norm of `f` on `[a, b]` as an `ℝ≥0∞` quantity:
`∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2 + slobodeckijEnergyOn s a b f`. -/
def slobodeckijNormSqOn (s a b : ℝ) (f : ℝ → E) : ℝ≥0∞ :=
  (∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2) + slobodeckijEnergyOn s a b f

/-- Unfolding identity for `MeasureTheory.slobodeckijNormSqOn`. -/
theorem slobodeckijNormSqOn_def (s a b : ℝ) (f : ℝ → E) :
    slobodeckijNormSqOn s a b f = (∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2) + slobodeckijEnergyOn s a b f :=
  rfl

/-- Almost-everywhere congruence on `[a, b]` for `MeasureTheory.slobodeckijNormSqOn`. -/
theorem slobodeckijNormSqOn_congr_ae {s a b : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Icc a b)] g) :
    slobodeckijNormSqOn s a b f = slobodeckijNormSqOn s a b g := by
  simp only [slobodeckijNormSqOn_def, slobodeckijEnergyOn_congr_ae h]
  congr 1
  exact lintegral_congr_ae (h.mono fun _ hm ↦ by dsimp only; rw [hm])

/-- The real-valued Hilbert `W^{s, 2}([a, b]; E)` norm
`(slobodeckijNormSqOn s a b f).toReal.sqrt`. -/
def slobodeckijNorm (s a b : ℝ) (f : ℝ → E) : ℝ :=
  (slobodeckijNormSqOn s a b f).toReal.sqrt

/-- Unfolding identity for `MeasureTheory.slobodeckijNorm`. -/
theorem slobodeckijNorm_def (s a b : ℝ) (f : ℝ → E) :
    slobodeckijNorm s a b f = (slobodeckijNormSqOn s a b f).toReal.sqrt :=
  rfl

/-- Nonnegativity of `MeasureTheory.slobodeckijNorm`. -/
theorem slobodeckijNorm_nonneg (s a b : ℝ) (f : ℝ → E) : 0 ≤ slobodeckijNorm s a b f :=
  Real.sqrt_nonneg _

/-- Vanishing of `MeasureTheory.slobodeckijNorm` at `0`. -/
@[simp]
theorem slobodeckijNorm_zero (s a b : ℝ) : slobodeckijNorm s a b (0 : ℝ → E) = 0 := by
  simp [slobodeckijNorm_def, slobodeckijNormSqOn_def]

/-- Negation invariance of `MeasureTheory.slobodeckijNorm`. -/
@[simp]
theorem slobodeckijNorm_neg (s a b : ℝ) (f : ℝ → E) :
    slobodeckijNorm s a b (-f) = slobodeckijNorm s a b f := by
  simp [slobodeckijNorm_def, slobodeckijNormSqOn_def]

/-- Almost-everywhere congruence on `[a, b]` for `MeasureTheory.slobodeckijNorm`. -/
theorem slobodeckijNorm_congr_ae {s a b : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Icc a b)] g) :
    slobodeckijNorm s a b f = slobodeckijNorm s a b g := by
  simp [slobodeckijNorm_def, slobodeckijNormSqOn_congr_ae h]

/-- Membership predicate for `W^{s, 2}([a, b]; E)`: `f ∈ L²([a, b]; E)` with finite
Gagliardo--Slobodeckij energy `slobodeckijEnergyOn s a b f < ⊤`. -/
def MemSlobodeckijOn (s a b : ℝ) (f : ℝ → E) : Prop :=
  MemLp f 2 (volume.restrict (Icc a b)) ∧ slobodeckijEnergyOn s a b f < ⊤

/-- Unfolding identity for `MeasureTheory.MemSlobodeckijOn`. -/
theorem memSlobodeckijOn_def (s a b : ℝ) (f : ℝ → E) :
    MemSlobodeckijOn s a b f =
      (MemLp f 2 (volume.restrict (Icc a b)) ∧ slobodeckijEnergyOn s a b f < ⊤) :=
  rfl

/-- Characterization of `MeasureTheory.MemSlobodeckijOn`. -/
@[simp, grind =]
theorem memSlobodeckijOn_iff (s a b : ℝ) (f : ℝ → E) :
    MemSlobodeckijOn s a b f ↔
      MemLp f 2 (volume.restrict (Icc a b)) ∧ slobodeckijEnergyOn s a b f < ⊤ :=
  Iff.rfl

theorem MemSlobodeckijOn.memLp {s a b : ℝ} {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) :
    MemLp f 2 (volume.restrict (Icc a b)) :=
  hf.1

theorem MemSlobodeckijOn.slobodeckijEnergyOn_lt_top {s a b : ℝ} {f : ℝ → E}
    (hf : MemSlobodeckijOn s a b f) :
    slobodeckijEnergyOn s a b f < ⊤ :=
  hf.2

theorem MemSlobodeckijOn.slobodeckijNormSqOn_lt_top {s a b : ℝ} {f : ℝ → E}
    (hf : MemSlobodeckijOn s a b f) :
    slobodeckijNormSqOn s a b f < ⊤ := by
  have hl2 : ∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2 < ⊤ := by
    have hlt := hf.1.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf.1.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
  exact ENNReal.add_lt_top.mpr ⟨hl2, hf.2⟩

/-- Almost-everywhere congruence on `[a, b]` for `MeasureTheory.MemSlobodeckijOn`. -/
theorem memSlobodeckijOn_congr_ae {s a b : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Icc a b)] g) :
    MemSlobodeckijOn s a b f ↔ MemSlobodeckijOn s a b g := by
  simp only [memSlobodeckijOn_iff, slobodeckijEnergyOn_congr_ae h, memLp_congr_ae h]

/-- The zero function belongs to `W^{s, 2}([a, b]; E)`. -/
theorem memSlobodeckijOn_zero (s a b : ℝ) : MemSlobodeckijOn s a b (0 : ℝ → E) :=
  ⟨MemLp.zero, by simp⟩

/-- Constant functions belong to `W^{s, 2}([a, b]; E)`. -/
theorem memSlobodeckijOn_const (s a b : ℝ) (c : E) : MemSlobodeckijOn s a b (fun _ ↦ c) := by
  have := isFiniteMeasure_Icc a b
  exact ⟨memLp_const c, by simp⟩

/-- Closure of `MeasureTheory.MemSlobodeckijOn` under negation. -/
theorem MemSlobodeckijOn.neg {s a b : ℝ} {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) :
    MemSlobodeckijOn s a b (-f) :=
  ⟨hf.1.neg, by rw [slobodeckijEnergyOn_neg]; exact hf.2⟩

/-- Closure of `MeasureTheory.MemSlobodeckijOn` under scalar multiplication. -/
theorem MemSlobodeckijOn.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {s a b : ℝ} {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) (c : 𝕜) :
    MemSlobodeckijOn s a b (c • f) :=
  ⟨hf.1.const_smul c, by
    rw [slobodeckijEnergyOn_smul]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) hf.2⟩

/-- Homogeneity of `MeasureTheory.slobodeckijNorm` under scalar multiplication. -/
theorem slobodeckijNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (s a b : ℝ) (c : 𝕜) (f : ℝ → E) :
    slobodeckijNorm s a b (c • f) = ‖c‖ * slobodeckijNorm s a b f := by
  have hsq : slobodeckijNormSqOn s a b (c • f) = ‖c‖ₑ ^ 2 * slobodeckijNormSqOn s a b f := by
    simp only [slobodeckijNormSqOn_def, slobodeckijEnergyOn_smul, Pi.smul_apply, eNorm_smul,
      mul_pow, lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top), mul_add]
  rw [slobodeckijNorm_def, hsq, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c), slobodeckijNorm_def]

/-- Closure of `MeasureTheory.MemSlobodeckijOn` under pointwise addition. -/
theorem MemSlobodeckijOn.add {s a b : ℝ} {f g : ℝ → E}
    (hf : MemSlobodeckijOn s a b f) (hg : MemSlobodeckijOn s a b g) :
    MemSlobodeckijOn s a b (f + g) :=
  ⟨hf.1.add hg.1, (slobodeckijEnergyOn_add_le hf.1.aestronglyMeasurable
    hg.1.aestronglyMeasurable).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hf.2, ENNReal.mul_lt_top (by norm_num) hg.2⟩)⟩

/-- Closure of `MeasureTheory.MemSlobodeckijOn` under pointwise subtraction. -/
theorem MemSlobodeckijOn.sub {s a b : ℝ} {f g : ℝ → E}
    (hf : MemSlobodeckijOn s a b f) (hg : MemSlobodeckijOn s a b g) :
    MemSlobodeckijOn s a b (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Minkowski triangle inequality for `MeasureTheory.slobodeckijNorm`. -/
theorem slobodeckijNorm_add_le {s a b : ℝ} {f g : ℝ → E}
    (hf : MemSlobodeckijOn s a b f) (hg : MemSlobodeckijOn s a b g) :
    slobodeckijNorm s a b (f + g) ≤ slobodeckijNorm s a b f + slobodeckijNorm s a b g := by
  have hl2_f : ∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2 < ⊤ :=
    (ENNReal.add_lt_top.mp hf.slobodeckijNormSqOn_lt_top).1
  have hl2_g : ∫⁻ m in Icc a b, ‖g m‖ₑ ^ 2 < ⊤ :=
    (ENNReal.add_lt_top.mp hg.slobodeckijNormSqOn_lt_top).1
  have hl2_mink : (∫⁻ m in Icc a b, ‖(f + g) m‖ₑ ^ 2).toReal.sqrt ≤
      (∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2).toReal.sqrt + (∫⁻ m in Icc a b, ‖g m‖ₑ ^ 2).toReal.sqrt := by
    have h1 : (∫⁻ m in Icc a b, ‖(f + g) m‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        (∫⁻ m in Icc a b, (‖f m‖ₑ + ‖g m‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono fun m ↦ ?_) (by norm_num)
      rw [ENNReal.rpow_two]
      exact pow_le_pow_left' (eNorm_add_le (f m) (g m)) 2
    have h2 := h1.trans (ENNReal.lintegral_Lp_add_le hf.1.aestronglyMeasurable.eNorm
      hg.1.aestronglyMeasurable.eNorm one_le_two)
    simp only [ENNReal.rpow_two] at h2
    have hsum_ne : (∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2) ^ (1 / 2 : ℝ) +
        (∫⁻ m in Icc a b, ‖g m‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hl2_f.ne,
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) hl2_g.ne⟩
    have htoReal := ENNReal.toReal_mono hsum_ne h2
    rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hl2_f.ne)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hl2_g.ne),
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal
    simpa only [Real.sqrt_eq_rpow] using htoReal
  have he_mink := sqrt_slobodeckijEnergyOn_add_le hf.1.aestronglyMeasurable
    hg.1.aestronglyMeasurable hf.2 hg.2
  have hnorm_eq : ∀ {h : ℝ → E}, MemSlobodeckijOn s a b h →
      slobodeckijNorm s a b h = ‖(⟨(∫⁻ m in Icc a b, ‖h m‖ₑ ^ 2).toReal.sqrt,
        (slobodeckijEnergyOn s a b h).toReal.sqrt⟩ : ℂ)‖ := fun {h} hh ↦ by
    have hlt := ENNReal.add_lt_top.mp hh.slobodeckijNormSqOn_lt_top
    rw [slobodeckijNorm_def, slobodeckijNormSqOn_def, ENNReal.toReal_add hlt.1.ne hlt.2.ne,
      Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.sq_sqrt ENNReal.toReal_nonneg,
      Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hnorm_eq (hf.add hg), hnorm_eq hf, hnorm_eq hg]
  calc ‖(⟨(∫⁻ m in Icc a b, ‖(f + g) m‖ₑ ^ 2).toReal.sqrt,
          (slobodeckijEnergyOn s a b (f + g)).toReal.sqrt⟩ : ℂ)‖
      = Real.sqrt ((∫⁻ m in Icc a b, ‖(f + g) m‖ₑ ^ 2).toReal.sqrt ^ 2 +
          (slobodeckijEnergyOn s a b (f + g)).toReal.sqrt ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
    _ ≤ Real.sqrt (((∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2).toReal.sqrt +
            (∫⁻ m in Icc a b, ‖g m‖ₑ ^ 2).toReal.sqrt) ^ 2 +
          ((slobodeckijEnergyOn s a b f).toReal.sqrt +
            (slobodeckijEnergyOn s a b g).toReal.sqrt) ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) hl2_mink 2)
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) he_mink 2))
    _ = ‖(⟨(∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2).toReal.sqrt,
            (slobodeckijEnergyOn s a b f).toReal.sqrt⟩ : ℂ) +
          ⟨(∫⁻ m in Icc a b, ‖g m‖ₑ ^ 2).toReal.sqrt,
            (slobodeckijEnergyOn s a b g).toReal.sqrt⟩‖ := by
        rw [Complex.norm_def, Complex.normSq_mk, Complex.add_re, Complex.add_im, sq, sq]
    _ ≤ _ := norm_add_le _ _

/-- The `𝕜`-linear subspace of functions in `W^{s, 2}([a, b]; E)`. -/
def slobodeckijSubmodule (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] (s a b : ℝ) :
    Submodule 𝕜 (ℝ → E) where
  carrier := {f | MemSlobodeckijOn s a b f}
  zero_mem' := by exact memSlobodeckijOn_zero s a b
  add_mem' hf hg := by exact MemSlobodeckijOn.add hf hg
  smul_mem' c _ hf := by exact hf.smul c

/-- Set-level unfolding of `MeasureTheory.slobodeckijSubmodule`. -/
theorem slobodeckijSubmodule_def (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] (s a b : ℝ) :
    (slobodeckijSubmodule (E := E) 𝕜 s a b : Set (ℝ → E)) = {f | MemSlobodeckijOn s a b f} :=
  rfl

/-- Membership characterization for `MeasureTheory.slobodeckijSubmodule`. -/
@[simp, grind =]
theorem mem_slobodeckijSubmodule_iff {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] (s a b : ℝ)
    (f : ℝ → E) :
    f ∈ slobodeckijSubmodule (E := E) 𝕜 s a b ↔ MemSlobodeckijOn s a b f :=
  Iff.rfl

/-- The squared `L²([a, b]; E)` norm is bounded above by `slobodeckijNorm s a b f ^ 2`. -/
theorem norm_sq_l2_le_slobodeckijNorm_sq {s a b : ℝ} {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) :
    (eLpNorm f 2 (volume.restrict (Icc a b))).toReal ^ 2 ≤ slobodeckijNorm s a b f ^ 2 := by
  have hlt := hf.slobodeckijNormSqOn_lt_top
  rw [slobodeckijNorm_def, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hel : (eLpNorm f 2 (volume.restrict (Icc a b))).toReal ^ 2 =
      (∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2).toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf.1.aestronglyMeasurable,
      ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    simp
  rw [hel]
  exact ENNReal.toReal_mono hlt.ne (by rw [slobodeckijNormSqOn_def]; exact le_self_add)

/-- Set-integral `L²([a, b]; E)` bound against `slobodeckijNorm s a b f ^ 2`. -/
theorem setIntegral_norm_sq_le_slobodeckijNorm_sq {s a b : ℝ} {f : ℝ → E}
    (hf : MemSlobodeckijOn s a b f) :
    ∫ m in Icc a b, ‖f m‖ ^ 2 ≤ slobodeckijNorm s a b f ^ 2 := by
  have hsq_int : Integrable (fun m ↦ ‖f m‖ ^ 2) (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq_norm hf.1.aestronglyMeasurable).mp hf.1
  have hlt := hf.slobodeckijNormSqOn_lt_top
  rw [slobodeckijNorm_def, Real.sq_sqrt ENNReal.toReal_nonneg]
  have heq : ENNReal.ofReal (∫ m in Icc a b, ‖f m‖ ^ 2) = ∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun m ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hreal : ∫ m in Icc a b, ‖f m‖ ^ 2 = (∫⁻ m in Icc a b, ‖f m‖ₑ ^ 2).toReal := by
    rw [← heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hreal]
  exact ENNReal.toReal_mono hlt.ne (by rw [slobodeckijNormSqOn_def]; exact le_self_add)

/-- The real Gagliardo--Slobodeckij energy `(slobodeckijEnergyOn s a b f).toReal` is bounded above
by `slobodeckijNorm s a b f ^ 2`. -/
theorem slobodeckijEnergyOn_toReal_le_slobodeckijNorm_sq {s a b : ℝ} {f : ℝ → E}
    (hf : MemSlobodeckijOn s a b f) :
    (slobodeckijEnergyOn s a b f).toReal ≤ slobodeckijNorm s a b f ^ 2 := by
  have hlt := hf.slobodeckijNormSqOn_lt_top
  rw [slobodeckijNorm_def, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hlt.ne (by rw [slobodeckijNormSqOn_def]; exact le_add_self)

/-- Square-root energy bound
`(slobodeckijEnergyOn s a b f).toReal.sqrt ≤ slobodeckijNorm s a b f`. -/
theorem sqrt_slobodeckijEnergyOn_le_slobodeckijNorm {s a b : ℝ} {f : ℝ → E}
    (hf : MemSlobodeckijOn s a b f) :
    (slobodeckijEnergyOn s a b f).toReal.sqrt ≤ slobodeckijNorm s a b f := by
  simpa only [Real.sqrt_sq (slobodeckijNorm_nonneg s a b f)] using
    Real.sqrt_le_sqrt (slobodeckijEnergyOn_toReal_le_slobodeckijNorm_sq hf)

end Basic

/-! ### Explicit Morrey--Slobodeckij Hölder Constant and Nested-Interval Oscillation -/

section HolderEmbedding

/-- Explicit universal embedding constant for `W^{s, 2}([a, b]; E) ↪ C^{0, s - 1/2}([a, b]; E)`
(`s > 1 / 2`), independent of the function, the interval `[a, b]`, and the Banach space `E`. -/
def slobodeckijHolderConst (s : ℝ) : ℝ :=
  6 * (4 : ℝ) ^ (s - 1 / 2) + 4 * (2 : ℝ) ^ (s - 1 / 2) / (1 - (2 : ℝ) ^ (-(s - 1 / 2)))

/-- Unfolding identity for `MeasureTheory.slobodeckijHolderConst`. -/
theorem slobodeckijHolderConst_def (s : ℝ) :
    slobodeckijHolderConst s =
      6 * (4 : ℝ) ^ (s - 1 / 2) + 4 * (2 : ℝ) ^ (s - 1 / 2) / (1 - (2 : ℝ) ^ (-(s - 1 / 2))) :=
  rfl

/-- Strict positivity of `MeasureTheory.slobodeckijHolderConst s` for `1 / 2 < s`. -/
theorem slobodeckijHolderConst_pos {s : ℝ} (hs : 1 / 2 < s) :
    0 < slobodeckijHolderConst s := by
  have h1 : (2 : ℝ) ^ (-(s - 1 / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [slobodeckijHolderConst_def]
  have hterm1 : 0 < 6 * (4 : ℝ) ^ (s - 1 / 2) := by positivity
  have hterm2 : 0 < 4 * (2 : ℝ) ^ (s - 1 / 2) / (1 - (2 : ℝ) ^ (-(s - 1 / 2))) :=
    div_pos (by positivity) (sub_pos.mpr h1)
  linarith

/-- Nonnegativity of `MeasureTheory.slobodeckijHolderConst s` for `1 / 2 < s`. -/
theorem slobodeckijHolderConst_nonneg {s : ℝ} (hs : 1 / 2 < s) :
    0 ≤ slobodeckijHolderConst s :=
  (slobodeckijHolderConst_pos hs).le

private def symmSubInterval (a b x r : ℝ) : Set ℝ :=
  Icc a b ∩ Icc (x - r) (x + r)

private lemma symmSubInterval_eq_Icc (a b x r : ℝ) :
    symmSubInterval a b x r = Icc (max a (x - r)) (min b (x + r)) :=
  Set.Icc_inter_Icc

private lemma symmSubInterval_subset (a b x r : ℝ) : symmSubInterval a b x r ⊆ Icc a b :=
  Set.inter_subset_left

private lemma symmSubInterval_mono {a b x r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    symmSubInterval a b x r₁ ⊆ symmSubInterval a b x r₂ :=
  Set.inter_subset_inter_right _ (Icc_subset_Icc (by linarith) (by linarith))

private lemma symmSubInterval_shift_subset {a b x y r d : ℝ} (hxy : |x - y| ≤ d) :
    symmSubInterval a b y r ⊆ symmSubInterval a b x (r + d) := by
  intro m hm
  have hmy : |m - y| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩
  have hmx : |m - x| ≤ r + d := by
    calc |m - x| = |(m - y) + (y - x)| := by ring_nf
      _ ≤ |m - y| + |y - x| := abs_add_le _ _
      _ = |m - y| + |x - y| := by rw [abs_sub_comm x y]
      _ ≤ r + d := add_le_add hmy hxy
  have hmx_bds := abs_sub_le_iff.mp hmx
  exact ⟨hm.1, by linarith [hmx_bds.2], by linarith [hmx_bds.1]⟩

private lemma volume_real_symmSubInterval_bounds {a b x r : ℝ} (hx : x ∈ Icc a b)
    (hr : 0 ≤ r) (hr_le : r ≤ b - a) :
    r ≤ volume.real (symmSubInterval a b x r) ∧ volume.real (symmSubInterval a b x r) ≤ 2 * r := by
  rw [symmSubInterval_eq_Icc, measureReal_def, Real.volume_Icc]
  have h1 : max a (x - r) ≤ b - r := max_le (by linarith) (by linarith [hx.2])
  have h2 : max a (x - r) ≤ (x + r) - r := max_le (by linarith [hx.1]) (by linarith)
  have hmin : max a (x - r) + r ≤ min b (x + r) := le_min (by linarith) (by linarith)
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (by linarith))]
  exact ⟨by linarith, by linarith [min_le_right b (x + r), le_max_right a (x - r)]⟩

private lemma volume_real_symmSubInterval_le {a b x r : ℝ} (hr : 0 ≤ r) :
    volume.real (symmSubInterval a b x r) ≤ 2 * r := by
  rw [symmSubInterval_eq_Icc, measureReal_def, Real.volume_Icc]
  rcases le_or_gt (max a (x - r)) (min b (x + r)) with hle | hlt
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    linarith [min_le_right b (x + r), le_max_right a (x - r)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hlt.le), ENNReal.toReal_zero]
    linarith

private lemma setAverage_sub_setAverage_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s a b c d : ℝ} (hs : 1 / 2 < s) {J₁ J₂ : Set ℝ} (hcd : c ≤ d)
    (hJ₂_eq : J₂ = Icc c d) (hJ₁m : MeasurableSet J₁) (hJ₁₂ : J₁ ⊆ J₂) (hJ₂ : J₂ ⊆ Icc a b)
    (hJ₁_pos : 0 < volume.real J₁) {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) :
    ‖⨍ m in J₁, f m ∂volume - ⨍ m' in J₂, f m' ∂volume‖ ≤
      Real.sqrt (volume.real J₂ / volume.real J₁) * volume.real J₂ ^ (s - 1 / 2) *
        (slobodeckijEnergyOn s a b f).toReal.sqrt := by
  have := isFiniteMeasure_Icc a b
  have hJ₂m : MeasurableSet J₂ := by rw [hJ₂_eq]; exact measurableSet_Icc
  have hJ₂_fin : volume J₂ ≠ ⊤ := by
    rw [hJ₂_eq, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hJ₁_fin : volume J₁ ≠ ⊤ := (measure_mono hJ₁₂ |>.trans_lt hJ₂_fin.lt_top).ne
  have hJ₂_pos : 0 < volume.real J₂ := hJ₁_pos.trans_le (measureReal_mono hJ₁₂ hJ₂_fin)
  have hf_int : IntegrableOn f (Icc a b) volume := hf.1.integrable one_le_two
  have hfJ₁ : IntegrableOn f J₁ volume := hf_int.mono_set (hJ₁₂.trans hJ₂)
  have hfJ₂ : IntegrableOn f J₂ volume := hf_int.mono_set hJ₂
  have hid : (volume.real J₁ * volume.real J₂) •
      (⨍ m in J₁, f m ∂volume - ⨍ m' in J₂, f m' ∂volume) =
      ∫ m in J₁, (∫ m' in J₂, (f m - f m') ∂volume) ∂volume := by
    have hinner : ∀ m : ℝ, ∫ m' in J₂, (f m - f m') ∂volume =
        volume.real J₂ • f m - ∫ m' in J₂, f m' ∂volume := fun m ↦ by
      rw [integral_sub (integrableOn_const hJ₂_fin) hfJ₂, setIntegral_const]
    simp_rw [hinner]
    have h1 : IntegrableOn (fun m ↦ volume.real J₂ • f m) J₁ volume := hfJ₁.smul (volume.real J₂)
    have h2 : IntegrableOn (fun _ ↦ ∫ m' in J₂, f m' ∂volume) J₁ volume :=
      integrableOn_const hJ₁_fin
    rw [integral_sub h1 h2, integral_smul, setIntegral_const, smul_sub]
    congr 1
    · rw [mul_comm, mul_smul, measure_smul_setAverage f hJ₁_fin]
    · rw [mul_smul, measure_smul_setAverage f hJ₂_fin]
  rcases exists_sm_ae_eq_Icc hf.1.aestronglyMeasurable with ⟨f₀, hf₀, hf_ae⟩
  have h_ae_J₁ : f =ᵐ[volume.restrict J₁] f₀ :=
    hf_ae.filter_mono (ae_mono (Measure.restrict_mono (hJ₁₂.trans hJ₂) le_rfl))
  have h_ae_J₂ : f =ᵐ[volume.restrict J₂] f₀ :=
    hf_ae.filter_mono (ae_mono (Measure.restrict_mono hJ₂ le_rfl))
  have h_enorm_bound : ENNReal.ofReal (volume.real J₁ * volume.real J₂) *
      ‖⨍ m in J₁, f m ∂volume - ⨍ m' in J₂, f m' ∂volume‖ₑ ≤
      ∫⁻ m in J₁, ∫⁻ m' in J₂, ‖f₀ m - f₀ m'‖ₑ := by
    calc ENNReal.ofReal (volume.real J₁ * volume.real J₂) *
          ‖⨍ m in J₁, f m ∂volume - ⨍ m' in J₂, f m' ∂volume‖ₑ
        = ‖(volume.real J₁ * volume.real J₂) •
            (⨍ m in J₁, f m ∂volume - ⨍ m' in J₂, f m' ∂volume)‖ₑ := by
          rw [eNorm_smul, Real.eNorm_eq_ofReal (mul_pos hJ₁_pos hJ₂_pos).le]
      _ = ‖∫ m in J₁, (∫ m' in J₂, (f m - f m') ∂volume) ∂volume‖ₑ := by rw [hid]
      _ ≤ ∫⁻ m in J₁, ‖∫ m' in J₂, (f m - f m') ∂volume‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ m in J₁, ∫⁻ m' in J₂, ‖f m - f m'‖ₑ :=
          lintegral_mono fun m ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ m in J₁, ∫⁻ m' in J₂, ‖f₀ m - f₀ m'‖ₑ := by
          refine lintegral_congr_ae (h_ae_J₁.mono fun _ hm ↦ ?_)
          exact lintegral_congr_ae (h_ae_J₂.mono fun _ hm' ↦ by dsimp only; rw [hm, hm'])
  let q : ℝ := (1 + 2 * s) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith
  let ν : Measure (ℝ × ℝ) := (volume.restrict J₁).prod (volume.restrict J₂)
  have : SFinite (volume.restrict J₂) := inferInstance
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖f₀ p.1 - f₀ p.2‖ₑ / ‖p.1 - p.2‖ₑ ^ q
  have hKm : Measurable K := measurable_slobodeckijHalfKernel s hf₀
  have hJ₂_diam : ∀ m ∈ J₁, ∀ m' ∈ J₂, |m - m'| ≤ volume.real J₂ := fun m hm m' hm' ↦ by
    have hm2 := hJ₁₂ hm
    rw [hJ₂_eq] at hm2 hm'
    rw [hJ₂_eq, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
    exact abs_sub_le_iff.mpr ⟨by linarith [hm2.2, hm'.1], by linarith [hm2.1, hm'.2]⟩
  have hpt : ∀ m ∈ J₁, ∀ m' ∈ J₂,
      ‖f₀ m - f₀ m'‖ₑ ≤ K (m, m') * ENNReal.ofReal (volume.real J₂) ^ q := by
    intro m hm m' hm'
    by_cases hmm : m = m'
    · simp [hmm]
    · have hdist_pos : 0 < |m - m'| := abs_pos.mpr (sub_ne_zero.mpr hmm)
      have hden_pos : 0 < ‖m - m'‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_pos.mpr hdist_pos
      have hden_pow_pos : (‖m - m'‖ₑ ^ q) ≠ 0 := (ENNReal.rpow_pos hden_pos eNorm_ne_top).ne'
      have hden_pow_top : (‖m - m'‖ₑ ^ q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hq_pos.le eNorm_ne_top
      calc ‖f₀ m - f₀ m'‖ₑ
          = (‖f₀ m - f₀ m'‖ₑ / ‖m - m'‖ₑ ^ q) * ‖m - m'‖ₑ ^ q :=
            (ENNReal.div_mul_cancel hden_pow_pos hden_pow_top).symm
        _ ≤ K (m, m') * ENNReal.ofReal (volume.real J₂) ^ q := by
            gcongr
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (hJ₂_diam m hm m' hm')
  have h_split_prod : ∫⁻ m in J₁, ∫⁻ m' in J₂, ‖f₀ m - f₀ m'‖ₑ ≤
      ENNReal.ofReal (volume.real J₂) ^ q * ∫⁻ p : ℝ × ℝ, K p ∂ν := by
    have hmono1 : (∫⁻ m in J₁, ∫⁻ m' in J₂, ‖f₀ m - f₀ m'‖ₑ) ≤
        ∫⁻ m in J₁, ∫⁻ m' in J₂, K (m, m') * ENNReal.ofReal (volume.real J₂) ^ q := by
      refine lintegral_mono_ae ((ae_restrict_mem hJ₁m).mono fun m hm ↦ ?_)
      exact lintegral_mono_ae ((ae_restrict_mem hJ₂m).mono fun m' hm' ↦ hpt m hm m' hm')
    have hswap : ∀ m : ℝ, (∫⁻ m' in J₂, K (m, m') * ENNReal.ofReal (volume.real J₂) ^ q) =
        ENNReal.ofReal (volume.real J₂) ^ q * ∫⁻ m' in J₂, K (m, m') := fun m ↦ by
      simp_rw [mul_comm (K (m, _)) (ENNReal.ofReal (volume.real J₂) ^ q)]
      exact lintegral_const_mul _ (hKm.comp (measurable_const.prodMk measurable_id))
    refine hmono1.trans_eq ?_
    simp_rw [hswap]
    rw [lintegral_prod _ hKm.aemeasurable, lintegral_const_mul _ hKm.lintegral_prod_right']
  have hCS : ∫⁻ p : ℝ × ℝ, K p ∂ν ≤
      (ν Set.univ) ^ (1 / 2 : ℝ) * (∫⁻ p : ℝ × ℝ, K p ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
      (f := fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) aemeasurable_const hKm.aemeasurable
    simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] using h
  have hν_univ : ν Set.univ = ENNReal.ofReal (volume.real J₁ * volume.real J₂) := by
    have hprod_eq : (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ := Set.univ_prod_univ.symm
    rw [hprod_eq, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      ← ofReal_measureReal hJ₁_fin, ← ofReal_measureReal hJ₂_fin,
      ← ENNReal.ofReal_mul hJ₁_pos.le]
  have hK_sq : ∫⁻ p : ℝ × ℝ, K p ^ (2 : ℝ) ∂ν ≤ slobodeckijEnergyOn s a b f := by
    rw [lintegral_prod _ (hKm.pow_const 2).aemeasurable, slobodeckijEnergyOn_congr_ae hf_ae,
      slobodeckijEnergyOn_def]
    have hK_eq : (∫⁻ m in J₁, ∫⁻ m' in J₂, K (m, m') ^ (2 : ℝ)) =
        ∫⁻ m in J₁, ∫⁻ m' in J₂, ‖f₀ m - f₀ m'‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s) :=
      lintegral_congr fun m ↦ lintegral_congr fun m' ↦ halfKernel_sq_eq s f₀ m m'
    rw [hK_eq]
    exact (lintegral_mono_set (hJ₁₂.trans hJ₂)).trans
      (setLIntegral_mono' measurableSet_Icc fun _ _ ↦ lintegral_mono_set hJ₂)
  have he_eq : slobodeckijEnergyOn s a b f ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (slobodeckijEnergyOn s a b f).toReal.sqrt := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hf.2.ne]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), Real.sqrt_eq_rpow]
  have h_enn : ENNReal.ofReal (volume.real J₁ * volume.real J₂) *
      ‖⨍ m in J₁, f m ∂volume - ⨍ m' in J₂, f m' ∂volume‖ₑ ≤
      ENNReal.ofReal (volume.real J₂ ^ q * (volume.real J₁ * volume.real J₂).sqrt *
        (slobodeckijEnergyOn s a b f).toReal.sqrt) := by
    calc ENNReal.ofReal (volume.real J₁ * volume.real J₂) *
          ‖⨍ m in J₁, f m ∂volume - ⨍ m' in J₂, f m' ∂volume‖ₑ
        ≤ ENNReal.ofReal (volume.real J₂) ^ q *
            ((ν Set.univ) ^ (1 / 2 : ℝ) * (∫⁻ p : ℝ × ℝ, K p ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) := by
          refine (h_enorm_bound.trans h_split_prod).trans ?_
          gcongr
      _ ≤ ENNReal.ofReal (volume.real J₂) ^ q *
            (ENNReal.ofReal (volume.real J₁ * volume.real J₂) ^ (1 / 2 : ℝ) *
              slobodeckijEnergyOn s a b f ^ (1 / 2 : ℝ)) := by
          rw [hν_univ]; gcongr
      _ = ENNReal.ofReal (volume.real J₂ ^ q * (volume.real J₁ * volume.real J₂).sqrt *
            (slobodeckijEnergyOn s a b f).toReal.sqrt) := by
          rw [he_eq, ENNReal.ofReal_rpow_of_nonneg hJ₂_pos.le hq_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (mul_pos hJ₁_pos hJ₂_pos).le (by norm_num),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hJ₁_pos hJ₂_pos).le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hJ₂_pos.le _)]
          simp only [Real.sqrt_eq_rpow, mul_assoc]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
  rw [ENNReal.toReal_mul, toReal_eNorm,
    ENNReal.toReal_ofReal (mul_pos hJ₁_pos hJ₂_pos).le,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Real.rpow_nonneg hJ₂_pos.le _)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))] at hreal
  refine ((le_div_iff₀' (mul_pos hJ₁_pos hJ₂_pos)).mpr hreal).trans_eq ?_
  have hJ₂_pow : volume.real J₂ ^ q = volume.real J₂ * volume.real J₂ ^ (s - 1 / 2) := by
    conv_lhs => rw [show q = 1 + (s - 1 / 2) by dsimp [q]; ring]
    rw [Real.rpow_add hJ₂_pos, Real.rpow_one]
  have hsqrt_prod : (volume.real J₁ * volume.real J₂).sqrt =
      volume.real J₁ ^ (1 / 2 : ℝ) * volume.real J₂ ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hJ₁_pos.le hJ₂_pos.le]
  have hsqrt_div : Real.sqrt (volume.real J₂ / volume.real J₁) =
      volume.real J₂ ^ (1 / 2 : ℝ) * volume.real J₁ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hJ₂_pos.le hJ₁_pos.le, Real.rpow_neg hJ₁_pos.le,
      div_eq_mul_inv]
  have hJ₁_id :
      volume.real J₁ ^ (1 / 2 : ℝ) / volume.real J₁ = volume.real J₁ ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hJ₁_pos]; norm_num
  rw [hJ₂_pow, hsqrt_prod, hsqrt_div,
    show (volume.real J₂ * volume.real J₂ ^ (s - 1 / 2) *
        (volume.real J₁ ^ (1 / 2 : ℝ) * volume.real J₂ ^ (1 / 2 : ℝ)) *
        (slobodeckijEnergyOn s a b f).toReal.sqrt) / (volume.real J₁ * volume.real J₂) =
      (volume.real J₂ / volume.real J₂) * (volume.real J₁ ^ (1 / 2 : ℝ) / volume.real J₁) *
        volume.real J₂ ^ (1 / 2 : ℝ) * volume.real J₂ ^ (s - 1 / 2) *
        (slobodeckijEnergyOn s a b f).toReal.sqrt by ring,
    div_self hJ₂_pos.ne', one_mul, hJ₁_id]
  ring

private def dyadicRadius (a b : ℝ) (k : ℕ) : ℝ := (b - a) * (1 / 2 : ℝ) ^ k

private lemma dyadicRadius_pos {a b : ℝ} (hab : a < b) (k : ℕ) : 0 < dyadicRadius a b k :=
  mul_pos (sub_pos.mpr hab) (pow_pos (by norm_num) k)

private lemma dyadicRadius_le {a b : ℝ} (hab : a < b) (k : ℕ) : dyadicRadius a b k ≤ b - a :=
  mul_le_of_le_one_right (sub_pos.mpr hab).le (pow_le_one₀ (by norm_num) (by norm_num))

private lemma dyadicRadius_succ {a b : ℝ} (k : ℕ) :
    dyadicRadius a b (k + 1) = dyadicRadius a b k / 2 := by
  simp only [dyadicRadius, pow_succ]; ring

private def dyadicAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (f : ℝ → E) (x : ℝ) (k : ℕ) : E :=
  ⨍ m in symmSubInterval a b x (dyadicRadius a b k), f m ∂volume

private lemma dyadicAvg_succ_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s a b : ℝ} (hs : 1 / 2 < s) (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b)
    {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) (k : ℕ) :
    ‖dyadicAvg a b f x (k + 1) - dyadicAvg a b f x k‖ ≤
      2 * (2 * (b - a)) ^ (s - 1 / 2) * (slobodeckijEnergyOn s a b f).toReal.sqrt *
        ((2 : ℝ) ^ (-(s - 1 / 2))) ^ k := by
  let r₁ := dyadicRadius a b (k + 1)
  let r₂ := dyadicRadius a b k
  let J₁ := symmSubInterval a b x r₁
  let J₂ := symmSubInterval a b x r₂
  have hr₁_pos : 0 < r₁ := dyadicRadius_pos hab (k + 1)
  have hr₂_pos : 0 < r₂ := dyadicRadius_pos hab k
  have hr₁₂ : r₁ ≤ r₂ := by
    change dyadicRadius a b (k + 1) ≤ dyadicRadius a b k
    rw [dyadicRadius_succ]; linarith
  have hJ₁_bds := volume_real_symmSubInterval_bounds hx hr₁_pos.le (dyadicRadius_le hab (k + 1))
  have hJ₂_bds := volume_real_symmSubInterval_bounds hx hr₂_pos.le (dyadicRadius_le hab k)
  have hJ₁_pos : 0 < volume.real J₁ := hr₁_pos.trans_le hJ₁_bds.1
  have hJ₂_eq : J₂ = Icc (max a (x - r₂)) (min b (x + r₂)) := symmSubInterval_eq_Icc a b x r₂
  have hcd : max a (x - r₂) ≤ min b (x + r₂) :=
    max_le (le_min hab.le (by linarith [hx.1])) (le_min (by linarith [hx.2]) (by linarith))
  have hbd := setAverage_sub_setAverage_le hs hcd hJ₂_eq (measurableSet_Icc.inter measurableSet_Icc)
    (symmSubInterval_mono hr₁₂) (symmSubInterval_subset a b x r₂) hJ₁_pos hf
  have hratio : Real.sqrt (volume.real J₂ / volume.real J₁) ≤ 2 := by
    have h4 : volume.real J₂ / volume.real J₁ ≤ 4 := by
      rw [div_le_iff₀ hJ₁_pos]
      calc volume.real J₂ ≤ 2 * r₂ := hJ₂_bds.2
        _ = 4 * r₁ := by dsimp [r₁, r₂]; rw [dyadicRadius_succ]; ring
        _ ≤ 4 * volume.real J₁ := by linarith [hJ₁_bds.1]
    calc Real.sqrt (volume.real J₂ / volume.real J₁) ≤ Real.sqrt (2 ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num; exact h4)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hs_pos : 0 < s - 1 / 2 := by linarith
  have hJ₂_pow : volume.real J₂ ^ (s - 1 / 2) ≤
      (2 * (b - a)) ^ (s - 1 / 2) * ((2 : ℝ) ^ (-(s - 1 / 2))) ^ k := by
    have hJ₂_le : volume.real J₂ ≤ 2 * r₂ := hJ₂_bds.2
    have h1 : volume.real J₂ ≤ 2 * (b - a) * (1 / 2 : ℝ) ^ k := by
      simpa only [r₂, dyadicRadius, mul_assoc] using hJ₂_le
    calc volume.real J₂ ^ (s - 1 / 2)
        ≤ (2 * (b - a) * (1 / 2 : ℝ) ^ k) ^ (s - 1 / 2) :=
          Real.rpow_le_rpow measureReal_nonneg h1 hs_pos.le
      _ = (2 * (b - a)) ^ (s - 1 / 2) * ((1 / 2 : ℝ) ^ k) ^ (s - 1 / 2) :=
          Real.mul_rpow (by linarith) (by positivity)
      _ = (2 * (b - a)) ^ (s - 1 / 2) * ((2 : ℝ) ^ (-(s - 1 / 2))) ^ k := by
          congr 1
          rw [← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            mul_comm (k : ℝ) _, Real.rpow_mul (by norm_num), Real.rpow_natCast, one_div,
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  calc ‖dyadicAvg a b f x (k + 1) - dyadicAvg a b f x k‖
      ≤ Real.sqrt (volume.real J₂ / volume.real J₁) * volume.real J₂ ^ (s - 1 / 2) *
          (slobodeckijEnergyOn s a b f).toReal.sqrt := hbd
    _ ≤ 2 * ((2 * (b - a)) ^ (s - 1 / 2) * ((2 : ℝ) ^ (-(s - 1 / 2))) ^ k) *
          (slobodeckijEnergyOn s a b f).toReal.sqrt := by gcongr
    _ = 2 * (2 * (b - a)) ^ (s - 1 / 2) * (slobodeckijEnergyOn s a b f).toReal.sqrt *
          ((2 : ℝ) ^ (-(s - 1 / 2))) ^ k := by ring

private lemma tendsto_dyadicAvg_limUnder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s a b : ℝ} (hs : 1 / 2 < s) (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b)
    {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) :
    Tendsto (dyadicAvg a b f x) atTop (𝓝 (limUnder atTop (dyadicAvg a b f x))) ∧
      ∀ n : ℕ, ‖dyadicAvg a b f x n - limUnder atTop (dyadicAvg a b f x)‖ ≤
        2 * (2 * (b - a)) ^ (s - 1 / 2) * (slobodeckijEnergyOn s a b f).toReal.sqrt *
          ((2 : ℝ) ^ (-(s - 1 / 2))) ^ n / (1 - (2 : ℝ) ^ (-(s - 1 / 2))) := by
  let q : ℝ := (2 : ℝ) ^ (-(s - 1 / 2))
  let C : ℝ := 2 * (2 * (b - a)) ^ (s - 1 / 2) * (slobodeckijEnergyOn s a b f).toReal.sqrt
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hdist : ∀ k : ℕ, dist (dyadicAvg a b f x k) (dyadicAvg a b f x (k + 1)) ≤ C * q ^ k := by
    intro k
    rw [dist_comm, dist_eq_norm]
    exact dyadicAvg_succ_sub_le hs hab hx hf k
  have hcauchy : CauchySeq (dyadicAvg a b f x) := cauchySeq_of_le_geometric q C hq hdist
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Tendsto (dyadicAvg a b f x) atTop (𝓝 (limUnder atTop (dyadicAvg a b f x))) :=
    tendsto_nhds_limUnder ⟨v, hv⟩
  refine ⟨hlim, fun n ↦ ?_⟩
  simpa only [dist_eq_norm] using dist_le_of_le_geometric_of_tendsto q C hq hdist hlim n

private lemma exists_dyadic_scale_between {a b d : ℝ} (hd0 : 0 < d) (hd_le : d ≤ b - a) :
    ∃ n : ℕ, dyadicRadius a b (n + 1) < d ∧ d ≤ dyadicRadius a b n := by
  have htend : Tendsto (fun n : ℕ ↦ dyadicRadius a b (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [dyadicRadius, mul_zero] using h1.const_mul (b - a)
  have hex : ∃ n : ℕ, dyadicRadius a b (n + 1) < d :=
    ((tendsto_order.1 htend).2 d hd0).exists
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hn : Nat.find hex with _ | m
  · simpa [dyadicRadius] using hd_le
  · have hnot : ¬ dyadicRadius a b (m + 1) < d :=
      Nat.find_min hex (by rw [hn]; exact Nat.lt_succ_self m)
    exact not_lt.mp hnot

private lemma holder_bound_of_memSlobodeckijOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s a b : ℝ} (hs : 1 / 2 < s) (hab : a < b)
    {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) :
    let g : ℝ → E := fun x ↦ limUnder atTop (dyadicAvg a b f x)
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      ‖g x - g y‖ ≤ slobodeckijHolderConst s * (slobodeckijEnergyOn s a b f).toReal.sqrt *
        |x - y| ^ (s - 1 / 2) := by
  intro g x hx y hy
  have hs_pos : 0 < s - 1 / 2 := by linarith
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, abs_zero, Real.zero_rpow hs_pos.ne', mul_zero, le_refl]
  set d : ℝ := |x - y|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hd_le : d ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  obtain ⟨n, hn_lt, hn_le⟩ := exists_dyadic_scale_between hd_pos hd_le
  set r : ℝ := dyadicRadius a b (n + 1)
  have hr_pos : 0 < r := dyadicRadius_pos hab (n + 1)
  have hd_le_2r : d ≤ 2 * r := by
    have h2r : dyadicRadius a b n = 2 * r := by dsimp [r]; rw [dyadicRadius_succ]; ring
    linarith
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-(s - 1 / 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hpow_n1 : (2 * (b - a)) ^ (s - 1 / 2) * ((2 : ℝ) ^ (-(s - 1 / 2))) ^ (n + 1) ≤
      (2 : ℝ) ^ (s - 1 / 2) * d ^ (s - 1 / 2) := by
    have hpow_eq : (2 * (b - a)) ^ (s - 1 / 2) * ((2 : ℝ) ^ (-(s - 1 / 2))) ^ (n + 1) =
        (2 * r) ^ (s - 1 / 2) := by
      dsimp [r, dyadicRadius]
      rw [← mul_assoc (2 : ℝ) (b - a) _]
      conv_rhs => rw [Real.mul_rpow (by linarith) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast (1 / 2 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num),
        mul_comm ((n + 1 : ℕ) : ℝ) _, Real.rpow_mul (by norm_num), Real.rpow_natCast, one_div,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    rw [hpow_eq, Real.mul_rpow (by norm_num) hr_pos.le]
    gcongr
  have htail : ∀ z ∈ Icc a b, ‖dyadicAvg a b f z (n + 1) - g z‖ ≤
      (2 * (2 : ℝ) ^ (s - 1 / 2) / (1 - (2 : ℝ) ^ (-(s - 1 / 2)))) *
        (slobodeckijEnergyOn s a b f).toReal.sqrt * d ^ (s - 1 / 2) := fun z hz ↦ by
    have hbd := (tendsto_dyadicAvg_limUnder hs hab hz hf).2 (n + 1)
    have hbd' : ‖dyadicAvg a b f z (n + 1) - g z‖ ≤
        2 * ((2 * (b - a)) ^ (s - 1 / 2) * ((2 : ℝ) ^ (-(s - 1 / 2))) ^ (n + 1)) *
          (slobodeckijEnergyOn s a b f).toReal.sqrt / (1 - (2 : ℝ) ^ (-(s - 1 / 2))) :=
      hbd.trans_eq (by ring)
    calc ‖dyadicAvg a b f z (n + 1) - g z‖
        ≤ 2 * ((2 * (b - a)) ^ (s - 1 / 2) * ((2 : ℝ) ^ (-(s - 1 / 2))) ^ (n + 1)) *
            (slobodeckijEnergyOn s a b f).toReal.sqrt / (1 - (2 : ℝ) ^ (-(s - 1 / 2))) := hbd'
      _ ≤ 2 * ((2 : ℝ) ^ (s - 1 / 2) * d ^ (s - 1 / 2)) *
            (slobodeckijEnergyOn s a b f).toReal.sqrt / (1 - (2 : ℝ) ^ (-(s - 1 / 2))) := by
          gcongr
      _ = (2 * (2 : ℝ) ^ (s - 1 / 2) / (1 - (2 : ℝ) ^ (-(s - 1 / 2)))) *
            (slobodeckijEnergyOn s a b f).toReal.sqrt * d ^ (s - 1 / 2) := by ring
  let J₂ := symmSubInterval a b x (2 * d)
  let A₂ := ⨍ m in J₂, f m ∂volume
  have hJ₂_eq : J₂ = Icc (max a (x - 2 * d)) (min b (x + 2 * d)) :=
    symmSubInterval_eq_Icc a b x (2 * d)
  have hcd : max a (x - 2 * d) ≤ min b (x + 2 * d) :=
    max_le (le_min hab.le (by linarith [hx.1])) (le_min (by linarith [hx.2]) (by linarith))
  have hJ₂_le : volume.real J₂ ≤ 4 * d :=
    (volume_real_symmSubInterval_le (by linarith)).trans_eq (by ring)
  have hbridge : ∀ z ∈ Icc a b, |x - z| ≤ d →
      ‖dyadicAvg a b f z (n + 1) - A₂‖ ≤
        3 * (4 : ℝ) ^ (s - 1 / 2) * (slobodeckijEnergyOn s a b f).toReal.sqrt *
          d ^ (s - 1 / 2) := fun z hz hxz ↦ by
    let J₁ := symmSubInterval a b z r
    have hJ₁₂ : J₁ ⊆ J₂ :=
      (symmSubInterval_shift_subset hxz).trans (symmSubInterval_mono (by linarith))
    have hJ₁_bds := volume_real_symmSubInterval_bounds hz hr_pos.le (hn_lt.le.trans hd_le)
    have hJ₁_pos : 0 < volume.real J₁ := hr_pos.trans_le hJ₁_bds.1
    have hbd := setAverage_sub_setAverage_le hs hcd hJ₂_eq
      (measurableSet_Icc.inter measurableSet_Icc) hJ₁₂ (symmSubInterval_subset a b x (2 * d))
      hJ₁_pos hf
    have hratio : Real.sqrt (volume.real J₂ / volume.real J₁) ≤ 3 := by
      have h8 : volume.real J₂ / volume.real J₁ ≤ 8 := by
        rw [div_le_iff₀ hJ₁_pos]; linarith [hJ₂_le, hJ₁_bds.1]
      exact (Real.sqrt_le_sqrt (h8.trans (by norm_num : (8 : ℝ) ≤ 3 ^ 2))).trans
        (Real.sqrt_sq (by norm_num)).le
    have hpow_J₂ : volume.real J₂ ^ (s - 1 / 2) ≤ (4 : ℝ) ^ (s - 1 / 2) * d ^ (s - 1 / 2) := by
      rw [← Real.mul_rpow (by norm_num) hd_pos.le]
      exact Real.rpow_le_rpow measureReal_nonneg hJ₂_le hs_pos.le
    calc ‖dyadicAvg a b f z (n + 1) - A₂‖
        ≤ Real.sqrt (volume.real J₂ / volume.real J₁) * volume.real J₂ ^ (s - 1 / 2) *
            (slobodeckijEnergyOn s a b f).toReal.sqrt := hbd
      _ ≤ 3 * ((4 : ℝ) ^ (s - 1 / 2) * d ^ (s - 1 / 2)) *
            (slobodeckijEnergyOn s a b f).toReal.sqrt := by gcongr
      _ = 3 * (4 : ℝ) ^ (s - 1 / 2) * (slobodeckijEnergyOn s a b f).toReal.sqrt *
            d ^ (s - 1 / 2) := by ring
  have htx := htail x hx
  have hty := htail y hy
  have hbx := hbridge x hx (by simp [hd_pos.le])
  have hby := hbridge y hy le_rfl
  calc ‖g x - g y‖
      = ‖(g x - dyadicAvg a b f x (n + 1)) + (dyadicAvg a b f x (n + 1) - A₂) +
          ((A₂ - dyadicAvg a b f y (n + 1)) + (dyadicAvg a b f y (n + 1) - g y))‖ := by
        congr 1; abel
    _ ≤ (‖dyadicAvg a b f x (n + 1) - g x‖ + ‖dyadicAvg a b f x (n + 1) - A₂‖) +
          (‖dyadicAvg a b f y (n + 1) - A₂‖ + ‖dyadicAvg a b f y (n + 1) - g y‖) :=
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans_eq
          (by rw [norm_sub_rev (g x), norm_sub_rev A₂])
    _ ≤ ((2 * (2 : ℝ) ^ (s - 1 / 2) / (1 - (2 : ℝ) ^ (-(s - 1 / 2)))) *
            (slobodeckijEnergyOn s a b f).toReal.sqrt * d ^ (s - 1 / 2) +
          3 * (4 : ℝ) ^ (s - 1 / 2) * (slobodeckijEnergyOn s a b f).toReal.sqrt *
            d ^ (s - 1 / 2)) +
        (3 * (4 : ℝ) ^ (s - 1 / 2) * (slobodeckijEnergyOn s a b f).toReal.sqrt *
            d ^ (s - 1 / 2) +
          (2 * (2 : ℝ) ^ (s - 1 / 2) / (1 - (2 : ℝ) ^ (-(s - 1 / 2)))) *
            (slobodeckijEnergyOn s a b f).toReal.sqrt * d ^ (s - 1 / 2)) := by gcongr
    _ = slobodeckijHolderConst s * (slobodeckijEnergyOn s a b f).toReal.sqrt * d ^ (s - 1 / 2) := by
        rw [slobodeckijHolderConst_def]; ring

private lemma ae_eq_limUnder_dyadicAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s a b : ℝ} (hs : 1 / 2 < s) (hab : a < b) {f : ℝ → E}
    (hf : MemSlobodeckijOn s a b f) :
    (fun x ↦ limUnder atTop (dyadicAvg a b f x)) =ᵐ[volume.restrict (Icc a b)] f := by
  have := isFiniteMeasure_Icc a b
  have hf_int : IntegrableOn f (Icc a b) volume := hf.1.integrable one_le_two
  let f₀ : ℝ → E := (Icc a b).indicator f
  have hf₀_int : Integrable f₀ volume := hf_int.integrable_indicator measurableSet_Icc
  have hlebesgue := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure ℝ))
    hf₀_int.locallyIntegrable 0
  have hioo : ∀ᵐ x ∂volume.restrict (Ioo a b),
      limUnder atTop (dyadicAvg a b f x) = f x := by
    filter_upwards [ae_restrict_of_ae hlebesgue, ae_restrict_mem measurableSet_Ioo]
      with x hx hx_ioo
    have hδ_tend : Tendsto (dyadicRadius a b) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ mem_Ioi.mpr (dyadicRadius_pos hab k))
      have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      change Tendsto (fun k : ℕ ↦ (b - a) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0)
      simpa only [mul_zero] using h1.const_mul (b - a)
    have hmem : ∀ᶠ k in atTop, x ∈ closedBall x (0 * dyadicRadius a b k) :=
      Eventually.of_forall fun k ↦ by simp
    have htend_f₀ := hx (fun _ ↦ x) (dyadicRadius a b) hδ_tend hmem
    have hf₀_x : f₀ x = f x := Set.indicator_of_mem (Ioo_subset_Icc_self hx_ioo) f
    rw [hf₀_x] at htend_f₀
    have hmin_pos : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx_ioo.1) (sub_pos.mpr hx_ioo.2)
    have hev : ∀ᶠ k in atTop,
        ⨍ y in closedBall x (dyadicRadius a b k), f₀ y ∂volume = dyadicAvg a b f x k := by
      filter_upwards [(tendsto_order.1 (tendsto_nhds_of_tendsto_nhdsWithin hδ_tend)).2 _ hmin_pos]
        with k hk
      have hsub : closedBall x (dyadicRadius a b k) ⊆ Icc a b := by
        rw [Real.closedBall_eq_Icc]
        exact Icc_subset_Icc (by linarith [hk.trans_le (min_le_left _ _)])
          (by linarith [hk.trans_le (min_le_right _ _)])
      have hJ_eq : symmSubInterval a b x (dyadicRadius a b k) =
          closedBall x (dyadicRadius a b k) := by
        rw [symmSubInterval, Real.closedBall_eq_Icc, Set.inter_eq_right]
        rwa [← Real.closedBall_eq_Icc]
      dsimp only [dyadicAvg]; rw [hJ_eq]
      exact setAverage_congr_fun measurableSet_closedBall
        (Eventually.of_forall fun y hy ↦ Set.indicator_of_mem (hsub hy) f)
    exact tendsto_nhds_unique (tendsto_dyadicAvg_limUnder hs hab (Ioo_subset_Icc_self hx_ioo) hf).1
      (htend_f₀.congr' hev)
  rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma holderOnWith_of_norm_bound {E : Type*} [NormedAddCommGroup E] {a b C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) {g : ℝ → E}
    (hb : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖g x - g y‖ ≤ C * |x - y| ^ r) :
    HolderOnWith (Real.toNNReal C) (Real.toNNReal r) g (Icc a b) := by
  intro x hx y hy
  rw [eDist_eq_eNorm_sub, ← ofReal_norm, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal C hC, Real.coe_toNNReal r hr,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hb x hx y hy)

/-- **One-dimensional Morrey--Slobodeckij Hölder embedding
`W^{s, 2}([a, b]; E) ↪ C^{0, s - 1/2}([a, b]; E)`.**
For any real Banach space `E`, exponent `s > 1 / 2`, bounded interval `a < b`, and
`f ∈ W^{s, 2}([a, b]; E)`, there exists a continuous representative `g` on `[a, b]` agreeing
with `f` almost everywhere on `[a, b]` and satisfying
`‖g x - g y‖ ≤ slobodeckijHolderConst s * (slobodeckijEnergyOn s a b f).toReal.sqrt *
  |x - y| ^ (s - 1 / 2)`
for all `x, y ∈ [a, b]`. -/
theorem exists_continuousOn_ae_eq_and_holder_of_memSlobodeckijOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s a b : ℝ} (hs : 1 / 2 < s)
    (hab : a < b) {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) :
    ∃ g : ℝ → E, g =ᵐ[volume.restrict (Icc a b)] f ∧ ContinuousOn g (Icc a b) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        ‖g x - g y‖ ≤ slobodeckijHolderConst s * (slobodeckijEnergyOn s a b f).toReal.sqrt *
          |x - y| ^ (s - 1 / 2) := by
  let g : ℝ → E := fun x ↦ limUnder atTop (dyadicAvg a b f x)
  have hholder := holder_bound_of_memSlobodeckijOn hs hab hf
  have hC_nn : 0 ≤ slobodeckijHolderConst s * (slobodeckijEnergyOn s a b f).toReal.sqrt :=
    mul_nonneg (slobodeckijHolderConst_nonneg hs) (Real.sqrt_nonneg _)
  have hs_pos : 0 < s - 1 / 2 := by linarith
  have hcont : ContinuousOn g (Icc a b) :=
    (holderOnWith_of_norm_bound hC_nn hs_pos.le hholder).continuousOn
      (Real.toNNReal_pos.mpr hs_pos)
  exact ⟨g, ae_eq_limUnder_dyadicAvg hs hab hf, hcont, hholder⟩

/-- Norm form of the Morrey--Slobodeckij Hölder embedding
`W^{s, 2}([a, b]; E) ↪ C^{0, s - 1/2}([a, b]; E)` using `MeasureTheory.slobodeckijNorm`. -/
theorem exists_continuousOn_ae_eq_and_holder_norm_of_memSlobodeckijOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s a b : ℝ} (hs : 1 / 2 < s)
    (hab : a < b) {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) :
    ∃ g : ℝ → E, g =ᵐ[volume.restrict (Icc a b)] f ∧ ContinuousOn g (Icc a b) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        ‖g x - g y‖ ≤ slobodeckijHolderConst s * slobodeckijNorm s a b f *
          |x - y| ^ (s - 1 / 2) := by
  obtain ⟨g, hae, hcont, hholder⟩ := exists_continuousOn_ae_eq_and_holder_of_memSlobodeckijOn
    hs hab hf
  refine ⟨g, hae, hcont, fun x hx y hy ↦ (hholder x hx y hy).trans ?_⟩
  have hC := slobodeckijHolderConst_nonneg hs
  have hE := sqrt_slobodeckijEnergyOn_le_slobodeckijNorm hf
  have hr : 0 ≤ |x - y| ^ (s - 1 / 2) := Real.rpow_nonneg (abs_nonneg _) _
  gcongr

/-- Bundled `HolderOnWith` form of the Morrey--Slobodeckij Hölder embedding
`W^{s, 2}([a, b]; E) ↪ C^{0, s - 1/2}([a, b]; E)`. -/
theorem exists_continuousOn_ae_eq_and_holderOnWith_of_memSlobodeckijOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s a b : ℝ} (hs : 1 / 2 < s)
    (hab : a < b) {f : ℝ → E} (hf : MemSlobodeckijOn s a b f) :
    ∃ g : ℝ → E, g =ᵐ[volume.restrict (Icc a b)] f ∧ ContinuousOn g (Icc a b) ∧
      HolderOnWith
        (Real.toNNReal (slobodeckijHolderConst s * slobodeckijNorm s a b f))
        (Real.toNNReal (s - 1 / 2)) g (Icc a b) := by
  obtain ⟨g, hae, hcont, hholder⟩ := exists_continuousOn_ae_eq_and_holder_norm_of_memSlobodeckijOn
    hs hab hf
  have hC_nn : 0 ≤ slobodeckijHolderConst s * slobodeckijNorm s a b f :=
    mul_nonneg (slobodeckijHolderConst_nonneg hs) (slobodeckijNorm_nonneg s a b f)
  exact ⟨g, hae, hcont, holderOnWith_of_norm_bound hC_nn (by linarith) hholder⟩

end HolderEmbedding

/-! ### Continuous-Function and `[0, 1]` Corollaries -/

section ContinuousCorollaries

private lemma memLp_two_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Icc a b)) := by
  rw [memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable measurableSet_Icc)]
  exact (hf.norm.pow 2).integrableOn_compact isCompact_Icc

private lemma eqOn_Icc_of_continuousOn_of_ae_eq {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (hab : a < b) {f g : ℝ → E} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hae : g =ᵐ[volume.restrict (Icc a b)] f) :
    Set.EqOn f g (Icc a b) := by
  have hioo : Set.EqOn f g (Ioo a b) := by
    intro x hx
    by_contra hne
    have hdiff_cont : ContinuousAt (fun y ↦ f y - g y) x :=
      ((hf.sub hg).continuousWithinAt (Ioo_subset_Icc_self hx)).continuousAt
        (mem_nhds_iff.mpr ⟨Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo, hx⟩)
    have hnhds := (continuous_norm.continuousAt.comp hdiff_cont).preimage_mem_nhds
      (Ioi_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hx)
    let η := min ε δ
    have hη0 : 0 < η := lt_min hε0 hδ0
    have hsub_ioo : Ioo (x - η) (x + η) ⊆ Ioo a b := fun y hy ↦ hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1, min_le_right ε δ], by linarith [hy.2, min_le_right ε δ]⟩)
    have hsub_ne : Ioo (x - η) (x + η) ⊆ {y : ℝ | g y ≠ f y} := fun y hy hgf ↦ by
      have hball : y ∈ ball x ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1, min_le_left ε δ], by linarith [hy.2, min_le_left ε δ]⟩
      have hlt : 0 < ‖f y - g y‖ := hε hball
      simp [hgf] at hlt
    have h0 : volume.restrict (Icc a b) {y : ℝ | g y ≠ f y} = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet] at h0
    have hvol_zero := measure_mono_null
      (Set.subset_inter hsub_ne (hsub_ioo.trans Ioo_subset_Icc_self)) h0
    rw [Real.volume_Ioo] at hvol_zero
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hvol_zero
  exact hioo.of_subset_closure hf hg Ioo_subset_Icc_self (closure_Ioo hab.ne).ge

/-- Any function continuous on `[a, b]` (`a < b`) with finite `W^{s, 2}` energy (`1 / 2 < s`)
satisfies `MemSlobodeckijOn s a b f` and the explicit `(s - 1 / 2)`-Hölder bound pointwise on
`[a, b]`. -/
theorem norm_sub_le_slobodeckijHolderConst_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s a b : ℝ} (hs : 1 / 2 < s) (hab : a < b) {f : ℝ → E}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_en : slobodeckijEnergyOn s a b f < ⊤) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      ‖f x - f y‖ ≤ slobodeckijHolderConst s * (slobodeckijEnergyOn s a b f).toReal.sqrt *
        |x - y| ^ (s - 1 / 2) := by
  obtain ⟨g, hae, hg_cont, hholder⟩ := exists_continuousOn_ae_eq_and_holder_of_memSlobodeckijOn
    hs hab ⟨memLp_two_of_continuousOn_Icc hf_cont, hf_en⟩
  have heq : Set.EqOn f g (Icc a b) := eqOn_Icc_of_continuousOn_of_ae_eq hab hf_cont hg_cont hae
  intro x hx y hy
  rw [heq hx, heq hy]
  exact hholder x hx y hy

/-- Norm form of `MeasureTheory.norm_sub_le_slobodeckijHolderConst_of_continuousOn`. -/
theorem norm_sub_le_slobodeckijNorm_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s a b : ℝ} (hs : 1 / 2 < s) (hab : a < b) {f : ℝ → E}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_en : slobodeckijEnergyOn s a b f < ⊤) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      ‖f x - f y‖ ≤ slobodeckijHolderConst s * slobodeckijNorm s a b f *
        |x - y| ^ (s - 1 / 2) := by
  have hmem : MemSlobodeckijOn s a b f := ⟨memLp_two_of_continuousOn_Icc hf_cont, hf_en⟩
  intro x hx y hy
  refine (norm_sub_le_slobodeckijHolderConst_of_continuousOn hs hab hf_cont hf_en x hx y hy).trans
    ?_
  have hC := slobodeckijHolderConst_nonneg hs
  have hE := sqrt_slobodeckijEnergyOn_le_slobodeckijNorm hmem
  have hr : 0 ≤ |x - y| ^ (s - 1 / 2) := Real.rpow_nonneg (abs_nonneg _) _
  gcongr

/-- Specialization of `MeasureTheory.exists_continuousOn_ae_eq_and_holder_of_memSlobodeckijOn` to
the unit interval `[0, 1]`. -/
theorem exists_continuousOn_ae_eq_and_holder_unit_of_memSlobodeckijOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s : ℝ} (hs : 1 / 2 < s)
    {f : ℝ → E} (hf : MemSlobodeckijOn s 0 1 f) :
    ∃ g : ℝ → E, g =ᵐ[volume.restrict (Icc 0 1)] f ∧ ContinuousOn g (Icc 0 1) ∧
      ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
        ‖g x - g y‖ ≤ slobodeckijHolderConst s * (slobodeckijEnergyOn s 0 1 f).toReal.sqrt *
          |x - y| ^ (s - 1 / 2) :=
  exists_continuousOn_ae_eq_and_holder_of_memSlobodeckijOn hs zero_lt_one hf

/-- Specialization of `MeasureTheory.norm_sub_le_slobodeckijHolderConst_of_continuousOn` to the
unit interval `[0, 1]`. -/
theorem norm_sub_le_slobodeckijHolderConst_unit_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : ℝ} (hs : 1 / 2 < s) {f : ℝ → E}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_en : slobodeckijEnergyOn s 0 1 f < ⊤) :
    ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      ‖f x - f y‖ ≤ slobodeckijHolderConst s * (slobodeckijEnergyOn s 0 1 f).toReal.sqrt *
        |x - y| ^ (s - 1 / 2) :=
  norm_sub_le_slobodeckijHolderConst_of_continuousOn hs zero_lt_one hf_cont hf_en

/-- Norm specialization of `MeasureTheory.norm_sub_le_slobodeckijNorm_of_continuousOn` to the
unit interval `[0, 1]`. -/
theorem norm_sub_le_slobodeckijNorm_unit_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : ℝ} (hs : 1 / 2 < s) {f : ℝ → E}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_en : slobodeckijEnergyOn s 0 1 f < ⊤) :
    ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      ‖f x - f y‖ ≤ slobodeckijHolderConst s * slobodeckijNorm s 0 1 f *
        |x - y| ^ (s - 1 / 2) :=
  norm_sub_le_slobodeckijNorm_of_continuousOn hs zero_lt_one hf_cont hf_en

end ContinuousCorollaries

/-! ### Non-Vacuity and Sharpness Witnesses on `[0, 1]` -/

section Witnesses

/-- Positive non-vacuity witness: for any `s < 1` (in particular `s ∈ (1 / 2, 1)`) and any
`v : E`, the linear map `x ↦ x • v` belongs to `W^{s, 2}([0, 1]; E)`. -/
theorem memSlobodeckijOn_linear_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : s < 1) (v : E) :
    MemSlobodeckijOn s 0 1 (fun x : ℝ ↦ x • v) := by
  have hcont : Continuous (fun x : ℝ ↦ x • v) := continuous_id.smul continuous_const
  refine ⟨memLp_two_of_continuousOn_Icc hcont.continuousOn, ?_⟩
  have hexp : -1 < 1 - 2 * s := by linarith
  have hint_abs : IntegrableOn (fun u : ℝ ↦ |u| ^ (1 - 2 * s)) (Ioo (-1 : ℝ) 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    have hneg : IntervalIntegrable (fun x : ℝ ↦ (-x) ^ (1 - 2 * s)) volume (-1) 0 := by
      rw [IntervalIntegrable.iff_comp_neg]; simp_rw [neg_neg]
      rw [neg_zero]
      exact intervalIntegral.intervalIntegrable_rpow' hexp
    have h1 : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (1 - 2 * s)) volume (-1) 0 :=
      ⟨hneg.1.congr_fun (fun u hu ↦ by rw [abs_of_nonpos hu.2]) measurableSet_Ioc,
        by rw [Ioc_eq_empty (by norm_num)]; exact integrableOn_empty⟩
    have h2pos := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hexp
    have h2 : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (1 - 2 * s)) volume 0 1 :=
      ⟨h2pos.1.congr_fun (fun u hu ↦ by rw [abs_of_nonneg hu.1.le]) measurableSet_Ioc,
        by rw [Ioc_eq_empty (by norm_num)]; exact integrableOn_empty⟩
    exact h1.trans h2
  let M : ℝ≥0∞ := ENNReal.ofReal (∫ u in Ioo (-1 : ℝ) 1, |u| ^ (1 - 2 * s))
  have hinner : ∀ m ∈ Icc (0 : ℝ) 1,
      ∫⁻ m' in Icc (0 : ℝ) 1, ‖m • v - m' • v‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s) ≤
        ‖v‖ₑ ^ 2 * M := fun m hm ↦ by
    have hpt : ∀ m' ∈ Icc (0 : ℝ) 1,
        ‖m • v - m' • v‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s) ≤
          ‖v‖ₑ ^ 2 * ENNReal.ofReal (|m - m'| ^ (1 - 2 * s)) := fun m' _ ↦ by
      by_cases hmm : m = m'
      · simp [hmm]
      have hdist_pos : 0 < |m - m'| := abs_pos.mpr (sub_ne_zero.mpr hmm)
      rw [← sub_smul, eNorm_smul, mul_pow, mul_comm (‖m - m'‖ₑ ^ 2), mul_div_assoc]
      gcongr
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        ENNReal.ofReal_rpow_of_pos hdist_pos, ← Real.rpow_natCast,
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hdist_pos _),
        ← Real.rpow_sub hdist_pos, show ((2 : ℕ) : ℝ) - (1 + 2 * s) = 1 - 2 * s by norm_num; ring]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (m - 1) (m + 1) :=
      fun m' hm' ↦ ⟨by linarith [hm.2, hm'.1], by linarith [hm.1, hm'.2]⟩
    have hpre : (fun m' : ℝ ↦ m - m') ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (m - 1) (m + 1) := by
      ext m'; simp only [mem_preimage, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    have hmp := (Measure.measurePreserving_sub_left volume m).restrict_preimage
      (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo
    rw [hpre] at hmp
    calc ∫⁻ m' in Icc (0 : ℝ) 1, ‖m • v - m' • v‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s)
        ≤ ∫⁻ m' in Icc (0 : ℝ) 1, ‖v‖ₑ ^ 2 * ENNReal.ofReal (|m - m'| ^ (1 - 2 * s)) :=
          setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt)
      _ = ‖v‖ₑ ^ 2 * ∫⁻ m' in Icc (0 : ℝ) 1, ENNReal.ofReal (|m - m'| ^ (1 - 2 * s)) :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)
      _ ≤ ‖v‖ₑ ^ 2 * M := by
          gcongr
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          calc ∫⁻ m' in Ioo (0 : ℝ) 1, ENNReal.ofReal (|m - m'| ^ (1 - 2 * s))
              ≤ ∫⁻ m' in Ioo (m - 1) (m + 1), ENNReal.ofReal (|m - m'| ^ (1 - 2 * s)) :=
                lintegral_mono_set hsub
            _ = ∫⁻ u in Ioo (-1 : ℝ) 1, ENNReal.ofReal (|u| ^ (1 - 2 * s)) :=
                hmp.lintegral_comp_emb (MeasurableEquiv.subLeft m).measurableEmbedding
                  (fun u ↦ ENNReal.ofReal (|u| ^ (1 - 2 * s)))
            _ = M :=
                (ofReal_integral_eq_lintegral_ofReal hint_abs
                  (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  rw [slobodeckijEnergyOn_def]
  calc ∫⁻ m in Icc (0 : ℝ) 1, ∫⁻ m' in Icc (0 : ℝ) 1,
        ‖m • v - m' • v‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s)
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ‖v‖ₑ ^ 2 * M :=
        setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hinner)
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) ENNReal.ofReal_lt_top

/-- Sharpness witness for `0 < s < 1 / 2`: the step function `1_{[0, 1/2]}` belongs to
`W^{s, 2}([0, 1]; ℝ)`. -/
theorem memSlobodeckijOn_step_unit {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    MemSlobodeckijOn s 0 1 (Set.indicator (Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ))) := by
  let u : ℝ → ℝ := Set.indicator (Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ))
  have hm_u : Measurable u := measurable_const.indicator measurableSet_Icc
  have hmemLp : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
    have := isFiniteMeasure_Icc (0 : ℝ) 1
    refine MemLp.of_bound hm_u.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    dsimp [u]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  refine ⟨hmemLp, ?_⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
  have hae_split : (Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (t := {(0 : ℝ), 1 / 2, 1}) ?_
        (Set.Finite.measure_zero (by simp) volume)
      intro x ⟨hx_icc, hx_not⟩
      rcases eq_or_lt_of_le hx_icc.1 with rfl | hx0; · simp
      rcases eq_or_lt_of_le hx_icc.2 with rfl | hx1; · simp
      have hne : x = 1 / 2 := by
        by_contra h
        rcases lt_or_gt_of_ne h with hlt | hgt
        · exact hx_not (Or.inl ⟨hx0, hlt⟩)
        · exact hx_not (Or.inr ⟨hgt, hx1⟩)
      simp [hne]
    · have hsub_union : Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
        Set.union_subset (fun _ hx ↦ ⟨hx.1.le, by linarith [hx.2]⟩)
          (fun _ hx ↦ ⟨by linarith [hx.1], hx.2.le⟩)
      rw [Set.sdiff_eq_empty.mpr hsub_union, measure_empty]
  let f : ℝ → ℝ → ℝ≥0∞ := fun m m' ↦ ‖u m - u m'‖ₑ ^ 2 / ‖m - m'‖ₑ ^ (1 + 2 * s)
  have hcross_eq : (∫⁻ m in Ioo (0 : ℝ) (1 / 2), ∫⁻ m' in Ioo (1 / 2 : ℝ) 1, f m m') =
      ∫⁻ m in Ioo (1 / 2 : ℝ) 1, ∫⁻ m' in Ioo (0 : ℝ) (1 / 2), f m m' := by
    have hm_f : Measurable fun p : ℝ × ℝ ↦ f p.1 p.2 :=
      measurable_slobodeckijKernel s hm_u.stronglyMeasurable
    rw [lintegral_lintegral_swap hm_f.aemeasurable]
    exact lintegral_congr fun m ↦ lintegral_congr fun m' ↦ by
      simp only [f]; rw [← eNorm_neg (u m' - u m), neg_sub, ← eNorm_neg (m' - m), neg_sub]
  have hcross_lt : (∫⁻ m in Ioo (0 : ℝ) (1 / 2), ∫⁻ m' in Ioo (1 / 2 : ℝ) 1, f m m') < ⊤ := by
    have hinner : ∀ m ∈ Ioo (0 : ℝ) (1 / 2),
        (∫⁻ m' in Ioo (1 / 2 : ℝ) 1, f m m') ≤
          ENNReal.ofReal ((1 / 2 - m) ^ (-2 * s) / (2 * s)) := fun m hm ↦ by
      have hm_lt : 0 < 1 / 2 - m := sub_pos.mpr hm.2
      have hpre : (fun m' : ℝ ↦ m' + (-m)) ⁻¹' Ioi (1 / 2 - m) = Ioi (1 / 2 : ℝ) := by
        ext m'; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
      have hmp := (measurePreserving_add_right volume (-m)).restrict_preimage
        (s := Ioi (1 / 2 - m)) measurableSet_Ioi
      rw [hpre] at hmp
      have hmp' : MeasurePreserving (fun m' : ℝ ↦ m' - m)
          (volume.restrict (Ioi (1 / 2 : ℝ))) (volume.restrict (Ioi (1 / 2 - m))) := by
        simpa only [← sub_eq_add_neg] using hmp
      have hfun : ∀ m' ∈ Ioo (1 / 2 : ℝ) 1,
          f m m' = ENNReal.ofReal ((m' - m) ^ (-(1 + 2 * s))) := fun m' hm' ↦ by
        have hum : u m = 1 :=
          Set.indicator_of_mem (show m ∈ Icc (0 : ℝ) (1 / 2) from ⟨hm.1.le, hm.2.le⟩) _
        have hum' : u m' = 0 := Set.indicator_of_notMem (notMem_Icc_of_gt hm'.1) _
        have hpos : 0 < m' - m := by linarith [hm.2, hm'.1]
        simp only [f, hum, hum', sub_zero, eNorm_one, one_pow, one_div]
        rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm, abs_of_pos hpos,
          ENNReal.ofReal_rpow_of_pos hpos,
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_neg hpos.le]
      have hint_ioi : IntegrableOn (fun v : ℝ ↦ v ^ (-(1 + 2 * s))) (Ioi (1 / 2 - m)) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hm_lt
      have hval_ioi : ∫ v in Ioi (1 / 2 - m), v ^ (-(1 + 2 * s)) =
          (1 / 2 - m) ^ (-2 * s) / (2 * s) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hm_lt,
          show -(1 + 2 * s) + 1 = -(2 * s) by ring, neg_div_neg_eq, neg_mul]
      calc ∫⁻ m' in Ioo (1 / 2 : ℝ) 1, f m m'
          = ∫⁻ m' in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((m' - m) ^ (-(1 + 2 * s))) :=
            setLIntegral_congr_fun measurableSet_Ioo hfun
        _ ≤ ∫⁻ m' in Ioi (1 / 2 : ℝ), ENNReal.ofReal ((m' - m) ^ (-(1 + 2 * s))) :=
            lintegral_mono_set fun _ hm' ↦ hm'.1
        _ = ∫⁻ v in Ioi (1 / 2 - m), ENNReal.ofReal (v ^ (-(1 + 2 * s))) :=
            hmp'.lintegral_comp_emb (MeasurableEquiv.subRight m).measurableEmbedding
              (fun v ↦ ENNReal.ofReal (v ^ (-(1 + 2 * s))))
        _ = ENNReal.ofReal (∫ v in Ioi (1 / 2 - m), v ^ (-(1 + 2 * s))) :=
            (ofReal_integral_eq_lintegral_ofReal hint_ioi
              (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
                Real.rpow_nonneg (hm_lt.trans hv).le _)).symm
        _ = ENNReal.ofReal ((1 / 2 - m) ^ (-2 * s) / (2 * s)) := by rw [hval_ioi]
    have hint_out : IntegrableOn (fun m : ℝ ↦ (1 / 2 - m) ^ (-2 * s) / (2 * s))
        (Ioo (0 : ℝ) (1 / 2)) volume := by
      have h0 := IntervalIntegrable.div_const
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2)
          (by linarith : -1 < -2 * s)) (2 * s)
      have hsub := IntervalIntegrable.comp_sub_left h0 (1 / 2)
      simp only [sub_zero, sub_self] at hsub
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hsub.symm
    calc ∫⁻ m in Ioo (0 : ℝ) (1 / 2), ∫⁻ m' in Ioo (1 / 2 : ℝ) 1, f m m'
        ≤ ∫⁻ m in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal ((1 / 2 - m) ^ (-2 * s) / (2 * s)) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hinner)
      _ = ENNReal.ofReal (∫ m in Ioo (0 : ℝ) (1 / 2), (1 / 2 - m) ^ (-2 * s) / (2 * s)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_out (ae_restrict_of_forall_mem measurableSet_Ioo
            fun m hm ↦ div_nonneg (Real.rpow_nonneg (sub_pos.mpr hm.2).le _) (by positivity))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have h_diag1 : ∫⁻ m in Ioo (0 : ℝ) (1 / 2), ∫⁻ m' in Ioo (0 : ℝ) (1 / 2), f m m' = 0 :=
    setLIntegral_eq_zero measurableSet_Ioo fun m hm ↦
      setLIntegral_eq_zero measurableSet_Ioo fun m' hm' ↦ by
        have hum : u m = 1 := Set.indicator_of_mem (⟨hm.1.le, hm.2.le⟩ : m ∈ Icc 0 (1 / 2)) _
        have hum' : u m' = 1 := Set.indicator_of_mem (⟨hm'.1.le, hm'.2.le⟩ : m' ∈ Icc 0 (1 / 2)) _
        simp [f, hum, hum']
  have h_diag2 : ∫⁻ m in Ioo (1 / 2 : ℝ) 1, ∫⁻ m' in Ioo (1 / 2 : ℝ) 1, f m m' = 0 :=
    setLIntegral_eq_zero measurableSet_Ioo fun m hm ↦
      setLIntegral_eq_zero measurableSet_Ioo fun m' hm' ↦ by
        have hum : u m = 0 := Set.indicator_of_notMem (notMem_Icc_of_gt hm.1) _
        have hum' : u m' = 0 := Set.indicator_of_notMem (notMem_Icc_of_gt hm'.1) _
        simp [f, hum, hum']
  rw [slobodeckijEnergyOn_def, Measure.restrict_congr_set hae_split]
  have hinner_split :
      (∫⁻ m in Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1,
        ∫⁻ m' in Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1, f m m') =
      ∫⁻ m in Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1,
        ((∫⁻ m' in Ioo (0 : ℝ) (1 / 2), f m m') + ∫⁻ m' in Ioo (1 / 2 : ℝ) 1, f m m') :=
    lintegral_congr fun _ ↦ lintegral_union measurableSet_Ioo hdisj
  have hm_f : Measurable fun p : ℝ × ℝ ↦ f p.1 p.2 :=
    measurable_slobodeckijKernel s hm_u.stronglyMeasurable
  have hm_left : Measurable fun m : ℝ ↦ ∫⁻ m' in Ioo (0 : ℝ) (1 / 2), f m m' :=
    hm_f.lintegral_prod_right'
  rw [hinner_split, lintegral_union measurableSet_Ioo hdisj, lintegral_add_left hm_left,
    lintegral_add_left hm_left, h_diag1, h_diag2, zero_add, add_zero, ← hcross_eq]
  exact ENNReal.add_lt_top.mpr ⟨hcross_lt, hcross_lt⟩

/-- Negative sharpness witness: the step function `1_{[0, 1/2]}` admits no continuous a.e.
representative on `[0, 1]`. -/
theorem not_exists_continuousOn_ae_eq_step_unit :
    ¬ ∃ g : ℝ → ℝ, g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        Set.indicator (Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) ∧
      ContinuousOn g (Icc 0 1) := by
  rintro ⟨g, hae, hg_cont⟩
  have hae1 : g =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] fun _ ↦ (1 : ℝ) := by
    have hsub1 : Ioo (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := fun _ hx ↦ ⟨hx.1.le, by linarith [hx.2]⟩
    filter_upwards [hae.filter_mono (ae_mono (Measure.restrict_mono hsub1 le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    exact hx.trans (Set.indicator_of_mem (⟨hx_mem.1.le, hx_mem.2.le⟩ : x ∈ Icc 0 (1 / 2)) _)
  have hae2 : g =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
    have hsub2 : Ioo (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := fun _ hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
    filter_upwards [hae.filter_mono (ae_mono (Measure.restrict_mono hsub2 le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    exact hx.trans (Set.indicator_of_notMem (notMem_Icc_of_gt hx_mem.1) _)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae1 hae2
  have heq1 := eqOn_Icc_of_continuousOn_of_ae_eq (by norm_num) continuousOn_const
    (hg_cont.mono (Icc_subset_Icc le_rfl (by norm_num))) hae1
  have heq2 := eqOn_Icc_of_continuousOn_of_ae_eq (by norm_num) continuousOn_const
    (hg_cont.mono (Icc_subset_Icc (by norm_num) le_rfl)) hae2
  have hg1 : g (1 / 2) = 1 := (heq1 ⟨by norm_num, le_rfl⟩).symm
  have hg0 : g (1 / 2) = 0 := (heq2 ⟨le_rfl, by norm_num⟩).symm
  linarith

/-- Combined sharpness theorem showing that the continuity threshold `1 / 2 < s` is sharp: for
every `0 < s < 1 / 2`, there exists a function in `W^{s, 2}([0, 1]; ℝ)` with no continuous
almost-everywhere representative on `[0, 1]`. -/
theorem exists_memSlobodeckijOn_and_not_exists_continuousOn_ae_eq_of_lt_half {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ∃ f : ℝ → ℝ, MemSlobodeckijOn s 0 1 f ∧
      ¬ ∃ g : ℝ → ℝ, g =ᵐ[volume.restrict (Icc 0 1)] f ∧ ContinuousOn g (Icc 0 1) :=
  ⟨Set.indicator (Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)),
    memSlobodeckijOn_step_unit hs0 hs1, not_exists_continuousOn_ae_eq_step_unit⟩

end Witnesses

end MeasureTheory

end
