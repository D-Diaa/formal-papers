module

public import PaperLib.Probability.MarkovChain.CheegerMixing
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Total-Variation vs. Chi-Squared Bounds and Poincaré Variance Decay

This module bridges Pearson $\chi^2$-divergence (`InformationTheory.chiSqDiv`) and normalized
total variation (`ProbabilityTheory.probTvDist`), establishes finite-state representations and
uniform minimum-mass bounds for $\chi^2$-divergence, and proves exponential $\chi^2$ and
total-variation mixing bounds for reversible lazy Markov chains satisfying a Poincaré inequality.

## Main declarations

- `InformationTheory.four_mul_probTvDist_sq_le_chiSqDiv`,
  `InformationTheory.four_mul_probTvDist_sq_le_toReal_chiSqDiv`,
  `InformationTheory.chiSqDiv_ne_top_of_ac_of_finite`,
  `InformationTheory.four_mul_probTvDist_sq_le_toReal_chiSqDiv_of_ac`: Cauchy–Schwarz comparison
  $4\,d_{\mathrm{TV}}(\mu, \pi)^2 \le \chi^2(\mu \,\|\, \pi)$ on general measurable spaces and in
  real form.
- `InformationTheory.chiSqDiv_ne_top_of_forall_pos`,
  `InformationTheory.toReal_chiSqDiv_eq_stationaryVar_of_eqOn`,
  `InformationTheory.toReal_chiSqDiv_eq_stationaryVar`,
  `InformationTheory.chiSqDiv_eq_sum_sq_div_sub_one_of_ac`,
  `InformationTheory.chiSqDiv_eq_sum_sq_div_sub_one_of_finite`,
  `InformationTheory.chiSqDiv_eq_ofReal_sum_sq_div_sub_one_of_finite`,
  `InformationTheory.chiSqDiv_le_inv_min_sub_one`,
  `InformationTheory.chiSqDiv_le_inv_min_sq_sub_one`,
  `InformationTheory.chiSqDiv_le_inv_min_sq`: finite-state formulas identifying
  $\chi^2(\mu \,\|\, \pi)$ with $\mathrm{Var}_\pi(\mathrm{d}\mu/\mathrm{d}\pi)$ and
  $\sum_x \mu(\{x\})^2 / \pi(\{x\}) - 1$, plus minimum-mass upper bounds.
- `ProbabilityTheory.Kernel.IsReversible.measureReal_iterate_eq_mul_markovStepOp`,
  `ProbabilityTheory.Kernel.IsReversible.toReal_chiSqDiv_iterate_eq_stationaryVar`: propagation of
  density ratios under reversible kernels via `ProbabilityTheory.markovStepOp`.
- `ProbabilityTheory.Kernel.IsReversible.toReal_chiSqDiv_iterate_stdLazyKernel_le`,
  `ProbabilityTheory.Kernel.IsReversible.toReal_chiSqDiv_iterate_stdLazyKernel_le_pow`,
  `ProbabilityTheory.Kernel.IsReversible.chiSqDiv_iterate_stdLazyKernel_le`,
  `ProbabilityTheory.Kernel.IsReversible.chiSqDiv_iterate_stdLazyKernel_le_pow`,
  `ProbabilityTheory.Kernel.IsReversible.probTvDist_iterate_stdLazyKernel_le`: exponential
  $\chi^2$-divergence and total-variation decay under a Poincaré constant $\lambda$ for
  $\kappa_{\mathrm{lazy}}$, together with full-support (`*_of_pos`) and minimum-mass
  (`*_sqrt_inv_min_sub_one`, `*_sqrt_inv_min`, `*_of_min_measure`, `*_inv_min`) corollaries.
- `ProbabilityTheory.Kernel.isPoincareConstant_cycleKernel_two_two`,
  `ProbabilityTheory.Kernel.chiSqDiv_iterate_stdLazyKernel_cycleKernel_two_sharp`:
  explicit evaluations and sharpness on `TauCeti.Probability.cycleKernel 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory

private lemma ac_of_forall_pos {S : Type*} [MeasurableSpace S] {μ π : Measure S}
    (hπ : ∀ x : S, 0 < π.real {x}) : μ ≪ π :=
  TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun x hx ↦
    (hπ x).ne' (by simp [Measure.real_def, hx])

namespace InformationTheory

section TVAndChiSq

variable {α : Type*} [MeasurableSpace α]

private lemma sq_integral_le_integral_sq {ρ : Measure α} [IsProbabilityMeasure ρ] {g : α → ℝ}
    (hg : Integrable g ρ) (hg2 : Integrable (fun x ↦ g x ^ 2) ρ) :
    (∫ x, g x ∂ρ) ^ 2 ≤ ∫ x, g x ^ 2 ∂ρ := by
  set m := ∫ x, g x ∂ρ
  have hexp : (fun x ↦ (g x - m) ^ 2) = fun x ↦ g x ^ 2 - 2 * m * g x + m ^ 2 := by
    ext x; ring
  have hnn : 0 ≤ ∫ x, (g x - m) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun x ↦ g x ^ 2 - 2 * m * g x) ρ := hg2.sub (hg.const_mul (2 * m))
  rw [hexp, integral_add h1 (integrable_const (m ^ 2)), integral_sub hg2 (hg.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul] at hnn
  linarith

/-- Cauchy–Schwarz comparison between normalized total variation and Pearson $\chi^2$-divergence
in $\mathbb{R}_{\ge 0}^\infty$:
$4\,\mathrm{d}_{\mathrm{TV}}(\mu, \pi)^2 \le \chi^2(\mu \,\|\, \pi)$. -/
theorem four_mul_probTvDist_sq_le_chiSqDiv {μ π : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] :
    (4 : ℝ≥0∞) * ENNReal.ofReal (ProbabilityTheory.probTvDist μ π) ^ 2 ≤ chiSqDiv μ π := by
  by_cases hfin : chiSqDiv μ π = ∞
  · rw [hfin]; exact le_top
  · have hμν : μ ≪ π := by by_contra hnac; exact hfin (chiSqDiv_of_not_ac hnac)
    set r : α → ℝ := fun x ↦ (μ.rnDeriv π x).toReal
    have hχ_eq : chiSqDiv μ π = ∫⁻ x, ENNReal.ofReal ((r x - 1) ^ 2) ∂π := chiSqDiv_of_ac hμν
    have hsq_int : Integrable (fun x ↦ (r x - 1) ^ 2) π := by
      refine (lintegral_ofReal_ne_top_iff_integrable
        (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun _ ↦ sq_nonneg _)).mp ?_
      rwa [← hχ_eq]
    have hχ_ofReal : chiSqDiv μ π = ENNReal.ofReal (∫ x, (r x - 1) ^ 2 ∂π) := by
      rw [hχ_eq, ← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have htv_eq : tvDist μ π = ∫ x, |r x - 1| ∂π := by
      rw [tvDist_eq_integral_abs_rnDeriv_of_ac hμν]
      exact integral_congr_ae (ae_of_all _ fun x ↦ abs_sub_comm 1 (r x))
    have habs_int : Integrable (fun x ↦ |r x - 1|) π :=
      (Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).abs
    have hjensen : tvDist μ π ^ 2 ≤ ∫ x, (r x - 1) ^ 2 ∂π := by
      rw [htv_eq]
      simpa only [sq_abs] using sq_integral_le_integral_sq habs_int
        (by simpa only [sq_abs] using hsq_int)
    have hprob : 4 * ProbabilityTheory.probTvDist μ π ^ 2 = tvDist μ π ^ 2 := by
      rw [ProbabilityTheory.probTvDist_def]; ring
    have hcast : (4 : ℝ≥0∞) * ENNReal.ofReal (ProbabilityTheory.probTvDist μ π) ^ 2 =
        ENNReal.ofReal (4 * ProbabilityTheory.probTvDist μ π ^ 2) := by
      rw [← ENNReal.ofReal_pow (ProbabilityTheory.probTvDist_nonneg μ π),
        ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    rw [hcast, hprob, hχ_ofReal]
    exact ENNReal.ofReal_le_ofReal hjensen

/-- Real-valued comparison $4\,\mathrm{d}_{\mathrm{TV}}(\mu, \pi)^2 \le
(\chi^2(\mu \,\|\, \pi))_{\mathbb{R}}$ whenever $\chi^2(\mu \,\|\, \pi) < \infty$. -/
theorem four_mul_probTvDist_sq_le_toReal_chiSqDiv {μ π : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hfin : chiSqDiv μ π ≠ ∞) :
    4 * ProbabilityTheory.probTvDist μ π ^ 2 ≤ (chiSqDiv μ π).toReal := by
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (ProbabilityTheory.probTvDist_nonneg μ π)]
  exact four_mul_probTvDist_sq_le_chiSqDiv

/-- On a finite measurable space, $\chi^2(\mu \,\|\, \pi) < \infty$ whenever $\mu \ll \pi$ and
$\pi$ is a finite measure. -/
theorem chiSqDiv_ne_top_of_ac_of_finite [Finite α] {μ π : Measure α} [IsFiniteMeasure π]
    (hac : μ ≪ π) : chiSqDiv μ π ≠ ∞ := by
  cases nonempty_fintype α
  rw [chiSqDiv_of_ac hac]
  let f : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (((μ.rnDeriv π x).toReal - 1) ^ 2)
  let M : ℝ≥0∞ := Finset.univ.sup f
  have hM_lt : M < ∞ := (Finset.sup_lt_iff (by simp)).mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have hle : ∫⁻ x, f x ∂π ≤ M * π Set.univ := by
    simpa only [lintegral_const] using lintegral_mono fun x ↦ Finset.le_sup (f := f)
      (Finset.mem_univ x)
  exact ne_top_of_le_ne_top (ENNReal.mul_lt_top hM_lt (measure_lt_top π Set.univ)).ne hle

/-- On a finite measurable space, $\mu \ll \pi$ yields
$4\,\mathrm{d}_{\mathrm{TV}}(\mu, \pi)^2 \le (\chi^2(\mu \,\|\, \pi))_{\mathbb{R}}$. -/
theorem four_mul_probTvDist_sq_le_toReal_chiSqDiv_of_ac [Finite α] {μ π : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hac : μ ≪ π) :
    4 * ProbabilityTheory.probTvDist μ π ^ 2 ≤ (chiSqDiv μ π).toReal :=
  four_mul_probTvDist_sq_le_toReal_chiSqDiv (chiSqDiv_ne_top_of_ac_of_finite hac)

end TVAndChiSq

section FiniteChiSq

/-- On a finite discrete space, a finite measure $\pi$ positive on every singleton gives
$\chi^2(\mu \,\|\, \pi) < \infty$ for every measure $\mu$. -/
theorem chiSqDiv_ne_top_of_forall_pos {S : Type*} [Finite S] [MeasurableSpace S]
    {μ π : Measure S} [IsFiniteMeasure π] (hπ : ∀ x : S, 0 < π.real {x}) :
    chiSqDiv μ π ≠ ∞ :=
  chiSqDiv_ne_top_of_ac_of_finite (ac_of_forall_pos hπ)

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- On a finite discrete space, when $\mu \ll \pi$ and $f$ agrees with
$x \mapsto \mu_{\mathbb{R}}(\{x\}) / \pi_{\mathbb{R}}(\{x\})$ on the support of $\pi$,
$(\chi^2(\mu \,\|\, \pi))_{\mathbb{R}} = \mathrm{Var}_\pi(f)$. -/
theorem toReal_chiSqDiv_eq_stationaryVar_of_eqOn {μ π : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hac : μ ≪ π) {f : S → ℝ}
    (hf : ∀ x : S, π.real {x} ≠ 0 → f x = μ.real {x} / π.real {x}) :
    (chiSqDiv μ π).toReal = ProbabilityTheory.Kernel.stationaryVar π f := by
  have hχ : (chiSqDiv μ π).toReal =
      ∑ x : S, π.real {x} * ((μ.rnDeriv π x).toReal - 1) ^ 2 := by
    rw [chiSqDiv_of_ac hac, lintegral_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), Measure.real_def, mul_comm]
    · intro x _
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top π {x})
  have hmean : ProbabilityTheory.Kernel.stationaryMean π f = 1 := by
    rw [ProbabilityTheory.Kernel.stationaryMean_def]
    calc ∑ x : S, π.real {x} * f x
        = ∑ x : S, μ.real {x} := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : π.real {x} = 0
          · have hπ0 : π {x} = 0 :=
              ((ENNReal.toReal_eq_zero_iff _).mp hx).resolve_right (measure_ne_top π {x})
            have hμ0 : μ.real {x} = 0 := by simp [Measure.real_def, hac hπ0]
            rw [hx, zero_mul, hμ0]
          · rw [hf x hx, mul_div_cancel₀ _ hx]
      _ = 1 := by
          rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  rw [ProbabilityTheory.Kernel.stationaryVar_def, hmean, hχ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : π.real {x} = 0
  · simp [hx]
  · have hπ0 : π {x} ≠ 0 := fun h0 ↦ hx (by simp [Measure.real_def, h0])
    have hrn : (μ.rnDeriv π x).toReal = f x := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hπ0 (measure_ne_top π {x}), ENNReal.toReal_div,
        ← Measure.real_def, ← Measure.real_def, hf x hx]
    rw [hrn]

/-- On a finite discrete space, $\mu \ll \pi$ implies
$(\chi^2(\mu \,\|\, \pi))_{\mathbb{R}} =
\mathrm{Var}_\pi\bigl(x \mapsto \mu_{\mathbb{R}}(\{x\}) / \pi_{\mathbb{R}}(\{x\})\bigr)$. -/
theorem toReal_chiSqDiv_eq_stationaryVar {μ π : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hac : μ ≪ π) :
    (chiSqDiv μ π).toReal =
      ProbabilityTheory.Kernel.stationaryVar π (fun x ↦ μ.real {x} / π.real {x}) :=
  toReal_chiSqDiv_eq_stationaryVar_of_eqOn hac (fun _ _ ↦ rfl)

/-- On a finite discrete space, $\mu \ll \pi$ implies
$(\chi^2(\mu \,\|\, \pi))_{\mathbb{R}} =
\sum_{x \in S} \mu_{\mathbb{R}}(\{x\})^2 / \pi_{\mathbb{R}}(\{x\}) - 1$. -/
theorem chiSqDiv_eq_sum_sq_div_sub_one_of_ac {μ π : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hac : μ ≪ π) :
    (chiSqDiv μ π).toReal = (∑ x : S, μ.real {x} ^ 2 / π.real {x}) - 1 := by
  let f : S → ℝ := fun x ↦ μ.real {x} / π.real {x}
  have hmean : ProbabilityTheory.Kernel.stationaryMean π f = 1 := by
    rw [ProbabilityTheory.Kernel.stationaryMean_def]
    calc ∑ x : S, π.real {x} * f x
        = ∑ x : S, μ.real {x} := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : π.real {x} = 0
          · have hπ0 : π {x} = 0 :=
              ((ENNReal.toReal_eq_zero_iff _).mp hx).resolve_right (measure_ne_top π {x})
            have hμ0 : μ.real {x} = 0 := by simp [Measure.real_def, hac hπ0]
            rw [hx, zero_mul, hμ0]
          · simp [f, mul_div_cancel₀ _ hx]
      _ = 1 := by
          rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hinner : ProbabilityTheory.Kernel.stationaryInner π f f =
      ∑ x : S, μ.real {x} ^ 2 / π.real {x} := by
    rw [ProbabilityTheory.Kernel.stationaryInner_self_eq_sum_sq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : π.real {x} = 0
    · have hπ0 : π {x} = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hx).resolve_right (measure_ne_top π {x})
      have hμ0 : μ.real {x} = 0 := by simp [Measure.real_def, hac hπ0]
      simp [hx, hμ0]
    · simp only [f]; field_simp [hx]
  rw [toReal_chiSqDiv_eq_stationaryVar hac, ProbabilityTheory.Kernel.stationaryVar_eq_sub_sq_mean,
    hinner, hmean, one_pow]

/-- Finite-state closed form $(\chi^2(\mu \,\|\, \pi))_{\mathbb{R}} =
\sum_{x \in S} \mu_{\mathbb{R}}(\{x\})^2 / \pi_{\mathbb{R}}(\{x\}) - 1$ when
$\pi_{\mathbb{R}}(\{x\}) > 0$ for all $x \in S$. -/
theorem chiSqDiv_eq_sum_sq_div_sub_one_of_finite {μ π : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hπ : ∀ x : S, 0 < π.real {x}) :
    (chiSqDiv μ π).toReal = (∑ x : S, μ.real {x} ^ 2 / π.real {x}) - 1 :=
  chiSqDiv_eq_sum_sq_div_sub_one_of_ac (ac_of_forall_pos hπ)

/-- Extended-nonnegative finite-state closed form $\chi^2(\mu \,\|\, \pi) =
\mathrm{ofReal}\bigl(\sum_{x \in S} \mu_{\mathbb{R}}(\{x\})^2 / \pi_{\mathbb{R}}(\{x\}) - 1\bigr)$
under full support $\pi_{\mathbb{R}}(\{x\}) > 0$. -/
theorem chiSqDiv_eq_ofReal_sum_sq_div_sub_one_of_finite {μ π : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hπ : ∀ x : S, 0 < π.real {x}) :
    chiSqDiv μ π = ENNReal.ofReal ((∑ x : S, μ.real {x} ^ 2 / π.real {x}) - 1) := by
  rw [← chiSqDiv_eq_sum_sq_div_sub_one_of_finite hπ,
    ENNReal.ofReal_toReal (chiSqDiv_ne_top_of_forall_pos hπ)]

end FiniteChiSq

section FiniteChiSqBounds

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Sharp minimum-mass upper bound $(\chi^2(\mu \,\|\, \pi))_{\mathbb{R}} \le c^{-1} - 1$ when
$0 < c \le \pi_{\mathbb{R}}(\{x\})$ for all $x \in S$. -/
theorem chiSqDiv_le_inv_min_sub_one {μ π : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] {c : ℝ}
    (hc : 0 < c) (hπ : ∀ x : S, c ≤ π.real {x}) :
    (chiSqDiv μ π).toReal ≤ c⁻¹ - 1 := by
  cases nonempty_fintype S
  have hpos : ∀ x : S, 0 < π.real {x} := fun x ↦ hc.trans_le (hπ x)
  rw [chiSqDiv_eq_sum_sq_div_sub_one_of_finite hpos]
  have hterm : ∀ x : S, μ.real {x} ^ 2 / π.real {x} ≤ c⁻¹ * μ.real {x} := fun x ↦ by
    have hμ_le : μ.real {x} ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (Set.subset_univ {x}) (μ := μ)
    have hsq_le : μ.real {x} ^ 2 ≤ μ.real {x} := by
      nlinarith [measureReal_nonneg (μ := μ) (s := {x})]
    have hdiv : μ.real {x} ^ 2 / π.real {x} ≤ μ.real {x} / c :=
      div_le_div₀ (measureReal_nonneg (μ := μ) (s := {x})) hsq_le hc (hπ x)
    exact hdiv.trans_eq (by rw [div_eq_inv_mul])
  have hsum : ∑ x : S, μ.real {x} ^ 2 / π.real {x} ≤ c⁻¹ := by
    calc ∑ x : S, μ.real {x} ^ 2 / π.real {x}
        ≤ ∑ x : S, c⁻¹ * μ.real {x} := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = c⁻¹ * ∑ x : S, μ.real {x} := (Finset.mul_sum _ _ _).symm
      _ = c⁻¹ := by
        rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ, mul_one]
  linarith

/-- Minimum-mass upper bound $(\chi^2(\mu \,\|\, \pi))_{\mathbb{R}} \le c^{-2} - 1$ when
$0 < c \le \pi_{\mathbb{R}}(\{x\})$ for all $x \in S$. -/
theorem chiSqDiv_le_inv_min_sq_sub_one {μ π : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] {c : ℝ}
    (hc : 0 < c) (hπ : ∀ x : S, c ≤ π.real {x}) :
    (chiSqDiv μ π).toReal ≤ c⁻¹ ^ 2 - 1 := by
  cases nonempty_fintype S
  have hne : (Finset.univ : Finset S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = ∑ x : S, π.real {x} := by
            rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
        _ = 0 := by rw [hemp, Finset.sum_empty]
    norm_num at h1
  obtain ⟨x₀, _⟩ := hne
  have hc1 : c ≤ 1 := (hπ x₀).trans
    (by simpa only [probReal_univ] using measureReal_mono (Set.subset_univ {x₀}) (μ := π))
  have h1c : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hc1
  have hcinv : c⁻¹ ≤ c⁻¹ ^ 2 := by nlinarith
  linarith [chiSqDiv_le_inv_min_sub_one (μ := μ) hc hπ]

/-- Minimum-mass upper bound $(\chi^2(\mu \,\|\, \pi))_{\mathbb{R}} \le c^{-2}$ when
$0 < c \le \pi_{\mathbb{R}}(\{x\})$ for all $x \in S$. -/
theorem chiSqDiv_le_inv_min_sq {μ π : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] {c : ℝ}
    (hc : 0 < c) (hπ : ∀ x : S, c ≤ π.real {x}) :
    (chiSqDiv μ π).toReal ≤ c⁻¹ ^ 2 := by
  linarith [chiSqDiv_le_inv_min_sq_sub_one (μ := μ) hc hπ]

end FiniteChiSqBounds

end InformationTheory

namespace ProbabilityTheory.Kernel

section ChiSqDecay

private lemma stationaryMean_congr_measureReal {S : Type*} [Fintype S] [MeasurableSpace S]
    {π : Measure S} {f g : S → ℝ} (h : ∀ x : S, π.real {x} ≠ 0 → f x = g x) :
    stationaryMean π f = stationaryMean π g := by
  rw [stationaryMean_def, stationaryMean_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : π.real {x} = 0
  · simp [hx]
  · rw [h x hx]

private lemma stationaryVar_congr_measureReal {S : Type*} [Fintype S] [MeasurableSpace S]
    {π : Measure S} {f g : S → ℝ} (h : ∀ x : S, π.real {x} ≠ 0 → f x = g x) :
    stationaryVar π f = stationaryVar π g := by
  rw [stationaryVar_def, stationaryVar_def, stationaryMean_congr_measureReal h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : π.real {x} = 0
  · simp [hx]
  · rw [h x hx]

private lemma comp_measureReal_singleton {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsFiniteKernel κ]
    (ν : Measure S) [IsFiniteMeasure ν] (y : S) :
    (κ ∘ₘ ν).real {y} = ∑ x : S, ν.real {x} * (κ x).real {y} := by
  rw [Measure.real_def, Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable,
    lintegral_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul, Measure.real_def, Measure.real_def, mul_comm]
  · intro x _
    exact ENNReal.mul_ne_top (measure_ne_top (κ x) {y}) (measure_ne_top ν {x})

/-- Under $\pi$-reversibility of a finite kernel $\kappa$, the density ratio of
$(\kappa^t) \circₘ \mu_0$ with respect to $\pi$ evolves via the $t$-fold iterate of
`ProbabilityTheory.markovStepOp κ`. -/
theorem IsReversible.measureReal_iterate_eq_mul_markovStepOp {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {κ : Kernel S S} [IsFiniteKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hrev : κ.IsReversible π)
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] (hac : μ₀ ≪ π) (t : ℕ) (x : S) :
    ((κ ^ t : Kernel S S) ∘ₘ μ₀).real {x} =
      π.real {x} * (markovStepOp κ)^[t] (fun y ↦ μ₀.real {y} / π.real {y}) x := by
  cases nonempty_fintype S
  induction t generalizing x with
  | zero =>
    rw [pow_zero, one_def, Measure.id_comp, Function.iterate_zero_apply]
    by_cases hx : π.real {x} = 0
    · have hπ0 : π {x} = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hx).resolve_right (measure_ne_top π {x})
      have hμ0 : μ₀.real {x} = 0 := by simp [Measure.real_def, hac hπ0]
      rw [hx, zero_mul, hμ0]
    · rw [mul_div_cancel₀ _ hx]
  | succ k ih =>
    have hpow : (κ ^ (k + 1) : Kernel S S) ∘ₘ μ₀ = κ ∘ₘ ((κ ^ k : Kernel S S) ∘ₘ μ₀) := by
      rw [Nat.add_comm k 1, pow_add, pow_one, Measure.comp_assoc]
    rw [hpow, comp_measureReal_singleton, Function.iterate_succ_apply', markovStepOp_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hrev_yx : π.real {y} * (κ y).real {x} = π.real {x} * (κ x).real {y} := by
      simpa only [Measure.real_def, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal (isReversible_iff_singleton.mp hrev y x)
    rw [ih y]
    linear_combination ((markovStepOp κ)^[k] (fun z ↦ μ₀.real {z} / π.real {z}) y) * hrev_yx

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Identification of $(\chi^2(\kappa^t \circₘ \mu_0 \,\|\, \pi))_{\mathbb{R}}$ with
$\mathrm{Var}_\pi\bigl(P_\kappa^t (\mathrm{d}\mu_0 / \mathrm{d}\pi)\bigr)$ for a $\pi$-reversible
Markov kernel $\kappa$ and $\mu_0 \ll \pi$. -/
theorem IsReversible.toReal_chiSqDiv_iterate_eq_stationaryVar {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] (hac : μ₀ ≪ π) (t : ℕ) :
    (InformationTheory.chiSqDiv ((κ ^ t : Kernel S S) ∘ₘ μ₀) π).toReal =
      stationaryVar π ((markovStepOp κ)^[t] (fun y ↦ μ₀.real {y} / π.real {y})) := by
  have hac_t : (κ ^ t : Kernel S S) ∘ₘ μ₀ ≪ π :=
    (Measure.AbsolutelyContinuous.comp_right hac (κ ^ t)).trans
      (by rw [hrev.invariant.pow_comp t])
  rw [InformationTheory.toReal_chiSqDiv_eq_stationaryVar hac_t]
  refine stationaryVar_congr_measureReal fun x hx ↦ ?_
  rw [hrev.measureReal_iterate_eq_mul_markovStepOp hac t x, mul_div_cancel_left₀ _ hx]

/-- Exponential $\chi^2$-divergence decay under a Poincaré inequality for
$\kappa_{\mathrm{lazy}}$: $(\chi^2(\kappa_{\mathrm{lazy}}^t \circₘ \mu_0 \,\|\, \pi))_{\mathbb{R}}
\le (1 - \lambda / 2)^{2t}\,(\chi^2(\mu_0 \,\|\, \pi))_{\mathbb{R}}$. -/
theorem IsReversible.toReal_chiSqDiv_iterate_stdLazyKernel_le {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) {lam : ℝ}
    (hPoin : κ.IsPoincareConstant π lam) {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    (hac : μ₀ ≪ π) (t : ℕ) :
    (InformationTheory.chiSqDiv ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π).toReal ≤
      (1 - lam / 2) ^ (2 * t) * (InformationTheory.chiSqDiv μ₀ π).toReal := by
  rw [hrev.stdLazyKernel.toReal_chiSqDiv_iterate_eq_stationaryVar hac t,
    InformationTheory.toReal_chiSqDiv_eq_stationaryVar hac]
  let f : S → ℝ := fun y ↦ μ₀.real {y} / π.real {y}
  by_cases hex : ∃ g : S → ℝ, 0 < stationaryVar π g
  · have hle_gap : lam ≤ κ.spectralGap π :=
      (hrev.invariant.le_spectralGap_iff_isPoincareConstant hex lam).mpr hPoin
    have hlazy_gap : κ.stdLazyKernel.spectralGap π = (1 / 2) * κ.spectralGap π :=
      hrev.invariant.spectralGap_stdLazyKernel_of_exists_stationaryVar_pos hex
    have hrate_nonneg : 0 ≤ 1 - κ.stdLazyKernel.spectralGap π := by
      linarith [hrev.invariant.spectralGap_stdLazyKernel_mem_Icc.2]
    have hrate_le : 1 - κ.stdLazyKernel.spectralGap π ≤ 1 - lam / 2 := by linarith
    exact (hrev.stationaryVar_iterate_stdLazyKernel_le f t).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrate_nonneg hrate_le (2 * t))
        (stationaryVar_nonneg π f))
  · push Not at hex
    have h0 : ∀ g : S → ℝ, stationaryVar π g = 0 := fun g ↦
      le_antisymm (hex g) (stationaryVar_nonneg π g)
    rw [h0, h0, mul_zero]

/-- Linear-exponent Poincaré $\chi^2$-divergence decay for $\kappa_{\mathrm{lazy}}$:
$(\chi^2(\kappa_{\mathrm{lazy}}^t \circₘ \mu_0 \,\|\, \pi))_{\mathbb{R}} \le
(1 - \lambda / 2)^t\,(\chi^2(\mu_0 \,\|\, \pi))_{\mathbb{R}}$ for $\lambda \in [0, 2]$. -/
theorem IsReversible.toReal_chiSqDiv_iterate_stdLazyKernel_le_pow
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {lam : ℝ} (hPoin : κ.IsPoincareConstant π lam)
    (hlam₀ : 0 ≤ lam) (hlam₂ : lam ≤ 2) {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    (hac : μ₀ ≪ π) (t : ℕ) :
    (InformationTheory.chiSqDiv ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π).toReal ≤
      (1 - lam / 2) ^ t * (InformationTheory.chiSqDiv μ₀ π).toReal := by
  have h0 : 0 ≤ 1 - lam / 2 := by linarith
  have h1 : 1 - lam / 2 ≤ 1 := by linarith
  exact (hrev.toReal_chiSqDiv_iterate_stdLazyKernel_le hPoin hac t).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (by omega : t ≤ 2 * t))
      ENNReal.toReal_nonneg)

private lemma pow_two_mul_nonneg (r : ℝ) (t : ℕ) : 0 ≤ r ^ (2 * t) := by
  rw [_root_.pow_mul]
  exact pow_nonneg (sq_nonneg r) t

/-- Extended-nonnegative Poincaré $\chi^2$-divergence decay for $\kappa_{\mathrm{lazy}}$:
$\chi^2(\kappa_{\mathrm{lazy}}^t \circₘ \mu_0 \,\|\, \pi) \le
\mathrm{ofReal}\bigl((1 - \lambda / 2)^{2t}\bigr)\,\chi^2(\mu_0 \,\|\, \pi)$. -/
theorem IsReversible.chiSqDiv_iterate_stdLazyKernel_le {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) {lam : ℝ}
    (hPoin : κ.IsPoincareConstant π lam) {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    (hac : μ₀ ≪ π) (t : ℕ) :
    InformationTheory.chiSqDiv ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≤
      ENNReal.ofReal ((1 - lam / 2) ^ (2 * t)) * InformationTheory.chiSqDiv μ₀ π := by
  have hac_t : (κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀ ≪ π :=
    (Measure.AbsolutelyContinuous.comp_right hac (κ.stdLazyKernel ^ t)).trans
      (by rw [hrev.invariant.stdLazyKernel.pow_comp t])
  have hfin_t : InformationTheory.chiSqDiv ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≠ ∞ :=
    InformationTheory.chiSqDiv_ne_top_of_ac_of_finite hac_t
  have hfin_0 : InformationTheory.chiSqDiv μ₀ π ≠ ∞ :=
    InformationTheory.chiSqDiv_ne_top_of_ac_of_finite hac
  rw [← ENNReal.ofReal_toReal hfin_t, ← ENNReal.ofReal_toReal hfin_0,
    ← ENNReal.ofReal_mul (pow_two_mul_nonneg (1 - lam / 2) t)]
  exact ENNReal.ofReal_le_ofReal (hrev.toReal_chiSqDiv_iterate_stdLazyKernel_le hPoin hac t)

/-- Extended-nonnegative linear-exponent Poincaré $\chi^2$-divergence decay for
$\kappa_{\mathrm{lazy}}$ and $\lambda \in [0, 2]$. -/
theorem IsReversible.chiSqDiv_iterate_stdLazyKernel_le_pow {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) {lam : ℝ}
    (hPoin : κ.IsPoincareConstant π lam) (hlam₀ : 0 ≤ lam) (hlam₂ : lam ≤ 2)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] (hac : μ₀ ≪ π) (t : ℕ) :
    InformationTheory.chiSqDiv ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≤
      ENNReal.ofReal ((1 - lam / 2) ^ t) * InformationTheory.chiSqDiv μ₀ π := by
  have hac_t : (κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀ ≪ π :=
    (Measure.AbsolutelyContinuous.comp_right hac (κ.stdLazyKernel ^ t)).trans
      (by rw [hrev.invariant.stdLazyKernel.pow_comp t])
  have hfin_t : InformationTheory.chiSqDiv ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≠ ∞ :=
    InformationTheory.chiSqDiv_ne_top_of_ac_of_finite hac_t
  have hfin_0 : InformationTheory.chiSqDiv μ₀ π ≠ ∞ :=
    InformationTheory.chiSqDiv_ne_top_of_ac_of_finite hac
  rw [← ENNReal.ofReal_toReal hfin_t, ← ENNReal.ofReal_toReal hfin_0,
    ← ENNReal.ofReal_mul (pow_nonneg (by linarith) t)]
  exact ENNReal.ofReal_le_ofReal
    (hrev.toReal_chiSqDiv_iterate_stdLazyKernel_le_pow hPoin hlam₀ hlam₂ hac t)

/-- Poincaré total-variation mixing bound via $\chi^2$-divergence for $\lambda \le 2$:
$\mathrm{d}_{\mathrm{TV}}(\kappa_{\mathrm{lazy}}^t \circₘ \mu_0, \pi) \le
\frac{1}{2}\,(1 - \lambda / 2)^t\,\sqrt{(\chi^2(\mu_0 \,\|\, \pi))_{\mathbb{R}}}$. -/
theorem IsReversible.probTvDist_iterate_stdLazyKernel_le {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) {lam : ℝ}
    (hPoin : κ.IsPoincareConstant π lam) (hlam₂ : lam ≤ 2) {μ₀ : Measure S}
    [IsProbabilityMeasure μ₀] (hac : μ₀ ≪ π) (t : ℕ) :
    probTvDist ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≤
      (1 / 2) * (1 - lam / 2) ^ t * Real.sqrt ((InformationTheory.chiSqDiv μ₀ π).toReal) := by
  have hac_t : (κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀ ≪ π :=
    (Measure.AbsolutelyContinuous.comp_right hac (κ.stdLazyKernel ^ t)).trans
      (by rw [hrev.invariant.stdLazyKernel.pow_comp t])
  have htv := InformationTheory.four_mul_probTvDist_sq_le_toReal_chiSqDiv_of_ac hac_t
  have hχ := hrev.toReal_chiSqDiv_iterate_stdLazyKernel_le hPoin hac t
  have hsq : probTvDist ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ^ 2 ≤
      ((1 / 2) * (1 - lam / 2) ^ t *
        Real.sqrt ((InformationTheory.chiSqDiv μ₀ π).toReal)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, ← _root_.pow_mul, mul_comm t 2]
    linarith
  exact le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) t)) (Real.sqrt_nonneg _))

/-- Full-support convenience variant of `IsReversible.toReal_chiSqDiv_iterate_stdLazyKernel_le`
without an explicit `μ₀ ≪ π` assumption. -/
theorem IsReversible.toReal_chiSqDiv_iterate_stdLazyKernel_le_of_pos
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (hsupp : ∀ x : S, 0 < π.real {x}) {lam : ℝ}
    (hPoin : κ.IsPoincareConstant π lam) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (t : ℕ) :
    (InformationTheory.chiSqDiv ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π).toReal ≤
      (1 - lam / 2) ^ (2 * t) * (InformationTheory.chiSqDiv μ₀ π).toReal :=
  hrev.toReal_chiSqDiv_iterate_stdLazyKernel_le hPoin (ac_of_forall_pos hsupp) t

/-- Full-support convenience variant of
`IsReversible.toReal_chiSqDiv_iterate_stdLazyKernel_le_pow` without an explicit `μ₀ ≪ π`
assumption. -/
theorem IsReversible.toReal_chiSqDiv_iterate_stdLazyKernel_le_pow_of_pos
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (hsupp : ∀ x : S, 0 < π.real {x}) {lam : ℝ}
    (hPoin : κ.IsPoincareConstant π lam) (hlam₀ : 0 ≤ lam) (hlam₂ : lam ≤ 2)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (t : ℕ) :
    (InformationTheory.chiSqDiv ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π).toReal ≤
      (1 - lam / 2) ^ t * (InformationTheory.chiSqDiv μ₀ π).toReal :=
  hrev.toReal_chiSqDiv_iterate_stdLazyKernel_le_pow hPoin hlam₀ hlam₂ (ac_of_forall_pos hsupp) t

/-- Full-support convenience variant of `IsReversible.chiSqDiv_iterate_stdLazyKernel_le`
in $\mathbb{R}_{\ge 0}^\infty$ without an explicit `μ₀ ≪ π` assumption. -/
theorem IsReversible.chiSqDiv_iterate_stdLazyKernel_le_of_pos
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (hsupp : ∀ x : S, 0 < π.real {x}) {lam : ℝ}
    (hPoin : κ.IsPoincareConstant π lam) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (t : ℕ) :
    InformationTheory.chiSqDiv ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≤
      ENNReal.ofReal ((1 - lam / 2) ^ (2 * t)) * InformationTheory.chiSqDiv μ₀ π :=
  hrev.chiSqDiv_iterate_stdLazyKernel_le hPoin (ac_of_forall_pos hsupp) t

/-- Full-support convenience variant of `IsReversible.probTvDist_iterate_stdLazyKernel_le`
without an explicit `μ₀ ≪ π` assumption. -/
theorem IsReversible.probTvDist_iterate_stdLazyKernel_le_of_pos
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (hsupp : ∀ x : S, 0 < π.real {x}) {lam : ℝ}
    (hPoin : κ.IsPoincareConstant π lam) (hlam₂ : lam ≤ 2)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (t : ℕ) :
    probTvDist ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≤
      (1 / 2) * (1 - lam / 2) ^ t * Real.sqrt ((InformationTheory.chiSqDiv μ₀ π).toReal) :=
  hrev.probTvDist_iterate_stdLazyKernel_le hPoin hlam₂ (ac_of_forall_pos hsupp) t

/-- Sharp minimum-mass Poincaré total-variation mixing bound: when
$0 < c \le \pi_{\mathbb{R}}(\{x\})$ for all $x \in S$ and $\lambda \le 2$,
$\mathrm{d}_{\mathrm{TV}}(\kappa_{\mathrm{lazy}}^t \circₘ \mu_0, \pi) \le
\frac{1}{2}\,(1 - \lambda / 2)^t\,\sqrt{c^{-1} - 1}$. -/
theorem IsReversible.probTvDist_iterate_stdLazyKernel_le_sqrt_inv_min_sub_one
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {c : ℝ} (hc : 0 < c) (hπ : ∀ x : S, c ≤ π.real {x})
    {lam : ℝ} (hPoin : κ.IsPoincareConstant π lam) (hlam₂ : lam ≤ 2)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (t : ℕ) :
    probTvDist ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≤
      (1 / 2) * (1 - lam / 2) ^ t * Real.sqrt (c⁻¹ - 1) := by
  have hsupp : ∀ x : S, 0 < π.real {x} := fun x ↦ hc.trans_le (hπ x)
  have htv := hrev.probTvDist_iterate_stdLazyKernel_le_of_pos hsupp hPoin hlam₂ μ₀ t
  have hsqrt : Real.sqrt ((InformationTheory.chiSqDiv μ₀ π).toReal) ≤ Real.sqrt (c⁻¹ - 1) :=
    Real.sqrt_le_sqrt (InformationTheory.chiSqDiv_le_inv_min_sub_one hc hπ)
  exact htv.trans (mul_le_mul_of_nonneg_left hsqrt
    (mul_nonneg (by norm_num) (pow_nonneg (by linarith) t)))

/-- Sharp uniform minimum-mass Poincaré total-variation mixing bound: when
$0 < c \le \pi_{\mathbb{R}}(\{x\})$ for all $x \in S$ and $\lambda \le 2$,
$\mathrm{d}_{\mathrm{TV}}(\kappa_{\mathrm{lazy}}^t \circₘ \mu_0, \pi) \le
\frac{1}{2}\,(1 - \lambda / 2)^t\,\sqrt{c^{-1}}$. -/
theorem IsReversible.probTvDist_iterate_stdLazyKernel_le_sqrt_inv_min
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {c : ℝ} (hc : 0 < c) (hπ : ∀ x : S, c ≤ π.real {x})
    {lam : ℝ} (hPoin : κ.IsPoincareConstant π lam) (hlam₂ : lam ≤ 2)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (t : ℕ) :
    probTvDist ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≤
      (1 / 2) * (1 - lam / 2) ^ t * Real.sqrt c⁻¹ := by
  have hsqrt : Real.sqrt (c⁻¹ - 1) ≤ Real.sqrt c⁻¹ := Real.sqrt_le_sqrt (by linarith)
  exact (hrev.probTvDist_iterate_stdLazyKernel_le_sqrt_inv_min_sub_one hc hπ hPoin hlam₂
    μ₀ t).trans (mul_le_mul_of_nonneg_left hsqrt
      (mul_nonneg (by norm_num) (pow_nonneg (by linarith) t)))

/-- Minimum-mass Poincaré total-variation mixing bound: when $0 < c \le \pi_{\mathbb{R}}(\{x\})$
for all $x \in S$ and $\lambda \le 2$,
$\mathrm{d}_{\mathrm{TV}}(\kappa_{\mathrm{lazy}}^t \circₘ \mu_0, \pi) \le
\frac{1}{2}\,(1 - \lambda / 2)^t\,\sqrt{c^{-2} - 1}$. -/
theorem IsReversible.probTvDist_iterate_stdLazyKernel_le_of_min_measure
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {c : ℝ} (hc : 0 < c) (hπ : ∀ x : S, c ≤ π.real {x})
    {lam : ℝ} (hPoin : κ.IsPoincareConstant π lam) (hlam₂ : lam ≤ 2)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (t : ℕ) :
    probTvDist ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≤
      (1 / 2) * (1 - lam / 2) ^ t * Real.sqrt (c⁻¹ ^ 2 - 1) := by
  have hsupp : ∀ x : S, 0 < π.real {x} := fun x ↦ hc.trans_le (hπ x)
  have htv := hrev.probTvDist_iterate_stdLazyKernel_le_of_pos hsupp hPoin hlam₂ μ₀ t
  have hsqrt : Real.sqrt ((InformationTheory.chiSqDiv μ₀ π).toReal) ≤ Real.sqrt (c⁻¹ ^ 2 - 1) :=
    Real.sqrt_le_sqrt (InformationTheory.chiSqDiv_le_inv_min_sq_sub_one hc hπ)
  exact htv.trans (mul_le_mul_of_nonneg_left hsqrt
    (mul_nonneg (by norm_num) (pow_nonneg (by linarith) t)))

/-- Uniform minimum-mass Poincaré total-variation mixing bound
$\mathrm{d}_{\mathrm{TV}}(\kappa_{\mathrm{lazy}}^t \circₘ \mu_0, \pi) \le
\frac{1}{2}\,c^{-1}\,(1 - \lambda / 2)^t$ for $0 < c \le \pi_{\mathbb{R}}(\{x\})$ and
$\lambda \le 2$. -/
theorem IsReversible.probTvDist_iterate_stdLazyKernel_le_inv_min
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {c : ℝ} (hc : 0 < c) (hπ : ∀ x : S, c ≤ π.real {x})
    {lam : ℝ} (hPoin : κ.IsPoincareConstant π lam) (hlam₂ : lam ≤ 2)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (t : ℕ) :
    probTvDist ((κ.stdLazyKernel ^ t : Kernel S S) ∘ₘ μ₀) π ≤
      (1 / 2) * c⁻¹ * (1 - lam / 2) ^ t := by
  have hsqrt : Real.sqrt (c⁻¹ ^ 2 - 1) ≤ c⁻¹ := by
    conv_rhs => rw [← Real.sqrt_sq (inv_pos.mpr hc).le]
    exact Real.sqrt_le_sqrt (by linarith)
  refine (hrev.probTvDist_iterate_stdLazyKernel_le_of_min_measure hc hπ hPoin hlam₂ μ₀ t).trans ?_
  calc (1 / 2) * (1 - lam / 2) ^ t * Real.sqrt (c⁻¹ ^ 2 - 1)
      ≤ (1 / 2) * (1 - lam / 2) ^ t * c⁻¹ :=
        mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (by norm_num) (pow_nonneg (by linarith) t))
    _ = (1 / 2) * c⁻¹ * (1 - lam / 2) ^ t := by ring

end ChiSqDecay

section CycleKernelTwo

/-- Exact Poincaré constant $\lambda = 2$ for `TauCeti.Probability.cycleKernel 2` under
`uniformOn Set.univ` on `Fin 2`. -/
theorem isPoincareConstant_cycleKernel_two_two :
    (TauCeti.Probability.cycleKernel 2).IsPoincareConstant
      (uniformOn (Set.univ : Set (Fin 2))) 2 := by
  rw [← spectralGap_cycleKernel_two]
  exact isReversible_cycleKernel_two.invariant.isPoincareConstant_spectralGap

/-- Exact evaluation
$(\chi^2(\delta_0 \,\|\, \mathrm{Unif}(\mathrm{Fin}\;2)))_{\mathbb{R}} = 1$. -/
theorem toReal_chiSqDiv_dirac_zero_uniformOn_fin_two :
    (InformationTheory.chiSqDiv (Measure.dirac (0 : Fin 2))
      (uniformOn (Set.univ : Set (Fin 2)))).toReal = 1 := by
  have hpos : ∀ x : Fin 2, 0 < (uniformOn (Set.univ : Set (Fin 2))).real {x} := fun x ↦ by
    rw [uniformOn_fin_two_real_singleton]; norm_num
  rw [InformationTheory.chiSqDiv_eq_sum_sq_div_sub_one_of_finite hpos, Fin.sum_univ_two]
  simp_rw [uniformOn_fin_two_real_singleton]
  simp only [Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  norm_num

/-- Exact evaluation $d_{\mathrm{TV}}(\delta_0, \mathrm{Unif}(\mathrm{Fin}\;2)) = 1 / 2$. -/
theorem probTvDist_dirac_zero_uniformOn_fin_two :
    probTvDist (Measure.dirac (0 : Fin 2)) (uniformOn (Set.univ : Set (Fin 2))) = 1 / 2 := by
  rw [probTvDist_dirac_left, uniformOn_fin_two_real_singleton]; norm_num

private lemma stdLazyKernel_cycleKernel_two_apply_zero :
    (TauCeti.Probability.cycleKernel 2).stdLazyKernel (0 : Fin 2) =
      uniformOn (Set.univ : Set (Fin 2)) := by
  ext s _
  rw [stdLazyKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    TauCeti.Probability.cycleKernel_apply, zero_add]
  have hu : uniformOn (Set.univ : Set (Fin 2)) s =
      (1 / 2 : ℝ≥0∞) * Measure.dirac (0 : Fin 2) s +
        (1 / 2 : ℝ≥0∞) * Measure.dirac (1 : Fin 2) s := by
    have h01 : (uniformOn (Set.univ : Set (Fin 2))) =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2) := by
      refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
      have hreal : (uniformOn (Set.univ : Set (Fin 2))) {x} = (1 / 2 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
          uniformOn_fin_two_real_singleton, ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [hreal]
      fin_cases x <;> simp
    rw [h01]; rfl
  exact hu.symm

/-- Exact $t$-step distribution of `(TauCeti.Probability.cycleKernel 2).stdLazyKernel` started at
`Measure.dirac 0`: equal to `Measure.dirac 0` at $t = 0$ and `uniformOn Set.univ` for
$t \ge 1$. -/
theorem iterate_stdLazyKernel_cycleKernel_two_dirac_zero (t : ℕ) :
    ((TauCeti.Probability.cycleKernel 2).stdLazyKernel ^ t : Kernel (Fin 2) (Fin 2)) ∘ₘ
        Measure.dirac (0 : Fin 2) =
      if t = 0 then Measure.dirac (0 : Fin 2) else uniformOn (Set.univ : Set (Fin 2)) := by
  cases t with
  | zero => simp [one_def]
  | succ k =>
    have hstep :
        ((TauCeti.Probability.cycleKernel 2).stdLazyKernel ^ (k + 1) : Kernel (Fin 2) (Fin 2)) ∘ₘ
          Measure.dirac (0 : Fin 2) =
        ((TauCeti.Probability.cycleKernel 2).stdLazyKernel ^ k : Kernel (Fin 2) (Fin 2)) ∘ₘ
          ((TauCeti.Probability.cycleKernel 2).stdLazyKernel ∘ₘ Measure.dirac (0 : Fin 2)) := by
      rw [pow_add, pow_one, Measure.comp_assoc]
    rw [hstep, Measure.dirac_bind (Kernel.measurable _), stdLazyKernel_cycleKernel_two_apply_zero,
      isReversible_cycleKernel_two.invariant.stdLazyKernel.pow_comp k]
    simp

/-- Exact sharpness of `IsReversible.toReal_chiSqDiv_iterate_stdLazyKernel_le` at $\lambda = 2$ on
`TauCeti.Probability.cycleKernel 2` for every $t \in \mathbb{N}$. -/
theorem chiSqDiv_iterate_stdLazyKernel_cycleKernel_two_sharp (t : ℕ) :
    (InformationTheory.chiSqDiv
      (((TauCeti.Probability.cycleKernel 2).stdLazyKernel ^ t : Kernel (Fin 2) (Fin 2)) ∘ₘ
        Measure.dirac (0 : Fin 2))
      (uniformOn (Set.univ : Set (Fin 2)))).toReal =
      (1 - (2 : ℝ) / 2) ^ (2 * t) *
        (InformationTheory.chiSqDiv (Measure.dirac (0 : Fin 2))
          (uniformOn (Set.univ : Set (Fin 2)))).toReal := by
  rw [iterate_stdLazyKernel_cycleKernel_two_dirac_zero,
    toReal_chiSqDiv_dirac_zero_uniformOn_fin_two]
  cases t with
  | zero => simp [toReal_chiSqDiv_dirac_zero_uniformOn_fin_two]
  | succ k => simp [InformationTheory.chiSqDiv_self]

end CycleKernelTwo

end ProbabilityTheory.Kernel
