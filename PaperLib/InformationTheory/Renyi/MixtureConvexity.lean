module

public import PaperLib.InformationTheory.Renyi.DataProcessing
public import PaperLib.InformationTheory.Renyi.Salicru
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Mixture Concavity and Convexity of Hellinger Integrals and Distances

General mixture concavity for Hellinger integrals and Hellinger affinity, together with mixture
convexity for squared Hellinger distance across Markov kernels, jointly measurable probability
densities, and finite convex combinations.

## Main declarations

* `InformationTheory.measurable_hellingerIntegral_kernel`: joint measurability of
  $\omega \mapsto H_\alpha(\kappa(\omega) \Vert \eta(\omega))$ for finite kernels and
  $0 \le \alpha \le 1$ when $\Omega$ is countable or $X$ is countably generated.
* `InformationTheory.lintegral_hellingerIntegral_le_hellingerIntegral_comp`: Markov-kernel
  mixture concavity of Hellinger integrals for $0 \le \alpha \le 1$.
* `InformationTheory.integral_hellingerAffinity_le_hellingerAffinity_comp`,
  `InformationTheory.hellingerSq_comp_le_integral`,
  `InformationTheory.hellingerSq_comp_const_le_integral`: Markov-kernel mixture concavity of
  Hellinger affinity and mixture convexity of squared Hellinger distance.
* `InformationTheory.integral_hellingerAffinity_withDensity_le`,
  `InformationTheory.hellingerSq_withDensity_integral_le_integral`: density-level mixture
  concavity and convexity without countably-generated $\sigma$-algebra hypotheses.
* `InformationTheory.sum_mul_hellingerIntegral_le_sum`,
  `InformationTheory.hellingerSq_sum_le_sum`, `InformationTheory.hellingerSq_sum_const_le_sum`:
  finite-sum mixture concavity and convexity on arbitrary measurable spaces.
* `InformationTheory.exists_bool_hellingerSq_comp_const_lt_integral`: strict Jensen gap
  witness on `Bool`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Markov-kernel mixture concavity and convexity -/

section KernelMixtureConvexity

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- For finite kernels $\kappa, \eta$ and $0 \le \alpha \le 1$, the map
$\omega \mapsto H_\alpha(\kappa(\omega) \Vert \eta(\omega))$ is measurable whenever $\Omega$ is
countable or $X$ is countably generated. -/
theorem measurable_hellingerIntegral_kernel [MeasurableSpace.CountableOrCountablyGenerated Ω X]
    (κ η : Kernel Ω X) [IsFiniteKernel κ] [IsFiniteKernel η]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Measurable fun ω ↦ hellingerIntegral α (κ ω) (η ω) := by
  rcases hα₀.eq_or_lt with rfl | hα₀
  · have h_eq : (fun ω ↦ hellingerIntegral 0 (κ ω) (η ω)) = fun ω ↦
        ∫⁻ x, {p : Ω × X | 0 < κ.rnDeriv η p.1 p.2}.indicator 1 (ω, x) ∂(η ω) := by
      ext ω; rw [hellingerIntegral_zero]
      have hs : MeasurableSet {x : X | 0 < κ.rnDeriv η ω x} := measurableSet_lt measurable_const
        ((Kernel.measurable_rnDeriv κ η).comp measurable_prodMk_left)
      calc (η ω) {x | 0 < (κ ω).rnDeriv (η ω) x}
          = (η ω) {x | 0 < κ.rnDeriv η ω x} := measure_congr
              ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := ω)).mono
                fun x hx ↦ by simp [hx])
        _ = ∫⁻ x, {x : X | 0 < κ.rnDeriv η ω x}.indicator 1 x ∂(η ω) :=
              (lintegral_indicator_one hs).symm
        _ = ∫⁻ x, {p : Ω × X | 0 < κ.rnDeriv η p.1 p.2}.indicator 1 (ω, x) ∂(η ω) :=
              lintegral_congr fun x ↦ by by_cases hx : 0 < κ.rnDeriv η ω x <;> simp [hx]
    rw [h_eq]; exact Measurable.lintegral_kernel_prod_right (measurable_const.indicator
      (measurableSet_lt measurable_const (Kernel.measurable_rnDeriv κ η)))
  · have h_eq : (fun ω ↦ hellingerIntegral α (κ ω) (η ω)) =
        fun ω ↦ ∫⁻ x, κ.rnDeriv η ω x ^ α ∂(η ω) := by
      ext ω; rw [hellingerIntegral_of_pos_of_le_one hα₀ hα₁]
      exact lintegral_congr_ae ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η)
        (a := ω)).mono fun x hx ↦ by dsimp; rw [hx])
    rw [h_eq]
    exact Measurable.lintegral_kernel_prod_right ((Kernel.measurable_rnDeriv κ η).pow_const α)

private lemma hellingerIntegral_compProd_right
    [MeasurableSpace.CountableOrCountablyGenerated Ω X]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (κ η : Kernel Ω X) [IsFiniteKernel κ] [IsFiniteKernel η]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    hellingerIntegral α (ρ ⊗ₘ κ) (ρ ⊗ₘ η) = ∫⁻ ω, hellingerIntegral α (κ ω) (η ω) ∂ρ := by
  rcases hα₀.eq_or_lt with rfl | hα₀
  · rw [hellingerIntegral_zero]
    have hset : MeasurableSet {p : Ω × X | 0 < κ.rnDeriv η p.1 p.2} :=
      measurableSet_lt measurable_const (Kernel.measurable_rnDeriv κ η)
    rw [measure_congr (t := {p | 0 < κ.rnDeriv η p.1 p.2})
        ((rnDeriv_measure_compProd_right ρ κ η).mono fun p hp ↦ by simp [hp]),
      Measure.compProd_apply hset]
    refine lintegral_congr fun ω ↦ ?_; rw [hellingerIntegral_zero]
    exact measure_congr ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := ω)).mono
      fun x hx ↦ by simp [hx])
  · rw [hellingerIntegral_of_pos_of_le_one hα₀ hα₁]
    have hcongr : ∫⁻ p, (ρ ⊗ₘ κ).rnDeriv (ρ ⊗ₘ η) p ^ α ∂(ρ ⊗ₘ η) =
        ∫⁻ p, κ.rnDeriv η p.1 p.2 ^ α ∂(ρ ⊗ₘ η) :=
      lintegral_congr_ae
        ((rnDeriv_measure_compProd_right ρ κ η).mono fun p hp ↦ by dsimp; rw [hp])
    rw [hcongr, Measure.lintegral_compProd ((Kernel.measurable_rnDeriv κ η).pow_const α)]
    refine lintegral_congr fun ω ↦ ?_; rw [hellingerIntegral_of_pos_of_le_one hα₀ hα₁]
    exact lintegral_congr_ae ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η)
      (a := ω)).mono fun x hx ↦ by dsimp; rw [hx])

/-- **Markov-kernel mixture concavity of Hellinger integrals ($0 \le \alpha \le 1$)**: for a
finite measure $\rho$ on $\Omega$, finite kernels $\kappa, \eta$ from $\Omega$ to $X$ (with
$\Omega$ countable or $X$ countably generated), and $0 \le \alpha \le 1$,
$\int H_\alpha(\kappa(\omega) \Vert \eta(\omega)) \, d\rho(\omega) \le
H_\alpha(\kappa \circ \rho \Vert \eta \circ \rho)$. -/
theorem lintegral_hellingerIntegral_le_hellingerIntegral_comp
    [MeasurableSpace.CountableOrCountablyGenerated Ω X] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (κ η : Kernel Ω X) [IsFiniteKernel κ] [IsFiniteKernel η]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∫⁻ ω, hellingerIntegral α (κ ω) (η ω) ∂ρ ≤ hellingerIntegral α (κ ∘ₘ ρ) (η ∘ₘ ρ) := by
  rw [← hellingerIntegral_compProd_right ρ κ η hα₀ hα₁, ← Measure.snd_compProd ρ κ,
    ← Measure.snd_compProd ρ η, Measure.snd, Measure.snd]
  exact hellingerIntegral_le_map hα₀ hα₁ measurable_snd

private lemma measurable_toReal_hellingerIntegral_kernel
    [MeasurableSpace.CountableOrCountablyGenerated Ω X] (κ η : Kernel Ω X) [IsMarkovKernel κ]
    [IsMarkovKernel η] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Measurable fun ω ↦ (hellingerIntegral α (κ ω) (η ω)).toReal :=
  (measurable_hellingerIntegral_kernel κ η hα₀ hα₁).ennreal_toReal

private lemma integrable_toReal_hellingerIntegral_kernel
    [MeasurableSpace.CountableOrCountablyGenerated Ω X] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (κ η : Kernel Ω X) [IsMarkovKernel κ] [IsMarkovKernel η]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Integrable (fun ω ↦ (hellingerIntegral α (κ ω) (η ω)).toReal) ρ :=
  Integrable.of_mem_Icc 0 1
    (measurable_toReal_hellingerIntegral_kernel κ η hα₀ hα₁).aemeasurable
    (ae_of_all _ fun _ ↦ ⟨ENNReal.toReal_nonneg,
      by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hellingerIntegral_le_one hα₁)⟩)

private lemma toReal_lintegral_hellingerIntegral_kernel
    [MeasurableSpace.CountableOrCountablyGenerated Ω X] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (κ η : Kernel Ω X) [IsMarkovKernel κ] [IsMarkovKernel η]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (∫⁻ ω, hellingerIntegral α (κ ω) (η ω) ∂ρ).toReal =
      ∫ ω, (hellingerIntegral α (κ ω) (η ω)).toReal ∂ρ := by
  have hae : (fun ω ↦ hellingerIntegral α (κ ω) (η ω)) =
      fun ω ↦ ENNReal.ofReal ((hellingerIntegral α (κ ω) (η ω)).toReal) := by
    ext ω; rw [ENNReal.ofReal_toReal
      ((hellingerIntegral_le_one (μ := κ ω) (ν := η ω) hα₁).trans_lt ENNReal.one_lt_top).ne]
  rw [hae, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_toReal_hellingerIntegral_kernel ρ κ η hα₀ hα₁)
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]

/-- **Markov-kernel mixture concavity of Hellinger affinity**: for a probability measure $\rho$,
Markov kernels $\kappa, \eta$ (with $\Omega$ countable or $X$ countably generated),
$\int \mathrm{Aff}(\kappa(\omega), \eta(\omega)) \, d\rho(\omega) \le
\mathrm{Aff}(\kappa \circ \rho, \eta \circ \rho)$. -/
theorem integral_hellingerAffinity_le_hellingerAffinity_comp
    [MeasurableSpace.CountableOrCountablyGenerated Ω X] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (κ η : Kernel Ω X) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ∫ ω, hellingerAffinity (κ ω) (η ω) ∂ρ ≤ hellingerAffinity (κ ∘ₘ ρ) (η ∘ₘ ρ) := by
  have hle := ENNReal.toReal_mono
    ((hellingerIntegral_le_one (α := 1 / 2) (μ := κ ∘ₘ ρ) (ν := η ∘ₘ ρ) (by norm_num)).trans_lt
      ENNReal.one_lt_top).ne
    (lintegral_hellingerIntegral_le_hellingerIntegral_comp ρ κ η (by norm_num) (by norm_num))
  rw [toReal_lintegral_hellingerIntegral_kernel ρ κ η (by norm_num) (by norm_num)] at hle
  have hpt : (fun ω ↦ (hellingerIntegral (1 / 2) (κ ω) (η ω)).toReal) =
      fun ω ↦ hellingerAffinity (κ ω) (η ω) := by
    ext ω; rw [← ehellingerAffinity_def, ehellingerAffinity_eq_ofReal_hellingerAffinity,
      ENNReal.toReal_ofReal (hellingerAffinity_nonneg _ _)]
  have hcomp : (hellingerIntegral (1 / 2) (κ ∘ₘ ρ) (η ∘ₘ ρ)).toReal =
      hellingerAffinity (κ ∘ₘ ρ) (η ∘ₘ ρ) := by
    rw [← ehellingerAffinity_def, ehellingerAffinity_eq_ofReal_hellingerAffinity,
      ENNReal.toReal_ofReal (hellingerAffinity_nonneg _ _)]
  rw [hpt, hcomp] at hle; exact hle

/-- **Markov-kernel mixture convexity of squared Hellinger distance**:
$H^2(\kappa \circ \rho, \eta \circ \rho) \le
\int H^2(\kappa(\omega), \eta(\omega)) \, d\rho(\omega)$. -/
theorem hellingerSq_comp_le_integral [MeasurableSpace.CountableOrCountablyGenerated Ω X]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (κ η : Kernel Ω X) [IsMarkovKernel κ]
    [IsMarkovKernel η] :
    hellingerSq (κ ∘ₘ ρ) (η ∘ₘ ρ) ≤ ∫ ω, hellingerSq (κ ω) (η ω) ∂ρ := by
  have hint_aff : Integrable (fun ω ↦ hellingerAffinity (κ ω) (η ω)) ρ := by
    have heq : (fun ω ↦ hellingerAffinity (κ ω) (η ω)) =
        fun ω ↦ (hellingerIntegral (1 / 2) (κ ω) (η ω)).toReal := by
      ext ω; rw [← ehellingerAffinity_def, ehellingerAffinity_eq_ofReal_hellingerAffinity,
        ENNReal.toReal_ofReal (hellingerAffinity_nonneg _ _)]
    exact heq ▸ integrable_toReal_hellingerIntegral_kernel ρ κ η (by norm_num) (by norm_num)
  have hsq_eq : (fun ω ↦ hellingerSq (κ ω) (η ω)) =
      fun ω ↦ 2 * (1 - hellingerAffinity (κ ω) (η ω)) := by
    ext ω; exact hellingerSq_eq_two_mul_one_sub_hellingerAffinity _ _
  rw [hsq_eq, integral_const_mul, integral_sub (integrable_const 1) hint_aff, integral_const,
    probReal_univ, smul_eq_mul, mul_one, hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
  linarith [integral_hellingerAffinity_le_hellingerAffinity_comp ρ κ η]

/-- **Posterior-mixture convexity of squared Hellinger distance against a fixed law**:
$H^2(\kappa \circ \rho, \nu) \le \int H^2(\kappa(\omega), \nu) \, d\rho(\omega)$. -/
theorem hellingerSq_comp_const_le_integral [MeasurableSpace.CountableOrCountablyGenerated Ω X]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (κ : Kernel Ω X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    hellingerSq (κ ∘ₘ ρ) ν ≤ ∫ ω, hellingerSq (κ ω) ν ∂ρ := by
  simpa [Kernel.const_apply] using hellingerSq_comp_le_integral ρ κ (Kernel.const Ω ν)

end KernelMixtureConvexity

/-! ### Density-level mixture concavity and convexity -/

section DensityMixtureConvexity

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

private lemma sq_integral_le_integral_sq_prob {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {f : Ω → ℝ} (hf : Integrable f ρ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) ρ) :
    (∫ ω, f ω ∂ρ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂ρ := by
  set c := ∫ ω, f ω ∂ρ
  have hnonneg : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) ρ := hf2.sub (hf.const_mul (2 * c))
  have heq : ∫ ω, (f ω - c) ^ 2 ∂ρ = ∫ ω, ((f ω ^ 2 - 2 * c * f ω) + c ^ 2) ∂ρ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  rw [heq, integral_add hsub (integrable_const (c ^ 2)), integral_sub hf2 (hf.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul] at hnonneg
  linarith

private lemma hellingerAffinity_withDensity_eq {μ₀ : Measure X} [SigmaFinite μ₀]
    {p q : X → ℝ} (hp : IsProbDensity μ₀ p) (hq : IsProbDensity μ₀ q) :
    hellingerAffinity (μ₀.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μ₀.withDensity (fun x ↦ ENNReal.ofReal (q x))) = ∫ x, √(p x * q x) ∂μ₀ := by
  have := hp.isProbabilityMeasure_withDensity; have := hq.isProbabilityMeasure_withDensity
  rw [hellingerAffinity_eq_integral_of_ac (withDensity_absolutelyContinuous _ _)
    (withDensity_absolutelyContinuous _ _)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ μ₀ (ENNReal.measurable_ofReal.comp_aemeasurable
      hp.aemeasurable),
    Measure.rnDeriv_withDensity₀ μ₀ (ENNReal.measurable_ofReal.comp_aemeasurable hq.aemeasurable),
    hp.ae_nonneg, hq.ae_nonneg] with x hpx hqx hp0 hq0
  have hpx' : ((μ₀.withDensity fun x ↦ ENNReal.ofReal (p x)).rnDeriv μ₀ x).toReal = p x := by
    change ((μ₀.withDensity (ENNReal.ofReal ∘ p)).rnDeriv μ₀ x).toReal = p x
    rw [hpx]; exact ENNReal.toReal_ofReal hp0
  have hqx' : ((μ₀.withDensity fun x ↦ ENNReal.ofReal (q x)).rnDeriv μ₀ x).toReal = q x := by
    change ((μ₀.withDensity (ENNReal.ofReal ∘ q)).rnDeriv μ₀ x).toReal = q x
    rw [hqx]; exact ENNReal.toReal_ofReal hq0
  change √(((μ₀.withDensity fun x ↦ ENNReal.ofReal (p x)).rnDeriv μ₀ x).toReal *
      ((μ₀.withDensity fun x ↦ ENNReal.ofReal (q x)).rnDeriv μ₀ x).toReal) = √(p x * q x)
  rw [hpx', hqx']

private lemma integrable_uncurry_of_isProbDensity {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {μ₀ : Measure X} [SigmaFinite μ₀] {p : Ω → X → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_prob : ∀ ω, IsProbDensity μ₀ (p ω)) :
    Integrable (Function.uncurry p) (ρ.prod μ₀) := by
  refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_prod _ (by fun_prop)]
  have h_inner : ∀ ω, ∫⁻ x, ENNReal.ofReal ‖p ω x‖ ∂μ₀ = 1 := fun ω ↦ by
    have hae : (fun x ↦ ENNReal.ofReal ‖p ω x‖) =ᵐ[μ₀] fun x ↦ ENNReal.ofReal (p ω x) :=
      (hp_prob ω).ae_nonneg.mono fun x hx ↦ by
        change ENNReal.ofReal |p ω x| = ENNReal.ofReal (p ω x); rw [abs_of_nonneg hx]
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal (hp_prob ω).integrable (hp_prob ω).ae_nonneg,
      (hp_prob ω).integral_eq_one, ENNReal.ofReal_one]
  simp_rw [Function.uncurry_apply_pair, h_inner, lintegral_const, measure_univ, one_mul]
  exact ENNReal.one_lt_top

private lemma integrable_sqrt_prod_of_isProbDensity {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {μ₀ : Measure X} [SigmaFinite μ₀] {p : Ω → X → ℝ} {q : X → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (hp_int : Integrable (Function.uncurry p) (ρ.prod μ₀)) (hq_prob : IsProbDensity μ₀ q) :
    Integrable (fun z : Ω × X ↦ √(p z.1 z.2 * q z.2)) (ρ.prod μ₀) := by
  have hq_prod : Integrable (fun z : Ω × X ↦ q z.2) (ρ.prod μ₀) :=
    hq_prob.integrable.comp_snd (μ := ρ)
  have hmeas : AEStronglyMeasurable (fun z : Ω × X ↦ √(p z.1 z.2 * q z.2)) (ρ.prod μ₀) :=
    (Real.continuous_sqrt.aemeasurable.comp_aemeasurable (hp_meas.aemeasurable.mul
      (hq_prob.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))).aestronglyMeasurable
  refine ((hp_int.norm.add hq_prod.norm).div_const 2).mono' hmeas ?_
  filter_upwards with ⟨ω, x⟩; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change √(p ω x * q x) ≤ (‖p ω x‖ + ‖q x‖) / 2
  have hle : √(p ω x * q x) ≤ √(|p ω x| * |q x|) :=
    Real.sqrt_le_sqrt ((le_abs_self _).trans_eq (abs_mul _ _))
  have hsq : √(|p ω x| * |q x|) ^ 2 ≤ ((|p ω x| + |q x|) / 2) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    nlinarith [sq_nonneg (|p ω x| - |q x|)]
  exact (hle.trans (le_of_sq_le_sq hsq (by positivity))).trans_eq (by simp [Real.norm_eq_abs])

private lemma isProbDensity_integral_mix {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {μ₀ : Measure X} [SigmaFinite μ₀] {p : Ω → X → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_prob : ∀ ω, IsProbDensity μ₀ (p ω))
    (hp_int : Integrable (Function.uncurry p) (ρ.prod μ₀)) :
    IsProbDensity μ₀ (fun x ↦ ∫ ω, p ω x ∂ρ) ∧ ∀ᵐ x ∂μ₀, ∀ᵐ ω ∂ρ, 0 ≤ p ω x := by
  have hp_swap : Integrable (fun z : X × Ω ↦ p z.2 z.1) (μ₀.prod ρ) := hp_int.swap
  have hpMix_int : Integrable (fun x ↦ ∫ ω, p ω x ∂ρ) μ₀ := hp_swap.integral_prod_left
  have hae_prod : ∀ᵐ z ∂(ρ.prod μ₀), 0 ≤ p z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hp_meas)).2
      (ae_of_all ρ fun ω ↦ (hp_prob ω).ae_nonneg)
  have hae_swap : ∀ᵐ x ∂μ₀, ∀ᵐ ω ∂ρ, 0 ≤ p ω x := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const
      (hp_meas.comp measurable_swap))).1 ?_
    rw [ae_iff] at hae_prod ⊢
    have hmeas_set : MeasurableSet {z : Ω × X | ¬ 0 ≤ p z.1 z.2} :=
      (measurableSet_le measurable_const hp_meas).compl
    have hpre : (μ₀.prod ρ) (Prod.swap ⁻¹' {z : Ω × X | ¬ 0 ≤ p z.1 z.2}) = 0 := by
      rw [← Measure.map_apply measurable_swap hmeas_set, Measure.prod_swap]; exact hae_prod
    exact hpre
  have hpMix_eq : ∫ x, ∫ ω, p ω x ∂ρ ∂μ₀ = 1 := by
    rw [integral_integral_swap hp_swap]
    simp_rw [fun ω ↦ (hp_prob ω).integral_eq_one, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  exact ⟨isProbDensity_iff.2 ⟨hpMix_int.aemeasurable,
    hae_swap.mono fun x hx ↦ integral_nonneg_of_ae hx, hpMix_int, hpMix_eq⟩, hae_swap⟩

/-- **Density-level mixture concavity of Hellinger affinity**: without any countably generated
assumption on $X$, for a probability measure $\rho$, $\sigma$-finite $\mu_0$, jointly measurable
probability densities $(p(\omega, \cdot))_{\omega \in \Omega}$ and $q$, setting
$P(\omega) = p(\omega, \cdot)\mu_0$, $\bar P = (\int p(\omega, \cdot)\, d\rho(\omega))\mu_0$,
and $Q = q \mu_0$, $\int \mathrm{Aff}(P(\omega), Q) \, d\rho(\omega) \le \mathrm{Aff}(\bar P, Q)$.
-/
theorem integral_hellingerAffinity_withDensity_le {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {μ₀ : Measure X} [SigmaFinite μ₀] {p : Ω → X → ℝ} {q : X → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (hp_prob : ∀ ω, IsProbDensity μ₀ (p ω)) (hq_prob : IsProbDensity μ₀ q) :
    ∫ ω, hellingerAffinity (μ₀.withDensity (fun x ↦ ENNReal.ofReal (p ω x)))
        (μ₀.withDensity (fun x ↦ ENNReal.ofReal (q x))) ∂ρ ≤
      hellingerAffinity (μ₀.withDensity (fun x ↦ ENNReal.ofReal (∫ ω, p ω x ∂ρ)))
        (μ₀.withDensity (fun x ↦ ENNReal.ofReal (q x))) := by
  have hp_int := integrable_uncurry_of_isProbDensity (ρ := ρ) hp_meas hp_prob
  obtain ⟨hpMix_prob, hae_swap⟩ := isProbDensity_integral_mix hp_meas hp_prob hp_int
  have hsqrt_int := integrable_sqrt_prod_of_isProbDensity hp_meas hp_int hq_prob
  have hsqrt_swap : Integrable (fun z : X × Ω ↦ √(p z.2 z.1 * q z.1)) (μ₀.prod ρ) := hsqrt_int.swap
  have hswap_aff : ∫ ω, hellingerAffinity (μ₀.withDensity (fun x ↦ ENNReal.ofReal (p ω x)))
      (μ₀.withDensity (fun x ↦ ENNReal.ofReal (q x))) ∂ρ =
      ∫ x, ∫ ω, √(p ω x * q x) ∂ρ ∂μ₀ := by
    simp_rw [fun ω ↦ hellingerAffinity_withDensity_eq (hp_prob ω) hq_prob]
    exact integral_integral_swap hsqrt_int
  have hrhs_int : Integrable (fun x ↦ √((∫ ω, p ω x ∂ρ) * q x)) μ₀ := by
    have hmeas : AEStronglyMeasurable (fun x ↦ √((∫ ω, p ω x ∂ρ) * q x)) μ₀ :=
      (Real.continuous_sqrt.aemeasurable.comp_aemeasurable
        (hpMix_prob.integrable.aemeasurable.mul hq_prob.aemeasurable)).aestronglyMeasurable
    refine ((hpMix_prob.integrable.norm.add hq_prob.integrable.norm).div_const 2).mono' hmeas ?_
    filter_upwards with x; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change √((∫ ω, p ω x ∂ρ) * q x) ≤ (‖∫ ω, p ω x ∂ρ‖ + ‖q x‖) / 2
    have hle : √((∫ ω, p ω x ∂ρ) * q x) ≤ √(|∫ ω, p ω x ∂ρ| * |q x|) :=
      Real.sqrt_le_sqrt ((le_abs_self _).trans_eq (abs_mul _ _))
    have hsq : √(|∫ ω, p ω x ∂ρ| * |q x|) ^ 2 ≤ ((|∫ ω, p ω x ∂ρ| + |q x|) / 2) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      nlinarith [sq_nonneg (|∫ ω, p ω x ∂ρ| - |q x|)]
    exact (hle.trans (le_of_sq_le_sq hsq (by positivity))).trans_eq (by simp [Real.norm_eq_abs])
  rw [hswap_aff, hellingerAffinity_withDensity_eq hpMix_prob hq_prob]
  refine integral_mono_ae hsqrt_swap.integral_prod_left hrhs_int ?_
  filter_upwards [hp_int.prod_left_ae, hae_swap, hq_prob.ae_nonneg] with x hx_int hx_nn hqx
  have hsqrt_x : Integrable (fun ω ↦ √(p ω x)) ρ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ √(p ω x)) ρ :=
      (Real.continuous_sqrt.aemeasurable.comp_aemeasurable hx_int.aemeasurable).aestronglyMeasurable
    refine (hx_int.norm.add (integrable_const 1)).mono' hmeas ?_
    filter_upwards with ω; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change √(p ω x) ≤ ‖p ω x‖ + 1
    have hle : √(p ω x) ≤ √(|p ω x|) := Real.sqrt_le_sqrt (le_abs_self _)
    have hsq : √(|p ω x|) ^ 2 ≤ (|p ω x| + 1) ^ 2 := by
      rw [Real.sq_sqrt (abs_nonneg _)]; nlinarith [sq_nonneg (|p ω x|)]
    exact (hle.trans (le_of_sq_le_sq hsq (by positivity))).trans_eq (by simp [Real.norm_eq_abs])
  have hsq_x : Integrable (fun ω ↦ √(p ω x) ^ 2) ρ :=
    hx_int.congr (hx_nn.mono fun ω hω ↦ (Real.sq_sqrt hω).symm)
  have hcs : (∫ ω, √(p ω x) ∂ρ) ^ 2 ≤ ∫ ω, p ω x ∂ρ := by
    have h1 := sq_integral_le_integral_sq_prob hsqrt_x hsq_x
    rwa [integral_congr_ae (hx_nn.mono fun ω hω ↦ Real.sq_sqrt hω)] at h1
  have hsqrt_le : ∫ ω, √(p ω x) ∂ρ ≤ √(∫ ω, p ω x ∂ρ) :=
    (Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)).symm.le.trans
      (Real.sqrt_le_sqrt hcs)
  have hprod_eq : (fun ω ↦ √(p ω x * q x)) = fun ω ↦ √(p ω x) * √(q x) := by
    ext ω; exact Real.sqrt_mul' (p ω x) hqx
  calc ∫ ω, √(p ω x * q x) ∂ρ
      = (∫ ω, √(p ω x) ∂ρ) * √(q x) := by rw [hprod_eq, integral_mul_const]
    _ ≤ √(∫ ω, p ω x ∂ρ) * √(q x) := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
    _ = √((∫ ω, p ω x ∂ρ) * q x) := (Real.sqrt_mul (integral_nonneg_of_ae hx_nn) (q x)).symm

/-- **Density-level mixture convexity of squared Hellinger distance**: without any countably
generated assumption on $X$, for a probability measure $\rho$, $\sigma$-finite $\mu_0$, jointly
measurable probability densities $(p(\omega, \cdot))_{\omega \in \Omega}$ and $q$, setting
$P(\omega) = p(\omega, \cdot)\mu_0$, $\bar P = (\int p(\omega, \cdot)\, d\rho(\omega))\mu_0$, and
$Q = q \mu_0$, we have $H^2(\bar P, Q) \le \int H^2(P(\omega), Q) \, d\rho(\omega)$. -/
theorem hellingerSq_withDensity_integral_le_integral {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {μ₀ : Measure X} [SigmaFinite μ₀] {p : Ω → X → ℝ} {q : X → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (hp_prob : ∀ ω, IsProbDensity μ₀ (p ω)) (hq_prob : IsProbDensity μ₀ q) :
    hellingerSq (μ₀.withDensity (fun x ↦ ENNReal.ofReal (∫ ω, p ω x ∂ρ)))
        (μ₀.withDensity (fun x ↦ ENNReal.ofReal (q x))) ≤
      ∫ ω, hellingerSq (μ₀.withDensity (fun x ↦ ENNReal.ofReal (p ω x)))
        (μ₀.withDensity (fun x ↦ ENNReal.ofReal (q x))) ∂ρ := by
  have hp_int := integrable_uncurry_of_isProbDensity (ρ := ρ) hp_meas hp_prob
  obtain ⟨hpMix_prob, _⟩ := isProbDensity_integral_mix hp_meas hp_prob hp_int
  have hsqrt_int := integrable_sqrt_prod_of_isProbDensity hp_meas hp_int hq_prob
  let Pω : Ω → Measure X := fun ω ↦ μ₀.withDensity (fun x ↦ ENNReal.ofReal (p ω x))
  let Pmix : Measure X := μ₀.withDensity (fun x ↦ ENNReal.ofReal (∫ ω, p ω x ∂ρ))
  let Q₀ : Measure X := μ₀.withDensity (fun x ↦ ENNReal.ofReal (q x))
  have hPω : ∀ ω, IsProbabilityMeasure (Pω ω) :=
    fun ω ↦ (hp_prob ω).isProbabilityMeasure_withDensity
  have hPmix : IsProbabilityMeasure Pmix := hpMix_prob.isProbabilityMeasure_withDensity
  have hQ₀ : IsProbabilityMeasure Q₀ := hq_prob.isProbabilityMeasure_withDensity
  have haff_int : Integrable (fun ω ↦ hellingerAffinity (Pω ω) Q₀) ρ := by
    have heq : (fun ω ↦ hellingerAffinity (Pω ω) Q₀) = fun ω ↦ ∫ x, √(p ω x * q x) ∂μ₀ := by
      ext ω; exact hellingerAffinity_withDensity_eq (hp_prob ω) hq_prob
    rw [heq]; exact hsqrt_int.integral_prod_left
  have hsq_eq : (fun ω ↦ hellingerSq (Pω ω) Q₀) =
      fun ω ↦ 2 * (1 - hellingerAffinity (Pω ω) Q₀) := by
    ext ω; have := hPω ω; exact hellingerSq_eq_two_mul_one_sub_hellingerAffinity _ _
  have haff_le : ∫ ω, hellingerAffinity (Pω ω) Q₀ ∂ρ ≤ hellingerAffinity Pmix Q₀ :=
    integral_hellingerAffinity_withDensity_le hp_meas hp_prob hq_prob
  change hellingerSq Pmix Q₀ ≤ ∫ ω, hellingerSq (Pω ω) Q₀ ∂ρ
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity Pmix Q₀, hsq_eq, integral_const_mul,
    integral_sub (integrable_const 1) haff_int, integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith

end DensityMixtureConvexity

/-! ### Finite-sum mixture concavity and convexity -/

section FinsetMixtureConvexity

variable {X : Type*} [MeasurableSpace X]

private lemma add_hellingerIntegral_le_smul_add_smul_of_nonneg
    {P₁ P₂ Q₁ Q₂ : Measure X} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ENNReal.ofReal a * hellingerIntegral α P₁ Q₁ +
        ENNReal.ofReal b * hellingerIntegral α P₂ Q₂ ≤
      hellingerIntegral α (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂)
        (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) := by
  by_cases hα : 0 < α ∧ α < 1
  · exact add_hellingerIntegral_le_smul_add_smul ha hb hab hα.1 hα.2
  · let ρ : Measure Bool := ENNReal.ofReal a • Measure.dirac true +
      ENNReal.ofReal b • Measure.dirac false
    have hρ : IsFiniteMeasure ρ := ⟨by
      simp only [ρ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩
    let κ : Kernel Bool X := ⟨fun c ↦ if c then P₁ else P₂, measurable_of_countable _⟩
    let η : Kernel Bool X := ⟨fun c ↦ if c then Q₁ else Q₂, measurable_of_countable _⟩
    have hκ : IsMarkovKernel κ := ⟨fun c ↦ by cases c <;> dsimp [κ] <;> infer_instance⟩
    have hη : IsMarkovKernel η := ⟨fun c ↦ by cases c <;> dsimp [η] <;> infer_instance⟩
    have hmap : ∀ M₁ M₂ : Measure X,
        (⟨fun c ↦ if c then M₁ else M₂, measurable_of_countable _⟩ : Kernel Bool X) ∘ₘ ρ =
          ENNReal.ofReal a • M₁ + ENNReal.ofReal b • M₂ := fun M₁ M₂ ↦ by
      ext A hA; rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_fintype,
        Fintype.sum_bool]; simp [ρ, mul_comm]
    have hle := lintegral_hellingerIntegral_le_hellingerIntegral_comp ρ κ η hα₀ hα₁
    rw [lintegral_fintype, Fintype.sum_bool] at hle
    rw [show κ ∘ₘ ρ = _ from hmap P₁ P₂, show η ∘ₘ ρ = _ from hmap Q₁ Q₂] at hle
    simpa [ρ, κ, η, mul_comm] using hle

private lemma isProbabilityMeasure_sum_smul {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    {P : ι → Measure X} (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hP : ∀ i ∈ s, IsProbabilityMeasure (P i)) :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • P i) := ⟨by
  classical
  have hsum : ∀ (t : Finset ι) (M : ι → Measure X),
      (∑ i ∈ t, M i) Set.univ = ∑ i ∈ t, M i Set.univ := fun t M ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a u hau ih => rw [Finset.sum_insert hau, Finset.sum_insert hau, _root_.add_apply, ih]
  rw [hsum s _]
  have hterm : ∀ i ∈ s, (ENNReal.ofReal (w i) • P i) Set.univ = ENNReal.ofReal (w i) :=
    fun i hi ↦ by have := hP i hi; simp
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hw_nn, hw_sum, ENNReal.ofReal_one]⟩

/-- **Finite-sum mixture concavity of Hellinger integrals ($0 \le \alpha \le 1$)**: on any
measurable space $X$, for a finite convex combination of probability measures $(P_i)_{i \in s}$ and
$(Q_i)_{i \in s}$ with weights $w_i \ge 0$, $\sum_{i \in s} w_i = 1$, and $0 \le \alpha \le 1$,
$\sum_{i \in s} w_i H_\alpha(P_i \Vert Q_i) \le
H_\alpha\bigl(\sum_{i \in s} w_i P_i \big\Vert \sum_{i \in s} w_i Q_i\bigr)$. -/
theorem sum_mul_hellingerIntegral_le_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (P Q : ι → Measure X) (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hP : ∀ i ∈ s, IsProbabilityMeasure (P i)) (hQ : ∀ i ∈ s, IsProbabilityMeasure (Q i))
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∑ i ∈ s, ENNReal.ofReal (w i) * hellingerIntegral α (P i) (Q i) ≤
      hellingerIntegral α (∑ i ∈ s, ENNReal.ofReal (w i) • P i)
        (∑ i ∈ s, ENNReal.ofReal (w i) • Q i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw_sum
  | @insert a t hat ih =>
    have hw_nn' : ∀ i ∈ t, 0 ≤ w i := fun i hi ↦ hw_nn i (Finset.mem_insert_of_mem hi)
    have hwa : 0 ≤ w a := hw_nn a (Finset.mem_insert_self a t)
    have hr_eq : ∑ i ∈ t, w i = 1 - w a := by
      have := Finset.sum_insert (s := t) (a := a) (f := w) hat; linarith
    rcases (hr_eq ▸ Finset.sum_nonneg hw_nn' : 0 ≤ 1 - w a).eq_or_lt with hr0 | hr_pos
    · have hwa1 : w a = 1 := by linarith
      have hwt : ∀ i ∈ t, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw_nn').1 (by linarith)
      have hsum_eq : ∀ M : ι → Measure X,
          ∑ i ∈ insert a t, ENNReal.ofReal (w i) • M i = M a := fun M ↦ by
        rw [Finset.sum_insert hat, hwa1, ENNReal.ofReal_one, one_smul,
          Finset.sum_eq_zero fun i hi ↦ by simp [hwt i hi], add_zero]
      rw [hsum_eq P, hsum_eq Q, Finset.sum_insert hat, hwa1, ENNReal.ofReal_one, one_mul,
        Finset.sum_eq_zero fun i hi ↦ by simp [hwt i hi], add_zero]
    · let r := 1 - w a; let w' : ι → ℝ := fun i ↦ w i / r
      have hw'_nn : ∀ i ∈ t, 0 ≤ w' i := fun i hi ↦ div_nonneg (hw_nn' i hi) hr_pos.le
      have hw'_sum : ∑ i ∈ t, w' i = 1 := by
        dsimp [w']; rw [← Finset.sum_div, hr_eq, div_self hr_pos.ne']
      have hP' : ∀ i ∈ t, IsProbabilityMeasure (P i) := fun i hi ↦
        hP i (Finset.mem_insert_of_mem hi)
      have hQ' : ∀ i ∈ t, IsProbabilityMeasure (Q i) := fun i hi ↦
        hQ i (Finset.mem_insert_of_mem hi)
      let P' := ∑ i ∈ t, ENNReal.ofReal (w' i) • P i
      let Q' := ∑ i ∈ t, ENNReal.ofReal (w' i) • Q i
      have := hP a (Finset.mem_insert_self a t); have := hQ a (Finset.mem_insert_self a t)
      have := isProbabilityMeasure_sum_smul hw'_nn hw'_sum hP'
      have := isProbabilityMeasure_sum_smul hw'_nn hw'_sum hQ'
      have hih := ih w' hw'_nn hw'_sum hP' hQ'
      have hfactor_mul : ENNReal.ofReal r *
          ∑ i ∈ t, ENNReal.ofReal (w' i) * hellingerIntegral α (P i) (Q i) =
          ∑ i ∈ t, ENNReal.ofReal (w i) * hellingerIntegral α (P i) (Q i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hr_pos.le, mul_div_cancel₀ _ hr_pos.ne']
      have hfactor_meas : ∀ M : ι → Measure X, ∑ i ∈ t, ENNReal.ofReal (w i) • M i =
            ENNReal.ofReal r • ∑ i ∈ t, ENNReal.ofReal (w' i) • M i := fun M ↦ by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_smul, ← ENNReal.ofReal_mul hr_pos.le, mul_div_cancel₀ _ hr_pos.ne']
      calc ∑ i ∈ insert a t, ENNReal.ofReal (w i) * hellingerIntegral α (P i) (Q i)
          = ENNReal.ofReal (w a) * hellingerIntegral α (P a) (Q a) + ENNReal.ofReal r *
              ∑ i ∈ t, ENNReal.ofReal (w' i) * hellingerIntegral α (P i) (Q i) := by
              rw [Finset.sum_insert hat, hfactor_mul]
        _ ≤ ENNReal.ofReal (w a) * hellingerIntegral α (P a) (Q a) +
              ENNReal.ofReal r * hellingerIntegral α P' Q' := by gcongr
        _ ≤ hellingerIntegral α (ENNReal.ofReal (w a) • P a + ENNReal.ofReal r • P')
              (ENNReal.ofReal (w a) • Q a + ENNReal.ofReal r • Q') :=
              add_hellingerIntegral_le_smul_add_smul_of_nonneg hwa hr_pos.le
                (add_sub_cancel (w a) 1) hα₀ hα₁
        _ = hellingerIntegral α (∑ i ∈ insert a t, ENNReal.ofReal (w i) • P i)
              (∑ i ∈ insert a t, ENNReal.ofReal (w i) • Q i) := by
              rw [Finset.sum_insert hat, Finset.sum_insert hat, hfactor_meas P, hfactor_meas Q]

private lemma sum_mul_toReal_hellingerIntegral_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (P Q : ι → Measure X) (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hP : ∀ i ∈ s, IsProbabilityMeasure (P i)) (hQ : ∀ i ∈ s, IsProbabilityMeasure (Q i))
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∑ i ∈ s, w i * (hellingerIntegral α (P i) (Q i)).toReal ≤
      (hellingerIntegral α (∑ i ∈ s, ENNReal.ofReal (w i) • P i)
        (∑ i ∈ s, ENNReal.ofReal (w i) • Q i)).toReal := by
  have := isProbabilityMeasure_sum_smul hw_nn hw_sum hP
  have := isProbabilityMeasure_sum_smul hw_nn hw_sum hQ
  have hH := sum_mul_hellingerIntegral_le_sum s w P Q hw_nn hw_sum hP hQ hα₀ hα₁
  have htop : hellingerIntegral α (∑ i ∈ s, ENNReal.ofReal (w i) • P i)
      (∑ i ∈ s, ENNReal.ofReal (w i) • Q i) ≠ ∞ :=
    ((hellingerIntegral_le_one hα₁).trans_lt ENNReal.one_lt_top).ne
  have hreal := ENNReal.toReal_mono htop hH
  have hne : ∀ i ∈ s, ENNReal.ofReal (w i) * hellingerIntegral α (P i) (Q i) ≠ ∞ :=
    fun i hi ↦ by
      have := hP i hi; have := hQ i hi
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((hellingerIntegral_le_one hα₁).trans_lt ENNReal.one_lt_top).ne
  rw [ENNReal.toReal_sum hne] at hreal
  refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw_nn i hi)]

/-- **Finite-sum mixture convexity of squared Hellinger distance**:
$H^2\bigl(\sum_{i \in s} w_i P_i, \sum_{i \in s} w_i Q_i\bigr) \le
\sum_{i \in s} w_i H^2(P_i, Q_i)$. -/
theorem hellingerSq_sum_le_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (P Q : ι → Measure X)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hP : ∀ i ∈ s, IsProbabilityMeasure (P i)) (hQ : ∀ i ∈ s, IsProbabilityMeasure (Q i)) :
    hellingerSq (∑ i ∈ s, ENNReal.ofReal (w i) • P i) (∑ i ∈ s, ENNReal.ofReal (w i) • Q i) ≤
      ∑ i ∈ s, w i * hellingerSq (P i) (Q i) := by
  have hP_sum := isProbabilityMeasure_sum_smul hw_nn hw_sum hP
  have hQ_sum := isProbabilityMeasure_sum_smul hw_nn hw_sum hQ
  have hreal := sum_mul_toReal_hellingerIntegral_le s w P Q hw_nn hw_sum hP hQ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hpt : ∀ (A B : Measure X) [IsProbabilityMeasure A] [IsProbabilityMeasure B],
      (hellingerIntegral (1 / 2) A B).toReal = hellingerAffinity A B := fun A B _ _ ↦ by
    rw [← ehellingerAffinity_def, ehellingerAffinity_eq_ofReal_hellingerAffinity,
      ENNReal.toReal_ofReal (hellingerAffinity_nonneg _ _)]
  have haff_sum : ∑ i ∈ s, w i * hellingerAffinity (P i) (Q i) ≤
      hellingerAffinity (∑ i ∈ s, ENNReal.ofReal (w i) • P i)
        (∑ i ∈ s, ENNReal.ofReal (w i) • Q i) := by
    have hsum_eq : ∑ i ∈ s, w i * (hellingerIntegral (1 / 2) (P i) (Q i)).toReal =
        ∑ i ∈ s, w i * hellingerAffinity (P i) (Q i) :=
      Finset.sum_congr rfl fun i hi ↦ by have := hP i hi; have := hQ i hi; rw [hpt]
    rw [hsum_eq, hpt (∑ i ∈ s, ENNReal.ofReal (w i) • P i)
      (∑ i ∈ s, ENNReal.ofReal (w i) • Q i)] at hreal
    exact hreal
  have hsq_sum : ∑ i ∈ s, w i * hellingerSq (P i) (Q i) =
      2 * (1 - ∑ i ∈ s, w i * hellingerAffinity (P i) (Q i)) := by
    have hterm : ∀ i ∈ s, w i * hellingerSq (P i) (Q i) =
        2 * (w i - w i * hellingerAffinity (P i) (Q i)) := fun i hi ↦ by
      have := hP i hi; have := hQ i hi; rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hw_sum]
  rw [hsq_sum, hellingerSq_eq_two_mul_one_sub_hellingerAffinity]; linarith

/-- **Finite-sum mixture convexity of squared Hellinger distance against a fixed law**:
$H^2\bigl(\sum_{i \in s} w_i P_i, \nu\bigr) \le \sum_{i \in s} w_i H^2(P_i, \nu)$. -/
theorem hellingerSq_sum_const_le_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (P : ι → Measure X)
    (ν : Measure X) (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hP : ∀ i ∈ s, IsProbabilityMeasure (P i)) [IsProbabilityMeasure ν] :
    hellingerSq (∑ i ∈ s, ENNReal.ofReal (w i) • P i) ν ≤ ∑ i ∈ s, w i * hellingerSq (P i) ν := by
  have hν_sum : ∑ i ∈ s, ENNReal.ofReal (w i) • ν = ν := by
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg hw_nn, hw_sum, ENNReal.ofReal_one,
      one_smul]
  simpa [hν_sum] using hellingerSq_sum_le_sum s w P (fun _ ↦ ν) hw_nn hw_sum hP
    (fun _ _ ↦ inferInstance)

end FinsetMixtureConvexity

/-! ### Strict Jensen gap witness on `Bool` -/

section Witnesses

/-- **Strict Jensen gap witness on `Bool`**: for the uniform mixture $\rho$ over `Bool` and
$\kappa(\omega) = \delta_\omega$ with $\nu = \rho$,
$H^2(\kappa \circ \rho, \nu) = 0 < \int H^2(\kappa(\omega), \nu) \, d\rho(\omega)$. -/
theorem exists_bool_hellingerSq_comp_const_lt_integral :
    ∃ (ρ : Measure Bool) (κ : Kernel Bool Bool) (ν : Measure Bool),
      IsProbabilityMeasure ρ ∧ IsMarkovKernel κ ∧ IsProbabilityMeasure ν ∧
      hellingerSq (κ ∘ₘ ρ) ν < ∫ ω, hellingerSq (κ ω) ν ∂ρ := by
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let κ : Kernel Bool Bool := ⟨fun b ↦ Measure.dirac b, measurable_of_countable _⟩
  have hκ : IsMarkovKernel κ := ⟨fun b ↦ by dsimp [κ]; infer_instance⟩
  have hcomp : κ ∘ₘ ν = ν := by
    ext A hA; rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_fintype,
      Fintype.sum_bool]; simp [κ, ν, mul_comm]
  have hpos : ∀ b : Bool, 0 < hellingerSq (κ b) ν := fun b ↦ by
    have hne : κ b ≠ ν := fun heq ↦ by
      have hnb := congrArg (fun m : Measure Bool ↦ m {!b}) heq
      cases b <;> simp [κ, ν] at hnb <;> exact ENNReal.inv_ne_zero.2 (by simp) hnb.symm
    exact lt_of_le_of_ne (hellingerSq_nonneg _ _) (fun h0 ↦ hne (hellingerSq_eq_zero_iff.1 h0.symm))
  have hint : ∫ ω, hellingerSq (κ ω) ν ∂ν =
      (2⁻¹ : ℝ) * hellingerSq (κ true) ν + (2⁻¹ : ℝ) * hellingerSq (κ false) ν := by
    rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool]
    simp [ν, Measure.real, smul_eq_mul]
  refine ⟨ν, κ, ν, hν, hκ, hν, ?_⟩; rw [hcomp, hellingerSq_self, hint]
  exact add_pos (mul_pos (by norm_num) (hpos true)) (mul_pos (by norm_num) (hpos false))

end Witnesses

end InformationTheory
