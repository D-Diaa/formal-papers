module

public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Maurey's Empirical Method and Exact $L^2$ Monte Carlo Approximation

Develops the measure-theoretic formulation of Maurey's empirical sampling method for functions
represented as expectations $F(x) = \int_\Omega \varphi(x, \omega)\,\mu(\mathrm{d}\omega)$:

1. **Canonical Maurey definitions**: population mean `ProbabilityTheory.maureyMean`, $N$-sample
   empirical average `ProbabilityTheory.maureyEmpirical`, and $\pi$-averaged kernel variance
   `ProbabilityTheory.maureyVariance`, together with nonnegativity, iterated and product squared
   integral representations, $L^2(\pi)$ regularity of the mean, integrability of section variances,
   and the second-moment bound `ProbabilityTheory.maureyVariance_le_integral_sq` under
   `MemLp (Function.uncurry φ) 2 (π.prod μ)`.
2. **Exact pointwise and $L^2(\pi)$ empirical variance identities**: under i.i.d. sampling
   $P = \mu^{\otimes N}$ with $N > 0$, the exact pointwise identity
   $\mathbb{E}_P[(F(x) - \widehat{F}_N(x))^2] = \mathrm{Var}_\mu(\varphi(x, \cdot)) / N$,
   product-space integrability on $P \otimes \pi$, the Fubini $L^2(\pi)$ identity
   $\mathbb{E}_P[\|F - \widehat{F}_N\|_{L^2(\pi)}^2] = V_\pi(\varphi) / N$, and existence of an
   explicit $N$-point empirical realization achieving $\|F - \widehat{F}_N\|_{L^2(\pi)}^2 \le
   V_\pi(\varphi) / N$ (and $\le V / N$ whenever $V_\pi(\varphi) \le V$).
3. **Non-vacuity and sharpness witnesses**: exact $N = 2$ symmetric Bernoulli / Rademacher model on
   `Fin 2` with non-constant variance (`1` and `4`), exact $N = 4$ attainment of the rate equality,
   and an $N = 0$ sharpness counterexample where the $1 / N$ rate fails.

## Main declarations

* `ProbabilityTheory.maureyMean`, `ProbabilityTheory.maureyMean_def`,
  `ProbabilityTheory.maureyMean_apply`.
* `ProbabilityTheory.maureyEmpirical`, `ProbabilityTheory.maureyEmpirical_def`,
  `ProbabilityTheory.maureyEmpirical_apply`, `ProbabilityTheory.maureyEmpirical_zero`.
* `ProbabilityTheory.maureyVariance`, `ProbabilityTheory.maureyVariance_def`,
  `ProbabilityTheory.maureyVariance_nonneg`, `ProbabilityTheory.maureyVariance_eq_integral_sq`,
  `ProbabilityTheory.maureyVariance_eq_integral_prod_sq`,
  `ProbabilityTheory.maureyVariance_le_integral_sq`,
  `ProbabilityTheory.maureyVariance_le_integral_prod_sq`.
* `ProbabilityTheory.integral_maureyMean_sub_maureyEmpirical_sq`,
  `ProbabilityTheory.integrable_maureyMean_sub_maureyEmpirical_sq_prod`,
  `ProbabilityTheory.integral_integral_maureyMean_sub_maureyEmpirical_sq`,
  `ProbabilityTheory.exists_maureyEmpirical_integral_sq_le`,
  `ProbabilityTheory.exists_maureyEmpirical_integral_sq_le_of_le`,
  `ProbabilityTheory.exists_maureyEmpirical_integral_sq_le_integral_sq_div`.
* `ProbabilityTheory.exists_maurey_rademacher_finTwo_witness`,
  `ProbabilityTheory.exists_maurey_rademacher_finFour_attainment_witness`,
  `ProbabilityTheory.exists_maurey_zero_samples_counterexample`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Canonical Maurey empirical definitions and variance API -/

section Definitions

/-- The **Maurey population mean** of a kernel $\varphi : X \to \Omega \to \mathbb{R}$ under a
parameter measure $\mu$ on $\Omega$, defined at $x \in X$ by
$\int_\Omega \varphi(x, \omega)\,\mu(\mathrm{d}\omega)$. -/
noncomputable def maureyMean {X Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : X → Ω → ℝ) (x : X) : ℝ :=
  ∫ ω, φ x ω ∂μ

/-- Definitional expansion of `ProbabilityTheory.maureyMean`. -/
theorem maureyMean_def {X Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (φ : X → Ω → ℝ) :
    maureyMean μ φ = fun x ↦ ∫ ω, φ x ω ∂μ := rfl

/-- Evaluation formula for `ProbabilityTheory.maureyMean`. -/
@[simp, grind =]
theorem maureyMean_apply {X Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : X → Ω → ℝ) (x : X) :
    maureyMean μ φ x = ∫ ω, φ x ω ∂μ := rfl

/-- The **$N$-sample Maurey empirical approximation** of a kernel $\varphi : X \to \Omega \to
\mathbb{R}$ at parameter tuple $\omega_0, \dots, \omega_{N-1} \in \Omega$, defined at $x \in X$ by
$N^{-1} \sum_{i=0}^{N-1} \varphi(x, \omega_i)$ (vanishing when $N = 0$). -/
noncomputable def maureyEmpirical {X Ω : Type*} {N : ℕ} (φ : X → Ω → ℝ) (ωs : Fin N → Ω)
    (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, φ x (ωs i)

/-- Definitional expansion of `ProbabilityTheory.maureyEmpirical`. -/
theorem maureyEmpirical_def {X Ω : Type*} {N : ℕ} (φ : X → Ω → ℝ) (ωs : Fin N → Ω) :
    maureyEmpirical φ ωs = fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, φ x (ωs i) := rfl

/-- Evaluation formula for `ProbabilityTheory.maureyEmpirical`. -/
@[simp, grind =]
theorem maureyEmpirical_apply {X Ω : Type*} {N : ℕ} (φ : X → Ω → ℝ) (ωs : Fin N → Ω)
    (x : X) :
    maureyEmpirical φ ωs x = (N : ℝ)⁻¹ * ∑ i : Fin N, φ x (ωs i) := rfl

/-- At sample size $N = 0$, `ProbabilityTheory.maureyEmpirical` vanishes identically. -/
theorem maureyEmpirical_zero {X Ω : Type*} (φ : X → Ω → ℝ) (ωs : Fin 0 → Ω) (x : X) :
    maureyEmpirical φ ωs x = 0 := by
  simp [maureyEmpirical_apply]

/-- The **Maurey integrated variance** $V_\pi(\varphi) = \int_X \mathrm{Var}_\mu(\varphi(x,
\cdot))\,\pi(\mathrm{d}x)$ of a kernel $\varphi : X \to \Omega \to \mathbb{R}$ with respect to
input measure $\pi$ on $X$ and parameter measure $\mu$ on $\Omega$. -/
noncomputable def maureyVariance {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) (μ : Measure Ω) (φ : X → Ω → ℝ) : ℝ :=
  ∫ x, variance (φ x) μ ∂π

/-- Definitional expansion of `ProbabilityTheory.maureyVariance`. -/
theorem maureyVariance_def {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) (μ : Measure Ω) (φ : X → Ω → ℝ) :
    maureyVariance π μ φ = ∫ x, variance (φ x) μ ∂π := rfl

/-- Nonnegativity of `ProbabilityTheory.maureyVariance`. -/
theorem maureyVariance_nonneg {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) (μ : Measure Ω) (φ : X → Ω → ℝ) :
    0 ≤ maureyVariance π μ φ :=
  integral_nonneg fun _ ↦ variance_nonneg _ _

/-- Iterated squared-deviation formula for `ProbabilityTheory.maureyVariance` when almost every
section $\varphi(x, \cdot)$ is $\mu$-almost-everywhere measurable. -/
theorem maureyVariance_eq_integral_sq {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} {μ : Measure Ω} {φ : X → Ω → ℝ}
    (hφ : ∀ᵐ x ∂π, AEMeasurable (φ x) μ) :
    maureyVariance π μ φ = ∫ x, ∫ ω, (φ x ω - maureyMean μ φ x) ^ 2 ∂μ ∂π := by
  rw [maureyVariance_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ] with x hx
  exact variance_eq_integral hx

/-- Iterated squared-deviation formula for `ProbabilityTheory.maureyVariance` when
`Function.uncurry φ` is $(\pi \otimes \mu)$-almost-everywhere strongly measurable and $\mu$ is
$s$-finite. -/
theorem maureyVariance_eq_integral_sq_of_aestronglyMeasurable {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {π : Measure X} {μ : Measure Ω} [SFinite μ] {φ : X → Ω → ℝ}
    (hφ : AEStronglyMeasurable (Function.uncurry φ) (π.prod μ)) :
    maureyVariance π μ φ = ∫ x, ∫ ω, (φ x ω - maureyMean μ φ x) ^ 2 ∂μ ∂π :=
  maureyVariance_eq_integral_sq (hφ.prodMk_left.mono fun _ hx ↦ hx.aemeasurable)

private lemma ae_memLp_section_of_memLp_prod {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {π : Measure X} {μ : Measure Ω} [SFinite μ] {φ : X → Ω → ℝ}
    (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ)) :
    ∀ᵐ x ∂π, MemLp (φ x) 2 μ := by
  have hsq : Integrable (fun z : X × Ω ↦ (Function.uncurry φ z) ^ 2) (π.prod μ) :=
    (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).1 hφ
  have hsq_sec : ∀ᵐ x ∂π, Integrable (fun ω ↦ φ x ω ^ 2) μ :=
    ((integrable_prod_iff hsq.aestronglyMeasurable).mp hsq).1
  filter_upwards [hφ.aestronglyMeasurable.prodMk_left, hsq_sec] with x hx_m hx_sq
  exact (memLp_two_iff_integrable_sq hx_m).2 hx_sq

/-- If $\varphi \in L^2(\pi \otimes \mu)$ and $\mu$ is a probability measure, then the Maurey mean
`ProbabilityTheory.maureyMean μ φ` belongs to $L^2(\pi)$. -/
theorem memLp_maureyMean {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : X → Ω → ℝ}
    (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ)) :
    MemLp (maureyMean μ φ) 2 π := by
  have hmean_m : AEStronglyMeasurable (maureyMean μ φ) π :=
    hφ.aestronglyMeasurable.integral_prod_right'
  have hsq : Integrable (fun z : X × Ω ↦ (Function.uncurry φ z) ^ 2) (π.prod μ) :=
    (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).1 hφ
  have hiter_sq : Integrable (fun x ↦ ∫ ω, φ x ω ^ 2 ∂μ) π := hsq.integral_prod_left
  refine (memLp_two_iff_integrable_sq hmean_m).2 ?_
  refine hiter_sq.mono' (hmean_m.pow 2) ?_
  filter_upwards [ae_memLp_section_of_memLp_prod hφ] with x hx
  have hvar : 0 ≤ variance (φ x) μ := variance_nonneg _ _
  rw [variance_eq_sub hx] at hvar
  simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.pow_apply, maureyMean_apply] using
    sub_nonneg.mp hvar

/-- If $\varphi \in L^2(\pi \otimes \mu)$ and $\mu$ is a probability measure, then the section
variance $x \mapsto \mathrm{Var}_\mu(\varphi(x, \cdot))$ is $\pi$-integrable. -/
theorem integrable_variance_of_memLp_prod {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : X → Ω → ℝ}
    (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ)) :
    Integrable (fun x ↦ variance (φ x) μ) π := by
  have hsq : Integrable (fun z : X × Ω ↦ (Function.uncurry φ z) ^ 2) (π.prod μ) :=
    (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).1 hφ
  have hiter_sq : Integrable (fun x ↦ ∫ ω, φ x ω ^ 2 ∂μ) π := hsq.integral_prod_left
  have hmean_sq : Integrable (fun x ↦ maureyMean μ φ x ^ 2) π :=
    (memLp_two_iff_integrable_sq (memLp_maureyMean hφ).aestronglyMeasurable).1
      (memLp_maureyMean hφ)
  refine (hiter_sq.sub hmean_sq).congr ?_
  filter_upwards [ae_memLp_section_of_memLp_prod hφ] with x hx
  exact (variance_eq_sub hx).symm

/-- Product-space squared-deviation representation of `ProbabilityTheory.maureyVariance` for
$\varphi \in L^2(\pi \otimes \mu)$ with $\pi$ $s$-finite and $\mu$ a probability measure. -/
theorem maureyVariance_eq_integral_prod_sq {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} {μ : Measure Ω} [SFinite π] [IsProbabilityMeasure μ] {φ : X → Ω → ℝ}
    (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ)) :
    maureyVariance π μ φ = ∫ z : X × Ω, (φ z.1 z.2 - maureyMean μ φ z.1) ^ 2 ∂(π.prod μ) := by
  have hdiff : MemLp (fun z : X × Ω ↦ φ z.1 z.2 - maureyMean μ φ z.1) 2 (π.prod μ) :=
    hφ.sub ((memLp_maureyMean hφ).comp_fst μ)
  have hint : Integrable (fun z : X × Ω ↦ (φ z.1 z.2 - maureyMean μ φ z.1) ^ 2) (π.prod μ) :=
    (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).1 hdiff
  rw [maureyVariance_eq_integral_sq_of_aestronglyMeasurable hφ.aestronglyMeasurable,
    integral_prod _ hint]

/-- Upper bound `ProbabilityTheory.maureyVariance π μ φ ≤ ∫ x, ∫ ω, φ x ω ^ 2 ∂μ ∂π` when
$\varphi \in L^2(\pi \otimes \mu)$ and $\mu$ is a probability measure. -/
theorem maureyVariance_le_integral_sq {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : X → Ω → ℝ}
    (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ)) :
    maureyVariance π μ φ ≤ ∫ x, ∫ ω, φ x ω ^ 2 ∂μ ∂π := by
  have hsq : Integrable (fun z : X × Ω ↦ (Function.uncurry φ z) ^ 2) (π.prod μ) :=
    (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).1 hφ
  rw [maureyVariance_def]
  refine integral_mono_ae (integrable_variance_of_memLp_prod hφ) hsq.integral_prod_left ?_
  filter_upwards [hφ.aestronglyMeasurable.prodMk_left] with x hx
  exact variance_le_expectation_sq hx

/-- Product-integral upper bound `ProbabilityTheory.maureyVariance π μ φ ≤
∫ z, (Function.uncurry φ z) ^ 2 ∂(π.prod μ)` when $\varphi \in L^2(\pi \otimes \mu)$ with
$\pi$ $s$-finite and $\mu$ a probability measure. -/
theorem maureyVariance_le_integral_prod_sq {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} {μ : Measure Ω} [SFinite π] [IsProbabilityMeasure μ] {φ : X → Ω → ℝ}
    (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ)) :
    maureyVariance π μ φ ≤ ∫ z : X × Ω, (Function.uncurry φ z) ^ 2 ∂(π.prod μ) := by
  have hsq : Integrable (fun z : X × Ω ↦ (Function.uncurry φ z) ^ 2) (π.prod μ) :=
    (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).1 hφ
  rw [integral_prod _ hsq]
  exact maureyVariance_le_integral_sq hφ

end Definitions

/-! ### Exact pointwise and $L^2(\pi)$ empirical variance identities -/

section EmpiricalRate

/-- **Pointwise exact Maurey empirical variance identity**: for any $N > 0$ and any $x \in X$ with
$\varphi(x, \cdot) \in L^2(\mu)$ on a probability space $(\Omega, \mu)$, the expected squared
empirical error under $P = \mu^{\otimes N}$ equals $\mathrm{Var}_\mu(\varphi(x, \cdot)) / N$. -/
theorem integral_maureyMean_sub_maureyEmpirical_sq {X Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {φ : X → Ω → ℝ}
    {x : X} (hx : MemLp (φ x) 2 μ) :
    ∫ ωs, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2
        ∂(Measure.pi fun _ : Fin N ↦ μ) =
      variance (φ x) μ / N := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  set P : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ μ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcoord : ∀ i : Fin N, MemLp (fun ωs : Fin N → Ω ↦ (N : ℝ)⁻¹ * φ x (ωs i)) 2 P :=
    fun i ↦ (hx.const_mul (N : ℝ)⁻¹).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin N ↦ μ) i)
  have hemp_eq : (fun ωs : Fin N → Ω ↦ maureyEmpirical φ ωs x) =
      ∑ i : Fin N, fun ωs : Fin N → Ω ↦ (N : ℝ)⁻¹ * φ x (ωs i) := by
    ext ωs
    simp [maureyEmpirical_apply, mul_sum]
  have hemp_memLp : MemLp (fun ωs : Fin N → Ω ↦ maureyEmpirical φ ωs x) 2 P := by
    rw [hemp_eq]
    exact memLp_finsetSum' univ fun i _ ↦ hcoord i
  have hemp_mean : ∫ ωs, maureyEmpirical φ ωs x ∂P = maureyMean μ φ x := by
    simp only [maureyEmpirical_apply]
    rw [integral_const_mul, integral_finsetSum univ fun i _ ↦
      integrable_comp_eval (hx.integrable one_le_two)]
    simp_rw [integral_comp_eval (μ := fun _ : Fin N ↦ μ) hx.aestronglyMeasurable,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hNpos.ne', one_mul, maureyMean_apply]
  have hvar_eq : variance (fun ωs : Fin N → Ω ↦ maureyEmpirical φ ωs x) P =
      variance (φ x) μ / N := by
    rw [hemp_eq, variance_sum_pi (fun _ : Fin N ↦ hx.const_mul (N : ℝ)⁻¹)]
    simp only [variance_const_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  calc ∫ ωs, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂P
      = ∫ ωs, (maureyEmpirical φ ωs x - ∫ ωs', maureyEmpirical φ ωs' x ∂P) ^ 2 ∂P := by
        refine integral_congr_ae (.of_forall fun ωs ↦ ?_)
        dsimp only
        rw [hemp_mean, sub_sq_comm]
    _ = variance (fun ωs : Fin N → Ω ↦ maureyEmpirical φ ωs x) P :=
        (variance_eq_integral hemp_memLp.aemeasurable).symm
    _ = variance (φ x) μ / N := hvar_eq

/-- Product-space integrability on $(\Omega^N \times X, \mu^{\otimes N} \otimes \pi)$ of the
squared Maurey empirical error $(F(x) - \widehat{F}_N(x))^2$ whenever
$\varphi \in L^2(\pi \otimes \mu)$ with $\pi$ $s$-finite and $\mu$ a probability measure. -/
theorem integrable_maureyMean_sub_maureyEmpirical_sq_prod {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {π : Measure X} {μ : Measure Ω} [SFinite π] [IsProbabilityMeasure μ]
    (N : ℕ) {φ : X → Ω → ℝ} (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ)) :
    Integrable (fun z : (Fin N → Ω) × X ↦ (maureyMean μ φ z.2 - maureyEmpirical φ z.1 z.2) ^ 2)
      ((Measure.pi fun _ : Fin N ↦ μ).prod π) := by
  set P : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ μ
  have hmean_prod : MemLp (fun z : (Fin N → Ω) × X ↦ maureyMean μ φ z.2) 2 (P.prod π) :=
    (memLp_maureyMean hφ).comp_snd P
  have hcoord : ∀ i : Fin N, MemLp (fun z : (Fin N → Ω) × X ↦ φ z.2 (z.1 i)) 2 (P.prod π) := by
    intro i
    have hmp : MeasurePreserving (fun z : (Fin N → Ω) × X ↦ (z.2, z.1 i))
        (P.prod π) (π.prod μ) :=
      (Measure.measurePreserving_swap (μ := μ) (ν := π)).comp
        ((measurePreserving_eval (fun _ : Fin N ↦ μ) i).prod (MeasurePreserving.id π))
    exact hφ.comp_measurePreserving hmp
  have hemp_eq : (fun z : (Fin N → Ω) × X ↦ maureyEmpirical φ z.1 z.2) =
      fun z ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, φ z.2 (z.1 i) := by
    ext z; exact maureyEmpirical_apply φ z.1 z.2
  have hsum_memLp : MemLp (fun z : (Fin N → Ω) × X ↦ ∑ i : Fin N, φ z.2 (z.1 i)) 2 (P.prod π) := by
    have hfun : (fun z : (Fin N → Ω) × X ↦ ∑ i : Fin N, φ z.2 (z.1 i)) =
        ∑ i : Fin N, fun z : (Fin N → Ω) × X ↦ φ z.2 (z.1 i) := by
      ext z; simp only [Finset.sum_apply]
    rw [hfun]
    exact memLp_finsetSum' univ fun i _ ↦ hcoord i
  have hemp_prod : MemLp (fun z : (Fin N → Ω) × X ↦ maureyEmpirical φ z.1 z.2) 2 (P.prod π) := by
    rw [hemp_eq]
    exact hsum_memLp.const_mul (N : ℝ)⁻¹
  have hdiff : MemLp (fun z : (Fin N → Ω) × X ↦
      maureyMean μ φ z.2 - maureyEmpirical φ z.1 z.2) 2 (P.prod π) :=
    hmean_prod.sub hemp_prod
  exact (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).1 hdiff

/-- **Joint $L^2(\pi)$ exact Maurey empirical variance identity**: for any $N > 0$ and any
$\varphi \in L^2(\pi \otimes \mu)$ with $\pi$ $s$-finite and $\mu$ a probability measure,
$\mathbb{E}_{\omega \sim \mu^{\otimes N}}\bigl[\int_X (F(x) - \widehat{F}_N(x))^2\,
\pi(\mathrm{d}x)\bigr] = V_\pi(\varphi) / N$. -/
theorem integral_integral_maureyMean_sub_maureyEmpirical_sq {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {π : Measure X} {μ : Measure Ω} [SFinite π] [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {φ : X → Ω → ℝ} (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ)) :
    ∫ ωs, (∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π)
        ∂(Measure.pi fun _ : Fin N ↦ μ) =
      maureyVariance π μ φ / N := by
  set P : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ μ
  have hint := integrable_maureyMean_sub_maureyEmpirical_sq_prod N hφ
  calc ∫ ωs, (∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π) ∂P
      = ∫ z : (Fin N → Ω) × X, (maureyMean μ φ z.2 - maureyEmpirical φ z.1 z.2) ^ 2
          ∂(P.prod π) := (integral_prod _ hint).symm
    _ = ∫ x, (∫ ωs, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂P) ∂π :=
        integral_prod_symm _ hint
    _ = ∫ x, variance (φ x) μ / N ∂π := by
        refine integral_congr_ae ?_
        filter_upwards [ae_memLp_section_of_memLp_prod hφ] with x hx
        exact integral_maureyMean_sub_maureyEmpirical_sq hN hx
    _ = maureyVariance π μ φ / N := by
        rw [integral_div, maureyVariance_def]

/-- **Existence of an $N$-point Maurey empirical realization**: for any $N > 0$ and
$\varphi \in L^2(\pi \otimes \mu)$ with $\pi$ $s$-finite and $\mu$ a probability measure, there
exists a parameter tuple $\omega_0, \dots, \omega_{N-1} \in \Omega$ satisfying
$\int_X (F(x) - \widehat{F}_N(x))^2\,\pi(\mathrm{d}x) \le V_\pi(\varphi) / N$. -/
theorem exists_maureyEmpirical_integral_sq_le {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {π : Measure X} {μ : Measure Ω} [SFinite π] [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {φ : X → Ω → ℝ} (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ)) :
    ∃ ωs : Fin N → Ω,
      (∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π) ≤ maureyVariance π μ φ / N := by
  have hint : Integrable (fun ωs : Fin N → Ω ↦
      ∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π) (Measure.pi fun _ : Fin N ↦ μ) :=
    (integrable_maureyMean_sub_maureyEmpirical_sq_prod N hφ).integral_prod_left
  obtain ⟨ωs, hωs⟩ := exists_le_integral hint
  exact ⟨ωs, hωs.trans_eq (integral_integral_maureyMean_sub_maureyEmpirical_sq hN hφ)⟩

/-- Corollary of `ProbabilityTheory.exists_maureyEmpirical_integral_sq_le` for any variance upper
bound $V_\pi(\varphi) \le V$: there exists $\omega \in \Omega^N$ with
$\int_X (F(x) - \widehat{F}_N(x))^2\,\pi(\mathrm{d}x) \le V / N$. -/
theorem exists_maureyEmpirical_integral_sq_le_of_le {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {π : Measure X} {μ : Measure Ω} [SFinite π] [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {φ : X → Ω → ℝ} (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ))
    {V : ℝ} (hV : maureyVariance π μ φ ≤ V) :
    ∃ ωs : Fin N → Ω,
      (∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π) ≤ V / N := by
  obtain ⟨ωs, hωs⟩ := exists_maureyEmpirical_integral_sq_le hN hφ
  exact ⟨ωs, hωs.trans (div_le_div_of_nonneg_right hV (Nat.cast_nonneg N))⟩

/-- Second-moment corollary of `ProbabilityTheory.exists_maureyEmpirical_integral_sq_le`:
there exists $\omega \in \Omega^N$ achieving
$\int_X (F(x) - \widehat{F}_N(x))^2\,\pi(\mathrm{d}x) \le
N^{-1} \int_X \int_\Omega \varphi(x, \omega)^2\,\mu(\mathrm{d}\omega)\,\pi(\mathrm{d}x)$. -/
theorem exists_maureyEmpirical_integral_sq_le_integral_sq_div {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {π : Measure X} {μ : Measure Ω} [SFinite π] [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {φ : X → Ω → ℝ} (hφ : MemLp (Function.uncurry φ) 2 (π.prod μ)) :
    ∃ ωs : Fin N → Ω,
      (∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π) ≤
        (∫ x, ∫ ω, φ x ω ^ 2 ∂μ ∂π) / N :=
  exists_maureyEmpirical_integral_sq_le_of_le hN hφ (maureyVariance_le_integral_sq hφ)

end EmpiricalRate

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma bernoulli_rademacher_variance (a c : ℝ) (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    let μ : Measure Bool := bernoulliMeasure true false p
    let f : Bool → ℝ := fun b ↦ a + c * (if b then 1 else -1)
    ∫ b, f b ∂μ = a ∧ variance f μ = c ^ 2 := by
  intro μ f
  have hm : ∫ b, f b ∂μ = a := by
    rw [integral_bernoulliMeasure]
    simp only [f, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, hp]
    ring
  refine ⟨hm, ?_⟩
  rw [variance_eq_integral (Measurable.of_discrete.aemeasurable), integral_bernoulliMeasure]
  simp only [f, hm, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, hp]
  ring

private lemma rademacher_finTwo_bound (a₀ a₁ c₀ c₁ : ℝ) (x : Fin 2) (b : Bool) :
    |(if x = 0 then a₀ else a₁) + (if x = 0 then c₀ else c₁) * (if b then 1 else -1)| ≤
      max (|a₀| + |c₀|) (|a₁| + |c₁|) := by
  calc |(if x = 0 then a₀ else a₁) + (if x = 0 then c₀ else c₁) * (if b then 1 else -1)|
      ≤ |if x = 0 then a₀ else a₁| + |(if x = 0 then c₀ else c₁) * (if b then 1 else -1)| :=
        abs_add_le _ _
    _ = |if x = 0 then a₀ else a₁| + |if x = 0 then c₀ else c₁| := by
        rw [abs_mul]; cases b <;> simp
    _ ≤ max (|a₀| + |c₀|) (|a₁| + |c₁|) := by
        fin_cases x <;> simp

private lemma rademacher_finTwo_stats (a₀ a₁ c₀ c₁ : ℝ) (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    let π : Measure (Fin 2) := bernoulliMeasure 0 1 p
    let μ : Measure Bool := bernoulliMeasure true false p
    let φ : Fin 2 → Bool → ℝ :=
      fun x b ↦ (if x = 0 then a₀ else a₁) + (if x = 0 then c₀ else c₁) * (if b then 1 else -1)
    MemLp (Function.uncurry φ) 2 (π.prod μ) ∧
      (∀ x : Fin 2, MemLp (φ x) 2 μ) ∧
      maureyMean μ φ 0 = a₀ ∧ maureyMean μ φ 1 = a₁ ∧
      variance (φ 0) μ = c₀ ^ 2 ∧ variance (φ 1) μ = c₁ ^ 2 ∧
      maureyVariance π μ φ = (c₀ ^ 2 + c₁ ^ 2) / 2 := by
  intro π μ φ
  have hmem : MemLp (Function.uncurry φ) 2 (π.prod μ) :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      (max (|a₀| + |c₀|) (|a₁| + |c₁|)) (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact rademacher_finTwo_bound a₀ a₁ c₀ c₁ z.1 z.2)
  have hsec : ∀ x : Fin 2, MemLp (φ x) 2 μ := fun x ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      (max (|a₀| + |c₀|) (|a₁| + |c₁|)) (.of_forall fun b ↦ by
        simpa only [Real.norm_eq_abs] using rademacher_finTwo_bound a₀ a₁ c₀ c₁ x b)
  have hv0 := bernoulli_rademacher_variance a₀ c₀ p hp
  have hv1 := bernoulli_rademacher_variance a₁ c₁ p hp
  have hφ0 : φ 0 = fun b ↦ a₀ + c₀ * (if b then 1 else -1) := by ext b; simp [φ]
  have hφ1 : φ 1 = fun b ↦ a₁ + c₁ * (if b then 1 else -1) := by ext b; simp [φ]
  have hm0 : maureyMean μ φ 0 = a₀ := by
    change ∫ b, φ 0 b ∂(bernoulliMeasure true false p) = a₀
    rw [hφ0]; exact hv0.1
  have hm1 : maureyMean μ φ 1 = a₁ := by
    change ∫ b, φ 1 b ∂(bernoulliMeasure true false p) = a₁
    rw [hφ1]; exact hv1.1
  have hvar0 : variance (φ 0) μ = c₀ ^ 2 := by
    change variance (φ 0) (bernoulliMeasure true false p) = c₀ ^ 2
    rw [hφ0]; exact hv0.2
  have hvar1 : variance (φ 1) μ = c₁ ^ 2 := by
    change variance (φ 1) (bernoulliMeasure true false p) = c₁ ^ 2
    rw [hφ1]; exact hv1.2
  have hmVar : maureyVariance π μ φ = (c₀ ^ 2 + c₁ ^ 2) / 2 := by
    rw [maureyVariance_def]
    change ∫ x, variance (φ x) μ ∂(bernoulliMeasure 0 1 p) = (c₀ ^ 2 + c₁ ^ 2) / 2
    rw [integral_bernoulliMeasure, hvar0, hvar1]
    simp only [smul_eq_mul, hp]
    ring
  exact ⟨hmem, hsec, hm0, hm1, hvar0, hvar1, hmVar⟩

/-- **Positive exact witness at $N = 2$ on `Fin 2` and symmetric Bernoulli `Bool`**:
for $\varphi(x, b) = (1 + x) \cdot (\pm 1)$ on `Fin 2 × Bool` under uniform Bernoulli laws,
the section variances are non-constant ($1$ and $4$), $V_\pi(\varphi) = 5/2 > 0$, both the
pointwise identities ($1/2$ and $2$) and the joint $L^2(\pi)$ identity ($5/4$) hold with exact
equality, and `![true, false]` achieves zero error $\le 5/4$. -/
theorem exists_maurey_rademacher_finTwo_witness :
    ∃ (π : Measure (Fin 2)) (_ : IsProbabilityMeasure π)
      (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (φ : Fin 2 → Bool → ℝ),
      MemLp (Function.uncurry φ) 2 (π.prod μ) ∧
      variance (φ 0) μ = 1 ∧ variance (φ 1) μ = 4 ∧ maureyVariance π μ φ = 5 / 2 ∧
      (∫ ωs, (maureyMean μ φ 0 - maureyEmpirical φ ωs 0) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μ) = 1 / 2) ∧
      (∫ ωs, (maureyMean μ φ 1 - maureyEmpirical φ ωs 1) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μ) = 2) ∧
      (∫ ωs, (∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π)
        ∂(Measure.pi fun _ : Fin 2 ↦ μ) = maureyVariance π μ φ / 2) ∧
      (∫ ωs, (∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π)
        ∂(Measure.pi fun _ : Fin 2 ↦ μ) = 5 / 4) ∧
      (∫ x, (maureyMean μ φ x - maureyEmpirical φ ![true, false] x) ^ 2 ∂π = 0 ∧
        ∫ x, (maureyMean μ φ x - maureyEmpirical φ ![true, false] x) ^ 2 ∂π ≤
          maureyVariance π μ φ / 2) := by
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let π : Measure (Fin 2) := bernoulliMeasure 0 1 pHalf
  let μ : Measure Bool := bernoulliMeasure true false pHalf
  let φ : Fin 2 → Bool → ℝ := fun x b ↦
    (if x = 0 then (0 : ℝ) else 0) + (if x = 0 then (1 : ℝ) else 2) * (if b then 1 else -1)
  obtain ⟨hφ_mem, hsec, hm0, hm1, hvar0, hvar1, hmVar⟩ :=
    rademacher_finTwo_stats 0 0 1 2 pHalf rfl
  have hvar0' : variance (φ 0) μ = 1 := by rw [hvar0]; norm_num
  have hvar1' : variance (φ 1) μ = 4 := by rw [hvar1]; norm_num
  have hmVar' : maureyVariance π μ φ = 5 / 2 := by rw [hmVar]; norm_num
  have hpt0 :=
    integral_maureyMean_sub_maureyEmpirical_sq (N := 2) (φ := φ) (x := 0) (by decide) (hsec 0)
  have hpt1 :=
    integral_maureyMean_sub_maureyEmpirical_sq (N := 2) (φ := φ) (x := 1) (by decide) (hsec 1)
  have hjoint := integral_integral_maureyMean_sub_maureyEmpirical_sq (N := 2) (by decide) hφ_mem
  have hreal0 : ∫ x, (maureyMean μ φ x - maureyEmpirical φ ![true, false] x) ^ 2 ∂π = 0 := by
    change ∫ x, (maureyMean μ φ x - maureyEmpirical φ ![true, false] x) ^ 2
        ∂(bernoulliMeasure 0 1 pHalf) = 0
    rw [integral_bernoulliMeasure]
    have he0 : maureyEmpirical φ ![true, false] 0 = 0 := by
      simp [maureyEmpirical_apply, Fin.sum_univ_two, φ]
    have he1 : maureyEmpirical φ ![true, false] 1 = 0 := by
      simp [maureyEmpirical_apply, Fin.sum_univ_two, φ]
    rw [hm0, hm1, he0, he1]; simp
  refine ⟨π, inferInstance, μ, inferInstance, φ, hφ_mem, hvar0', hvar1', hmVar', ?_, ?_, hjoint,
    ?_, hreal0, ?_⟩
  · rw [hpt0, hvar0']; norm_num
  · rw [hpt1, hvar1']; norm_num
  · rw [hjoint, hmVar']; norm_num
  · rw [hreal0, hmVar']; norm_num

/-- **Exact $N = 4$ attainment witness**: on the same non-constant-variance Rademacher kernel on
`Fin 2 × Bool`, the 4-point tuple `![true, true, true, false]` attains exact equality
$\int_X (F(x) - \widehat{F}_4(x))^2\,\pi(\mathrm{d}x) = V_\pi(\varphi) / 4 = 5 / 8$ with
$V_\pi(\varphi) = 5 / 2 > 0$. -/
theorem exists_maurey_rademacher_finFour_attainment_witness :
    ∃ (π : Measure (Fin 2)) (_ : IsProbabilityMeasure π)
      (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (φ : Fin 2 → Bool → ℝ) (ωs : Fin 4 → Bool),
      0 < maureyVariance π μ φ ∧
      ∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π = maureyVariance π μ φ / 4 := by
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let π : Measure (Fin 2) := bernoulliMeasure 0 1 pHalf
  let μ : Measure Bool := bernoulliMeasure true false pHalf
  let φ : Fin 2 → Bool → ℝ := fun x b ↦
    (if x = 0 then (0 : ℝ) else 0) + (if x = 0 then (1 : ℝ) else 2) * (if b then 1 else -1)
  let ωs : Fin 4 → Bool := ![true, true, true, false]
  obtain ⟨_, _, hm0, hm1, _, _, hmVar⟩ := rademacher_finTwo_stats 0 0 1 2 pHalf rfl
  have hmVar' : maureyVariance π μ φ = 5 / 2 := by rw [hmVar]; norm_num
  have herr : ∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π = 5 / 8 := by
    change ∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2
        ∂(bernoulliMeasure 0 1 pHalf) = 5 / 8
    rw [integral_bernoulliMeasure]
    have he0 : maureyEmpirical φ ωs 0 = 1 / 2 := by
      simp [maureyEmpirical_apply, Fin.sum_univ_four, ωs, φ]; norm_num
    have he1 : maureyEmpirical φ ωs 1 = 1 := by
      simp [maureyEmpirical_apply, Fin.sum_univ_four, ωs, φ]; norm_num
    rw [hm0, hm1, he0, he1]; simp only [smul_eq_mul, pHalf]; norm_num
  refine ⟨π, inferInstance, μ, inferInstance, φ, ωs, by rw [hmVar']; norm_num, ?_⟩
  rw [herr, hmVar']; norm_num

/-- **Sharpness counterexample at $N = 0$**: on `Fin 2 × Bool` with uniform Bernoulli measures and
the $L^2(\pi \otimes \mu)$ kernel $\varphi_0(x, b) = (1 + x) + (\pm 1)$ of strictly positive
Maurey variance $V_\pi(\varphi_0) = 1 > 0$, every $0$-sample empirical approximation vanishes while
the $L^2(\pi)$ error equals $5/2 > 0 = V_\pi(\varphi_0) / 0$, refuting both the realization bound
and the expectation identity when $0 < N$ is dropped. -/
theorem exists_maurey_zero_samples_counterexample :
    ∃ (π : Measure (Fin 2)) (_ : IsProbabilityMeasure π)
      (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (φ : Fin 2 → Bool → ℝ),
      MemLp (Function.uncurry φ) 2 (π.prod μ) ∧ 0 < maureyVariance π μ φ ∧
      (∀ ωs : Fin 0 → Bool,
        maureyVariance π μ φ / (0 : ℕ) <
          ∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π) ∧
      maureyVariance π μ φ / (0 : ℕ) <
        ∫ ωs, (∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π)
          ∂(Measure.pi fun _ : Fin 0 ↦ μ) := by
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let π : Measure (Fin 2) := bernoulliMeasure 0 1 pHalf
  let μ : Measure Bool := bernoulliMeasure true false pHalf
  let φ : Fin 2 → Bool → ℝ := fun x b ↦
    (if x = 0 then (1 : ℝ) else 2) + (if x = 0 then (1 : ℝ) else 1) * (if b then 1 else -1)
  obtain ⟨hφ_mem, _, hm0, hm1, _, _, hmVar⟩ := rademacher_finTwo_stats 1 2 1 1 pHalf rfl
  have hmVar' : maureyVariance π μ φ = 1 := by rw [hmVar]; norm_num
  have hpt : ∀ ωs : Fin 0 → Bool,
      ∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π = 5 / 2 := fun ωs ↦ by
    change ∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2
        ∂(bernoulliMeasure 0 1 pHalf) = 5 / 2
    simp_rw [maureyEmpirical_zero, sub_zero]
    rw [integral_bernoulliMeasure, hm0, hm1]; simp only [smul_eq_mul, pHalf]; norm_num
  have hexp : ∫ ωs, (∫ x, (maureyMean μ φ x - maureyEmpirical φ ωs x) ^ 2 ∂π)
      ∂(Measure.pi fun _ : Fin 0 ↦ μ) = 5 / 2 := by
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  refine ⟨π, inferInstance, μ, inferInstance, φ, hφ_mem, by rw [hmVar']; norm_num, fun ωs ↦ ?_, ?_⟩
  · rw [hpt ωs, hmVar']; norm_num
  · rw [hexp, hmVar']; norm_num

end Witnesses

end ProbabilityTheory
