module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy

import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Product Gibbs States and Separable Equipartition

This module establishes the factorization of Gibbs equilibrium states, partition functions,
logarithmic partition functions, Helmholtz free energies, expected internal energies, energy
variances, and essential ground-state infima across binary and finite indexed product spaces for
separable (non-interacting) Hamiltonians:

1. **Binary product factorization**: for separable Hamiltonians $H(x_1, x_2) = H_1(x_1) + H_2(x_2)$
   against a product reference measure $\nu_1 \otimes \nu_2$, coordinatewise Boltzmann
   integrability implies joint Boltzmann integrability (`MeasureTheory.integrable_exp_add_prod`),
   multiplicativity of the partition function (`MeasureTheory.gibbsPartition_add_prod`), additivity
   of the logarithmic partition function (`MeasureTheory.logPartition_add_prod`) and Helmholtz free
   energy (`MeasureTheory.helmholtzFreeEnergy_add_prod`), tensorization of the Gibbs measure
   (`MeasureTheory.gibbsMeasure_add_prod`), and additivity of expected energy, $L^2$ regularity,
   and energy variance (`MeasureTheory.integrable_add_gibbsMeasure_prod`,
   `MeasureTheory.integral_add_gibbsMeasure_prod`, `MeasureTheory.memLp_two_add_gibbsMeasure_prod`,
   `MeasureTheory.variance_add_gibbsMeasure_prod`).
2. **Finite indexed product factorization**: for finite families of $\sigma$-finite reference
   measures $(\nu_i)_{i \in \iota}$ and separable Hamiltonians
   $H(x) = \sum_{i \in \iota} H_i(x_i)$ against `Measure.pi ν`, coordinatewise Boltzmann
   integrability implies joint Boltzmann integrability (`MeasureTheory.integrable_exp_sum_pi`),
   product factorization of the partition function (`MeasureTheory.gibbsPartition_sum_pi`),
   additivity of the logarithmic partition function (`MeasureTheory.logPartition_sum_pi`) and
   Helmholtz free energy (`MeasureTheory.helmholtzFreeEnergy_sum_pi`), product factorization of the
   Gibbs measure (`MeasureTheory.gibbsMeasure_sum_pi`), and additivity of expected energy, $L^2$
   regularity, and energy variance across subsystems
   (`MeasureTheory.integrable_sum_gibbsMeasure_pi`, `MeasureTheory.integral_sum_gibbsMeasure_pi`,
   `MeasureTheory.memLp_two_sum_gibbsMeasure_pi`, `MeasureTheory.variance_sum_gibbsMeasure_pi`).
3. **Essential infima of separable sums and interaction counterexamples**: when coordinate
   Hamiltonians have finite essential infima $c_i \in \mathbb{R}$, the separable sum on
   $\nu_1 \otimes \nu_2$ or `Measure.pi ν` has essential infimum equal to the sum of the coordinate
   essential infima (`MeasureTheory.essInf_coe_add_prod`, `MeasureTheory.essInf_coe_sum_pi`). On
   the two-spin carrier `Bool × Bool` with counting reference measure, an explicit additive spin
   Hamiltonian factors as a product of single-spin Gibbs measures
   (`MeasureTheory.gibbsMeasure_bool_prod_additive`), whereas the ferromagnetic Ising interaction
   Hamiltonian `fun p ↦ if p.1 = p.2 then 0 else 1` produces an entangled Gibbs state that does
   not decompose as $\mu_1 \otimes \mu_2$ for any measures $\mu_1, \mu_2$ on `Bool`
   (`MeasureTheory.gibbsMeasure_bool_prod_ising_ne_prod`,
   `MeasureTheory.not_exists_prod_gibbsMeasure_bool_ising`).

## Main declarations

- `MeasureTheory.integrable_exp_add_prod`, `MeasureTheory.gibbsPartition_add_prod`,
  `MeasureTheory.logPartition_add_prod`, `MeasureTheory.helmholtzFreeEnergy_add_prod`,
  `MeasureTheory.gibbsMeasure_add_prod`, `MeasureTheory.integrable_add_gibbsMeasure_prod`,
  `MeasureTheory.integral_add_gibbsMeasure_prod`, `MeasureTheory.memLp_two_add_gibbsMeasure_prod`,
  `MeasureTheory.variance_add_gibbsMeasure_prod`: binary product factorization of partition
  functions, free energies, Gibbs measures, and first two cumulants.
- `MeasureTheory.integrable_exp_sum_pi`, `MeasureTheory.gibbsPartition_sum_pi`,
  `MeasureTheory.logPartition_sum_pi`, `MeasureTheory.helmholtzFreeEnergy_sum_pi`,
  `MeasureTheory.gibbsMeasure_sum_pi`, `MeasureTheory.integrable_sum_gibbsMeasure_pi`,
  `MeasureTheory.integral_sum_gibbsMeasure_pi`, `MeasureTheory.memLp_two_sum_gibbsMeasure_pi`,
  `MeasureTheory.variance_sum_gibbsMeasure_pi`: finite `Measure.pi` factorization and subsystem
  cumulant additivity.
- `MeasureTheory.essInf_coe_add_prod`, `MeasureTheory.essInf_coe_sum_pi`: additivity of
  `EReal`-valued essential infima for separable sums on binary and finite product spaces.
- `MeasureTheory.gibbsMeasure_bool_prod_additive`,
  `MeasureTheory.gibbsMeasure_bool_prod_ising_ne_prod`,
  `MeasureTheory.not_exists_prod_gibbsMeasure_bool_ising`: concrete factorization witness and
  ferromagnetic Ising non-factorization witness on `Bool × Bool`.
-/

@[expose] public section

open scoped ENNReal ProbabilityTheory

namespace MeasureTheory

/-! ### Binary product factorization of separable Gibbs states -/

section BinaryProduct

private lemma exp_neg_mul_add_eq {X₁ X₂ : Type*} (β : ℝ) (H₁ : X₁ → ℝ) (H₂ : X₂ → ℝ)
    (p : X₁ × X₂) :
    Real.exp (-(β * (H₁ p.1 + H₂ p.2))) =
      Real.exp (-(β * H₁ p.1)) * Real.exp (-(β * H₂ p.2)) := by
  rw [← Real.exp_add]
  congr 1
  ring

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
  {ν₁ : Measure X₁} {ν₂ : Measure X₂} {β : ℝ} {H₁ : X₁ → ℝ} {H₂ : X₂ → ℝ}

/-- If $\exp(-\beta H_1) \in L^1(\nu_1)$ and $\exp(-\beta H_2) \in L^1(\nu_2)$, then the separable
Boltzmann factor $(x_1, x_2) \mapsto \exp(-\beta(H_1(x_1) + H_2(x_2)))$ is integrable against the
product measure $\nu_1 \otimes \nu_2$. -/
theorem integrable_exp_add_prod
    (hZ₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) ν₁)
    (hZ₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) ν₂) :
    Integrable (fun p : X₁ × X₂ ↦ Real.exp (-(β * (H₁ p.1 + H₂ p.2)))) (ν₁.prod ν₂) := by
  have : SigmaFinite ν₂ := sigmaFinite_of_integrable_exp hZ₂
  simp_rw [exp_neg_mul_add_eq]
  exact hZ₁.mul_prod hZ₂

/-- **Multiplicativity of binary product partition functions**: when
$\exp(-\beta H_1) \in L^1(\nu_1)$ and $\exp(-\beta H_2) \in L^1(\nu_2)$, the partition function of
the separable sum $(x_1, x_2) \mapsto H_1(x_1) + H_2(x_2)$ on $\nu_1 \otimes \nu_2$ equals
$Z_{\nu_1}(\beta, H_1) Z_{\nu_2}(\beta, H_2)$. -/
theorem gibbsPartition_add_prod
    (hZ₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) ν₁)
    (hZ₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) ν₂) :
    gibbsPartition (ν₁.prod ν₂) β (fun p ↦ H₁ p.1 + H₂ p.2) =
      gibbsPartition ν₁ β H₁ * gibbsPartition ν₂ β H₂ := by
  have : SigmaFinite ν₁ := sigmaFinite_of_integrable_exp hZ₁
  have : SigmaFinite ν₂ := sigmaFinite_of_integrable_exp hZ₂
  rw [gibbsPartition_def, gibbsPartition_def, gibbsPartition_def]
  simp_rw [exp_neg_mul_add_eq]
  exact integral_prod_mul (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) (fun x₂ ↦ Real.exp (-(β * H₂ x₂)))

/-- **Additivity of binary product log-partition functions**: against nonzero reference measures
$\nu_1, \nu_2$ with integrable Boltzmann weights, the logarithmic partition function of
$(x_1, x_2) \mapsto H_1(x_1) + H_2(x_2)$ on $\nu_1 \otimes \nu_2$ is the sum of the subsystem
log-partition functions. -/
theorem logPartition_add_prod [NeZero ν₁] [NeZero ν₂]
    (hZ₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) ν₁)
    (hZ₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) ν₂) :
    logPartition (ν₁.prod ν₂) β (fun p ↦ H₁ p.1 + H₂ p.2) =
      logPartition ν₁ β H₁ + logPartition ν₂ β H₂ := by
  rw [logPartition_def, gibbsPartition_add_prod hZ₁ hZ₂,
    Real.log_mul (gibbsPartition_pos hZ₁).ne' (gibbsPartition_pos hZ₂).ne',
    ← logPartition_def, ← logPartition_def]

/-- **Additivity of binary product Helmholtz free energy**: against nonzero reference measures
$\nu_1, \nu_2$ with integrable Boltzmann weights, the Helmholtz free energy of
$(x_1, x_2) \mapsto H_1(x_1) + H_2(x_2)$ on $\nu_1 \otimes \nu_2$ equals the sum of the subsystem
Helmholtz free energies (for every $\beta \in \mathbb{R}$, including $\beta = 0$). -/
theorem helmholtzFreeEnergy_add_prod [NeZero ν₁] [NeZero ν₂]
    (hZ₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) ν₁)
    (hZ₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) ν₂) :
    helmholtzFreeEnergy (ν₁.prod ν₂) β (fun p ↦ H₁ p.1 + H₂ p.2) =
      helmholtzFreeEnergy ν₁ β H₁ + helmholtzFreeEnergy ν₂ β H₂ := by
  rw [helmholtzFreeEnergy_def, logPartition_add_prod hZ₁ hZ₂, neg_add, add_div,
    ← helmholtzFreeEnergy_def, ← helmholtzFreeEnergy_def]

/-- **Factorization of binary product Gibbs measures**: when $\exp(-\beta H_1) \in L^1(\nu_1)$ and
$\exp(-\beta H_2) \in L^1(\nu_2)$, the joint Gibbs measure of
$(x_1, x_2) \mapsto H_1(x_1) + H_2(x_2)$ relative to $\nu_1 \otimes \nu_2$ factors as the product
of the subsystem Gibbs measures $\mu_{\nu_1,\beta,H_1} \otimes \mu_{\nu_2,\beta,H_2}$. -/
theorem gibbsMeasure_add_prod
    (hZ₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) ν₁)
    (hZ₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) ν₂) :
    gibbsMeasure (ν₁.prod ν₂) β (fun p ↦ H₁ p.1 + H₂ p.2) =
      (gibbsMeasure ν₁ β H₁).prod (gibbsMeasure ν₂ β H₂) := by
  have : SigmaFinite ν₁ := sigmaFinite_of_integrable_exp hZ₁
  have : SigmaFinite ν₂ := sigmaFinite_of_integrable_exp hZ₂
  rcases eq_zero_or_neZero ν₁ with rfl | _
  · simp
  rcases eq_zero_or_neZero ν₂ with rfl | _
  · simp
  have hpart := gibbsPartition_add_prod hZ₁ hZ₂
  rw [gibbsPartition_def, gibbsPartition_def, gibbsPartition_def] at hpart
  rw [gibbsMeasure_def, gibbsMeasure_def, gibbsMeasure_def, Measure.tilted, Measure.tilted,
    Measure.tilted]
  have hf₁ : AEMeasurable
      (fun x₁ ↦ ENNReal.ofReal
        (Real.exp (-(β * H₁ x₁)) / ∫ y₁, Real.exp (-(β * H₁ y₁)) ∂ν₁)) ν₁ :=
    (hZ₁.div_const _).1.aemeasurable.ennreal_ofReal
  have hf₂ : AEMeasurable
      (fun x₂ ↦ ENNReal.ofReal
        (Real.exp (-(β * H₂ x₂)) / ∫ y₂, Real.exp (-(β * H₂ y₂)) ∂ν₂)) ν₂ :=
    (hZ₂.div_const _).1.aemeasurable.ennreal_ofReal
  rw [prod_withDensity₀ hf₁ hf₂]
  congr 1 with p
  have hnonneg : 0 ≤ Real.exp (-(β * H₁ p.1)) / ∫ x, Real.exp (-(β * H₁ x)) ∂ν₁ :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  rw [hpart, exp_neg_mul_add_eq, ← div_mul_div_comm, ENNReal.ofReal_mul hnonneg]

/-- When $\exp(-\beta H_1) \in L^1(\nu_1)$ and $\exp(-\beta H_2) \in L^1(\nu_2)$, if $H_1$ is
integrable against $\mu_{\nu_1,\beta,H_1}$ and $H_2$ is integrable against
$\mu_{\nu_2,\beta,H_2}$, then $(x_1, x_2) \mapsto H_1(x_1) + H_2(x_2)$ is integrable against the
joint Gibbs measure on $\nu_1 \otimes \nu_2$. -/
theorem integrable_add_gibbsMeasure_prod
    (hZ₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) ν₁)
    (hZ₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) ν₂)
    (hH₁ : Integrable H₁ (gibbsMeasure ν₁ β H₁))
    (hH₂ : Integrable H₂ (gibbsMeasure ν₂ β H₂)) :
    Integrable (fun p : X₁ × X₂ ↦ H₁ p.1 + H₂ p.2)
      (gibbsMeasure (ν₁.prod ν₂) β (fun p ↦ H₁ p.1 + H₂ p.2)) := by
  rw [gibbsMeasure_add_prod hZ₁ hZ₂]
  exact (hH₁.comp_fst (gibbsMeasure ν₂ β H₂)).add (hH₂.comp_snd (gibbsMeasure ν₁ β H₁))

/-- **Additivity of expected internal energy on binary products**: against nonzero reference
measures $\nu_1, \nu_2$ with integrable Boltzmann weights and integrable subsystem energies, the
expected energy of $(x_1, x_2) \mapsto H_1(x_1) + H_2(x_2)$ under the joint Gibbs measure equals
the sum of the subsystem expected energies. -/
theorem integral_add_gibbsMeasure_prod [NeZero ν₁] [NeZero ν₂]
    (hZ₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) ν₁)
    (hZ₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) ν₂)
    (hH₁ : Integrable H₁ (gibbsMeasure ν₁ β H₁))
    (hH₂ : Integrable H₂ (gibbsMeasure ν₂ β H₂)) :
    ∫ p, (H₁ p.1 + H₂ p.2) ∂gibbsMeasure (ν₁.prod ν₂) β (fun p ↦ H₁ p.1 + H₂ p.2) =
      (∫ x₁, H₁ x₁ ∂gibbsMeasure ν₁ β H₁) + ∫ x₂, H₂ x₂ ∂gibbsMeasure ν₂ β H₂ := by
  have : IsProbabilityMeasure (gibbsMeasure ν₁ β H₁) := isProbabilityMeasure_gibbsMeasure hZ₁
  have : IsProbabilityMeasure (gibbsMeasure ν₂ β H₂) := isProbabilityMeasure_gibbsMeasure hZ₂
  rw [gibbsMeasure_add_prod hZ₁ hZ₂,
    integral_add (hH₁.comp_fst (gibbsMeasure ν₂ β H₂)) (hH₂.comp_snd (gibbsMeasure ν₁ β H₁)),
    integral_fun_fst, integral_fun_snd, probReal_univ, probReal_univ, one_smul, one_smul]

/-- When $\exp(-\beta H_1) \in L^1(\nu_1)$ and $\exp(-\beta H_2) \in L^1(\nu_2)$, if $H_1$ belongs
to $L^2(\mu_{\nu_1,\beta,H_1})$ and $H_2$ belongs to $L^2(\mu_{\nu_2,\beta,H_2})$, then
$(x_1, x_2) \mapsto H_1(x_1) + H_2(x_2)$ belongs to $L^2$ of the joint Gibbs measure on
$\nu_1 \otimes \nu_2$. -/
theorem memLp_two_add_gibbsMeasure_prod
    (hZ₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) ν₁)
    (hZ₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) ν₂)
    (hH₁ : MemLp H₁ 2 (gibbsMeasure ν₁ β H₁))
    (hH₂ : MemLp H₂ 2 (gibbsMeasure ν₂ β H₂)) :
    MemLp (fun p : X₁ × X₂ ↦ H₁ p.1 + H₂ p.2) 2
      (gibbsMeasure (ν₁.prod ν₂) β (fun p ↦ H₁ p.1 + H₂ p.2)) := by
  rw [gibbsMeasure_add_prod hZ₁ hZ₂]
  exact (hH₁.comp_fst (gibbsMeasure ν₂ β H₂)).add (hH₂.comp_snd (gibbsMeasure ν₁ β H₁))

/-- **Additivity of energy variance on binary products**: against nonzero reference measures
$\nu_1, \nu_2$ with integrable Boltzmann weights and square-integrable subsystem energies, the
variance of $(x_1, x_2) \mapsto H_1(x_1) + H_2(x_2)$ under the joint Gibbs measure equals the sum
of the subsystem energy variances. -/
theorem variance_add_gibbsMeasure_prod [NeZero ν₁] [NeZero ν₂]
    (hZ₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) ν₁)
    (hZ₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) ν₂)
    (hH₁ : MemLp H₁ 2 (gibbsMeasure ν₁ β H₁))
    (hH₂ : MemLp H₂ 2 (gibbsMeasure ν₂ β H₂)) :
    ProbabilityTheory.variance (fun p : X₁ × X₂ ↦ H₁ p.1 + H₂ p.2)
        (gibbsMeasure (ν₁.prod ν₂) β (fun p ↦ H₁ p.1 + H₂ p.2)) =
      ProbabilityTheory.variance H₁ (gibbsMeasure ν₁ β H₁) +
        ProbabilityTheory.variance H₂ (gibbsMeasure ν₂ β H₂) := by
  have : IsProbabilityMeasure (gibbsMeasure ν₁ β H₁) := isProbabilityMeasure_gibbsMeasure hZ₁
  have : IsProbabilityMeasure (gibbsMeasure ν₂ β H₂) := isProbabilityMeasure_gibbsMeasure hZ₂
  rw [gibbsMeasure_add_prod hZ₁ hZ₂]
  exact ProbabilityTheory.variance_add_prod hH₁ hH₂

end BinaryProduct

/-! ### Finite indexed product factorization of separable Gibbs states -/

section FiniteProduct

private lemma exp_neg_mul_sum_eq {ι : Type*} [Fintype ι] {X : ι → Type*}
    (β : ℝ) (H : ∀ i, X i → ℝ) (x : ∀ i, X i) :
    Real.exp (-(β * ∑ i, H i (x i))) = ∏ i, Real.exp (-(β * H i (x i))) := by
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

private lemma pi_eq_zero_of_eq_zero {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {i₀ : ι} (hi₀ : μ i₀ = 0) : Measure.pi μ = 0 := by
  rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {ν : ∀ i, Measure (X i)} {β : ℝ} {H : ∀ i, X i → ℝ}

/-- For a finite family of reference measures $(\nu_i)_{i \in \iota}$, if
$\exp(-\beta H_i) \in L^1(\nu_i)$ for every $i \in \iota$, then the separable Boltzmann weight
$x \mapsto \exp(-\beta \sum_{i \in \iota} H_i(x_i))$ is integrable against `Measure.pi ν`. -/
theorem integrable_exp_sum_pi
    (hZ : ∀ i, Integrable (fun x ↦ Real.exp (-(β * H i x))) (ν i)) :
    Integrable (fun x : (∀ i, X i) ↦ Real.exp (-(β * ∑ i, H i (x i)))) (Measure.pi ν) := by
  have : ∀ i, SigmaFinite (ν i) := fun i ↦ sigmaFinite_of_integrable_exp (hZ i)
  simp_rw [exp_neg_mul_sum_eq]
  exact Integrable.fintype_prod_dep hZ

/-- **Product factorization of finite-system partition functions**: for $\sigma$-finite reference
measures $(\nu_i)_{i \in \iota}$, the Gibbs partition function of
$x \mapsto \sum_{i \in \iota} H_i(x_i)$ against `Measure.pi ν` equals the product
$\prod_{i \in \iota} Z_{\nu_i}(\beta, H_i)$ unconditionally. -/
theorem gibbsPartition_sum_pi [∀ i, SigmaFinite (ν i)] :
    gibbsPartition (Measure.pi ν) β (fun x ↦ ∑ i, H i (x i)) =
      ∏ i, gibbsPartition (ν i) β (H i) := by
  simp_rw [gibbsPartition_def, exp_neg_mul_sum_eq]
  exact integral_fintype_prod_eq_prod fun i x ↦ Real.exp (-(β * H i x))

/-- **Additivity of finite-system log-partition functions**: for nonzero reference measures
$(\nu_i)_{i \in \iota}$ with coordinatewise integrable Boltzmann weights, the logarithmic
partition function of $x \mapsto \sum_{i \in \iota} H_i(x_i)$ against `Measure.pi ν` equals the sum
of the coordinate logarithmic partition functions. -/
theorem logPartition_sum_pi [∀ i, NeZero (ν i)]
    (hZ : ∀ i, Integrable (fun x ↦ Real.exp (-(β * H i x))) (ν i)) :
    logPartition (Measure.pi ν) β (fun x ↦ ∑ i, H i (x i)) =
      ∑ i, logPartition (ν i) β (H i) := by
  have : ∀ i, SigmaFinite (ν i) := fun i ↦ sigmaFinite_of_integrable_exp (hZ i)
  rw [logPartition_def, gibbsPartition_sum_pi,
    Real.log_prod fun i _ ↦ (gibbsPartition_pos (hZ i)).ne']
  simp_rw [← logPartition_def]

/-- **Additivity of finite-system Helmholtz free energy**: for nonzero reference measures
$(\nu_i)_{i \in \iota}$ with coordinatewise integrable Boltzmann weights, the Helmholtz free energy
of $x \mapsto \sum_{i \in \iota} H_i(x_i)$ against `Measure.pi ν` equals the sum of the coordinate
Helmholtz free energies (for every $\beta \in \mathbb{R}$, including $\beta = 0$). -/
theorem helmholtzFreeEnergy_sum_pi [∀ i, NeZero (ν i)]
    (hZ : ∀ i, Integrable (fun x ↦ Real.exp (-(β * H i x))) (ν i)) :
    helmholtzFreeEnergy (Measure.pi ν) β (fun x ↦ ∑ i, H i (x i)) =
      ∑ i, helmholtzFreeEnergy (ν i) β (H i) := by
  rw [helmholtzFreeEnergy_def, logPartition_sum_pi hZ, ← Finset.sum_neg_distrib, Finset.sum_div]
  simp_rw [← helmholtzFreeEnergy_def]

/-- **Factorization of finite-system product Gibbs measures**: for reference measures
$(\nu_i)_{i \in \iota}$ with coordinatewise integrable Boltzmann weights, the Gibbs measure of
$x \mapsto \sum_{i \in \iota} H_i(x_i)$ relative to `Measure.pi ν` equals the product measure
`Measure.pi (fun i ↦ gibbsMeasure (ν i) β (H i))`. -/
theorem gibbsMeasure_sum_pi
    (hZ : ∀ i, Integrable (fun x ↦ Real.exp (-(β * H i x))) (ν i)) :
    gibbsMeasure (Measure.pi ν) β (fun x ↦ ∑ i, H i (x i)) =
      Measure.pi (fun i ↦ gibbsMeasure (ν i) β (H i)) := by
  have : ∀ i, SigmaFinite (ν i) := fun i ↦ sigmaFinite_of_integrable_exp (hZ i)
  by_cases hzero : ∃ i, ν i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hpi₀ : Measure.pi ν = 0 := pi_eq_zero_of_eq_zero ν hi₀
    have hgi₀ : gibbsMeasure (ν i₀) β (H i₀) = 0 := by rw [hi₀, gibbsMeasure_zero_measure]
    rw [hpi₀, gibbsMeasure_zero_measure]
    exact (pi_eq_zero_of_eq_zero (fun i ↦ gibbsMeasure (ν i) β (H i)) hgi₀).symm
  · push Not at hzero
    have hpart :
        ∫ x, Real.exp (-(β * ∑ i, H i (x i))) ∂Measure.pi ν =
          ∏ i, ∫ xᵢ, Real.exp (-(β * H i xᵢ)) ∂ν i := by
      simpa only [gibbsPartition_def] using
        (gibbsPartition_sum_pi (ν := ν) (β := β) (H := H))
    let f : ∀ i, X i → ℝ≥0∞ := fun i xᵢ ↦
      ENNReal.ofReal (Real.exp (-(β * H i xᵢ)) / ∫ y, Real.exp (-(β * H i y)) ∂ν i)
    have hf_ae : ∀ i, AEMeasurable (f i) (ν i) := fun i ↦
      ((hZ i).div_const _).1.aemeasurable.ennreal_ofReal
    have hf_eq (i : ι) : gibbsMeasure (ν i) β (H i) = (ν i).withDensity (f i) := by
      rw [gibbsMeasure_def, Measure.tilted]
    have : ∀ i, SigmaFinite ((ν i).withDensity (f i)) := fun i ↦ by
      rw [← hf_eq i]
      infer_instance
    simp_rw [hf_eq]
    rw [TauCeti.pi_withDensity₀ ν hf_ae, gibbsMeasure_def, Measure.tilted]
    have hdens :
        (fun x : ∀ i, X i ↦
            ENNReal.ofReal
              (Real.exp (-(β * ∑ i, H i (x i))) /
                ∫ y, Real.exp (-(β * ∑ i, H i (y i))) ∂Measure.pi ν)) =
          fun x ↦ ∏ i, f i (x i) := by
      funext x
      dsimp only [f]
      rw [hpart, exp_neg_mul_sum_eq, ← Finset.prod_div_distrib,
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    rw [hdens]

/-- For reference measures $(\nu_i)_{i \in \iota}$ with coordinatewise integrable Boltzmann
weights, if each $H_i$ is integrable against $\mu_{\nu_i,\beta,H_i}$, then the separable
Hamiltonian $x \mapsto \sum_{i \in \iota} H_i(x_i)$ is integrable against the joint Gibbs measure on
`Measure.pi ν`. -/
theorem integrable_sum_gibbsMeasure_pi
    (hZ : ∀ i, Integrable (fun x ↦ Real.exp (-(β * H i x))) (ν i))
    (hH : ∀ i, Integrable (H i) (gibbsMeasure (ν i) β (H i))) :
    Integrable (fun x : (∀ i, X i) ↦ ∑ i, H i (x i))
      (gibbsMeasure (Measure.pi ν) β (fun x ↦ ∑ i, H i (x i))) := by
  have : ∀ i, SigmaFinite (ν i) := fun i ↦ sigmaFinite_of_integrable_exp (hZ i)
  rw [gibbsMeasure_sum_pi hZ]
  by_cases hzero : ∃ i, ν i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hgi₀ : gibbsMeasure (ν i₀) β (H i₀) = 0 := by rw [hi₀, gibbsMeasure_zero_measure]
    rw [pi_eq_zero_of_eq_zero (fun i ↦ gibbsMeasure (ν i) β (H i)) hgi₀]
    exact integrable_zero_measure
  · push Not at hzero
    have : ∀ i, NeZero (ν i) := fun i ↦ ⟨hzero i⟩
    have : ∀ i, IsProbabilityMeasure (gibbsMeasure (ν i) β (H i)) := fun i ↦
      isProbabilityMeasure_gibbsMeasure (hZ i)
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_comp_eval (hH i)

/-- **Additivity of expected internal energy on finite products**: for nonzero reference measures
$(\nu_i)_{i \in \iota}$ with coordinatewise integrable Boltzmann weights and integrable subsystem
energies, the expected energy of $\sum_{i \in \iota} H_i(x_i)$ under the joint Gibbs measure equals
the sum of the coordinate expected energies. -/
theorem integral_sum_gibbsMeasure_pi [∀ i, NeZero (ν i)]
    (hZ : ∀ i, Integrable (fun x ↦ Real.exp (-(β * H i x))) (ν i))
    (hH : ∀ i, Integrable (H i) (gibbsMeasure (ν i) β (H i))) :
    ∫ x, (∑ i, H i (x i)) ∂gibbsMeasure (Measure.pi ν) β (fun x ↦ ∑ i, H i (x i)) =
      ∑ i, ∫ xᵢ, H i xᵢ ∂gibbsMeasure (ν i) β (H i) := by
  have : ∀ i, IsProbabilityMeasure (gibbsMeasure (ν i) β (H i)) := fun i ↦
    isProbabilityMeasure_gibbsMeasure (hZ i)
  rw [gibbsMeasure_sum_pi hZ,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_comp_eval (hH i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_comp_eval (hH i).aestronglyMeasurable

/-- For reference measures $(\nu_i)_{i \in \iota}$ with coordinatewise integrable Boltzmann
weights, if each $H_i$ belongs to $L^2(\mu_{\nu_i,\beta,H_i})$, then
$x \mapsto \sum_{i \in \iota} H_i(x_i)$ belongs to $L^2$ of the joint Gibbs measure on
`Measure.pi ν`. -/
theorem memLp_two_sum_gibbsMeasure_pi
    (hZ : ∀ i, Integrable (fun x ↦ Real.exp (-(β * H i x))) (ν i))
    (hH : ∀ i, MemLp (H i) 2 (gibbsMeasure (ν i) β (H i))) :
    MemLp (fun x : (∀ i, X i) ↦ ∑ i, H i (x i)) 2
      (gibbsMeasure (Measure.pi ν) β (fun x ↦ ∑ i, H i (x i))) := by
  have : ∀ i, SigmaFinite (ν i) := fun i ↦ sigmaFinite_of_integrable_exp (hZ i)
  rw [gibbsMeasure_sum_pi hZ]
  by_cases hzero : ∃ i, ν i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hgi₀ : gibbsMeasure (ν i₀) β (H i₀) = 0 := by rw [hi₀, gibbsMeasure_zero_measure]
    rw [pi_eq_zero_of_eq_zero (fun i ↦ gibbsMeasure (ν i) β (H i)) hgi₀]
    exact memLp_measure_zero
  · push Not at hzero
    have : ∀ i, NeZero (ν i) := fun i ↦ ⟨hzero i⟩
    have : ∀ i, IsProbabilityMeasure (gibbsMeasure (ν i) β (H i)) := fun i ↦
      isProbabilityMeasure_gibbsMeasure (hZ i)
    exact memLp_finsetSum Finset.univ fun i _ ↦
      (hH i).comp_measurePreserving (measurePreserving_eval _ i)

/-- **Additivity of energy variance on finite products**: for nonzero reference measures
$(\nu_i)_{i \in \iota}$ with coordinatewise integrable Boltzmann weights and square-integrable
subsystem energies, the variance of $\sum_{i \in \iota} H_i(x_i)$ under the joint Gibbs measure
equals the sum of the coordinate energy variances. -/
theorem variance_sum_gibbsMeasure_pi [∀ i, NeZero (ν i)]
    (hZ : ∀ i, Integrable (fun x ↦ Real.exp (-(β * H i x))) (ν i))
    (hH : ∀ i, MemLp (H i) 2 (gibbsMeasure (ν i) β (H i))) :
    ProbabilityTheory.variance (fun x : (∀ i, X i) ↦ ∑ i, H i (x i))
        (gibbsMeasure (Measure.pi ν) β (fun x ↦ ∑ i, H i (x i))) =
      ∑ i, ProbabilityTheory.variance (H i) (gibbsMeasure (ν i) β (H i)) := by
  have : ∀ i, IsProbabilityMeasure (gibbsMeasure (ν i) β (H i)) := fun i ↦
    isProbabilityMeasure_gibbsMeasure (hZ i)
  have hsum : (fun x : (∀ i, X i) ↦ ∑ i, H i (x i)) = ∑ i, fun x ↦ H i (x i) := by
    ext x
    simp
  rw [gibbsMeasure_sum_pi hZ, hsum]
  exact ProbabilityTheory.variance_sum_pi hH

end FiniteProduct

/-! ### Additivity of essential infima for separable sums -/

section EssentialInfimum

private lemma ae_real_le_of_essInf_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {c : ℝ} (hc : essInf (fun x ↦ (f x : EReal)) μ = (c : EReal)) :
    ∀ᵐ x ∂μ, c ≤ f x := by
  have hae : ∀ᵐ x ∂μ, essInf (fun y ↦ (f y : EReal)) μ ≤ (f x : EReal) := ae_essInf_le
  filter_upwards [hae] with x hx
  exact EReal.coe_le_coe_iff.mp (hc ▸ hx)

private lemma measure_sublevel_ne_zero_of_essInf_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {c : ℝ}
    (hc : essInf (fun x ↦ (f x : EReal)) μ = (c : EReal)) {δ : ℝ} (hδ : 0 < δ) :
    μ {x | f x < c + δ} ≠ 0 := by
  intro hnull
  have hae : (fun _ : X ↦ ((c + δ : ℝ) : EReal)) ≤ᵐ[μ] fun x ↦ (f x : EReal) := by
    have hae_not : ∀ᵐ x ∂μ, ¬ f x < c + δ := by
      rw [ae_iff]
      simpa only [not_not] using hnull
    filter_upwards [hae_not] with x hx
    exact EReal.coe_le_coe_iff.mpr (le_of_not_gt hx)
  have hle : ((c + δ : ℝ) : EReal) ≤ essInf (fun x ↦ (f x : EReal)) μ :=
    le_essInf_of_ae_le _ hae
  rw [hc, EReal.coe_le_coe_iff] at hle
  linarith

private lemma exists_coe_lt_essInf_of_coe_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → EReal} {c : ℝ} (h : (c : EReal) < essInf f μ) :
    ∃ r : ℝ, c < r ∧ (r : EReal) < essInf f μ := by
  obtain ⟨b, hcb, hb⟩ := exists_between h
  have hb_bot : b ≠ ⊥ := (EReal.bot_lt_coe c |>.trans hcb).ne'
  have hb_top : b ≠ ⊤ := (hb.trans_le le_top).ne
  lift b to ℝ using ⟨hb_top, hb_bot⟩
  exact ⟨b, EReal.coe_lt_coe_iff.mp hcb, hb⟩

/-- **Additivity of essential infima on binary products**: for measures $\nu_1, \nu_2$ with
$s$-finite $\nu_2$ and functions $H_1 : X_1 \to \mathbb{R}$, $H_2 : X_2 \to \mathbb{R}$ whose
`EReal`-valued essential infima equal finite constants $c_1, c_2 \in \mathbb{R}$, the separable sum
$(x_1, x_2) \mapsto H_1(x_1) + H_2(x_2)$ on $\nu_1 \otimes \nu_2$ has essential infimum
$c_1 + c_2$. -/
theorem essInf_coe_add_prod {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {ν₁ : Measure X₁} {ν₂ : Measure X₂} [SFinite ν₂]
    {H₁ : X₁ → ℝ} {H₂ : X₂ → ℝ}
    {c₁ c₂ : ℝ}
    (hc₁ : essInf (fun x₁ ↦ (H₁ x₁ : EReal)) ν₁ = (c₁ : EReal))
    (hc₂ : essInf (fun x₂ ↦ (H₂ x₂ : EReal)) ν₂ = (c₂ : EReal)) :
    essInf (fun p : X₁ × X₂ ↦ ((H₁ p.1 + H₂ p.2 : ℝ) : EReal)) (ν₁.prod ν₂) =
      ((c₁ + c₂ : ℝ) : EReal) := by
  apply le_antisymm
  · by_contra hnot
    obtain ⟨r, hcr, hr⟩ := exists_coe_lt_essInf_of_coe_lt (not_le.mp hnot)
    have hε : 0 < (r - (c₁ + c₂)) / 2 := by linarith
    set s₁ : Set X₁ := {x₁ | H₁ x₁ < c₁ + (r - (c₁ + c₂)) / 2}
    set s₂ : Set X₂ := {x₂ | H₂ x₂ < c₂ + (r - (c₁ + c₂)) / 2}
    have hs₁_ne : ν₁ s₁ ≠ 0 := measure_sublevel_ne_zero_of_essInf_eq hc₁ hε
    have hs₂_ne : ν₂ s₂ ≠ 0 := measure_sublevel_ne_zero_of_essInf_eq hc₂ hε
    have hrect_ne : (ν₁.prod ν₂) (s₁ ×ˢ s₂) ≠ 0 := by
      rw [Measure.prod_prod]
      exact mul_ne_zero hs₁_ne hs₂_ne
    have hsub : s₁ ×ˢ s₂ ⊆ {p : X₁ × X₂ | H₁ p.1 + H₂ p.2 < r} := by
      rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      simp only [s₁, s₂, Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
      linarith
    have hae_gt : ∀ᵐ p : X₁ × X₂ ∂(ν₁.prod ν₂), r < H₁ p.1 + H₂ p.2 := by
      filter_upwards [ae_lt_of_lt_essInf hr] with p hp
      exact EReal.coe_lt_coe_iff.mp hp
    exact hrect_ne (measure_mono_null (fun p hp ↦ lt_asymm (hsub hp)) (ae_iff.mp hae_gt))
  · refine le_essInf_of_ae_le _ ?_
    have hae₁ : ∀ᵐ p : X₁ × X₂ ∂(ν₁.prod ν₂), c₁ ≤ H₁ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_real_le_of_essInf_eq hc₁)
    have hae₂ : ∀ᵐ p : X₁ × X₂ ∂(ν₁.prod ν₂), c₂ ≤ H₂ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_real_le_of_essInf_eq hc₂)
    filter_upwards [hae₁, hae₂] with p hp₁ hp₂
    exact EReal.coe_le_coe_iff.mpr (add_le_add hp₁ hp₂)

/-- **Additivity of essential infima on finite indexed products**: for $\sigma$-finite reference
measures $(\nu_i)_{i \in \iota}$ on a finite index type $\iota$ and functions
$H_i : X_i \to \mathbb{R}$ with `EReal`-valued essential infima $c_i \in \mathbb{R}$, the separable
sum $x \mapsto \sum_{i \in \iota} H_i(x_i)$ against `Measure.pi ν` has essential infimum
$\sum_{i \in \iota} c_i$. -/
theorem essInf_coe_sum_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {ν : ∀ i, Measure (X i)} [∀ i, SigmaFinite (ν i)]
    {H : ∀ i, X i → ℝ} {c : ι → ℝ}
    (hc : ∀ i, essInf (fun x ↦ (H i x : EReal)) (ν i) = (c i : EReal)) :
    essInf (fun x : (∀ i, X i) ↦ ((∑ i, H i (x i) : ℝ) : EReal)) (Measure.pi ν) =
      ((∑ i, c i : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with h_empty | h_nonempty
  · have : NeZero (Measure.pi ν) := ⟨by
      rw [← Measure.measure_univ_ne_zero, Measure.pi_empty_univ]
      exact one_ne_zero⟩
    simp [essInf_const']
  · apply le_antisymm
    · by_contra hnot
      obtain ⟨r, hcr, hr⟩ := exists_coe_lt_essInf_of_coe_lt (not_le.mp hnot)
      have hcard_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hδ : 0 < (r - ∑ i, c i) / Fintype.card ι :=
        div_pos (sub_pos.mpr hcr) hcard_pos
      let s : ∀ i, Set (X i) := fun i ↦ {xᵢ | H i xᵢ < c i + (r - ∑ j, c j) / Fintype.card ι}
      have hs_ne : ∀ i, ν i (s i) ≠ 0 := fun i ↦
        measure_sublevel_ne_zero_of_essInf_eq (hc i) hδ
      have hbox_ne : Measure.pi ν (Set.pi Set.univ s) ≠ 0 := by
        rw [Measure.pi_pi]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs_ne i
      have hsub : Set.pi Set.univ s ⊆ {x : ∀ i, X i | ∑ i, H i (x i) < r} := by
        intro x hx
        simp only [Set.mem_ofPred_eq]
        calc
          ∑ i, H i (x i)
            < ∑ i, (c i + (r - ∑ j, c j) / Fintype.card ι) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
                hx i (Set.mem_univ i)
          _ = (∑ i, c i) + Fintype.card ι * ((r - ∑ j, c j) / Fintype.card ι) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = r := by
              rw [mul_div_cancel₀ _ hcard_pos.ne', add_sub_cancel]
      have hae_gt : ∀ᵐ x : (∀ i, X i) ∂Measure.pi ν, r < ∑ i, H i (x i) := by
        filter_upwards [ae_lt_of_lt_essInf hr] with x hx
        exact EReal.coe_lt_coe_iff.mp hx
      exact hbox_ne (measure_mono_null (fun x hx ↦ lt_asymm (hsub hx)) (ae_iff.mp hae_gt))
    · refine le_essInf_of_ae_le _ ?_
      have hae_coord :
          ∀ᵐ x : (∀ i, X i) ∂Measure.pi ν, ∀ i, c i ≤ H i (x i) :=
        Filter.eventually_all.mpr fun i ↦
          Measure.tendsto_eval_ae_ae.eventually (ae_real_le_of_essInf_eq (hc i))
      filter_upwards [hae_coord] with x hx
      exact EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun i _ ↦ hx i)

end EssentialInfimum

/-! ### Concrete factorization and Ising non-factorization witnesses on `Bool × Bool` -/

section Witnesses

private lemma integrable_exp_bool_count (β : ℝ) (h : Bool → ℝ) :
    Integrable (fun b ↦ Real.exp (-(β * h b))) (Measure.count : Measure Bool) :=
  Integrable.of_finite

private lemma integrable_exp_bool_prod_count (β : ℝ) (H : Bool × Bool → ℝ) :
    Integrable (fun p ↦ Real.exp (-(β * H p)))
      ((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)) :=
  Integrable.of_finite

/-- Positive factorization witness on the nontrivial carrier `Bool × Bool`: against the counting
product reference measure `Measure.count.prod Measure.count` at inverse temperature $\beta = 1$,
the separable two-spin Hamiltonian $H(b_1, b_2) = \mathbf{1}_{b_1} + \mathbf{1}_{b_2}$ factors as
the product of the single-spin Gibbs measures on `Bool`. -/
theorem gibbsMeasure_bool_prod_additive :
    gibbsMeasure ((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)) 1
        (fun p : Bool × Bool ↦ (if p.1 then (1 : ℝ) else 0) + (if p.2 then (1 : ℝ) else 0)) =
      (gibbsMeasure (Measure.count : Measure Bool) 1 (fun b : Bool ↦ if b then (1 : ℝ) else 0)).prod
        (gibbsMeasure (Measure.count : Measure Bool) 1
          (fun b : Bool ↦ if b then (1 : ℝ) else 0)) := by
  let h : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hZ : Integrable (fun b ↦ Real.exp (-((1 : ℝ) * h b))) (Measure.count : Measure Bool) :=
    integrable_exp_bool_count 1 h
  exact gibbsMeasure_add_prod (ν₁ := (Measure.count : Measure Bool))
    (ν₂ := (Measure.count : Measure Bool)) (β := 1) (H₁ := h) (H₂ := h) hZ hZ

/-- Negative non-factorization witness on the nontrivial carrier `Bool × Bool`: against the
counting product reference measure `Measure.count.prod Measure.count` at inverse temperature
$\beta = 1$, the ferromagnetic Ising Hamiltonian `fun p ↦ if p.1 = p.2 then 0 else 1` produces a
coupled Gibbs probability measure that is not equal to $\mu_1 \otimes \mu_2$ for any measures
$\mu_1, \mu_2$ on `Bool` (demonstrating that separability of $H$ cannot be dropped). -/
theorem gibbsMeasure_bool_prod_ising_ne_prod (μ₁ μ₂ : Measure Bool) :
    gibbsMeasure ((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)) 1
        (fun p : Bool × Bool ↦ if p.1 = p.2 then (0 : ℝ) else 1) ≠ μ₁.prod μ₂ := by
  intro hprod
  set ν : Measure (Bool × Bool) :=
    (Measure.count : Measure Bool).prod (Measure.count : Measure Bool)
  set H : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then (0 : ℝ) else 1
  set γ : Measure (Bool × Bool) := gibbsMeasure ν 1 H
  have hν_single (b₁ b₂ : Bool) : ν {(b₁, b₂)} = 1 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp
  have hν_ne : NeZero ν := ⟨by
    intro hzero
    have hff := hν_single false false
    rw [hzero, FunLike.coe_zero, Pi.zero_apply] at hff
    exact one_ne_zero hff.symm⟩
  have hZ_pos : 0 < gibbsPartition ν 1 H :=
    gibbsPartition_pos (integrable_exp_bool_prod_count 1 H)
  have hγ_val (b₁ b₂ : Bool) :
      γ {(b₁, b₂)} = ENNReal.ofReal (Real.exp (-(1 * H (b₁, b₂))) / gibbsPartition ν 1 H) := by
    rw [gibbsMeasure_singleton, hν_single, mul_one]
  have hμ₂_sfinite : SFinite μ₂ := by
    by_contra hnot
    have hp0 : μ₁.prod μ₂ = 0 := Measure.prod_eq_zero_of_not_sfinite hnot
    have hγ0 : γ {(false, false)} = 0 := by
      rw [show γ = μ₁.prod μ₂ from hprod, hp0, FunLike.coe_zero, Pi.zero_apply]
    rw [hγ_val, show H (false, false) = 0 from rfl, mul_zero, neg_zero, Real.exp_zero] at hγ0
    exact (ENNReal.ofReal_pos.mpr (div_pos zero_lt_one hZ_pos)).ne' hγ0
  have hprod_single (b₁ b₂ : Bool) : γ {(b₁, b₂)} = μ₁ {b₁} * μ₂ {b₂} := by
    rw [show γ = μ₁.prod μ₂ from hprod, ← Set.singleton_prod_singleton, Measure.prod_prod]
  have hcross : γ {(false, false)} * γ {(true, true)} = γ {(false, true)} * γ {(true, false)} := by
    rw [hprod_single, hprod_single, hprod_single, hprod_single]
    ring
  rw [hγ_val, hγ_val, hγ_val, hγ_val] at hcross
  have h00 : H (false, false) = 0 := rfl
  have h11 : H (true, true) = 0 := rfl
  have h01 : H (false, true) = 1 := rfl
  have h10 : H (true, false) = 1 := rfl
  rw [h00, h11, h01, h10] at hcross
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hcross
  have hdiv0_nonneg : 0 ≤ (1 : ℝ) / gibbsPartition ν 1 H :=
    div_nonneg zero_le_one hZ_pos.le
  have hdiv1_nonneg : 0 ≤ Real.exp (-1) / gibbsPartition ν 1 H :=
    div_nonneg (Real.exp_pos _).le hZ_pos.le
  rw [← ENNReal.ofReal_mul hdiv0_nonneg, ← ENNReal.ofReal_mul hdiv1_nonneg] at hcross
  have hreal :
      (1 / gibbsPartition ν 1 H) * (1 / gibbsPartition ν 1 H) =
        (Real.exp (-1) / gibbsPartition ν 1 H) * (Real.exp (-1) / gibbsPartition ν 1 H) := by
    have hpos_lhs : 0 < (1 / gibbsPartition ν 1 H) * (1 / gibbsPartition ν 1 H) :=
      mul_pos (div_pos zero_lt_one hZ_pos) (div_pos zero_lt_one hZ_pos)
    have hpos_rhs :
        0 < (Real.exp (-1) / gibbsPartition ν 1 H) * (Real.exp (-1) / gibbsPartition ν 1 H) :=
      mul_pos (div_pos (Real.exp_pos _) hZ_pos) (div_pos (Real.exp_pos _) hZ_pos)
    exact (ENNReal.ofReal_eq_ofReal_iff hpos_lhs.le hpos_rhs.le).mp hcross
  have hsq : (1 : ℝ) = Real.exp (-1) * Real.exp (-1) := by
    have hZ_ne : gibbsPartition ν 1 H ≠ 0 := hZ_pos.ne'
    field_simp at hreal
    linarith
  rw [← Real.exp_add] at hsq
  have hlt : Real.exp ((-1 : ℝ) + -1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Existential non-factorization witness for the ferromagnetic Ising Gibbs measure on
`Bool × Bool`. -/
theorem not_exists_prod_gibbsMeasure_bool_ising :
    ¬ ∃ (μ₁ μ₂ : Measure Bool),
        gibbsMeasure ((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)) 1
          (fun p : Bool × Bool ↦ if p.1 = p.2 then (0 : ℝ) else 1) = μ₁.prod μ₂ := by
  rintro ⟨μ₁, μ₂, hprod⟩
  exact gibbsMeasure_bool_prod_ising_ne_prod μ₁ μ₂ hprod

end Witnesses

end MeasureTheory
